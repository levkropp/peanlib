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
= 85 0
imp 989 10
all 990
imp 991 10
= 2 0
imp 515 993
imp 861 994
all 995
imp 996 10
imp 992 997
imp 998 10
* 0 14
= 374 1000
imp 1001 10
all 1002
imp 1003 10
* 0 2
= 6 1005
imp 1006 442
imp 1007 10
imp 1008 10
all 1009
imp 1010 10
imp 411 1011
imp 1004 1012
imp 999 1013
all 1014
all 1015
all 1016
= 2 82
imp 183 1018
+ 619 2
= 1020 0
imp 1021 10
imp 194 1022
imp 1023 10
imp 1024 10
all 1025
imp 1026 10
imp 190 1027
imp 1028 10
imp 1019 1029
imp 1030 10
= 208 0
imp 1032 10
all 1033
imp 1034 10
imp 1035 407
imp 407 1035
imp 1037 10
imp 1036 1038
imp 1039 10
imp 1031 1040
all 1041
all 1042
all 1043
= 374 33
imp 1045 10
all 1046
imp 1047 10
= 2 26
imp 515 1049
imp 1048 1050
all 1051
imp 1052 10
imp 752 1053
imp 1054 10
imp 686 10
* 4 2
= 1057 107
imp 1058 10
all 1059
imp 1060 10
imp 686 184
= 186 4
imp 1063 10
all 1064
imp 1065 10
= 32 107
imp 1067 10
all 1068
imp 1069 10
* 4 0
+ 1071 2
= 1072 107
imp 1073 10
imp 1070 1074
imp 1075 10
imp 1076 10
all 1077
imp 1078 10
imp 1066 1079
imp 1080 10
imp 1062 1081
imp 1082 10
imp 686 183
* 4 14
+ 1085 2
* 26 107
= 1086 1087
imp 1088 10
imp 1070 1089
imp 1090 10
imp 1091 10
all 1092
imp 1093 10
imp 1066 1094
imp 1095 10
imp 1084 1096
imp 1097 10
* 107 0
= 1099 82
imp 1100 1018
* 26 4
= 186 1102
imp 1103 10
all 1104
imp 1105 10
* 33 107
= 32 1107
imp 1108 10
all 1109
imp 1110 10
* 1102 6
+ 1112 2
= 1113 1087
imp 1114 10
imp 1111 1115
imp 1116 10
imp 1117 10
all 1118
imp 1119 10
imp 1106 1120
imp 1121 10
imp 1101 1122
imp 1123 10
* 107 14
= 6 1125
imp 526 10
imp 1126 1127
imp 1128 10
imp 1124 1129
imp 1098 1130
imp 1083 1131
imp 1061 1132
imp 1056 1133
imp 1055 1134
all 1135
all 1136
all 1137
all 1138
all 1139
all 1140
= 85 4
imp 1142 10
all 1143
imp 1144 10
= 2 4
imp 515 1146
imp 847 1147
all 1148
imp 1149 10
imp 1145 1150
imp 1151 10
= 1057 0
imp 1153 10
all 1154
imp 1155 10
imp 1156 10
imp 378 514
imp 847 1158
all 1159
imp 410 514
imp 847 1161
all 1162
imp 1163 10
imp 1160 1164
imp 1165 10
imp 1031 1166
imp 1035 1167
imp 1157 1168
imp 1152 1169
all 1170
all 1171
all 1172
all 1173
imp 1174 10
imp 1141 1175
imp 1176 10
imp 1177 10
imp 1044 1178
imp 1179 10
imp 1180 10
imp 1017 1181
imp 1182 10
imp 1183 10
imp 988 1184
imp 1185 10
imp 488 522
imp 410 1187
imp 401 1188
all 1189
all 1190
imp 580 442
imp 401 1192
all 1193
imp 580 411
imp 401 1195
all 1196
imp 1194 1197
imp 410 1198
all 1199
all 1200
all 1201
+ 402 2
= 1203 6
imp 1204 10
all 1205
imp 1206 10
+ 392 83
= 6 1208
imp 1209 10
all 1210
imp 1211 10
+ 14 84
= 32 1213
imp 1214 10
all 1215
imp 1216 10
imp 1217 442
imp 401 1218
all 1219
imp 411 1220
imp 488 1221
imp 1212 1222
imp 1207 1223
all 1224
all 1225
= 619 0
= 1005 14
imp 1228 10
all 1229
imp 1230 10
imp 1231 10
* 477 2
= 1233 4
imp 1234 10
all 1235
imp 1236 10
= 1233 14
imp 1238 10
all 1239
imp 1240 10
imp 1237 1241
imp 1232 1242
imp 1227 1243
imp 522 1244
imp 999 1245
all 1246
all 1247
all 1248
all 1249
imp 183 10
= 1233 0
imp 1252 10
all 1253
imp 1254 10
imp 1255 10
imp 522 1256
all 1257
imp 488 1258
imp 481 1259
imp 1251 1260
all 1261
all 1262
imp 1257 10
imp 1264 10
all 1265
imp 1266 10
imp 1241 1267
imp 515 1268
all 1269
all 1270
imp 184 1018
* 0 6
+ 1273 2
= 1274 14
imp 1275 10
imp 580 1276
imp 1277 10
imp 1278 10
all 1279
imp 1280 10
imp 618 1281
imp 1282 10
imp 1272 1283
imp 1284 10
imp 1285 209
imp 1231 1286
all 1287
all 1288
all 1289
= 374 84
imp 1291 10
all 1292
imp 1293 10
= 2 84
imp 515 1295
imp 1294 1296
all 1297
imp 1298 10
imp 420 1299
imp 1300 10
imp 212 271
imp 271 212
imp 1303 10
imp 1302 1304
imp 1305 10
imp 522 1306
imp 532 1307
all 1308
all 1309
imp 1310 10
imp 1301 1311
imp 1312 10
imp 1313 10
imp 1290 1314
imp 1315 10
imp 1316 10
imp 1271 1317
imp 1318 10
imp 1319 10
imp 1263 1320
imp 1321 10
imp 1322 10
imp 1250 1323
imp 1324 10
imp 1325 10
imp 1226 1326
imp 1327 10
imp 1328 10
imp 1202 1329
imp 1330 10
imp 1331 10
imp 416 1332
imp 1333 10
imp 1334 10
imp 1191 1335
imp 1336 10
imp 1241 10
imp 522 1338
all 1339
imp 522 1340
all 1341
= 1233 1000
imp 1343 10
all 1344
imp 1345 10
imp 1346 10
imp 522 1347
all 1348
imp 378 1161
all 1350
imp 1340 10
imp 1258 1352
imp 1353 10
imp 1354 10
imp 1351 1355
imp 1356 10
imp 1349 1357
imp 1357 1349
imp 1359 10
imp 1358 1360
imp 1361 10
all 1362
all 1363
= 14 83
imp 1365 10
imp 1237 10
imp 522 1367
all 1368
= 6 83
imp 1370 10
imp 1369 1371
imp 1372 10
imp 1340 1373
imp 1373 1340
imp 1375 10
imp 1374 1376
imp 1377 10
imp 675 1378
imp 1251 1379
imp 1366 1380
all 1381
all 1382
all 1383
+ 6 2
= 1385 14
imp 1386 10
all 1387
imp 1388 10
imp 1389 10
imp 1255 1390
imp 1391 10
imp 1392 10
imp 522 1393
imp 1394 10
imp 1395 10
all 1396
imp 1397 10
imp 1241 1398
imp 401 1399
all 1400
all 1401
imp 680 10
imp 1402 1403
imp 1404 10
imp 1405 10
imp 1384 1406
imp 1407 10
imp 1408 10
imp 1364 1409
imp 1410 10
imp 1411 10
imp 1342 1412
imp 1413 10
imp 1414 10
imp 1337 1415
imp 1416 10
imp 1301 10
imp 625 1418
imp 1419 10
imp 1420 10
imp 614 1421
imp 1422 10
imp 1423 10
imp 525 1424
imp 1425 10
imp 1426 10
imp 507 1427
imp 1428 10
imp 1429 10
imp 472 1430
imp 1431 10
imp 1432 10
imp 435 1433
imp 1434 10
imp 1435 10
imp 416 1436
imp 1437 10
imp 1438 10
imp 391 1439
imp 1440 10
imp 1441 10
imp 283 1442
imp 1443 10
imp 1444 10
imp 81 1445
imp 1446 10
= 84 82
+ 14 83
= 6 1449
imp 1448 1450
= 186 84
imp 1452 10
all 1453
imp 1454 10
= 25 84
imp 1456 10
all 1457
imp 1458 10
+ 392 14
+ 0 83
= 1460 1461
imp 1462 10
all 1463
imp 1464 10
imp 1465 10
imp 1459 1466
imp 1467 10
imp 1455 1468
imp 1469 10
imp 1451 1470
imp 1471 10
imp 1448 526
+ 392 6
= 1474 0
imp 1475 10
all 1476
imp 1477 10
imp 1478 10
imp 424 1479
imp 1480 10
imp 1455 1481
imp 1482 10
imp 1473 1483
imp 1484 10
= 1385 83
imp 1485 1486
imp 1472 1487
all 1488
all 1489
all 1490
imp 1491 10
imp 1447 1492
imp 1493 10
imp 1494 10
imp 1417 1495
imp 1496 10
imp 1497 10
imp 1186 1498
imp 1499 10"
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
imp 1813 1832
all 2932
all 2933
imp 944 89
imp 1813 2935
imp 2935 1813
imp 2937 89
imp 2936 2938
imp 2939 89
imp 1405 2940
all 2941
all 2942
= 5 268
imp 2944 1170
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 1126 2949
imp 1836 2950
imp 1867 2951
all 2952
all 2953
all 2954
imp 2786 295
imp 295 2786
imp 2957 89
imp 2956 2958
imp 2959 89
imp 1682 2960
all 2961
all 2962
all 2963
= 59 549
imp 2965 89
all 2966
imp 2967 89
= 1 542
imp 1204 2969
imp 2968 2970
all 2971
imp 2972 89
imp 2717 2973
imp 2974 89
= 1620 394
imp 2976 89
all 2977
imp 2978 89
+ 751 1
= 2980 394
imp 2981 89
imp 760 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 389 2987
imp 2988 89
imp 2524 2989
imp 2990 89
imp 1713 781
* 542 394
= 162 2993
imp 2994 89
imp 760 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 389 3000
imp 3001 89
imp 2992 3002
imp 3003 89
= 2326 0
imp 3005 206
* 542 142
= 246 3007
imp 3008 89
all 3009
imp 3010 89
* 549 394
= 7 3012
imp 3013 89
all 3014
imp 3015 89
* 3007 5
+ 3017 1
= 3018 2993
imp 3019 89
imp 3016 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3011 3025
imp 3026 89
imp 3006 3027
imp 3028 89
* 394 17
= 5 3030
imp 1399 89
imp 3031 3032
imp 3033 89
imp 3029 3034
imp 3004 3035
imp 2991 3036
imp 2979 3037
imp 2560 3038
imp 2975 3039
all 3040
all 3041
all 3042
all 3043
all 3044
all 3045
= 1 142
imp 1204 3047
imp 398 3048
all 3049
imp 3050 89
imp 2598 3051
imp 3052 89
imp 1645 89
imp 398 1830
all 3055
imp 398 1811
all 3057
imp 3058 89
imp 3056 3059
imp 3060 89
imp 1682 3061
imp 2786 3062
imp 3054 3063
imp 3053 3064
all 3065
all 3066
all 3067
all 3068
imp 3069 89
imp 3046 3070
imp 3071 89
imp 3072 89
imp 2964 3073
imp 3074 89
imp 3075 89
imp 2955 3076
imp 3077 89
imp 3078 89
imp 2931 3079
imp 3080 89
imp 1417 1211
imp 298 3082
imp 1120 3083
all 3084
all 3085
imp 786 1170
imp 1120 3087
all 3088
imp 786 1126
imp 1120 3090
all 3091
imp 3089 3092
imp 298 3093
all 3094
all 3095
all 3096
+ 1121 1
= 3098 5
imp 3099 89
all 3100
imp 3101 89
+ 1111 51
= 5 3103
imp 3104 89
all 3105
imp 3106 89
+ 17 845
= 7 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 1170
imp 1120 3113
all 3114
imp 1126 3115
imp 1417 3116
imp 3107 3117
imp 3102 3118
all 3119
all 3120
imp 527 1811
all 3122
imp 1813 3123
imp 272 3124
all 3125
all 3126
all 3127
= 59 751
imp 3129 89
all 3130
imp 3131 89
imp 3132 1811
all 3133
imp 1813 89
imp 3123 3135
imp 3136 89
imp 3134 3137
imp 3137 3134
imp 3139 89
imp 3138 3140
imp 3141 89
all 3142
all 3143
all 3144
= 69 127
* 369 1
= 3147 142
imp 3148 89
all 3149
imp 3150 89
= 3147 17
imp 3152 89
all 3153
imp 3154 89
imp 3151 3155
imp 1868 3156
imp 3146 3157
imp 1211 3158
imp 1867 3159
all 3160
all 3161
all 3162
all 3163
imp 1211 1120
all 3165
= 3147 127
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 1211 3171
all 3172
imp 1417 3173
imp 1414 3174
imp 1340 3175
all 3176
all 3177
= 59 845
imp 3179 89
all 3180
imp 3181 89
= 1 845
imp 1204 3183
imp 3182 3184
all 3185
imp 3186 89
imp 1135 3187
imp 3188 89
imp 1211 1126
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 1204 3194
all 3195
imp 3194 1204
imp 3197 89
imp 3195 3198
imp 3199 89
all 3200
imp 3172 89
imp 3202 89
all 3203
imp 3204 89
imp 3155 3205
imp 1204 3206
all 3207
all 3208
imp 1211 259
all 3210
imp 3155 89
imp 1211 3212
all 3213
imp 1211 3214
all 3215
imp 276 89
imp 2648 3217
imp 1868 3218
imp 1867 3219
all 3220
all 3221
all 3222
imp 527 1830
all 3224
imp 3225 1812
all 3226
all 3227
all 3228
= 3147 378
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 1211 3234
all 3235
imp 3214 89
imp 3173 3237
imp 3238 89
imp 3239 89
imp 1813 3240
imp 3241 89
imp 3236 3242
imp 3242 3236
imp 3244 89
imp 3243 3245
imp 3246 89
all 3247
all 3248
= 184 51
imp 3250 89
all 3251
imp 3252 89
imp 3253 1990
all 3254
all 3255
s 1174
= 695 3257
imp 3258 89
all 3259
imp 3260 89
* 1 3257
+ 3262 127
= 17 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 3261 3268
imp 3269 89
imp 3270 89
imp 3256 3271
imp 3272 89
imp 3273 89
imp 1966 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
all 3282
= 17 51
imp 3284 89
imp 3151 89
imp 1211 3286
all 3287
imp 3288 1202
imp 3289 89
imp 3214 3290
imp 3290 3214
imp 3292 89
imp 3291 3293
imp 3294 89
imp 2077 3295
imp 1340 3296
imp 3285 3297
all 3298
all 3299
all 3300
imp 219 89
imp 3170 3302
imp 3303 89
imp 3304 89
imp 1211 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3155 3310
imp 1120 3311
all 3312
all 3313
imp 1886 89
imp 3189 3315
imp 3316 89
imp 3317 89
imp 844 3318
imp 3319 89
imp 3320 89
imp 3209 3321
imp 3322 89
imp 3323 89
imp 3178 3324
imp 3325 89
imp 3326 89
imp 3164 3327
imp 3328 89
imp 3329 89
imp 3121 3330
imp 3331 89
imp 3332 89
imp 3097 3333
imp 3334 89
imp 3335 89
imp 1131 3336
imp 3337 89
imp 3338 89
imp 3086 3339
imp 3340 89
imp 2125 89
imp 3314 3342
imp 3343 89
imp 3344 89
imp 3301 3345
imp 3346 89
imp 3347 89
imp 3249 3348
imp 3349 89
imp 3350 89
imp 3216 3351
imp 3352 89
imp 3353 89
imp 3341 3354
imp 3355 89
imp 3189 89
imp 1951 3357
imp 3358 89
imp 3359 89
imp 1945 3360
imp 3361 89
imp 3362 89
imp 1463 3363
imp 3364 89
imp 3365 89
imp 1442 3366
imp 3367 89
imp 3368 89
imp 1200 3369
imp 3370 89
imp 3371 89
imp 1150 3372
imp 3373 89
imp 3374 89
imp 1131 3375
imp 3376 89
imp 3377 89
imp 1110 3378
imp 3379 89
imp 3380 89
imp 1013 3381
imp 3382 89
imp 3383 89
imp 746 3384
imp 3385 89
+ 127 17
= 3387 8
imp 768 3388
imp 767 3389
all 3390
all 3391
all 3392
all 3393
= 845 0
imp 3395 1205
= 246 845
imp 3397 89
all 3398
imp 3399 89
+ 1111 5
= 3401 17
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 1139 3406
imp 3407 89
imp 3400 3408
imp 3409 89
imp 3396 3410
imp 3411 89
imp 207 1203
imp 3412 3413
all 3414
all 3415
+ 1 1
= 5 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 1115
imp 1115 3421
imp 3423 89
imp 3422 3424
imp 3425 89
all 3426
+ 17 142
+ 3428 1586
+ 17 127
+ 3430 1588
= 3429 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 1596
all 3439
all 3440
all 3441
all 3442
imp 1596 3438
all 3444
all 3445
all 3446
all 3447
+ 3387 1620
= 1619 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 1154
imp 1154 3456
imp 3458 89
imp 3457 3459
imp 3460 89
all 3461
all 3462
all 3463
+ 3430 1
= 3465 5
imp 3466 89
all 3467
imp 3468 89
imp 201 3469
imp 1628 3470
all 3471
all 3472
all 3473
+ 5 127
= 184 3475
imp 3476 89
all 3477
imp 3478 89
imp 3479 123
imp 1628 3480
all 3481
all 3482
all 3483
imp 453 119
imp 2029 3485
imp 1628 3486
all 3487
all 3488
all 3489
+ 17 268
= 1574 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
all 3498
all 3499
* 0 5
+ 127 3501
+ 17 48
= 3502 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 119
imp 119 3510
imp 3512 89
imp 3511 3513
imp 3514 89
all 3515
all 3516
= 5 127
imp 2675 3518
= 246 394
imp 3520 89
all 3521
imp 3522 89
+ 1588 17
= 3524 142
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
imp 541 3529
imp 3530 89
imp 3523 3531
imp 3532 89
imp 3519 3533
imp 3534 89
imp 2675 1399
+ 1588 5
= 3537 127
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 760 3542
imp 3543 89
imp 3523 3544
imp 3545 89
imp 3536 3546
imp 3547 89
* 542 5
+ 394 3549
+ 142 2719
= 3550 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 119
imp 119 3558
imp 3560 89
imp 3559 3561
imp 3562 89
imp 3548 3563
imp 3535 3564
all 3565
all 3566
all 3567
all 3568
all 3569
imp 780 3518
+ 268 17
= 3572 142
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 2029 3577
imp 3578 89
imp 523 3579
imp 3580 89
imp 3571 3581
imp 3582 89
imp 1514 119
imp 3583 3584
all 3585
all 3586
all 3587
all 3588
= 1521 0
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
imp 409 3594
imp 3595 89
imp 255 3596
imp 3597 89
imp 1678 3598
imp 3599 89
imp 3600 206
all 3601
all 3602
imp 206 2786
imp 2786 206
imp 3605 89
imp 3604 3606
imp 3607 89
imp 1532 3608
all 3609
all 3610
all 3611
+ 142 69
+ 127 70
= 3613 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 781 1501
= 1521 142
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 409 3627
imp 3628 89
imp 255 3629
imp 3630 89
imp 3622 3631
imp 3632 89
imp 3633 1399
all 3634
imp 201 3635
imp 3621 3636
all 3637
all 3638
all 3639
imp 3412 206
all 3641
imp 3421 3642
imp 3642 3421
imp 3644 89
imp 3643 3645
imp 3646 89
all 3647
imp 3421 89
imp 3412 1203
all 3650
imp 3649 3651
imp 3651 3649
imp 3653 89
imp 3652 3654
imp 3655 89
all 3656
= 51 3417
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
+ 127 1174
+ 17 1111
= 3663 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
= 17 3417
imp 3672 89
all 3673
imp 3674 89
imp 3675 3421
imp 3421 3675
imp 3677 89
imp 3676 3678
imp 3679 89
imp 3671 3680
imp 3680 3671
imp 3682 89
imp 3681 3683
imp 3684 89
all 3685
all 3686
+ 148 1586
+ 3387 1588
= 3688 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 1596
all 3697
all 3698
all 3699
all 3700
imp 1596 3696
all 3702
all 3703
all 3704
all 3705
= 18 3417
imp 3707 89
all 3708
imp 3709 89
imp 3710 3680
imp 3680 3710
imp 3712 89
imp 3711 3713
imp 3714 89
all 3715
all 3716
+ 5 51
= 3718 3417
imp 3719 89
all 3720
imp 3721 89
imp 3722 3649
imp 3649 3722
imp 3724 89
imp 3723 3725
imp 3726 89
all 3727
imp 3395 1714
= 184 845
imp 3730 89
all 3731
imp 3732 89
+ 1111 17
= 3734 127
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3733 3739
imp 3740 89
imp 3400 3741
imp 3742 89
imp 3729 3743
imp 3744 89
+ 17 51
= 1 3746
imp 3395 3747
+ 127 51
= 3401 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 1139 3754
imp 3755 89
imp 3400 3756
imp 3757 89
imp 3748 3758
imp 3759 89
= 8 51
imp 3760 3761
imp 3745 3762
all 3763
all 3764
all 3765
= 5 3746
imp 3395 3767
= 3734 3749
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 3733 3773
imp 3774 89
imp 3400 3775
imp 3776 89
imp 3768 3777
imp 3778 89
imp 3395 1399
= 3401 127
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 1139 3785
imp 3786 89
imp 3400 3787
imp 3788 89
imp 3780 3789
imp 3790 89
imp 3791 3761
imp 3779 3792
all 3793
all 3794
all 3795
imp 3796 89
imp 3386 3797
imp 3798 89
imp 3799 89
imp 3356 3800
imp 3801 89
hyp
mp 3081 3803 3803
mp 3802 3804 3803
intro 3805
intro 3806
mp 3356 3803 3803
mp 3386 3803 3803
mp 3796 3809 3803
intro 3810
mp 3799 3808 3811
intro 3812
mp 3802 3807 3813
intro 3814
= 18 1
imp 3395 3518
= 3734 142
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3733 3822
imp 3823 89
imp 3400 3824
imp 3825 89
imp 3817 3826
imp 3827 89
= 1 3749
imp 3395 3829
+ 142 51
= 3401 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 1139 3836
imp 3837 89
imp 3400 3838
imp 3839 89
imp 3830 3840
imp 3841 89
imp 3842 3761
imp 3828 3843
= 5 142
imp 3395 3845
= 3734 394
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 3733 3851
imp 3852 89
imp 3400 3853
imp 3854 89
imp 3846 3855
imp 3856 89
= 1 3831
imp 3395 3858
+ 394 51
= 3401 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 1139 3865
imp 3866 89
imp 3400 3867
imp 3868 89
imp 3859 3869
imp 3870 89
imp 3871 3761
imp 3857 3872
all 3873
spec 3765 17 3803
spec 3874 1 3875
spec 3844 5 3876
mp 3791 3877 3803
mp 3779 3878 3803
= 25 42
spec 15 5 3803
spec 3880 1 3881
subst 3816 13 51 3879 3882
intro 3883
intro 3884
gen 3885
gen 3886
gen 3887
mp 3796 3815 3888
intro 3889
= 127 3417
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
+ 51 0
add0 51
law 3897
= 18 246
imp 119 3899
imp 3284 3900
= 142 5
= 148 8
imp 768 3903
imp 3902 3904
all 3905
all 3906
spec 3393 5 3803
spec 3907 1 3908
spec 3391 51 3909
spec 3901 0 3910
imp 3395 1501
= 3401 142
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 1139 3917
imp 3918 89
imp 3400 3919
imp 3920 89
imp 3912 3921
imp 3922 89
imp 3923 1203
all 3924
imp 3895 3925
imp 3925 3895
imp 3927 89
imp 3926 3928
spec 3656 17 3803
mp 3926 3803 3803
intro 3931
intro 3932
mp 3929 3930 3933
intro 3934
dne 3935
mp 3895 3936 3803
spec 3924 5 3937
mp 3745 3938 3803
mp 1201 3911 3939
imp 3842 206
= 3749 3417
imp 3942 89
all 3943
imp 3944 89
all 3941
imp 3945 3946
imp 3946 3945
imp 3948 89
imp 3947 3949
spec 3647 3746 3803
mp 3947 3803 3803
intro 3952
intro 3953
mp 3950 3951 3954
intro 3955
dne 3956
imp 3945 3895
imp 3895 3945
imp 3959 89
imp 3958 3960
spec 3727 17 3803
mp 3959 3803 3803
intro 3963
intro 3964
mp 3961 3962 3965
intro 3966
dne 3967
mp 3895 3968 3803
mp 3945 3957 3969
spec 3941 1 3970
mp 3760 3971 3803
mp 206 3940 3972
subst 3816 3896 51 3898 3973
mp 3761 3803 3974
intro 3975
+ 0 51
spec 3 51 3803
= 18 2
imp 119 3979
imp 780 3980
spec 3391 0 3909
spec 3981 51 3982
imp 3923 206
all 3984
imp 3894 3985
imp 3985 3894
imp 3987 89
imp 3986 3988
spec 3647 17 3803
mp 3986 3803 3803
intro 3991
intro 3992
mp 3989 3990 3993
intro 3994
dne 3995
mp 3894 3996 3803
spec 3984 5 3997
mp 3745 3998 3803
mp 781 3983 3999
imp 3842 1203
imp 3945 89
all 4001
imp 4002 4003
imp 4003 4002
imp 4005 89
imp 4004 4006
spec 3656 3746 3803
mp 4004 3803 3803
intro 4009
intro 4010
mp 4007 4008 4011
intro 4012
dne 4013
mp 3958 3803 3803
intro 4015
intro 4016
mp 3961 3962 4017
intro 4018
dne 4019
mp 3945 4020 3803
mp 3894 4021 3803
intro 4022
mp 4002 4014 4023
spec 4001 1 4024
mp 3760 4025 3803
mp 1203 4000 4026
subst 3816 3977 51 3978 4027
mp 3761 3803 4028
intro 4029
mp 3895 3976 4030
intro 4031
dne 4032
intro 4033
intro 4034
gen 4035
gen 4036
gen 4037
mp 3766 3890 4038
intro 4039
imp 3421 3661
imp 3661 3421
imp 4042 89
imp 4041 4043
imp 4044 89
imp 3722 4045
imp 4045 3722
imp 4047 89
imp 4046 4048
spec 3716 1 3803
spec 3715 51 4050
mp 4046 3803 3803
intro 4052
intro 4053
mp 4049 4051 4054
intro 4055
dne 4056
mp 3722 4057 3803
mp 4041 3803 3803
intro 4059
intro 4060
mp 4044 4058 4061
intro 4062
dne 4063
mp 3421 4064 3803
mp 3661 3803 4065
intro 4066
intro 4067
mp 3723 3803 4068
mp 4047 3803 3803
intro 4070
intro 4071
mp 4049 4051 4072
intro 4073
dne 4074
mp 3421 3803 3803
intro 4076
dne 4077
intro 4078
mp 4041 3803 4079
mp 3661 3803 3803
intro 4081
dne 4082
intro 4083
mp 4042 4080 4084
intro 4085
mp 4045 4075 4086
intro 4087
mp 3724 4069 4088
intro 4089
gen 4090
mp 3728 4040 4091
intro 4092
+ 142 1174
= 4094 3664
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 3894 3421
imp 3421 3894
imp 4103 89
imp 4102 4104
imp 4105 89
imp 4101 4106
imp 4106 4101
imp 4108 89
imp 4107 4109
imp 4110 89
spec 3686 5 3803
spec 4111 1 4112
mp 3681 3803 3803
intro 4114
intro 4115
mp 3684 4113 4116
intro 4117
dne 4118
+ 3387 1174
+ 17 17
+ 4121 1111
= 4120 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
+ 148 1174
+ 3387 1111
= 4130 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
+ 127 1111
= 4094 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4138 4146
+ 394 17
+ 4148 1174
= 4149 4131
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
+ 394 1174
= 4157 4139
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4156 4164
all 4165
all 4147
all 4167
spec 3700 845 3803
spec 4168 5 4169
spec 4166 1 4170
spec 4147 1 4171
+ 0 1174
= 4173 4122
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
+ 0 1111
= 4120 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
+ 142 127
+ 4189 1174
= 4190 4181
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
= 4173 3664
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
= 4190 3664
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4204 4211
imp 4197 4212
+ 394 142
+ 4214 1174
= 4215 4139
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
= 4215 3664
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 3671 4229
imp 4222 4230
all 4231
imp 3671 4101
imp 4146 4233
all 4234
all 4235
spec 1617 845 3803
spec 4236 8 4237
spec 4232 0 4238
spec 4213 3417 4239
= 1111 18
imp 4241 89
all 4242
imp 4243 89
+ 17 1174
= 4245 4181
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 1115 4252
spec 1653 845 3803
spec 4253 8 4254
imp 3710 4244
imp 4244 3710
imp 4257 89
imp 4256 4258
spec 3426 8 3803
mp 4256 3803 3803
intro 4261
intro 4262
mp 4259 4260 4263
intro 4264
dne 4265
mp 3710 4266 3803
mp 4244 4255 4267
mp 4188 4240 4268
+ 4121 1174
= 4270 4181
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
+ 127 127
+ 4278 1174
= 4279 3664
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
+ 4278 1111
= 4245 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4286 4294
= 4245 4139
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 3671 4302
all 4303
spec 1640 845 3803
spec 4304 3417 4305
spec 4295 0 4306
+ 5 5
= 1111 4308
imp 4309 89
all 4310
imp 4311 89
spec 4253 3417 4254
= 4308 3417
imp 4314 89
all 4315
imp 4316 89
imp 4317 4312
imp 4312 4317
imp 4319 89
imp 4318 4320
spec 3426 3417 3803
mp 4318 3803 3803
intro 4323
intro 4324
mp 4321 4322 4325
intro 4326
dne 4327
= 3417 3417
spec 4315 1 3803
refl 3417
law 4331
mp 4329 4330 4332
intro 4333
mp 4317 4328 4334
mp 4312 4313 4335
mp 4277 4307 4336
mp 4180 4269 4337
mp 4129 4172 4338
mp 3671 4119 4339
intro 4340
mp 3711 3803 4341
mp 4257 3803 3803
intro 4343
intro 4344
mp 4259 4260 4345
intro 4346
dne 4347
imp 4252 1115
spec 1584 845 3803
spec 4349 8 4350
= 4190 4287
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4286 4211
imp 4358 4359
spec 4232 3417 4238
spec 4360 0 4361
imp 4146 4138
imp 4164 4156
all 4364
all 4363
all 4366
spec 3705 845 3803
spec 4367 5 4368
spec 4365 1 4369
spec 4363 1 4370
mp 3682 3803 3803
intro 4372
intro 4373
mp 3684 4113 4374
intro 4375
dne 4376
mp 3680 4377 3803
mp 3671 4371 4378
mp 4129 4362 4379
mp 4277 4380 4336
mp 4188 4351 4381
mp 4244 4348 4382
intro 4383
mp 3712 4342 4384
intro 4385
gen 4386
gen 4387
mp 3717 4093 4388
intro 4389
+ 394 127
+ 4391 3549
+ 4189 2719
= 4392 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
* 549 5
+ 2329 4401
* 549 1
+ 4214 4403
= 4402 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
* 542 17
+ 4391 4412
= 4413 4393
imp 4414 89
all 4415
imp 4416 89
spec 4409 5 3803
spec 4415 1 3803
= 4413 1
+ 1587 17
+ 394 4412
+ 4422 127
= 4423 1
+ 1589 17
+ 142 3549
+ 4426 127
= 4427 1
* 1 394
+ 4429 3430
+ 4189 3549
= 1 4431
= 4431 1
+ 3430 4429
+ 127 142
+ 4435 2126
= 4436 1
+ 4429 127
+ 17 4438
+ 2126 1
+ 127 4440
+ 2126 128
= 4441 4442
+ 142 8
+ 5 143
= 4444 4445
all 4446
spec 34 17 3803
spec 4447 4429 4448
spec 4443 127 4449
+ 127 4429
+ 17 4451
+ 142 2126
+ 127 4453
= 4454 128
+ 1 142
= 143 4456
spec 15 127 3803
spec 4457 4429 4458
refl 4452
law 4460
subst 4455 4451 4438 4459 4461
+ 4435 1
+ 127 143
= 4463 4464
+ 142 5
+ 4466 1
= 4467 4444
all 4468
spec 23 17 3803
spec 4469 127 4470
spec 4465 4429 4471
subst 4437 4452 4439 4462 4472
subst 4437 4439 4430 4450 4473
+ 4435 3549
= 4475 4463
* 1 542
= 2719 4477
spec 66 394 3803
spec 4478 1 4479
refl 3431
law 4481
subst 4476 1588 4429 4480 4482
+ 1 3549
= 4431 4484
spec 4457 17 4458
refl 3689
law 4487
subst 4485 3387 3430 4486 4488
subst 4433 3431 4434 4483 4489
subst 4433 4434 4430 4474 4490
subst 4432 3689 4430 4491 4488
+ 4438 17
+ 2126 142
+ 4494 127
= 4495 1
+ 4429 3387
+ 2126 4189
= 4498 4440
refl 4497
law 4500
subst 4499 3387 3430 4486 4501
+ 4494 1
+ 2126 143
= 4503 4504
* 17 549
+ 4506 5
+ 4507 1
+ 4506 8
= 4508 4509
all 4510
spec 23 4429 3803
spec 4511 127 4512
spec 4505 17 4513
subst 4496 4497 4430 4502 4514
+ 1 127
= 4427 4516
= 4426 1
= 4426 143
refl 1589
law 4520
subst 4519 1588 4429 4480 4521
subst 4518 4451 4438 4459 4522
refl 4425
law 4524
subst 4517 1589 4438 4523 4525
subst 4428 4493 4430 4515 4526
subst 4428 4430 3689 4492 4527
= 4423 4516
refl 4421
law 4530
subst 4529 1587 1589 3803 4531
subst 4424 4425 3689 4528 4532
+ 1971 3428
= 1 4423
+ 1971 142
+ 4536 17
* 17 542
+ 4538 394
+ 4539 127
= 4540 1
+ 1971 148
+ 4538 4391
+ 4538 1
= 4543 4544
+ 1 394
= 2518 4546
spec 15 142 3803
spec 4547 17 4548
refl 4542
law 4550
subst 4545 148 3428 4549 4551
+ 4539 1
+ 4538 2518
= 4553 4554
* 127 549
+ 4556 5
+ 4557 1
+ 4556 8
= 4558 4559
all 4560
spec 23 1971 3803
spec 4561 142 4562
spec 4555 17 4563
subst 4541 4542 4534 4552 4564
= 4422 1
+ 142 1971
spec 4547 1971 4548
= 4422 2518
spec 4478 5 4479
refl 1587
law 4571
subst 4569 1586 1971 4570 4572
subst 4566 4567 4536 4568 4573
subst 4529 1587 4536 4574 4531
subst 4424 4537 4534 4565 4575
subst 4535 4421 4534 4576 4531
+ 3428 1971
+ 127 394
+ 4579 4538
= 4580 1
+ 17 4536
+ 127 4544
+ 4538 128
= 4583 4584
spec 4447 1971 4448
spec 4585 142 4586
+ 17 4567
+ 394 4538
+ 127 4589
= 4590 128
refl 4588
law 4592
subst 4591 4567 4536 4568 4593
+ 4579 1
+ 127 2518
= 4595 4596
spec 4469 142 4470
spec 4597 1971 4598
subst 4581 4588 4582 4594 4599
subst 4581 4582 4534 4587 4600
+ 4579 4412
= 4602 4595
refl 3429
law 4604
subst 4603 1586 1971 4570 4605
+ 1 4412
= 4413 4607
refl 3688
law 4609
subst 4608 148 3428 4549 4610
subst 4420 3429 4578 4606 4611
subst 4420 4578 4534 4601 4612
subst 4420 4534 4421 4577 4613
subst 4420 4421 3689 4533 4614
mp 3690 4419 4615
intro 4616
mp 4417 4418 4617
intro 4618
mp 4411 3803 4619
intro 4620
gen 4621
mp 1592 3803 4622
intro 4623
dne 4624
mp 4400 3803 4625
intro 4626
gen 4627
mp 1595 3803 4628
intro 4629
dne 4630
intro 4631
gen 4632
gen 4633
gen 4634
gen 4635
mp 3706 4390 4636
intro 4637
+ 542 4401
+ 394 4403
= 4639 4640
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
= 4422 3551
imp 4648 89
all 4649
imp 4650 89
spec 4645 5 3803
spec 4649 1 3803
+ 17 1587
+ 17 1589
= 4654 4655
+ 1 4422
+ 1 4426
= 4657 4658
= 4422 4426
imp 4659 4660
* 549 127
+ 542 4662
+ 1 4663
= 4664 13
= 4663 5
imp 4665 4666
all 4667
spec 46 1587 3803
spec 4668 1589 4669
spec 4661 17 4670
+ 127 4422
= 4672 1
+ 127 4426
= 1 4674
= 4674 1
= 4674 128
refl 4655
law 4678
subst 4677 1589 4438 4523 4679
subst 4676 4439 4430 4450 4680
subst 4675 4655 4430 4681 4679
subst 4433 4430 4655 4682 4491
subst 4420 3689 4655 4683 3803
= 1 4413
subst 4685 3688 4534 4613 4610
= 4672 128
refl 4654
law 4688
subst 4687 1587 4536 4574 4689
subst 4673 4582 4534 4587 4690
subst 4673 4534 3688 4686 4691
subst 4673 3688 4655 4684 4692
mp 4656 4671 4693
mp 1590 4653 4694
intro 4695
mp 4651 4652 4696
intro 4697
mp 4647 3803 4698
intro 4699
gen 4700
mp 3692 3803 4701
intro 4702
dne 4703
mp 3558 3803 4704
intro 4705
gen 4706
mp 3695 3803 4707
intro 4708
dne 4709
intro 4710
gen 4711
gen 4712
gen 4713
gen 4714
mp 3701 4638 4715
intro 4716
spec 3426 1 3803
mp 3423 3803 3803
intro 4719
intro 4720
mp 3425 4718 4721
intro 4722
dne 4723
spec 4349 1 4350
= 3663 4181
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
+ 142 1111
= 3663 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4101 3671
imp 4740 4741
spec 4236 1 4237
spec 4235 5 4743
spec 4742 0 4744
= 4245 4733
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4101 4752
spec 4304 5 4305
spec 4753 1 4754
mp 3671 4755 3803
mp 4302 4745 4756
spec 4253 5 4254
imp 3675 1185
imp 1185 3675
imp 4760 89
imp 4759 4761
spec 3426 5 3803
mp 4759 3803 3803
intro 4764
intro 4765
mp 4762 4763 4766
intro 4767
dne 4768
mp 3675 4769 3803
mp 1185 4758 4770
mp 4732 4757 4771
mp 4252 4725 4772
mp 1115 4724 4773
intro 4774
mp 3676 3803 4775
mp 4760 3803 3803
intro 4777
intro 4778
mp 4762 4763 4779
intro 4780
dne 4781
spec 4349 5 4350
= 4157 3664
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 3671 4790
imp 4164 4791
all 4792
spec 4236 5 4237
spec 4793 1 4794
spec 4234 0 4795
spec 4304 1 4305
spec 4303 5 4797
mp 4302 4798 4756
mp 3671 4796 4799
spec 4253 1 4254
mp 3422 3803 3803
intro 4802
intro 4803
mp 3425 4718 4804
intro 4805
dne 4806
mp 3421 4807 3803
mp 1115 4801 4808
mp 4252 4800 4809
mp 4732 4783 4810
mp 1185 4782 4811
intro 4812
mp 3677 4776 4813
intro 4814
intro 4815
mp 3681 3803 4816
imp 3675 89
+ 51 1174
= 4819 3664
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
+ 51 1111
= 3663 4827
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
= 4094 4827
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4826 4101
imp 4841 4842
spec 4793 51 4794
spec 4843 1 4844
imp 3791 89
all 4846
imp 3633 89
all 4848
imp 4849 89
spec 1536 5 3803
spec 4850 845 4851
spec 3924 1 3937
mp 3791 4853 3803
spec 4303 17 4797
+ 394 1111
= 4245 4856
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 3923 4863
imp 781 3047
= 1521 394
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 409 4870
imp 4871 89
imp 255 4872
imp 4873 89
imp 4865 4874
imp 4875 89
+ 542 268
= 1574 4877
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4876 4884
all 4885
spec 1711 17 3803
spec 4886 845 4887
spec 4864 1 4888
mp 3791 4889 3803
mp 4752 4855 4890
subst 4790 1 51 4854 4891
mp 4841 3803 4892
intro 4893
gen 4894
mp 4847 4852 4895
intro 4896
dne 4897
mp 4834 4845 4898
= 4245 4827
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
spec 4303 51 4797
imp 3412 89
all 4908
spec 1536 1 3803
spec 1535 845 4910
imp 3791 1203
all 4912
imp 4818 4913
imp 4913 4818
imp 4915 89
imp 4914 4916
spec 3656 5 3803
mp 4914 3803 3803
intro 4919
intro 4920
mp 4917 4918 4921
intro 4922
dne 4923
imp 3894 3675
imp 3675 3894
imp 4926 89
imp 4925 4927
mp 4926 3803 3803
intro 4929
intro 4930
mp 4928 3803 4931
intro 4932
dne 4933
mp 3675 4934 3803
mp 3894 3803 4935
intro 4936
mp 4818 4924 4937
spec 4912 1 4938
mp 3412 4939 3803
imp 3791 4752
+ 394 268
= 1574 4942
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 3633 4949
all 4950
spec 1711 5 3803
spec 4951 845 4952
spec 4941 1 4953
mp 3412 4954 3803
mp 4302 4798 4955
subst 4101 1 51 4940 4956
mp 4834 3803 4957
intro 4958
gen 4959
mp 4909 4911 4960
intro 4961
dne 4962
mp 4906 4907 4963
mp 4826 4899 4964
mp 3671 3803 4965
intro 4966
= 4094 4181
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4204 4101
imp 4974 4975
spec 4793 0 4794
spec 4976 1 4977
mp 4732 4978 4771
spec 4303 0 4797
mp 3676 3803 3803
intro 4981
intro 4982
mp 3679 3803 4983
intro 4984
dne 4985
mp 3675 4986 3803
mp 3421 4807 4987
mp 1115 4801 4988
mp 4252 4980 4989
mp 4204 4979 4990
mp 3671 3803 4991
intro 4992
mp 4818 4967 4993
intro 4994
dne 4995
intro 4996
mp 3682 4817 4997
intro 4998
gen 4999
gen 5000
mp 3687 4717 5001
intro 5002
imp 3395 1203
= 3401 51
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 1139 5009
imp 5010 89
imp 3400 5011
imp 5012 89
imp 5004 5013
imp 5014 89
imp 5015 1203
all 5016
imp 3662 5017
imp 5017 3662
imp 5019 89
imp 5018 5020
spec 3656 51 3803
mp 5019 3803 3803
intro 5023
intro 5024
mp 5021 5022 5025
intro 5026
dne 5027
= 4819 4827
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
+ 51 69
+ 51 70
= 5036 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 781 1203
= 1521 51
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 409 5050
imp 5051 89
imp 255 5052
imp 5053 89
imp 5045 5054
imp 5055 89
imp 5056 1203
all 5057
imp 1120 5058
imp 5044 5059
= 5036 3614
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5056 1399
all 5068
imp 201 5069
imp 5067 5070
all 5071
spec 3639 51 3803
spec 5072 51 5073
spec 5060 845 5074
= 4245 3664
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
spec 3499 845 3803
spec 5082 51 5083
mp 5035 5075 5084
+ 845 0
= 5086 845
spec 1133 0 3803
= 5086 1
+ 51 51
= 1 5090
= 5090 1
s 3896
= 5093 208
refl 5093
law 5095
subst 5094 3896 51 3898 5096
addS 51 0
law 5098
subst 5092 5093 845 5097 5099
refl 5090
law 5101
subst 5091 5090 845 5100 5102
refl 845
law 5104
subst 3183 845 5090 5103 5105
+ 5090 0
add0 5090
law 5108
+ 1 0
= 5086 5110
refl 5086
law 5112
subst 5111 845 5090 5103 5113
subst 5089 5107 5090 5109 5114
subst 5089 5090 845 5106 5115
mp 5087 5088 5116
intro 5117
mp 1135 5085 5118
mp 5017 5028 5119
mp 3662 5003 5120
intro 5121
imp 3791 3413
spec 3415 5 3803
spec 5123 1 5124
mp 3412 5125 3803
imp 206 1185
imp 1185 206
imp 5128 89
imp 5127 5129
= 1111 127
imp 5131 89
all 5132
imp 5133 89
imp 206 5134
imp 5134 206
imp 5136 89
imp 5135 5137
imp 5138 89
imp 3791 5139
imp 206 2806
imp 2806 206
imp 5142 89
imp 5141 5143
imp 5144 89
imp 3633 5145
all 5146
spec 3611 5 3803
spec 5147 845 5148
spec 5140 1 5149
mp 3412 5150 3803
mp 5127 3803 3803
intro 5152
intro 5153
mp 5130 5151 5154
intro 5155
dne 5156
mp 206 5157 3803
mp 1185 4782 5158
mp 3675 3803 5159
intro 5160
mp 207 5126 5161
intro 5162
gen 5163
intro 5164
mp 3652 3803 5165
= 0 51
= 246 51
imp 5168 89
all 5169
imp 5170 89
= 0 1
imp 5172 89
imp 259 5173
spec 204 0 3803
spec 5174 51 5175
spec 250 0 3803
mp 5171 5176 5177
spec 4912 1 3803
mp 3412 5179 3803
imp 3791 206
all 5181
imp 3675 5182
imp 5182 3675
imp 5184 89
imp 5183 5185
spec 3647 5 3803
mp 5183 3803 3803
intro 5188
intro 5189
mp 5186 5187 5190
intro 5191
dne 5192
mp 3675 5193 3803
spec 5181 1 5194
mp 3412 5195 3803
refl 1
law 5197
subst 1205 1 0 5196 5198
subst 5172 1 51 5180 5199
mp 5167 5178 5200
mp 89 3803 5201
intro 5202
gen 5203
mp 4909 4911 5204
intro 5205
dne 5206
intro 5207
intro 5208
mp 3653 5166 5209
intro 5210
gen 5211
mp 3657 5122 5212
intro 5213
+ 127 69
+ 0 70
= 5215 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 1532 206
all 5224
imp 259 5225
imp 5223 5226
spec 3639 1 3803
spec 3638 0 5228
spec 5227 845 5229
mp 4252 5230 4809
= 5090 845
spec 3398 51 3803
mp 5232 5233 5106
intro 5234
mp 3400 5231 5235
intro 5236
mp 3643 3803 5237
spec 5181 1 3803
mp 3412 5239 3803
subst 4101 1 0 5240 4956
mp 4732 3803 5241
intro 5242
gen 5243
mp 4909 4911 5244
intro 5245
dne 5246
mp 4252 4725 5247
mp 1115 4724 5248
intro 5249
mp 3644 5238 5250
intro 5251
gen 5252
mp 3648 5214 5253
intro 5254
= 695 17
imp 5256 89
all 5257
imp 5258 89
imp 786 119
imp 1097 5260
imp 1605 5261
all 5262
spec 3489 5 3803
spec 5263 1 5264
spec 3487 17 5265
+ 394 163
= 5267 1701
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
+ 542 1620
= 1619 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
+ 542 761
= 5283 1621
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 1628
imp 5282 5291
+ 127 2719
= 4426 5293
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
+ 127 3549
+ 17 2719
= 5301 5302
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
= 4426 5302
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5309 5316
imp 5300 5317
all 5318
all 5319
spec 1617 5 3803
spec 5320 1 5321
spec 1615 127 5322
spec 5292 17 5323
imp 780 3047
= 1503 394
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 453 5330
imp 5331 89
imp 523 5332
imp 5333 89
imp 5325 5334
imp 5335 89
= 1629 5275
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5336 5343
= 1 394
imp 781 5345
= 1521 542
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
imp 409 5351
imp 5352 89
imp 255 5353
imp 5354 89
imp 5346 5355
imp 5356 89
+ 549 268
= 1574 5358
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5357 5365
all 5366
spec 1711 127 3803
spec 5367 5 5368
spec 5344 1 5369
mp 3633 5370 3803
mp 4949 5324 5371
mp 5274 5372 3803
mp 1708 5266 5373
mp 3630 3803 3803
intro 5375
intro 5376
mp 3632 3803 5377
intro 5378
dne 5379
= 246 313
imp 5381 89
all 5382
imp 5383 89
= 246 591
imp 5385 89
all 5386
imp 5387 89
= 592 5
imp 5389 89
all 5390
imp 5391 89
imp 5392 259
imp 5388 5393
imp 123 259
imp 255 5395
all 5396
spec 140 51 3803
spec 5397 183 5398
spec 5394 5 5399
= 2 127
imp 5401 89
all 5402
imp 5403 89
imp 112 250
spec 190 0 3803
spec 5405 17 5406
spec 112 17 3803
mp 5404 5407 5408
mp 5384 5400 5409
mp 5259 5410 3803
mp 255 5380 5411
mp 409 3803 3803
intro 5413
intro 5414
mp 3628 5412 5415
intro 5416
dne 5417
mp 409 5374 5418
mp 5259 5419 3803
intro 5420
gen 5421
intro 5422
intro 5423
gen 5424
gen 5425
gen 5426
mp 3640 5255 5427
intro 5428
+ 142 163
= 5430 1575
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
+ 0 1620
= 1629 5438
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 1154
spec 1584 5 3803
spec 5446 17 5447
+ 394 761
= 5449 1621
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
+ 17 1586
= 5457 1589
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 1605 5464
all 5465
spec 1640 5 3803
spec 5466 1 5467
spec 1638 17 5468
+ 394 1620
= 1629 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 1514 5477
spec 4886 5 4887
spec 5478 1 5479
mp 1532 5480 3803
mp 1708 5469 5481
subst 5456 1 0 3803 5482
mp 5437 5448 5483
intro 5484
mp 3604 3803 5485
= 1503 0
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 453 5491
imp 5492 89
imp 523 5493
imp 5494 89
imp 799 5495
imp 5496 89
imp 5497 89
all 5498
imp 3600 89
all 5500
imp 5501 89
spec 1536 0 3803
spec 5502 5 5503
imp 1713 206
+ 1620 5
= 5506 0
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
imp 786 5511
imp 5512 89
imp 389 5513
imp 5514 89
imp 5505 5515
imp 5516 89
imp 5517 206
spec 3602 17 3803
spec 5518 1 5519
mp 5497 5520 3803
= 5449 5438
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 119
imp 119 5528
imp 5530 89
imp 5529 5531
= 17 142
imp 1713 5533
= 695 142
imp 5535 89
all 5536
imp 5537 89
+ 1620 127
= 5539 394
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5538 5544
imp 5545 89
imp 389 5546
imp 5547 89
imp 5534 5548
imp 5549 89
+ 542 1586
+ 0 1588
= 5551 5552
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 768
imp 768 5559
imp 5561 89
imp 5560 5562
imp 5563 89
imp 5517 5564
imp 5550 5565
= 5 394
imp 2675 5567
= 3524 542
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 541 5573
imp 5574 89
imp 3523 5575
imp 5576 89
imp 5568 5577
imp 5578 89
imp 2675 206
= 3537 0
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
imp 760 5585
imp 5586 89
imp 3523 5587
imp 5588 89
imp 5580 5589
imp 5590 89
+ 549 3549
+ 0 2719
= 5592 5593
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 119
imp 119 5600
imp 5602 89
imp 5601 5603
imp 5604 89
imp 5591 5605
imp 5579 5606
all 5607
= 394 0
= 5 542
imp 5609 5610
= 246 542
imp 5612 89
all 5613
imp 5614 89
+ 2719 17
= 5616 549
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 713 5621
imp 5622 89
imp 5615 5623
imp 5624 89
imp 5611 5625
imp 5626 89
imp 5609 1399
= 7 542
imp 5629 89
all 5630
imp 5631 89
+ 2719 5
= 5633 127
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 5632 5638
imp 5639 89
imp 5615 5640
imp 5641 89
imp 5628 5642
imp 5643 89
+ 720 4401
+ 142 4403
= 5645 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 119
imp 119 5653
imp 5655 89
imp 5654 5656
imp 5657 89
imp 5644 5658
imp 5627 5659
all 5660
all 5661
= 542 0
imp 5663 3518
= 246 549
imp 5665 89
all 5666
imp 5667 89
+ 4403 17
= 5669 142
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 2199 5674
imp 5675 89
imp 5668 5676
imp 5677 89
imp 5664 5678
imp 5679 89
imp 5663 1399
= 7 549
imp 5682 89
all 5683
imp 5684 89
+ 4403 5
= 5686 127
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5685 5691
imp 5692 89
imp 5668 5693
imp 5694 89
imp 5681 5695
imp 5696 89
* 720 5
+ 394 5698
* 720 1
+ 142 5700
= 5699 5701
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 119
imp 119 5708
imp 5710 89
imp 5709 5711
imp 5712 89
imp 5697 5713
imp 5680 5714
all 5715
all 5716
all 5717
spec 3569 17 3803
spec 5718 127 5719
spec 5662 0 5720
spec 5608 5 5721
spec 5566 1 5722
mp 3583 5723 3803
mp 5497 5724 3803
mp 5529 3803 3803
intro 5726
intro 5727
mp 5532 5725 5728
intro 5729
dne 5730
= 5457 5552
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 2602 5738
spec 1653 17 3803
spec 5739 127 5740
mp 1773 5741 3803
mp 5528 5731 5742
subst 768 1 0 5521 5743
mp 781 3803 5744
intro 5745
gen 5746
mp 5499 5504 5747
intro 5748
dne 5749
intro 5750
mp 3605 5486 5751
intro 5752
intro 5753
gen 5754
gen 5755
gen 5756
mp 3612 5429 5757
intro 5758
imp 781 2638
+ 70 0
= 5761 0
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 255 5766
imp 5767 89
imp 255 5768
imp 5769 89
imp 5760 5770
imp 5771 89
= 3572 0
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 2029 5777
imp 5778 89
imp 523 5779
imp 5780 89
imp 782 5781
imp 5782 89
imp 5497 119
imp 5783 5784
= 1716 0
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 1097 5790
imp 5791 89
imp 389 5792
imp 5793 89
imp 2992 5794
imp 5795 89
imp 5517 119
imp 5796 5797
all 5798
all 5785
all 5800
spec 3588 0 3803
spec 5801 5 5802
spec 5799 1 5803
spec 5785 0 5804
mp 3600 5805 3803
refl 0
law 5807
intro 5808
mp 5760 3803 5809
mp 255 3803 3803
* 5 0
+ 5812 0
= 5813 0
spec 5763 0 3803
* 17 0
+ 5816 0
= 5817 1
+ 0 0
add0 0
law 5820
= 5817 5110
mul0 5
law 5823
refl 5813
law 5825
subst 5822 5812 0 5824 5826
subst 5818 5819 0 5821 5827
mp 5814 5815 5828
intro 5829
mp 5765 5811 5830
intro 5831
intro 5832
mp 5769 5810 5833
intro 5834
mp 5772 5806 5835
intro 5836
gen 5837
gen 5838
mp 3603 5759 5839
intro 5840
imp 5538 3574
imp 5842 89
= 1716 394
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 1097 5848
imp 5849 89
= 127 17
imp 750 5845
imp 5852 89
imp 5851 89
imp 119 5854
= 592 394
imp 5856 89
all 5857
imp 5858 89
+ 761 127
= 5860 394
imp 5861 89
imp 5859 5862
imp 5863 89
+ 593 1
= 5865 542
imp 5866 89
all 5867
imp 5868 89
+ 3030 142
= 5870 542
imp 5871 89
imp 5869 5872
imp 5873 89
+ 1586 1
= 5875 542
imp 5876 89
imp 5632 5877
imp 5878 89
= 142 1
imp 5880 89
imp 37 5881
imp 5882 89
imp 5879 5883
imp 5874 5884
+ 2078 1
= 5886 549
imp 5887 89
all 5888
imp 5889 89
* 542 127
+ 5891 394
= 5892 549
imp 5893 89
imp 5890 5894
imp 5895 89
+ 3549 1
= 5897 549
imp 5898 89
imp 5685 5899
imp 5900 89
= 394 1
imp 5902 89
imp 767 5903
imp 5904 89
imp 5901 5905
imp 5896 5906
all 5907
= 695 720
imp 5909 89
all 5910
imp 5911 89
* 549 142
+ 5913 17
= 5914 720
imp 5915 89
imp 5912 5916
imp 5917 89
= 7 720
imp 5919 89
all 5920
imp 5921 89
+ 4401 1
= 5923 720
imp 5924 89
imp 5922 5925
imp 5926 89
imp 3902 769
imp 5928 89
imp 5927 5929
imp 5918 5930
all 5931
all 5932
= 695 896
imp 5934 89
all 5935
imp 5936 89
* 720 127
+ 5938 17
= 5939 896
imp 5940 89
imp 5937 5941
imp 5942 89
= 7 896
imp 5944 89
all 5945
imp 5946 89
+ 5698 1
= 5948 896
imp 5949 89
imp 5947 5950
imp 5951 89
imp 5952 771
imp 5943 5953
all 5954
all 5955
all 5956
= 752 903
imp 5958 89
imp 750 5959
imp 5960 89
= 762 903
imp 5962 89
imp 760 5963
imp 5964 89
imp 5965 771
imp 5961 5966
all 5967
all 5968
all 5969
all 5970
spec 778 394 3803
spec 5971 142 5972
spec 5957 5 5973
spec 5933 127 5974
spec 5908 1 5975
spec 5885 17 5976
mp 5864 5977 3803
mp 5853 5978 3803
mp 5851 3803 3803
intro 5980
intro 5981
mp 5855 5979 5982
intro 5983
dne 5984
intro 5985
mp 750 3803 3803
mp 5844 5987 3803
intro 5988
mp 5853 5986 5989
mp 5851 3803 5990
intro 5991
gen 5992
mp 5846 3803 5993
intro 5994
dne 5995
intro 5996
mp 5847 3803 3803
intro 5998
intro 5999
mp 5849 3803 6000
intro 6001
dne 6002
mp 5847 5997 6003
intro 6004
mp 1097 3803 3803
intro 6006
intro 6007
mp 5849 3803 6008
intro 6009
dne 6010
mp 1097 6005 6011
intro 6012
imp 1713 3845
imp 389 5850
imp 6015 89
imp 6014 6016
mp 6015 3803 3803
intro 6018
intro 6019
mp 6017 3803 6020
intro 6021
dne 6022
= 0 127
imp 6024 89
= 2 142
imp 6026 89
all 6027
imp 6028 89
imp 5173 259
imp 112 6030
spec 225 0 3803
spec 6031 127 6032
spec 112 127 3803
mp 6029 6033 6034
subst 206 0 127 3803 5808
mp 1713 3803 6036
intro 6037
mp 6025 6035 6038
mp 389 6023 6039
mp 5850 6013 6040
intro 6041
mp 5538 3803 3803
mp 3573 6043 3803
intro 6044
mp 5843 6042 6045
mp 37 3803 6046
intro 6047
gen 6048
mp 3575 3803 6049
intro 6050
dne 6051
intro 6052
mp 3576 3803 3803
intro 6054
intro 6055
mp 3578 3803 6056
intro 6057
dne 6058
mp 3576 6053 6059
intro 6060
mp 2029 3803 3803
intro 6062
intro 6063
mp 3578 3803 6064
intro 6065
dne 6066
mp 2029 6061 6067
intro 6068
mp 3580 3803 3803
intro 6070
intro 6071
mp 3582 3803 6072
intro 6073
dne 6074
= 0 17
imp 6076 89
spec 6031 17 6032
mp 5404 6078 5408
subst 206 0 17 3803 5808
mp 780 3803 6080
intro 6081
mp 6077 6079 6082
mp 523 6075 6083
mp 3579 6069 6084
mp 119 3803 6085
intro 6086
mp 1502 3803 3803
intro 6088
intro 6089
mp 1513 3803 6090
intro 6091
dne 6092
mp 780 6093 3803
subst 1205 1 127 6094 5198
mp 3571 3803 3803
intro 6096
intro 6097
mp 3582 3803 6098
intro 6099
dne 6100
mp 780 6101 3803
subst 768 127 1 6095 6102
mp 119 3803 6103
intro 6104
mp 1760 6087 6105
intro 6106
dne 6107
intro 6108
intro 6109
gen 6110
gen 6111
gen 6112
gen 6113
mp 3589 5841 6114
intro 6115
+ 142 4401
+ 17 4403
= 6117 6118
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 5632 768
imp 895 6126
imp 6125 6127
+ 127 5698
+ 17 5700
= 6129 6130
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 5685 119
imp 2199 6138
imp 6137 6139
all 6140
spec 3489 142 3803
spec 6141 5 6142
spec 6128 1 6143
= 3550 5302
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
+ 394 2719
= 5301 6152
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
+ 542 4403
= 6117 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
= 4639 6118
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6174 6125
imp 6167 6175
+ 127 5700
= 5699 6177
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
= 5699 6130
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6137 6191
imp 6184 6192
all 6193
* 896 5
+ 142 6195
* 896 1
+ 127 6197
= 6196 6198
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
+ 127 6195
+ 17 6197
= 6206 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
= 6196 6207
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6214 6221
imp 6205 6222
all 6223
all 6224
spec 1617 142 3803
spec 6225 5 6226
spec 6194 127 6227
spec 6176 1 6228
imp 5609 3047
= 5633 394
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 5632 6235
imp 6236 89
imp 5615 6237
imp 6238 89
imp 6230 6239
imp 6240 89
+ 17 4401
= 6242 6160
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6241 6249
spec 5367 142 5368
spec 6250 5 6251
mp 3535 6252 3803
mp 6159 6229 6253
+ 394 4401
= 6255 6118
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 6174
imp 4647 6263
+ 549 5698
= 6265 6177
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
= 6265 6130
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6137 6279
imp 6272 6280
all 6281
spec 6225 127 6226
spec 6282 17 6283
spec 6264 1 6284
mp 3558 6285 3803
+ 17 3549
= 6287 3551
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
+ 127 4401
= 6295 6118
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
+ 127 4403
= 6242 6303
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6302 6310
+ 17 5698
= 6312 6177
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6137 6319
all 6320
spec 1640 142 3803
spec 6321 1 6322
spec 6311 17 6323
imp 5609 1501
= 5633 142
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 5632 6330
imp 6331 89
imp 5615 6332
imp 6333 89
imp 6325 6334
imp 6335 89
= 6242 4640
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 6336 6343
spec 4886 142 4887
spec 6344 1 6345
mp 3548 6346 3803
mp 6294 6324 6347
mp 5316 6286 6348
mp 6151 6254 6349
mp 5309 6144 6350
mp 3532 3803 3803
intro 6352
intro 6353
mp 3534 3803 6354
intro 6355
dne 6356
= 0 142
imp 6358 89
= 2 394
imp 6360 89
all 6361
imp 6362 89
spec 6031 142 6032
spec 112 142 3803
mp 6363 6364 6365
subst 206 0 142 3803 5808
mp 2675 3803 6367
intro 6368
mp 6359 6366 6369
mp 3523 6357 6370
mp 541 3803 3803
intro 6372
intro 6373
mp 3530 6371 6374
intro 6375
dne 6376
mp 541 6351 6377
mp 3545 3803 3803
intro 6379
intro 6380
mp 3547 3803 6381
intro 6382
dne 6383
mp 3523 6384 6370
mp 760 3803 3803
intro 6386
intro 6387
mp 3543 6385 6388
intro 6389
dne 6390
mp 760 6378 6391
mp 119 3803 6392
intro 6393
mp 3536 3803 3803
intro 6395
intro 6396
mp 3547 3803 6397
intro 6398
dne 6399
mp 2675 6400 3803
subst 1205 1 17 6401 5198
+ 394 3501
+ 142 48
= 6403 6404
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 5851
imp 5851 6411
imp 6413 89
imp 6412 6414
+ 542 3501
= 6416 3503
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 5880
imp 5880 6423
imp 6425 89
imp 6424 6426
imp 6427 89
spec 3516 127 3803
spec 6428 17 6429
mp 6412 3803 3803
intro 6431
intro 6432
mp 6415 6430 6433
intro 6434
dne 6435
+ 542 69
+ 394 70
= 6437 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
subst 6445 142 0 3803 3803
mp 6411 6436 6446
subst 5880 17 1 6402 6447
mp 3519 3803 3803
intro 6449
intro 6450
mp 3534 3803 6451
intro 6452
dne 6453
mp 2675 6454 3803
subst 768 127 1 6448 6455
mp 119 3803 6456
intro 6457
mp 2718 6394 6458
intro 6459
dne 6460
intro 6461
mp 3559 3803 6462
= 5301 3551
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
= 3550 5293
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
= 4639 5646
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6125 6174
imp 6484 6485
spec 6282 5 6283
spec 6486 17 6487
= 6242 5646
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6125 6495
spec 6321 5 6322
spec 6496 127 6497
mp 6159 6498 6253
mp 6477 6488 6499
refl 5
law 6501
subst 1399 5 1 3803 6502
subst 6343 1 5 6503 6347
mp 6470 6500 6504
intro 6505
mp 3560 6463 6506
intro 6507
intro 6508
intro 6509
gen 6510
gen 6511
gen 6512
gen 6513
gen 6514
mp 3570 6116 6515
intro 6516
* 0 17
+ 142 6518
= 6519 1
= 3502 1
+ 17 0
add0 17
law 6523
= 3502 128
spec 49 1 3803
refl 3503
law 6527
subst 6525 48 0 6526 6528
subst 6521 6522 17 6524 6529
subst 6520 3503 17 6530 3803
= 1 6519
+ 127 0
add0 127
law 6534
= 6519 143
spec 49 5 3803
refl 3502
law 6538
subst 6536 3501 0 6537 6539
subst 6520 6533 127 6535 6540
subst 6532 3502 127 6541 6539
subst 5880 3502 17 6531 6542
mp 5851 3803 6543
intro 6544
gen 6545
mp 3506 3803 6546
intro 6547
dne 6548
mp 37 3803 6549
intro 6550
gen 6551
mp 3509 3803 6552
intro 6553
dne 6554
intro 6555
mp 3511 3803 6556
+ 142 3501
= 6558 3503
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
+ 17 3501
= 6566 3503
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
spec 3499 0 3803
spec 6573 5 6574
subst 6565 5 1 3803 6575
intro 6576
mp 3512 6557 6577
intro 6578
gen 6579
gen 6580
mp 3517 6517 6581
intro 6582
+ 5 5816
+ 5 70
= 6584 6585
imp 6586 89
all 6587
imp 6588 89
spec 3496 0 3803
+ 1 5812
= 6591 6591
spec 6587 0 3803
refl 6591
law 6594
mp 6592 6593 6595
intro 6596
mp 6589 6590 6597
intro 6598
gen 6599
gen 6600
mp 3500 6583 6601
intro 6602
imp 294 768
imp 136 6604
spec 229 5 3803
spec 6605 1 6606
+ 5 142
= 695 6608
imp 6609 89
all 6610
imp 6611 89
imp 6612 136
imp 1612 6613
+ 5 394
= 184 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 123
imp 5309 6620
all 6621
spec 3483 17 3803
spec 6622 5 6623
spec 6614 1 6624
mp 1628 6625 3803
= 128 3475
imp 6627 89
all 6628
imp 6629 89
= 695 5
imp 6631 89
all 6632
imp 6633 89
imp 665 6634
imp 5538 6635
= 592 17
imp 6637 89
all 6638
imp 6639 89
imp 123 5392
imp 6640 6641
all 6642
spec 140 6 3803
spec 6643 17 6644
spec 6636 42 6645
mp 2029 6646 3803
spec 6628 1 3803
= 128 4516
spec 15 17 3803
spec 6649 1 6650
mp 3880 6648 6651
intro 6652
mp 6630 6647 6653
mp 3479 6626 6654
mp 123 6607 6655
= 7 3430
imp 6657 89
all 6658
imp 6659 89
= 184 6608
imp 6661 89
all 6662
imp 6663 89
imp 6664 123
imp 1605 6665
spec 6622 1 6623
spec 6666 5 6667
+ 142 1588
= 5457 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 1612 6676
= 6287 5293
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 5309 6684
all 6685
spec 1640 17 3803
spec 6686 5 6687
spec 6677 1 6688
mp 1628 6689 3803
mp 1637 6668 6690
= 128 3430
imp 6692 89
all 6693
imp 6694 89
imp 665 201
imp 1097 6696
+ 5 17
imp 123 6634
imp 5259 6699
all 6700
spec 140 208 3803
spec 6701 17 6702
spec 6697 6698 6703
mp 453 6704 3803
= 18 6698
spec 6693 5 3803
spec 6649 5 6650
mp 6706 6707 6708
intro 6709
mp 6695 6705 6710
mp 6660 6691 6711
mp 219 6656 6712
intro 6713
intro 6714
intro 6715
gen 6716
gen 6717
gen 6718
mp 3490 6603 6719
intro 6720
= 184 17
imp 6722 89
all 6723
imp 6724 89
spec 196 5 3803
+ 3475 1
= 6727 17
imp 6728 89
all 6729
imp 6730 89
= 695 3428
imp 6732 89
all 6733
imp 6734 89
+ 3428 1
= 6736 5
imp 6737 89
all 6738
imp 6739 89
imp 6740 6634
imp 6735 6741
spec 6643 42 6644
spec 6742 5 6743
mp 3479 6744 3803
imp 201 6740
imp 1605 6746
+ 17 394
+ 6748 1
= 6749 5
imp 6750 89
all 6751
imp 6752 89
imp 201 6753
imp 5309 6754
all 6755
spec 3473 17 3803
spec 6756 1 6757
spec 6747 5 6758
mp 1637 6759 6690
imp 302 453
spec 589 5 3803
spec 6761 1 6762
mp 215 6763 3803
mp 409 6760 6764
mp 6731 6745 6765
mp 6725 6726 6766
intro 6767
dne 6768
intro 6769
intro 6770
gen 6771
gen 6772
gen 6773
mp 3484 6721 6774
intro 6775
= 25 183
imp 6777 89
all 6778
imp 6779 89
= 128 313
imp 6781 89
all 6782
imp 6783 89
imp 6634 136
imp 6784 6785
imp 123 665
imp 2503 6787
all 6788
spec 140 5 3803
spec 6789 6 6790
spec 6786 1 6791
spec 117 5 3803
mp 6780 6792 6793
mp 201 6794 3803
= 4463 17
imp 6796 89
all 6797
imp 6798 89
= 174 17
imp 6800 89
all 6801
imp 6802 89
= 4463 150
imp 6804 89
all 6805
imp 6806 89
+ 142 394
+ 6808 1
= 6809 148
imp 6810 89
all 6811
imp 6812 89
= 149 5
imp 6814 89
all 6815
imp 6816 89
= 6809 5
imp 6818 89
all 6819
imp 6820 89
imp 6817 6821
imp 6813 6822
+ 394 542
+ 6824 1
= 6825 17
imp 6826 89
all 6827
imp 6828 89
= 6825 5
imp 6830 89
all 6831
imp 6832 89
imp 123 6833
imp 6829 6834
all 6835
spec 140 3430 3803
spec 6836 25 6837
spec 6823 5 6838
= 128 127
imp 6840 89
all 6841
imp 6842 89
= 143 142
imp 6844 89
all 6845
imp 6846 89
= 2518 5
imp 6848 89
all 6849
imp 6850 89
= 6809 4466
imp 6852 89
all 6853
imp 6854 89
imp 6851 6855
imp 6847 6856
= 2518 394
imp 6858 89
all 6859
imp 6860 89
+ 4148 1
= 6862 505
imp 6863 89
all 6864
imp 6865 89
imp 123 6866
imp 6861 6867
all 6868
= 2669 127
imp 6870 89
all 6871
imp 6872 89
+ 542 17
+ 6874 1
= 6875 150
imp 6876 89
all 6877
imp 6878 89
imp 123 6879
imp 6873 6880
all 6881
all 6882
spec 159 17 3803
spec 6883 17 6884
spec 6869 127 6885
spec 6857 1 6886
spec 107 17 3803
mp 6843 6887 6888
imp 207 6851
imp 2461 6890
spec 1347 127 3803
spec 6891 1 6892
+ 148 1588
= 1587 6894
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 2602
imp 2602 6901
imp 6903 89
imp 6902 6904
+ 4148 2719
= 3550 6906
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 2461
imp 2461 6913
imp 6915 89
imp 6914 6916
imp 6917 89
+ 3387 4403
= 6295 6919
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6926 2762
imp 2762 6926
imp 6928 89
imp 6927 6929
imp 6930 89
all 6931
spec 3463 127 3803
spec 6932 17 6933
spec 6918 1 6934
mp 6902 3803 3803
intro 6936
intro 6937
mp 6905 6935 6938
intro 6939
dne 6940
= 1 150
refl 25
law 6943
subst 6942 25 5 3803 6944
subst 6151 5 25 6945 3803
mp 6901 6941 6946
mp 2602 6893 6947
mp 207 6948 3803
mp 665 6889 6949
mp 6807 6839 6950
= 150 1
imp 6952 6817
spec 125 25 3803
spec 6953 5 6954
mp 120 6955 3803
mp 6803 6951 6956
intro 6957
= 127 1
imp 6959 89
imp 5392 6960
spec 204 17 3803
spec 6961 5 6962
mp 5259 6963 3803
= 6533 1
= 6533 128
subst 1205 1 0 3803 5198
refl 6522
law 6968
subst 6966 0 1 6967 6969
subst 6965 25 5 3803 6970
= 1 6533
subst 6972 6522 17 6524 6969
subst 6959 6522 5 6971 6973
mp 37 6964 6974
intro 6975
mp 207 6958 6976
mp 6799 3803 6977
intro 6978
gen 6979
mp 122 6795 6980
intro 6981
dne 6982
intro 6983
intro 6984
gen 6985
gen 6986
gen 6987
mp 3474 6776 6988
intro 6989
imp 5738 2602
spec 1584 17 3803
spec 6991 1 6992
+ 3387 761
+ 6533 1620
= 6994 6995
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
+ 3430 1586
+ 6522 1588
= 7003 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
= 1597 5552
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7011 7018
+ 3428 3549
+ 3430 2719
= 7020 7021
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 5300
all 7029
+ 3428 4401
+ 3430 4403
= 7031 7032
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
= 6117 6303
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 7039 7046
all 7047
all 7048
spec 3442 17 3803
spec 7049 1 7050
spec 7030 0 7051
spec 7019 5 7052
+ 4189 1586
= 7054 1598
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
+ 5 0
= 1 6522
add0 5
law 7064
refl 7062
law 7066
subst 7063 7062 5 7065 7067
refl 8
law 7069
spec 6677 8 6688
mp 3456 7071 3803
subst 6676 8 8 7070 7072
subst 7061 5 7062 7068 7073
mp 7002 7053 7074
mp 5445 6993 7075
intro 7076
mp 3457 3803 7077
= 6994 1630
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
+ 4189 1588
= 5457 7086
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7061 7093
spec 6686 8 6687
spec 7094 5 7095
+ 142 0
+ 7097 1588
= 5457 7098
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7018 7011
imp 5300 7028
all 7107
imp 7046 7039
all 7109
all 7110
spec 3447 17 3803
spec 7111 1 7112
spec 7108 0 7113
spec 7106 5 7114
spec 5739 1 5740
mp 1154 7116 3803
mp 5445 7115 7117
subst 7105 8 8 7070 7118
subst 7061 7062 5 7065 7119
mp 7085 7096 7120
intro 7121
mp 3458 7078 7122
intro 7123
gen 7124
gen 7125
gen 7126
mp 3464 6990 7127
intro 7128
+ 4579 3549
+ 4435 2719
= 7130 7131
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
+ 142 542
+ 7139 4401
+ 6808 4403
= 7140 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
= 4602 7131
imp 7149 89
all 7150
imp 7151 89
spec 7146 5 3803
spec 7150 1 3803
= 4602 1
= 1 4475
= 4475 1
subst 7157 4434 4430 4474 4483
subst 7156 3431 4430 7158 4482
subst 4676 4430 3431 7159 4681
subst 4687 1587 1589 3803 4689
subst 4673 4655 3431 7160 7161
= 1 4672
subst 7163 4654 4534 4691 4689
subst 7155 4578 4534 4601 4606
subst 7155 4534 4654 7164 7165
subst 7155 4654 3431 7162 7166
mp 3432 7154 7167
intro 7168
mp 7152 7153 7169
intro 7170
mp 7148 3803 7171
intro 7172
gen 7173
mp 1592 3803 7174
intro 7175
dne 7176
mp 7138 3803 7177
intro 7178
gen 7179
mp 1595 3803 7180
intro 7181
dne 7182
intro 7183
gen 7184
gen 7185
gen 7186
gen 7187
mp 3448 7129 7188
intro 7189
subst 7157 4430 4655 4682 7158
subst 7155 3431 4655 7191 3803
= 1 4602
subst 7193 3429 4534 7165 4605
subst 4673 4534 3429 7194 4691
subst 4673 3429 4655 7192 7195
mp 4656 4671 7196
mp 1590 4653 7197
intro 7198
mp 4651 4652 7199
intro 7200
mp 4647 3803 7201
intro 7202
gen 7203
mp 3434 3803 7204
intro 7205
dne 7206
mp 3558 3803 7207
intro 7208
gen 7209
mp 3437 3803 7210
intro 7211
dne 7212
intro 7213
gen 7214
gen 7215
gen 7216
gen 7217
mp 3443 7190 7218
intro 7219
spec 1183 1 3803
= 1174 1
subst 1399 5 3417 3803 6502
* 5090 1
* 5090 5
= 7225 1
+ 55 55
+ 1952 1952
= 7228 1
+ 1 55
+ 5 1952
= 7231 8
spec 56 1 3803
refl 7230
law 7234
subst 7232 55 1 7233 7235
+ 1 1952
= 7228 7237
refl 7227
law 7239
subst 7238 55 1 7233 7240
subst 7229 7230 3417 7236 7241
= 7224 7227
+ 51 5
* 7244 1
+ 55 59
= 7245 7246
all 7247
spec 80 51 3803
spec 7248 51 7249
spec 7243 1 7250
subst 7226 7227 3417 7242 7251
= 1174 64
refl 1111
law 7254
subst 7253 845 5090 5103 7255
subst 7222 7224 3417 7252 7256
subst 7222 3417 5 7223 7257
mp 1112 7221 7258
intro 7259
mp 1185 3803 7260
intro 7261
gen 7262
mp 3420 3803 7263
intro 7264
dne 7265
intro 7266
mp 3422 3803 7267
spec 3673 1 3803
= 1 1174
subst 7270 1111 5 3803 7255
subst 768 1111 3417 7257 7271
mp 3418 7269 7272
intro 7273
mp 3675 3803 7274
intro 7275
gen 7276
mp 1114 3803 7277
intro 7278
dne 7279
intro 7280
mp 3423 7268 7281
intro 7282
gen 7283
mp 3427 7220 7284
intro 7285
imp 3761 89
all 7287
imp 7288 89
spec 229 1 3803
spec 228 51 7290
spec 282 1 3803
spec 281 51 7292
mp 3409 3803 3803
intro 7294
intro 7295
mp 3411 3803 7296
intro 7297
dne 7298
spec 250 51 3803
mp 3400 7299 7300
mp 1139 3803 3803
intro 7302
intro 7303
mp 3407 7301 7304
intro 7305
dne 7306
mp 1139 7293 7307
mp 7289 7291 7308
spec 6031 1 6032
spec 112 1 3803
mp 112 7310 7311
subst 206 0 1 3803 5808
mp 206 3803 7313
intro 7314
mp 5173 7312 7315
mp 259 7309 7316
intro 7317
intro 7318
gen 7319
gen 7320
mp 3416 7286 7321
intro 7322
= 4189 1
= 3430 25
refl 6698
law 7326
subst 7325 17 1 3803 7327
= 4189 4516
refl 3387
law 7330
subst 7329 127 5 3803 7331
subst 7324 6698 8 7328 7332
intro 7333
intro 7334
gen 7335
gen 7336
gen 7337
gen 7338
mp 3394 7323 7339
intro 7340
mp 746 3803 3803
mp 1013 3803 3803
mp 1110 3803 3803
mp 1131 3803 3803
mp 1150 3803 3803
mp 1200 3803 3803
mp 1442 3803 3803
mp 1463 3803 3803
mp 1945 3803 3803
mp 1951 3803 3803
mp 3189 7351 3803
intro 7352
mp 3359 7350 7353
intro 7354
mp 3362 7349 7355
intro 7356
mp 3365 7348 7357
intro 7358
mp 3368 7347 7359
intro 7360
mp 3371 7346 7361
intro 7362
mp 3374 7345 7363
intro 7364
mp 3377 7344 7365
intro 7366
mp 3380 7343 7367
intro 7368
mp 3383 7342 7369
intro 7370
mp 3386 7341 7371
intro 7372
= 127 208
imp 7374 89
all 7375
spec 213 17 3803
spec 5174 17 5175
mp 523 7378 3803
refl 17
law 7380
subst 1501 17 0 3803 7381
mp 6076 7379 7382
intro 7383
mp 1760 7377 7384
* 127 208
= 7386 235
imp 7387 5851
* 142 208
= 7389 236
imp 7390 3902
all 7391
spec 244 17 3803
spec 7392 5 7393
spec 7388 1 7394
= 268 70
* 127 142
= 7397 1
* 5 127
= 751 1
* 1 142
= 1620 7401
spec 66 127 3803
spec 7402 5 7403
subst 7400 163 7399 7404 3803
= 1 751
spec 7402 17 7403
refl 378
law 7408
subst 7406 378 929 7407 7409
subst 7398 378 7399 7405 7410
subst 7396 127 208 3803 7411
mp 237 7395 7412
mp 37 3803 7413
intro 7414
gen 7415
mp 7376 7385 7416
intro 7417
dne 7418
intro 7419
intro 7420
gen 7421
gen 7422
gen 7423
mp 1951 7373 7424
intro 7425
* 6 549
s 7427
= 5865 7428
imp 7429 89
all 7430
imp 7431 89
* 1 7428
+ 7433 394
= 720 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 7432 7439
imp 7440 89
imp 7441 89
imp 453 7442
imp 7443 89
imp 7444 89
all 7445
imp 7446 89
imp 2602 7447
imp 2021 7448
all 7449
imp 393 7450
all 7451
* 591 549
s 7453
= 7 7454
imp 7455 89
all 7456
imp 7457 89
* 1 7454
+ 7459 5
= 720 7460
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 7458 7465
imp 7466 89
* 6 542
s 7468
= 592 7469
imp 7470 89
all 7471
imp 7472 89
* 1 7469
+ 7474 142
= 549 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 7473 7480
imp 7481 89
imp 7482 89
imp 760 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 1154 7488
imp 7467 7489
spec 7451 17 3803
mp 6843 7491 6888
spec 7490 1 7492
mp 1068 7493 3803
mp 944 7494 3803
intro 7495
* 1974 720
s 7497
= 7 7498
imp 7499 89
all 7500
imp 7501 89
* 1 7498
+ 7503 5
= 896 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7502 7509
imp 7510 89
imp 317 7442
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 2602 7516
imp 7511 7517
all 7518
imp 786 7519
imp 7451 7520
all 7521
* 51 549
s 7523
= 7 7524
imp 7525 89
all 7526
imp 7527 89
* 1 7524
+ 7529 5
= 720 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7528 7535
imp 7536 89
= 7 0
imp 7538 89
all 7539
imp 7540 89
imp 7541 7483
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
imp 1154 7546
imp 7537 7547
all 7548
imp 5404 7549
ind 7451
= 268 51
imp 7552 89
all 7553
imp 7554 89
spec 1475 17 3803
mp 1867 7556 3803
= 846 7524
imp 7558 89
all 7559
imp 7560 89
+ 7529 51
= 720 7562
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
imp 7561 7567
imp 7568 89
* 51 720
s 7570
= 184 7571
imp 7572 89
all 7573
imp 7574 89
* 1 7571
+ 7576 17
= 896 7577
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 7575 7582
imp 7583 89
= 7 7571
imp 7585 89
all 7586
imp 7587 89
+ 7576 5
= 896 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7588 7594
imp 7595 89
imp 7596 119
imp 7584 7597
* 51 896
s 7599
= 184 7600
imp 7601 89
all 7602
imp 7603 89
* 1 7600
+ 7605 17
= 903 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7604 7611
imp 7612 89
= 7 7600
imp 7614 89
all 7615
imp 7616 89
+ 7605 5
= 903 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
imp 7617 7623
imp 7624 89
imp 7625 119
imp 7613 7626
all 7627
* 313 903
s 7629
= 184 7630
imp 7631 89
all 7632
imp 7633 89
* 1 7630
+ 7635 17
= 949 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7634 7641
imp 7642 89
= 7 7630
imp 7644 89
all 7645
imp 7646 89
+ 7635 5
= 949 7648
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 7647 7653
imp 7654 89
imp 7655 119
imp 7643 7656
all 7657
all 7658
= 956 492
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
imp 490 7664
imp 7665 89
= 956 647
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 646 7671
imp 7672 89
imp 7673 119
imp 7666 7674
all 7675
all 7676
all 7677
spec 660 549 3803
spec 7678 542 7679
spec 7659 0 7680
spec 7628 1 7681
spec 7598 51 7682
mp 7537 7683 3803
mp 7569 7684 3803
subst 2602 1 51 7685 3803
mp 7555 7557 7686
intro 7687
dne 7688
intro 7689
intro 7690
gen 7691
intro 7692
mp 7550 7551 7693
= 7 898
imp 7695 89
all 7696
imp 7697 89
+ 904 5
= 903 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 7698 7704
imp 7705 89
imp 7706 89
all 7707
* 183 903
s 7709
= 7 7710
imp 7711 89
all 7712
imp 7713 89
* 1 7710
+ 7715 5
= 949 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7714 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
= 956 348
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 337 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
all 7736
spec 365 720 3803
spec 7737 549 7738
spec 7726 5 7739
= 7 591
imp 7741 89
all 7742
imp 7743 89
* 6 720
s 7745
= 5886 7746
imp 7747 89
all 7748
imp 7749 89
* 1 7746
+ 7751 542
= 896 7752
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 7750 7757
imp 7758 89
imp 7759 89
imp 7744 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
* 591 720
s 7766
= 7 7767
imp 7768 89
all 7769
imp 7770 89
* 1 7767
+ 7772 5
= 896 7773
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
imp 7771 7778
imp 7779 89
imp 7780 89
all 7781
* 183 896
s 7783
= 7 7784
imp 7785 89
all 7786
imp 7787 89
* 1 7784
+ 7789 5
= 903 7790
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 7788 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
= 949 348
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
imp 337 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
all 7810
spec 365 549 3803
spec 7811 542 7812
spec 7800 17 7813
= 7 593
imp 7815 89
all 7816
imp 7817 89
+ 2470 1
* 6 896
s 7820
= 7819 7821
imp 7822 89
all 7823
imp 7824 89
* 1 7821
+ 7826 549
= 903 7827
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
imp 7825 7832
imp 7833 89
imp 7834 89
imp 7818 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 760 7835
imp 7841 89
imp 7842 89
all 7843
= 2719 17
imp 7845 89
all 7846
imp 7847 89
* 591 903
s 7849
= 184 7850
imp 7851 89
all 7852
imp 7853 89
* 1 7850
+ 7855 17
= 949 7856
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 7854 7861
imp 7862 89
* 593 949
s 7864
= 7 7865
imp 7866 89
all 7867
imp 7868 89
* 1 7865
+ 7870 5
= 956 7871
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
imp 7869 7876
imp 7877 89
= 4403 5
imp 7879 89
all 7880
imp 7881 89
s 720
+ 7883 1
* 6 903
s 7885
= 7884 7886
imp 7887 89
all 7888
imp 7889 89
* 1 7886
+ 7891 720
= 949 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7890 7897
imp 7898 89
imp 7899 89
imp 5632 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 7882 7905
imp 7878 7906
= 143 549
imp 7908 89
all 7909
imp 7910 89
= 592 549
imp 7912 89
all 7913
imp 7914 89
= 143 591
imp 7916 89
all 7917
imp 7918 89
= 2518 593
imp 7920 89
all 7921
imp 7922 89
= 5865 5
imp 7924 89
all 7925
imp 7926 89
imp 7927 6851
imp 7923 7928
= 2669 17
imp 7930 89
all 7931
imp 7932 89
= 2669 5
imp 7934 89
all 7935
imp 7936 89
imp 123 7937
imp 7933 7938
all 7939
spec 140 127 3803
spec 7940 313 7941
spec 7929 542 7942
spec 117 127 3803
mp 7919 7943 7944
mp 7915 7945 3803
mp 7911 3803 7946
spec 7907 5 7947
mp 7863 7948 3803
= 2719 1069
imp 7950 89
all 7951
imp 7952 89
imp 2763 7848
imp 7953 7954
imp 7954 7953
imp 7956 89
imp 7955 7957
= 846 549
imp 7959 89
all 7960
imp 7961 89
= 59 720
imp 7963 89
all 7964
imp 7965 89
= 1 549
imp 1204 7967
imp 7966 7968
all 7969
imp 7970 89
imp 7962 7971
imp 7972 89
= 4403 69
imp 7974 89
all 7975
imp 7976 89
= 4403 17
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
imp 7982 7882
imp 7977 7983
imp 7983 7977
imp 7985 89
imp 7984 7986
imp 7987 89
imp 7973 7988
= 846 720
imp 7990 89
all 7991
imp 7992 89
= 59 896
imp 7994 89
all 7995
imp 7996 89
= 1 720
imp 1204 7998
imp 7997 7999
all 8000
imp 8001 89
imp 7993 8002
imp 8003 89
= 5700 69
imp 8005 89
all 8006
imp 8007 89
= 5700 17
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
= 5700 5
imp 8014 89
all 8015
imp 8016 89
imp 8013 8017
imp 8008 8018
imp 8018 8008
imp 8020 89
imp 8019 8021
imp 8022 89
imp 8004 8023
all 8024
spec 1877 394 3803
spec 8025 1 8026
spec 7989 5 8027
mp 2975 8028 3803
mp 7955 3803 3803
intro 8030
intro 8031
mp 7958 8029 8032
intro 8033
dne 8034
= 1 1069
* 2089 903
s 8037
= 695 8038
imp 8039 89
all 8040
imp 8041 89
* 1 8038
+ 8043 127
= 949 8044
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
imp 8042 8049
imp 8050 89
= 1071 8038
imp 8052 89
all 8053
imp 8054 89
+ 8043 1069
= 949 8056
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
imp 8055 8061
imp 8062 89
s 929
+ 8064 1
= 8065 951
imp 8066 89
all 8067
imp 8068 89
+ 957 929
= 956 8070
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 8069 8075
imp 8076 89
= 7 951
imp 8078 89
all 8079
imp 8080 89
+ 957 5
= 956 8082
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
imp 8081 8087
imp 8088 89
= 1069 1
imp 8089 8090
imp 8077 8091
s 2078
* 8093 956
s 8094
= 184 8095
imp 8096 89
all 8097
imp 8098 89
v n13
* 1 8095
+ 8101 17
= 8100 8102
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 8099 8107
imp 8108 89
= 7 8095
imp 8110 89
all 8111
imp 8112 89
+ 8101 5
= 8100 8114
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
imp 8113 8119
imp 8120 89
imp 8121 119
imp 8109 8122
all 8123
* 313 8100
s 8125
= 184 8126
imp 8127 89
all 8128
imp 8129 89
v n14
* 1 8126
+ 8132 17
= 8131 8133
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
imp 8130 8138
imp 8139 89
= 7 8126
imp 8141 89
all 8142
imp 8143 89
+ 8132 5
= 8131 8145
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
imp 8144 8150
imp 8151 89
imp 8152 119
imp 8140 8153
all 8154
all 8155
v n15
= 8157 492
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 490 8162
imp 8163 89
= 8157 647
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
imp 646 8169
imp 8170 89
imp 8171 119
imp 8164 8172
all 8173
all 8174
all 8175
spec 660 903 3803
spec 8176 896 8177
spec 8156 313 8178
spec 8124 64 8179
spec 8092 17 8180
= 5865 720
imp 8182 89
all 8183
imp 8184 89
= 695 7865
imp 8186 89
all 8187
imp 8188 89
+ 7870 127
= 956 8190
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 8189 8195
imp 8196 89
* 593 896
s 8198
= 7 8199
imp 8200 89
all 8201
imp 8202 89
* 1 8199
+ 8204 5
= 903 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8203 8210
imp 8211 89
s 7399
+ 8213 1
= 8214 951
imp 8215 89
all 8216
imp 8217 89
+ 957 7399
= 956 8219
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 8218 8224
imp 8225 89
imp 8212 8226
imp 8197 8227
imp 8185 8228
= 5886 896
imp 8230 89
all 8231
imp 8232 89
* 2078 956
s 8234
= 184 8235
imp 8236 89
all 8237
imp 8238 89
* 1 8235
+ 8240 17
= 8100 8241
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 8239 8246
imp 8247 89
* 2078 903
s 8249
= 7 8250
imp 8251 89
all 8252
imp 8253 89
* 1 8250
+ 8255 5
= 949 8256
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
imp 8254 8261
imp 8262 89
= 1071 8095
imp 8264 89
all 8265
imp 8266 89
+ 8101 1069
= 8100 8268
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
imp 8267 8273
imp 8274 89
imp 8263 8275
imp 8248 8276
imp 8233 8277
all 8278
= 695 903
imp 8280 89
all 8281
imp 8282 89
* 313 949
s 8284
= 7 8285
imp 8286 89
all 8287
imp 8288 89
* 1 8285
+ 8290 5
= 956 8291
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
imp 8289 8296
imp 8297 89
* 1072 8100
s 8299
= 1071 8300
imp 8301 89
all 8302
imp 8303 89
* 1 8300
+ 8305 1069
= 8131 8306
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 8304 8311
imp 8312 89
imp 8298 8313
imp 8140 8314
imp 8283 8315
all 8316
all 8317
spec 8318 127 3803
spec 8279 5 8319
spec 8229 1 8320
mp 7915 8321 3803
mp 7863 8322 3803
mp 7780 8323 3803
mp 8063 8181 8324
mp 8051 8325 3803
refl 64
law 8327
subst 8036 64 17 8326 8328
subst 7882 17 64 8329 3803
mp 7953 8035 8330
mp 2763 8331 3803
mp 7848 7949 8332
= 7 2078
imp 8334 89
all 8335
imp 8336 89
imp 8337 7900
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
spec 8340 1 3803
imp 7937 201
imp 713 8344
spec 6701 142 6702
spec 8345 591 8346
mp 760 8347 3803
spec 117 142 3803
mp 7923 8348 8349
mp 7818 3803 8350
mp 7834 8351 3803
intro 8352
mp 7837 8343 8353
intro 8354
intro 8355
mp 7834 3803 3803
intro 8357
intro 8358
mp 7841 3803 8359
intro 8360
dne 8361
mp 7834 8356 8362
intro 8363
mp 7841 3803 6388
intro 8365
dne 8366
mp 760 8364 8367
intro 8368
mp 7842 8369 3803
mp 8342 3803 8370
intro 8371
gen 8372
mp 7844 8333 8373
intro 8374
dne 8375
mp 7840 3803 8376
intro 8377
= 592 591
imp 8379 89
all 8380
imp 8381 89
= 5886 7767
imp 8383 89
all 8384
imp 8385 89
+ 7772 542
= 896 8387
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 8386 8392
imp 8393 89
imp 8394 89
imp 8382 8395
imp 8396 89
spec 7838 127 3803
spec 107 313 3803
mp 8382 3803 8399
imp 2762 5902
imp 5902 2762
imp 8402 89
imp 8401 8403
= 542 1
imp 7882 8405
imp 8405 7882
imp 8407 89
imp 8406 8408
imp 8409 89
imp 1211 8410
imp 7973 8411
spec 1885 394 3803
spec 8412 1 8413
mp 2975 8414 3803
imp 8212 1211
imp 8185 8416
imp 7723 1211
imp 2466 8418
all 8419
spec 8420 127 3803
spec 8417 1 8421
mp 7915 8422 3803
mp 7780 8423 3803
mp 1211 8415 8424
mp 8401 3803 3803
intro 8426
intro 8427
mp 8404 8425 8428
intro 8429
dne 8430
mp 2762 8431 3803
refl 394
law 8433
subst 2969 394 1 8432 8434
subst 8212 1 394 8435 3803
mp 8394 8400 8436
intro 8437
mp 8397 8398 8438
intro 8439
mp 7840 3803 8440
intro 8441
mp 2763 8378 8442
intro 8443
dne 8444
mp 7840 3803 8445
intro 8446
gen 8447
mp 7782 7814 8448
intro 8449
dne 8450
mp 7765 3803 8451
intro 8452
gen 8453
mp 7708 7740 8454
intro 8455
dne 8456
intro 8457
intro 8458
gen 8459
intro 8460
intro 8461
gen 8462
mp 7522 7694 8463
mp 7452 7496 8464
intro 8465
intro 8466
intro 8467
intro 8468
intro 8469
intro 8470
gen 8471
gen 8472
gen 8473
gen 8474
gen 8475
gen 8476
gen 8477
mp 1945 7426 8478
intro 8479
imp 276 1154
imp 1154 276
imp 8482 89
imp 8481 8483
imp 398 1203
imp 298 8485
all 8486
= 59 161
imp 8488 89
all 8489
imp 8490 89
imp 8491 298
imp 298 8491
imp 8493 89
imp 8492 8494
imp 8495 89
imp 8487 8496
all 8497
spec 1856 5 3803
spec 8498 1 8499
spec 1854 17 8500
mp 3050 3803 3803
intro 8502
intro 8503
mp 3052 3803 8504
intro 8505
dne 8506
spec 3049 1 8507
mp 527 8508 3803
mp 1204 8509 3803
subst 527 1 127 8510 3803
mp 1645 3803 8511
intro 8512
dne 8513
intro 8514
intro 8515
gen 8516
mp 3225 8501 8517
mp 8481 3803 3803
intro 8519
intro 8520
mp 8484 8518 8521
intro 8522
dne 8523
mp 276 8524 3803
intro 8525
intro 8526
mp 1870 3803 8527
= 1 69
= 70 2552
spec 66 5 3803
spec 8530 1 8531
refl 59
law 8533
subst 8529 59 64 8532 8534
= 1620 17
imp 8536 89
all 8537
imp 8538 89
= 1620 69
imp 8540 89
all 8541
imp 8542 89
imp 8539 8543
= 1588 69
imp 8545 89
all 8546
imp 8547 89
imp 2564 8548
all 8549
spec 279 17 3803
spec 8550 1 8551
spec 8544 5 8552
mp 1868 3803 3803
mp 1154 8553 8554
subst 2602 64 59 8535 8555
mp 276 3803 8556
intro 8557
= 1620 163
imp 8559 89
all 8560
imp 8561 89
imp 1645 8562
spec 8550 5 8551
spec 8563 1 8564
mp 272 8565 3803
mp 276 3803 8566
intro 8567
mp 1868 8558 8568
intro 8569
dne 8570
intro 8571
mp 1871 8528 8572
intro 8573
intro 8574
gen 8575
gen 8576
gen 8577
mp 1878 8480 8578
intro 8579
spec 1453 1 3803
mp 1450 3803 3803
intro 8582
intro 8583
mp 1452 8581 8584
intro 8585
dne 8586
mp 1120 3803 3803
spec 2789 1 3803
mp 1120 8589 3803
mp 409 8590 3803
imp 1154 944
imp 2786 8592
spec 1158 1 3803
spec 1157 5 8594
spec 8593 17 8595
mp 298 8596 3803
mp 2786 8597 3803
mp 446 8591 8598
intro 8599
intro 8600
intro 8601
gen 8602
mp 1445 8588 8603
intro 8604
mp 1448 8587 8605
intro 8606
mp 1417 3803 3803
intro 8608
intro 8609
mp 1456 3803 8610
intro 8611
dne 8612
mp 1417 8607 8613
intro 8614
mp 298 3803 3803
intro 8616
intro 8617
mp 1456 3803 8618
intro 8619
dne 8620
mp 298 8615 8621
intro 8622
mp 1457 3803 3803
intro 8624
intro 8625
mp 1459 3803 8626
intro 8627
dne 8628
mp 1457 8623 8629
intro 8630
intro 8588
intro 8632
mp 1459 3803 8633
intro 8634
dne 8635
mp 1120 8631 8636
intro 8637
mp 1460 8638 3803
intro 8639
gen 8640
gen 8641
mp 1463 8580 8642
intro 8643
mp 1210 3803 8633
intro 8645
dne 8646
mp 1120 3803 8647
spec 1225 1 3803
spec 1224 5 8649
mp 298 8650 3803
mp 1120 8651 3803
mp 409 8652 3803
mp 1405 8653 3803
intro 8654
intro 8655
intro 8656
gen 8657
mp 1445 8648 8658
intro 8659
intro 8660
mp 1449 3803 8661
spec 1359 1 3803
mp 1120 8663 3803
mp 1212 8664 3803
spec 1429 1 3803
mp 1120 8666 3803
mp 409 8667 3803
mp 298 8668 3803
intro 8669
mp 1350 3803 5415
intro 8671
dne 8672
mp 409 8670 8673
intro 8674
mp 1350 3803 8633
intro 8676
dne 8677
mp 1120 8675 8678
intro 8679
mp 1351 3803 3803
intro 8681
intro 8682
mp 1353 3803 8683
intro 8684
dne 8685
mp 1351 8680 8686
intro 8687
mp 1353 3803 8618
intro 8689
dne 8690
mp 298 8688 8691
intro 8692
mp 1354 8693 3803
mp 89 3803 8694
intro 8695
gen 8696
mp 1356 8665 8697
intro 8698
dne 8699
intro 8700
dne 8701
intro 8702
mp 1445 3803 3803
intro 8704
intro 8705
mp 1447 3803 8706
intro 8707
dne 8708
mp 1445 8703 8709
intro 8710
mp 1447 3803 8633
intro 8712
dne 8713
mp 1120 8711 8714
intro 8715
mp 1448 8716 3803
intro 8717
mp 1450 8662 8718
intro 8719
gen 8720
mp 1454 8644 8721
intro 8722
mp 1221 3803 3803
spec 92 5 3803
mp 1427 3803 8725
spec 1224 17 8649
mp 446 8727 3803
mp 1120 8728 3803
mp 453 8729 3803
= 695 1361
imp 8731 89
all 8732
imp 8733 89
= 592 369
imp 8735 89
all 8736
imp 8737 89
imp 409 2807
imp 1120 8739
all 8740
imp 8741 3053
imp 8738 8742
imp 1120 8743
imp 2598 8744
spec 1422 17 3803
spec 8745 5 8746
mp 1861 8747 3803
mp 1221 8748 3803
mp 8734 8749 3803
mp 2790 8750 3803
mp 1867 8730 8751
intro 8752
intro 8753
intro 8754
gen 8755
mp 1430 8726 8756
intro 8757
mp 1433 8724 8758
intro 8759
intro 8760
intro 8761
intro 8762
intro 8763
gen 8764
gen 8765
mp 1442 8723 8766
intro 8767
spec 367 1 3803
imp 1120 259
imp 3400 8770
spec 5397 845 5398
spec 8771 1 8772
spec 117 51 3803
mp 3400 8773 8774
mp 1120 8775 3803
mp 259 8769 8776
imp 219 2787
imp 1120 8778
all 8779
= 592 1243
imp 8781 89
all 8782
imp 8783 89
imp 219 2807
imp 1120 8785
all 8786
imp 8787 3053
imp 8784 8788
imp 2598 8789
spec 1409 17 3803
spec 8790 1 8791
mp 1861 8792 3803
subst 8738 5 208 3803 3803
mp 1374 8793 8794
imp 786 2807
imp 1120 8796
spec 8797 1 3803
mp 1120 8798 3803
subst 1501 17 6 3803 7381
spec 190 1 3803
spec 189 5 8801
mp 219 8802 3803
subst 201 6 17 8800 8803
mp 453 8799 8804
intro 8805
intro 8806
gen 8807
mp 8780 8795 8808
mp 1867 3803 8809
intro 8810
gen 8811
mp 211 8777 8812
intro 8813
dne 8814
intro 8815
intro 8816
intro 8817
intro 8818
gen 8819
gen 8820
mp 1423 8768 8821
intro 8822
imp 1169 89
= 1 1175
imp 8825 89
imp 944 1115
imp 1185 8827
all 8828
spec 1158 845 3803
spec 8829 1 8830
spec 8828 17 8831
* 845 6
= 8833 1
spec 1113 6 3803
* 845 183
= 8836 1
s 1175
+ 1187 1
= 8839 5
imp 8840 89
all 8841
imp 8842 89
= 8 1187
imp 8844 89
all 8845
imp 8846 89
spec 228 8838 7290
spec 281 8838 7292
mp 1192 8849 3803
mp 8847 8848 8850
= 1175 1
imp 8852 89
+ 1165 1
= 8854 5
imp 8855 89
all 8856
imp 8857 89
* 845 127
+ 8859 51
+ 8860 1
= 8861 5
imp 8862 89
all 8863
imp 8864 89
= 1165 1
imp 8866 89
s 8860
+ 8868 1
= 8869 5
imp 8870 89
all 8871
imp 8872 89
imp 8867 8873
imp 8865 8874
spec 225 1175 3803
spec 8875 1 8876
spec 1162 1 3803
spec 1161 1175 8878
mp 8824 8879 3803
mp 8858 8877 8880
= 1 1165
refl 1175
law 8883
subst 8882 1175 1 3803 8884
mp 8825 3803 8885
intro 8886
mp 8853 8881 8887
mp 8843 8851 8888
subst 1205 1 8838 8889 5198
+ 51 4308
+ 51 8891
= 1 1187
= 1187 1
+ 8891 51
+ 51 4121
+ 8896 51
= 8897 1
+ 4308 51
+ 51 8899
+ 4121 51
+ 51 8901
= 8902 246
= 8901 1
+ 5 7244
+ 17 246
+ 51 25
= 8906 8907
+ 127 8
+ 5 128
= 8909 8910
all 8911
spec 34 5 3803
spec 8912 51 8913
spec 8908 5 8914
+ 5 3718
+ 17 3746
= 8917 25
spec 3880 51 3881
refl 8916
law 8920
subst 8918 3718 7244 8919 8921
+ 4121 1
+ 17 25
= 8923 8924
= 174 8909
all 8926
spec 23 5 3803
spec 8927 5 8928
spec 8925 51 8929
subst 8904 8916 8905 8922 8930
subst 8904 8905 8891 8915 8931
refl 8900
law 8933
subst 8903 8899 8891 8932 8934
+ 8896 1
+ 51 8923
= 8936 8937
+ 7244 1
+ 51 8
= 8939 8940
all 8941
spec 23 51 3803
spec 8942 4308 8943
spec 8938 51 8944
subst 8898 8900 8892 8935 8945
s 8891
= 1 8897
+ 8891 0
s 8949
+ 8896 0
s 8951
= 8952 208
add0 8891
law 8954
refl 8950
law 8956
subst 8953 8949 8891 8955 8957
addS 8891 0
law 8959
subst 8898 8950 8947 8958 8960
refl 8895
law 8962
subst 8948 8895 8947 8961 8963
= 1187 208
+ 1 51
= 1165 8966
= 1164 1
* 5090 17
= 8969 1
* 51 17
+ 8971 8971
= 8972 1
+ 17 8971
= 8974 25
spec 56 5 3803
refl 7231
law 8977
subst 8975 1952 5 8976 8978
+ 1 8971
= 8972 8980
refl 7228
law 8982
subst 8981 1952 5 8976 8983
subst 8973 7231 4308 8979 8984
spec 7243 5 7250
subst 8970 7228 4308 8985 8986
= 1164 2552
refl 1174
law 8989
subst 8988 845 5090 5103 8990
subst 8968 7225 4308 8987 8991
subst 8967 1174 4308 8992 8884
subst 8866 8899 8891 8932 8993
refl 8838
law 8995
subst 8965 1175 8891 8994 8996
subst 8894 8947 8895 8964 8997
subst 8894 8895 8892 8946 8998
subst 8893 8838 8892 8999 8996
* 5090 7244
+ 51 17
* 5090 9002
= 9003 1
+ 7244 7244
+ 9002 9002
= 9006 1
+ 51 8905
+ 17 9002
+ 51 9009
= 9010 246
refl 9008
law 9012
subst 9011 8905 8891 8915 9013
+ 9002 1
= 9015 8907
spec 8942 5 8943
spec 9016 7244 9017
subst 9007 9008 8892 9014 9018
* 51 7244
+ 9020 9020
* 51 9002
+ 9022 9022
= 9023 1
+ 7244 9020
+ 9002 9022
= 9026 9015
= 9022 1
+ 1233 1952
+ 1233 8971
= 9030 1
+ 51 1952
+ 51 8971
= 9033 246
refl 9032
law 9035
subst 9034 1952 5 8976 9036
= 9030 8980
spec 56 51 3803
refl 9029
law 9040
subst 9038 1233 51 9039 9041
subst 9031 9032 7244 9037 9042
* 51 246
+ 1233 55
= 9044 9045
* 51 8
+ 1952 55
= 9047 9048
all 9049
spec 74 51 3803
spec 9050 51 9051
spec 9046 5 9052
subst 9028 9029 7244 9043 9053
refl 9025
law 9055
subst 9027 9020 7244 9054 9056
+ 1 9022
= 9023 9058
refl 9021
law 9060
subst 9059 9020 7244 9054 9061
subst 9024 9025 9005 9057 9062
spec 7243 7244 7250
subst 9004 9021 9005 9063 9064
subst 9004 9005 8892 9019 9065
* 5090 6
* 5090 183
= 9068 7224
= 183 1
= 3746 1
s 7062
s 6522
= 9073 208
refl 9072
law 9075
subst 9074 7062 5 7065 9076
addS 5 0
law 9078
subst 9071 9072 6 9077 9079
refl 3718
law 9081
subst 3747 3718 6 9080 9082
subst 9070 3718 7244 8919 9083
refl 9067
law 9085
subst 9069 6 7244 9084 9086
* 1 183
= 8836 9088
refl 8833
law 9090
subst 9089 845 5090 5103 9091
subst 8837 9067 9001 9087 9092
subst 8837 9001 8892 9066 9093
subst 8837 8892 8838 9000 9094
subst 8837 8838 1 8890 9095
mp 8834 8835 9096
intro 9097
mp 1115 8832 9098
mp 446 9099 3803
mp 5134 3803 9100
intro 9101
mp 1170 3803 9102
intro 9103
subst 1205 1 1175 3803 5198
subst 2787 1175 1 9105 3803
mp 1170 3803 9106
intro 9107
mp 8826 9104 9108
intro 9109
dne 9110
mp 1170 3803 9111
intro 9112
= 7 8860
imp 9114 89
all 9115
imp 9116 89
imp 9117 2787
imp 1120 9118
spec 9119 1 3803
mp 1120 9120 3803
mp 1169 9121 3803
mp 1170 3803 9122
intro 9123
mp 8824 9113 9124
intro 9125
dne 9126
intro 9127
intro 9128
gen 9129
intro 9130
intro 9131
intro 9132
gen 9133
gen 9134
mp 1200 8823 9135
intro 9136
spec 107 845 3803
mp 1135 3803 9138
mp 1115 3803 3803
spec 196 1 3803
imp 1120 201
imp 3733 9142
spec 6701 845 6702
spec 9143 1 9144
mp 1139 9145 3803
mp 1120 9146 3803
mp 195 9141 9147
intro 9148
dne 9149
intro 9150
intro 9151
gen 9152
mp 1142 9140 9153
intro 9154
mp 1145 9139 9155
intro 9156
intro 9157
gen 9158
mp 1150 9137 9159
intro 9160
= 8 845
imp 9162 89
all 9163
imp 9164 89
spec 228 845 7290
spec 281 845 7292
mp 1125 9167 3803
mp 9165 9166 9168
mp 1120 9169 3803
subst 1205 1 845 9170 5198
subst 1170 845 1 9171 3803
intro 9172
intro 9173
gen 9174
intro 9175
gen 9176
mp 1131 9161 9177
intro 9178
imp 729 446
imp 1097 9180
all 9181
all 9182
imp 729 9183
all 9184
imp 294 9185
all 9186
imp 558 446
imp 541 9188
all 9189
all 9190
imp 1068 9191
= 25 17
imp 9193 89
all 9194
imp 9195 89
spec 9186 5 3803
spec 107 5 3803
mp 9196 9197 9198
spec 9192 1 9199
mp 1041 9200 3803
intro 9201
* 1974 549
s 9203
= 7 9204
imp 9205 89
all 9206
imp 9207 89
* 1 9204
+ 9209 5
= 720 9210
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
imp 9208 9215
imp 9216 89
= 184 591
imp 9218 89
all 9219
imp 9220 89
imp 9221 9180
all 9222
all 9223
imp 9217 9224
all 9225
imp 453 9226
imp 9186 9227
all 9228
= 2 17
imp 9230 89
all 9231
imp 9232 89
= 7 848
imp 9234 89
all 9235
imp 9236 89
+ 853 5
= 549 9238
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
imp 9237 9243
imp 9244 89
imp 1970 9188
all 9246
all 9247
imp 9245 9248
all 9249
imp 9233 9250
ind 9186
= 695 0
imp 9253 89
all 9254
imp 9255 89
imp 112 6634
imp 9256 9257
spec 6643 0 6644
spec 9258 5 9259
mp 1970 9260 3803
spec 112 5 3803
mp 9233 9261 9262
mp 6725 6726 9263
intro 9264
dne 9265
intro 9266
intro 9267
gen 9268
gen 9269
intro 9270
gen 9271
intro 9272
mp 9251 9252 9273
* 593 903
s 9275
= 7 9276
imp 9277 89
all 9278
imp 9279 89
* 1 9276
+ 9281 5
= 949 9282
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
imp 9280 9287
imp 9288 89
imp 9289 89
all 9290
* 183 949
s 9292
= 7 9293
imp 9294 89
all 9295
imp 9296 89
* 1 9293
+ 9298 5
= 956 9299
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
imp 9297 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
= 8100 348
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
imp 337 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
all 9319
spec 365 896 3803
spec 9320 720 9321
spec 9309 127 9322
* 2078 896
s 9324
= 7 9325
imp 9326 89
all 9327
imp 9328 89
* 1 9325
+ 9330 5
= 903 9331
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
imp 9329 9336
imp 9337 89
imp 9338 89
all 9339
spec 7726 142 7739
= 127 394
imp 9342 89
* 8093 949
s 9344
= 5865 9345
imp 9346 89
all 9347
imp 9348 89
* 1 9345
+ 9350 394
= 956 9351
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
imp 9349 9356
imp 9357 89
= 1071 9345
imp 9359 89
all 9360
imp 9361 89
+ 9350 1069
= 956 9363
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
imp 9362 9368
imp 9369 89
s 2470
* 9371 956
s 9372
= 8065 9373
imp 9374 89
all 9375
imp 9376 89
* 1 9373
+ 9378 929
= 8100 9379
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
imp 9377 9384
imp 9385 89
= 7 9373
imp 9387 89
all 9388
imp 9389 89
+ 9378 5
= 8100 9391
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
imp 9390 9396
imp 9397 89
imp 9398 8090
imp 9386 9399
s 7883
* 9401 8100
s 9402
= 184 9403
imp 9404 89
all 9405
imp 9406 89
* 1 9403
+ 9408 17
= 8131 9409
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
imp 9407 9414
imp 9415 89
= 7 9403
imp 9417 89
all 9418
imp 9419 89
+ 9408 5
= 8131 9421
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
imp 9420 9426
imp 9427 89
imp 9428 119
imp 9416 9429
all 9430
* 313 8131
s 9432
= 184 9433
imp 9434 89
all 9435
imp 9436 89
* 1 9433
+ 9438 17
= 8157 9439
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
imp 9437 9444
imp 9445 89
= 7 9433
imp 9447 89
all 9448
imp 9449 89
+ 9438 5
= 8157 9451
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
imp 9450 9456
imp 9457 89
imp 9458 119
imp 9446 9459
all 9460
all 9461
v n16
= 9463 492
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
imp 490 9468
imp 9469 89
= 9463 647
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
imp 646 9475
imp 9476 89
imp 9477 119
imp 9470 9478
all 9479
all 9480
all 9481
spec 660 949 3803
spec 9482 903 9483
spec 9462 593 9484
spec 9431 64 9485
spec 9400 142 9486
* 2078 949
s 9488
= 184 9489
imp 9490 89
all 9491
imp 9492 89
* 1 9489
+ 9494 17
= 956 9495
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
imp 9493 9500
imp 9501 89
= 5886 720
imp 9503 89
all 9504
imp 9505 89
= 7819 896
imp 9507 89
all 9508
imp 9509 89
* 2470 956
s 9511
= 695 9512
imp 9513 89
all 9514
imp 9515 89
* 1 9512
+ 9517 127
= 8100 9518
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
imp 9516 9523
imp 9524 89
* 2470 903
s 9526
= 7 9527
imp 9528 89
all 9529
imp 9530 89
* 1 9527
+ 9532 5
= 949 9533
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 9531 9538
imp 9539 89
= 8214 9373
imp 9541 89
all 9542
imp 9543 89
+ 9378 7399
= 8100 9545
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
imp 9544 9550
imp 9551 89
imp 9540 9552
imp 9525 9553
imp 9510 9554
= 7884 903
imp 9556 89
all 9557
imp 9558 89
* 7883 8100
s 9560
= 184 9561
imp 9562 89
all 9563
imp 9564 89
* 1 9561
+ 9566 17
= 8131 9567
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
imp 9565 9572
imp 9573 89
* 7883 949
s 9575
= 7 9576
imp 9577 89
all 9578
imp 9579 89
* 1 9576
+ 9581 5
= 956 9582
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 9580 9587
imp 9588 89
= 1071 9403
imp 9590 89
all 9591
imp 9592 89
+ 9408 1069
= 8131 9594
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
imp 9593 9599
imp 9600 89
imp 9589 9601
imp 9574 9602
imp 9559 9603
all 9604
= 695 949
imp 9606 89
all 9607
imp 9608 89
* 313 956
s 9610
= 7 9611
imp 9612 89
all 9613
imp 9614 89
* 1 9611
+ 9616 5
= 8100 9617
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
imp 9615 9622
imp 9623 89
* 1072 8131
s 9625
= 1071 9626
imp 9627 89
all 9628
imp 9629 89
* 1 9626
+ 9631 1069
= 8157 9632
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
imp 9630 9637
imp 9638 89
imp 9624 9639
imp 9446 9640
imp 9609 9641
all 9642
all 9643
spec 9644 394 3803
spec 9605 5 9645
spec 9555 1 9646
mp 9506 9647 3803
mp 9502 9648 3803
mp 9338 9649 3803
mp 9370 9487 9650
mp 9358 9651 3803
* 591 896
s 9653
= 695 9654
imp 9655 89
all 9656
imp 9657 89
* 1 9654
+ 9659 127
= 903 9660
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
imp 9658 9665
imp 9666 89
= 592 542
imp 9668 89
all 9669
imp 9670 89
= 5865 549
imp 9672 89
all 9673
imp 9674 89
imp 9289 446
imp 9675 9676
imp 9306 527
imp 2368 9678
all 9679
= 7 9512
imp 9681 89
all 9682
imp 9683 89
+ 9517 5
= 8100 9685
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 9684 9690
imp 9691 89
* 183 956
s 9693
= 7 9694
imp 9695 89
all 9696
imp 9697 89
* 1 9694
+ 9699 5
= 8100 9700
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
imp 9698 9705
imp 9706 89
imp 9707 446
imp 2466 9708
all 9709
all 9710
imp 9692 9711
= 2669 720
imp 9713 89
all 9714
imp 9715 89
= 2669 2078
imp 9717 89
all 9718
imp 9719 89
+ 549 1
= 9721 2470
imp 9722 89
all 9723
imp 9724 89
= 7819 5
imp 9726 89
all 9727
imp 9728 89
= 9721 5
imp 9730 89
all 9731
imp 9732 89
imp 9729 9733
imp 9725 9734
+ 720 1
= 9736 17
imp 9737 89
all 9738
imp 9739 89
= 9736 5
imp 9741 89
all 9742
imp 9743 89
imp 123 9744
imp 9740 9745
all 9746
spec 140 394 3803
spec 9747 593 9748
spec 9735 549 9749
spec 117 394 3803
mp 9720 9750 9751
mp 9506 9752 3803
mp 9716 3803 9753
spec 9712 5 9754
mp 9502 9755 3803
spec 9680 127 9756
spec 9677 17 9757
= 143 542
imp 9759 89
all 9760
imp 9761 89
imp 5881 7927
imp 6851 9763
spec 225 127 3803
spec 9764 394 9765
= 592 2078
imp 9767 89
all 9768
imp 9769 89
= 5865 6
imp 9771 89
all 9772
imp 9773 89
imp 9774 6851
spec 282 127 3803
spec 9775 394 9776
mp 9770 9777 3803
mp 9762 9766 9778
mp 9343 9779 3803
mp 9671 9758 9780
mp 9667 9781 3803
mp 272 8565 9782
subst 2602 59 64 8532 9783
subst 2602 64 142 9652 9784
mp 1769 3803 9785
intro 9786
= 695 9325
imp 9788 89
all 9789
imp 9790 89
+ 9330 127
= 903 9792
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
imp 9791 9797
imp 9798 89
= 592 9527
imp 9800 89
all 9801
imp 9802 89
+ 9532 142
= 949 9804
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
imp 9803 9809
imp 9810 89
imp 9540 6959
imp 9811 9812
= 184 9576
imp 9814 89
all 9815
imp 9816 89
+ 9581 17
= 956 9818
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 9817 9823
imp 9824 89
imp 9589 119
imp 9825 9826
all 9827
= 184 9611
imp 9829 89
all 9830
imp 9831 89
+ 9616 17
= 8100 9833
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
imp 9832 9838
imp 9839 89
imp 9624 119
imp 9840 9841
all 9842
all 9843
= 8131 492
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
imp 490 9849
imp 9850 89
= 8131 647
imp 9852 89
all 9853
imp 9854 89
imp 9855 89
imp 646 9856
imp 9857 89
imp 9858 119
imp 9851 9859
all 9860
all 9861
all 9862
spec 660 896 3803
spec 9863 720 9864
spec 9844 394 9865
spec 9828 17 9866
spec 9813 1 9867
= 592 7886
imp 9869 89
all 9870
imp 9871 89
+ 7891 142
= 949 9873
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
imp 9872 9878
imp 9879 89
subst 9880 127 394 3803 3803
mp 9799 9868 9881
mp 9338 9882 3803
subst 1501 17 1 9883 7381
= 64 64
= 59 1069
imp 9886 89
spec 9887 5 3803
mp 9885 9888 8328
intro 9889
subst 944 64 142 9652 9890
subst 1777 1 17 9884 9891
mp 1769 3803 9892
intro 9893
mp 9343 9787 9894
intro 9895
dne 9896
mp 1769 3803 9897
intro 9898
gen 9899
mp 9340 9341 9900
intro 9901
dne 9902
mp 2806 3803 9903
intro 9904
gen 9905
mp 9291 9323 9906
intro 9907
dne 9908
intro 9909
intro 9910
gen 9911
gen 9912
intro 9913
gen 9914
intro 9915
intro 9916
gen 9917
mp 9229 9274 9918
mp 9187 9202 9919
intro 9920
intro 9921
intro 9922
gen 9923
gen 9924
gen 9925
gen 9926
gen 9927
gen 9928
mp 1110 9179 9929
intro 9930
imp 927 119
imp 912 9932
all 9933
all 9934
imp 393 9935
all 9936
= 695 7454
imp 9938 89
all 9939
imp 9940 89
+ 7459 127
= 720 9942
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
imp 9941 9947
imp 9948 89
* 591 394
s 9950
= 7 9951
imp 9952 89
all 9953
imp 9954 89
* 1 9951
+ 9956 5
= 542 9957
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
imp 9955 9962
imp 9963 89
imp 9964 768
imp 9949 9965
* 593 720
s 9967
= 184 9968
imp 9969 89
all 9970
imp 9971 89
* 1 9968
+ 9973 17
= 896 9974
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
imp 9972 9979
imp 9980 89
* 593 542
s 9982
= 7 9983
imp 9984 89
all 9985
imp 9986 89
* 1 9983
+ 9988 5
= 549 9989
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
imp 9987 9994
imp 9995 89
imp 9996 119
imp 9981 9997
all 9998
spec 9936 17 3803
mp 6843 10000 6888
spec 9999 5 10001
spec 9966 1 10002
mp 891 10003 3803
mp 654 10004 3803
intro 10005
= 184 1888
imp 10007 89
all 10008
imp 10009 89
+ 1893 17
= 903 10011
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
imp 10010 10016
imp 10017 89
* 1072 549
s 10019
= 7 10020
imp 10021 89
all 10022
imp 10023 89
* 1 10020
+ 10025 5
= 720 10026
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
imp 10024 10031
imp 10032 89
imp 10033 119
imp 10018 10034
all 10035
all 10036
imp 786 10037
imp 9936 10038
all 10039
imp 9245 119
imp 7584 10041
all 10042
all 10043
imp 5404 10044
ind 9936
= 184 7524
imp 10047 89
all 10048
imp 10049 89
+ 7529 17
= 720 10051
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
imp 10050 10056
imp 10057 89
imp 7537 119
imp 10058 10059
all 7598
imp 7706 119
imp 912 10062
all 10063
all 10064
= 949 492
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
imp 490 10070
imp 10071 89
= 949 647
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 646 10077
imp 10078 89
imp 10079 119
imp 10072 10080
all 10081
all 10082
all 10083
spec 660 542 3803
spec 10084 394 10085
spec 10065 0 10086
spec 10061 1 10087
spec 10060 51 10088
mp 9245 10089 3803
mp 861 10090 3803
subst 1205 1 51 10091 5198
= 846 7571
imp 10093 89
all 10094
imp 10095 89
+ 7576 51
= 896 10097
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
imp 10096 10102
imp 10103 89
= 695 7600
imp 10105 89
all 10106
imp 10107 89
+ 7605 127
= 903 10109
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 10108 10114
imp 10115 89
imp 7625 768
imp 10116 10117
* 51 903
s 10119
= 184 10120
imp 10121 89
all 10122
imp 10123 89
* 1 10120
+ 10125 17
= 949 10126
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
imp 10124 10131
imp 10132 89
= 7 10120
imp 10134 89
all 10135
imp 10136 89
+ 10125 5
= 949 10138
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
imp 10137 10143
imp 10144 89
imp 10145 119
imp 10133 10146
all 10147
= 184 8285
imp 10149 89
all 10150
imp 10151 89
+ 8290 17
= 956 10153
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
imp 10152 10158
imp 10159 89
imp 8298 119
imp 10160 10161
all 10162
all 10163
= 8100 492
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
imp 490 10169
imp 10170 89
= 8100 647
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
imp 646 10176
imp 10177 89
imp 10178 119
imp 10171 10179
all 10180
all 10181
all 10182
spec 660 720 3803
spec 10183 549 10184
spec 10164 0 10185
spec 10148 5 10186
spec 10118 51 10187
mp 7584 10188 3803
mp 10104 10189 3803
subst 768 51 1 10092 10190
intro 10191
intro 10192
gen 10193
gen 10194
intro 10195
mp 10045 10046 10196
= 7 7850
imp 10198 89
all 10199
imp 10200 89
+ 7855 5
= 949 10202
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
imp 10201 10207
imp 10208 89
imp 10209 89
all 10210
spec 9309 17 9322
imp 8212 89
all 10213
spec 7726 127 7739
* 9371 8100
s 10216
= 947 10217
imp 10218 89
all 10219
imp 10220 89
* 1 10217
+ 10222 945
= 8131 10223
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
imp 10221 10228
imp 10229 89
* 9371 949
s 10231
= 7 10232
imp 10233 89
all 10234
imp 10235 89
* 1 10232
+ 10237 5
= 956 10238
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
imp 10236 10243
imp 10244 89
imp 10245 89
imp 10230 10246
imp 10247 89
imp 10248 89
imp 944 10249
imp 10250 89
imp 10251 89
imp 941 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
all 10258
= 184 7865
imp 10260 89
all 10261
imp 10262 89
+ 7870 17
= 956 10264
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
imp 10263 10269
imp 10270 89
= 695 8235
imp 10272 89
all 10273
imp 10274 89
+ 8240 127
= 8100 10276
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
imp 10275 10281
imp 10282 89
s 1787
+ 10284 1
* 9401 8131
s 10286
= 10285 10287
imp 10288 89
all 10289
imp 10290 89
* 1 10287
+ 10292 1787
= 8157 10293
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
imp 10291 10298
imp 10299 89
* 9401 956
s 10301
= 7 10302
imp 10303 89
all 10304
imp 10305 89
* 1 10302
+ 10307 5
= 8100 10308
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
imp 10306 10313
imp 10314 89
imp 10315 89
imp 10300 10316
imp 10317 89
imp 10318 89
imp 944 10319
imp 10320 89
imp 10321 89
imp 941 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 8263 10330
imp 10283 10331
imp 8233 10332
= 7819 903
imp 10334 89
all 10335
imp 10336 89
* 2470 8100
s 10338
= 184 10339
imp 10340 89
all 10341
imp 10342 89
* 1 10339
+ 10344 17
= 8131 10345
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
imp 10343 10350
imp 10351 89
* 2470 949
s 10353
= 7 10354
imp 10355 89
all 10356
imp 10357 89
* 1 10354
+ 10359 5
= 956 10360
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
imp 10358 10365
imp 10366 89
s 896
s 10368
* 10369 8157
s 10370
= 947 10371
imp 10372 89
all 10373
imp 10374 89
* 1 10371
+ 10376 945
= 9463 10377
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
imp 10375 10382
imp 10383 89
* 10369 8100
s 10385
= 7 10386
imp 10387 89
all 10388
imp 10389 89
* 1 10386
+ 10391 5
= 8131 10392
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
imp 10390 10397
imp 10398 89
imp 10399 89
imp 10384 10400
imp 10401 89
imp 10402 89
imp 944 10403
imp 10404 89
imp 10405 89
imp 941 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10367 10414
imp 10352 10415
imp 10337 10416
all 10417
* 948 9463
s 10419
= 947 10420
imp 10421 89
all 10422
imp 10423 89
v n17
* 1 10420
+ 10426 945
= 10425 10427
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
imp 10424 10432
imp 10433 89
* 948 8131
s 10435
= 7 10436
imp 10437 89
all 10438
imp 10439 89
* 1 10436
+ 10441 5
= 8157 10442
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
imp 10440 10447
imp 10448 89
imp 10449 89
imp 10434 10450
imp 10451 89
imp 10452 89
imp 944 10453
imp 10454 89
imp 10455 89
imp 941 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 9624 10464
imp 9446 10465
imp 9609 10466
all 10467
all 10468
spec 10469 142 3803
spec 10418 5 10470
spec 10333 1 10471
mp 8185 10472 3803
mp 10271 10473 3803
mp 8212 10474 3803
= 142 127
= 394 142
= 945 1
= 929 1
= 5865 10232
imp 10480 89
all 10481
imp 10482 89
+ 10237 394
= 956 10484
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
imp 10483 10489
imp 10490 89
= 184 10302
imp 10492 89
all 10493
imp 10494 89
+ 10307 17
= 8100 10496
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
imp 10495 10501
imp 10502 89
imp 10315 119
imp 10503 10504
= 184 10386
imp 10506 89
all 10507
imp 10508 89
+ 10391 17
= 8131 10510
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
imp 10509 10515
imp 10516 89
imp 10399 119
imp 10517 10518
all 10519
spec 9462 2078 9484
spec 10520 1 10521
spec 10505 142 10522
mp 10245 10523 3803
mp 10491 10524 3803
= 762 17
imp 10526 89
imp 760 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 389 10532
imp 10533 89
imp 5505 10534
imp 10535 89
imp 10536 1151
imp 8539 10537
all 10538
spec 843 5 3803
spec 10539 1 10540
spec 841 17 10541
mp 944 10542 3803
mp 941 10543 3803
subst 10479 1 142 10525 10544
= 70 929
= 695 10354
imp 10547 89
all 10548
imp 10549 89
+ 10359 127
= 956 10551
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
imp 10550 10556
imp 10557 89
= 592 10339
imp 10559 89
all 10560
imp 10561 89
+ 10344 142
= 8131 10563
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
imp 10562 10568
imp 10569 89
* 7883 8131
s 10571
= 5865 10572
imp 10573 89
all 10574
imp 10575 89
* 1 10572
+ 10577 394
= 8157 10578
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
imp 10576 10583
imp 10584 89
* 7883 956
s 10586
= 7 10587
imp 10588 89
all 10589
imp 10590 89
* 1 10587
+ 10592 5
= 8100 10593
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
imp 10591 10598
imp 10599 89
imp 10600 5880
imp 10585 10601
* 10368 8157
s 10603
= 184 10604
imp 10605 89
all 10606
imp 10607 89
* 1 10604
+ 10609 17
= 9463 10610
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
imp 10608 10615
imp 10616 89
* 10368 8100
s 10618
= 7 10619
imp 10620 89
all 10621
imp 10622 89
* 1 10619
+ 10624 5
= 8131 10625
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
imp 10623 10630
imp 10631 89
imp 10632 119
imp 10617 10633
all 10634
= 9721 903
imp 10636 89
all 10637
imp 10638 89
= 9736 7883
imp 10640 89
all 10641
imp 10642 89
= 7884 5
imp 10644 89
all 10645
imp 10646 89
imp 10647 9744
imp 10643 10648
+ 896 1
= 10650 17
imp 10651 89
all 10652
imp 10653 89
= 10650 5
imp 10655 89
all 10656
imp 10657 89
imp 123 10658
imp 10654 10659
all 10660
spec 140 542 3803
spec 10661 2078 10662
spec 10649 896 10663
spec 117 542 3803
mp 9725 10664 10665
mp 10337 10666 3803
mp 10639 3803 10667
spec 10635 127 10668
spec 10602 17 10669
mp 10570 10670 3803
mp 10558 10671 3803
refl 127
law 10673
subst 3047 127 17 10672 10674
refl 1069
law 10676
subst 10546 17 127 10675 10677
subst 10478 1069 142 10545 10678
= 5886 10217
imp 10680 89
all 10681
imp 10682 89
+ 10222 542
= 8131 10684
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
imp 10683 10689
imp 10690 89
= 7819 10287
imp 10692 89
all 10693
imp 10694 89
+ 10292 549
= 8157 10696
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
imp 10695 10701
imp 10702 89
= 7 10287
imp 10704 89
all 10705
imp 10706 89
+ 10292 5
= 8157 10708
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
imp 10707 10713
imp 10714 89
imp 10715 8405
imp 10703 10716
= 184 10371
imp 10718 89
all 10719
imp 10720 89
+ 10376 17
= 9463 10722
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
imp 10721 10727
imp 10728 89
= 7 10371
imp 10730 89
all 10731
imp 10732 89
+ 10376 5
= 9463 10734
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
imp 10733 10739
imp 10740 89
imp 10741 119
imp 10729 10742
all 10743
* 313 9463
s 10745
= 184 10746
imp 10747 89
all 10748
imp 10749 89
* 1 10746
+ 10751 17
= 10425 10752
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
imp 10750 10757
imp 10758 89
= 7 10746
imp 10760 89
all 10761
imp 10762 89
+ 10751 5
= 10425 10764
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
imp 10763 10769
imp 10770 89
imp 10771 119
imp 10759 10772
all 10773
all 10774
v n18
= 10776 492
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
imp 490 10781
imp 10782 89
= 10776 647
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 646 10788
imp 10789 89
imp 10790 119
imp 10783 10791
all 10792
all 10793
all 10794
spec 660 8100 3803
spec 10795 956 10796
spec 10775 2078 10797
spec 10744 394 10798
spec 10717 7399 10799
mp 10691 10800 3803
mp 10230 10801 3803
subst 8405 7399 142 10679 10802
intro 10803
mp 10245 3803 3803
intro 10805
intro 10806
mp 10247 3803 10807
intro 10808
dne 10809
mp 10245 10804 10810
intro 10811
mp 10230 3803 3803
intro 10813
intro 10814
mp 10247 3803 10815
intro 10816
dne 10817
mp 10230 10812 10818
intro 10819
mp 10248 3803 3803
intro 10821
intro 10822
mp 10250 3803 10823
intro 10824
dne 10825
mp 10248 10820 10826
intro 10827
mp 944 3803 3803
intro 10829
intro 10830
mp 10250 3803 10831
intro 10832
dne 10833
mp 944 10828 10834
intro 10835
mp 10251 3803 3803
intro 10837
intro 10838
mp 10253 3803 10839
intro 10840
dne 10841
mp 10251 10836 10842
intro 10843
mp 941 3803 3803
intro 10845
intro 10846
mp 10253 3803 10847
intro 10848
dne 10849
mp 941 10844 10850
intro 10851
mp 10254 10852 3803
mp 10477 3803 10853
intro 10854
gen 10855
mp 10256 3803 10856
intro 10857
dne 10858
mp 10476 3803 10859
intro 10860
gen 10861
mp 10259 10475 10862
intro 10863
dne 10864
mp 5851 3803 10865
intro 10866
gen 10867
mp 10214 10215 10868
intro 10869
dne 10870
mp 37 3803 10871
intro 10872
gen 10873
mp 10211 10212 10874
intro 10875
dne 10876
intro 10877
intro 10878
gen 10879
gen 10880
intro 10881
intro 10882
gen 10883
mp 10040 10197 10884
mp 9937 10006 10885
intro 10886
intro 10887
intro 10888
intro 10889
intro 10890
gen 10891
gen 10892
gen 10893
gen 10894
gen 10895
gen 10896
gen 10897
mp 1013 9931 10898
intro 10899
mp 3086 3803 3803
mp 3097 3803 3803
mp 3121 3803 3803
mp 3164 3803 3803
mp 3178 3803 3803
mp 3209 3803 3803
mp 844 3803 3803
mp 3189 3803 3803
mp 1886 10908 3803
intro 10909
mp 3317 10907 10910
intro 10911
mp 3320 10906 10912
intro 10913
mp 3323 10905 10914
intro 10915
mp 3326 10904 10916
intro 10917
mp 3329 10903 10918
intro 10919
mp 3332 10902 10920
intro 10921
mp 3335 7345 10922
intro 10923
mp 3338 10901 10924
intro 10925
mp 3341 3803 10926
mp 3216 3803 3803
mp 3249 3803 3803
mp 3301 3803 3803
mp 3314 3803 3803
mp 2125 10931 3803
intro 10932
mp 3344 10930 10933
intro 10934
mp 3347 10929 10935
intro 10936
mp 3350 10928 10937
intro 10938
mp 3353 10927 10939
intro 10940
mp 3356 10900 10941
intro 10942
spec 3200 1 3803
mp 3195 3803 3803
intro 10945
intro 10946
mp 3199 10944 10947
intro 10948
dne 10949
= 51 1
imp 10951 89
imp 1120 10952
spec 204 51 3803
spec 10953 1 10954
mp 1120 10955 3803
subst 1205 1 51 3803 5198
mp 10951 10956 10957
intro 10958
mp 1204 10950 10959
imp 294 89
imp 3151 10961
imp 10962 89
imp 10963 89
imp 1211 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
spec 10967 1 3803
mp 1211 3803 3803
* 1361 1
= 10972 142
imp 10973 89
all 10974
imp 10975 89
* 127 127
* 10977 1
= 10978 142
imp 10979 89
all 10980
imp 10981 89
= 10972 10977
imp 10983 89
all 10984
imp 10985 89
* 142 142
= 10978 10987
imp 10988 89
all 10989
imp 10990 89
* 10987 1
= 10992 5
imp 10993 89
all 10994
imp 10995 89
= 10978 5
imp 10997 89
all 10998
imp 10999 89
imp 10996 11000
imp 10991 11001
= 10992 17
imp 11003 89
all 11004
imp 11005 89
imp 944 10996
imp 11006 11007
all 11008
spec 1158 369 3803
spec 11009 1361 11010
spec 11002 127 11011
* 1 1
* 369 11013
= 11014 1361
spec 10984 11013 3803
* 1361 369
= 11017 11013
subst 8529 59 17 3803 8534
subst 1501 17 59 11019 7381
= 11017 1
* 1 369
* 1 11022
* 59 59
* 69 69
= 1 11025
= 11025 1
* 64 64
* 1069 1069
= 11029 1
* 5 64
* 1 11031
* 17 1069
* 5 11033
= 11034 59
= 11033 1
* 64 5
* 1069 1
* 5 70
= 11038 11039
spec 86 1 3803
spec 85 5 11041
spec 11040 5 11042
* 59 5
* 69 17
= 11045 2552
refl 11044
law 11047
subst 11046 59 64 8532 11048
= 1 11045
* 163 1
* 127 59
= 11051 11052
all 11053
spec 86 5 3803
spec 11054 1 11055
spec 84 5 11056
subst 11050 11044 11031 11057 11048
subst 11036 11044 11037 11049 11058
subst 11036 11037 11022 11043 11059
refl 11032
law 11061
subst 11035 11031 11022 11060 11062
spec 11040 64 11042
subst 11030 11032 11023 11063 11064
* 64 59
* 1069 69
= 11067 11038
refl 11066
law 11069
subst 11068 59 64 8532 11070
* 1 69
= 11025 11072
refl 11024
law 11074
subst 11073 59 64 8532 11075
subst 11027 11066 11028 11071 11076
subst 11027 11028 11023 11065 11077
subst 11026 11024 11023 11078 11075
* 1 64
* 5 11080
* 5 1069
* 17 11082
= 11083 1
* 59 64
* 69 1069
* 1 1069
= 11086 11087
refl 11085
law 11089
subst 11088 59 64 8532 11090
= 1 11086
spec 84 64 11056
subst 11092 11085 11081 11093 11090
subst 11084 11085 11028 11091 11094
subst 11084 11028 11032 11064 11095
subst 11084 11032 11023 11063 11096
* 5 11013
* 5 11098
* 17 369
* 17 11100
= 11101 70
= 11100 1
* 1 59
* 5 69
= 11105 59
refl 11104
law 11107
subst 11106 59 64 8532 11108
* 64 1
spec 11040 1 11042
* 59 1
* 69 5
= 11113 64
refl 11112
law 11115
subst 11114 59 64 8532 11116
= 1 11113
spec 84 1 11056
subst 11118 11112 11098 11119 11116
subst 11103 11112 11110 11117 11120
subst 11103 11110 11104 11111 11121
subst 11103 11104 11080 11109 11122
refl 11099
law 11124
subst 11102 11098 11080 11123 11125
* 17 70
= 10972 11127
spec 11054 5 11055
spec 11128 11013 11129
subst 11021 11099 11081 11126 11130
subst 11021 11081 11023 11097 11131
subst 11021 11023 11024 11079 11132
subst 11018 59 17 11020 11133
mp 11015 11016 11134
intro 11135
mp 10986 11012 11136
mp 10982 11137 3803
mp 10976 3803 11138
intro 11139
gen 11140
mp 297 3803 11141
intro 11142
dne 11143
mp 3170 3803 11144
spec 1347 1 3803
spec 1346 5 11146
mp 298 11147 3803
= 0 5
spec 5174 5 5175
spec 8771 5 8772
mp 3400 11151 8774
mp 1221 11152 3803
mp 255 11150 11153
subst 1399 5 0 3803 6502
mp 11149 11154 11155
intro 11156
mp 1340 11148 11157
mp 219 11145 11158
intro 11159
mp 3304 10971 11160
intro 11161
mp 3307 10970 11162
intro 11163
intro 11164
mp 3190 3803 8618
intro 11166
dne 11167
mp 298 11165 11168
intro 11169
intro 10971
intro 11171
mp 3190 3803 11172
intro 11173
dne 11174
mp 1211 11170 11175
intro 11176
mp 3191 11177 3803
mp 10969 3803 11178
intro 11179
gen 11180
mp 3193 10960 11181
intro 11182
dne 11183
intro 11184
intro 11185
gen 11186
gen 11187
mp 3314 10943 11188
intro 11189
imp 3253 2062
all 11191
all 11192
= 5865 3257
imp 11194 89
all 11195
imp 11196 89
+ 3262 394
= 17 11198
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
imp 11197 11203
imp 11204 89
imp 11205 89
imp 11193 11206
imp 11207 89
imp 11208 89
imp 1966 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 11193 3271
imp 11218 89
imp 11219 89
imp 1966 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 3253 2215
all 11229
all 11230
= 592 3257
imp 11232 89
all 11233
imp 11234 89
+ 3262 142
= 17 11236
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
imp 11235 11241
imp 11242 89
imp 11243 89
imp 11231 11244
imp 11245 89
imp 11246 89
imp 1966 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
imp 11231 3271
imp 11256 89
imp 11257 89
imp 1966 11258
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
all 11264
imp 11265 89
imp 11266 119
imp 11255 11267
imp 3253 2303
all 11269
all 11270
imp 11271 11244
imp 11272 89
imp 11273 89
imp 1966 11274
imp 11275 89
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11271 3271
imp 11283 89
imp 11284 89
imp 1966 11285
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
imp 11290 89
all 11291
imp 11292 89
imp 11293 119
imp 11282 11294
all 11295
imp 2443 2270
imp 11297 89
imp 11298 89
imp 1966 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
imp 2454 119
imp 11307 11308
all 11309
all 11310
spec 2286 17 3803
spec 11311 51 11312
spec 11296 1 11313
spec 11268 17 11314
imp 541 2215
all 11316
all 11317
* 313 5
s 11319
= 592 11320
imp 11321 89
all 11322
imp 11323 89
* 1 11320
+ 11325 142
= 17 11326
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
imp 11324 11331
imp 11332 89
imp 11333 89
imp 11318 11334
imp 11335 89
imp 11336 89
imp 1966 11337
imp 11338 89
imp 11339 89
all 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
subst 11345 5 51 3803 3803
mp 11228 11315 11346
spec 3282 17 3803
mp 11217 11347 11348
subst 3214 1 17 11349 3803
mp 3288 3803 11350
mp 1201 11351 3803
intro 11352
intro 11353
imp 3213 89
imp 11355 89
all 11356
spec 3208 1 3803
spec 3207 17 11358
mp 3285 11359 3803
imp 3733 2062
all 11361
all 11362
* 394 394
s 11364
+ 11365 1
* 1121 5
s 11367
= 11366 11368
imp 11369 89
all 11370
imp 11371 89
* 1 11368
+ 11373 11364
= 17 11374
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
imp 11372 11379
imp 11380 89
imp 11381 89
imp 11363 11382
imp 11383 89
imp 11384 89
imp 1966 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 3733 2215
all 11394
all 11395
* 542 542
s 11397
+ 11398 1
= 11399 11368
imp 11400 89
all 11401
imp 11402 89
+ 11373 11397
= 17 11404
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
imp 11403 11409
imp 11410 89
imp 11411 89
imp 11396 11412
imp 11413 89
imp 11414 89
imp 1966 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
imp 2245 10996
imp 11423 11424
imp 1861 11425
imp 3733 2303
all 11427
all 11428
= 592 11368
imp 11430 89
all 11431
imp 11432 89
+ 11373 142
= 17 11434
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
imp 11433 11439
imp 11440 89
imp 11441 89
imp 11429 11442
imp 11443 89
imp 11444 89
imp 1966 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
all 11451
imp 11452 89
imp 2371 2540
imp 11454 89
imp 11455 89
imp 1966 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 11464 944
imp 11453 11465
imp 2598 11466
all 11467
imp 3733 2440
all 11469
all 11470
imp 11471 11442
imp 11472 89
imp 11473 89
imp 1966 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 2454 944
imp 11482 11483
imp 1861 11484
all 11485
all 11486
imp 2368 2692
all 11488
all 11489
imp 11490 2387
imp 11491 89
imp 11492 89
imp 1966 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 2751 944
imp 11501 11502
imp 147 11503
all 11504
all 11505
all 11506
spec 2419 17 3803
spec 11507 845 11508
spec 11487 5 11509
spec 11468 1361 11510
spec 11426 1 11511
= 17 208
imp 11513 89
all 11514
spec 213 5 3803
mp 1340 11516 3803
subst 1501 17 208 3803 7381
= 846 6
imp 11519 89
all 11520
imp 11521 89
imp 259 11522
spec 190 51 3803
spec 11523 1 11524
= 208 51
refl 51
law 11527
subst 11526 0 1 6967 11528
subst 6959 208 51 11529 3803
mp 3284 3803 11530
intro 11531
mp 206 11532 7313
intro 11533
mp 5173 7312 11534
mp 259 11525 11535
subst 1120 208 17 11518 11536
mp 1861 3803 11537
intro 11538
gen 11539
mp 11515 11517 11540
intro 11541
dne 11542
mp 1221 11512 11543
* 127 542
s 11545
+ 11546 1
= 11547 11368
imp 11548 89
all 11549
imp 11550 89
+ 11373 11545
= 17 11552
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
imp 11551 11557
imp 11558 89
imp 11559 89
imp 11396 11560
imp 11561 89
imp 11562 89
imp 1966 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
imp 11266 11571
imp 2082 2303
all 11573
all 11574
s 4556
+ 11576 1
= 11577 2091
imp 11578 89
all 11579
imp 11580 89
+ 2096 4556
= 17 11582
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
imp 11581 11587
imp 11588 89
imp 11589 89
imp 11575 11590
imp 11591 89
imp 11592 89
imp 1966 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 2317 11601
all 11602
spec 2119 17 3803
spec 11603 51 11604
spec 11572 17 11605
mp 11217 11606 11348
mp 11393 11544 11607
mp 2077 11608 3803
mp 11000 11360 11609
spec 3172 1 3803
mp 1211 11611 3803
mp 3155 11612 3803
intro 11613
mp 3155 3803 3803
intro 11615
intro 11616
mp 3213 3803 11617
intro 11618
dne 11619
mp 3155 11614 11620
intro 11621
mp 3213 3803 11172
intro 11623
dne 11624
mp 1211 11622 11625
intro 11626
mp 11355 11627 3803
mp 89 3803 11628
intro 11629
gen 11630
mp 11357 11610 11631
intro 11632
dne 11633
intro 11634
dne 11635
mp 1201 11354 11636
intro 11637
mp 3291 3803 11638
subst 1205 1 17 11349 5198
subst 3214 17 1 11640 3803
intro 11641
mp 1201 3803 3803
intro 11643
intro 11644
mp 3289 3803 11645
intro 11646
dne 11647
mp 1201 11642 11648
intro 11649
mp 3288 3803 3803
intro 11651
intro 11652
mp 3289 3803 11653
intro 11654
dne 11655
mp 3288 11650 11656
intro 11657
mp 3290 11658 3803
intro 11659
mp 3292 11639 11660
intro 11661
intro 11662
intro 11663
intro 11664
gen 11665
gen 11666
gen 11667
mp 3301 11190 11668
intro 11669
imp 3253 2141
all 11671
all 11672
imp 11673 3271
imp 11674 89
imp 11675 89
imp 1966 11676
imp 11677 89
imp 11678 89
all 11679
imp 11680 89
imp 11681 89
all 11682
imp 11683 89
s 7397
+ 11685 1
= 11686 3257
imp 11687 89
all 11688
imp 11689 89
+ 3262 7397
= 17 11691
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
imp 11690 11696
imp 11697 89
imp 11698 89
imp 11673 11699
imp 11700 89
imp 11701 89
imp 1966 11702
imp 11703 89
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
all 11708
imp 11709 89
imp 2168 11710
spec 2119 1 3803
spec 2118 0 11712
spec 11711 51 11713
spec 2005 1 3803
mp 2005 11714 11715
subst 11684 55 1 7233 11716
gen 11717
mp 3283 11670 11718
intro 11719
imp 713 2692
all 11721
all 11722
imp 11723 2066
imp 11724 89
imp 11725 89
imp 1966 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
all 11735
* 5 956
s 11737
+ 11738 1
= 11739 1976
imp 11740 89
all 11741
imp 11742 89
+ 1981 11737
= 142 11744
imp 11745 89
all 11746
imp 11747 89
imp 11748 89
imp 11743 11749
imp 11750 89
imp 355 11751
imp 713 11752
all 11753
all 11754
imp 11755 2066
imp 11756 89
imp 11757 89
imp 1966 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
spec 2124 394 3803
spec 11769 1 11770
= 5865 2472
imp 11772 89
all 11773
imp 11774 89
+ 2477 394
= 17 11776
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
imp 11775 11781
imp 11782 89
imp 11783 89
imp 2695 11784
imp 11785 89
imp 11786 89
imp 1966 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
s 5891
+ 11796 1
= 11797 2472
imp 11798 89
all 11799
imp 11800 89
+ 2477 5891
= 17 11802
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
imp 11801 11807
imp 11808 89
imp 11809 89
imp 2695 11810
imp 11811 89
imp 11812 89
imp 1966 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
all 11819
imp 11820 89
= 184 903
imp 11822 89
all 11823
imp 11824 89
imp 11825 11752
all 11826
all 11827
s 5913
+ 11829 1
* 7883 5
s 11831
= 11830 11832
imp 11833 89
all 11834
imp 11835 89
* 1 11832
+ 11837 5913
= 17 11838
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
imp 11836 11843
imp 11844 89
imp 11845 89
imp 11828 11846
imp 11847 89
imp 11848 89
imp 1966 11849
imp 11850 89
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
= 695 11832
imp 11858 89
all 11859
imp 11860 89
+ 11837 127
= 17 11862
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
imp 11861 11867
imp 11868 89
imp 11869 89
imp 11828 11870
imp 11871 89
imp 11872 89
imp 1966 11873
imp 11874 89
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
= 761 1
imp 11881 11882
imp 11857 11883
= 184 949
imp 11885 89
all 11886
imp 11887 89
* 5 8100
s 11889
+ 11890 1
= 11891 1976
imp 11892 89
all 11893
imp 11894 89
+ 1981 11889
= 142 11896
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 11895 11901
imp 11902 89
imp 355 11903
imp 11888 11904
all 11905
all 11906
* 10368 5
s 11908
= 592 11909
imp 11910 89
all 11911
imp 11912 89
* 1 11909
+ 11914 142
= 17 11915
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
imp 11913 11920
imp 11921 89
imp 11922 89
imp 11907 11923
imp 11924 89
imp 11925 89
imp 1966 11926
imp 11927 89
imp 11928 89
all 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
= 695 11909
imp 11935 89
all 11936
imp 11937 89
+ 11914 127
= 17 11939
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
imp 11938 11944
imp 11945 89
imp 11946 89
imp 11907 11947
imp 11948 89
imp 11949 89
imp 1966 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
imp 11958 119
imp 11934 11959
all 11960
* 5 8131
s 11962
+ 11963 1
= 11964 1976
imp 11965 89
all 11966
imp 11967 89
+ 1981 11962
= 142 11969
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
imp 11968 11974
imp 11975 89
imp 355 11976
imp 2199 11977
all 11978
all 11979
imp 11980 2270
imp 11981 89
imp 11982 89
imp 1966 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11980 2234
imp 11992 89
imp 11993 89
imp 1966 11994
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
imp 12002 119
imp 11991 12003
all 12004
all 12005
spec 2286 542 3803
spec 12006 142 12007
spec 11961 268 12008
spec 11884 17 12009
imp 541 11752
all 12011
all 12012
= 11830 11320
imp 12014 89
all 12015
imp 12016 89
+ 11325 5913
= 17 12018
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
imp 12017 12023
imp 12024 89
imp 12025 89
imp 12013 12026
imp 12027 89
imp 12028 89
imp 1966 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
all 12035
imp 12036 89
imp 2199 11752
all 12038
all 12039
imp 12040 2234
imp 12041 89
imp 12042 89
imp 1966 12043
imp 12044 89
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
+ 949 549
= 184 12052
imp 12053 89
all 12054
imp 12055 89
imp 12056 11752
all 12057
all 12058
s 4662
+ 12060 1
+ 896 394
s 12062
* 12063 5
s 12064
= 12061 12065
imp 12066 89
all 12067
imp 12068 89
* 1 12065
+ 12070 4662
= 17 12071
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
imp 12069 12076
imp 12077 89
imp 12078 89
imp 12059 12079
imp 12080 89
imp 12081 89
imp 1966 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
imp 12051 12090
imp 713 11904
all 12092
all 12093
imp 12094 2066
imp 12095 89
imp 12096 89
imp 1966 12097
imp 12098 89
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
all 12103
imp 12104 89
+ 956 542
= 184 12106
imp 12107 89
all 12108
imp 12109 89
imp 12110 11904
all 12111
all 12112
s 5938
+ 12114 1
+ 903 142
s 12116
* 12117 5
s 12118
= 12115 12119
imp 12120 89
all 12121
imp 12122 89
* 1 12119
+ 12124 5938
= 17 12125
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
imp 12123 12130
imp 12131 89
imp 12132 89
imp 12113 12133
imp 12134 89
imp 12135 89
imp 1966 12136
imp 12137 89
imp 12138 89
all 12139
imp 12140 89
imp 12141 89
all 12142
imp 12143 89
imp 12105 12144
all 12145
imp 11825 2692
all 12147
all 12148
= 5886 11832
imp 12150 89
all 12151
imp 12152 89
+ 11837 542
= 17 12154
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
imp 12153 12159
imp 12160 89
imp 12161 89
imp 12149 12162
imp 12163 89
imp 12164 89
imp 1966 12165
imp 12166 89
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
imp 11888 11752
all 12174
all 12175
imp 12176 11947
imp 12177 89
imp 12178 89
imp 1966 12179
imp 12180 89
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
all 12185
imp 12186 89
imp 713 11977
all 12188
all 12189
imp 12190 2066
imp 12191 89
imp 12192 89
imp 1966 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
+ 8100 542
= 184 12202
imp 12203 89
all 12204
imp 12205 89
imp 12206 11977
all 12207
all 12208
+ 949 142
s 12210
* 12211 5
s 12212
= 2328 12213
imp 12214 89
all 12215
imp 12216 89
* 1 12213
+ 12218 2326
= 17 12219
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
imp 12217 12224
imp 12225 89
imp 12226 89
imp 12209 12227
imp 12228 89
imp 12229 89
imp 1966 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 12201 12238
all 12239
all 12240
imp 12187 12241
* 5 8157
s 12243
+ 12244 1
= 12245 1976
imp 12246 89
all 12247
imp 12248 89
+ 1981 12243
= 142 12250
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
imp 12249 12255
imp 12256 89
imp 355 12257
imp 713 12258
all 12259
all 12260
imp 12261 2066
imp 12262 89
imp 12263 89
imp 1966 12264
imp 12265 89
imp 12266 89
all 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
imp 2322 12258
all 12273
all 12274
imp 12275 2346
imp 12276 89
imp 12277 89
imp 1966 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
all 12284
imp 12285 89
imp 12272 12286
all 12287
all 12288
imp 12105 12289
all 12290
spec 2363 542 3803
spec 12291 394 12292
spec 12242 127 12293
mp 12173 12294 3803
spec 12146 5 12295
spec 12091 1 12296
mp 11734 12297 3803
subst 12037 505 142 3803 12298
mp 11821 12010 12299
mp 11795 12300 3803
= 268 268
= 1620 761
imp 12303 89
spec 12304 1 3803
refl 268
law 12306
mp 12302 12305 12307
intro 12308
subst 2461 268 17 12301 12309
mp 1645 3803 12310
intro 12311
gen 12312
mp 11736 11771 12313
intro 12314
dne 12315
mp 272 3803 12316
intro 12317
gen 12318
mp 146 3803 12319
intro 12320
dne 12321
intro 12322
intro 12323
intro 12324
gen 12325
gen 12326
gen 12327
gen 12328
gen 12329
mp 2420 11720 12330
intro 12331
imp 11575 2184
imp 12333 89
imp 12334 89
imp 1966 12335
imp 12336 89
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
+ 720 2078
= 184 12344
imp 12345 89
all 12346
imp 12347 89
imp 12348 2303
all 12349
all 12350
+ 542 591
s 12352
* 12353 5
s 12354
= 2328 12355
imp 12356 89
all 12357
imp 12358 89
* 1 12355
+ 12360 2326
= 17 12361
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
imp 12359 12366
imp 12367 89
imp 12368 89
imp 12351 12369
imp 12370 89
imp 12371 89
imp 1966 12372
imp 12373 89
imp 12374 89
all 12375
imp 12376 89
imp 12377 89
all 12378
imp 12379 89
imp 12343 12380
all 12381
imp 2359 12382
all 12383
imp 1970 2215
all 12385
all 12386
imp 12387 2157
imp 12388 89
imp 12389 89
imp 1966 12390
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
all 12396
imp 12397 89
+ 549 0
= 184 12399
imp 12400 89
all 12401
imp 12402 89
imp 12403 2215
all 12404
all 12405
s 751
+ 12407 1
+ 394 0
s 12409
* 12410 5
s 12411
= 12408 12412
imp 12413 89
all 12414
imp 12415 89
* 1 12412
+ 12417 751
= 17 12418
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
imp 12416 12423
imp 12424 89
imp 12425 89
imp 12406 12426
imp 12427 89
imp 12428 89
imp 1966 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 12434 89
all 12435
imp 12436 89
imp 12398 12437
all 12438
ind 2359
+ 720 0
= 184 12441
imp 12442 89
all 12443
imp 12444 89
imp 12445 2303
all 12446
all 12447
+ 542 0
s 12449
* 12450 5
s 12451
= 695 12452
imp 12453 89
all 12454
imp 12455 89
* 1 12452
+ 12457 127
= 17 12458
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
imp 12456 12463
imp 12464 89
imp 12465 89
imp 12448 12466
imp 12467 89
imp 12468 89
imp 1966 12469
imp 12470 89
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
all 12475
imp 12476 89
imp 1970 2303
all 12478
all 12479
imp 12480 2157
imp 12481 89
imp 12482 89
imp 1966 12483
imp 12484 89
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
imp 12491 1203
spec 2170 127 3803
spec 12492 1 12493
mp 12398 12494 3803
subst 1205 1 51 12495 5198
spec 53 5 3803
subst 1424 51 1 12496 12497
subst 8529 59 5 12498 8534
imp 541 2303
all 12500
all 12501
= 5865 11320
imp 12503 89
all 12504
imp 12505 89
+ 11325 394
= 17 12507
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
imp 12506 12512
imp 12513 89
imp 12514 89
imp 12502 12515
imp 12516 89
imp 12517 89
imp 1966 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
subst 12526 17 6522 6973 3803
subst 12477 5 59 12499 12527
intro 12528
gen 12529
mp 12439 12440 12530
= 5 4429
imp 12532 89
imp 2454 12533
imp 12534 89
imp 12535 89
all 12536
= 184 2470
imp 12538 89
all 12539
imp 12540 89
imp 12541 2440
all 12542
all 12543
* 948 5
s 12545
= 695 12546
imp 12547 89
all 12548
imp 12549 89
* 1 12546
+ 12551 127
= 17 12552
imp 12553 89
all 12554
imp 12555 89
imp 12556 89
imp 12550 12557
imp 12558 89
imp 12559 89
imp 12544 12560
imp 12561 89
imp 12562 89
imp 1966 12563
imp 12564 89
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
all 12569
imp 12570 89
imp 11490 2540
imp 12572 89
imp 12573 89
imp 1966 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
= 5 4477
imp 12583 89
imp 12582 12584
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
imp 12571 12589
imp 2082 2692
all 12591
all 12592
imp 12593 2184
imp 12594 89
imp 12595 89
imp 1966 12596
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
* 1 549
= 5 12605
imp 12606 89
imp 12051 12607
imp 12608 89
imp 12609 89
all 12610
imp 12611 89
imp 12604 12612
all 12613
spec 2256 142 3803
spec 12614 5 12615
spec 12590 1 12616
mp 12343 12617 3803
+ 896 2470
= 184 12619
imp 12620 89
all 12621
imp 12622 89
imp 12623 2440
all 12624
all 12625
s 3007
+ 12627 1
+ 549 593
s 12629
* 12630 5
s 12631
= 12628 12632
imp 12633 89
all 12634
imp 12635 89
* 1 12632
+ 12637 3007
= 17 12638
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
imp 12636 12643
imp 12644 89
imp 12645 89
imp 12626 12646
imp 12647 89
imp 12648 89
imp 1966 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
all 12655
imp 12656 89
+ 903 7883
= 184 12658
imp 12659 89
all 12660
imp 12661 89
imp 12662 2692
all 12663
all 12664
s 12344
* 12666 5
s 12667
= 695 12668
imp 12669 89
all 12670
imp 12671 89
* 1 12668
+ 12673 127
= 17 12674
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
imp 12672 12679
imp 12680 89
imp 12681 89
imp 12665 12682
imp 12683 89
imp 12684 89
imp 1966 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
* 268 394
* 761 542
= 12695 1
* 127 4429
* 142 2126
= 12698 1620
subst 1399 5 4429 3803 6502
refl 12697
law 12701
subst 12699 4429 5 12700 12702
* 1 2086
= 1 12698
= 12698 1
* 2246 394
* 5 142
* 12708 1
* 5 1620
= 12709 12710
spec 85 127 11041
spec 12711 394 12712
= 12695 4477
spec 7402 1 7403
refl 12694
law 12716
subst 12714 268 2246 12715 12717
= 1 12695
* 761 1
* 142 59
= 12720 12721
* 1586 1
* 394 59
= 12723 12724
all 12725
spec 86 127 3803
spec 12726 1 12727
spec 12722 394 12728
subst 12719 12694 12697 12729 12717
subst 12706 12694 12707 12718 12730
subst 12706 12707 12704 12713 12731
subst 12705 12697 12704 12732 12702
subst 12696 12707 12704 12713 12718
subst 12696 12704 12697 12733 12734
subst 12696 12697 163 12703 12735
imp 541 2692
all 12737
all 12738
* 5913 896
s 12740
+ 12741 1
= 12742 11320
imp 12743 89
all 12744
imp 12745 89
+ 11325 12740
= 17 12747
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 12746 12752
imp 12753 89
imp 12754 89
imp 12739 12755
imp 12756 89
imp 12757 89
imp 1966 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
s 148
+ 142 183
s 4391
= 12769 1
+ 51 3428
+ 394 313
= 1 12772
= 12772 1
+ 142 9002
+ 51 127
+ 394 12776
= 12777 1
+ 51 148
+ 51 4391
= 12780 246
refl 12779
law 12782
subst 12781 148 3428 4549 12783
+ 394 246
+ 51 2518
= 12785 12786
+ 542 8
+ 5 2669
= 12788 12789
all 12790
spec 34 142 3803
spec 12791 51 12792
spec 12787 17 12793
subst 12778 12779 12771 12784 12794
= 12772 2518
= 313 1
spec 6649 51 6650
= 3749 1
s 6533
= 12800 208
refl 9073
law 12802
subst 12801 6522 17 6524 12803
addS 17 0
law 12805
subst 12799 9073 183 12804 12806
refl 3746
law 12808
subst 3829 3746 183 12807 12809
subst 12797 3746 9002 12798 12810
refl 12768
law 12812
subst 12796 183 9002 12811 12813
subst 12774 12775 12771 12795 12814
subst 12773 12768 12771 12815 12813
+ 3428 51
+ 4579 51
= 12818 1
+ 51 142
+ 17 12820
+ 127 246
+ 51 128
= 12822 12823
spec 4447 51 4448
spec 12824 142 12825
+ 17 3831
+ 127 3860
= 12828 128
spec 4547 51 4548
refl 12827
law 12831
subst 12829 3831 12820 12830 12832
spec 4597 51 4598
subst 12819 12827 12821 12833 12834
subst 12819 12821 12771 12826 12835
s 3428
= 1 12818
+ 3428 0
s 12839
+ 4579 0
s 12841
= 12842 208
add0 3428
law 12844
refl 12840
law 12846
subst 12843 12839 3428 12845 12847
addS 3428 0
law 12849
subst 12819 12840 12837 12848 12850
refl 12817
law 12852
subst 12838 12817 12837 12851 12853
= 12769 208
refl 12767
law 12856
subst 12855 148 3428 4549 12857
subst 12770 12837 12817 12854 12858
subst 12770 12817 12771 12836 12859
subst 12770 12771 12768 12816 12860
+ 896 549
= 184 12862
imp 12863 89
all 12864
imp 12865 89
imp 12866 2440
all 12867
all 12868
+ 549 394
s 12870
* 12871 5
s 12872
= 11797 12873
imp 12874 89
all 12875
imp 12876 89
* 1 12873
+ 12878 5891
= 17 12879
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
imp 12877 12884
imp 12885 89
imp 12886 89
imp 12869 12887
imp 12888 89
imp 12889 89
imp 1966 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
+ 903 720
= 184 12899
imp 12900 89
all 12901
imp 12902 89
imp 12903 2692
all 12904
all 12905
s 2318
* 12907 5
s 12908
= 695 12909
imp 12910 89
all 12911
imp 12912 89
* 1 12909
+ 12914 127
= 17 12915
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
imp 12913 12920
imp 12921 89
imp 12922 89
imp 12906 12923
imp 12924 89
imp 12925 89
imp 1966 12926
imp 12927 89
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
s 12899
= 184 12935
imp 12936 89
all 12937
imp 12938 89
imp 12939 2692
all 12940
all 12941
* 127 896
s 12943
+ 12944 1
s 12907
* 12946 5
s 12947
= 12945 12948
imp 12949 89
all 12950
imp 12951 89
* 1 12948
+ 12953 12943
= 17 12954
imp 12955 89
all 12956
imp 12957 89
imp 12958 89
imp 12952 12959
imp 12960 89
imp 12961 89
imp 12942 12962
imp 12963 89
imp 12964 89
imp 1966 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
imp 12934 12973
imp 2082 11752
all 12975
all 12976
* 127 903
s 12978
+ 12979 1
= 12980 2091
imp 12981 89
all 12982
imp 12983 89
+ 2096 12978
= 17 12985
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
imp 12984 12990
imp 12991 89
imp 12992 89
imp 12977 12993
imp 12994 89
imp 12995 89
imp 1966 12996
imp 12997 89
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 11766 13004
all 13005
spec 2119 394 3803
spec 13006 148 13007
spec 12974 268 13008
= 12061 12909
imp 13010 89
all 13011
imp 13012 89
+ 12914 4662
= 17 13014
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
imp 13013 13019
imp 13020 89
imp 13021 89
imp 12906 13022
imp 13023 89
imp 13024 89
imp 1966 13025
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 12582 13033
spec 13034 1 3803
mp 2454 13035 3803
mp 12898 13009 13036
subst 12766 12767 12768 12861 13037
subst 12693 12694 163 12736 13038
intro 13039
mp 12532 3803 3803
intro 13041
intro 13042
mp 12534 3803 13043
intro 13044
dne 13045
mp 12532 13040 13046
intro 13047
mp 2454 3803 3803
intro 13049
intro 13050
mp 12534 3803 13051
intro 13052
dne 13053
mp 2454 13048 13054
intro 13055
mp 12535 13056 3803
mp 12657 3803 13057
intro 13058
gen 13059
mp 12537 12618 13060
intro 13061
dne 13062
intro 13063
gen 13064
intro 13065
gen 13066
mp 12384 12531 13067
intro 13068
gen 13069
gen 13070
gen 13071
mp 2364 12332 13072
intro 13073
imp 12541 2215
all 13075
all 13076
= 592 12546
imp 13078 89
all 13079
imp 13080 89
+ 12551 142
= 17 13082
imp 13083 89
all 13084
imp 13085 89
imp 13086 89
imp 13081 13087
imp 13088 89
imp 13089 89
imp 13077 13090
imp 13091 89
imp 13092 89
imp 1966 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 13077 12560
imp 13102 89
imp 13103 89
imp 1966 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
imp 13112 119
imp 13101 13113
all 13114
all 13115
imp 2285 13116
all 13117
imp 1970 2062
all 13119
all 13120
= 592 1953
imp 13122 89
all 13123
imp 13124 89
+ 1958 142
= 17 13126
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
imp 13125 13131
imp 13132 89
imp 13133 89
imp 13121 13134
imp 13135 89
imp 13136 89
imp 1966 13137
imp 13138 89
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
all 13143
imp 13144 89
imp 13121 2157
imp 13146 89
imp 13147 89
imp 1966 13148
imp 13149 89
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
imp 13156 119
imp 13145 13157
all 13158
all 13159
ind 2285
imp 12398 1203
spec 2170 17 3803
spec 13162 1 13163
mp 13156 13164 3803
subst 1205 1 51 13165 5198
spec 13162 5 13163
mp 13145 13167 3803
subst 768 51 1 13166 13168
intro 13169
intro 13170
gen 13171
gen 13172
mp 13160 13161 13173
= 17 7401
imp 13175 89
imp 11464 13176
imp 13177 89
imp 13178 89
all 13179
= 184 7883
imp 13181 89
all 13182
imp 13183 89
imp 13184 2303
all 13185
all 13186
* 8093 5
s 13188
= 695 13189
imp 13190 89
all 13191
imp 13192 89
* 1 13189
+ 13194 127
= 17 13195
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
imp 13193 13200
imp 13201 89
imp 13202 89
imp 13187 13203
imp 13204 89
imp 13205 89
imp 1966 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
imp 2497 12533
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
imp 13214 13219
imp 2082 2440
all 13221
all 13222
imp 13223 2184
imp 13224 89
imp 13225 89
imp 1966 13226
imp 13227 89
imp 13228 89
all 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
imp 2751 12584
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
imp 13234 13239
all 13240
spec 2256 127 3803
spec 13241 17 13242
spec 13220 5 13243
mp 13101 13244 3803
= 17 4429
imp 13246 89
imp 2497 13247
imp 13248 89
imp 13249 89
all 13250
= 592 13189
imp 13252 89
all 13253
imp 13254 89
+ 13194 142
= 17 13256
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
imp 13255 13261
imp 13262 89
imp 13263 89
imp 13187 13264
imp 13265 89
imp 13266 89
imp 1966 13267
imp 13268 89
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
all 13273
imp 13274 89
= 184 10368
imp 13276 89
all 13277
imp 13278 89
imp 13279 2440
all 13280
all 13281
* 9371 5
s 13283
= 695 13284
imp 13285 89
all 13286
imp 13287 89
* 1 13284
+ 13289 127
= 17 13290
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
imp 13288 13295
imp 13296 89
imp 13297 89
imp 13282 13298
imp 13299 89
imp 13300 89
imp 1966 13301
imp 13302 89
imp 13303 89
all 13304
imp 13305 89
imp 13306 89
all 13307
imp 13308 89
imp 12149 11870
imp 13310 89
imp 13311 89
imp 1966 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
imp 13320 12584
imp 13321 89
imp 13322 89
all 13323
imp 13324 89
imp 13309 13325
spec 12614 127 12615
spec 13326 5 13327
mp 13275 13328 3803
= 4538 1
mp 13246 3803 3803
intro 13331
intro 13332
mp 13248 3803 13333
intro 13334
dne 13335
subst 1501 17 4429 13336 7381
= 4538 4477
= 592 2472
imp 13339 89
all 13340
imp 13341 89
+ 2477 142
= 17 13343
imp 13344 89
all 13345
imp 13346 89
imp 13347 89
imp 13342 13348
imp 13349 89
imp 13350 89
imp 2469 13351
imp 13352 89
imp 13353 89
imp 1966 13354
imp 13355 89
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
all 13360
imp 13361 89
= 5865 11832
imp 13363 89
all 13364
imp 13365 89
+ 11837 394
= 17 13367
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
imp 13366 13372
imp 13373 89
imp 13374 89
imp 12149 13375
imp 13376 89
imp 13377 89
imp 1966 13378
imp 13379 89
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
all 13384
imp 13385 89
imp 13320 768
imp 13386 13387
imp 12176 11923
imp 13389 89
imp 13390 89
imp 1966 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
imp 12187 119
imp 13399 13400
all 13401
spec 13402 5 3803
spec 13388 1 13403
= 127 1971
imp 13405 89
imp 13362 13406
mp 13362 3803 3803
intro 13408
intro 13409
mp 13407 3803 13410
intro 13411
dne 13412
mp 13362 13404 13413
mp 2497 3803 3803
intro 13415
intro 13416
mp 13248 3803 13417
intro 13418
dne 13419
mp 2497 13414 13420
refl 1971
law 13422
subst 13338 5 1 13421 13423
subst 13330 4429 17 13337 13424
mp 13405 3803 3803
intro 13426
intro 13427
mp 13407 3803 13428
intro 13429
dne 13430
subst 5880 1971 17 13425 13431
mp 5851 3803 13432
intro 13433
gen 13434
mp 13251 13329 13435
intro 13436
dne 13437
mp 37 3803 13438
intro 13439
gen 13440
mp 13180 13245 13441
intro 13442
dne 13443
intro 13444
intro 13445
gen 13446
gen 13447
intro 13448
gen 13449
mp 13118 13174 13450
gen 13451
mp 2287 13074 13452
intro 13453
imp 13180 89
= 127 4429
imp 13456 89
imp 2497 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
* 593 17
s 13463
= 7 13464
imp 13465 89
all 13466
imp 13467 89
* 1 13464
+ 13469 5
= 127 13470
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
imp 13468 13475
imp 13476 89
imp 13477 89
all 13478
= 394 348
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
imp 337 13484
imp 13485 89
imp 13486 89
all 13487
imp 13488 89
all 13489
spec 365 5 3803
spec 13490 1 13491
spec 363 127 13492
= 142 4477
imp 13494 89
imp 13320 13495
imp 13496 89
imp 13497 89
all 13498
imp 13499 89
spec 13498 1 3803
= 142 1959
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
imp 1957 13506
imp 13507 89
= 542 348
imp 13509 89
all 13510
imp 13511 89
imp 13512 89
imp 337 13513
imp 13514 89
= 542 2295
imp 13516 89
all 13517
imp 13518 89
imp 13519 89
imp 2294 13520
imp 13521 89
imp 13515 13522
imp 2368 13523
all 13524
all 13525
= 184 2373
imp 13527 89
all 13528
imp 13529 89
+ 2378 17
= 142 13531
imp 13532 89
all 13533
imp 13534 89
imp 13535 89
imp 13530 13536
imp 13537 89
imp 13538 89
imp 13526 13539
imp 13540 89
imp 13541 89
imp 13508 13542
imp 13543 89
imp 13544 89
all 13545
imp 13546 89
spec 2495 17 3803
s 8971
= 846 13549
imp 13550 89
all 13551
imp 13552 89
* 1 13549
+ 13554 51
= 127 13555
imp 13556 89
all 13557
imp 13558 89
imp 13559 89
imp 13553 13560
imp 13561 89
* 1974 142
s 13563
= 2202 13564
imp 13565 89
all 13566
imp 13567 89
* 1 13564
+ 13569 2200
= 394 13570
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
imp 13568 13575
imp 13576 89
imp 2036 13577
imp 2199 13578
all 13579
all 13580
imp 13581 13478
imp 13582 89
imp 13583 89
imp 13562 13584
imp 13585 89
spec 13545 5 3803
mp 13562 3803 3803
= 695 7883
imp 13589 89
all 13590
imp 13591 89
= 7 414
imp 13593 89
all 13594
imp 13595 89
* 1 414
+ 13597 5
= 542 13598
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
imp 13596 13603
imp 13604 89
* 1072 394
s 13606
= 2290 13607
imp 13608 89
all 13609
imp 13610 89
* 1 13607
+ 13612 2288
= 542 13613
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
imp 13611 13618
imp 13619 89
imp 13605 13620
imp 13592 13621
* 1974 542
s 13623
= 2427 13624
imp 13625 89
all 13626
imp 13627 89
* 1 13624
+ 13629 2425
= 549 13630
imp 13631 89
all 13632
imp 13633 89
imp 13634 89
imp 13628 13635
imp 13636 89
imp 558 13637
imp 13279 13638
all 13639
spec 13640 5 3803
spec 13622 1 13641
imp 9744 6634
imp 5912 13643
spec 6643 542 6644
spec 13644 2078 13645
mp 2199 13646 3803
mp 9725 13647 10665
mp 12541 13642 13648
mp 2036 13649 3803
intro 13650
intro 13651
gen 13652
gen 13653
mp 13581 3803 13654
mp 13477 13655 3803
intro 13656
mp 13583 13588 13657
intro 13658
mp 13586 13587 13659
intro 13660
mp 13547 13548 13661
intro 13662
mp 2497 3803 13663
* 948 17
s 13665
= 2128 13666
imp 13667 89
all 13668
imp 13669 89
* 1 13666
+ 13671 2126
= 127 13672
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
imp 13670 13677
imp 13678 89
= 592 13666
imp 13680 89
all 13681
imp 13682 89
+ 13671 142
= 127 13684
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
imp 13683 13689
imp 13690 89
* 8093 127
s 13692
= 5865 13693
imp 13694 89
all 13695
imp 13696 89
* 1 13693
+ 13698 394
= 142 13699
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
imp 13697 13704
imp 13705 89
= 7 13693
imp 13707 89
all 13708
imp 13709 89
+ 13698 5
= 142 13711
imp 13712 89
all 13713
imp 13714 89
imp 13715 89
imp 13710 13716
imp 13717 89
imp 13718 5880
imp 13706 13719
* 9371 142
s 13721
= 184 13722
imp 13723 89
all 13724
imp 13725 89
* 1 13722
+ 13727 17
= 394 13728
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
imp 13726 13733
imp 13734 89
= 7 13722
imp 13736 89
all 13737
imp 13738 89
+ 13727 5
= 394 13740
imp 13741 89
all 13742
imp 13743 89
imp 13744 89
imp 13739 13745
imp 13746 89
imp 13747 119
imp 13735 13748
all 13749
= 184 414
imp 13751 89
all 13752
imp 13753 89
+ 13597 17
= 542 13755
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
imp 13754 13760
imp 13761 89
imp 13605 119
imp 13762 13763
all 13764
all 13765
= 549 492
imp 13767 89
all 13768
imp 13769 89
imp 13770 89
imp 490 13771
imp 13772 89
= 549 647
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
imp 646 13778
imp 13779 89
imp 13780 119
imp 13773 13781
all 13782
all 13783
all 13784
spec 660 17 3803
spec 13785 5 13786
spec 13766 591 13787
spec 13750 127 13788
spec 13720 4429 13789
mp 13691 13790 3803
= 5865 593
imp 13792 89
all 13793
imp 13794 89
= 5886 2078
imp 13796 89
all 13797
imp 13798 89
* 2078 127
s 13800
= 7 13801
imp 13802 89
all 13803
imp 13804 89
* 1 13801
+ 13806 5
= 142 13807
imp 13808 89
all 13809
imp 13810 89
imp 13811 89
imp 13805 13812
imp 13813 89
= 2049 13693
imp 13815 89
all 13816
imp 13817 89
+ 13698 2047
= 142 13819
imp 13820 89
all 13821
imp 13822 89
imp 13823 89
imp 13818 13824
imp 13825 89
imp 13814 13826
imp 13799 13827
imp 12541 13578
all 13829
spec 13830 142 3803
spec 13828 1 13831
spec 107 591 3803
mp 13795 13832 13833
mp 13477 13834 3803
mp 13679 13791 13835
mp 13456 13664 13836
intro 13837
mp 13459 13501 13838
intro 13839
mp 13500 3803 13840
intro 13841
gen 13842
mp 13479 13493 13843
intro 13844
dne 13845
intro 13846
mp 2183 3803 3803
intro 13848
intro 13849
mp 2185 3803 13850
intro 13851
dne 13852
mp 2183 13847 13853
intro 13854
mp 2085 3803 3803
intro 13856
intro 13857
mp 2185 3803 13858
intro 13859
dne 13860
mp 2085 13855 13861
intro 13862
mp 2186 3803 3803
intro 13864
intro 13865
mp 2188 3803 13866
intro 13867
dne 13868
mp 2186 13863 13869
intro 13870
mp 1966 3803 3803
intro 13872
intro 13873
mp 2188 3803 13874
intro 13875
dne 13876
mp 1966 13871 13877
intro 13878
mp 2189 13879 3803
mp 13462 3803 13880
intro 13881
gen 13882
mp 2191 3803 13883
intro 13884
dne 13885
mp 13455 3803 13886
intro 13887
gen 13888
mp 2194 3803 13889
intro 13890
dne 13891
intro 13892
gen 13893
gen 13894
gen 13895
mp 2257 13454 13896
intro 13897
= 592 13549
imp 13899 89
all 13900
imp 13901 89
+ 13554 142
= 127 13903
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
imp 13902 13908
imp 13909 89
= 7 13549
imp 13911 89
all 13912
imp 13913 89
+ 13554 5
= 127 13915
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
imp 13914 13920
imp 13921 89
imp 13922 6959
imp 13910 13923
* 51 127
s 13925
= 184 13926
imp 13927 89
all 13928
imp 13929 89
* 1 13926
+ 13931 17
= 142 13932
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
imp 13930 13937
imp 13938 89
= 7 13926
imp 13940 89
all 13941
imp 13942 89
+ 13931 5
= 142 13944
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
imp 13943 13949
imp 13950 89
imp 13951 119
imp 13939 13952
all 13953
= 542 492
imp 13955 89
all 13956
imp 13957 89
imp 13958 89
imp 490 13959
imp 13960 89
= 542 647
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
imp 646 13966
imp 13967 89
imp 13968 119
imp 13961 13969
all 13970
all 13971
all 13972
spec 660 5 3803
spec 13973 1 13974
spec 658 0 13975
spec 13954 17 13976
spec 13924 51 13977
mp 2156 13978 3803
mp 1966 13979 3803
intro 13980
mp 2156 3803 3803
intro 13982
intro 13983
mp 2158 3803 13984
intro 13985
dne 13986
mp 2156 13981 13987
intro 13988
mp 2144 3803 3803
intro 13990
intro 13991
mp 2158 3803 13992
intro 13993
dne 13994
mp 2144 13989 13995
intro 13996
mp 2159 3803 3803
intro 13998
intro 13999
mp 2161 3803 14000
intro 14001
dne 14002
mp 2159 13997 14003
intro 14004
mp 2161 3803 13874
intro 14006
dne 14007
mp 1966 14005 14008
intro 14009
mp 2162 14010 3803
mp 3284 3803 14011
intro 14012
gen 14013
mp 2164 3803 14014
intro 14015
dne 14016
mp 1201 3803 14017
intro 14018
gen 14019
mp 2167 3803 14020
intro 14021
dne 14022
intro 14023
gen 14024
gen 14025
mp 2171 13898 14026
intro 14027
imp 2195 89
all 14029
imp 14030 89
imp 2123 14031
all 14032
imp 2168 89
all 14034
imp 14035 89
ind 2123
spec 14034 51 3803
mp 2005 14038 11715
intro 14039
mp 14036 14037 14040
imp 13112 89
all 14042
imp 14043 89
spec 14042 2552 3803
= 11547 12546
imp 14046 89
all 14047
imp 14048 89
+ 12551 11545
= 17 14050
imp 14051 89
all 14052
imp 14053 89
imp 14054 89
imp 14049 14055
imp 14056 89
imp 14057 89
imp 13077 14058
imp 14059 89
imp 14060 89
imp 1966 14061
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
all 14067
imp 14068 89
imp 2245 14069
spec 11603 5 11604
spec 14070 1 14071
mp 2077 14072 3803
mp 2116 14045 14073
intro 14074
mp 14044 3803 14075
intro 14076
gen 14077
mp 2122 3803 14078
intro 14079
dne 14080
intro 14081
gen 14082
mp 14033 14041 14083
gen 14084
mp 2125 14028 14085
intro 14086
* 142 542
s 14088
+ 14089 1
= 14090 12546
imp 14091 89
all 14092
imp 14093 89
+ 12551 14088
= 17 14095
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
imp 14094 14100
imp 14101 89
imp 14102 89
imp 13077 14103
imp 14104 89
imp 14105 89
imp 1966 14106
imp 14107 89
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
all 14112
imp 14113 89
* 394 549
s 14115
+ 14116 1
= 14117 13189
imp 14118 89
all 14119
imp 14120 89
+ 13194 14115
= 17 14122
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
imp 14121 14127
imp 14128 89
imp 14129 89
imp 13187 14130
imp 14131 89
imp 14132 89
imp 1966 14133
imp 14134 89
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
imp 1041 355
imp 13184 14142
all 14143
all 14144
imp 14145 89
imp 14129 14146
imp 14147 89
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
all 14152
imp 558 355
imp 13279 14154
all 14155
all 14156
imp 14157 89
imp 13297 14158
imp 14159 89
imp 14160 89
all 14161
imp 14162 89
imp 14163 89
all 14164
imp 14165 89
= 896 722
imp 14167 89
all 14168
imp 14169 89
imp 14170 89
imp 719 14171
imp 14172 89
imp 14173 355
imp 713 14174
all 14175
all 14176
imp 14177 89
imp 709 14178
imp 14179 89
imp 14180 89
all 14181
imp 14182 89
imp 14183 89
all 14184
imp 14185 89
all 14186
all 14187
spec 745 5 3803
spec 14188 1 14189
spec 743 313 14190
spec 14166 945 14191
* 542 720
s 14193
+ 14194 1
= 14195 13284
imp 14196 89
all 14197
imp 14198 89
+ 13289 14193
= 17 14200
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
imp 14199 14205
imp 14206 89
imp 14207 89
imp 13282 14208
imp 14209 89
imp 14210 89
imp 1966 14211
imp 14212 89
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
all 14217
imp 14218 89
s 903
= 184 14220
imp 14221 89
all 14222
imp 14223 89
imp 14224 2692
all 14225
all 14226
* 549 896
s 14228
+ 14229 1
* 9401 5
s 14231
= 14230 14232
imp 14233 89
all 14234
imp 14235 89
* 1 14232
+ 14237 14228
= 17 14238
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
imp 14236 14243
imp 14244 89
imp 14245 89
imp 14227 14246
imp 14247 89
imp 14248 89
imp 1966 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
all 14255
imp 14256 89
= 127 1959
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
imp 1957 14262
imp 14263 89
= 394 2432
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
imp 2431 14269
imp 14270 89
imp 13486 14271
imp 13279 14272
all 14273
all 14274
= 127 14200
imp 14276 89
all 14277
imp 14278 89
imp 14279 89
imp 14199 14280
imp 14281 89
imp 14282 89
imp 14275 14283
imp 14284 89
imp 14285 89
imp 14264 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
spec 14255 5 3803
spec 14289 1 3803
= 846 13926
imp 14294 89
all 14295
imp 14296 89
+ 13931 51
= 142 14298
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
imp 14297 14303
imp 14304 89
= 246 2078
imp 14306 89
all 14307
imp 14308 89
= 246 2470
imp 14310 89
all 14311
imp 14312 89
= 7 863
imp 14314 89
all 14315
imp 14316 89
+ 868 5
= 394 14318
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
imp 14317 14323
imp 14324 89
imp 14325 13922
imp 14313 14326
spec 14144 0 3803
spec 14327 51 14328
spec 250 394 3803
mp 14309 14329 14330
mp 14305 14331 3803
mp 1966 3803 14332
= 5 549
imp 14334 89
* 1974 394
s 14336
= 2290 14337
imp 14338 89
all 14339
imp 14340 89
* 1 14337
+ 14342 2288
= 542 14343
imp 14344 89
all 14345
imp 14346 89
imp 14347 89
imp 14341 14348
imp 14349 89
+ 1974 1
= 14351 7883
imp 14352 89
all 14353
imp 14354 89
= 1273 10368
imp 14356 89
all 14357
imp 14358 89
* 1072 542
s 14360
= 7 14361
imp 14362 89
all 14363
imp 14364 89
* 1 14361
+ 14366 5
= 549 14367
imp 14368 89
all 14369
imp 14370 89
imp 14371 89
imp 14365 14372
imp 14373 89
* 1072 142
s 14375
= 7 14376
imp 14377 89
all 14378
imp 14379 89
* 1 14376
+ 14381 5
= 394 14382
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
imp 14380 14387
imp 14388 89
imp 14374 14389
imp 14359 14390
* 1 720
imp 729 1041
imp 14224 14393
all 14394
spec 14395 6 3803
spec 14391 14392 14396
= 1273 6
imp 14398 89
all 14399
imp 14400 89
imp 6634 14401
spec 190 6 3803
spec 14402 549 14403
mp 2368 14404 3803
mp 14355 14397 14405
= 2427 14361
imp 14407 89
all 14408
imp 14409 89
+ 14366 2425
= 549 14411
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
imp 14410 14416
imp 14417 89
imp 1068 14418
imp 5937 14419
= 2679 9204
imp 14421 89
all 14422
imp 14423 89
+ 9209 2677
= 720 14425
imp 14426 89
all 14427
imp 14428 89
imp 14429 89
imp 14424 14430
imp 14431 89
imp 729 14432
imp 11825 14433
all 14434
spec 14435 5 3803
spec 14420 1 14436
mp 2368 14437 3803
all 14395
s 949
= 184 14440
imp 14441 89
all 14442
imp 14443 89
imp 14444 2022
all 14445
all 14446
= 695 10368
imp 14448 89
all 14449
imp 14450 89
imp 654 1068
imp 14451 14452
imp 14447 14453
s 956
= 184 14455
imp 14456 89
all 14457
imp 14458 89
imp 7797 729
imp 14459 14460
all 14461
all 14462
imp 1041 729
imp 14224 14464
imp 14463 14465
all 14466
imp 7723 2021
imp 541 14468
all 14469
all 14470
imp 558 2021
imp 2029 14472
imp 14471 14473
all 14474
all 14475
= 903 551
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 548 14481
imp 14482 89
imp 9306 14483
imp 541 14484
all 14485
all 14486
= 720 673
imp 14488 89
all 14489
imp 14490 89
imp 14491 89
imp 671 14492
imp 14493 89
imp 14494 7797
imp 2029 14495
imp 14487 14496
all 14497
all 14498
all 14499
imp 9707 558
imp 541 14501
all 14502
all 14503
imp 2036 7723
imp 2029 14505
imp 14504 14506
all 14507
all 14508
all 14509
all 14510
= 8131 2014
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
imp 2012 14516
imp 14517 89
imp 14518 558
imp 541 14519
all 14520
all 14521
= 956 551
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
imp 548 14527
imp 14528 89
imp 2036 14529
imp 2029 14530
imp 14522 14531
all 14532
all 14533
all 14534
all 14535
all 14536
spec 2045 394 3803
spec 14537 142 14538
spec 14511 127 14539
spec 14500 17 14540
spec 14476 2470 14541
spec 14467 5 14542
spec 14454 1 14543
mp 14439 14544 3803
mp 13184 14545 3803
mp 355 14546 3803
mp 1041 14438 14547
mp 14350 14406 14548
intro 14549
= 25 720
imp 14551 89
all 14552
imp 14553 89
imp 769 6634
imp 136 14555
spec 225 5 3803
spec 14556 549 14557
= 695 6
imp 14559 89
all 14560
imp 14561 89
imp 14562 136
spec 282 5 3803
spec 14563 549 14564
mp 13184 14565 3803
mp 14554 14558 14566
mp 14335 14567 3803
mp 2368 14550 14568
mp 2302 3803 14569
intro 14570
* 17 903
s 14572
+ 14573 1
s 6
* 14575 142
s 14576
= 14574 14577
imp 14578 89
all 14579
imp 14580 89
* 1 14577
+ 14582 14572
= 394 14583
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
imp 14581 14588
imp 14589 89
subst 1399 5 549 3803 6502
* 10369 142
s 14592
= 2427 14593
imp 14594 89
all 14595
imp 14596 89
* 1 14593
+ 14598 2425
= 394 14599
imp 14600 89
all 14601
imp 14602 89
imp 14603 89
imp 14597 14604
imp 14605 89
* 7883 127
s 14607
= 7 14608
imp 14609 89
all 14610
imp 14611 89
* 1 14608
+ 14613 5
= 142 14614
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
imp 14612 14619
imp 14620 89
= 7819 14608
imp 14622 89
all 14623
imp 14624 89
+ 14613 549
= 142 14626
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
imp 14625 14631
imp 14632 89
* 10368 142
s 14634
= 7884 14635
imp 14636 89
all 14637
imp 14638 89
* 1 14635
+ 14640 720
= 394 14641
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
imp 14639 14646
imp 14647 89
= 7 14635
imp 14649 89
all 14650
imp 14651 89
+ 14640 5
= 394 14653
imp 14654 89
all 14655
imp 14656 89
imp 14657 89
imp 14652 14658
imp 14659 89
= 549 1
imp 14660 14661
imp 14648 14662
* 14220 394
s 14664
= 184 14665
imp 14666 89
all 14667
imp 14668 89
* 1 14665
+ 14670 17
= 542 14671
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
imp 14669 14676
imp 14677 89
= 7 14665
imp 14679 89
all 14680
imp 14681 89
+ 14670 5
= 542 14683
imp 14684 89
all 14685
imp 14686 89
imp 14687 89
imp 14682 14688
imp 14689 89
imp 14690 119
imp 14678 14691
all 14692
imp 1068 119
imp 891 14694
all 14695
all 14696
= 720 492
imp 14698 89
all 14699
imp 14700 89
imp 14701 89
imp 490 14702
imp 14703 89
= 720 647
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
imp 646 14709
imp 14710 89
imp 14711 119
imp 14704 14712
all 14713
all 14714
all 14715
spec 660 127 3803
spec 14716 17 14717
spec 14697 549 14718
spec 14693 542 14719
spec 14663 1 14720
* 7883 394
s 14722
= 7819 14723
imp 14724 89
all 14725
imp 14726 89
* 1 14723
+ 14728 549
= 542 14729
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
imp 14727 14734
imp 14735 89
= 7884 7883
imp 14737 89
all 14738
imp 14739 89
+ 10368 1
= 14741 10368
imp 14742 89
all 14743
imp 14744 89
* 10368 542
s 14746
= 7 14747
imp 14748 89
all 14749
imp 14750 89
* 1 14747
+ 14752 5
= 549 14753
imp 14754 89
all 14755
imp 14756 89
imp 14757 89
imp 14751 14758
imp 14759 89
imp 14760 14660
imp 14745 14761
spec 14395 549 3803
spec 14762 542 14763
spec 107 2470 3803
mp 14740 14764 14765
mp 14736 14766 3803
mp 14633 14721 14767
= 184 455
imp 14769 89
all 14770
imp 14771 89
* 1 455
+ 14773 17
= 394 14774
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
imp 14772 14779
imp 14780 89
subst 14781 5 549 3803 3803
mp 14621 14768 14782
subst 14606 542 1 14783 3803
subst 14590 549 5 14591 14784
mp 2302 3803 14785
intro 14786
mp 14335 14571 14787
intro 14788
dne 14789
intro 14790
intro 14791
gen 14792
gen 14793
mp 13187 3803 14794
mp 14129 14795 3803
intro 14796
mp 14132 14333 14797
intro 14798
mp 14135 14293 14799
intro 14800
mp 14291 14292 14801
intro 14802
intro 14803
mp 14145 3803 3803
intro 14805
intro 14806
mp 14147 3803 14807
intro 14808
dne 14809
mp 14145 14804 14810
intro 14811
mp 14129 3803 3803
intro 14813
intro 14814
mp 14147 3803 14815
intro 14816
dne 14817
mp 14129 14812 14818
intro 14819
mp 14148 14820 3803
mp 14257 3803 14821
intro 14822
gen 14823
mp 14150 3803 14824
intro 14825
dne 14826
mp 14219 3803 14827
intro 14828
gen 14829
mp 14153 14192 14830
intro 14831
dne 14832
intro 14833
mp 709 3803 3803
intro 14835
intro 14836
mp 2067 3803 14837
intro 14838
dne 14839
mp 709 14834 14840
intro 14841
mp 2065 3803 3803
intro 14843
intro 14844
mp 2067 3803 14845
intro 14846
dne 14847
mp 2065 14842 14848
intro 14849
mp 2068 3803 3803
intro 14851
intro 14852
mp 2070 3803 14853
intro 14854
dne 14855
mp 2068 14850 14856
intro 14857
mp 2070 3803 13874
intro 14859
dne 14860
mp 1966 14858 14861
intro 14862
mp 2071 14863 3803
mp 14141 3803 14864
intro 14865
gen 14866
mp 2073 3803 14867
intro 14868
dne 14869
mp 14114 3803 14870
intro 14871
gen 14872
mp 2076 3803 14873
intro 14874
dne 14875
intro 14876
gen 14877
gen 14878
gen 14879
mp 2120 14087 14880
intro 14881
imp 927 89
all 14883
imp 2021 89
all 14885
imp 14886 89
= 903 348
imp 14888 89
all 14889
imp 14890 89
imp 14891 89
imp 337 14892
imp 14893 89
imp 14894 89
all 14895
imp 14896 89
all 14897
spec 365 542 3803
spec 14898 394 14899
spec 14887 5 14900
= 184 914
imp 14902 89
all 14903
imp 14904 89
+ 919 17
= 720 14906
imp 14907 89
all 14908
imp 14909 89
imp 14910 89
imp 14905 14911
imp 14912 89
= 7 2845
imp 14914 89
all 14915
imp 14916 89
+ 2850 5
= 549 14918
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
imp 14917 14923
imp 14924 89
imp 14925 119
imp 2858 14926
* 593 549
s 14928
= 184 14929
imp 14930 89
all 14931
imp 14932 89
* 1 14929
+ 14934 17
= 720 14935
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
imp 14933 14940
imp 14941 89
= 7 14929
imp 14943 89
all 14944
imp 14945 89
+ 14934 5
= 720 14947
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
imp 14946 14952
imp 14953 89
imp 14954 119
imp 14942 14955
all 14956
= 7 1043
imp 14958 89
all 14959
imp 14960 89
+ 1048 5
= 896 14962
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
imp 14961 14967
imp 14968 89
imp 14969 119
imp 1056 14970
all 14971
all 14972
= 903 492
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
imp 490 14978
imp 14979 89
= 903 647
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
imp 646 14985
imp 14986 89
imp 14987 119
imp 14980 14988
all 14989
all 14990
all 14991
spec 660 394 3803
spec 14992 142 14993
spec 14973 17 14994
spec 14957 1 14995
spec 14927 5 14996
imp 7780 14925
imp 5859 14998
imp 713 14460
all 15000
spec 15001 17 3803
spec 14999 1 15002
mp 5538 15003 3803
mp 927 15004 3803
mp 13605 14997 15005
mp 13762 15006 3803
subst 7780 1 5 15007 3803
mp 14913 3803 15008
intro 15009
gen 15010
mp 14884 14901 15011
intro 15012
dne 15013
intro 15014
intro 15015
intro 15016
gen 15017
gen 15018
gen 15019
gen 15020
gen 15021
gen 15022
gen 15023
mp 2046 14882 15024
intro 15025
imp 393 298
imp 259 15027
all 15028
= 6862 5
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
imp 15029 15034
imp 15035 89
imp 15036 89
imp 259 15037
imp 15038 89
imp 15039 89
all 15040
+ 542 127
+ 15042 1
= 15043 5
imp 15044 89
all 15045
imp 15046 89
imp 15047 89
imp 301 15048
imp 15049 89
imp 15050 89
imp 259 15051
imp 15052 89
imp 15053 89
all 15054
imp 15055 89
spec 311 128 3803
spec 15056 5 15057
imp 2021 355
imp 2199 15059
all 15060
all 15061
imp 15062 89
imp 2269 15063
imp 15064 89
imp 15065 89
all 15066
imp 15067 89
imp 15068 89
all 15069
imp 15070 89
imp 729 680
imp 713 15072
all 15073
all 15074
imp 15075 89
all 15076
= 8 394
imp 15078 89
all 15079
imp 15080 89
imp 15081 298
imp 259 15082
all 15083
imp 2021 680
imp 2199 15085
all 15086
all 15087
imp 15088 89
all 15089
imp 15090 89
imp 7937 15091
imp 15084 15092
imp 259 15093
imp 7797 680
imp 541 15095
all 15096
all 15097
imp 15098 89
all 15099
imp 15100 89
imp 9733 15101
imp 301 15102
imp 259 15103
all 15104
= 949 551
imp 15106 89
all 15107
imp 15108 89
imp 15109 89
imp 548 15110
imp 15111 89
imp 15112 680
imp 541 15113
all 15114
all 15115
imp 15116 89
all 15117
imp 15118 89
imp 9744 15119
imp 301 15120
imp 259 15121
all 15122
all 15123
spec 693 142 3803
spec 15124 127 15125
spec 15105 17 15126
spec 15094 1 15127
mp 259 15128 3803
mp 15029 15129 3803
= 2518 4148
imp 15131 89
all 15132
imp 15133 89
= 2669 15042
imp 15135 89
all 15136
imp 15137 89
imp 15047 7937
imp 15138 15139
= 9721 17
imp 15141 89
all 15142
imp 15143 89
imp 123 9733
imp 15144 15145
all 15146
spec 140 142 3803
spec 15147 4466 15148
spec 15140 1 15149
= 4466 4466
spec 15132 5 3803
refl 4466
law 15153
mp 15151 15152 15154
intro 15155
mp 15134 15150 15156
mp 15033 15157 3803
mp 6851 15130 15158
= 5865 2373
imp 15160 89
all 15161
imp 15162 89
+ 2378 394
= 17 15164
imp 15165 89
all 15166
imp 15167 89
imp 15168 89
imp 15163 15169
imp 15170 89
imp 7797 355
imp 2368 15172
all 15173
all 15174
imp 15175 89
imp 15171 15176
imp 15177 89
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
all 15182
imp 15183 89
* 593 127
s 15185
= 592 15186
imp 15187 89
all 15188
imp 15189 89
* 1 15186
+ 15191 142
= 5 15192
imp 15193 89
all 15194
imp 15195 89
imp 15196 89
imp 15190 15197
imp 15198 89
= 142 1034
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
imp 1032 15204
imp 15205 89
= 127 1034
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
imp 1032 15211
imp 15212 89
imp 15206 15213
imp 2199 15214
all 15215
all 15216
imp 15217 89
imp 15199 15218
imp 15219 89
imp 15220 89
all 15221
imp 15081 446
imp 259 15223
all 15224
= 8 542
imp 15226 89
all 15227
imp 15228 89
imp 15229 527
imp 259 15230
all 15231
* 2078 142
s 15233
= 184 15234
imp 15235 89
all 15236
imp 15237 89
* 1 15234
+ 15239 17
= 5 15240
imp 15241 89
all 15242
imp 15243 89
imp 15244 89
imp 15238 15245
imp 15246 89
= 394 551
imp 15248 89
all 15249
imp 15250 89
imp 15251 89
imp 548 15252
imp 15253 89
imp 15254 565
imp 2368 15255
all 15256
all 15257
imp 15258 89
imp 15247 15259
imp 15260 89
imp 15261 89
all 15262
imp 15263 89
imp 294 15264
imp 15232 15265
imp 523 15266
imp 294 398
imp 259 15268
all 15269
= 5 13755
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
imp 13754 15275
imp 15276 89
= 542 722
imp 15278 89
all 15279
imp 15280 89
imp 15281 89
imp 719 15282
imp 15283 89
= 127 722
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
imp 719 15289
imp 15290 89
imp 15284 15291
imp 541 15292
all 15293
all 15294
imp 15295 89
imp 15277 15296
imp 15297 89
imp 15298 89
all 15299
imp 15300 89
imp 393 15301
imp 15270 15302
imp 389 15303
all 15304
spec 581 1 3803
spec 580 5 15306
spec 15305 127 15307
spec 15267 17 15308
mp 255 15309 3803
mp 15225 15310 3803
= 15043 17
imp 15312 89
all 15313
imp 15314 89
= 128 15042
imp 15316 89
all 15317
imp 15318 89
+ 549 142
= 143 15320
imp 15321 89
all 15322
imp 15323 89
+ 15320 1
= 15325 5
imp 15326 89
all 15327
imp 15328 89
imp 15329 665
imp 15324 15330
= 2518 17
imp 15332 89
all 15333
imp 15334 89
imp 123 6851
imp 15335 15336
all 15337
spec 140 17 3803
spec 15338 4148 15339
spec 15331 5 15340
= 6748 4148
spec 15317 394 3803
spec 6649 394 6650
mp 15342 15343 15344
intro 15345
mp 15319 15341 15346
mp 15315 15347 3803
mp 132 15311 15348
= 5886 2472
imp 15350 89
all 15351
imp 15352 89
+ 2477 542
= 17 15354
imp 15355 89
all 15356
imp 15357 89
imp 15358 89
imp 15353 15359
imp 15360 89
imp 7723 355
imp 2466 15362
all 15363
all 15364
imp 15365 89
imp 15361 15366
imp 15367 89
imp 15368 89
all 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
spec 15372 1 3803
imp 2021 15213
imp 2199 15376
all 15377
all 15378
imp 15379 89
imp 15199 15380
imp 15381 89
spec 15179 17 3803
mp 15199 3803 3803
= 394 1061
imp 15385 89
all 15386
imp 15387 89
imp 15388 89
imp 1060 15389
imp 15390 89
= 142 1061
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
imp 1060 15396
imp 15397 89
imp 15391 15398
imp 5912 15399
= 394 722
imp 15401 89
all 15402
imp 15403 89
imp 15404 89
imp 719 15405
imp 15406 89
imp 15284 15407
imp 2466 15408
all 15409
spec 15410 5 3803
spec 15400 1 15411
mp 2199 15412 3803
imp 7706 15391
imp 5912 15414
imp 7723 15284
imp 2466 15416
all 15417
spec 15418 5 3803
spec 15415 1 15419
mp 2199 15420 3803
mp 2021 15421 3803
mp 15206 15413 15422
intro 15423
intro 15424
gen 15425
gen 15426
mp 15379 15384 15427
intro 15428
mp 15382 15383 15429
intro 15430
mp 15181 15375 15431
intro 15432
intro 15433
mp 15217 3803 3803
intro 15435
intro 15436
mp 15219 3803 15437
intro 15438
dne 15439
mp 15217 15434 15440
intro 15441
intro 15384
intro 15443
mp 15219 3803 15444
intro 15445
dne 15446
mp 15199 15442 15447
intro 15448
mp 15220 15449 3803
mp 15374 3803 15450
intro 15451
gen 15452
mp 15222 15349 15453
intro 15454
dne 15455
mp 15184 3803 15456
intro 15457
gen 15458
mp 15077 15159 15459
intro 15460
dne 15461
intro 15462
mp 15033 3803 3803
intro 15464
intro 15465
mp 15035 3803 15466
intro 15467
dne 15468
mp 15033 15463 15469
intro 15470
mp 15029 3803 3803
intro 15472
intro 15473
mp 15035 3803 15474
intro 15475
dne 15476
mp 15029 15471 15477
intro 15478
mp 15036 3803 3803
intro 15480
intro 15481
mp 15038 3803 15482
intro 15483
dne 15484
mp 15036 15479 15485
intro 15486
mp 259 3803 3803
intro 15488
intro 15489
mp 15038 3803 15490
intro 15491
dne 15492
mp 259 15487 15493
intro 15494
mp 15039 15495 3803
mp 15071 3803 15496
intro 15497
gen 15498
mp 15041 15058 15499
intro 15500
dne 15501
gen 15502
gen 15503
gen 15504
gen 15505
mp 746 15026 15506
intro 15507
imp 729 15213
imp 1097 15509
all 15510
all 15511
imp 15512 89
all 15513
imp 15514 89
imp 294 15515
all 15516
spec 15516 5 3803
mp 9196 15518 9198
intro 15519
imp 9221 15509
all 15521
all 15522
imp 15523 89
all 15524
imp 15525 89
imp 453 15526
imp 15516 15527
all 15528
imp 1970 681
all 15530
all 15531
imp 15532 89
all 15533
imp 15534 89
imp 9233 15535
ind 15516
= 0 348
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
imp 337 15542
imp 15543 89
imp 1041 15544
imp 1970 15545
all 15546
all 15547
spec 15533 0 3803
mp 15548 15549 9270
intro 15550
intro 15551
mp 15536 15537 15552
mp 294 3803 3803
= 184 593
imp 15555 89
all 15556
imp 15557 89
imp 2021 565
imp 15558 15559
all 15560
all 15561
imp 15562 89
all 15563
imp 15564 89
imp 1068 89
all 15566
imp 729 89
all 15568
imp 15569 89
= 896 348
imp 15571 89
all 15572
imp 15573 89
imp 15574 89
imp 337 15575
imp 15576 89
imp 15577 89
all 15578
imp 15579 89
all 15580
spec 365 394 3803
spec 15581 142 15582
spec 15570 5 15583
imp 7797 15291
imp 2082 15585
all 15586
all 15587
imp 15588 89
all 15589
imp 15590 89
= 184 9951
imp 15592 89
all 15593
imp 15594 89
+ 9956 17
= 5 15596
imp 15597 89
all 15598
imp 15599 89
imp 15600 89
imp 15595 15601
imp 15602 89
imp 15407 15291
imp 713 15604
all 15605
all 15606
imp 15607 89
imp 15603 15608
imp 15609 89
imp 15610 89
all 15611
imp 15081 1777
imp 259 15613
all 15614
= 184 9983
imp 15616 89
all 15617
imp 15618 89
+ 9988 17
= 5 15620
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
imp 15619 15625
imp 15626 89
= 542 2014
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
imp 2012 15632
imp 15633 89
= 127 2014
imp 15635 89
all 15636
imp 15637 89
imp 15638 89
imp 2012 15639
imp 15640 89
imp 15634 15641
imp 2199 15642
all 15643
all 15644
imp 15645 89
imp 15627 15646
imp 15647 89
imp 15648 89
all 15649
imp 15650 89
imp 15081 15651
imp 15615 15652
imp 3523 15653
imp 294 2968
imp 259 15655
all 15656
= 5 14906
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
imp 14905 15662
imp 15663 89
= 549 7790
imp 15665 89
all 15666
imp 15667 89
imp 15668 89
imp 7788 15669
imp 15670 89
= 127 7790
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
imp 7788 15676
imp 15677 89
imp 15671 15678
imp 541 15679
all 15680
all 15681
imp 15682 89
imp 15664 15683
imp 15684 89
imp 15685 89
all 15686
imp 15687 89
imp 15229 15688
imp 15657 15689
imp 5615 15690
all 15691
= 720 551
imp 15693 89
all 15694
imp 15695 89
imp 15696 89
imp 548 15697
imp 15698 89
imp 15699 565
imp 541 15700
all 15701
all 15702
imp 15703 89
imp 537 15704
imp 15705 89
imp 15706 89
all 15707
imp 15708 89
imp 294 15709
imp 530 15710
imp 523 15711
all 15712
all 15713
spec 581 5 3803
spec 15714 127 15715
spec 15692 17 15716
spec 15654 1 15717
mp 389 15718 3803
= 8 549
imp 15720 89
all 15721
imp 15722 89
imp 15723 1777
imp 259 15724
spec 15725 1 3803
mp 259 15726 3803
= 25 394
imp 15728 89
all 15729
imp 15730 89
imp 6851 123
imp 15731 15732
spec 140 1 3803
spec 139 127 15734
spec 15733 394 15735
mp 393 15736 3803
mp 9762 15737 3803
mp 15229 15727 15738
intro 15739
intro 15740
gen 15741
mp 401 15719 15742
= 9721 142
imp 15744 89
all 15745
imp 15746 89
imp 9744 123
imp 14554 15748
spec 139 542 15734
spec 15749 127 15750
= 8 720
imp 15752 89
all 15753
imp 15754 89
imp 7467 15755
= 8 896
imp 15757 89
all 15758
imp 15759 89
imp 2021 15760
all 15761
= 8 903
imp 15763 89
all 15764
imp 15765 89
imp 14894 15766
all 15767
all 15768
spec 586 542 3803
spec 15769 394 15770
spec 15762 17 15771
spec 15756 1 15772
mp 1068 15773 3803
mp 15723 15751 15774
mp 15747 15775 3803
mp 393 15743 15776
imp 7723 15641
imp 12541 15778
all 15779
all 15780
imp 15781 89
all 15782
imp 15783 89
spec 15782 1 3803
imp 5567 89
= 695 549
imp 15787 89
all 15788
imp 15789 89
= 542 14962
imp 15791 89
all 15792
imp 15793 89
imp 15794 89
imp 14961 15795
imp 15796 89
= 142 14962
imp 15798 89
all 15799
imp 15800 89
imp 15801 89
imp 14961 15802
imp 15803 89
imp 15797 15804
imp 15790 15805
= 394 7790
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
imp 7788 15811
imp 15812 89
imp 15671 15813
imp 2368 15814
all 15815
spec 15816 5 3803
spec 15806 1 15817
mp 713 15818 3803
imp 7655 15797
imp 15790 15820
imp 9306 15671
imp 2368 15822
all 15823
spec 15824 5 3803
spec 15821 1 15825
mp 713 15826 3803
mp 7797 15827 3803
mp 15407 15819 15828
intro 15829
= 25 542
imp 15831 89
all 15832
imp 15833 89
spec 14556 394 14557
spec 14563 394 14564
mp 2082 15836 3803
mp 15834 15835 15837
mp 15786 15838 3803
mp 713 15830 15839
mp 15291 3803 15840
intro 15841
= 184 7746
imp 15843 89
all 15844
imp 15845 89
+ 7751 17
= 142 15847
imp 15848 89
all 15849
imp 15850 89
imp 15851 89
imp 15846 15852
imp 15853 89
subst 1399 5 394 3803 6502
* 2470 720
s 15856
= 7 15857
imp 15858 89
all 15859
imp 15860 89
* 1 15857
+ 15862 5
= 142 15863
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 15861 15868
imp 15869 89
= 592 9325
imp 15871 89
all 15872
imp 15873 89
+ 9330 142
= 903 15875
imp 15876 89
all 15877
imp 15878 89
imp 15879 89
imp 15874 15880
imp 15881 89
= 5865 9527
imp 15883 89
all 15884
imp 15885 89
+ 9532 394
= 949 15887
imp 15888 89
all 15889
imp 15890 89
imp 15891 89
imp 15886 15892
imp 15893 89
imp 9540 5880
imp 15894 15895
spec 9828 127 9866
spec 15896 1 15897
mp 15882 15898 3803
mp 9338 15899 3803
subst 15870 127 1 15900 3803
intro 15901
= 184 7886
imp 15903 89
all 15904
imp 15905 89
+ 7891 17
= 949 15907
imp 15908 89
all 15909
imp 15910 89
imp 15911 89
imp 15906 15912
imp 15913 89
subst 2969 394 5 15855 8434
subst 15914 5 394 15915 3803
mp 9338 15902 15916
subst 15854 394 5 15855 15917
mp 15291 3803 15918
intro 15919
mp 15786 15842 15920
intro 15921
dne 15922
intro 15923
intro 15924
gen 15925
gen 15926
mp 15588 15785 15927
intro 15928
intro 15929
mp 15607 3803 3803
intro 15931
intro 15932
mp 15609 3803 15933
intro 15934
dne 15935
mp 15607 15930 15936
intro 15937
mp 15603 3803 3803
intro 15939
intro 15940
mp 15609 3803 15941
intro 15942
dne 15943
mp 15603 15938 15944
intro 15945
mp 15610 15946 3803
mp 15784 3803 15947
intro 15948
gen 15949
mp 15612 15777 15950
intro 15951
dne 15952
mp 15591 3803 15953
intro 15954
gen 15955
mp 15567 15584 15956
intro 15957
dne 15958
mp 15565 3803 15959
intro 15960
gen 15961
mp 15514 15554 15962
intro 15963
dne 15964
intro 15965
imp 201 123
imp 6780 15967
spec 139 208 15734
spec 15968 17 15969
spec 117 1 3803
mp 117 15970 15971
mp 453 15972 3803
mp 294 15966 15973
intro 15974
intro 15975
gen 15976
mp 15529 15553 15977
mp 15517 15520 15978
intro 15979
intro 15980
intro 15981
gen 15982
gen 15983
gen 15984
gen 15985
mp 694 15508 15986
intro 15987
+ 500 5
= 15989 394
imp 15990 89
all 15991
imp 15992 89
imp 15993 89
imp 646 15994
imp 15995 89
+ 500 17
= 15997 394
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
imp 490 16002
imp 16003 89
= 695 9951
imp 16005 89
all 16006
imp 16007 89
* 9951 1
+ 16009 127
= 16010 542
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
imp 16008 16015
imp 16016 89
+ 16009 5
= 16018 542
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
imp 9955 16023
imp 16024 89
imp 16025 768
imp 16017 16026
* 9983 1
+ 16028 17
= 16029 549
imp 16030 89
all 16031
imp 16032 89
imp 16033 89
imp 15619 16034
imp 16035 89
+ 16028 5
= 16037 549
imp 16038 89
all 16039
imp 16040 89
imp 16041 89
imp 9987 16042
imp 16043 89
imp 16044 119
imp 16036 16045
all 16046
= 617 720
imp 16048 89
all 16049
imp 16050 89
imp 16051 89
imp 616 16052
imp 16053 89
= 319 720
imp 16055 89
all 16056
imp 16057 89
imp 16058 89
imp 317 16059
imp 16060 89
imp 16061 119
imp 16054 16062
all 16063
all 16064
spec 636 142 3803
spec 16065 332 16066
spec 16047 5 16067
spec 16027 1 16068
imp 9964 16025
* 544 1
+ 16071 5
= 16072 549
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
imp 548 16077
imp 16078 89
imp 558 16079
all 16080
= 720 348
imp 16082 89
all 16083
imp 16084 89
imp 16085 89
imp 337 16086
imp 16087 89
= 339 720
imp 16089 89
all 16090
imp 16091 89
imp 16092 89
imp 337 16093
imp 16094 89
imp 16088 16095
all 16096
all 16097
spec 641 142 3803
spec 16098 127 16099
spec 16081 17 16100
spec 16070 5 16101
mp 499 16102 3803
mp 16004 16069 16103
spec 16070 1 16101
mp 654 16105 3803
mp 15996 16104 16106
intro 16107
intro 16108
gen 16109
gen 16110
gen 16111
gen 16112
gen 16113
mp 661 15988 16114
intro 16115
mp 337 3803 3803
intro 16117
intro 16118
mp 354 3803 16119
intro 16120
dne 16121
mp 337 3803 16122
mp 352 3803 3803
intro 16124
intro 16125
mp 354 3803 16126
intro 16127
dne 16128
spec 15999 1 3803
* 458 5
+ 16131 17
= 16132 1
refl 142
law 16134
subst 5345 142 348 3803 16135
= 16132 42
= 500 491
spec 66 333 3803
spec 16138 1 16139
refl 339
law 16141
subst 16137 338 347 16140 16142
subst 16133 348 142 16136 16143
mp 340 16130 16144
intro 16145
mp 16001 3803 16146
intro 16147
gen 16148
mp 351 16129 16149
intro 16150
dne 16151
mp 343 16123 16152
intro 16153
intro 16154
gen 16155
gen 16156
gen 16157
gen 16158
mp 642 16116 16159
intro 16160
imp 603 89
all 16162
+ 598 17
= 599 16164
= 4456 4516
imp 16166 10476
= 4546 13
= 394 5
imp 16168 16169
all 16170
spec 46 127 3803
spec 16171 17 16172
spec 16167 598 16173
+ 13463 142
= 16175 1
* 593 1
+ 16177 127
+ 13463 127
= 16178 16179
= 695 593
imp 16181 89
all 16182
imp 16183 89
+ 2219 127
= 16185 542
+ 16177 142
= 16187 542
imp 16188 219
imp 16186 16189
imp 9770 16190
= 5865 2470
imp 16192 89
all 16193
imp 16194 89
+ 2372 142
= 16196 549
* 2078 1
+ 16198 394
= 16199 549
imp 16200 219
imp 16197 16201
imp 16195 16202
all 16203
= 5886 7883
imp 16205 89
all 16206
imp 16207 89
+ 2471 394
= 16209 720
* 2470 1
+ 16211 17
= 16212 720
imp 16213 219
imp 16210 16214
imp 16208 16215
all 16216
all 16217
= 592 10368
imp 16219 89
all 16220
imp 16221 89
+ 11831 127
= 16223 896
* 7883 1
+ 16225 17
= 16226 896
imp 16227 219
imp 16224 16228
imp 16222 16229
all 16230
all 16231
all 16232
= 599 903
= 602 903
imp 16235 219
imp 16234 16236
imp 597 16237
all 16238
all 16239
all 16240
all 16241
spec 611 394 3803
spec 16242 142 16243
spec 16233 17 16244
spec 16218 127 16245
spec 16204 1 16246
spec 16191 5 16247
mp 16184 16248 3803
mp 603 16249 3803
mp 600 16250 3803
mp 123 6607 16251
= 5865 2078
imp 16253 89
all 16254
imp 16255 89
= 16175 542
= 16178 542
imp 16258 294
imp 16257 16259
imp 16256 16260
= 5886 2470
imp 16262 89
all 16263
imp 16264 89
+ 2372 394
= 16266 549
+ 16198 142
= 16268 549
imp 16269 219
imp 16267 16270
imp 16265 16271
all 16272
= 7819 7883
imp 16274 89
all 16275
imp 16276 89
+ 2471 542
= 16278 720
imp 16279 16214
imp 16277 16280
all 16281
all 16282
spec 16233 127 16244
spec 16283 17 16284
spec 16273 5 16285
spec 16261 1 16286
mp 597 16287 3803
mp 600 16288 3803
mp 603 16289 3803
mp 219 16252 16290
subst 1399 5 1 16291 6502
subst 1205 1 5 16292 5198
refl 16164
law 16294
subst 16180 5 1 16293 16295
= 1 16185
refl 602
law 16298
subst 16297 602 394 3803 16299
subst 8405 602 16164 16296 16300
subst 16176 394 16164 16301 3803
mp 16165 16174 16302
mp 5851 3803 16303
intro 16304
gen 16305
mp 16163 3803 16306
intro 16307
dne 16308
mp 37 3803 16309
intro 16310
gen 16311
mp 620 3803 16312
intro 16313
dne 16314
intro 16315
mp 628 3803 3803
intro 16317
intro 16318
mp 630 3803 16319
intro 16320
dne 16321
mp 628 16316 16322
intro 16323
mp 317 3803 3803
intro 16325
intro 16326
mp 630 3803 16327
intro 16328
dne 16329
mp 317 16324 16330
intro 16331
mp 631 16332 3803
intro 16333
mp 621 3803 3803
intro 16335
intro 16336
mp 623 3803 16337
intro 16338
dne 16339
mp 621 16334 16340
intro 16341
mp 616 3803 3803
intro 16343
intro 16344
mp 623 3803 16345
intro 16346
dne 16347
mp 616 16342 16348
intro 16349
mp 624 16350 3803
intro 16351
intro 16352
gen 16353
gen 16354
gen 16355
gen 16356
mp 637 16161 16357
intro 16358
+ 5 347
= 16360 142
spec 15729 347 3803
* 5 458
+ 17 16363
= 16364 1
spec 3880 347 3881
subst 16365 348 142 16136 16366
mp 16361 16362 16367
intro 16368
mp 15731 3803 16369
intro 16370
gen 16371
mp 351 16129 16372
intro 16373
dne 16374
intro 16375
gen 16376
gen 16377
gen 16378
gen 16379
mp 587 16359 16380
intro 16381
* 1913 1
* 9951 17
s 16384
= 16383 16385
imp 16386 89
all 16387
imp 16388 89
imp 786 16389
all 16390
imp 16391 89
all 16392
imp 219 398
imp 259 16394
all 16395
* 7469 1
* 878 17
s 16398
= 16397 16399
imp 16400 89
all 16401
imp 16402 89
imp 453 16403
all 16404
imp 16405 89
all 16406
imp 16407 89
imp 16396 16408
imp 389 16409
spec 472 17 3803
spec 16410 5 16411
mp 523 16412 3803
mp 530 16413 3803
+ 9956 127
= 5 16415
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
imp 16008 16420
imp 16421 89
imp 729 15291
imp 713 16423
all 16424
all 16425
imp 16426 89
imp 16422 16427
imp 16428 89
imp 16429 89
all 16430
imp 16431 89
s 16131
* 457 394
+ 16434 17
* 16433 16435
+ 394 16436
= 16437 492
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
imp 490 16442
imp 16443 89
* 9983 127
s 16445
* 9982 549
+ 16447 142
* 16446 16448
+ 549 16449
= 16450 551
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
imp 548 16455
imp 16456 89
imp 558 16457
imp 541 16458
all 16459
all 16460
imp 16461 89
imp 16444 16462
imp 16463 89
s 338
* 332 142
+ 16466 5
* 16465 16467
+ 142 16468
spec 16430 16469 3803
= 25 457
imp 16471 89
all 16472
imp 16473 89
imp 136 14562
spec 190 5 3803
spec 16475 332 16476
= 143 457
imp 16478 89
all 16479
imp 16480 89
= 25 142
imp 16482 89
all 16483
imp 16484 89
= 128 394
imp 16486 89
all 16487
imp 16488 89
imp 6851 136
imp 16489 16490
spec 6789 127 6790
spec 16491 332 16492
mp 16485 16493 3803
+ 862 1
= 16495 457
imp 16496 89
all 16497
imp 16498 89
= 143 862
imp 16500 89
all 16501
imp 16502 89
= 2518 1014
imp 16504 89
all 16505
imp 16506 89
+ 1014 1
= 16508 5
imp 16509 89
all 16510
imp 16511 89
imp 16512 6851
imp 16507 16513
spec 7940 13925 7941
spec 16514 332 16515
= 127 13925
imp 5880 6851
spec 125 127 3803
spec 16518 13925 16519
= 1 862
spec 56 127 3803
refl 13925
law 16523
subst 16521 13925 127 16522 16524
mp 16517 16520 16525
mp 16503 16516 16526
= 16508 598
imp 16528 89
all 16529
imp 16530 89
imp 6851 16531
imp 5388 16532
= 246 593
imp 16534 89
all 16535
imp 16536 89
+ 8971 1
= 16538 2219
imp 16539 89
all 16540
imp 16541 89
imp 123 16542
imp 16537 16543
all 16544
= 16538 163
imp 16546 89
all 16547
imp 16548 89
imp 123 16549
imp 523 16550
all 16551
all 16552
spec 172 51 3803
spec 16553 183 16554
spec 16545 127 16555
spec 16533 127 16556
spec 250 17 3803
mp 5384 16557 16558
spec 107 127 3803
mp 6847 16559 16560
mp 16499 16527 16561
mp 16481 16494 16562
mp 16474 16477 16563
mp 490 3803 16564
* 1 16467
+ 16566 142
* 16567 333
+ 16568 5
= 16469 16569
spec 16439 16567 3803
s 500
* 16572 16435
+ 394 16573
* 1 16435
+ 16575 394
* 16576 458
+ 16577 17
= 16574 16578
s 16009
* 9950 542
+ 16581 5
* 16580 16582
+ 542 16583
* 1 16582
+ 16585 542
* 16586 9951
+ 16587 5
= 16584 16588
all 16589
s 16028
* 9982 17
+ 16592 5
* 16591 16593
+ 17 16594
* 1 16593
+ 16596 17
* 16597 9983
+ 16598 5
= 16595 16599
all 16600
all 16601
spec 485 332 3803
spec 16602 142 16603
spec 16590 5 16604
spec 16579 1 16605
mp 16570 16571 16606
intro 16607
mp 16441 16565 16608
intro 16609
mp 16444 3803 16610
= 16071 16449
imp 16612 89
all 16613
imp 16614 89
* 914 1
= 16616 5
imp 16617 89
all 16618
imp 16619 89
+ 720 5
= 16621 14906
imp 16622 89
all 16623
imp 16624 89
imp 16625 89
imp 14905 16626
imp 16627 89
imp 16620 16628
imp 14913 16629
+ 16581 127
* 16385 16631
= 184 7767
imp 16633 89
all 16634
imp 16635 89
+ 7772 17
= 896 16637
imp 16638 89
all 16639
imp 16640 89
imp 16641 89
imp 16636 16642
imp 16643 89
* 7767 1
= 16645 5
imp 16646 89
all 16647
imp 16648 89
+ 896 5
= 16650 16637
imp 16651 89
all 16652
imp 16653 89
imp 16654 89
imp 16636 16655
imp 16656 89
imp 16649 16657
imp 16644 16658
all 16659
* 898 1
= 16661 5
imp 16662 89
all 16663
imp 16664 89
+ 903 5
= 16666 905
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
imp 902 16671
imp 16672 89
imp 16665 16673
imp 912 16674
all 16675
all 16676
+ 949 5
= 16678 492
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
imp 490 16683
imp 16684 89
imp 504 16685
imp 10072 16686
all 16687
all 16688
all 16689
spec 518 542 3803
spec 16690 394 16691
spec 16677 5 16692
spec 16660 1 16693
spec 16630 16632 16694
mp 558 16695 3803
= 16071 16446
imp 16697 89
all 16698
imp 16699 89
* 2078 549
s 16701
* 16702 142
s 16703
= 16616 16704
imp 16705 89
all 16706
imp 16707 89
* 16704 5
= 16616 16709
imp 16710 89
all 16711
imp 16712 89
imp 16708 16713
= 16645 17
imp 16715 89
all 16716
imp 16717 89
= 16645 69
imp 16719 89
all 16720
imp 16721 89
imp 16718 16722
all 16723
spec 279 1913 3803
spec 16724 16385 16725
spec 16714 16631 16726
* 7428 1
= 16728 16704
imp 16729 89
all 16730
imp 16731 89
imp 5632 16732
spec 16733 5 3803
mp 541 16734 3803
mp 16700 16727 16735
mp 16615 16696 16736
intro 16737
intro 16738
gen 16739
gen 16740
mp 16461 16611 16741
intro 16742
mp 16464 16470 16743
intro 16744
mp 16432 3803 16745
intro 16746
gen 16747
mp 16393 16414 16748
intro 16749
dne 16750
intro 16751
intro 16752
intro 16753
gen 16754
gen 16755
gen 16756
gen 16757
mp 582 16382 16758
intro 16759
mp 490 3803 3803
intro 16761
intro 16762
mp 498 3803 16763
intro 16764
dne 16765
mp 490 3803 16766
mp 496 3803 3803
intro 16768
intro 16769
mp 498 3803 16770
intro 16771
dne 16772
= 6874 16415
imp 16774 89
all 16775
imp 16776 89
= 16009 17
imp 16778 89
all 16779
+ 549 127
+ 9988 142
= 16781 16782
imp 16783 89
all 16784
imp 16785 89
* 8 9951
+ 16787 127
= 6874 16788
spec 16784 8 3803
* 18 9983
+ 16791 142
= 4516 16792
* 5 9951
+ 16794 127
refl 542
law 16796
subst 7967 542 16795 3803 16797
* 17 9983
+ 16799 142
+ 16800 1
= 16801 16792
* 9983 5
= 1 16803
refl 16009
law 16805
subst 16804 16009 17 3803 16806
subst 1501 17 16009 16807 7381
+ 16800 16803
= 16809 1
* 142 394
* 1 16811
* 5 16811
+ 1971 127
+ 16813 16814
+ 5 16815
+ 4429 16816
+ 16812 16817
+ 1 16818
= 1 16792
= 16792 1
+ 16813 1971
+ 5 16822
+ 4429 16823
+ 16812 16824
+ 1 16825
+ 16826 127
* 394 542
* 5 16828
* 17 16828
+ 16830 4538
+ 17 16831
+ 2126 16832
+ 16829 16833
+ 5 16834
+ 16835 142
= 16836 1
+ 16825 127
+ 1 16838
+ 16834 142
+ 5 16840
= 16841 8
= 16840 1
+ 16824 127
+ 16812 16844
+ 16833 142
+ 16829 16846
+ 16829 1
= 16847 16848
= 16846 1
+ 16823 127
+ 4429 16851
+ 16832 142
+ 2126 16853
= 16854 4440
= 16853 1
+ 16822 127
+ 5 16857
+ 16831 142
+ 17 16859
= 16860 25
+ 16831 1
+ 16830 4544
= 16862 16863
* 542 549
* 127 16865
+ 16866 5
+ 16867 1
+ 16866 8
= 16868 16869
all 16870
spec 23 16813 3803
spec 16871 1971 16872
spec 16864 127 16873
refl 16858
law 16875
subst 16861 16857 16815 16874 16876
+ 16832 1
+ 17 16862
= 16878 16879
spec 8927 16822 8928
spec 16880 127 16881
subst 16856 16858 16816 16877 16882
refl 16852
law 16884
subst 16855 16851 16816 16883 16885
+ 16833 1
+ 2126 16878
= 16887 16888
spec 4511 16823 4512
spec 16889 127 16890
subst 16850 16852 16817 16886 16891
refl 16845
law 16893
subst 16849 16844 16817 16892 16894
+ 16834 1
+ 16829 16887
= 16896 16897
* 17 16865
+ 16899 5
+ 16900 1
+ 16899 8
= 16901 16902
all 16903
spec 23 16812 3803
spec 16904 16824 16905
spec 16898 127 16906
subst 16843 16845 16818 16895 16907
refl 16839
law 16909
subst 16842 16838 16818 16908 16910
+ 16835 1
+ 5 16896
= 16912 16913
spec 23 1 3803
spec 22 16825 16915
spec 16914 127 16916
subst 16837 16839 16819 16911 16917
= 16792 4456
= 16791 1
+ 16811 394
+ 51 16921
* 13 16922
+ 16828 542
+ 51 16924
* 6698 16925
= 16926 1
+ 16812 4429
+ 1 16928
+ 16929 16823
+ 16829 2126
+ 5 16931
+ 16932 16832
= 16933 1
+ 16928 16823
+ 1 16935
+ 16931 16832
+ 5 16937
= 16938 8
+ 16931 1
+ 16829 4440
= 16940 16941
spec 16904 4429 16905
spec 16942 16823 16943
refl 16936
law 16945
subst 16939 16935 16825 16944 16946
+ 16932 1
+ 5 16940
= 16948 16949
spec 22 16928 16915
spec 16950 16823 16951
subst 16934 16936 16826 16947 16952
* 1 16922
* 5 16922
+ 16954 16955
* 5 16925
* 17 16925
+ 16957 16958
= 16959 1
+ 16929 16955
+ 16932 16958
= 16962 16948
= 16958 1
* 5 51
* 5 16921
+ 16965 16966
* 17 51
* 17 16924
+ 16968 16969
= 16970 1
+ 5 16966
+ 17 16969
= 16973 25
+ 16828 1
* 17 16975
+ 16830 70
= 16976 16977
* 127 8
+ 163 268
= 16979 16980
all 16981
spec 74 5 3803
spec 16982 16811 16983
spec 16978 394 16984
refl 16972
law 16986
subst 16974 16966 16822 16985 16987
+ 1 16969
= 16970 16989
refl 16967
law 16991
subst 16990 16965 5 12497 16992
subst 16971 16972 16823 16988 16993
* 17 246
+ 16968 70
= 16995 16996
spec 16982 51 16983
spec 16997 16921 16998
subst 16964 16967 16823 16994 16999
refl 16961
law 17001
subst 16963 16955 16823 17000 17002
+ 1 16958
= 16959 17004
= 16957 1
* 1 16921
+ 52 17007
* 5 16924
+ 16965 17009
= 17010 1
+ 1 17007
+ 5 17009
= 17013 8
* 5 16975
+ 16829 59
= 17015 17016
spec 74 1 3803
spec 73 16811 17018
spec 17017 394 17019
refl 17012
law 17021
subst 17014 17007 16928 17020 17022
+ 1 17009
= 17010 17024
spec 53 1 3803
refl 17008
law 17027
subst 17025 52 1 17026 17028
subst 17011 17012 16929 17023 17029
* 5 246
+ 16965 59
= 17031 17032
spec 73 51 17018
spec 17033 16921 17034
subst 17006 17008 16929 17030 17035
refl 16956
law 17037
subst 17005 16954 16929 17036 17038
subst 16960 16961 16930 17003 17039
* 6698 1
+ 59 70
= 17041 17042
spec 80 1 3803
spec 79 5 17044
spec 17043 16922 17045
subst 16927 16956 16930 17040 17046
subst 16927 16930 16826 16953 17047
* 13 9951
* 6698 9983
= 17050 17041
= 9983 1
+ 16921 51
+ 16924 51
= 17054 1
+ 51 394
+ 16811 17056
+ 16828 246
+ 51 16975
= 17058 17059
+ 16865 8
+ 16865 1
+ 5 17062
= 17061 17063
all 17064
spec 34 16811 3803
spec 17065 51 17066
spec 17060 394 17067
+ 16811 3860
+ 542 51
+ 16828 17070
= 17071 16975
+ 1 542
= 2669 17073
spec 15 394 3803
spec 17074 51 17075
refl 17069
law 17077
subst 17072 3860 17056 17076 17078
+ 16924 1
+ 16828 2669
= 17080 17081
+ 16865 5
+ 17083 1
= 17084 17061
all 17085
spec 23 16811 3803
spec 17086 394 17087
spec 17082 51 17088
subst 17055 17069 17057 17079 17089
subst 17055 17057 16922 17068 17090
s 16921
= 1 17054
+ 16921 0
s 17094
+ 16924 0
s 17096
= 17097 208
add0 16921
law 17099
refl 17095
law 17101
subst 17098 17094 16921 17100 17102
addS 16921 0
law 17104
subst 17055 17095 17092 17103 17105
refl 17053
law 17107
subst 17093 17053 17092 17106 17108
= 9983 208
= 9982 1
* 12820 394
* 17056 542
= 17113 1
+ 394 16811
spec 17074 16811 17075
+ 1014 16811
+ 847 16828
+ 1 16828
= 17118 17119
spec 56 394 3803
refl 17117
law 17122
subst 17120 1014 394 17121 17123
* 17056 1
+ 55 1588
= 17125 17126
spec 7248 142 7249
spec 17127 394 17128
subst 17114 17117 17115 17124 17129
subst 17114 17115 16921 17116 17130
= 9982 4477
= 593 1
= 1 3860
= 3860 1
s 7097
= 12410 208
add0 142
law 17138
refl 17136
law 17140
subst 17137 7097 142 17139 17141
addS 142 0
law 17143
subst 17135 17136 591 17142 17144
refl 3831
law 17146
subst 17134 3831 591 17145 17147
subst 17133 3831 12820 12830 17148
refl 9950
law 17150
subst 17132 591 12820 17149 17151
subst 17111 17112 16921 17131 17152
refl 9951
law 17154
subst 17110 9950 16921 17153 17155
subst 17052 17092 17053 17109 17156
subst 17052 17053 16922 17091 17157
refl 17049
law 17159
subst 17051 9951 16922 17158 17160
= 16791 9988
refl 16787
law 17163
subst 17162 8 13 3882 17164
subst 16920 17049 16923 17161 17165
subst 16920 16923 16826 17048 17166
refl 16788
law 17168
subst 16919 16787 16826 17167 17169
subst 16821 16827 16819 16918 17170
subst 16820 16788 16819 17171 17169
+ 16816 16929
+ 4538 142
+ 16830 17174
+ 17 17175
+ 17176 16932
= 17177 1
+ 4429 16815
+ 16812 17179
+ 1 17180
+ 5 17181
+ 2126 17175
+ 16829 17183
+ 5 17184
+ 17 17185
= 17186 1
+ 5 17180
+ 1 17188
+ 17 17184
+ 5 17190
= 17191 8
= 17190 1
+ 5 17179
+ 16812 17194
+ 17 17183
+ 16829 17196
= 17197 16848
+ 17 4440
+ 2126 25
= 17199 17200
spec 8912 4429 8913
spec 17201 16815 17202
refl 17195
law 17204
subst 17198 17194 16817 17203 17205
+ 17 16848
+ 16829 25
= 17207 17208
spec 8912 16812 8913
spec 17209 17179 17210
subst 17193 17195 16818 17206 17211
refl 17189
law 17213
subst 17192 17188 16818 17212 17214
spec 8912 1 8913
spec 32 17180 17216
subst 17187 17189 16819 17215 17217
+ 16815 16929
+ 5 17219
+ 17175 16932
+ 17 17221
= 17222 25
= 17221 1
+ 4429 16814
+ 16812 17225
+ 1 17226
+ 16813 17227
+ 2126 17174
+ 16829 17229
+ 5 17230
+ 16830 17231
= 17232 1
+ 16813 17226
+ 1 17234
+ 16830 17230
+ 5 17236
= 17237 8
= 17236 1
+ 16813 17225
+ 16812 17240
+ 16830 17229
+ 16829 17242
= 17243 16848
+ 16830 4440
+ 16830 1
+ 2126 17246
= 17245 17247
+ 16866 1
+ 5 17249
= 16869 17250
all 17251
spec 34 16813 3803
spec 17252 4429 17253
spec 17248 16814 17254
refl 17241
law 17256
subst 17244 17240 17179 17255 17257
+ 16830 16848
+ 16829 17246
= 17259 17260
spec 17252 16812 17253
spec 17261 17225 17262
subst 17239 17241 17180 17258 17263
refl 17235
law 17265
subst 17238 17234 17180 17264 17266
+ 16830 8
+ 5 17246
= 17268 17269
spec 17252 1 17253
spec 17270 17226 17271
subst 17233 17235 17181 17267 17272
+ 16814 16929
+ 16813 17274
+ 17174 16932
+ 16830 17276
= 17277 17246
= 17276 1
+ 16812 4438
+ 1 17280
+ 1971 17281
+ 16829 4494
+ 5 17283
+ 4538 17284
= 17285 1
+ 1971 17280
+ 1 17287
+ 4538 17283
+ 5 17289
= 17290 8
= 17289 1
+ 1971 4438
+ 16812 17293
+ 4538 4494
+ 16829 17295
= 17296 16848
+ 4538 4440
+ 2126 4544
= 17298 17299
+ 4556 1
+ 5 17301
= 4559 17302
all 17303
spec 34 1971 3803
spec 17304 4429 17305
spec 17300 127 17306
refl 17294
law 17308
subst 17297 17293 17225 17307 17309
+ 4538 16848
+ 16829 4544
= 17311 17312
spec 17304 16812 17305
spec 17313 4438 17314
subst 17292 17294 17226 17310 17315
refl 17288
law 17317
subst 17291 17287 17226 17316 17318
+ 4538 8
+ 5 4544
= 17320 17321
spec 17304 1 17305
spec 17322 17280 17323
subst 17286 17288 17227 17319 17324
+ 127 16929
+ 1971 17326
+ 142 16932
+ 4538 17328
= 17329 4544
= 17328 1
+ 127 16928
+ 1 17332
+ 142 16931
+ 5 17334
= 17335 8
= 17334 1
+ 16812 4451
+ 16829 4453
= 17339 16848
refl 17338
law 17341
subst 17340 4451 4438 4459 17342
+ 142 16848
+ 16829 143
= 17344 17345
+ 394 8
+ 5 2518
= 17347 17348
all 17349
spec 34 127 3803
spec 17350 16812 17351
spec 17346 4429 17352
subst 17337 17338 17280 17343 17353
refl 17333
law 17355
subst 17336 17332 17280 17354 17356
spec 17350 1 17351
spec 4446 16928 17358
subst 17331 17333 17281 17357 17359
refl 17327
law 17361
subst 17330 17326 17281 17360 17362
+ 17174 1
+ 4538 143
= 17364 17365
spec 4561 127 4562
spec 17366 16929 17367
subst 17279 17327 17282 17363 17368
subst 17279 17282 17227 17325 17369
refl 17275
law 17371
subst 17278 17274 17227 17370 17372
+ 17175 1
+ 16830 17364
= 17374 17375
spec 16871 16814 16872
spec 17376 16929 17377
subst 17224 17275 17228 17373 17378
subst 17224 17228 17181 17273 17379
refl 17220
law 17381
subst 17223 17219 17181 17380 17382
+ 17176 1
+ 17 17374
= 17384 17385
spec 8927 16815 8928
spec 17386 16929 17387
subst 17178 17220 17182 17383 17388
subst 17178 17182 16819 17218 17389
+ 16816 16009
+ 17176 16803
= 17392 17384
= 16803 1
* 16922 1
* 16925 5
= 17396 1
* 16921 1
+ 55 17398
* 16924 5
+ 1952 17400
= 17401 1
+ 1 17398
+ 5 17400
= 17404 8
= 17400 1
* 16811 1
+ 17407 1588
* 16828 5
+ 17409 3549
= 17410 1
+ 16812 1588
+ 16829 3549
= 17413 16848
refl 17412
law 17415
subst 17414 1588 4429 4480 17416
= 17410 4484
= 17409 1
* 142 4429
* 394 2126
= 17421 1
* 7401 394
* 1971 1
* 5 1588
= 17424 17425
spec 85 142 11041
spec 17426 394 17427
* 1620 394
* 1586 542
= 17430 4477
= 1588 4429
spec 66 142 3803
spec 17432 1 17433
refl 17429
law 17435
subst 17431 1620 7401 17434 17436
= 1 17430
* 3549 1
* 542 59
= 17439 17440
all 17441
spec 86 142 3803
spec 17442 1 17443
spec 12725 394 17444
subst 17438 17429 17420 17445 17436
subst 17422 17429 17423 17437 17446
subst 17422 17423 16812 17428 17447
* 142 1588
* 394 3549
= 17450 1588
refl 17449
law 17452
subst 17451 1588 4429 4480 17453
* 16828 1
* 394 2719
= 17455 17456
spec 17442 394 17443
spec 17457 1 17458
subst 17419 17449 17420 17454 17459
subst 17419 17420 16812 17448 17460
refl 17408
law 17462
subst 17418 17407 16812 17461 17463
subst 17411 17412 16928 17417 17464
* 16924 1
+ 17455 2719
= 17466 17467
* 17083 1
* 16865 1
+ 17470 59
= 17469 17471
all 17472
spec 80 16811 3803
spec 17473 394 17474
spec 17468 1 17475
subst 17406 17408 16928 17465 17476
refl 17403
law 17478
subst 17405 17398 16928 17477 17479
+ 1 17400
= 17401 17481
refl 17399
law 17483
subst 17482 55 1 7233 17484
subst 17402 17403 16929 17480 17485
* 16925 1
+ 55 17466
= 17487 17488
spec 7248 16921 7249
spec 17489 1 17490
subst 17397 17399 16929 17486 17491
= 16803 64
subst 17493 9951 16922 17158 16806
subst 17394 17395 16929 17492 17494
refl 17391
law 17496
subst 17393 16009 16929 17495 17497
+ 1 16803
= 16809 17499
= 16800 1
= 16800 4456
= 16799 1
= 16799 70
refl 16794
law 17505
subst 17504 9951 16922 17158 17506
subst 17503 16955 16823 17000 17507
refl 16795
law 17509
subst 17502 16794 16823 17508 17510
subst 17501 16851 16816 16883 17511
+ 16795 16009
refl 17513
law 17514
subst 17500 16795 16816 17512 17515
subst 16810 17391 17173 17498 17516
subst 16810 17173 16819 17390 17517
subst 16810 16819 16788 17172 17518
subst 16802 16009 17 16808 17519
subst 16793 16795 542 16798 17520
mp 16789 16790 17521
intro 17522
mp 16786 3803 17523
intro 17524
gen 17525
mp 16780 3803 17526
intro 17527
dne 17528
mp 16777 3803 17529
intro 17530
gen 17531
mp 495 16773 17532
intro 17533
dne 17534
mp 509 16767 17535
intro 17536
intro 17537
intro 17538
gen 17539
gen 17540
gen 17541
gen 17542
gen 17543
mp 519 16760 17544
intro 17545
* 696 752
+ 127 17547
= 17548 1
* 1 7399
* 1 929
* 17 10977
* 1 17552
+ 17 929
+ 5 17554
+ 17553 17555
+ 17551 17556
+ 17550 17557
+ 64 17558
* 5 752
+ 17560 127
* 17561 591
+ 17562 17
= 1 17563
= 17563 1
+ 17553 17554
+ 17551 17566
+ 17550 17567
+ 64 17568
+ 17569 5
* 5 945
* 5 7397
* 127 10987
* 5 17573
+ 127 7397
+ 17574 17575
+ 17572 17576
+ 17571 17577
+ 1069 17578
+ 17579 17
= 17580 1
+ 17568 5
+ 64 17582
+ 17578 17
+ 1069 17584
+ 1069 1
= 17585 17586
= 17584 1
+ 17567 5
+ 17550 17589
+ 17577 17
+ 17571 17591
+ 17571 1
= 17592 17593
= 17591 1
+ 17566 5
+ 17551 17596
+ 17576 17
+ 17572 17598
+ 17572 1
= 17599 17600
= 17598 1
+ 17554 5
+ 17553 17603
+ 17575 17
+ 17574 17605
+ 17574 1
= 17606 17607
= 17605 1
+ 5 929
+ 17 17610
+ 127 25
+ 17 128
= 17612 17613
spec 4447 5 4448
spec 17614 929 17615
+ 929 5
+ 17 17617
+ 7397 17
+ 127 17619
= 17620 128
+ 7397 1
+ 1 7397
= 17622 17623
spec 15 929 3803
spec 17624 5 17625
refl 17618
law 17627
subst 17621 17617 17610 17626 17628
+ 17575 1
+ 127 17622
= 17630 17631
spec 4469 929 4470
spec 17632 5 17633
subst 17609 17618 17611 17629 17634
subst 17609 17611 17555 17616 17635
refl 17604
law 17637
subst 17608 17603 17555 17636 17638
+ 17576 1
+ 17574 17630
= 17640 17641
* 142 11364
* 17 17643
+ 17644 5
+ 17645 1
+ 17644 8
= 17646 17647
all 17648
spec 23 17553 3803
spec 17649 17554 17650
spec 17642 5 17651
subst 17602 17604 17556 17639 17652
refl 17597
law 17654
subst 17601 17596 17556 17653 17655
+ 17577 1
+ 17572 17640
= 17657 17658
* 17 16811
+ 17660 5
+ 17661 1
+ 17660 8
= 17662 17663
all 17664
spec 23 17551 3803
spec 17665 17566 17666
spec 17659 5 17667
subst 17595 17597 17557 17656 17668
refl 17590
law 17670
subst 17594 17589 17557 17669 17671
+ 17578 1
+ 17571 17657
= 17673 17674
* 17 2086
+ 17676 5
+ 17677 1
+ 17676 8
= 17678 17679
all 17680
spec 23 17550 3803
spec 17681 17567 17682
spec 17675 5 17683
subst 17588 17590 17558 17672 17684
refl 17583
law 17686
subst 17587 17582 17558 17685 17687
+ 17579 1
+ 1069 17673
= 17689 17690
+ 17617 1
+ 929 8
= 17692 17693
all 17694
spec 23 64 3803
spec 17695 17568 17696
spec 17691 5 17697
subst 17581 17583 17559 17688 17698
= 17563 42
= 17562 1
+ 17551 17
+ 64 17702
* 17703 12776
+ 17572 127
+ 1069 17705
* 17706 12820
= 17707 1
+ 64 17550
+ 17709 17567
+ 1069 17571
+ 17711 1
+ 1069 17593
= 17712 17713
spec 17695 17550 17696
spec 17714 17567 17715
* 64 12776
* 17702 12776
+ 17717 17718
* 1069 12820
* 17705 12820
+ 17720 17721
= 17722 1
+ 17709 17718
+ 17711 17721
= 17725 17712
= 17721 1
+ 17551 17553
+ 17728 17554
+ 17572 17574
+ 17730 1
+ 17572 17607
= 17731 17732
spec 17665 17553 17666
spec 17733 17554 17734
* 17551 12776
* 17 12776
+ 17736 17737
* 17572 12820
* 127 12820
+ 17739 17740
= 17741 1
+ 17728 17737
+ 17730 17740
= 17744 17731
= 17740 1
+ 16968 929
* 127 51
+ 17748 7397
= 17749 17623
spec 53 17 3803
refl 17747
law 17752
subst 17750 16968 17 17751 17753
* 127 246
+ 17748 268
= 17755 17756
* 142 8
+ 761 1620
= 17758 17759
all 17760
spec 74 17 3803
spec 17761 51 17762
spec 17757 127 17763
subst 17746 17747 17554 17754 17764
refl 17743
law 17766
subst 17745 17737 17554 17765 17767
+ 1 17740
= 17741 17769
= 17739 1
* 17551 51
* 17551 127
+ 17772 17773
* 17572 51
* 17572 142
+ 17775 17776
= 17777 1
+ 17551 17773
+ 17572 17776
= 17780 17600
= 17776 1
* 929 127
* 1 17783
* 7397 142
* 5 17785
= 17786 59
* 7397 1
* 127 1620
= 17788 17789
all 12722
spec 86 17 3803
spec 17791 127 17792
spec 17790 127 17793
refl 17784
law 17795
subst 17787 17783 17552 17794 17796
* 17572 1
* 5 17788
= 17798 17799
spec 85 929 11041
spec 17800 127 17801
subst 17782 17784 17553 17797 17802
refl 17779
law 17804
subst 17781 17773 17553 17803 17805
+ 1 17776
= 17777 17807
spec 53 17551 3803
refl 17774
law 17810
subst 17808 17772 17551 17809 17811
subst 17778 17779 17728 17806 17812
* 17572 246
+ 17775 17798
= 17814 17815
* 17660 8
* 17660 5
* 17660 1
+ 17818 17819
= 17817 17820
all 17821
spec 74 17551 3803
spec 17822 51 17823
spec 17816 127 17824
subst 17771 17774 17728 17813 17825
refl 17738
law 17827
subst 17770 17736 17728 17826 17828
subst 17742 17743 17729 17768 17829
* 17705 1
+ 17798 268
= 17831 17832
* 17661 1
+ 17819 59
= 17834 17835
all 17836
spec 80 17551 3803
spec 17837 17 17838
spec 17833 12776 17839
subst 17727 17738 17729 17830 17840
subst 17727 17729 17567 17735 17841
refl 17724
law 17843
subst 17726 17718 17567 17842 17844
+ 1 17721
= 17722 17846
= 17720 1
* 64 51
* 64 127
+ 17849 17850
* 1069 51
* 1069 142
+ 17852 17853
= 17854 1
+ 64 17850
+ 1069 17853
= 17857 17586
spec 11040 127 11042
refl 17856
law 17860
subst 17858 17850 17550 17859 17861
+ 1 17853
= 17854 17863
spec 53 64 3803
refl 17851
law 17866
subst 17864 17849 64 17865 17867
subst 17855 17856 17709 17862 17868
* 1069 246
+ 17852 11038
= 17870 17871
* 929 8
* 929 5
* 929 1
+ 17874 17875
= 17873 17876
all 17877
spec 74 64 3803
spec 17878 51 17879
spec 17872 127 17880
subst 17848 17851 17709 17869 17881
refl 17719
law 17883
subst 17847 17717 17709 17882 17884
subst 17723 17724 17710 17845 17885
* 17706 1
+ 11038 17831
= 17887 17888
* 17617 1
+ 17875 59
= 17890 17891
all 17892
spec 80 64 3803
spec 17893 17702 17894
spec 17889 12776 17895
subst 17708 17719 17710 17886 17896
subst 17708 17710 17569 17716 17897
* 17703 313
* 17706 591
= 17900 17887
= 591 1
spec 4457 51 4458
= 3831 1
= 17136 208
refl 12800
law 17906
subst 17905 6533 127 6535 17907
addS 127 0
law 17909
subst 17904 12800 313 17908 17910
refl 3749
law 17912
subst 3858 3749 313 17911 17913
subst 17902 3749 12776 17903 17914
refl 17899
law 17916
subst 17901 313 12776 17915 17917
* 1 591
= 17562 17919
= 17561 1
+ 64 17551
+ 17922 17
+ 1069 17572
+ 17924 1
+ 1069 17600
= 17925 17926
spec 17695 17551 17696
spec 17927 17 17928
= 17561 4516
= 17560 1
* 1 17610
* 5 25
+ 1069 59
= 17933 17934
spec 73 5 17018
spec 17935 929 17936
= 17560 59
= 752 1
= 752 42
refl 475
law 17941
subst 17940 378 929 7407 17942
subst 17939 17617 17610 17626 17943
refl 478
law 17945
subst 17938 475 17610 17944 17946
subst 17931 17932 17922 17937 17947
refl 479
law 17949
subst 17930 478 17922 17948 17950
subst 17921 17923 17703 17929 17951
refl 480
law 17953
subst 17920 479 17703 17952 17954
subst 17701 17899 17704 17918 17955
subst 17701 17704 17569 17898 17956
refl 481
law 17958
subst 17700 480 17569 17957 17959
subst 17565 17570 17559 17699 17960
subst 17564 481 17559 17961 17959
+ 17553 17610
+ 17551 17963
+ 17550 17964
+ 64 17965
+ 17 17966
+ 17 7397
+ 17574 17968
+ 17572 17969
+ 17571 17970
+ 1069 17971
+ 127 17972
= 17973 1
+ 17 17965
+ 64 17975
+ 127 17971
+ 1069 17977
= 17978 17586
= 17977 1
+ 17 17964
+ 17550 17981
+ 127 17970
+ 17571 17983
= 17984 17593
= 17983 1
+ 17 17963
+ 17551 17987
+ 127 17969
+ 17572 17989
= 17990 17600
= 17989 1
+ 17553 17611
+ 127 17968
+ 17574 17994
= 17995 17607
refl 17993
law 17997
subst 17996 17611 17555 17616 17998
+ 127 17607
+ 17574 128
= 18000 18001
spec 4447 17553 4448
spec 18002 17610 18003
subst 17992 17993 17556 17999 18004
refl 17988
law 18006
subst 17991 17987 17556 18005 18007
+ 127 17600
+ 17572 128
= 18009 18010
spec 4447 17551 4448
spec 18011 17963 18012
subst 17986 17988 17557 18008 18013
refl 17982
law 18015
subst 17985 17981 17557 18014 18016
+ 127 17593
+ 17571 128
= 18018 18019
spec 4447 17550 4448
spec 18020 17964 18021
subst 17980 17982 17558 18017 18022
refl 17976
law 18024
subst 17979 17975 17558 18023 18025
+ 127 17586
+ 1069 128
= 18027 18028
spec 4447 64 4448
spec 18029 17965 18030
subst 17974 17976 17559 18026 18031
= 17548 128
= 17547 1
+ 1 2246
+ 51 18035
* 18036 17610
+ 5 12708
+ 51 18038
* 18039 17968
= 18040 1
+ 17550 17728
+ 64 18042
+ 17610 18043
+ 17571 17730
+ 1069 18045
+ 17968 18046
= 18047 1
+ 17553 929
+ 17551 18049
+ 17550 18050
+ 64 18051
+ 5 18052
+ 17574 7397
+ 17572 18054
+ 17571 18055
+ 1069 18056
+ 17 18057
= 18058 1
+ 5 18051
+ 64 18060
+ 17 18056
+ 1069 18062
= 18063 17586
= 18062 1
+ 5 18050
+ 17550 18066
+ 17 18055
+ 17571 18068
= 18069 17593
= 18068 1
+ 5 18049
+ 17551 18072
+ 17 18054
+ 17572 18074
= 18075 17600
+ 17 17607
+ 17574 25
= 18077 18078
spec 8912 17553 8913
spec 18079 929 18080
refl 18073
law 18082
subst 18076 18072 17963 18081 18083
+ 17 17600
+ 17572 25
= 18085 18086
spec 8912 17551 8913
spec 18087 18049 18088
subst 18071 18073 17964 18084 18089
refl 18067
law 18091
subst 18070 18066 17964 18090 18092
+ 17 17593
+ 17571 25
= 18094 18095
spec 8912 17550 8913
spec 18096 18050 18097
subst 18065 18067 17965 18093 18098
refl 18061
law 18100
subst 18064 18060 17965 18099 18101
+ 17 17586
+ 1069 25
= 18103 18104
spec 8912 64 8913
spec 18105 18051 18106
subst 18059 18061 17966 18102 18107
+ 929 18043
+ 5 18109
+ 7397 18046
+ 17 18111
= 18112 25
= 18111 1
+ 929 18042
+ 64 18115
+ 7397 18045
+ 1069 18117
= 18118 17586
= 18117 1
+ 929 17728
+ 17550 18121
+ 7397 17730
+ 17571 18123
= 18124 17593
= 18123 1
+ 929 17553
+ 17551 18127
+ 7397 17574
+ 17572 18129
= 18130 17600
spec 17624 17553 17625
refl 18128
law 18133
subst 18131 18127 18049 18132 18134
+ 7397 17600
+ 17572 17622
= 18136 18137
+ 16811 8
+ 16811 1
+ 5 18140
= 18139 18141
all 18142
spec 34 929 3803
spec 18143 17551 18144
spec 18138 17553 18145
subst 18126 18128 18050 18135 18146
refl 18122
law 18148
subst 18125 18121 18050 18147 18149
+ 7397 17593
+ 17571 17622
= 18151 18152
spec 18143 17550 18144
spec 18153 17728 18154
subst 18120 18122 18051 18150 18155
refl 18116
law 18157
subst 18119 18115 18051 18156 18158
+ 7397 17586
+ 1069 17622
= 18160 18161
spec 18143 64 18144
spec 18162 18042 18163
subst 18114 18116 18052 18159 18164
refl 18110
law 18166
subst 18113 18109 18052 18165 18167
+ 17968 1
+ 17 17622
= 18169 18170
spec 8927 929 8928
spec 18171 18043 18172
subst 18048 18110 18053 18168 18173
subst 18048 18053 17966 18108 18174
* 51 17610
* 18035 17610
+ 18176 18177
* 51 17968
* 18038 17968
+ 18179 18180
= 18181 1
+ 17610 18177
+ 17968 18180
= 18184 18169
= 18180 1
+ 17550 17553
+ 17922 18187
+ 17571 17574
+ 17924 18189
= 18190 1
+ 17551 18187
+ 64 18192
+ 17572 18189
+ 1069 18194
= 18195 17586
+ 17572 17593
+ 17571 17600
= 18197 18198
+ 17660 1
+ 5 18200
= 17663 18201
all 18202
spec 34 17551 3803
spec 18203 17550 18204
spec 18199 17553 18205
refl 18193
law 18207
subst 18196 18192 18042 18206 18208
spec 17927 18187 17928
subst 18191 18193 18043 18209 18210
* 2246 17610
+ 17932 18212
* 5 17968
* 12708 17968
+ 18214 18215
= 18216 1
+ 17922 18212
+ 17924 18215
= 18219 17925
= 18215 1
* 2246 5
* 2246 929
+ 18222 18223
* 12708 17
* 12708 7397
+ 18225 18226
= 18227 1
+ 17550 18223
+ 17571 18226
= 18230 17593
= 18226 1
* 127 929
* 1 18233
* 142 7397
* 5 18235
= 18236 59
= 18235 1
* 378 127
* 751 142
= 18240 7401
refl 18239
law 18242
subst 18241 378 929 7407 18243
= 1 18240
* 751 1
* 142 268
= 18246 18247
spec 12726 17 12727
spec 18248 127 18249
subst 18245 18239 18233 18250 18243
subst 18238 18239 17783 18244 18251
subst 18238 17783 17552 17794 18252
refl 18234
law 18254
subst 18237 18233 17552 18253 18255
spec 12711 929 12712
subst 18232 18234 17553 18256 18257
refl 18229
law 18259
subst 18231 18223 17553 18258 18260
+ 1 18226
= 18227 18262
= 18225 1
* 1 163
* 5 161
= 18266 59
refl 18265
law 18268
subst 18267 163 7399 7404 18269
spec 12711 5 12712
subst 18264 18265 17550 18270 18271
refl 18224
law 18273
subst 18263 18222 17550 18272 18274
subst 18228 18229 18187 18261 18275
* 12708 25
+ 18225 12709
= 18277 18278
* 1787 8
* 1787 5
* 1787 1
+ 18281 18282
= 18280 18283
all 18284
spec 74 2246 3803
spec 18285 5 18286
spec 18279 929 18287
subst 18221 18224 18187 18276 18288
refl 18218
law 18290
subst 18220 18212 18187 18289 18291
+ 1 18215
= 18216 18293
refl 18213
law 18295
subst 18294 17932 17922 17937 18296
subst 18217 18218 18188 18292 18297
* 18038 1
+ 59 12709
= 18299 18300
spec 79 2246 17044
spec 18301 17610 18302
subst 18186 18213 18188 18298 18303
subst 18186 18188 18043 18211 18304
refl 18183
law 18306
subst 18185 18177 18043 18305 18307
+ 1 18180
= 18181 18309
= 18179 1
* 51 929
+ 1952 18312
* 51 7397
+ 8971 18314
= 18315 1
+ 5 18312
+ 17 18314
= 18318 25
spec 56 929 3803
refl 18317
law 18321
subst 18319 18312 929 18320 18322
+ 1 18314
= 18315 18324
refl 18313
law 18326
subst 18325 1952 5 8976 18327
subst 18316 18317 17610 18323 18328
* 51 25
+ 8971 55
= 18330 18331
spec 9050 5 9051
spec 18332 929 18333
subst 18311 18313 17610 18329 18334
refl 18178
law 18336
subst 18310 18176 17610 18335 18337
subst 18182 18183 18044 18308 18338
* 18039 1
+ 55 18299
= 18340 18341
spec 7248 18035 7249
spec 18342 17610 18343
subst 18041 18178 18044 18339 18344
subst 18041 18044 17966 18175 18345
* 18036 475
* 18039 752
= 18348 18340
refl 18347
law 18350
subst 18349 475 17610 17944 18351
* 1 752
= 17547 18353
= 696 1
+ 18035 51
+ 18038 51
= 18357 1
+ 51 2246
+ 1 18359
+ 5 246
= 18361 8940
spec 34 1 3803
spec 33 51 18363
spec 18362 2246 18364
+ 2246 51
+ 1 18366
+ 12708 51
+ 5 18368
= 18369 8
+ 12708 1
+ 1 12708
= 18371 18372
spec 15 2246 3803
spec 18373 51 18374
refl 18367
law 18376
subst 18370 18366 18359 18375 18377
+ 18038 1
+ 5 18371
= 18379 18380
spec 22 2246 16915
spec 18381 51 18382
subst 18358 18367 18360 18378 18383
subst 18358 18360 18036 18365 18384
s 18035
= 1 18357
+ 18035 0
s 18388
+ 18038 0
s 18390
= 18391 208
add0 18035
law 18393
refl 18389
law 18395
subst 18392 18388 18035 18394 18396
addS 18035 0
law 18398
subst 18358 18389 18386 18397 18399
refl 18356
law 18401
subst 18387 18356 18386 18400 18402
= 696 208
= 598 1
* 12776 1
* 12820 5
= 18407 1
+ 55 268
+ 1952 761
= 18410 1
+ 1 268
+ 5 761
= 18413 8
refl 18412
law 18415
subst 18414 268 2246 12715 18416
+ 1 761
= 18410 18418
refl 18409
law 18420
subst 18419 55 1 7233 18421
subst 18411 18412 18035 18417 18422
* 12820 1
+ 55 1620
= 18424 18425
spec 7248 127 7249
spec 18426 1 18427
subst 18408 18409 18035 18423 18428
= 598 64
refl 318
law 18431
subst 18430 313 12776 17915 18432
subst 18405 18406 18035 18429 18433
refl 474
law 18435
subst 18404 318 18035 18434 18436
subst 18355 18386 18356 18403 18437
subst 18355 18356 18036 18385 18438
refl 476
law 18440
subst 18354 474 18036 18439 18441
subst 18034 18347 18037 18352 18442
subst 18034 18037 17966 18346 18443
refl 477
law 18445
subst 18033 476 17966 18444 18446
subst 17549 17967 17559 18032 18447
subst 17549 17559 481 17962 18448
gen 18449
gen 18450
gen 18451
gen 18452
mp 486 17546 18453
intro 18454
imp 453 16389
all 18456
imp 18457 89
all 18458
imp 18459 89
imp 219 18460
all 18461
spec 18461 1 3803
spec 107 1 3803
mp 107 18463 18464
intro 18465
imp 317 16389
all 18467
imp 18468 89
all 18469
imp 18470 89
imp 409 18471
imp 18461 18472
all 18473
imp 7541 464
all 18475
imp 18476 89
all 18477
imp 18478 89
imp 112 18479
ind 18461
* 6 127
s 18482
* 18483 1
* 333 0
s 18485
= 18484 18486
imp 18487 89
all 18488
imp 18489 89
imp 7541 18490
all 18491
spec 18477 0 3803
imp 112 201
imp 1970 18494
spec 6701 0 6702
spec 18495 1 18496
mp 7541 18497 3803
mp 112 18498 7311
mp 195 9141 18499
intro 18500
dne 18501
intro 18502
gen 18503
mp 18492 18493 18504
intro 18505
intro 18506
mp 18480 18481 18507
spec 15968 5 15969
mp 117 18509 15971
mp 409 18510 3803
mp 219 3803 18511
* 9983 17
s 18513
= 16397 18514
imp 18515 89
all 18516
imp 18517 89
imp 7744 18518
all 18519
imp 18520 89
all 18521
imp 18522 89
* 414 5
= 18524 16580
imp 18525 89
all 18526
imp 18527 89
imp 18528 89
all 18529
* 544 5
= 18531 16591
imp 18532 89
all 18533
imp 18534 89
imp 18535 89
all 18536
imp 18537 89
imp 786 18538
imp 6847 18539
imp 15615 18540
imp 3523 18541
imp 15229 2968
imp 259 18543
all 18544
* 715 5
s 16616
= 18546 18547
imp 18548 89
all 18549
imp 18550 89
imp 18551 89
all 18552
imp 18553 89
imp 409 18554
imp 15731 18555
imp 18545 18556
imp 5615 18557
all 18558
imp 393 7966
imp 259 18560
all 18561
* 2008 5
* 1043 1
s 18564
= 18563 18565
imp 18566 89
all 18567
imp 18568 89
imp 18569 89
all 18570
imp 18571 89
imp 409 18572
imp 405 18573
imp 18562 18574
imp 5668 18575
all 18576
all 18577
spec 430 127 3803
spec 18578 17 18579
spec 18559 17 18580
spec 18542 5 18581
mp 389 18582 3803
mp 401 18583 3803
mp 6843 18584 6888
mp 2029 18585 3803
* 16702 17
s 18587
= 16728 18588
imp 18589 89
all 18590
imp 18591 89
imp 7818 18592
all 18593
imp 18594 89
all 18595
imp 18596 89
* 7746 1
* 15857 17
s 18599
= 18598 18600
imp 18601 89
all 18602
imp 18603 89
imp 8337 18604
all 18605
imp 18606 89
all 18607
imp 18608 89
* 142 18588
+ 18610 17
* 16702 18611
s 18612
= 16728 18613
imp 18614 89
all 18615
imp 18616 89
imp 7818 18617
all 18618
* 17 16580
+ 18620 1
spec 18607 18621 3803
* 2008 1
= 18623 5
imp 18624 89
all 18625
imp 18626 89
s 16803
* 16446 18628
* 127 18628
+ 18630 5
* 9983 18631
s 18632
= 1 18613
* 16702 1
s 18635
* 142 18636
+ 18637 1
* 16702 18638
s 18639
* 16704 18636
= 18640 18641
* 15857 1
s 18643
* 5 18644
+ 18645 1
* 15857 18646
s 18647
* 15857 5
s 18649
* 18650 18644
= 18648 18651
all 18652
spec 441 9983 3803
spec 18653 127 18654
spec 18642 5 18655
refl 18633
law 18657
subst 18634 18633 18629 18656 18658
imp 3047 89
* 16704 18588
= 16728 18661
imp 18662 89
all 18663
imp 18664 89
* 15857 394
s 18666
= 18623 18667
imp 18668 89
all 18669
imp 18670 89
* 18667 5
= 18623 18672
imp 18673 89
all 18674
imp 18675 89
imp 18671 18676
= 16661 17
imp 18678 89
all 18679
imp 18680 89
= 16661 69
imp 18682 89
all 18683
imp 18684 89
imp 18681 18685
all 18686
* 208 542
s 18688
spec 279 18689 3803
spec 18687 16446 18690
spec 18677 18628 18691
= 18598 18667
imp 18693 89
all 18694
imp 18695 89
imp 5632 18696
spec 18697 1 3803
spec 225 1 3803
spec 224 142 18699
spec 281 142 7292
mp 7818 18701 3803
mp 15081 18700 18702
mp 18660 18703 3803
mp 760 18698 18704
mp 16732 18692 18705
mp 18665 3803 18706
intro 18707
* 15857 127
s 18709
* 18667 18710
= 18598 18711
imp 18712 89
all 18713
imp 18714 89
subst 1205 1 142 3803 5198
* 2078 720
s 18717
* 18718 1
= 18719 5
imp 18720 89
all 18721
imp 18722 89
* 18628 16446
= 1 18661
* 16704 1
* 1 16704
= 18726 18727
spec 66 16446 3803
spec 18728 18628 18729
refl 18629
law 18731
subst 18725 18629 18724 18730 18732
* 14929 1
= 18734 18588
imp 18735 89
all 18736
imp 18737 89
= 18719 18710
imp 18739 89
all 18740
imp 18741 89
* 18710 5
= 18719 18743
imp 18744 89
all 18745
imp 18746 89
imp 18742 18747
* 2470 896
s 18749
* 18750 1
= 18751 17
imp 18752 89
all 18753
imp 18754 89
= 18751 69
imp 18756 89
all 18757
imp 18758 89
imp 18755 18759
all 18760
spec 279 2845 3803
spec 18761 18628 18762
spec 18748 16446 18763
* 2845 17
= 18765 18628
spec 18736 17 3803
mp 18766 18767 3803
intro 18768
mp 18738 18764 18769
subst 18723 18724 18629 18733 18770
subst 18715 142 1 18716 18771
mp 18665 3803 18772
intro 18773
mp 18660 18708 18774
intro 18775
dne 18776
subst 18627 18629 18633 18659 18777
intro 18778
gen 18779
mp 18619 18622 18780
intro 18781
mp 18609 3803 18782
intro 18783
gen 18784
mp 18527 3803 18785
intro 18786
dne 18787
mp 18597 3803 18788
intro 18789
gen 18790
mp 18530 18586 18791
intro 18792
dne 18793
mp 18523 3803 18794
intro 18795
gen 18796
mp 18459 18512 18797
intro 18798
dne 18799
intro 18800
intro 18801
gen 18802
mp 18474 18508 18803
mp 18462 18466 18804
intro 18805
intro 18806
gen 18807
gen 18808
mp 473 18455 18809
intro 18810
s 163
* 17 18812
+ 18813 5
* 127 18814
s 18815
= 18816 1
* 5 1361
* 1 18818
+ 2552 1069
+ 18819 18820
+ 51 18821
s 378
* 18823 18812
= 1 18824
= 18824 1
+ 51 1069
+ 51 2552
* 18827 18828
+ 51 929
+ 51 7399
* 18830 18831
= 18832 1
+ 18819 1069
+ 18828 18834
* 5 17552
+ 18836 929
+ 18831 18837
= 18838 1
+ 2552 18834
+ 51 18840
+ 7399 18837
+ 51 18842
= 18843 246
+ 18836 1
+ 7399 18845
+ 7399 1
+ 18836 18847
= 18846 18848
+ 945 8
+ 945 1
+ 5 18851
= 18850 18852
all 18853
spec 34 2552 3803
spec 18854 18819 18855
spec 18849 1069 18856
refl 18841
law 18858
subst 18844 18840 18821 18857 18859
+ 18831 1
+ 51 18847
= 18861 18862
spec 8942 2552 8943
spec 18863 18834 18864
subst 18839 18841 18822 18860 18865
* 51 18828
* 1069 18828
+ 18867 18868
* 51 18831
* 929 18831
+ 18870 18871
= 18872 1
+ 18828 18868
+ 18831 18871
= 18875 18861
= 18871 1
+ 1069 18819
+ 1 929
= 930 18879
spec 15 1069 3803
spec 18880 18819 18881
* 1069 2552
+ 17852 18883
* 929 51
* 929 7399
+ 18885 18886
= 18887 1
+ 1069 18883
+ 929 18886
= 18890 930
= 18886 1
* 1 1361
* 5 18893
* 5 10977
* 17 18895
= 18896 1
* 64 1361
spec 11040 1361 11042
* 59 1361
* 69 10977
* 1 10977
= 18901 18902
refl 18900
law 18904
subst 18903 59 64 8532 18905
= 1 18901
spec 84 1361 11056
subst 18907 18900 18894 18908 18905
subst 18897 18900 18898 18906 18909
subst 18897 18898 18819 18899 18910
* 17 2552
* 5 18912
* 127 7399
* 17 18914
= 18915 70
= 18914 1
* 2552 17
* 7399 1
* 5 268
= 18919 18920
spec 85 17 11041
spec 18921 17 18922
* 70 17
* 163 127
= 18925 2246
= 268 2246
spec 66 17 3803
spec 18927 1 18928
refl 18924
law 18930
subst 18926 70 2552 18929 18931
= 1 18925
spec 17791 1 17792
spec 11053 17 18934
subst 18933 18924 18912 18935 18931
subst 18917 18924 18918 18932 18936
subst 18917 18918 18893 18923 18937
refl 18913
law 18939
subst 18916 18912 18893 18938 18940
* 17 268
= 17875 18942
spec 11054 17 11055
spec 18943 2552 18944
subst 18892 18913 18894 18941 18945
subst 18892 18894 18819 18911 18946
refl 18889
law 18948
subst 18891 18883 18819 18947 18949
+ 1 18886
= 18887 18951
spec 53 1069 3803
refl 18884
law 18954
subst 18952 17852 1069 18953 18955
subst 18888 18889 18878 18950 18956
* 929 246
+ 18885 17875
= 18958 18959
* 7397 8
* 7397 5
+ 18962 17788
= 18961 18963
all 18964
spec 74 1069 3803
spec 18965 51 18966
spec 18960 2552 18967
subst 18877 18884 18878 18957 18968
subst 18877 18878 18834 18882 18969
refl 18874
law 18971
subst 18876 18868 18834 18970 18972
+ 1 18871
= 18872 18974
= 18870 1
* 51 2552
+ 1233 18977
* 51 7399
+ 1233 18979
= 18980 1
+ 51 18977
+ 51 18979
= 18983 246
spec 56 2552 3803
refl 18982
law 18986
subst 18984 18977 2552 18985 18987
+ 1 18979
= 18980 18989
refl 18978
law 18991
subst 18990 1233 51 9039 18992
subst 18981 18982 18828 18988 18993
spec 9046 2552 9052
subst 18976 18978 18828 18994 18995
refl 18869
law 18997
subst 18975 18867 18828 18996 18998
subst 18873 18874 18835 18973 18999
* 18830 1
+ 55 17875
= 19001 19002
spec 7248 1069 7249
spec 19003 18828 19004
subst 18833 18869 18835 19000 19005
subst 18833 18835 18822 18866 19006
* 18827 432
* 18830 18812
= 19009 19001
= 18812 1
+ 2552 51
+ 1 7399
= 18847 19013
spec 15 2552 3803
spec 19014 51 19015
s 2552
+ 7399 51
= 1 19018
= 19018 1
+ 2552 0
s 19021
+ 7399 0
s 19023
= 19024 208
add0 2552
law 19026
refl 19022
law 19028
subst 19025 19021 2552 19027 19029
addS 2552 0
law 19031
subst 19020 19022 19017 19030 19032
refl 19012
law 19034
subst 19019 19012 19017 19033 19035
= 18812 208
refl 432
law 19038
subst 19037 70 2552 18929 19039
subst 19011 19017 19012 19036 19040
subst 19011 19012 18828 19016 19041
refl 19008
law 19043
subst 19010 432 18828 19042 19044
* 1 18812
= 18824 19046
= 18823 1
+ 1069 51
spec 18880 51 18881
+ 929 51
= 1 19051
= 19051 1
+ 1069 0
s 19054
+ 929 0
s 19056
= 19057 208
add0 1069
law 19059
refl 19055
law 19061
subst 19058 19054 1069 19060 19062
addS 1069 0
law 19064
subst 19053 19055 1070 19063 19065
refl 19049
law 19067
subst 19052 19049 1070 19066 19068
= 18823 208
spec 18927 5 18928
refl 437
law 19072
subst 19070 69 1069 19071 19073
subst 19048 1070 19049 19069 19074
subst 19048 19049 18827 19050 19075
refl 438
law 19077
subst 19047 437 18827 19076 19078
subst 18826 19008 18829 19045 19079
subst 18826 18829 18822 19007 19080
subst 18825 438 18822 19081 19078
+ 18821 51
+ 7399 929
+ 18836 19084
+ 19085 51
= 19086 1
+ 51 18820
+ 18819 19088
+ 18836 246
+ 51 18845
= 19090 19091
* 17 17573
+ 19093 8
+ 19093 1
+ 5 19095
= 19094 19096
all 19097
spec 34 18819 3803
spec 19098 51 19099
spec 19092 18820 19100
+ 18820 51
+ 18819 19102
+ 19084 51
+ 18836 19104
= 19105 18845
= 19104 1
+ 2552 18827
+ 7399 246
= 19109 18862
spec 18854 51 18855
spec 19110 1069 19111
+ 2552 19049
+ 7399 19051
= 19114 18847
refl 19113
law 19116
subst 19115 19049 18827 19050 19117
+ 19084 1
+ 7399 930
= 19119 19120
+ 945 5
+ 19122 1
= 19123 18850
all 19124
spec 23 2552 3803
spec 19125 1069 19126
spec 19121 51 19127
subst 19107 19113 19108 19118 19128
subst 19107 19108 19088 19112 19129
refl 19103
law 19131
subst 19106 19102 19088 19130 19132
+ 19085 1
+ 18836 19119
= 19134 19135
+ 19093 5
+ 19137 1
= 19138 19094
all 19139
spec 23 18819 3803
spec 19140 18820 19141
spec 19136 51 19142
subst 19087 19103 19089 19133 19143
subst 19087 19089 18822 19101 19144
s 18821
= 1 19086
+ 18821 0
s 19148
+ 19085 0
s 19150
= 19151 208
add0 18821
law 19153
refl 19149
law 19155
subst 19152 19148 18821 19154 19156
addS 18821 0
law 19158
subst 19087 19149 19146 19157 19159
refl 19083
law 19161
subst 19147 19083 19146 19160 19162
= 18816 208
= 18815 1
+ 11087 5
+ 1 19166
* 17 19167
* 5 929
+ 19169 17
+ 5 19170
* 127 19171
= 19172 1
* 17 19166
+ 70 19174
* 127 19170
+ 163 19176
= 19177 1
+ 2552 19174
+ 7399 19176
= 19180 18847
= 19176 1
* 17 11087
+ 19183 69
* 127 19169
+ 19185 378
= 19186 1
+ 18819 69
+ 18836 378
= 19189 18845
refl 19188
law 19191
subst 19190 69 1069 19071 19192
+ 1 378
= 19186 19194
= 19185 1
* 1 11033
* 5 18233
= 19198 59
= 18233 1
* 1069 17
spec 18943 17 18944
= 18239 2246
refl 11045
law 19204
subst 19203 69 1069 19071 19205
= 1 18239
* 127 70
= 1751 19208
spec 17791 5 17792
spec 19209 17 19210
subst 19207 11045 11033 19211 19205
subst 19200 11045 19201 19206 19212
subst 19200 19201 18818 19202 19213
refl 19197
law 19215
subst 19199 11033 18818 19214 19216
* 2552 1069
spec 18921 1069 18922
* 70 1069
* 163 929
= 19221 17551
refl 19220
law 19223
subst 19222 70 2552 18929 19224
= 1 19221
spec 11053 1069 18934
subst 19226 19220 19183 19227 19224
subst 19196 19220 19218 19225 19228
subst 19196 19218 19197 19219 19229
subst 19196 19197 18819 19217 19230
refl 19184
law 19232
subst 19195 19183 18819 19231 19233
subst 19187 19188 18834 19193 19234
+ 19169 1
* 127 19236
+ 19185 268
= 19237 19238
spec 17761 11087 17762
spec 19239 5 19240
subst 19182 19184 18834 19235 19241
refl 19179
law 19243
subst 19181 19174 18834 19242 19244
+ 1 19176
= 19177 19246
refl 19175
law 19248
subst 19247 70 2552 18929 19249
subst 19178 19179 18840 19245 19250
spec 17761 1 17762
spec 16981 19166 19252
subst 19173 19175 18840 19251 19253
subst 19173 18840 18821 18857 19254
= 18815 268
= 18814 1
+ 19166 1
+ 19170 5
= 19259 1
+ 11087 13
+ 19169 8
+ 5 19236
= 19262 19263
* 17 7397
+ 19265 8
+ 19265 1
+ 5 19267
= 19266 19268
all 19269
spec 34 11087 3803
spec 19270 1 19271
spec 19264 5 19272
+ 11087 8
+ 19169 18
= 19275 19236
refl 19274
law 19277
subst 19276 8 13 3882 19278
+ 19170 1
+ 19169 25
= 19280 19281
+ 19265 5
+ 19283 1
= 19284 19266
all 19285
spec 23 11087 3803
spec 19286 5 19287
spec 19282 1 19288
subst 19260 19274 19261 19279 19289
subst 19260 19261 19167 19273 19290
= 18814 13
= 18813 1
* 5 18828
* 17 18831
= 19295 1
+ 5 11087
spec 3880 11087 3881
* 5 2552
+ 16965 19299
* 17 7399
+ 16968 19301
= 19302 1
+ 5 19299
+ 17 19301
= 19305 25
= 19301 1
* 64 17
spec 11040 17 11042
* 59 17
* 69 127
= 19311 2246
refl 19310
law 19313
subst 19312 59 64 8532 19314
= 1 19311
spec 84 17 11056
subst 19316 19310 19299 19317 19314
subst 19307 19310 19308 19315 19318
subst 19307 19308 11087 19309 19319
refl 19304
law 19321
subst 19306 19299 11087 19320 19322
+ 1 19301
= 19302 19324
refl 19300
law 19326
subst 19325 16965 5 12497 19327
subst 19303 19304 19297 19323 19328
spec 16997 2552 16998
subst 19296 19300 19297 19329 19330
subst 19296 19297 19166 19298 19331
= 18813 70
refl 433
law 19334
subst 19333 432 18828 19042 19335
subst 19293 19294 19166 19332 19336
refl 434
law 19338
subst 19292 433 19166 19337 19339
subst 19257 19258 19167 19291 19340
refl 435
law 19342
subst 19256 434 19167 19341 19343
subst 19165 19168 18821 19255 19344
refl 436
law 19346
subst 19164 435 18821 19345 19347
subst 18817 19146 19083 19163 19348
subst 18817 19083 18822 19145 19349
subst 18817 18822 438 19082 19350
gen 19351
gen 19352
gen 19353
mp 442 18811 19354
intro 19355
* 878 5
* 2845 1
s 19358
= 19357 19359
imp 19360 89
all 19361
imp 19362 89
imp 19363 89
all 19364
imp 19365 89
= 58 394
imp 19367 89
all 19368
spec 15614 208 3803
spec 250 1 3803
mp 250 19370 19371
= 128 142
imp 19373 89
all 19374
imp 19375 89
spec 6697 127 6703
+ 208 5
= 19378 17
spec 451 5 3803
+ 6 17
= 19381 1
+ 51 13
+ 183 5
= 1 19384
= 19384 1
+ 9002 5
= 19387 1
+ 51 18
= 19389 246
refl 8940
law 19391
subst 19390 8 13 3882 19392
spec 9016 1 9017
subst 19388 8940 19383 19393 19394
= 19384 13
refl 7
law 19397
subst 19396 6 7244 9084 19398
subst 19386 8939 19383 19395 19399
subst 19385 7 19383 19400 19398
+ 246 5
spec 8942 1 8943
spec 8941 5 19403
= 19381 42
= 6 1
spec 15 1 3803
spec 14 51 19407
= 1 3718
= 3718 1
s 5110
= 9072 208
add0 1
law 19413
refl 19411
law 19415
subst 19412 5110 1 19414 19416
addS 1 0
law 19418
subst 19410 19411 208 19417 19419
refl 8966
law 19421
subst 19409 8966 208 19420 19422
subst 19406 8966 246 19408 19423
refl 19378
law 19425
subst 19405 208 246 19424 19426
subst 19382 19402 19383 19404 19427
subst 19382 19383 7 19401 19428
subst 19382 7 17 3803 19429
mp 19379 19380 19430
intro 19431
mp 453 19377 19432
mp 19376 19433 3803
mp 786 19372 19434
* 7454 5
s 18734
= 19436 19437
imp 19438 89
all 19439
imp 19440 89
imp 19441 89
all 19442
imp 19443 89
* 878 1
* 877 877
* 877 19446
s 19447
= 19445 19448
imp 19449 89
all 19450
= 246 877
imp 19452 89
all 19453
imp 19454 89
spec 376 410 3803
= 246 598
imp 19457 89
all 19458
imp 19459 89
imp 259 19460
imp 5388 19461
spec 266 183 3803
spec 19462 394 19463
mp 5384 19464 16558
mp 5615 19465 3803
mp 19455 19456 19466
* 9968 5
s 18719
= 19468 19469
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
all 19474
imp 19475 89
* 591 17
* 591 7453
* 19477 19478
+ 19479 5
* 7454 19480
= 19481 19437
imp 19482 89
all 19483
imp 19484 89
* 313 877
* 11319 19486
+ 19487 1
spec 19474 19488 3803
* 878 19488
* 2845 19487
s 19491
= 19490 19492
spec 19483 19487 3803
= 19481 1
* 878 19487
+ 19496 19445
* 7454 19479
+ 19498 19436
= 19499 1
+ 19496 19448
* 7453 7453
* 7453 19502
s 19503
+ 19498 19504
= 19505 1
* 543 19487
s 19507
+ 19496 19508
* 913 19479
s 19510
+ 19498 19511
= 19512 1
+ 878 543
* 19514 19487
s 19515
+ 7454 913
* 19517 19479
s 19518
* 1 19479
s 19520
= 19519 19521
= 1 14929
= 14929 1
+ 313 183
* 19525 542
s 19526
+ 591 313
* 19528 549
s 19529
= 19530 1
+ 877 543
s 19532
= 1 19517
+ 7454 1
+ 7453 1
s 19536
= 19535 19537
spec 11 877 3803
spec 19538 543 19539
refl 19514
law 19541
subst 19534 19514 19533 19540 19542
= 19530 208
* 19528 1
+ 601 318
= 19545 19546
+ 593 5
* 19548 1
+ 16177 59
= 19549 19550
all 19551
spec 80 313 3803
spec 19552 183 19553
spec 19547 542 19554
refl 19527
law 19556
subst 19544 19526 19532 19555 19557
subst 19531 19533 19514 19543 19558
s 12605
= 14929 19560
+ 313 17
s 19562
= 1 19528
addS 313 17
law 19565
refl 19525
law 19567
subst 19564 19525 19563 19566 19568
= 593 208
+ 591 127
= 1 19571
refl 19562
law 19573
subst 19572 19562 142 3803 19574
refl 591
law 19576
subst 19570 142 19562 19575 19577
subst 17133 19563 19525 19569 19578
refl 2845
law 19580
subst 19561 591 19525 19579 19581
subst 19524 19527 19514 19559 19582
subst 19523 2845 19514 19583 19581
refl 19516
law 19585
subst 19522 19514 2845 19584 19586
+ 19496 19507
s 19588
+ 19498 19510
s 19590
= 19591 208
= 1 19518
* 19517 1
* 7454 1
* 913 1
+ 19595 19596
= 19594 19597
+ 9968 5
* 19599 1
* 9968 1
+ 19601 59
= 19600 19602
all 19603
spec 80 878 3803
spec 19604 543 19605
spec 19598 19487 19606
refl 19515
law 19608
subst 19593 19515 19588 19607 19609
refl 19589
law 19611
subst 19592 19588 19515 19610 19612
addS 19496 19507
law 19614
subst 19513 19589 19516 19613 19615
subst 19513 19516 19492 19587 19616
+ 19498 208
= 19505 19618
= 1 19510
= 19510 1
* 183 11319
* 542 19486
* 19622 19623
* 549 19478
* 1 19625
= 19626 19503
* 313 19477
= 1 19628
= 19628 1
* 183 5
* 313 19631
* 313 17
* 591 19633
= 19634 601
refl 19632
law 19636
subst 19635 19631 542 3803 19637
+ 19169 7399
+ 1069 19639
+ 5 19640
= 1 19634
= 19634 1
+ 5 1069
* 12776 19644
* 12820 17554
= 19646 1
+ 19644 19639
+ 17554 1
+ 17 930
= 19649 19650
spec 8927 1069 8928
spec 19651 19639 19652
* 51 19644
* 127 19644
+ 19654 19655
* 51 17554
* 142 17554
+ 19657 19658
= 19659 1
+ 19644 19655
+ 17554 19658
= 19662 19649
= 19658 1
+ 7399 19169
+ 1 945
= 18851 19666
spec 15 7399 3803
spec 19667 19169 19668
* 127 1069
+ 163 19670
* 142 929
+ 161 19672
= 19673 1
+ 7399 19670
+ 945 19672
= 19676 18851
= 19672 1
* 5 378
* 17 751
= 19680 70
refl 19679
law 19682
subst 19681 378 929 7407 19683
* 7399 17
* 945 1
* 17 1620
= 19686 19687
spec 11054 127 11055
spec 19688 17 19689
* 163 17
* 161 127
= 19692 2246
refl 19691
law 19694
subst 19693 163 7399 7404 19695
= 1 19692
* 161 1
* 142 70
= 19698 19699
spec 12726 5 12727
spec 19700 17 19701
subst 19697 19691 19670 19702 19695
subst 19678 19691 19685 19696 19703
subst 19678 19685 19679 19690 19704
subst 19678 19679 19169 19684 19705
refl 19675
law 19707
subst 19677 19670 19169 19706 19708
+ 1 19672
= 19673 19710
refl 19671
law 19712
subst 19711 163 7399 7404 19713
subst 19674 19675 19665 19709 19714
* 142 25
+ 161 1620
= 19716 19717
* 394 8
+ 1586 1588
= 19719 19720
all 19721
spec 74 127 3803
spec 19722 5 19723
spec 19718 1069 19724
subst 19664 19671 19665 19715 19725
subst 19664 19665 19639 19669 19726
refl 19661
law 19728
subst 19663 19655 19639 19727 19729
+ 1 19658
= 19659 19731
= 19657 1
* 51 1069
+ 1952 19734
+ 8971 18312
= 19736 1
+ 5 19734
+ 17 18312
= 19739 25
spec 56 1069 3803
refl 19738
law 19742
subst 19740 19734 1069 19741 19743
+ 1 18312
= 19736 19745
refl 19735
law 19747
subst 19746 1952 5 8976 19748
subst 19737 19738 19644 19744 19749
spec 18332 1069 18333
subst 19733 19735 19644 19750 19751
refl 19656
law 19753
subst 19732 19654 19644 19752 19754
subst 19660 19661 19648 19730 19755
spec 18426 19644 18427
subst 19647 19656 19648 19756 19757
subst 19647 19648 19641 19653 19758
* 12776 19631
* 12820 19633
= 19761 18424
= 19633 1
* 9002 5
* 12776 17
= 19765 1
+ 1952 69
+ 8971 378
= 19768 1
+ 5 69
+ 17 378
= 19771 25
refl 19770
law 19773
subst 19772 69 1069 19071 19774
= 19768 19194
refl 19767
law 19777
subst 19776 1952 5 8976 19778
subst 19769 19770 19644 19775 19779
= 18406 18409
spec 7248 17 7249
spec 19781 5 19782
subst 19766 19767 19644 19780 19783
= 19633 2552
refl 19631
law 19786
subst 19785 183 9002 12811 19787
subst 19763 19764 19644 19784 19788
refl 19760
law 19790
subst 19762 19631 19644 19789 19791
* 1 19633
= 19634 19793
subst 19794 313 12776 17915 19637
subst 19643 19760 19645 19792 19795
subst 19643 19645 19641 19759 19796
subst 19642 19632 19641 19797 19637
+ 5 7399
* 9002 19799
+ 17 945
* 12776 19801
= 19802 1
+ 1069 19169
+ 19799 19804
+ 929 19265
+ 19801 19806
= 19807 1
+ 7399 19804
+ 5 19809
+ 945 19806
+ 17 19811
= 19812 25
= 19811 1
+ 1069 19665
+ 945 19265
+ 929 19816
= 19817 930
refl 19815
law 19819
subst 19818 19665 19639 19669 19820
+ 945 930
+ 929 18851
= 19822 19823
+ 2086 8
+ 2086 1
+ 5 19826
= 19825 19827
all 19828
spec 34 7399 3803
spec 19829 1069 19830
spec 19824 19169 19831
subst 19814 19815 19640 19821 19832
refl 19810
law 19834
subst 19813 19809 19640 19833 19835
+ 19801 1
+ 17 18851
= 19837 19838
spec 8927 7399 8928
spec 19839 19804 19840
subst 19808 19810 19641 19836 19841
* 51 19799
* 17 19799
+ 19843 19844
* 51 19801
* 127 19801
+ 19846 19847
= 19848 1
+ 19799 19844
+ 19801 19847
= 19851 19837
= 19847 1
+ 69 19301
* 127 945
+ 378 19855
= 19856 1
+ 1069 19301
+ 929 19855
= 19859 930
= 19855 1
* 1069 127
spec 18943 127 18944
* 378 142
= 19864 7401
refl 19311
law 19866
subst 19865 69 1069 19071 19867
= 1 19864
spec 19209 127 19210
subst 19869 19311 19301 19870 19867
subst 19861 19311 19862 19868 19871
subst 19861 19862 19169 19863 19872
refl 19858
law 19874
subst 19860 19301 19169 19873 19875
+ 1 19855
= 19856 19877
refl 19854
law 19879
subst 19878 69 1069 19071 19880
subst 19857 19858 19804 19876 19881
* 127 25
+ 378 268
= 19883 19884
spec 17761 5 17762
spec 19885 7399 19886
subst 19853 19854 19804 19882 19887
refl 19850
law 19889
subst 19852 19844 19804 19888 19890
+ 1 19847
= 19848 19892
= 19846 1
+ 1952 18979
* 51 945
+ 8971 19896
= 19897 1
+ 5 18979
+ 17 19896
= 19900 25
spec 56 7399 3803
refl 19899
law 19903
subst 19901 18979 7399 19902 19904
+ 1 19896
= 19897 19906
refl 19895
law 19908
subst 19907 1952 5 8976 19909
subst 19898 19899 19799 19905 19910
spec 18332 7399 18333
subst 19894 19895 19799 19911 19912
refl 19845
law 19914
subst 19893 19843 19799 19913 19915
subst 19849 19850 19805 19891 19916
spec 19781 19799 19782
subst 19803 19845 19805 19917 19918
subst 19803 19805 19641 19842 19919
* 9002 11319
* 12776 19477
= 19922 18406
= 19477 1
* 12776 5
* 12820 17
= 19926 1
+ 1952 163
+ 8971 161
= 19929 1
+ 5 163
+ 17 161
= 19932 25
refl 19931
law 19934
subst 19933 163 7399 7404 19935
+ 1 161
= 19929 19937
refl 19928
law 19939
subst 19938 1952 5 8976 19940
subst 19930 19931 19799 19936 19941
spec 18426 5 18427
subst 19927 19928 19799 19942 19943
= 19477 2552
refl 11319
law 19946
subst 19945 313 12776 17915 19947
subst 19924 19925 19799 19944 19948
refl 19921
law 19950
subst 19923 11319 19799 19949 19951
* 1 19477
= 19628 19953
refl 19622
law 19955
subst 19954 183 9002 12811 19956
subst 19630 19921 19800 19952 19957
subst 19630 19800 19641 19920 19958
subst 19630 19641 19632 19798 19959
subst 19630 19632 877 19638 19960
subst 19629 19622 877 19961 19956
* 7453 1
= 19963 19503
= 1 19625
= 19625 1
* 542 313
* 19967 877
* 549 591
* 19969 7453
* 1 7453
= 19970 19971
= 4403 12605
spec 66 542 3803
spec 19973 313 19974
refl 19968
law 19976
subst 19972 19967 877 19975 19977
= 1 19970
* 19969 1
* 549 601
= 19980 19981
* 5698 1
* 720 59
= 19983 19984
all 19985
spec 86 542 3803
spec 19986 313 19987
spec 19982 877 19988
subst 19979 19968 19623 19989 19977
subst 19966 19968 19446 19978 19990
refl 19623
law 19992
subst 19965 19623 19446 19991 19993
refl 19447
law 19995
subst 19964 19446 19623 19994 19996
subst 19627 877 19622 19962 19997
* 19477 1
* 913 19999
* 19628 4403
= 20000 20001
* 7766 59
* 598 5700
= 20003 20004
all 20005
* 13463 59
* 2219 70
= 20007 20008
all 20009
all 20010
spec 384 183 3803
spec 20011 542 20012
spec 20006 11319 20013
spec 20002 19486 20014
subst 19621 19624 19447 19998 20015
refl 19507
law 20017
subst 19620 19507 19447 20016 20018
refl 19501
law 20020
subst 19619 19447 19507 20019 20021
subst 19506 19509 19492 19617 20022
+ 19498 1
= 19499 20024
refl 19497
law 20026
subst 20025 19445 19448 3803 20027
subst 19500 19501 19492 20023 20028
+ 19479 1
* 7454 20030
+ 19498 19595
= 20031 20032
* 9968 8
+ 19468 19601
= 20034 20035
all 20036
spec 74 878 3803
spec 20037 19487 20038
spec 20033 1 20039
subst 19495 19497 19492 20029 20040
mp 19493 19494 20041
intro 20042
mp 19485 19489 20043
intro 20044
mp 19476 3803 20045
intro 20046
gen 20047
mp 19451 19467 20048
intro 20049
dne 20050
mp 19444 3803 20051
intro 20052
gen 20053
mp 19369 19435 20054
intro 20055
dne 20056
mp 19366 3803 20057
intro 20058
gen 20059
mp 408 3803 20060
intro 20061
dne 20062
intro 20063
intro 20064
intro 20065
intro 20066
gen 20067
gen 20068
gen 20069
gen 20070
mp 431 19356 20071
intro 20072
* 751 69
= 20074 1
* 127 83
* 127 69
* 142 20077
= 20078 1
* 127 11039
* 161 163
= 1 20081
spec 19700 70 19701
refl 380
law 20084
subst 20082 380 20080 20083 20085
= 20078 1620
= 20077 1
* 17 163
= 1 20089
= 20089 1
= 20089 70
refl 11039
law 20093
subst 20092 70 2552 18929 20094
subst 20091 19299 11087 19320 20095
subst 20090 11039 11087 20096 20094
* 17 64
= 19670 1
= 19679 59
refl 11072
law 20101
subst 20100 69 1069 19071 20102
* 2552 5
spec 18921 5 18922
* 70 5
= 19691 2552
refl 20106
law 20108
subst 20107 70 2552 18929 20109
= 1 19691
spec 11053 5 18934
subst 20111 20106 20098 20112 20109
subst 20099 20106 20104 20110 20113
subst 20099 20104 11072 20105 20114
subst 20099 11072 11087 20103 20115
= 20077 268
refl 83
law 20118
subst 20117 59 64 8532 20119
subst 20088 20098 11087 20116 20120
subst 20088 11087 11039 20097 20121
refl 20076
law 20123
subst 20087 83 11039 20122 20124
subst 20079 20080 380 20086 20125
spec 18248 59 18249
subst 20075 20076 380 20126 20127
gen 20128
gen 20129
gen 20130
gen 20131
mp 385 20073 20132
intro 20133
mp 259 8769 3803
* 183 1
* 17 1361
s 20137
= 20136 20138
imp 20139 89
all 20140
imp 20141 89
s 59
* 6 20143
= 20144 371
spec 20140 20143 3803
s 64
* 208 20147
* 1 11013
s 20149
= 20148 20150
subst 1399 5 208 3803 6502
* 6 5
s 20153
* 14575 20154
= 20155 1
+ 11013 20149
+ 11013 20157
+ 11013 20158
+ 1 20159
+ 1 20160
+ 1 20161
+ 51 20162
+ 51 20163
* 208 208
* 208 20165
s 20166
* 6 1243
s 20168
= 1 20169
= 20169 1
+ 20163 51
+ 369 370
+ 369 20173
+ 369 20174
+ 5 20175
+ 5 20176
+ 5 20177
+ 51 20178
+ 20179 51
= 20180 1
+ 20162 51
+ 51 20182
+ 20178 51
+ 51 20184
= 20185 246
= 20184 1
+ 51 20161
+ 1 20188
spec 18362 20161 18364
+ 20161 51
+ 1 20191
+ 20177 51
+ 5 20193
= 20194 8
= 20193 1
+ 51 20160
+ 1 20197
spec 18362 20160 18364
+ 20160 51
+ 1 20200
+ 20176 51
+ 5 20202
= 20203 8
= 20202 1
+ 51 20159
+ 1 20206
spec 18362 20159 18364
+ 20159 51
+ 1 20209
+ 20175 51
+ 5 20211
= 20212 8
= 20211 1
+ 51 20158
+ 11013 20215
+ 369 246
+ 51 1249
= 20217 20218
+ 1361 8
+ 5 1362
= 20220 20221
all 20222
spec 34 11013 3803
spec 20223 51 20224
spec 20219 20158 20225
+ 20158 51
+ 11013 20227
+ 20174 51
+ 369 20229
= 20230 1249
= 20229 1
+ 51 20157
+ 11013 20233
spec 20219 20157 20225
+ 20157 51
+ 11013 20236
+ 20173 51
+ 369 20238
= 20239 1249
= 20238 1
+ 51 20149
+ 11013 20242
spec 20219 20149 20225
+ 20149 51
+ 11013 20245
+ 370 51
+ 369 20247
= 20248 1249
+ 370 1
+ 1 370
= 20250 20251
spec 15 20149 3803
spec 20252 51 20253
refl 20246
law 20255
subst 20249 20245 20242 20254 20256
+ 20173 1
+ 369 20250
= 20258 20259
+ 1361 5
+ 20261 1
= 20262 20220
all 20263
spec 23 11013 3803
spec 20264 20149 20265
spec 20260 51 20266
subst 20241 20246 20243 20257 20267
subst 20241 20243 20233 20244 20268
refl 20237
law 20270
subst 20240 20236 20233 20269 20271
+ 20174 1
+ 369 20258
= 20273 20274
spec 20264 20157 20265
spec 20275 51 20276
subst 20232 20237 20234 20272 20277
subst 20232 20234 20215 20235 20278
refl 20228
law 20280
subst 20231 20227 20215 20279 20281
+ 20175 1
+ 369 20273
= 20283 20284
spec 20264 20158 20265
spec 20285 51 20286
subst 20214 20228 20216 20282 20287
subst 20214 20216 20206 20226 20288
refl 20210
law 20290
subst 20213 20209 20206 20289 20291
+ 20176 1
+ 5 20283
= 20293 20294
spec 22 20159 16915
spec 20295 51 20296
subst 20205 20210 20207 20292 20297
subst 20205 20207 20197 20208 20298
refl 20201
law 20300
subst 20204 20200 20197 20299 20301
+ 20177 1
+ 5 20293
= 20303 20304
spec 22 20160 16915
spec 20305 51 20306
subst 20196 20201 20198 20302 20307
subst 20196 20198 20188 20199 20308
refl 20192
law 20310
subst 20195 20191 20188 20309 20311
+ 20178 1
+ 5 20303
= 20313 20314
spec 22 20161 16915
spec 20315 51 20316
subst 20187 20192 20189 20312 20317
subst 20187 20189 20163 20190 20318
refl 20183
law 20320
subst 20186 20182 20163 20319 20321
+ 20179 1
+ 51 20313
= 20323 20324
spec 8942 20162 8943
spec 20325 51 20326
subst 20181 20183 20164 20322 20327
s 20163
= 1 20180
+ 20163 0
s 20331
+ 20179 0
s 20333
= 20334 208
add0 20163
law 20336
refl 20332
law 20338
subst 20335 20331 20163 20337 20339
addS 20163 0
law 20341
subst 20181 20332 20329 20340 20342
refl 20172
law 20344
subst 20330 20172 20329 20343 20345
= 20169 208
= 20168 1
+ 1 11013
+ 1 20349
+ 51 20350
* 246 20351
+ 5 369
+ 5 20353
+ 51 20354
* 7244 20355
= 20356 1
+ 1 20158
+ 20351 20358
+ 5 20174
+ 20355 20360
= 20361 1
+ 20350 20358
+ 51 20363
+ 20354 20360
+ 51 20365
= 20366 246
= 20365 1
+ 20349 20358
+ 1 20369
+ 20353 20360
+ 5 20371
= 20372 8
= 20371 1
+ 11013 20358
+ 1 20375
+ 369 20360
+ 5 20377
= 20378 8
+ 369 8
+ 5 1249
= 20380 20381
spec 20223 1 20224
spec 20382 20158 20383
refl 20376
law 20385
subst 20379 20375 20160 20384 20386
+ 20353 1
= 20388 20381
spec 22 11013 16915
spec 20389 20358 20390
subst 20374 20376 20161 20387 20391
refl 20370
law 20393
subst 20373 20369 20161 20392 20394
+ 20354 1
+ 5 20388
= 20396 20397
spec 22 20349 16915
spec 20398 20358 20399
subst 20368 20370 20162 20395 20400
refl 20364
law 20402
subst 20367 20363 20162 20401 20403
+ 20355 1
+ 51 20396
= 20405 20406
spec 8942 20350 8943
spec 20407 20358 20408
subst 20362 20364 20163 20404 20409
* 51 20351
* 1 20351
+ 20411 20412
* 51 20355
* 5 20355
+ 20414 20415
= 20416 1
+ 20351 20412
+ 20355 20415
= 20419 20405
= 20415 1
* 1 20350
+ 52 20422
* 5 20354
+ 16965 20424
= 20425 1
+ 1 20422
+ 5 20424
= 20428 8
= 20424 1
* 1 20349
+ 11013 20431
* 5 20353
+ 369 20433
= 20434 1249
* 5 8
+ 369 59
= 20436 20437
spec 73 1 17018
spec 20438 11013 20439
refl 20432
law 20441
subst 20435 20431 20157 20440 20442
spec 20438 20349 20439
subst 20430 20432 20158 20443 20444
refl 20427
law 20446
subst 20429 20422 20158 20445 20447
+ 1 20424
= 20425 20449
refl 20423
law 20451
subst 20450 52 1 17026 20452
subst 20426 20427 20358 20448 20453
spec 17033 20350 17034
subst 20421 20423 20358 20454 20455
refl 20418
law 20457
subst 20420 20412 20358 20456 20458
+ 1 20415
= 20416 20460
= 20414 1
* 51 20350
+ 1233 20463
* 51 20354
+ 1233 20465
= 20466 1
+ 51 20463
+ 51 20465
= 20469 246
= 20465 1
* 51 20349
+ 55 20472
* 51 20353
+ 1952 20474
= 20475 1
+ 1 20472
+ 5 20474
= 20478 8
= 20474 1
* 51 11013
+ 55 20481
* 51 369
+ 1952 20483
= 20484 1
+ 1 20481
+ 5 20483
= 20487 8
spec 56 11013 3803
refl 20486
law 20490
subst 20488 20481 11013 20489 20491
+ 1 20483
= 20484 20493
refl 20482
law 20495
subst 20494 55 1 7233 20496
subst 20485 20486 20349 20492 20497
spec 9050 1 9051
spec 9049 11013 20499
subst 20480 20482 20349 20498 20500
refl 20477
law 20502
subst 20479 20472 20349 20501 20503
+ 1 20474
= 20475 20505
refl 20473
law 20507
subst 20506 55 1 7233 20508
subst 20476 20477 20350 20504 20509
spec 9049 20349 20499
subst 20471 20473 20350 20510 20511
refl 20468
law 20513
subst 20470 20463 20350 20512 20514
+ 1 20465
= 20466 20516
refl 20464
law 20518
subst 20517 1233 51 9039 20519
subst 20467 20468 20351 20515 20520
spec 9046 20350 9052
subst 20462 20464 20351 20521 20522
refl 20413
law 20524
subst 20461 20411 20351 20523 20525
subst 20417 20418 20359 20459 20526
spec 7248 1 7249
spec 7247 20351 20528
subst 20357 20413 20359 20527 20529
subst 20357 20359 20163 20410 20530
* 246 20165
* 7244 1243
= 20533 7245
= 1243 1
* 246 246
* 7244 7244
= 20537 1
+ 246 20349
spec 8941 20349 19403
* 1 246
+ 9044 20541
* 5 7244
+ 9020 20543
= 20544 1
+ 246 20541
+ 7244 20543
= 20547 8939
= 20543 1
+ 52 11013
+ 16965 369
+ 1 369
= 20551 20552
refl 20550
law 20554
subst 20553 52 1 17026 20555
spec 17033 1 17034
subst 20549 20550 20349 20556 20557
refl 20546
law 20559
subst 20548 20541 20349 20558 20560
+ 1 20543
= 20544 20562
= 9020 1
= 9029 1
+ 51 55
= 9032 246
refl 20566
law 20568
subst 20567 55 1 7233 20569
= 9029 7237
refl 9045
law 20572
subst 20571 1233 51 9039 20573
subst 20565 20566 246 20570 20574
spec 9046 1 9052
subst 20564 9045 246 20575 20576
refl 20542
law 20578
subst 20563 9044 246 20577 20579
subst 20545 20546 20539 20561 20580
spec 7247 246 20528
subst 20538 20542 20539 20581 20582
subst 20538 20539 20351 20540 20583
* 246 208
* 7244 6
= 20586 7245
refl 20585
law 20588
subst 20587 208 246 19424 20589
* 1 6
= 1243 20591
refl 20165
law 20593
subst 20592 208 246 19424 20594
subst 20535 20585 20536 20590 20595
subst 20535 20536 20351 20584 20596
refl 20532
law 20598
subst 20534 20165 20351 20597 20599
* 1 1243
= 20168 20601
refl 20166
law 20603
subst 20602 208 246 19424 20604
subst 20348 20532 20352 20600 20605
subst 20348 20352 20163 20531 20606
refl 20167
law 20608
subst 20347 20166 20163 20607 20609
subst 20171 20329 20172 20346 20610
subst 20171 20172 20164 20328 20611
subst 20170 20167 20164 20612 20609
+ 51 246
+ 51 20349
* 20614 20615
+ 51 7244
+ 51 20353
* 20617 20618
= 20619 1
+ 1 20358
+ 51 20621
+ 20615 20622
+ 5 20360
+ 51 20624
+ 20618 20625
= 20626 1
+ 20349 20622
+ 51 20628
+ 20353 20625
+ 51 20630
= 20631 246
= 20630 1
+ 11013 20622
+ 1 20634
+ 369 20625
+ 5 20636
= 20637 8
= 20636 1
+ 11013 20621
+ 51 20640
+ 369 20624
+ 51 20642
= 20643 246
= 20642 1
spec 20382 20358 20383
subst 20645 20376 20161 20387 20646
refl 20641
law 20648
subst 20644 20640 20161 20647 20649
spec 20219 20621 20225
subst 20639 20641 20188 20650 20651
refl 20635
law 20653
subst 20638 20634 20188 20652 20654
spec 20389 20622 20390
subst 20633 20635 20189 20655 20656
subst 20633 20189 20163 20190 20657
refl 20629
law 20659
subst 20632 20628 20163 20658 20660
+ 20618 1
+ 51 20388
= 20662 20663
spec 8942 20349 8943
spec 20664 20622 20665
subst 20627 20629 20164 20661 20666
* 51 20615
* 246 20615
+ 20668 20669
* 51 20618
* 7244 20618
+ 20671 20672
= 20673 1
+ 20615 20669
+ 20618 20672
= 20676 20662
= 20672 1
+ 1 20157
+ 20615 20679
+ 5 20173
+ 20618 20681
= 20682 1
+ 20349 20679
+ 51 20684
+ 20353 20681
+ 51 20686
= 20687 246
= 20686 1
+ 11013 20679
+ 1 20690
+ 369 20681
+ 5 20692
= 20693 8
spec 20382 20157 20383
refl 20691
law 20696
subst 20694 20690 20358 20695 20697
spec 20389 20679 20390
subst 20689 20691 20621 20698 20699
refl 20685
law 20701
subst 20688 20684 20621 20700 20702
spec 20664 20679 20665
subst 20683 20685 20622 20703 20704
* 1 20615
+ 20668 20706
* 5 20618
+ 20671 20708
= 20709 1
+ 20615 20706
+ 20618 20708
= 20712 20662
= 20708 1
+ 52 20431
+ 16965 20433
= 20716 1
+ 1 20431
+ 5 20433
= 20719 8
refl 20718
law 20721
subst 20720 20431 20157 20440 20722
+ 1 20433
= 20716 20724
refl 20715
law 20726
subst 20725 52 1 17026 20727
subst 20717 20718 20679 20723 20728
spec 17033 20349 17034
subst 20714 20715 20679 20729 20730
refl 20711
law 20732
subst 20713 20706 20679 20731 20733
+ 1 20708
= 20709 20735
= 20671 1
+ 1233 20472
+ 1233 20474
= 20739 1
+ 51 20472
+ 51 20474
= 20742 246
refl 20741
law 20744
subst 20743 20472 20349 20501 20745
= 20739 20505
refl 20738
law 20748
subst 20747 1233 51 9039 20749
subst 20740 20741 20615 20746 20750
spec 9046 20349 9052
subst 20737 20738 20615 20751 20752
refl 20707
law 20754
subst 20736 20668 20615 20753 20755
subst 20710 20711 20680 20734 20756
spec 7247 20615 20528
subst 20678 20707 20680 20757 20758
subst 20678 20680 20622 20705 20759
refl 20675
law 20761
subst 20677 20669 20622 20760 20762
+ 1 20672
= 20673 20764
refl 20670
law 20766
subst 20765 20668 20615 20753 20767
subst 20674 20675 20623 20763 20768
* 20617 1
+ 55 7245
= 20770 20771
spec 7248 246 7249
spec 20772 20615 20773
subst 20620 20670 20623 20769 20774
subst 20620 20623 20164 20667 20775
* 208 1
s 20777
* 20614 20778
* 20617 20154
= 20780 20770
= 20154 1
+ 20349 51
+ 20353 51
= 20784 1
+ 51 11013
+ 1 20786
spec 18362 11013 18364
+ 11013 51
+ 1 20789
+ 369 51
+ 5 20791
= 20792 8
= 1249 20552
spec 15 11013 3803
spec 20794 51 20795
refl 20790
law 20797
subst 20793 20789 20786 20796 20798
spec 20389 51 20390
subst 20785 20790 20787 20799 20800
subst 20785 20787 20615 20788 20801
s 20349
= 1 20784
+ 20349 0
s 20805
+ 20353 0
s 20807
= 20808 208
add0 20349
law 20810
refl 20806
law 20812
subst 20809 20805 20349 20811 20813
addS 20349 0
law 20815
subst 20785 20806 20803 20814 20816
refl 20783
law 20818
subst 20804 20783 20803 20817 20819
= 20154 208
= 20153 1
* 246 1
* 7244 5
= 20824 1
+ 55 11013
+ 1952 369
= 20827 20552
refl 20826
law 20829
subst 20828 55 1 7233 20830
spec 7247 1 20528
subst 20825 20826 20349 20831 20832
= 20153 64
refl 20777
law 20835
subst 20834 208 246 19424 20836
subst 20822 20823 20349 20833 20837
refl 20778
law 20839
subst 20821 20777 20349 20838 20840
subst 20782 20803 20783 20820 20841
subst 20782 20783 20615 20802 20842
refl 20779
law 20844
subst 20781 20778 20615 20843 20845
* 1 20154
= 20155 20847
s 208
= 14575 1
+ 246 51
+ 7244 51
= 20852 1
+ 51 8966
+ 51 3718
= 20855 246
refl 20854
law 20857
subst 20856 8966 246 19408 20858
spec 8941 51 19403
subst 20853 20854 20614 20859 20860
s 246
= 1 20852
+ 246 0
s 20864
+ 7244 0
s 20866
= 20867 208
add0 246
law 20869
refl 20865
law 20871
subst 20868 20864 246 20870 20872
addS 246 0
law 20874
subst 20853 20865 20862 20873 20875
refl 20851
law 20877
subst 20863 20851 20862 20876 20878
= 14575 208
refl 20849
law 20881
subst 20880 208 246 19424 20882
subst 20850 20862 20851 20879 20883
subst 20850 20851 20614 20861 20884
* 20849 20778
refl 20886
law 20887
subst 20848 20849 20614 20885 20888
subst 20156 20779 20616 20846 20889
subst 20156 20616 20164 20776 20890
subst 20156 20164 20167 20613 20891
subst 20151 208 5 20152 20892
mp 20145 20146 20893
intro 20894
mp 20142 3803 20895
intro 20896
gen 20897
mp 211 20135 20898
intro 20899
dne 20900
intro 20901
gen 20902
mp 377 20134 20903
intro 20904
imp 346 89
all 20906
= 15989 17
imp 20908 89
all 20909
imp 20910 89
imp 20911 89
imp 646 20912
imp 20913 89
imp 20914 89
all 20915
imp 20916 89
* 208 5
spec 330 20918 3803
spec 20917 17 20919
imp 654 89
all 20921
imp 20922 89
spec 20921 1 3803
imp 15996 654
* 411 1
+ 20926 5
= 20927 542
imp 20928 89
all 20929
imp 20930 89
imp 20931 89
imp 1032 20932
imp 20933 89
imp 20934 1041
all 20935
= 339 549
imp 20937 89
all 20938
imp 20939 89
imp 20940 89
imp 337 20941
imp 20942 89
= 549 348
imp 20944 89
all 20945
imp 20946 89
imp 20947 89
imp 337 20948
imp 20949 89
imp 20943 20950
all 20951
all 20952
spec 359 127 3803
spec 20953 17 20954
spec 20936 5 20955
spec 20925 1 20956
mp 346 20957 3803
mp 355 20924 20958
intro 20959
mp 20923 3803 20960
intro 20961
gen 20962
mp 20907 20920 20963
intro 20964
dne 20965
gen 20966
gen 20967
gen 20968
mp 366 20905 20969
intro 20970
mp 345 3803 16119
intro 20972
dne 20973
mp 337 3803 20974
mp 343 3803 3803
intro 20976
intro 20977
mp 345 3803 20978
intro 20979
dne 20980
spec 494 1 3803
= 1 16132
subst 20983 339 142 3803 16142
subst 5902 339 348 16143 20984
mp 349 20982 20985
intro 20986
mp 496 3803 20987
intro 20988
gen 20989
mp 342 20981 20990
intro 20991
dne 20992
mp 352 20975 20993
intro 20994
intro 20995
gen 20996
gen 20997
gen 20998
gen 20999
mp 360 20971 21000
intro 21001
= 8 313
imp 21003 89
all 21004
imp 21005 89
imp 21006 298
imp 259 21007
all 21008
imp 21009 302
imp 21010 89
imp 21011 89
imp 259 21012
imp 21013 89
imp 21014 89
all 21015
imp 21016 89
imp 310 21017
all 21018
imp 1479 298
imp 259 21020
all 21021
imp 21022 215
imp 21023 89
imp 21024 89
imp 259 21025
imp 21026 89
imp 21027 89
all 21028
imp 21029 89
ind 310
= 59 183
imp 21032 89
all 21033
imp 21034 89
imp 1479 21035
imp 259 21036
all 21037
imp 117 89
imp 21038 21039
imp 21040 89
imp 21041 89
imp 250 21042
imp 21043 89
spec 21028 208 3803
mp 250 3803 19371
= 246 0
imp 21047 89
all 21048
imp 21049 89
spec 196 0 3803
spec 5397 1 5398
spec 5396 0 21052
mp 259 21053 3803
mp 1479 21054 3803
mp 21050 21051 21055
intro 21056
dne 21057
intro 21058
intro 21059
gen 21060
mp 21038 3803 21061
mp 117 21062 15971
intro 21063
mp 21041 21046 21064
intro 21065
mp 21044 21045 21066
intro 21067
mp 21030 21031 21068
= 8 591
imp 21070 89
all 21071
imp 21072 89
imp 21073 298
imp 259 21074
all 21075
imp 665 89
imp 21076 21077
imp 21078 89
imp 21079 89
imp 259 21080
imp 21081 89
imp 21082 89
all 21083
imp 21084 89
* 5 183
= 246 21086
imp 21087 89
all 21088
imp 21089 89
* 17 313
= 59 21091
imp 21092 89
all 21093
imp 21094 89
imp 21006 21095
imp 259 21096
all 21097
= 128 21086
imp 21099 89
all 21100
imp 21101 89
imp 21102 89
imp 21098 21103
imp 21104 89
imp 21105 89
imp 21090 21106
imp 21107 89
spec 21083 20591 3803
= 246 183
imp 21110 89
all 21111
imp 21112 89
spec 266 1 3803
spec 265 6 21114
mp 259 21115 3803
spec 250 5 3803
mp 21113 21116 21117
mp 21090 3803 21118
= 1 183
imp 21120 89
= 70 163
imp 21122 89
all 21123
imp 21124 89
imp 2786 21125
spec 279 1 3803
spec 278 5 21127
spec 21126 183 21128
imp 393 446
imp 259 21130
spec 21131 1 3803
mp 259 21132 3803
spec 281 17 7292
spec 224 183 18699
mp 21006 21135 3803
mp 21121 21136 3803
mp 317 21134 21137
mp 294 21133 21138
mp 298 21129 21139
mp 21095 3803 21140
intro 21141
= 64 21086
spec 21093 5 3803
= 2552 21091
subst 1205 1 183 3803 5198
* 1 313
= 318 21147
spec 66 183 3803
spec 21148 5 21149
subst 21145 183 1 21146 21150
mp 21143 21144 21151
intro 21152
mp 21095 3803 21153
intro 21154
mp 21121 21142 21155
intro 21156
dne 21157
intro 21158
intro 21159
gen 21160
mp 21098 3803 21161
= 8 21086
imp 21163 89
all 21164
imp 21165 89
spec 15338 1 15339
spec 6788 20591 21167
mp 136 21168 3803
spec 289 1 3803
spec 288 6 21170
mp 21113 21171 21117
mp 21166 21169 21172
mp 21102 21162 21173
intro 21174
mp 21105 21119 21175
intro 21176
mp 21108 21109 21177
intro 21178
intro 21179
mp 136 3803 3803
intro 21181
intro 21182
mp 303 3803 21183
intro 21184
dne 21185
mp 136 21180 21186
intro 21187
mp 301 3803 3803
intro 21189
intro 21190
mp 303 3803 21191
intro 21192
dne 21193
mp 301 21188 21194
intro 21195
mp 304 3803 3803
intro 21197
intro 21198
mp 306 3803 21199
intro 21200
dne 21201
mp 304 21196 21202
intro 21203
mp 306 3803 15490
intro 21205
dne 21206
mp 259 21204 21207
intro 21208
mp 307 21209 3803
mp 21085 3803 21210
intro 21211
gen 21212
mp 309 3803 21213
intro 21214
dne 21215
intro 21216
gen 21217
mp 21019 21069 21218
gen 21219
mp 312 21002 21220
intro 21221
+ 1233 1
= 21223 69
imp 21224 89
all 21225
imp 21226 89
= 21223 5
imp 21228 89
all 21229
imp 21230 89
imp 21231 259
imp 1237 21232
spec 5397 1233 5398
spec 21233 59 21234
= 51 1233
imp 10951 259
spec 125 51 3803
spec 21237 1233 21238
= 1 1233
refl 1233
law 21241
subst 21240 1233 51 9039 21242
mp 21236 21239 21243
mp 1237 21235 21244
= 21223 163
imp 21246 89
all 21247
imp 21248 89
imp 259 21249
imp 523 21250
= 16538 761
imp 21252 89
all 21253
imp 21254 89
imp 123 21255
imp 389 21256
all 21257
spec 16553 5 16554
spec 21258 51 21259
spec 21251 1 21260
mp 255 21261 3803
mp 259 21262 3803
mp 21227 21245 21263
intro 21264
intro 21265
gen 21266
gen 21267
mp 267 21222 21268
intro 21269
= 51 1959
imp 21271 89
all 21272
imp 21273 89
imp 21274 89
imp 1957 21275
imp 21276 89
= 51 348
imp 21278 89
all 21279
imp 21280 89
imp 21281 89
imp 337 21282
imp 21283 89
s 12708
+ 21285 1
= 21286 1976
imp 21287 89
all 21288
imp 21289 89
+ 1981 12708
= 51 21291
imp 21292 89
all 21293
imp 21294 89
imp 21295 89
imp 21290 21296
imp 21297 89
imp 21284 21298
imp 1970 21299
all 21300
all 21301
imp 21277 89
imp 21302 21303
imp 21304 89
imp 21305 89
imp 21277 21306
imp 21307 89
imp 21308 89
all 21309
imp 21310 89
spec 2003 51 3803
s 1233
= 846 21313
imp 21314 89
all 21315
imp 21316 89
* 1 21313
+ 21318 51
= 51 21319
imp 21320 89
all 21321
imp 21322 89
imp 21323 89
imp 21317 21324
imp 21325 89
* 183 51
s 21327
= 7 21328
imp 21329 89
all 21330
imp 21331 89
* 1 21328
+ 21333 5
= 51 21334
imp 21335 89
all 21336
imp 21337 89
imp 21338 89
imp 21332 21339
imp 21340 89
* 1974 51
s 21342
= 8214 21343
imp 21344 89
all 21345
imp 21346 89
* 1 21343
+ 21348 7399
= 51 21349
imp 21350 89
all 21351
imp 21352 89
imp 21353 89
imp 21347 21354
imp 21355 89
imp 21341 21356
imp 1970 21357
all 21358
all 21359
imp 21326 89
imp 21360 21361
imp 21362 89
imp 21363 89
imp 21326 21364
imp 21365 89
spec 21309 51 3803
= 5086 21313
spec 21315 0 3803
= 1 21313
= 21313 1
= 21313 208
refl 21313
law 21373
subst 21372 1233 51 9039 21374
subst 21371 845 5090 5103 21375
subst 21370 21313 5090 21376 21374
subst 5089 5090 21313 21377 5115
mp 21368 21369 21378
intro 21379
mp 21317 3803 21380
* 0 21313
+ 21382 51
= 51 21383
spec 21321 0 3803
= 1 21383
= 21383 1
= 21383 8966
= 21382 1
* 0 5090
spec 49 5090 3803
= 21382 48
refl 21382
law 21393
subst 21392 21313 5090 21376 21394
subst 21389 21390 0 21391 21395
refl 21383
law 21397
subst 21388 21382 0 21396 21398
subst 21387 3977 51 3978 21399
subst 21386 21383 51 21400 21398
mp 21384 21385 21401
intro 21402
mp 21323 21381 21403
intro 21404
mp 21326 3803 21405
mp 21360 3803 9270
mp 21326 21407 21405
intro 21408
mp 21363 21406 21409
intro 21410
mp 21366 21367 21411
intro 21412
mp 21311 21312 21413
intro 21414
gen 21415
mp 2006 21270 21416
intro 21417
mp 1204 10950 3803
= 3147 751
imp 21420 89
all 21421
imp 21422 89
* 394 142
= 3147 21424
imp 21425 89
all 21426
imp 21427 89
imp 21428 89
imp 1211 21429
spec 21430 1 3803
mp 1211 21431 3803
spec 8593 127 8595
mp 298 21433 3803
mp 2806 21434 3803
= 10972 21424
imp 21436 89
all 21437
imp 21438 89
imp 2602 1154
imp 1773 21440
imp 944 2602
imp 8539 21442
all 21443
spec 1158 5 3803
spec 21444 17 21445
spec 21441 127 21446
mp 2786 21447 3803
mp 1773 21448 3803
= 10978 2993
imp 21450 89
all 21451
imp 21452 89
* 1361 59
= 21454 21424
spec 21451 59 3803
* 10977 69
= 21457 4429
= 1 378
refl 69
law 21460
subst 21459 69 394 3803 21461
subst 2969 394 69 21462 8434
= 21457 1751
= 1 163
refl 70
law 21466
subst 21465 70 142 3803 21467
subst 5345 142 70 21468 16135
= 21457 1
* 69 70
* 378 163
= 1 21472
= 21472 1
* 1069 70
* 929 163
= 21476 17875
refl 21475
law 21478
subst 21477 70 2552 18929 21479
= 21472 18265
refl 21471
law 21482
subst 21481 69 1069 19071 21483
subst 21474 21475 18883 21480 21484
subst 21474 18883 18819 18947 21485
subst 21473 21471 18819 21486 21483
* 1361 64
* 10977 1069
= 21489 1
* 17 20098
* 127 19670
= 21492 268
refl 21491
law 21494
subst 21493 20098 11087 20116 21495
* 127 268
= 10978 21497
spec 17791 17 17792
spec 21498 64 21499
subst 21490 21491 19183 21496 21500
subst 21490 19183 18819 19231 21501
= 21457 10978
refl 21454
law 21504
subst 21503 59 64 8532 21505
subst 21470 21488 18819 21502 21506
subst 21470 18819 21471 21487 21507
subst 21464 70 142 21469 21508
subst 21458 69 394 21463 21509
mp 21455 21456 21510
intro 21511
mp 21453 3803 21512
intro 21513
gen 21514
mp 2805 21449 21515
intro 21516
dne 21517
mp 21439 3803 21518
intro 21519
gen 21520
mp 526 21435 21521
intro 21522
dne 21523
mp 21423 21432 21524
intro 21525
mp 298 21526 11168
intro 21527
mp 1211 21528 11175
intro 21529
mp 3191 21530 3803
mp 89 3803 21531
intro 21532
gen 21533
mp 3193 21419 21534
intro 21535
dne 21536
intro 21537
dne 21538
intro 21539
intro 21540
gen 21541
mp 1813 3803 21542
imp 21423 89
imp 1211 21544
spec 21545 1 3803
mp 1211 21546 3803
= 268 378
imp 21548 89
all 21549
imp 21550 89
= 10972 5
imp 21552 89
all 21553
imp 21554 89
imp 2602 21555
imp 10976 21556
= 10978 17
imp 21558 89
all 21559
imp 21560 89
imp 944 11000
imp 21561 21562
all 21563
spec 1158 11013 3803
spec 21564 17 21565
spec 21557 69 21566
mp 3170 21567 3803
= 69 69
spec 21549 5 3803
mp 21569 21570 21461
intro 21571
mp 21551 21568 21572
mp 3233 21547 21573
intro 21574
intro 21575
gen 21576
mp 3173 3803 21577
= 70 378
imp 21579 89
all 21580
imp 21581 89
= 10972 127
imp 21583 89
all 21584
imp 21585 89
imp 1154 21555
imp 21586 21587
spec 21564 5 21565
spec 21588 69 21589
mp 3155 21590 3803
= 1069 69
spec 21580 17 3803
subst 21459 69 1069 19071 21461
mp 21592 21593 21594
intro 21595
mp 21582 21591 21596
mp 3233 21547 21597
intro 21598
intro 21599
gen 21600
mp 3214 21578 21601
intro 21602
mp 3239 21543 21603
intro 21604
intro 21605
mp 3243 3803 21606
imp 2806 89
= 70 761
imp 21609 89
all 21610
imp 21611 89
imp 21612 89
imp 2935 21613
imp 21608 21614
imp 1405 21615
spec 3222 1 3803
spec 3221 17 21617
spec 21616 5 21618
mp 1211 21619 3803
mp 1170 21620 3803
mp 1126 21621 3803
= 59 369
imp 21623 89
all 21624
imp 21625 89
= 70 1361
imp 21627 89
all 21628
imp 21629 89
imp 21555 944
imp 21630 21631
spec 1157 11013 8594
spec 21632 69 21633
= 11013 11013
spec 21624 1 3803
refl 11013
law 21637
mp 21635 21636 21638
intro 21639
mp 21626 21634 21640
mp 3233 21641 3803
mp 1836 21622 21642
mp 89 3803 21643
intro 21644
= 3147 929
imp 21646 89
all 21647
imp 21648 89
imp 21649 3155
imp 3155 21649
imp 21651 89
imp 21650 21652
= 59 1361
imp 21654 89
all 21655
imp 21656 89
imp 21657 1846
all 21658
= 59 7397
imp 21660 89
all 21661
imp 21662 89
imp 21663 446
imp 446 21663
imp 21665 89
imp 21664 21666
imp 21667 89
imp 8487 21668
imp 8491 527
imp 527 8491
imp 21671 89
imp 21670 21672
imp 21673 89
imp 1832 21674
all 21675
spec 1844 5 3803
spec 21676 17 21677
spec 21669 11013 21678
imp 1848 89
imp 1848 21680
imp 21681 89
imp 21659 21682
imp 21682 21659
imp 21684 89
imp 21683 21685
= 59 10977
imp 21687 89
all 21688
imp 21689 89
imp 21690 1811
all 21691
imp 1813 3135
imp 21693 89
imp 21692 21694
imp 21694 21692
imp 21696 89
imp 21695 21697
imp 21698 89
spec 3144 1 3803
spec 3143 1 21700
spec 21699 17 21701
mp 21684 3803 3803
intro 21703
intro 21704
mp 21686 21702 21705
intro 21706
dne 21707
imp 1848 1170
imp 1170 1848
imp 21710 89
imp 21709 21711
spec 2942 1 3803
spec 2941 17 21713
mp 1211 21714 3803
mp 21710 3803 3803
intro 21716
intro 21717
mp 21712 21715 21718
intro 21719
dne 21720
mp 1120 10955 8647
mp 10951 21722 10957
intro 21723
imp 398 1846
all 21725
imp 21726 3224
imp 1777 1830
all 21728
imp 21729 3057
all 21730
spec 3228 17 3803
spec 21731 5 21732
spec 21727 1 21733
mp 3225 21734 3803
mp 446 21735 3803
mp 298 21736 3803
mp 1203 21724 21737
intro 21738
mp 1170 21721 21739
mp 1848 3803 21740
mp 1848 21741 21740
intro 21742
mp 21682 21708 21743
mp 21659 21679 21744
mp 21650 3803 3803
intro 21746
intro 21747
mp 21653 21745 21748
intro 21749
dne 21750
subst 21555 69 1069 19071 3803
mp 21649 21751 21752
mp 3155 11612 21753
mp 89 3803 21754
intro 21755
mp 1126 21645 21756
intro 21757
dne 21758
mp 89 3803 21759
intro 21760
spec 3287 1 3803
mp 1211 21762 3803
imp 3233 3170
imp 3170 3233
imp 21765 89
imp 21764 21766
imp 21657 1830
all 21768
imp 3132 527
imp 527 3132
imp 21771 89
imp 21770 21772
imp 21773 89
imp 1848 21774
= 59 3030
imp 21776 89
all 21777
imp 21778 89
imp 21779 398
imp 398 21779
imp 21781 89
imp 21780 21782
imp 21783 89
imp 1832 21784
all 21785
spec 1844 17 3803
spec 21786 5 21787
spec 21775 11013 21788
imp 1832 89
imp 1832 21790
imp 21791 89
imp 21769 21792
imp 21792 21769
imp 21794 89
imp 21793 21795
spec 21699 5 21701
mp 21794 3803 3803
intro 21798
intro 21799
mp 21796 21797 21800
intro 21801
dne 21802
imp 1832 1126
imp 1126 1832
imp 21805 89
imp 21804 21806
spec 2941 5 21713
mp 1211 21808 3803
mp 21805 3803 3803
intro 21810
intro 21811
mp 21807 21809 21812
intro 21813
dne 21814
mp 1126 21815 21739
mp 1832 3803 21816
mp 1832 21817 21816
intro 21818
mp 21792 21803 21819
mp 21769 21789 21820
mp 21764 3803 3803
intro 21822
intro 21823
mp 21767 21821 21824
intro 21825
dne 21826
mp 3233 21827 3803
mp 3170 21763 21828
mp 89 3803 21829
intro 21830
mp 1170 21761 21831
intro 21832
dne 21833
intro 21834
intro 21835
gen 21836
intro 21837
mp 3214 3803 3803
intro 21839
intro 21840
mp 3238 3803 21841
intro 21842
dne 21843
mp 3214 21838 21844
intro 21845
mp 3173 3803 3803
intro 21847
intro 21848
mp 3238 3803 21849
intro 21850
dne 21851
mp 3173 21846 21852
intro 21853
mp 3239 3803 3803
intro 21855
intro 21856
mp 3241 3803 21857
intro 21858
dne 21859
mp 3239 21854 21860
intro 21861
mp 1813 3803 3803
intro 21863
intro 21864
mp 3241 3803 21865
intro 21866
dne 21867
mp 1813 21862 21868
intro 21869
mp 3242 21870 3803
intro 21871
mp 3244 21607 21872
intro 21873
gen 21874
gen 21875
mp 3249 21418 21876
intro 21877
spec 3224 1 3803
mp 446 21879 3803
mp 298 21880 3803
intro 21881
intro 21882
intro 21883
gen 21884
gen 21885
gen 21886
mp 3229 21878 21887
intro 21888
mp 1154 3803 8525
intro 21890
intro 21891
intro 21892
intro 21893
gen 21894
gen 21895
gen 21896
mp 3223 21889 21897
intro 21898
= 1362 17
imp 21900 89
all 21901
imp 21902 89
= 184 1361
imp 21904 89
all 21905
imp 21906 89
= 695 10977
imp 21908 89
all 21909
imp 21910 89
+ 10977 1
= 21912 5
imp 21913 89
all 21914
imp 21915 89
imp 21916 6634
imp 21911 21917
spec 6643 369 6644
spec 21918 5 21919
= 7 10977
imp 21921 89
all 21922
imp 21923 89
+ 13926 1
= 21925 163
imp 21926 89
all 21927
imp 21928 89
imp 136 21929
imp 523 21930
imp 1861 21931
+ 13549 1
= 21933 761
imp 21934 89
all 21935
imp 21936 89
imp 123 21937
imp 255 21938
imp 2598 21939
all 21940
= 21933 163
imp 21942 89
all 21943
imp 21944 89
imp 123 21945
imp 255 21946
imp 1861 21947
all 21948
all 21949
spec 1306 51 3803
spec 21950 5 21951
spec 21941 5 21952
spec 21932 5 21953
spec 3165 5 3803
mp 1405 21955 3803
mp 1221 21954 21956
spec 3210 5 3803
mp 1405 21958 3803
mp 255 21957 21959
mp 9196 21960 9198
subst 21924 1952 5 8976 21961
mp 21907 21920 21962
= 10972 17
imp 21964 89
all 21965
imp 21966 89
imp 207 21916
imp 11000 21968
spec 1347 369 3803
spec 21969 5 21970
imp 298 1205
imp 1205 298
imp 21973 89
imp 21972 21974
spec 1885 1 3803
spec 1884 5 21976
mp 1211 21977 3803
mp 1405 21978 3803
mp 21972 3803 3803
intro 21980
intro 21981
mp 21975 21979 21982
intro 21983
dne 21984
spec 21632 5 21633
mp 21626 21986 21640
mp 3155 21987 3803
mp 298 21985 21988
subst 3170 1 5 21989 3803
mp 21967 21971 21990
intro 8724
intro 21992
mp 1404 3803 21993
intro 21994
dne 21995
mp 1221 11152 21996
mp 255 11150 21997
mp 11149 21998 11155
intro 21999
mp 1340 21991 22000
mp 21903 21963 22001
mp 6725 6726 22002
intro 22003
intro 22004
gen 22005
intro 22006
gen 22007
mp 3216 21899 22008
intro 22009
mp 1120 8775 8647
intro 22011
gen 22012
mp 3211 22010 22013
intro 22014
= 163 17
= 161 1
= 161 1620
= 762 127
imp 22019 89
imp 760 22020
imp 22021 89
imp 22022 89
all 22023
imp 22024 89
imp 389 22025
imp 22026 89
imp 5505 22027
imp 22028 89
= 162 127
imp 22030 89
imp 760 22031
imp 22032 89
imp 22033 89
all 22034
imp 22035 89
imp 389 22036
imp 22037 89
imp 2992 22038
imp 22039 89
imp 2675 780
+ 2326 1
= 22042 142
imp 22043 89
imp 5632 22044
imp 22045 89
imp 22046 89
all 22047
imp 22048 89
imp 3523 22049
imp 22050 89
imp 22041 22051
imp 22052 89
= 5875 142
imp 22054 89
imp 5632 22055
imp 22056 89
imp 22057 89
all 22058
imp 22059 89
imp 3523 22060
imp 22061 89
imp 5580 22062
imp 22063 89
imp 22064 768
imp 22053 22065
imp 5609 781
+ 4412 1
= 22068 394
imp 22069 89
imp 5685 22070
imp 22071 89
imp 22072 89
all 22073
imp 22074 89
imp 5615 22075
imp 22076 89
imp 22067 22077
imp 22078 89
imp 5609 206
= 5897 394
imp 22081 89
imp 5685 22082
imp 22083 89
imp 22084 89
all 22085
imp 22086 89
imp 5615 22087
imp 22088 89
imp 22080 22089
imp 22090 89
imp 22091 119
imp 22079 22092
all 22093
= 787 542
imp 22095 89
imp 786 22096
imp 22097 89
imp 22098 89
all 22099
imp 22100 89
imp 523 22101
imp 22102 89
imp 782 22103
imp 22104 89
= 800 542
imp 22106 89
imp 786 22107
imp 22108 89
imp 22109 89
all 22110
imp 22111 89
imp 523 22112
imp 22113 89
imp 799 22114
imp 22115 89
imp 22116 119
imp 22105 22117
all 22118
all 22119
spec 816 17 3803
spec 22120 127 22121
spec 22094 5 22122
spec 22066 1 22123
mp 22040 22124 3803
+ 268 0
= 22126 17
imp 22127 89
imp 389 22128
imp 22129 89
+ 3030 1
= 22131 142
imp 22132 89
imp 5632 22133
imp 22134 89
imp 22135 89
all 22136
imp 22137 89
imp 3523 22138
imp 22139 89
imp 2737 22140
imp 22141 89
imp 22022 22142
imp 22057 22079
all 22144
= 818 394
imp 22146 89
imp 453 22147
imp 22148 89
imp 22149 22105
all 22150
all 22151
spec 826 17 3803
spec 22152 127 22153
spec 22145 1 22154
spec 22143 0 22155
mp 389 3803 6039
+ 761 0
= 22158 1
= 1 761
subst 22160 268 2246 12715 12307
+ 2246 0
add0 2246
law 22163
= 22158 5110
refl 22126
law 22166
subst 22165 268 2246 12715 22167
subst 22159 22162 2246 22164 22168
subst 22159 2246 268 22161 22169
subst 22159 268 17 3803 22170
mp 22127 22157 22171
intro 22172
mp 22130 22156 22173
mp 22029 22125 22174
refl 163
law 22176
subst 22018 5 1 22175 22177
subst 22017 268 17 3803 22178
mp 22016 3803 22179
intro 22180
= 6518 1
= 3501 1
= 3501 64
subst 3047 127 0 3803 10674
refl 48
law 22186
subst 22184 0 127 22185 22187
subst 22183 268 17 3803 22188
= 1 3501
subst 22190 48 0 6526 22187
subst 22182 0 48 22191 6537
subst 22182 48 17 22189 22192
= 161 2552
subst 22194 127 0 3803 22177
subst 22017 3501 17 22193 22195
mp 22016 3803 22196
intro 22197
mp 2560 22181 22198
intro 22199
dne 22200
mp 22016 3803 22201
intro 22202
gen 22203
mp 271 3803 22204
intro 22205
dne 22206
intro 22207
intro 22208
gen 22209
gen 22210
gen 22211
mp 844 22015 22212
intro 22213
mp 795 3803 3803
intro 22215
intro 22216
mp 797 3803 22217
intro 22218
dne 22219
mp 523 22220 6083
= 162 394
imp 22222 89
imp 760 22223
imp 22224 89
imp 22225 89
all 22226
imp 22227 89
imp 389 22228
imp 22229 89
imp 2992 22230
mp 22229 3803 3803
intro 22232
intro 22233
mp 22231 3803 22234
intro 22235
dne 22236
mp 389 22237 6039
imp 5851 202
+ 751 5
= 22240 394
imp 22241 89
imp 541 22242
imp 22243 89
+ 21424 17
= 22245 542
imp 22246 89
imp 895 22247
imp 22248 89
= 22042 542
imp 22250 89
imp 5632 22251
imp 22252 89
imp 10476 769
imp 22254 89
imp 22253 22255
imp 22249 22256
+ 2993 127
= 22258 549
imp 22259 89
imp 7915 22260
imp 22261 89
imp 16169 6960
imp 22263 89
imp 5901 22264
imp 22262 22265
all 22266
* 549 542
+ 22268 17
= 22269 720
imp 22270 89
imp 5912 22271
imp 22272 89
= 542 5
imp 22274 769
imp 22275 89
imp 5927 22276
imp 22273 22277
all 22278
all 22279
spec 5957 127 5973
spec 22280 5 22281
spec 22267 17 22282
spec 22257 1 22283
mp 22244 22284 3803
mp 22225 22285 3803
mp 22239 22286 5982
intro 22287
dne 22288
intro 22289
mp 22222 3803 3803
intro 22291
intro 22292
mp 22224 3803 22293
intro 22294
dne 22295
mp 22222 22290 22296
intro 22297
mp 22224 3803 6388
intro 22299
dne 22300
mp 760 22298 22301
intro 22302
mp 22225 22303 3803
mp 5851 3803 22304
intro 22305
gen 22306
mp 22227 22238 22307
intro 22308
dne 22309
intro 22310
mp 788 3803 3803
intro 22312
intro 22313
mp 790 3803 22314
intro 22315
dne 22316
mp 788 22311 22317
intro 22318
mp 786 3803 3803
intro 22320
intro 22321
mp 790 3803 22322
intro 22323
dne 22324
mp 786 22319 22325
intro 22326
mp 791 22327 3803
mp 37 3803 22328
intro 22329
gen 22330
mp 793 22221 22331
intro 22332
dne 22333
mp 119 3803 22334
intro 22335
mp 799 3803 3803
intro 22337
intro 22338
mp 810 3803 22339
intro 22340
dne 22341
mp 780 22342 3803
subst 1205 1 0 22343 5198
mp 782 3803 3803
intro 22345
intro 22346
mp 797 3803 22347
intro 22348
dne 22349
mp 780 22350 3803
subst 768 0 1 22344 22351
mp 119 3803 22352
intro 22353
mp 1760 22336 22354
intro 22355
dne 22356
intro 22357
intro 22358
gen 22359
gen 22360
gen 22361
gen 22362
mp 817 22214 22363
intro 22364
imp 3287 89
imp 22366 89
all 22367
imp 22368 89
= 3147 394
imp 22370 89
all 22371
imp 22372 89
imp 22373 89
imp 1211 22374
imp 22375 89
imp 22376 89
all 22377
imp 22378 89
imp 10976 89
imp 1405 22380
imp 22381 89
spec 22377 5 3803
mp 1405 3803 3803
mp 10976 22384 11138
intro 22385
mp 22382 22383 22386
intro 22387
mp 22379 3803 22388
intro 22389
gen 22390
mp 297 3803 22391
intro 22392
dne 22393
intro 22394
mp 298 22395 11168
intro 22396
mp 1211 22397 11175
intro 22398
mp 3191 22399 3803
mp 22369 3803 22400
intro 22401
gen 22402
mp 3193 21419 22403
intro 22404
dne 22405
intro 22406
intro 22407
gen 22408
gen 22409
mp 3209 22365 22410
intro 22411
spec 3195 1 3803
mp 1204 22413 3803
intro 22414
mp 3195 3803 22415
all 3190
imp 1211 1170
spec 22418 1 3803
mp 1211 22419 3803
mp 298 22420 3803
intro 22421
mp 298 22422 11168
intro 22423
mp 1211 22424 11175
intro 22425
mp 3191 22426 3803
mp 89 3803 22427
intro 22428
gen 22429
mp 3193 3803 22430
intro 22431
dne 22432
intro 22433
spec 1475 1 3803
mp 1211 22435 3803
subst 944 5 51 3803 3803
mp 1471 22436 22437
intro 22438
intro 22439
gen 22440
mp 22417 22434 22441
intro 22442
intro 22443
mp 3197 22416 22444
intro 22445
gen 22446
mp 3201 22412 22447
intro 22448
spec 1472 1 3803
mp 1471 22450 3803
mp 1203 21724 22451
intro 22452
intro 22453
gen 22454
mp 1476 22449 22455
intro 22456
spec 1466 1 3803
spec 1465 51 22458
mp 1471 22459 3803
spec 97 1 3803
mp 97 22460 22461
intro 22462
gen 22463
mp 1473 22457 22464
intro 22465
imp 207 136
imp 1154 22467
spec 1347 5 3803
spec 22468 1 22469
mp 944 22470 3803
mp 207 22471 3803
mp 123 6607 22472
mp 1340 11148 3803
mp 219 22473 22474
mp 119 3803 22475
intro 22476
subst 119 0 5 11155 3803
intro 22478
= 48 17
imp 22480 89
all 22481
imp 22482 89
spec 1338 5 3803
subst 446 1 0 3803 3803
mp 22483 22484 22485
mp 781 22479 22486
subst 1205 1 5 22487 5198
mp 119 3803 22488
intro 22489
mp 207 22477 22490
intro 22491
dne 22492
mp 119 3803 22493
intro 22494
subst 768 0 1 6967 3803
intro 22496
spec 1338 1 3803
subst 298 5 0 3803 3803
mp 1337 22498 22499
mp 206 22497 22500
mp 119 3803 22501
intro 22502
mp 1340 22495 22503
intro 22504
dne 22505
intro 22506
intro 22507
gen 22508
gen 22509
mp 1467 22466 22510
intro 22511
imp 409 3195
all 22513
all 22514
= 7 6
imp 22516 89
all 22517
imp 22518 89
= 7 183
imp 22520 89
all 22521
imp 22522 89
imp 22523 3195
spec 22514 208 3803
spec 22524 1 22525
spec 107 208 3803
mp 22519 22526 22527
gen 22528
intro 22529
all 22524
imp 22514 22531
all 22532
imp 7541 3195
all 22534
ind 22514
mp 22535 22536 18504
imp 10952 1120
imp 259 22538
spec 225 51 3803
spec 22539 1 22540
mp 259 22541 7316
subst 1203 51 1 3803 11528
mp 1203 3803 22543
intro 22544
mp 10952 22542 22545
mp 1120 8663 22546
mp 1212 22547 3803
imp 22418 89
imp 22549 89
all 22550
imp 22551 89
imp 453 3195
spec 22553 1 3803
mp 409 22554 3803
mp 1204 22555 10959
imp 1211 2787
imp 22557 89
imp 22558 89
all 22559
imp 22560 89
spec 22559 1 3803
mp 446 10971 8598
intro 22563
mp 22549 22562 22564
intro 22565
intro 22566
mp 298 22567 11168
intro 22568
mp 1211 22569 11175
intro 22570
mp 3191 22571 3803
mp 22561 3803 22572
intro 22573
gen 22574
mp 3193 22556 22575
intro 22576
dne 22577
intro 22578
mp 409 22579 8673
intro 22580
mp 1120 22581 8678
intro 22582
mp 1351 22583 8686
intro 22584
mp 298 22585 8691
intro 22586
mp 1354 22587 3803
mp 22552 3803 22588
intro 22589
gen 22590
mp 1356 22548 22591
intro 22592
dne 22593
mp 3194 3803 22594
intro 22595
imp 92 89
imp 1211 22597
imp 22598 89
spec 3192 1 3803
spec 92 1 3803
mp 92 10971 22601
intro 22602
mp 22599 22600 22603
intro 22604
mp 3194 3803 22605
intro 22606
mp 1212 22596 22607
intro 22608
dne 22609
mp 3194 3803 22610
intro 22611
imp 3189 1116
imp 22613 89
spec 3192 845 3803
spec 102 845 3803
subst 1115 0 1 6967 22616
mp 1115 10908 22617
intro 22618
mp 22614 22615 22619
intro 22620
mp 3194 3803 22621
intro 22622
mp 207 22612 22623
intro 22624
dne 22625
intro 22626
intro 22627
imp 786 3195
spec 22629 1 3803
imp 136 201
imp 2029 22631
spec 6701 5 6702
spec 22632 17 22633
mp 409 22634 3803
spec 14563 17 14564
mp 616 22636 3803
mp 405 22635 22637
mp 453 22630 22638
intro 22639
gen 22640
mp 22514 22628 22641
intro 22642
gen 22643
intro 22644
gen 22645
mp 22533 22537 22646
mp 22515 22530 22647
mp 3196 22512 22648
intro 22649
imp 3182 89
imp 7289 22651
imp 1120 22652
all 22653
* 845 845
= 3098 22655
imp 22656 89
all 22657
imp 22658 89
= 3098 1243
imp 22660 89
all 22661
imp 22662 89
imp 219 22651
imp 1120 22664
all 22665
imp 22666 3189
imp 22663 22667
imp 1135 22668
spec 1409 845 3803
spec 22669 51 22670
mp 1135 22671 5118
+ 1121 51
= 22673 22655
spec 22657 51 3803
= 22673 1
+ 51 5090
+ 51 22677
= 1 22655
= 22655 1
* 5090 5090
= 22681 1
+ 5090 5090
+ 5090 1
= 22684 20614
spec 8942 51 8943
spec 22685 5090 22686
* 51 5090
+ 22688 22688
= 22689 1
+ 5090 22688
= 22691 22684
= 22688 1
+ 1233 1233
= 22694 1
+ 51 1233
= 22696 246
refl 22696
law 22698
subst 22697 1233 51 9039 22699
+ 1 1233
= 22694 22701
refl 22694
law 22703
subst 22702 1233 51 9039 22704
subst 22695 22696 5090 22700 22705
spec 9046 51 9052
subst 22693 22694 5090 22706 22707
refl 22691
law 22709
subst 22692 22688 5090 22708 22710
+ 1 22688
= 22689 22712
refl 22689
law 22714
subst 22713 22688 5090 22708 22715
subst 22690 22691 22683 22711 22716
spec 7243 5090 7250
subst 22682 22689 22683 22717 22718
subst 22682 22683 22678 22687 22719
* 5090 845
= 22721 7224
refl 22721
law 22723
subst 22722 845 5090 5103 22724
* 1 845
= 22655 22726
refl 22655
law 22728
subst 22727 845 5090 5103 22729
subst 22680 22721 22681 22725 22730
subst 22680 22681 22678 22720 22731
subst 22679 22655 22678 22732 22729
+ 22677 51
= 22734 1
+ 5090 51
+ 51 22736
= 22737 246
spec 22685 51 22686
refl 22737
law 22740
subst 22738 22736 22677 22739 22741
+ 22677 1
+ 51 22684
= 22743 22744
spec 8942 5090 8943
spec 22745 51 22746
subst 22735 22737 22678 22742 22747
= 22673 8966
= 1121 1
s 5090
= 1 22736
= 22736 1
s 5107
= 22754 208
refl 22754
law 22756
subst 22755 5107 5090 5109 22757
addS 5090 0
law 22759
subst 22753 22754 22751 22758 22760
refl 22736
law 22762
subst 22752 22736 22751 22761 22763
= 1121 208
refl 1121
law 22766
subst 22765 845 5090 5103 22767
subst 22750 22751 22736 22764 22768
subst 22750 22736 22677 22739 22769
refl 22673
law 22771
subst 22749 1121 22677 22770 22772
subst 22676 22734 22678 22748 22773
subst 22676 22678 22655 22733 22774
mp 22674 22675 22775
intro 22776
mp 22659 22672 22777
= 846 51
imp 22779 89
all 22780
imp 22781 89
spec 196 51 3803
imp 123 1120
imp 1221 22784
all 22785
spec 140 845 3803
spec 22786 1 22787
spec 22785 51 22788
mp 1120 22789 3803
mp 7289 22790 3803
mp 22782 22783 22791
intro 22792
intro 22793
intro 22794
gen 22795
mp 22654 22778 22796
mp 3189 22650 22797
intro 22798
= 1249 142
imp 22800 89
all 22801
imp 22802 89
imp 8784 89
imp 22803 22804
imp 22805 89
imp 22806 123
all 22807
imp 22808 1170
imp 1120 22809
all 22810
imp 22811 89
imp 1221 22812
imp 22813 89
imp 1405 22814
imp 22814 1405
imp 22816 89
imp 22815 22817
spec 1394 5 3803
mp 22816 3803 3803
intro 22820
intro 22821
mp 22818 22819 22822
intro 22823
dne 22824
imp 294 2787
imp 1120 22826
spec 22827 1 3803
mp 1120 22828 3803
imp 6634 89
imp 22830 294
spec 1162 5 3803
spec 22831 1 22832
imp 22806 89
all 22834
spec 1289 17 3803
= 592 142
imp 22837 89
all 22838
imp 22839 89
spec 196 127 3803
* 313 313
+ 22842 1
= 22843 142
imp 22844 89
all 22845
imp 22846 89
= 592 22842
imp 22848 89
all 22849
imp 22850 89
* 591 591
= 5865 22852
imp 22853 89
all 22854
imp 22855 89
+ 22852 1
= 22857 5
imp 22858 89
all 22859
imp 22860 89
imp 22861 7927
imp 22856 22862
= 5886 17
imp 22864 89
all 22865
imp 22866 89
= 5886 5
imp 22868 89
all 22869
imp 22870 89
imp 123 22871
imp 22867 22872
all 22873
* 183 183
spec 140 313 3803
spec 22874 22875 22876
spec 22863 127 22877
mp 22851 22878 3803
= 22843 369
imp 22880 89
all 22881
imp 22882 89
= 22857 1361
imp 22884 89
all 22885
imp 22886 89
= 1362 5
imp 22888 89
all 22889
imp 22890 89
imp 22891 22861
imp 22887 22892
* 593 593
+ 22894 1
= 22895 17
imp 22896 89
all 22897
imp 22898 89
= 22895 5
imp 22900 89
all 22901
imp 22902 89
imp 123 22903
imp 22899 22904
all 22905
spec 140 22875 3803
spec 22906 11013 22907
spec 22893 127 22908
= 22857 69
imp 22910 89
all 22911
imp 22912 89
imp 5392 22913
imp 6640 22914
= 5865 127
imp 22916 89
all 22917
imp 22918 89
+ 13463 1
= 22920 163
imp 22921 89
all 22922
imp 22923 89
imp 123 22924
imp 22919 22925
all 22926
= 5886 127
imp 22928 89
all 22929
imp 22930 89
* 2078 17
+ 22932 1
= 22933 163
imp 22934 89
all 22935
imp 22936 89
imp 123 22937
imp 22931 22938
all 22939
all 22940
spec 172 183 3803
spec 22941 1 22942
spec 22927 183 22943
spec 22915 1 22944
imp 136 5392
imp 1294 22946
= 5865 17
imp 22948 89
all 22949
imp 22950 89
imp 123 7927
imp 22951 22952
all 22953
spec 140 183 3803
spec 22954 5 22955
spec 22947 1 22956
mp 5259 22957 3803
= 1249 394
imp 22959 89
all 22960
imp 22961 89
= 5865 1243
imp 22963 89
all 22964
imp 22965 89
imp 22966 89
imp 22962 22967
imp 22968 89
imp 22969 136
spec 22970 1 3803
mp 22806 22971 3803
mp 123 22958 22972
mp 6634 22945 22973
mp 6634 22974 22973
mp 22883 22909 22975
mp 22803 3803 3803
intro 22977
intro 22978
mp 22805 3803 22979
intro 22980
dne 22981
mp 22803 22976 22982
mp 22847 22879 22983
mp 22840 22841 22984
mp 89 3803 22985
intro 22986
gen 22987
mp 22835 22836 22988
intro 22989
dne 22990
intro 22991
mp 1160 22833 22992
mp 219 22829 22993
mp 446 22994 3803
intro 22995
intro 22996
intro 22997
gen 22998
mp 22811 8724 22999
intro 23000
mp 22814 22825 23001
intro 23002
intro 23003
intro 23004
gen 23005
gen 23006
mp 1410 22799 23007
intro 23008
imp 1377 89
all 23010
spec 1289 5 3803
imp 6634 1212
imp 1861 23013
imp 1154 23014
spec 1225 5 3803
spec 23015 17 23016
mp 2786 23017 3803
mp 1221 23018 3803
= 695 183
imp 23020 89
all 23021
imp 23022 89
imp 201 6634
imp 23023 23024
spec 6643 208 6644
spec 23025 17 23026
spec 16475 1 16476
imp 22806 136
spec 23029 1 3803
mp 1377 23030 3803
mp 123 23028 23031
mp 188 23027 23032
imp 22806 786
spec 1319 17 3803
mp 1861 3803 3803
intro 23036
intro 23037
mp 1866 3803 23038
intro 23039
dne 23040
mp 1861 23035 23041
spec 23034 1 23042
mp 1377 23043 3803
mp 453 23033 23044
mp 2029 23019 23045
mp 1867 23046 3803
mp 89 3803 23047
intro 23048
gen 23049
mp 23011 23012 23050
intro 23051
dne 23052
intro 23053
intro 23054
intro 23055
gen 23056
mp 1386 8648 23057
intro 23058
intro 23059
mp 1390 3803 23060
imp 22969 123
all 23062
imp 23063 2787
imp 1120 23064
spec 23065 1 3803
spec 1343 1 3803
spec 1342 17 23067
= 64 17
spec 444 5 3803
subst 8090 59 17 3803 8535
mp 23069 23070 23071
intro 23072
mp 446 23068 23073
spec 8771 17 8772
mp 3400 23075 8774
mp 1861 23076 3803
mp 523 7378 23077
mp 6076 23078 7382
intro 23079
mp 1760 23074 23080
mp 206 23081 7313
intro 23082
mp 5173 7312 23083
mp 259 22541 23084
imp 6634 769
spec 204 5 3803
spec 23086 17 23087
mp 2029 23088 3803
subst 1424 51 1 10957 12497
subst 8529 59 5 23090 8534
subst 768 59 17 3803 23091
mp 1714 23089 23092
intro 23093
mp 1203 23094 22543
intro 23095
mp 10952 23085 23096
mp 1120 23066 23097
= 1362 142
imp 23099 89
all 23100
imp 23101 89
= 21912 394
imp 23103 89
all 23104
imp 23105 89
imp 23106 22970
= 1362 542
imp 23108 89
all 23109
imp 23110 89
= 1249 542
imp 23112 89
all 23113
imp 23114 89
= 5886 1243
imp 23116 89
all 23117
imp 23118 89
imp 23119 89
imp 23115 23120
imp 23121 89
imp 23122 123
imp 23111 23123
all 23124
spec 1381 127 3803
spec 23125 5 23126
spec 23107 1 23127
all 789
imp 23129 89
= 1362 378
imp 23131 89
all 23132
imp 23133 89
= 21912 751
imp 23135 89
all 23136
imp 23137 89
= 2980 5
imp 23139 89
all 23140
imp 23141 89
imp 23142 21916
imp 23138 23143
+ 10987 1
= 23145 17
imp 23146 89
all 23147
imp 23148 89
= 23145 5
imp 23150 89
all 23151
imp 23152 89
imp 123 23153
imp 23149 23154
all 23155
spec 140 369 3803
spec 23156 69 23157
spec 23144 127 23158
= 21912 761
imp 23160 89
all 23161
imp 23162 89
imp 136 23163
imp 19376 23164
= 143 394
imp 23166 89
all 23167
imp 23168 89
= 162 1586
imp 23170 89
all 23171
imp 23172 89
imp 123 23173
imp 23169 23174
all 23175
= 2518 127
imp 23177 89
all 23178
imp 23179 89
= 22131 163
imp 23181 89
all 23182
imp 23183 89
imp 123 23184
imp 23180 23185
all 23186
all 23187
spec 172 5 3803
spec 23188 17 23189
spec 23176 5 23190
spec 23165 5 23191
imp 132 89
imp 21077 393
spec 221 17 3803
spec 23194 5 23195
mp 23193 23196 3803
mp 405 23192 23197
mp 9196 23198 9198
mp 23134 23159 23199
= 378 1
imp 23201 23142
spec 125 69 3803
spec 23202 127 23203
mp 3146 23204 3803
mp 23130 23200 23205
mp 23102 23128 23206
mp 22806 23207 3803
intro 23208
gen 23209
mp 22808 23098 23210
mp 446 23211 23073
mp 89 3803 23212
intro 23213
all 23029
spec 23065 5 3803
mp 1221 23216 3803
= 21912 142
imp 23218 89
all 23219
imp 23220 89
= 23145 394
imp 23222 89
all 23223
imp 23224 89
imp 22969 665
imp 23225 23226
spec 23125 17 23126
spec 23227 1 23228
= 21912 378
imp 23230 89
all 23231
imp 23232 89
= 23145 751
imp 23234 89
all 23235
imp 23236 89
imp 23142 23153
imp 23237 23238
+ 11364 1
= 23240 17
imp 23241 89
all 23242
imp 23243 89
= 23240 5
imp 23245 89
all 23246
imp 23247 89
imp 123 23248
imp 23244 23249
all 23250
spec 140 1361 3803
spec 23251 69 23252
spec 23239 127 23253
= 23145 761
imp 23255 89
all 23256
imp 23257 89
imp 665 23258
imp 6847 23259
= 22131 1586
imp 23261 89
all 23262
imp 23263 89
imp 123 23264
imp 6861 23265
all 23266
= 22068 163
imp 23268 89
all 23269
imp 23270 89
imp 123 23271
imp 6873 23272
all 23273
all 23274
spec 172 17 3803
spec 23275 17 23276
spec 23267 17 23277
spec 23260 5 23278
mp 6843 23279 6888
mp 132 23280 3803
mp 23233 23254 23281
mp 23130 23282 23205
mp 23221 23229 23283
mp 22806 23284 3803
intro 23285
gen 23286
mp 23215 23217 23287
mp 2786 23288 3803
mp 89 3803 23289
intro 23290
mp 215 23214 23291
intro 23292
dne 23293
mp 89 3803 23294
intro 23295
gen 23296
mp 297 3803 23297
intro 23298
dne 23299
intro 23300
mp 409 23301 8673
intro 23302
mp 1120 23303 8678
intro 23304
mp 1351 23305 8686
intro 23306
mp 298 23307 8691
intro 23308
mp 1354 23309 3803
mp 89 3803 23310
intro 23311
gen 23312
mp 1356 8665 23313
intro 23314
dne 23315
intro 23316
dne 23317
intro 23318
mp 1386 3803 3803
intro 23320
intro 23321
mp 1388 3803 23322
intro 23323
dne 23324
mp 1386 23319 23325
intro 23326
mp 1388 3803 8633
intro 23328
dne 23329
mp 1120 23327 23330
intro 23331
mp 1389 23332 3803
intro 23333
mp 1391 23061 23334
intro 23335
gen 23336
mp 1395 23009 23337
intro 23338
spec 1161 5 8878
= 695 127
imp 23341 89
all 23342
imp 23343 89
spec 196 17 3803
+ 1243 1
= 23346 127
imp 23347 89
all 23348
imp 23349 89
= 592 22875
imp 23351 89
all 23352
imp 23353 89
+ 22875 1
= 23355 5
imp 23356 89
all 23357
imp 23358 89
imp 23359 5392
imp 23354 23360
spec 22954 20165 22955
spec 23361 17 23362
mp 1374 3803 3803
intro 23364
intro 23365
mp 1376 3803 23366
intro 23367
dne 23368
mp 1374 23363 23369
= 23346 1361
imp 23371 89
all 23372
imp 23373 89
= 23355 10977
imp 23375 89
all 23376
imp 23377 89
imp 21916 23359
imp 23378 23379
= 22843 17
imp 23381 89
all 23382
imp 23383 89
= 22843 5
imp 23385 89
all 23386
imp 23387 89
imp 123 23388
imp 23384 23389
all 23390
spec 140 20165 3803
spec 23391 369 23392
spec 23380 17 23393
= 23355 163
imp 23395 89
all 23396
imp 23397 89
imp 201 23398
imp 2029 23399
+ 19633 1
= 23401 761
imp 23402 89
all 23403
imp 23404 89
imp 123 23405
imp 5538 23406
all 23407
+ 19477 1
= 23409 163
imp 23410 89
all 23411
imp 23412 89
imp 123 23413
imp 1294 23414
all 23415
all 23416
spec 172 208 3803
spec 23417 5 23418
spec 23408 208 23419
spec 23400 5 23420
mp 409 23421 3803
mp 409 23422 3803
mp 23374 23394 23423
mp 1366 23424 3803
mp 23350 23370 23425
mp 23344 23345 23426
intro 23427
mp 1349 23340 23428
intro 23429
intro 23430
gen 23431
gen 23432
gen 23433
mp 1382 23339 23434
intro 23435
imp 1377 453
imp 1861 23437
spec 1316 5 3803
spec 23438 1 23439
mp 1221 23440 3803
mp 1268 23441 3803
intro 23442
gen 23443
intro 23444
gen 23445
mp 1320 23436 23446
intro 23447
spec 1312 5 3803
mp 1221 23449 3803
mp 21907 21920 23450
= 1362 369
imp 23452 89
all 23453
imp 23454 89
= 21912 1361
imp 23456 89
all 23457
imp 23458 89
imp 22891 21916
imp 23459 23460
spec 23156 11013 23157
spec 23461 5 23462
= 21912 69
imp 23464 89
all 23465
imp 23466 89
imp 136 23467
imp 132 23468
spec 23188 1 23189
spec 170 5 23470
spec 23469 1 23471
mp 123 23472 3803
mp 123 23473 3803
mp 23455 23463 23474
mp 1261 3803 3803
intro 23476
intro 23477
mp 1267 3803 23478
intro 23479
dne 23480
mp 1261 23475 23481
mp 21903 23451 23482
mp 6725 6726 23483
intro 23484
mp 215 6763 23485
intro 23486
intro 23487
gen 23488
gen 23489
mp 1317 23448 23490
intro 23491
+ 1953 1
= 23493 369
imp 23494 89
all 23495
imp 23496 89
= 7 1953
imp 23498 89
all 23499
imp 23500 89
= 184 13549
imp 23502 89
all 23503
imp 23504 89
= 21933 5
imp 23506 89
all 23507
imp 23508 89
imp 23509 201
imp 23505 23510
s 55
spec 6701 23512 6702
spec 23511 11013 23513
= 208 23512
imp 19406 201
spec 125 208 3803
spec 23516 23512 23517
= 1 1953
= 1953 1
= 1953 208
refl 23512
law 23522
subst 23521 55 1 7233 23523
subst 23520 208 8966 19423 23524
subst 23520 8966 246 19408 23525
subst 23519 23512 246 23526 23523
subst 19406 246 23512 23527 19424
mp 23515 23518 23528
mp 23501 23514 23529
= 21933 1361
imp 23531 89
all 23532
imp 23533 89
imp 22891 23509
imp 23534 23535
= 21925 17
imp 23537 89
all 23538
imp 23539 89
= 21925 5
imp 23541 89
all 23542
imp 23543 89
imp 123 23544
imp 23540 23545
all 23546
spec 140 23512 3803
spec 23547 11013 23548
spec 23536 11013 23549
= 21933 69
imp 23551 89
all 23552
imp 23553 89
imp 123 23554
imp 255 23555
imp 1221 23556
spec 21950 1 21951
spec 21949 1 23558
spec 23557 1 23559
mp 1120 23560 3803
mp 259 23561 8776
mp 107 23562 18464
mp 23497 23550 23563
= 369 1
imp 23565 22891
spec 125 11013 3803
spec 23566 11013 23567
mp 21635 23568 21638
mp 1253 23564 23569
mp 23497 23530 23570
intro 23571
gen 23572
mp 1313 23492 23573
intro 23574
= 1296 19477
imp 23576 89
all 23577
imp 23578 89
= 2328 15185
imp 23580 89
all 23581
imp 23582 89
+ 15185 1
= 23584 5
imp 23585 89
all 23586
imp 23587 89
= 2328 5
imp 23589 89
all 23590
imp 23591 89
imp 23588 23592
imp 23583 23593
= 12628 17
imp 23595 89
all 23596
imp 23597 89
= 12628 5
imp 23599 89
all 23600
imp 23601 89
imp 123 23602
imp 23598 23603
all 23604
spec 140 18812 3803
spec 23605 11319 23606
spec 23594 70 23607
+ 161 51
+ 23609 1
= 23610 19477
imp 23611 89
all 23612
imp 23613 89
= 1296 23609
imp 23615 89
all 23616
imp 23617 89
+ 2326 51
= 2328 23619
imp 23620 89
all 23621
imp 23622 89
+ 23619 1
= 23624 5
imp 23625 89
all 23626
imp 23627 89
imp 23628 23592
imp 23623 23629
+ 163 51
spec 23605 23631 23606
spec 23630 11319 23632
= 18812 23631
= 1295 1
imp 23635 23592
spec 125 18812 3803
spec 23636 23631 23637
= 1 23609
= 23609 1
spec 19667 51 19668
= 23609 8966
refl 23631
law 23643
subst 23642 163 7399 7404 23644
subst 23640 19018 18831 23641 23645
subst 23639 23631 18831 23646 23644
+ 945 51
= 1 23648
= 23648 1
+ 945 0
s 23651
= 23652 208
add0 7399
law 23654
refl 19024
law 23656
subst 23653 19023 7399 23655 23657
addS 7399 0
law 23659
subst 23650 19024 8213 23658 23660
refl 19018
law 23662
subst 23649 19018 8213 23661 23663
= 1295 208
refl 18812
law 23666
subst 23665 163 7399 7404 23667
subst 23635 8213 19018 23664 23668
subst 23635 19018 18831 23641 23669
subst 23635 18831 23631 23647 23670
mp 23634 23638 23671
mp 23618 23633 23672
+ 161 17
+ 23674 1
= 23675 19477
imp 23676 89
all 23677
imp 23678 89
= 23610 23674
imp 23680 89
all 23681
imp 23682 89
+ 2326 127
= 23624 23684
imp 23685 89
all 23686
imp 23687 89
+ 23684 1
= 23689 5
imp 23690 89
all 23691
imp 23692 89
imp 23693 23628
imp 23688 23694
+ 3007 51
+ 23696 1
= 23697 17
imp 23698 89
all 23699
imp 23700 89
= 23697 5
imp 23702 89
all 23703
imp 23704 89
imp 123 23705
imp 23701 23706
all 23707
+ 163 5
spec 140 23631 3803
spec 23708 23709 23710
spec 23695 11319 23711
= 162 161
imp 23713 89
all 23714
imp 23715 89
= 22042 2326
imp 23717 89
all 23718
imp 23719 89
+ 2326 5
= 23624 23721
imp 23722 89
all 23723
imp 23724 89
imp 259 23725
imp 23720 23726
+ 3007 1
= 23728 3007
imp 23729 89
all 23730
imp 23731 89
+ 3007 17
+ 23733 1
+ 3007 5
= 23734 23735
imp 23736 89
all 23737
imp 23738 89
imp 123 23739
imp 23732 23740
all 23741
+ 3012 1
= 23743 127
imp 23744 89
all 23745
imp 23746 89
+ 3012 17
+ 23748 1
= 23749 150
imp 23750 89
all 23751
imp 23752 89
imp 123 23753
imp 23747 23754
all 23755
all 23756
spec 159 163 3803
spec 23757 163 23758
spec 23742 51 23759
spec 23727 5 23760
spec 107 163 3803
mp 23716 23761 23762
mp 255 23763 3803
mp 23683 23712 23764
= 23709 11319
= 23674 1
imp 23767 23693
spec 125 23709 3803
spec 23768 11319 23769
= 1 19477
subst 23771 11319 19799 19949 19947
+ 7399 5
spec 19667 5 19668
= 23674 42
refl 23709
law 23776
subst 23775 163 7399 7404 23777
subst 23767 23773 19799 23774 23778
subst 23767 19799 11319 23772 23779
mp 23766 23770 23780
mp 23679 23765 23781
mp 23614 23673 23782
mp 23579 23608 23783
= 5865 142
imp 23785 89
all 23786
imp 23787 89
= 23584 761
imp 23789 89
all 23790
imp 23791 89
imp 136 23792
imp 23788 23793
= 5886 394
imp 23795 89
all 23796
imp 23797 89
= 22933 1586
imp 23799 89
all 23800
imp 23801 89
imp 123 23802
imp 23798 23803
all 23804
= 7819 127
imp 23806 89
all 23807
imp 23808 89
* 2470 17
+ 23810 1
= 23811 163
imp 23812 89
all 23813
imp 23814 89
imp 123 23815
imp 23809 23816
all 23817
all 23818
spec 172 313 3803
spec 23819 17 23820
spec 23805 5 23821
spec 23794 1 23822
mp 1294 23823 3803
mp 123 23824 3803
mp 23413 23784 23825
intro 23826
intro 23827
intro 23828
gen 23829
gen 23830
gen 23831
gen 23832
mp 1307 23575 23833
intro 23834
imp 769 1212
imp 3285 23836
imp 1154 23837
spec 1216 5 3803
spec 23838 1 23839
mp 944 23840 3803
= 51 5
spec 10953 5 10954
mp 1221 23843 3803
subst 1399 5 51 3803 6502
mp 23842 23844 23845
intro 23846
mp 1202 23841 23847
spec 23086 1 23087
mp 201 23849 3803
mp 202 23848 23850
intro 23851
intro 23852
intro 23853
gen 23854
gen 23855
mp 1226 23835 23856
intro 23857
mp 1208 3803 3803
intro 23859
intro 23860
mp 1210 3803 23861
intro 23862
dne 23863
spec 1207 5 23864
mp 944 23865 3803
mp 1202 23866 3803
mp 119 3803 23867
intro 23868
intro 23869
intro 23870
intro 23871
gen 23872
gen 23873
mp 1217 23858 23874
intro 23875
= 1249 183
imp 23877 89
all 23878
imp 23879 89
= 14351 1243
imp 23881 89
all 23882
imp 23883 89
imp 23884 89
imp 23880 23885
imp 23886 89
imp 23887 89
all 23888
imp 23889 89
imp 1289 23890
all 23891
= 1249 0
imp 23893 89
all 23894
imp 23895 89
= 246 1243
imp 23897 89
all 23898
imp 23899 89
imp 23900 89
imp 23896 23901
imp 23902 89
imp 23903 89
all 23904
imp 23905 89
ind 1289
spec 23904 0 3803
mp 1240 23908 3803
intro 23909
mp 23906 23907 23910
= 1249 591
imp 23912 89
all 23913
imp 23914 89
+ 2089 1
= 23916 1243
imp 23917 89
all 23918
imp 23919 89
imp 23920 89
imp 23915 23921
imp 23922 89
imp 23923 89
all 23924
imp 23925 89
imp 1377 23926
spec 1285 5 3803
spec 23927 1 23928
mp 1268 23929 3803
mp 1283 3803 23930
intro 23931
gen 23932
mp 1288 3803 23933
intro 23934
dne 23935
intro 23936
gen 23937
mp 23892 23911 23938
mp 1290 23876 23939
intro 23940
= 23346 183
imp 23942 89
all 23943
imp 23944 89
* 14575 14575
= 14351 23946
imp 23947 89
all 23948
imp 23949 89
imp 23950 89
imp 23945 23951
imp 23952 89
spec 1281 208 3803
* 1974 1974
= 7 23955
imp 23956 89
all 23957
imp 23958 89
imp 23959 89
imp 23359 23960
imp 23961 89
= 8 22875
imp 23963 89
all 23964
imp 23965 89
imp 23966 20535
imp 23359 23967
spec 229 20165 3803
spec 23968 6 23969
= 1273 5
imp 23971 89
all 23972
imp 23973 89
imp 23974 89
imp 23975 21006
spec 1162 6 3803
spec 23976 20165 23977
mp 23885 23978 3803
mp 23945 23970 23979
mp 1265 3803 3803
intro 23981
intro 23982
mp 1267 3803 23983
intro 23984
dne 23985
mp 1265 23980 23986
spec 1256 208 3803
subst 23962 20165 6 23987 23988
mp 23953 23954 23989
intro 23990
mp 1283 3803 23991
intro 23992
spec 1281 1 3803
imp 136 22891
imp 1366 23995
= 21912 17
imp 23997 89
all 23998
imp 23999 89
imp 123 21916
imp 24000 24001
all 24002
spec 140 11013 3803
spec 24003 5 24004
spec 23996 6 24005
mp 1261 24006 23481
mp 6780 24007 6793
mp 23880 3803 24008
mp 23884 24009 3803
intro 24010
mp 23887 23994 24011
intro 24012
mp 1283 3803 24013
intro 24014
mp 23885 23993 24015
intro 24016
dne 24017
intro 24018
gen 24019
gen 24020
mp 1286 23941 24021
intro 24022
spec 107 11013 3803
mp 1253 3803 24024
spec 1247 1 3803
mp 1247 24025 24026
intro 24027
gen 24028
mp 1257 24023 24029
intro 24030
s 11013
+ 24032 3417
= 24033 20165
spec 1245 3417 3803
+ 1241 4308
= 24036 1
= 1 1243
subst 24038 20165 20351 20597 20594
+ 20786 3417
+ 51 369
+ 24041 4308
= 24042 1
+ 11013 3417
+ 51 24044
+ 369 4308
+ 51 24046
= 24047 246
= 24046 1
+ 11013 1
+ 1 24050
+ 369 5
+ 5 24052
= 24053 8
spec 20794 1 20795
refl 24051
law 24056
subst 24054 24050 20349 24055 24057
spec 20382 1 20383
subst 24049 24051 20350 24058 24059
refl 24045
law 24061
subst 24048 24044 20350 24060 24062
+ 24041 1
= 24064 20218
spec 8942 11013 8943
spec 24065 3417 24066
subst 24043 24045 20351 24063 24067
+ 1 4308
= 24036 24069
= 1241 1
= 1 20791
= 20791 1
+ 11013 0
s 24074
+ 369 0
s 24076
= 24077 208
add0 11013
law 24079
refl 24075
law 24081
subst 24078 24074 11013 24080 24082
addS 11013 0
law 24084
subst 24073 24075 24032 24083 24085
refl 20789
law 24087
subst 24072 20789 24032 24086 24088
subst 24071 20789 20786 20796 24089
refl 24033
law 24091
subst 24070 24032 20786 24090 24092
subst 24037 24040 20351 24068 24093
subst 24037 20351 20165 24039 24094
mp 24034 24035 24095
intro 24096
gen 24097
mp 1248 24031 24098
intro 24099
+ 1227 0
= 24101 0
spec 1230 0 3803
= 24101 1
= 24101 5110
mul0 0
law 24106
refl 24101
law 24108
subst 24105 1227 0 24107 24109
subst 24104 5819 0 5821 24110
mp 24102 24103 24111
intro 24112
mp 1232 3803 24113
= 3896 1233
spec 1235 0 3803
= 3896 1
subst 24117 51 1233 21243 3898
mp 24115 24116 24118
intro 24119
mp 1237 24114 24120
intro 24121
mp 1240 24100 24122
intro 24123
spec 1332 1 3803
mp 1120 24125 3803
mp 1212 24126 3803
imp 453 89
imp 1120 24128
imp 24129 89
imp 24130 89
imp 446 24131
imp 24132 89
imp 24133 89
all 24134
imp 24135 89
spec 24134 1 3803
spec 1342 5 23067
mp 298 24138 3803
mp 1340 24139 11157
mp 206 24140 7313
intro 24141
mp 5173 7312 24142
mp 259 22541 24143
mp 10952 24144 22545
mp 1120 3803 24145
spec 224 5 18699
mp 219 24147 11158
mp 1321 24148 3803
mp 409 24146 24149
intro 24150
mp 1351 8616 24151
intro 24152
mp 1354 24137 24153
intro 24154
intro 24155
mp 1321 3803 3803
intro 24157
intro 24158
mp 1323 3803 24159
intro 24160
dne 24161
mp 1321 24156 24162
intro 24163
mp 1204 3803 3803
intro 24165
intro 24166
mp 1323 3803 24167
intro 24168
dne 24169
mp 1204 24164 24170
intro 24171
mp 1324 3803 3803
intro 24173
intro 24174
mp 1326 3803 24175
intro 24176
dne 24177
mp 1324 24172 24178
intro 24179
mp 1326 3803 8618
intro 24181
dne 24182
mp 298 24180 24183
intro 24184
mp 1327 24185 3803
mp 24136 3803 24186
intro 24187
gen 24188
mp 1329 24127 24189
intro 24190
dne 24191
intro 24192
intro 24193
gen 24194
mp 1360 24124 24195
intro 24196
mp 206 3803 22500
intro 24198
intro 24199
intro 24200
gen 24201
gen 24202
mp 1344 24197 24203
intro 24204
imp 3032 89
imp 1204 24206
imp 24207 89
imp 24208 89
imp 446 24209
imp 24210 89
imp 24211 89
all 24212
imp 24213 89
spec 24212 1 3803
mp 1321 24165 3803
intro 24216
mp 1324 8616 24217
intro 24218
mp 1327 24215 24219
intro 24220
mp 24214 3803 24221
intro 24222
dne 24223
intro 24224
intro 24225
gen 24226
mp 1208 8588 24227
intro 24228
mp 1211 3803 24229
intro 24230
dne 24231
intro 24232
intro 24233
gen 24234
mp 1333 24205 24235
intro 24236
= 592 10977
imp 24238 89
all 24239
imp 24240 89
imp 21916 5392
imp 24241 24242
spec 22954 369 22955
spec 24243 17 24244
mp 8734 24245 3803
spec 23461 17 23462
spec 3165 1 3803
mp 1211 24248 3803
mp 1120 8589 24249
mp 409 24250 3803
spec 21632 17 21633
mp 21626 24252 21640
mp 3170 24253 3803
mp 446 24251 24254
intro 24255
mp 1349 23340 24256
mp 123 23472 24257
mp 123 24258 24257
mp 23455 24247 24259
imp 207 22891
imp 21555 24261
spec 1347 11013 3803
spec 24262 17 24263
mp 3170 24264 3803
mp 1760 24265 3803
mp 1370 24260 24266
mp 1366 24246 24267
mp 23344 23345 24268
intro 24269
intro 24270
gen 24271
intro 24272
intro 24273
intro 24274
gen 24275
gen 24276
mp 3178 24237 24277
intro 24278
intro 8647
gen 24280
mp 3166 24279 24281
intro 24282
imp 446 1399
imp 1399 446
imp 24285 89
imp 24284 24286
spec 1884 17 21976
mp 1211 24288 3803
mp 1867 24289 3803
mp 24284 3803 3803
intro 24291
intro 24292
mp 24287 24290 24293
intro 24294
dne 24295
mp 446 24296 3803
mp 1399 3803 24297
intro 24298
mp 1170 21721 24299
mp 1848 3803 24300
mp 1848 24301 24300
intro 24302
mp 21682 21708 24303
mp 21659 21679 24304
mp 21653 24305 21748
intro 24306
dne 24307
subst 21459 69 127 3803 21461
subst 5880 69 1069 19071 24309
subst 21555 127 1069 24310 3803
mp 21649 24308 24311
mp 3155 3803 24312
intro 24313
subst 22373 1 17 3803 3803
spec 1643 1 3803
= 142 208
imp 24317 89
all 24318
spec 213 127 3803
spec 5174 127 5175
spec 8771 127 8772
mp 3400 24322 8774
mp 2598 3803 3803
intro 24324
intro 24325
mp 3052 3803 24326
intro 24327
dne 24328
mp 2598 24323 24329
mp 389 24321 24330
mp 6024 24331 22185
intro 24332
mp 2560 24320 24333
= 761 127
* 761 208
= 24336 7386
* 3030 208
= 24338 7389
= 3030 142
imp 24339 24340
* 5891 208
= 24342 236
= 5891 5
imp 24343 24344
all 24345
spec 244 761 3803
spec 24346 127 24347
spec 24341 1 24348
* 3030 1
= 24350 1620
* 3030 394
= 24352 1
* 10987 5
* 11364 17
= 24355 1
spec 17432 127 17433
= 1 21424
refl 751
law 24359
subst 24358 751 394 3803 24360
subst 8405 751 7397 24357 24361
subst 24356 394 7397 24362 3803
* 5 10987
= 1 24355
* 142 12708
* 394 1787
= 24367 1
* 12708 142
* 17 1588
= 18282 24370
spec 11054 142 11055
spec 24371 142 24372
* 761 142
= 24352 4429
spec 17432 5 17433
refl 24374
law 24377
subst 24375 761 12708 24376 24378
= 1 24352
* 394 70
= 24350 24381
spec 17442 5 17443
spec 24382 142 24383
subst 24380 24374 24366 24384 24378
subst 24368 24374 24369 24379 24385
subst 24368 24369 24364 24373 24386
* 142 761
* 394 3030
= 24389 1588
refl 24388
law 24391
subst 24390 761 12708 24376 24392
* 11364 1
* 394 1588
= 24394 24395
spec 17442 142 17443
spec 24396 5 24397
subst 24356 24388 24366 24393 24398
subst 24356 24366 24364 24387 24399
refl 24354
law 24401
subst 24365 24354 24364 24400 24402
subst 24353 24369 24364 24373 24379
subst 24353 24364 24354 24403 24404
subst 24353 24354 7397 24363 24405
subst 24351 142 208 3803 24406
mp 24337 24349 24407
mp 24335 3803 24408
intro 24409
gen 24410
mp 24319 24334 24411
intro 24412
dne 24413
mp 269 24316 24414
intro 24415
mp 1645 3803 24416
mp 89 3803 24417
intro 24418
gen 24419
mp 10981 24315 24420
intro 24421
dne 24422
intro 24423
dne 24424
mp 3155 3803 24425
intro 24426
mp 3032 24314 24427
intro 24428
dne 24429
intro 24430
intro 24431
intro 24432
intro 24433
intro 24434
gen 24435
gen 24436
gen 24437
gen 24438
mp 3164 24283 24439
intro 24440
mp 1221 23843 21996
mp 23842 24442 23845
intro 24443
mp 1202 23866 24444
intro 24445
mp 1879 3803 24446
subst 1154 5 1 3803 8725
intro 24448
mp 1808 24447 24449
intro 24450
intro 24451
intro 24452
gen 24453
gen 24454
mp 1886 24441 24455
intro 24456
spec 1812 5 3803
mp 1427 24458 8725
mp 944 24459 3803
mp 1201 24444 24460
intro 24461
intro 24462
mp 2936 3803 24463
mp 1864 3803 3803
intro 24465
intro 24466
mp 1866 3803 24467
intro 24468
dne 24469
spec 1863 1 24470
mp 446 24471 3803
mp 1204 24472 3803
subst 446 1 17 24473 3803
mp 272 3803 24474
intro 24475
dne 24476
intro 24477
intro 24478
gen 24479
intro 24480
mp 2937 24464 24481
intro 24482
intro 24483
gen 24484
gen 24485
mp 2943 24457 24486
intro 24487
= 1620 751
imp 24489 89
all 24490
imp 24491 89
= 59 21424
imp 24493 89
all 24494
imp 24495 89
imp 24496 1811
all 24497
imp 24498 3058
imp 24492 24499
imp 1777 1811
all 24501
imp 1813 24502
imp 2564 24503
all 24504
spec 3127 17 3803
spec 24505 69 24506
spec 24500 1 24507
mp 21551 24508 21572
mp 3134 24509 3803
mp 3123 3803 24510
= 268 751
imp 24512 89
all 24513
imp 24514 89
imp 24498 3123
imp 24515 24516
imp 1813 3058
imp 8539 24518
all 24519
spec 3127 5 3803
spec 24520 69 24521
spec 24517 1 24522
mp 21582 24523 21596
mp 3134 24524 3803
mp 1813 24511 24525
intro 24526
intro 24527
mp 3138 3803 24528
imp 3132 446
imp 446 3132
imp 24531 89
imp 24530 24532
imp 1777 1203
imp 298 24534
all 24535
imp 24496 527
imp 527 24496
imp 24538 89
imp 24537 24539
imp 24540 89
imp 24536 24541
imp 2968 1203
imp 298 24543
all 24544
= 59 4412
imp 24546 89
all 24547
imp 24548 89
imp 24549 298
imp 298 24549
imp 24551 89
imp 24550 24552
imp 24553 89
imp 24545 24554
all 24555
spec 1856 127 3803
spec 24556 17 24557
spec 24542 1 24558
imp 446 8485
all 24560
imp 3123 1813
imp 2786 24562
spec 3127 1 3803
spec 3126 5 24564
spec 24563 127 24565
mp 298 24566 3803
imp 24502 24536
spec 2933 127 3803
spec 24568 5 24569
mp 3056 24570 3803
mp 24561 24567 24571
mp 8487 24559 24572
mp 24530 3803 3803
intro 24574
intro 24575
mp 24533 24573 24576
intro 24577
dne 24578
mp 3132 24579 3803
mp 446 21879 24580
mp 298 24581 3803
intro 24582
intro 24583
gen 24584
intro 24585
mp 3136 3803 21865
intro 24587
dne 24588
mp 1813 24586 24589
intro 24590
mp 3123 3803 3803
intro 24592
intro 24593
mp 3136 3803 24594
intro 24595
dne 24596
mp 3123 24591 24597
intro 24598
mp 3137 24599 3803
intro 24600
mp 3139 24529 24601
intro 24602
gen 24603
gen 24604
gen 24605
mp 3145 24488 24606
intro 24607
gen 21883
intro 24609
gen 24610
gen 24611
mp 2934 24608 24612
intro 24613
imp 1799 298
imp 298 1799
imp 24616 89
imp 24615 24617
spec 21669 1 21678
mp 1848 24619 3803
mp 24615 3803 3803
intro 24621
intro 24622
mp 24618 24620 24623
intro 24624
dne 24625
subst 944 69 1069 19071 3803
mp 1799 24626 24627
intro 24628
mp 1849 3803 24629
spec 21126 17 21128
mp 298 24631 3803
subst 944 1069 69 21594 24632
intro 24633
mp 1850 24630 24634
intro 24635
intro 24636
gen 24637
gen 24638
gen 24639
mp 1857 24614 24640
intro 24641
= 70 394
imp 24643 89
all 24644
imp 24645 89
imp 2461 944
imp 24646 24647
spec 1157 127 8594
spec 24648 17 24649
mp 527 24650 3803
mp 1645 24651 3803
mp 446 21879 24652
mp 298 24653 3803
intro 24654
intro 24655
gen 24656
intro 24657
intro 24658
gen 24659
gen 24660
gen 24661
mp 3128 24642 24662
intro 24663
= 59 163
imp 24665 89
all 24666
imp 24667 89
imp 446 1471
imp 298 24669
all 24670
imp 24671 89
imp 1817 24672
imp 24673 89
imp 24674 89
imp 97 24675
imp 24676 89
= 55 127
imp 24678 89
all 24679
imp 24680 89
imp 527 1471
imp 446 24682
all 24683
imp 24684 89
imp 24681 24685
imp 24686 89
imp 24687 89
imp 1817 24688
imp 24689 89
* 142 51
= 59 24691
imp 24692 89
all 24693
imp 24694 89
imp 3132 24695
imp 8491 24696
imp 24690 24697
= 55 142
imp 24699 89
all 24700
imp 24701 89
imp 398 1471
imp 527 24703
all 24704
imp 24705 89
imp 24702 24706
imp 24707 89
imp 24708 89
imp 24681 24709
imp 24710 89
= 59 16968
imp 24712 89
all 24713
imp 24714 89
imp 1795 24715
imp 1799 24716
imp 24711 24717
all 24718
imp 1777 527
imp 398 24720
all 24721
imp 24722 89
imp 1769 24723
imp 24724 89
imp 24725 89
imp 1773 24726
imp 24727 89
imp 1791 1799
imp 1795 24729
imp 24728 24730
all 24731
all 24732
spec 1806 1 3803
spec 1805 5 24734
spec 24733 51 24735
spec 24719 17 24736
spec 24698 1 24737
spec 1828 1 3803
spec 1827 5 24739
mp 1832 24740 3803
mp 24677 24738 24741
= 2552 70
spec 24666 17 3803
subst 21465 70 2552 18929 21467
mp 24743 24744 24745
intro 24746
mp 24668 24742 24747
mp 1836 24748 3803
subst 944 16968 17 17751 24749
intro 24750
mp 1837 3803 24751
imp 2806 21612
spec 278 17 21127
spec 24753 5 24754
mp 446 24755 3803
intro 24756
mp 1838 24752 24757
intro 24758
intro 24759
gen 24760
gen 24761
gen 24762
mp 1845 24664 24763
intro 24764
= 1620 378
imp 24766 89
all 24767
imp 24768 89
* 127 64
= 24770 69
spec 24767 64 3803
* 142 1069
= 24773 1
* 268 5
* 761 17
= 24776 2552
refl 24775
law 24778
subst 24777 268 17 3803 24779
= 1 24776
spec 12722 5 12728
subst 24781 24775 24770 24782 24779
subst 24774 24775 69 24780 24783
mp 24771 24772 24784
intro 24785
mp 24769 3803 24786
intro 24787
gen 24788
mp 271 3803 24789
intro 24790
dne 24791
intro 24792
gen 24793
gen 24794
gen 24795
mp 280 24765 24796
intro 24797
spec 97 5 3803
mp 1817 3803 24799
mp 97 3803 22461
spec 1809 1 3803
spec 1808 51 24802
mp 1203 24803 21881
intro 24804
intro 24805
gen 24806
mp 1820 24801 24807
intro 24808
mp 1823 24800 24809
intro 24810
intro 24811
gen 24812
gen 24813
mp 1829 24798 24814
intro 24815
gen 24449
gen 24817
mp 1810 24816 24818
intro 24819
= 59 11545
imp 24821 89
all 24822
imp 24823 89
= 59 2086
imp 24825 89
all 24826
imp 24827 89
* 142 549
= 59 24829
imp 24830 89
all 24831
imp 24832 89
= 59 14088
imp 24834 89
all 24835
imp 24836 89
imp 24837 298
imp 24833 24838
all 24839
imp 24840 89
imp 24828 24841
imp 24842 89
imp 24843 89
imp 24824 24844
imp 24845 89
imp 24846 89
all 24847
* 394 720
= 59 24849
imp 24850 89
all 24851
imp 24852 89
imp 24853 1538
all 24854
imp 24855 89
imp 298 24856
imp 24857 89
imp 24858 89
imp 24833 24859
imp 24860 89
imp 24861 89
all 24862
imp 24863 89
spec 1749 12708 3803
spec 24864 7399 24865
= 70 7397
imp 24867 89
all 24868
imp 24869 89
= 268 2086
imp 24871 89
all 24872
imp 24873 89
= 268 11545
imp 24875 89
all 24876
imp 24877 89
mp 24843 3803 3803
intro 24879
intro 24880
mp 24845 3803 24881
intro 24882
dne 24883
mp 24840 3803 3803
intro 24885
intro 24886
mp 24842 24884 24887
intro 24888
dne 24889
spec 24839 17 24890
= 1787 1787
spec 24876 394 3803
refl 1787
law 24894
mp 24892 24893 24895
intro 24896
mp 24878 24891 24897
= 945 945
spec 24872 142 3803
refl 945
law 24901
mp 24899 24900 24902
intro 24903
mp 24874 24898 24904
= 268 16811
imp 24906 89
all 24907
imp 24908 89
= 70 16811
imp 24910 89
all 24911
imp 24912 89
imp 1154 2602
imp 1645 24914
imp 944 2461
imp 2564 24916
all 24917
spec 1158 17 3803
spec 24918 5 24919
spec 24915 7397 24920
= 268 14088
imp 24922 89
all 24923
imp 24924 89
= 268 24829
imp 24926 89
all 24927
imp 24928 89
= 59 14115
imp 24930 89
all 24931
imp 24932 89
imp 24933 446
imp 24853 24934
= 70 14088
imp 24936 89
all 24937
imp 24938 89
all 24935
imp 24940 89
imp 24939 24941
= 70 24829
imp 24943 89
all 24944
imp 24945 89
imp 24942 89
imp 24947 89
imp 24946 24948
mp 24947 3803 3803
intro 24950
intro 24951
mp 24949 3803 24952
intro 24953
dne 24954
mp 24940 3803 3803
intro 24956
intro 24957
mp 24942 24955 24958
intro 24959
dne 24960
spec 24935 17 24961
mp 24929 24962 3803
mp 24925 24963 3803
mp 272 24921 24964
= 59 16828
imp 24966 89
all 24967
imp 24968 89
= 24350 1586
imp 24970 89
all 24971
imp 24972 89
imp 944 24973
* 4412 1
= 24975 3549
imp 24976 89
all 24977
imp 24978 89
imp 944 24979
all 24980
spec 1758 127 3803
spec 24981 1 24982
spec 24974 142 24983
imp 2968 1777
imp 7966 24985
= 1588 542
imp 24987 89
all 24988
imp 24989 89
all 24986
imp 24991 89
imp 24990 24992
= 1588 549
imp 24994 89
all 24995
imp 24996 89
imp 24993 89
imp 24998 89
imp 24997 24999
mp 24998 3803 3803
intro 25001
intro 25002
mp 25000 3803 25003
intro 25004
dne 25005
mp 24991 3803 3803
intro 25007
intro 25008
mp 24993 25006 25009
intro 25010
dne 25011
spec 24986 1 25012
= 12720 24829
imp 25014 89
all 25015
imp 25016 89
imp 24973 944
imp 2718 25018
imp 5609 89
imp 24979 944
imp 25020 25021
all 25022
spec 1764 127 3803
spec 25023 1 25024
spec 25019 542 25025
mp 2560 25026 3803
subst 22160 268 5 3803 12307
mp 24946 3803 3803
intro 25029
intro 25030
mp 24949 3803 25031
intro 25032
dne 25033
subst 24853 5 268 25028 25034
mp 25017 25027 25035
mp 2968 25013 25036
= 12720 14088
imp 25038 89
all 25039
imp 25040 89
spec 25019 394 25025
mp 2560 25042 3803
mp 24939 3803 3803
intro 25044
intro 25045
mp 24942 24955 25046
intro 25047
dne 25048
subst 24933 5 268 25028 25049
mp 25041 25043 25050
mp 1777 25037 25051
mp 398 24984 25052
subst 24969 268 5 3803 25053
mp 24913 24965 25054
mp 24909 3803 25055
intro 25056
gen 25057
mp 1153 24905 25058
intro 25059
dne 25060
mp 24870 3803 25061
intro 25062
gen 25063
mp 24848 24866 25064
intro 25065
dne 25066
mp 1799 3803 25067
intro 25068
= 1 929
= 2246 0
spec 49 17 3803
subst 25071 0 5 11155 25072
subst 25070 1069 0 25073 10677
spec 102 1 3803
subst 944 0 1069 25074 25075
mp 1799 3803 25076
intro 25077
mp 1340 25069 25078
intro 25079
dne 25080
intro 25081
intro 25082
intro 25083
gen 25084
gen 25085
gen 25086
gen 25087
gen 25088
mp 1807 24820 25089
intro 25090
spec 270 1 3803
mp 2560 24320 3803
* 163 208
= 25094 235
* 161 208
= 25096 7386
= 161 127
imp 25097 25098
* 2326 208
= 25100 236
= 2326 5
imp 25101 25102
all 25103
spec 244 163 3803
spec 25104 17 25105
spec 25099 1 25106
= 19698 268
* 161 394
= 25109 1
* 751 5
* 21424 17
= 25112 1
spec 17432 17 17433
subst 25113 161 945 25114 3803
= 1 25112
* 16811 17
= 25117 1
* 127 12708
* 142 1787
= 25120 1
* 7399 142
spec 19688 142 19689
* 163 142
= 25109 4429
refl 25124
law 25126
subst 25125 163 7399 7404 25127
= 1 25109
spec 19700 142 19701
subst 25129 25124 25119 25130 25127
subst 25121 25124 25122 25128 25131
subst 25121 25122 17572 25123 25132
* 127 761
* 142 3030
= 25135 1620
refl 25134
law 25137
subst 25136 761 12708 24376 25138
= 17407 17449
spec 12726 142 12727
spec 25140 5 25141
subst 25118 25134 25119 25139 25142
subst 25118 25119 17572 25133 25143
= 25112 2552
refl 25111
law 25146
subst 25145 751 7397 24357 25147
subst 25113 18962 17572 25144 25148
subst 25116 25111 17572 25149 25147
subst 25110 25122 17572 25123 25128
subst 25110 17572 25111 25150 25151
subst 25110 25111 945 25115 25152
subst 25108 142 208 3803 25153
mp 25095 25107 25154
mp 22016 3803 25155
intro 25156
gen 25157
mp 24319 25093 25158
intro 25159
dne 25160
mp 839 25092 25161
intro 25162
mp 272 3803 25163
intro 25164
gen 25165
mp 1754 3803 25166
intro 25167
dne 25168
intro 25169
intro 25170
gen 25171
gen 25172
gen 25173
mp 1765 25091 25174
intro 25175
= 18246 161
imp 25177 89
all 25178
imp 25179 89
spec 25178 1 3803
= 25111 1
* 142 163
= 25183 1620
refl 19208
law 25185
subst 25184 70 5 3803 25186
= 1 25183
= 25183 1
* 127 2552
* 142 7399
= 25191 1
* 1 378
* 5 751
= 25194 59
refl 25193
law 25196
subst 25195 378 929 7407 25197
* 2246 17
spec 12711 17 12712
* 268 17
* 761 127
= 25202 2246
refl 25201
law 25204
subst 25203 268 2246 12715 25205
= 1 25202
spec 12722 17 12728
subst 25207 25201 25190 25208 25205
subst 25192 25201 25199 25206 25209
subst 25192 25199 25193 25200 25210
subst 25192 25193 17551 25198 25211
subst 25184 70 2552 18929 25186
subst 25189 25190 17551 25212 25213
subst 25188 19208 17551 25214 25186
= 18962 1
* 17 2246
= 25119 1
* 2552 127
spec 18921 127 18922
* 70 127
= 25124 7401
refl 25221
law 25223
subst 25222 70 2552 18929 25224
= 1 25124
spec 11053 127 18934
subst 25226 25221 25217 25227 25224
subst 25218 25221 25219 25225 25228
subst 25218 25219 17551 25220 25229
= 25134 268
refl 18942
law 25232
subst 25231 268 2246 12715 25233
spec 17790 1 17793
subst 25216 18942 25217 25234 25235
subst 25216 25217 17551 25230 25236
= 25111 64
refl 1751
law 25239
subst 25238 378 929 7407 25240
subst 25182 17875 17551 25237 25241
subst 25182 17551 19208 25215 25242
subst 25182 19208 163 25187 25243
mp 1752 25181 25244
intro 25245
mp 25180 3803 25246
intro 25247
gen 25248
mp 943 3803 25249
intro 25250
dne 25251
intro 25252
gen 25253
gen 25254
gen 25255
mp 1759 25176 25256
intro 25257
imp 398 1538
all 25259
imp 25260 89
imp 298 25261
imp 25262 89
imp 25263 89
imp 527 25264
imp 25265 89
imp 25266 89
all 25267
imp 25268 89
imp 6843 25269
imp 16485 1744
all 25271
spec 1747 5 3803
spec 25272 5 25273
spec 25270 1 25274
mp 9196 25275 9198
gen 25276
gen 25277
mp 1750 25258 25278
intro 25279
= 25 313
imp 25281 89
all 25282
imp 25283 89
imp 25284 1744
all 25285
all 25286
imp 1747 25287
all 25288
= 25 0
imp 25290 89
all 25291
imp 25292 89
imp 25293 1744
all 25294
all 25295
ind 1747
imp 446 1482
all 25298
imp 25299 89
imp 92 25300
imp 25301 89
imp 25302 89
imp 298 25303
imp 25304 89
spec 1742 1 3803
imp 446 446
imp 298 25307
all 25308
imp 25309 89
imp 1427 25310
imp 25311 89
imp 25312 89
imp 944 25313
imp 25314 89
spec 1480 5 3803
mp 25293 25316 3803
subst 1399 5 0 25317 6502
spec 1490 1 3803
subst 25315 0 5 25318 25319
mp 25305 25306 25320
intro 25321
intro 25322
gen 25323
gen 25324
mp 25296 25297 25325
imp 780 1205
= 1503 17
imp 25328 89
all 25329
imp 25330 89
imp 25331 89
imp 453 25332
imp 25333 89
imp 523 25334
imp 25335 89
imp 25327 25336
imp 25337 89
imp 25338 89
all 25339
spec 1535 5 4910
imp 1735 89
all 25342
imp 25343 89
imp 1671 89
all 25345
imp 15731 1744
imp 15834 1744
all 25348
spec 25349 1 3803
spec 25347 17 25350
spec 281 127 7292
= 128 591
imp 25353 89
all 25354
imp 25355 89
spec 6697 313 6703
mp 25335 3803 3803
intro 25358
intro 25359
mp 25337 3803 25360
intro 25361
dne 25362
mp 523 25363 6083
mp 453 3803 3803
intro 25365
intro 25366
mp 25333 25364 25367
intro 25368
dne 25369
mp 453 25357 25370
mp 25356 25371 3803
mp 7744 25352 25372
mp 393 25351 25373
imp 1777 1655
all 25375
imp 25376 89
imp 527 25377
imp 25378 89
imp 25379 89
imp 398 25380
imp 25381 89
imp 25382 89
all 25383
imp 25384 89
spec 25383 1 3803
= 17 127
imp 2675 25387
+ 1588 127
= 25389 142
imp 25390 89
all 25391
imp 25392 89
imp 25393 89
imp 750 25394
imp 25395 89
imp 3523 25396
imp 25397 89
imp 25388 25398
imp 25399 89
imp 1777 298
imp 527 25401
all 25402
imp 25403 89
imp 398 25404
imp 25405 89
imp 25406 89
imp 446 25407
imp 25408 89
imp 25409 25382
imp 25400 25410
imp 5609 3845
= 5616 394
imp 25413 89
all 25414
imp 25415 89
imp 25416 89
imp 713 25417
imp 25418 89
imp 5615 25419
imp 25420 89
imp 25412 25421
imp 25422 89
imp 2968 298
imp 446 25424
all 25425
imp 25426 89
imp 1777 25427
imp 25428 89
imp 25429 89
imp 298 25430
imp 25431 89
imp 2968 25401
all 25433
imp 25434 89
imp 398 25435
imp 25436 89
imp 25437 89
imp 1777 25438
imp 25439 89
imp 25432 25440
imp 25423 25441
all 25442
imp 5663 1714
= 5669 127
imp 25445 89
all 25446
imp 25447 89
imp 25448 89
imp 2199 25449
imp 25450 89
imp 5668 25451
imp 25452 89
imp 25444 25453
imp 25454 89
imp 7966 298
imp 446 25456
all 25457
imp 25458 89
imp 2968 25459
imp 25460 89
imp 25461 89
imp 298 25462
imp 25463 89
imp 7966 1547
all 25465
imp 25466 89
imp 446 25467
imp 25468 89
imp 25469 89
imp 2968 25470
imp 25471 89
imp 25464 25472
imp 25455 25473
all 25474
all 25475
spec 1740 127 3803
spec 25476 17 25477
spec 25443 5 25478
spec 25411 1 25479
mp 1727 25480 3803
mp 1671 25481 3803
mp 1735 25386 25482
intro 25483
mp 25385 3803 25484
intro 25485
gen 25486
mp 25346 25374 25487
intro 25488
dne 25489
mp 25344 3803 25490
intro 25491
gen 25492
mp 25340 25341 25493
intro 25494
dne 25495
mp 1744 3803 25496
intro 25497
subst 25315 0 5 11155 25319
mp 25305 25306 25499
intro 25500
mp 1744 3803 25501
intro 25502
mp 1340 25498 25503
intro 25504
dne 25505
intro 25506
gen 25507
gen 25508
intro 25509
gen 25510
mp 25289 25326 25511
mp 1748 25280 25512
intro 25513
imp 398 25401
all 25515
imp 25516 89
imp 398 25517
imp 25518 89
imp 25519 89
imp 527 25520
imp 25521 89
imp 25522 25382
imp 1777 1538
all 25524
imp 25525 89
imp 298 25526
imp 25527 89
imp 25528 89
imp 398 25529
imp 25530 89
imp 446 25401
all 25532
imp 25533 89
imp 398 25534
imp 25535 89
imp 25536 89
imp 298 25537
imp 25538 89
imp 25531 25539
all 25540
spec 1558 17 3803
spec 25541 127 25542
spec 25523 1 25543
= 1597 6669
imp 25545 89
all 25546
imp 25547 89
imp 25548 89
all 25549
imp 25550 89
= 4426 6152
imp 25552 89
all 25553
imp 25554 89
imp 25555 89
all 25556
imp 25557 89
imp 25409 25522
imp 25558 25559
= 6255 6303
imp 25561 89
all 25562
imp 25563 89
imp 25564 89
all 25565
imp 25566 89
imp 398 25424
all 25568
imp 25569 89
imp 1777 25570
imp 25571 89
imp 25572 89
imp 527 25573
imp 25574 89
imp 25575 25432
imp 25567 25576
all 25577
+ 142 5698
= 25579 6177
imp 25580 89
all 25581
imp 25582 89
imp 25583 89
all 25584
imp 25585 89
imp 527 25456
all 25587
imp 25588 89
imp 2968 25589
imp 25590 89
imp 25591 89
imp 446 25592
imp 25593 89
imp 25594 25464
imp 25586 25595
all 25596
all 25597
spec 1676 127 3803
spec 25598 5 25599
spec 25578 17 25600
spec 25560 1 25601
imp 2675 1501
= 3537 142
imp 25604 89
all 25605
imp 25606 89
imp 25607 89
imp 760 25608
imp 25609 89
imp 3523 25610
imp 25611 89
imp 25603 25612
imp 25613 89
= 6287 6152
imp 25615 89
all 25616
imp 25617 89
imp 25618 89
all 25619
imp 25620 89
imp 25614 25621
spec 4886 127 4887
spec 25622 5 25623
mp 1727 25624 3803
mp 25551 25602 25625
mp 1671 25626 3803
mp 1663 25544 25627
intro 25628
intro 25629
gen 25630
gen 25631
gen 25632
gen 25633
mp 1741 25514 25634
intro 25635
imp 811 89
all 25637
imp 22149 89
all 25639
imp 25640 89
imp 255 25641
imp 25642 89
imp 1678 25643
imp 25644 89
imp 25645 89
all 25646
imp 25647 89
spec 1686 17 3803
spec 25648 5 25649
= 1619 5470
imp 25651 89
all 25652
imp 25653 89
imp 25654 89
all 25655
imp 25656 89
spec 25655 1 3803
+ 127 5816
= 6585 25659
spec 1703 0 3803
= 1574 1
+ 163 17
= 25663 1
* 127 0
+ 142 25665
= 1 25666
= 25666 1
= 25666 143
mul0 17
law 25670
refl 25659
law 25672
subst 25669 5816 0 25671 25673
subst 25668 6533 127 6535 25674
subst 25667 25659 127 25675 25673
imp 22231 89
imp 1713 3047
= 5506 394
imp 25679 89
all 25680
imp 25681 89
imp 25682 89
imp 786 25683
imp 25684 89
imp 389 25685
imp 25686 89
imp 25678 25687
imp 25688 89
imp 25689 801
imp 25677 25690
= 22131 542
imp 25692 89
imp 5632 25693
imp 25694 89
imp 25695 89
all 25696
imp 25697 89
imp 3523 25698
imp 25699 89
imp 2737 25700
imp 25701 89
imp 2675 5345
= 3537 542
imp 25704 89
all 25705
imp 25706 89
imp 25707 89
imp 760 25708
imp 25709 89
imp 3523 25710
imp 25711 89
imp 25703 25712
imp 25713 89
imp 25714 763
imp 25702 25715
all 25716
= 787 549
imp 25718 89
imp 786 25719
imp 25720 89
imp 25721 89
all 25722
imp 25723 89
imp 523 25724
imp 25725 89
imp 782 25726
imp 25727 89
imp 780 2969
= 1503 549
imp 25730 89
all 25731
imp 25732 89
imp 25733 89
imp 453 25734
imp 25735 89
imp 523 25736
imp 25737 89
imp 25729 25738
imp 25739 89
= 818 542
imp 25740 25741
imp 25728 25742
all 25743
all 25744
spec 1699 127 3803
spec 25745 17 25746
spec 25717 1 25747
spec 25691 5 25748
mp 811 25749 3803
mp 3583 25750 3803
subst 25664 127 25659 25676 25751
+ 2552 5
= 1 25663
= 25663 42
refl 1521
law 25756
subst 25755 70 2552 18929 25757
subst 25754 1521 25753 25758 25757
+ 5 2552
spec 3880 2552 3881
= 1574 25
refl 6585
law 25763
subst 25762 70 2552 18929 25764
subst 25662 25760 25753 25761 25765
subst 25662 25753 1521 25759 25766
subst 25662 1521 25659 25752 25767
mp 25660 25661 25768
intro 25769
mp 1705 25658 25770
intro 25771
mp 25657 3803 25772
intro 25773
gen 25774
mp 25638 25650 25775
intro 25776
dne 25777
intro 25778
gen 25779
gen 25780
gen 25781
mp 1712 25636 25782
intro 25783
imp 25689 791
imp 2991 25785
imp 389 25786
imp 25714 766
imp 25702 25788
imp 3523 25789
all 25790
imp 25741 89
imp 453 25792
imp 25793 89
imp 25740 25794
imp 25728 25795
imp 523 25796
all 25797
all 25798
spec 1693 127 3803
spec 25799 17 25800
spec 25791 5 25801
spec 25787 1 25802
mp 523 25803 6083
mp 798 25804 3803
mp 1514 25805 3803
mp 819 3803 3803
intro 25807
intro 25808
mp 821 25806 25809
intro 25810
dne 25811
mp 819 3803 25812
intro 25813
= 475 1
spec 3 1 3803
= 475 13
= 378 2552
subst 25818 17 0 3803 21461
subst 23201 3501 0 6537 25819
refl 818
law 25821
subst 25817 69 0 25820 25822
subst 25815 2 1 25816 25823
subst 25815 1 127 6094 25824
mp 819 3803 25825
intro 25826
mp 1760 25814 25827
intro 25828
dne 25829
intro 25830
intro 25831
gen 25832
gen 25833
gen 25834
gen 25835
mp 1700 25784 25836
intro 25837
mp 523 22220 3803
= 475 142
imp 25840 89
imp 1097 25841
imp 25842 89
+ 21424 1
= 25844 542
imp 25845 89
imp 5632 25846
imp 25847 89
imp 1714 89
imp 6959 25849
imp 5879 5929
imp 22249 25851
spec 22267 1 22282
spec 25852 17 25853
mp 22244 25854 3803
mp 5853 25855 3803
mp 1714 3803 3803
intro 25857
intro 25858
mp 25850 25856 25859
intro 25860
dne 25861
subst 25848 5 17 25862 3803
intro 25863
mp 5853 25864 5989
mp 756 3803 25865
intro 25866
gen 25867
mp 5846 3803 25868
intro 25869
dne 25870
intro 25871
mp 5847 25872 6003
intro 25873
mp 1097 25874 6011
intro 25875
mp 389 6023 3803
mp 5850 25876 25877
intro 25878
mp 788 25879 22317
intro 25880
mp 786 25881 22325
intro 25882
mp 791 25883 3803
mp 25843 3803 25884
intro 25885
gen 25886
mp 793 25839 25887
intro 25888
dne 25889
intro 25890
intro 25891
intro 25892
gen 25893
gen 25894
gen 25895
gen 25896
mp 1694 25838 25897
intro 25898
= 394 208
imp 25900 89
all 25901
spec 367 142 3803
spec 5394 142 5399
mp 5384 25904 5409
intro 5987
intro 25906
mp 755 3803 25907
intro 25908
dne 25909
mp 750 25905 25910
mp 3523 25903 25911
= 142 17
imp 767 89
imp 25913 25914
imp 25915 89
= 592 6
imp 25917 89
all 25918
imp 25919 89
* 208 142
+ 25921 127
= 25922 542
imp 25923 89
imp 25920 25924
imp 25925 89
* 208 17
+ 25927 5
= 25928 542
imp 25929 89
imp 188 25930
imp 25931 89
imp 15229 5902
imp 7937 25933
spec 229 142 3803
spec 25934 17 25935
+ 18482 17
= 25937 549
+ 58 142
= 25939 549
imp 25940 393
imp 25938 25941
imp 23023 25942
= 592 313
imp 25944 89
all 25945
imp 25946 89
+ 19631 127
= 25948 720
+ 20136 394
= 25950 720
imp 25951 219
imp 25949 25952
imp 25947 25953
all 25954
= 5865 591
imp 25956 89
all 25957
imp 25958 89
+ 11319 142
= 25960 896
= 617 896
imp 25962 219
imp 25961 25963
imp 25959 25964
all 25965
all 25966
= 599 949
= 602 949
imp 25969 219
imp 25968 25970
imp 597 25971
all 25972
all 25973
all 25974
all 25975
spec 611 542 3803
spec 25976 1 25977
spec 16241 5 25978
spec 25967 127 25979
spec 25955 17 25980
spec 25943 142 25981
mp 188 25982 3803
mp 25929 25983 3803
mp 25923 25984 3803
mp 23180 25936 25985
= 5865 183
imp 25987 89
all 25988
imp 25989 89
+ 1912 142
= 25991 549
+ 58 17
= 25993 549
imp 25994 15229
imp 25992 25995
imp 25990 25996
= 5886 313
imp 25998 89
all 25999
imp 26000 89
+ 19631 394
= 26002 720
+ 20136 127
= 26004 720
imp 26005 219
imp 26003 26006
imp 26001 26007
all 26008
= 7819 591
imp 26010 89
all 26011
imp 26012 89
+ 11319 542
= 26014 896
imp 26015 25963
imp 26013 26016
all 26017
all 26018
spec 16241 127 25978
spec 26019 5 26020
spec 26009 142 26021
spec 25997 17 26022
mp 25920 26023 3803
mp 25923 26024 3803
mp 25929 26025 3803
mp 16489 25986 26026
mp 25913 3803 26027
+ 25921 5
= 25922 26029
= 4456 42
imp 26031 25913
spec 16171 5 16172
spec 26032 25921 26033
= 25991 1
= 25937 25993
subst 5345 142 17 26027 16135
refl 25928
law 26038
subst 26036 17 142 26037 26039
= 1 25937
subst 26041 25928 542 3803 26039
subst 14661 25928 26029 26040 26042
subst 26035 542 26029 26043 3803
mp 26030 26034 26044
mp 767 26028 26045
intro 26046
intro 26047
mp 25929 3803 3803
intro 26049
intro 26050
mp 25931 3803 26051
intro 26052
dne 26053
mp 25929 26048 26054
intro 26055
mp 188 3803 3803
intro 26057
intro 26058
mp 25931 3803 26059
intro 26060
dne 26061
mp 188 26056 26062
intro 26063
+ 2246 17
= 26065 549
imp 26066 89
imp 6634 26067
imp 26068 89
subst 26069 394 208 3803 3803
mp 25932 26064 26070
intro 26071
mp 25923 3803 3803
intro 26073
intro 26074
mp 25925 3803 26075
intro 26076
dne 26077
mp 25923 26072 26078
intro 26079
mp 25920 3803 3803
intro 26081
intro 26082
mp 25925 3803 26083
intro 26084
dne 26085
mp 25920 26080 26086
intro 26087
+ 4429 142
= 26089 549
imp 26090 89
imp 7927 26091
imp 26092 89
subst 26093 394 208 3803 3803
mp 25926 26088 26094
mp 25916 3803 26095
intro 26096
gen 26097
mp 25902 25912 26098
intro 26099
dne 26100
intro 26101
intro 26102
gen 26103
gen 26104
gen 26105
gen 26106
gen 26107
gen 26108
mp 779 25899 26109
intro 26110
s 16175
+ 26112 1
= 26113 16175
imp 26114 89
all 26115
imp 26116 89
spec 196 599 3803
+ 16185 1
= 26119 16175
imp 26120 89
all 26121
imp 26122 89
= 26113 16185
imp 26124 89
all 26125
imp 26126 89
+ 13800 394
s 26128
+ 26129 1
+ 22932 142
= 26130 26131
imp 26132 89
all 26133
imp 26134 89
+ 26131 1
= 26136 5
imp 26137 89
all 26138
imp 26139 89
= 26130 5
imp 26141 89
all 26142
imp 26143 89
imp 26140 26144
imp 26135 26145
* 2470 142
+ 26147 542
s 26148
+ 26149 1
= 26150 17
imp 26151 89
all 26152
imp 26153 89
= 26150 5
imp 26155 89
all 26156
imp 26157 89
imp 123 26158
imp 26154 26159
all 26160
s 599
spec 140 26162 3803
spec 26161 602 26163
spec 26146 599 26164
+ 13463 593
+ 26166 1
= 26167 16185
imp 26168 89
all 26169
imp 26170 89
= 26113 26166
imp 26172 89
all 26173
imp 26174 89
+ 13800 2078
= 26130 26176
imp 26177 89
all 26178
imp 26179 89
+ 26176 1
= 26181 5
imp 26182 89
all 26183
imp 26184 89
imp 26185 26144
imp 26180 26186
+ 598 591
spec 26161 26188 26163
spec 26187 602 26189
+ 13463 591
+ 26191 1
= 26192 26166
imp 26193 89
all 26194
imp 26195 89
= 26113 26191
imp 26197 89
all 26198
imp 26199 89
+ 13800 593
= 26130 26201
imp 26202 89
all 26203
imp 26204 89
+ 26201 1
= 26206 5
imp 26207 89
all 26208
imp 26209 89
imp 26210 26144
imp 26205 26211
+ 598 313
spec 26161 26213 26163
spec 26212 26188 26214
= 26162 26213
= 26112 1
imp 26217 26144
spec 125 26162 3803
spec 26218 26213 26219
= 1 26191
addS 598 127
law 26222
refl 26213
law 26224
subst 26221 26213 26162 26223 26225
mp 26216 26220 26226
mp 26200 26215 26227
= 22920 13463
imp 26229 89
all 26230
imp 26231 89
+ 13800 1
= 26233 13800
imp 26234 89
all 26235
imp 26236 89
+ 13800 5
= 26206 26238
imp 26239 89
all 26240
imp 26241 89
imp 7927 26242
imp 26237 26243
+ 26147 1
= 26245 26147
imp 26246 89
all 26247
imp 26248 89
+ 26147 17
+ 26250 1
+ 26147 5
= 26251 26252
imp 26253 89
all 26254
imp 26255 89
imp 123 26256
imp 26249 26257
all 26258
+ 14722 1
= 26260 127
imp 26261 89
all 26262
imp 26263 89
+ 14722 17
+ 26265 1
= 26266 150
imp 26267 89
all 26268
imp 26269 89
imp 123 26270
imp 26264 26271
all 26272
all 26273
spec 159 598 3803
spec 26274 598 26275
spec 26259 313 26276
spec 26244 591 26277
spec 107 598 3803
mp 26232 26278 26279
mp 597 26280 3803
mp 26196 26228 26281
mp 26175 26190 26282
+ 2219 1
= 26284 16185
imp 26285 89
all 26286
imp 26287 89
= 26167 2219
imp 26289 89
all 26290
imp 26291 89
= 26181 22932
imp 26293 89
all 26294
imp 26295 89
= 22933 5
imp 26297 89
all 26298
imp 26299 89
imp 26300 26185
imp 26296 26301
+ 26147 2470
+ 26303 1
= 26304 17
imp 26305 89
all 26306
imp 26307 89
= 26304 5
imp 26309 89
all 26310
imp 26311 89
imp 123 26312
imp 26308 26313
all 26314
spec 140 26188 3803
spec 26315 601 26316
spec 26302 602 26317
* 593 183
+ 26319 1
= 26320 2219
imp 26321 89
all 26322
imp 26323 89
= 26167 26319
imp 26325 89
all 26326
imp 26327 89
* 2078 313
= 26181 26329
imp 26330 89
all 26331
imp 26332 89
+ 26329 1
= 26334 5
imp 26335 89
all 26336
imp 26337 89
imp 26338 26185
imp 26333 26339
* 591 6
spec 26315 26341 26316
spec 26340 601 26342
= 26188 26341
= 26166 1
imp 26345 26185
spec 125 26188 3803
spec 26346 26341 26347
= 1 26319
mulS 591 5
law 26350
refl 26341
law 26352
subst 26349 26341 26188 26351 26353
mp 26344 26348 26354
mp 26328 26343 26355
= 26334 2372
imp 26357 89
all 26358
imp 26359 89
imp 6634 26360
imp 13799 26361
= 7819 2470
imp 26363 89
all 26364
imp 26365 89
= 23811 2471
imp 26367 89
all 26368
imp 26369 89
imp 123 26370
imp 26366 26371
all 26372
= 7884 127
imp 26374 89
all 26375
imp 26376 89
* 7883 17
+ 26378 1
= 26379 163
imp 26380 89
all 26381
imp 26382 89
imp 123 26383
imp 26377 26384
all 26385
all 26386
spec 172 591 3803
spec 26387 591 26388
spec 26373 6 26389
spec 26362 1 26390
mp 13795 26391 13833
mp 201 26392 3803
mp 26324 26356 26393
mp 26292 26318 26394
= 602 602
spec 26286 17 3803
mp 26396 26397 16299
intro 26398
mp 26288 26395 26399
mp 26171 26283 26400
mp 26127 26165 26401
= 602 599
= 16185 1
imp 26404 26140
spec 125 602 3803
spec 26405 599 26406
= 1 16175
refl 599
law 26409
subst 26408 599 394 3803 26410
subst 26404 394 599 26411 3803
mp 26403 26407 26412
mp 26123 26402 26413
mp 26117 26118 26414
intro 26415
spec 589 1 3803
spec 588 5 26417
mp 3302 26418 3803
mp 201 26416 26419
intro 26420
dne 26421
intro 26422
intro 26423
intro 26424
gen 26425
gen 26426
gen 26427
gen 26428
gen 26429
gen 26430
mp 612 26111 26431
intro 26432
= 818 142
imp 26434 89
imp 453 26435
imp 26436 89
imp 26437 89
all 26438
imp 26439 89
imp 26440 89
all 26441
imp 26442 89
imp 259 26443
spec 1499 5 3803
spec 26444 1 26445
mp 259 26446 7316
imp 25638 89
imp 766 89
all 26449
imp 26450 89
imp 389 26451
imp 26452 89
imp 5505 26453
imp 26454 89
imp 26455 89
all 26456
imp 26457 89
spec 26456 5 3803
imp 791 2991
imp 766 25702
all 26461
imp 25794 25728
all 26463
all 26464
spec 826 127 3803
spec 26465 17 26466
spec 26462 5 26467
spec 26460 1 26468
mp 822 26469 3803
mp 798 26459 26470
intro 26471
mp 26458 3803 26472
intro 26473
gen 26474
mp 1493 3803 26475
intro 26476
dne 26477
mp 26448 3803 26478
intro 26479
gen 26480
mp 1496 26447 26481
intro 26482
dne 26483
mp 1685 3803 26484
intro 26485
imp 206 2638
+ 5812 1
= 26488 17
imp 26489 89
imp 409 26490
imp 26491 89
imp 26492 89
all 26493
imp 26494 89
imp 259 26495
imp 26496 89
imp 26487 26497
imp 26498 89
spec 1683 0 3803
mp 26487 3803 5809
spec 5174 1 5175
mp 259 26502 3803
mp 5172 26503 6967
intro 26504
dne 26505
intro 26506
mp 26496 26501 26507
intro 26508
mp 26499 26500 26509
intro 26510
mp 1685 3803 26511
intro 26512
mp 207 26486 26513
intro 26514
dne 26515
gen 26516
gen 26517
mp 1687 26433 26518
intro 26519
imp 201 259
imp 21113 26521
spec 5397 208 5398
spec 26522 17 26523
spec 5405 1 5406
mp 112 26525 7311
mp 250 26524 26526
mp 821 3803 25367
intro 26528
dne 26529
mp 453 26527 26530
mp 523 7378 26531
mp 6076 26532 7382
intro 26533
dne 26534
intro 26535
mp 782 3803 26536
spec 792 1 3803
mp 822 26538 3803
intro 26539
intro 26540
mp 795 26537 26541
intro 26542
intro 26543
gen 26544
gen 26545
gen 26546
gen 26547
mp 827 26520 26548
intro 26549
spec 1584 1 3803
spec 1583 5 26551
= 3613 5216
imp 26553 89
all 26554
imp 26555 89
imp 26556 89
all 26557
imp 26558 89
+ 142 70
= 5215 26560
imp 26561 89
all 26562
imp 26563 89
imp 26564 89
all 26565
imp 26566 89
= 5430 4942
imp 26568 89
all 26569
imp 26570 89
imp 26571 89
all 26572
imp 26573 89
= 5267 3491
imp 26575 89
all 26576
imp 26577 89
imp 26578 89
all 26579
imp 26580 89
= 5430 3491
imp 26582 89
all 26583
imp 26584 89
imp 26585 89
all 26586
imp 26587 89
imp 26581 26588
imp 26574 26589
= 5449 1630
imp 26591 89
all 26592
imp 26593 89
imp 26594 89
all 26595
imp 26596 89
imp 1628 5456
imp 26597 26598
all 26599
spec 1617 1 3803
spec 1616 5 26601
spec 26600 17 26602
spec 26590 0 26603
imp 26581 4949
spec 1640 1 3803
spec 1639 17 26606
spec 26605 5 26607
imp 6151 26581
imp 24646 26609
= 268 542
imp 26611 89
all 26612
imp 26613 89
imp 6302 1628
imp 26614 26615
all 26616
spec 1650 1 3803
spec 1649 127 26618
spec 26617 17 26619
spec 26610 5 26620
mp 1660 3803 3803
intro 26622
intro 26623
mp 1662 3803 26624
intro 26625
dne 26626
mp 527 3803 3803
intro 26628
intro 26629
mp 1659 26627 26630
intro 26631
dne 26632
mp 527 26621 26633
mp 1596 26634 3803
mp 3621 26608 26635
mp 26567 26604 26636
spec 1653 1 3803
spec 1652 17 26638
mp 446 3803 3803
intro 26640
intro 26641
mp 1662 3803 26642
intro 26643
dne 26644
mp 446 26639 26645
mp 26559 26637 26646
mp 5223 26552 26647
mp 298 3803 26648
mp 527 3803 26633
imp 1777 446
imp 398 26651
all 26652
imp 26653 89
imp 24646 26654
imp 26655 89
imp 26656 89
imp 2806 26657
mp 26656 3803 3803
intro 26659
intro 26660
mp 26658 3803 26661
intro 26662
dne 26663
mp 26653 3803 3803
intro 26665
intro 26666
mp 26655 26664 26667
intro 26668
dne 26669
spec 26652 1 26670
+ 394 69
= 26672 5216
imp 26673 89
all 26674
imp 26675 89
imp 26676 89
all 26677
imp 26678 89
spec 1583 127 26551
= 26672 26560
imp 26681 89
all 26682
imp 26683 89
imp 26684 89
all 26685
imp 26686 89
+ 542 163
= 26688 4942
imp 26689 89
all 26690
imp 26691 89
imp 26692 89
all 26693
imp 26694 89
= 26688 3491
imp 26696 89
all 26697
imp 26698 89
imp 26699 89
all 26700
imp 26701 89
imp 26581 26702
imp 26695 26703
+ 549 761
= 26705 1630
imp 26706 89
all 26707
imp 26708 89
imp 26709 89
all 26710
imp 26711 89
= 26705 1621
imp 26713 89
all 26714
imp 26715 89
imp 26716 89
all 26717
imp 26718 89
imp 1628 26719
imp 26712 26720
all 26721
spec 1616 127 26601
spec 26722 17 26723
spec 26704 0 26724
= 3613 6438
imp 26726 89
all 26727
imp 26728 89
imp 26729 89
all 26730
imp 26731 89
spec 26605 127 26607
= 70 542
imp 26734 89
all 26735
imp 26736 89
imp 6262 26581
imp 26737 26738
= 268 549
imp 26740 89
all 26741
imp 26742 89
imp 6137 1628
imp 26743 26744
all 26745
spec 1649 142 26618
spec 26746 17 26747
spec 26739 127 26748
mp 398 26749 3803
imp 6174 6249
spec 6321 127 6322
spec 26751 17 26752
mp 3558 26753 3803
mp 25558 26750 26754
mp 26732 26733 26755
mp 26687 26725 26756
mp 446 26639 3803
mp 26559 26757 26758
mp 26679 26680 26759
mp 527 26671 26760
mp 398 26761 3803
intro 26762
intro 26763
gen 26764
mp 1665 26650 26765
intro 26766
mp 1668 26649 26767
intro 26768
intro 26769
intro 26770
gen 26771
gen 26772
gen 26773
gen 26774
mp 1677 26550 26775
intro 26776
= 1619 5438
imp 26778 89
all 26779
imp 26780 89
imp 26781 89
all 26782
imp 26783 89
+ 17 25665
= 26785 1575
imp 26786 89
all 26787
imp 26788 89
spec 26782 0 3803
= 6584 5216
spec 26787 1 3803
= 26785 1
= 163 1
+ 0 163
= 1 26795
= 26795 1
+ 0 2552
spec 3 2552 3803
= 26795 2
refl 5216
law 26801
subst 26800 70 2552 18929 26802
subst 26797 26798 2552 26799 26803
subst 26796 5216 2552 26804 26802
subst 26794 2552 5216 26805 18929
subst 21465 70 5 3803 21467
subst 768 70 5216 26806 26807
= 26785 25
refl 6584
law 26810
subst 26809 5816 0 25671 26811
subst 26793 7062 5 7065 26812
subst 26793 5 5216 26808 26813
mp 26791 26792 26814
intro 26815
mp 26789 26790 26816
intro 26817
mp 26784 3803 26818
intro 26819
gen 26820
mp 943 3803 26821
intro 26822
dne 26823
intro 26824
gen 26825
gen 26826
mp 1654 26777 26827
intro 26828
= 6255 5646
imp 26830 89
all 26831
imp 26832 89
imp 26833 89
all 26834
imp 26835 89
+ 542 5698
+ 394 5700
= 26837 26838
imp 26839 89
all 26840
imp 26841 89
imp 26842 89
all 26843
imp 26844 89
* 549 378
+ 394 26846
= 26847 5646
imp 26848 89
all 26849
imp 26850 89
spec 26843 69 3803
* 542 69
+ 142 26853
* 542 70
+ 127 26855
= 26854 26856
spec 26849 70 3803
= 26847 1
* 4412 5
+ 142 26860
* 4662 17
+ 394 26862
= 26863 1
+ 127 24975
* 4662 5
+ 142 26866
= 26867 1
* 1 4538
+ 26869 127
* 549 163
+ 142 26871
= 1 26872
= 26872 1
+ 127 26869
spec 4457 26869 4458
= 26872 143
= 26871 1
* 542 2552
* 549 7399
= 26880 1
* 1 4412
* 5 4662
= 26883 59
spec 19973 17 19974
refl 26882
law 26886
subst 26884 4412 4538 26885 26887
* 4477 17
* 2047 1
* 5 4403
= 26890 26891
spec 85 542 11041
spec 26892 17 26893
* 2719 17
* 4401 127
= 26896 2246
spec 19973 1 19974
refl 26895
law 26899
subst 26897 2719 4477 26898 26900
= 1 26896
* 4401 1
* 549 59
= 26903 26904
spec 19986 1 19987
spec 26905 17 26906
subst 26902 26895 26879 26907 26900
subst 26881 26895 26889 26901 26908
subst 26881 26889 26882 26894 26909
subst 26881 26882 26869 26888 26910
= 26871 4403
refl 26855
law 26913
subst 26912 70 2552 18929 26914
subst 26878 26879 26869 26911 26915
refl 26856
law 26917
subst 26877 26855 26869 26916 26918
subst 26874 26875 26870 26876 26919
subst 26873 26856 26870 26920 26918
= 26867 143
= 26866 1
* 4538 1
* 4556 5
= 26925 1
* 17 4477
* 127 2047
= 26928 1
* 2552 542
spec 18921 542 18922
* 70 542
* 163 549
= 26933 12605
refl 26932
law 26935
subst 26934 70 2552 18929 26936
= 1 26933
spec 11053 542 18934
subst 26938 26932 26927 26939 26936
subst 26929 26932 26930 26937 26940
subst 26929 26930 26869 26931 26941
* 17 2719
* 127 4401
= 26944 268
refl 26943
law 26946
subst 26945 2719 4477 26898 26947
* 4556 1
* 127 4403
= 26949 26950
spec 17791 542 17792
spec 26951 1 26952
subst 26926 26943 26927 26948 26953
subst 26926 26927 26869 26942 26954
= 26866 64
refl 24975
law 26957
subst 26956 4412 4538 26885 26958
subst 26923 26924 26869 26955 26959
refl 26865
law 26961
subst 26922 24975 26869 26960 26962
subst 26868 26875 26870 26876 26963
subst 26868 26870 26856 26921 26964
+ 142 64
= 4426 26966
= 1 4662
refl 4412
law 26969
subst 26968 4412 394 3803 26970
subst 26967 394 4412 26971 4521
subst 4518 26865 26856 26965 26972
subst 4566 1589 26856 26973 3803
+ 394 2552
= 26863 26975
refl 26861
law 26977
subst 26976 4412 394 3803 26978
subst 26864 1587 26856 26974 26979
* 5 4538
+ 26981 142
= 1 26863
+ 142 26981
spec 4547 26981 4548
= 26863 2518
= 26862 1
* 4538 5
* 4556 17
= 26989 1
* 17 2126
* 127 4506
= 26992 1
* 1069 542
spec 18943 542 18944
* 69 542
* 378 549
= 26997 12605
refl 26996
law 26999
subst 26998 69 1069 19071 27000
= 1 26997
spec 19209 542 19210
subst 27002 26996 26991 27003 27000
subst 26993 26996 26994 27001 27004
subst 26993 26994 26981 26995 27005
* 17 3549
* 549 17
* 127 27008
= 27009 268
spec 19973 5 19974
refl 27007
law 27012
subst 27010 3549 2126 27011 27013
spec 26951 5 26952
subst 26990 27007 26991 27014 27015
subst 26990 26991 26981 27006 27016
= 26862 2552
refl 26860
law 27019
subst 27018 4412 4538 26885 27020
subst 26987 26988 26981 27017 27021
subst 26986 26860 26981 27022 26978
subst 26864 26984 26982 26985 27023
subst 26983 26861 26982 27024 26978
= 26847 2518
= 26846 1
* 542 1069
* 549 929
= 27029 1
* 5 4412
* 17 4662
= 27032 70
refl 27031
law 27034
subst 27033 4412 4538 26885 27035
* 2126 17
* 4506 1
* 17 4403
= 27038 27039
spec 11054 542 11055
spec 27040 17 27041
* 3549 17
* 27008 127
= 27044 2246
refl 27043
law 27046
subst 27045 3549 2126 27011 27047
= 1 27044
* 27008 1
* 549 70
= 27050 27051
spec 19986 5 19987
spec 27052 17 27053
subst 27049 27043 27028 27054 27047
subst 27030 27043 27037 27048 27055
subst 27030 27037 27031 27042 27056
subst 27030 27031 26981 27036 27057
= 26846 4403
refl 26853
law 27060
subst 27059 69 1069 19071 27061
subst 27027 27028 26981 27058 27062
refl 26854
law 27064
subst 27026 26853 26981 27063 27065
subst 26859 26984 26982 26985 27066
subst 26859 26982 26861 27025 27067
subst 26859 26861 26856 26980 27068
mp 26857 26858 27069
intro 27070
mp 26851 26852 27071
intro 27072
mp 26845 3803 27073
intro 27074
gen 27075
mp 1592 3803 27076
intro 27077
dne 27078
mp 26836 3803 27079
intro 27080
gen 27081
mp 1595 3803 27082
intro 27083
dne 27084
mp 5300 3803 27085
intro 27086
gen 27087
mp 1644 3803 27088
intro 27089
dne 27090
intro 27091
intro 27092
gen 27093
gen 27094
gen 27095
gen 27096
mp 1651 26829 27097
intro 27098
spec 25556 1 3803
= 1621 1619
spec 25546 5 3803
+ 142 3030
= 1 27103
refl 1619
law 27105
subst 27104 1619 1621 3803 27106
mp 27101 27102 27107
intro 27108
mp 25548 27100 27109
intro 27110
mp 25558 3803 27111
intro 27112
gen 27113
mp 1624 3803 27114
intro 27115
dne 27116
mp 25551 3803 27117
intro 27118
gen 27119
mp 1627 3803 27120
intro 27121
dne 27122
intro 27123
gen 27124
gen 27125
gen 27126
mp 1641 27099 27127
intro 27128
= 6265 26838
imp 27130 89
all 27131
imp 27132 89
imp 27133 89
all 27134
imp 27135 89
+ 720 6195
+ 542 6197
= 27137 27138
imp 27139 89
all 27140
imp 27141 89
imp 27142 89
all 27143
imp 27144 89
* 720 148
+ 549 27146
= 27147 26838
imp 27148 89
all 27149
imp 27150 89
spec 27143 150 3803
* 549 150
+ 542 27153
* 549 25
+ 142 27155
= 27154 27156
spec 27149 25 3803
= 27147 1
+ 4663 4401
* 720 142
+ 549 27161
* 720 17
+ 27162 27163
= 27164 1
+ 394 27008
+ 27166 4401
+ 542 5938
+ 27168 27163
= 27169 1
+ 6255 27008
+ 542 27163
+ 27172 5938
= 27173 1
+ 5646 27008
+ 5699 5938
= 27176 1
+ 4506 142
+ 12605 27178
* 720 150
+ 394 27180
= 1 27181
= 27181 1
+ 12605 4506
+ 142 27184
* 127 720
+ 2200 27186
+ 394 27187
= 27188 1
+ 142 4506
+ 12605 27190
+ 394 27186
+ 2200 27192
+ 2200 1
= 27193 27194
spec 4547 4506 4548
refl 27191
law 27197
subst 27195 27190 27178 27196 27198
+ 394 27194
+ 2200 2518
= 27200 27201
spec 12791 12605 12792
spec 27202 4506 27203
subst 27189 27191 27179 27199 27204
= 27181 2518
= 27180 1
* 549 42
* 720 3475
= 27209 1
+ 4403 27008
+ 5698 5938
= 27212 1
+ 12605 27008
+ 2200 5938
= 27215 27194
= 5700 14392
spec 66 549 3803
spec 27217 17 27218
refl 27214
law 27220
subst 27216 27008 4506 27219 27221
+ 1 5938
= 27212 27223
spec 27217 1 27218
refl 27211
law 27226
subst 27224 4403 12605 27225 27227
subst 27213 27214 27184 27222 27228
* 720 8
+ 5698 5700
= 27230 27231
* 896 8
+ 6195 6197
= 27233 27234
all 27235
spec 74 549 3803
spec 27236 1 27237
spec 27232 17 27238
subst 27210 27211 27184 27229 27239
= 27180 5700
refl 27155
law 27242
subst 27241 25 42 6651 27243
subst 27207 27208 27184 27240 27244
refl 27156
law 27246
subst 27206 27155 27184 27245 27247
subst 27183 27185 27179 27205 27248
subst 27182 27156 27179 27249 27247
+ 12605 142
+ 27251 4506
+ 2200 394
+ 27253 27186
= 27254 1
+ 27253 1
= 27256 27201
* 17 896
+ 27258 5
+ 27259 1
+ 27258 8
= 27260 27261
all 27262
spec 23 12605 3803
spec 27263 142 27264
spec 27257 4506 27265
subst 27255 27191 27179 27199 27266
+ 27251 27008
+ 27253 5938
= 27269 27256
refl 27268
law 27271
subst 27270 27008 4506 27219 27272
= 27176 27223
= 5699 1
+ 142 12605
spec 4547 12605 4548
= 5699 2518
refl 5646
law 27279
subst 27278 4403 12605 27225 27280
subst 27275 27276 27251 27277 27281
refl 27175
law 27283
subst 27274 5646 27251 27282 27284
subst 27177 27268 27252 27273 27285
subst 27177 27252 27179 27267 27286
subst 27177 27179 27156 27250 27287
= 27173 27223
refl 27171
law 27290
subst 27289 6255 5646 3803 27291
subst 27174 27175 27156 27288 27292
+ 4506 394
+ 2047 27294
= 1 27173
+ 2047 394
+ 27297 4506
* 17 720
+ 27299 542
+ 27300 27186
= 27301 1
+ 394 4506
+ 2047 27303
+ 542 27186
+ 27299 27305
+ 27299 1
= 27306 27307
spec 17074 4506 17075
refl 27304
law 27310
subst 27308 27303 27294 27309 27311
+ 27300 1
+ 27299 2669
= 27313 27314
+ 12943 5
+ 27316 1
+ 12943 8
= 27317 27318
all 27319
spec 23 2047 3803
spec 27320 394 27321
spec 27315 4506 27322
subst 27302 27304 27295 27312 27323
+ 27297 27008
+ 27300 5938
= 27326 27313
refl 27325
law 27328
subst 27327 27008 4506 27219 27329
= 27172 1
+ 394 2047
spec 17074 2047 17075
= 27172 2669
spec 27217 5 27218
refl 6255
law 27336
subst 27334 4401 2047 27335 27337
subst 27331 27332 27297 27333 27338
subst 27289 6255 27297 27339 27291
subst 27174 27325 27298 27330 27340
subst 27174 27298 27295 27324 27341
subst 27296 27171 27295 27342 27291
+ 27294 2047
+ 27186 542
+ 27345 27299
= 27346 1
+ 4506 27297
+ 27186 27307
+ 27186 1
+ 27299 27350
= 27349 27351
* 142 896
+ 27353 8
+ 27353 1
+ 5 27355
= 27354 27356
all 27357
spec 34 4506 3803
spec 27358 2047 27359
spec 27352 394 27360
+ 4506 27332
+ 542 27299
+ 27186 27363
= 27364 27350
refl 27362
law 27366
subst 27365 27332 27297 27333 27367
+ 27345 1
+ 27186 2669
= 27369 27370
+ 27353 5
+ 27372 1
= 27373 27354
all 27374
spec 23 4506 3803
spec 27375 394 27376
spec 27371 2047 27377
subst 27347 27362 27348 27368 27378
subst 27347 27348 27295 27361 27379
+ 27294 4401
+ 27345 27163
= 27382 27369
refl 27381
law 27384
subst 27383 4401 2047 27335 27385
+ 1 27163
= 27169 27387
= 27168 1
= 27168 2669
refl 27166
law 27391
subst 27390 27008 4506 27219 27392
subst 27389 27303 27294 27309 27393
refl 27167
law 27395
subst 27388 27166 27294 27394 27396
subst 27170 27381 27344 27386 27397
subst 27170 27344 27295 27380 27398
subst 27170 27295 27171 27343 27399
subst 27170 27171 27156 27293 27400
= 27164 27387
refl 27160
law 27403
subst 27402 4663 27166 3803 27404
subst 27165 27167 27156 27401 27405
+ 4556 542
+ 2047 27407
= 1 27164
+ 27407 2047
* 142 720
+ 27411 549
+ 27412 27299
= 27413 1
+ 2047 542
+ 4556 27415
+ 27411 27307
+ 27411 1
+ 27299 27418
= 27417 27419
* 394 896
+ 27421 8
+ 27421 1
+ 5 27423
= 27422 27424
all 27425
spec 34 4556 3803
spec 27426 2047 27427
spec 27420 542 27428
+ 542 2047
+ 4556 27430
+ 549 27299
+ 27411 27432
= 27433 27418
+ 1 549
= 9721 27435
spec 15 542 3803
spec 27436 2047 27437
refl 27431
law 27439
subst 27434 27430 27415 27438 27440
+ 27412 1
+ 27411 9721
= 27442 27443
+ 27421 5
+ 27445 1
= 27446 27422
all 27447
spec 23 4556 3803
spec 27448 542 27449
spec 27444 2047 27450
subst 27414 27431 27416 27441 27451
subst 27414 27416 27408 27429 27452
+ 27407 4401
+ 27412 27163
= 27455 27442
refl 27454
law 27457
subst 27456 4401 2047 27335 27458
= 27162 1
+ 542 4556
spec 27436 4556 27437
= 27162 9721
spec 27217 127 27218
refl 4663
law 27465
subst 27463 4662 4556 27464 27466
subst 27460 27461 27407 27462 27467
subst 27402 4663 27407 27468 27404
subst 27165 27454 27410 27459 27469
subst 27165 27410 27408 27453 27470
subst 27409 27160 27408 27471 27404
+ 2047 4556
+ 542 27473
+ 27299 27411
+ 549 27475
= 27476 1
+ 2047 27461
+ 549 27411
+ 27299 27479
= 27480 27307
refl 27478
law 27482
subst 27481 27461 27407 27462 27483
+ 549 27307
+ 27299 9721
= 27485 27486
+ 720 8
+ 5 9736
= 27488 27489
all 27490
spec 34 542 3803
spec 27491 2047 27492
spec 27487 4556 27493
subst 27477 27478 27408 27484 27494
= 27147 9721
= 27146 1
* 549 3475
* 720 3428
= 27499 1
+ 4401 4662
+ 27163 27161
= 27502 1
+ 2047 4662
+ 27299 27161
= 27505 27307
refl 27504
law 27507
subst 27506 4662 4556 27464 27508
+ 1 27161
= 27502 27510
refl 27501
law 27512
subst 27511 4401 2047 27335 27513
subst 27503 27504 27473 27509 27514
* 720 25
+ 27163 5700
= 27516 27517
spec 27236 5 27237
spec 27518 127 27519
subst 27500 27501 27473 27515 27520
= 27146 5700
spec 4457 5 4458
refl 27153
law 27524
subst 27522 150 3475 27523 27525
subst 27497 27498 27473 27521 27526
refl 27154
law 27528
subst 27496 27153 27473 27527 27529
subst 27159 27474 27408 27495 27530
subst 27159 27408 27160 27472 27531
subst 27159 27160 27156 27406 27532
mp 27157 27158 27533
intro 27534
mp 27151 27152 27535
intro 27536
mp 27145 3803 27537
intro 27538
gen 27539
mp 26832 3803 27540
intro 27541
dne 27542
mp 27136 3803 27543
intro 27544
gen 27545
mp 26835 3803 27546
intro 27547
dne 27548
mp 6484 3803 27549
intro 27550
gen 27551
mp 1592 3803 27552
intro 27553
dne 27554
mp 6477 3803 27555
intro 27556
gen 27557
mp 1595 3803 27558
intro 27559
dne 27560
intro 27561
intro 27562
gen 27563
gen 27564
gen 27565
gen 27566
mp 1618 27129 27567
intro 27568
+ 127 161
= 1620 27570
imp 27571 89
all 27572
imp 27573 89
= 1620 161
imp 27575 89
all 27576
imp 27577 89
= 1588 4466
imp 27579 89
all 27580
imp 27581 89
= 1588 142
imp 27583 89
all 27584
imp 27585 89
imp 27582 27586
imp 2461 27587
= 2719 18
imp 27589 89
all 27590
imp 27591 89
imp 27592 7848
imp 2762 27593
all 27594
spec 1572 127 3803
spec 27595 17 27596
spec 27588 163 27597
= 163 163
spec 27576 5 3803
mp 27599 27600 22177
intro 27601
mp 27578 27598 27602
= 268 1574
spec 27572 1 3803
= 1 27570
refl 1574
law 27607
subst 27606 1574 1575 3803 27608
+ 0 761
= 1 27610
= 27610 1
+ 0 2246
spec 3 2246 3803
= 27610 2
refl 1575
law 27616
subst 27615 268 2246 12715 27617
subst 27612 27613 2246 27614 27618
subst 27611 1575 2246 27619 27617
subst 11882 2246 1575 27620 12715
subst 11882 1575 1574 27609 27621
mp 27604 27605 27622
intro 27623
mp 27574 27603 27624
mp 1645 3803 27625
intro 27626
gen 27627
mp 1578 3803 27628
intro 27629
dne 27630
mp 272 3803 27631
intro 27632
gen 27633
mp 1581 3803 27634
intro 27635
dne 27636
intro 27637
gen 27638
gen 27639
mp 1585 27569 27640
intro 27641
= 268 6698
imp 27643 89
all 27644
imp 27645 89
= 1620 18
imp 27647 89
all 27648
imp 27649 89
imp 27650 2602
imp 8539 27651
= 1588 18
imp 27653 89
all 27654
imp 27655 89
imp 27656 2461
imp 2564 27657
all 27658
spec 1567 17 3803
spec 27659 1 27660
spec 27652 5 27661
mp 1154 27662 3803
subst 2602 8 13 3882 3803
mp 27646 27663 27664
intro 27665
intro 27666
gen 27667
gen 27668
gen 27669
mp 1573 27642 27670
intro 27671
= 1620 3387
imp 27673 89
all 27674
= 1588 127
imp 27676 89
all 27677
imp 27678 89
+ 4189 1
= 27680 142
imp 27681 89
all 27682
imp 27683 89
spec 102 142 3803
subst 2762 0 17 7382 27685
intro 27686
= 128 0
imp 27688 89
all 27689
imp 27690 89
spec 1480 17 3803
+ 0 142
= 4463 27693
imp 27694 89
all 27695
imp 27696 89
+ 0 5
= 4467 27698
imp 27699 89
all 27700
imp 27701 89
= 143 0
imp 27703 89
all 27704
imp 27705 89
imp 27702 27706
+ 505 1
= 27708 18
imp 27709 89
all 27710
imp 27711 89
imp 27712 15335
all 27713
spec 181 17 3803
spec 27714 0 27715
spec 27707 127 27716
= 27680 27693
imp 27718 89
all 27719
imp 27720 89
= 4463 4189
imp 27722 89
all 27723
imp 27724 89
= 6809 4214
imp 27726 89
all 27727
imp 27728 89
+ 4214 1
= 27730 5
imp 27731 89
all 27732
imp 27733 89
imp 27734 6821
imp 27729 27735
+ 0 127
spec 6836 3387 6837
spec 27736 27737 27738
= 3430 3387
= 4435 1
imp 27741 6821
spec 125 3430 3803
spec 27742 3387 27743
= 1 4189
subst 27745 3387 3430 4486 7331
mp 27740 27744 27746
mp 27725 27739 27747
= 143 27693
imp 27749 89
all 27750
imp 27751 89
= 27730 394
imp 27753 89
all 27754
imp 27755 89
imp 6851 27734
imp 27756 27757
+ 542 394
+ 27759 1
= 27760 17
imp 27761 89
all 27762
imp 27763 89
= 27760 5
imp 27765 89
all 27766
imp 27767 89
imp 123 27768
imp 27764 27769
all 27770
spec 140 3387 3803
spec 27771 127 27772
spec 27758 27737 27773
mp 27684 27774 3803
= 127 27737
spec 16518 27737 16519
= 1 27693
spec 3 127 3803
refl 27737
law 27780
subst 27778 27737 127 27779 27781
mp 27776 27777 27782
mp 27752 27775 27783
mp 27721 27748 27784
mp 27697 27717 27785
mp 27691 27692 27786
mp 780 27687 27787
intro 27788
all 22055
imp 27790 89
= 27680 1586
imp 27792 89
all 27793
imp 27794 89
= 27730 4412
imp 27796 89
all 27797
imp 27798 89
= 22068 5
imp 27800 89
all 27801
imp 27802 89
imp 27803 27734
imp 27799 27804
spec 27771 1620 27772
spec 27805 127 27806
= 3387 1620
imp 7324 27734
spec 125 3387 3803
spec 27809 1620 27810
= 1 1586
refl 1620
law 27813
subst 27812 1620 3387 3803 27814
mp 27808 27811 27815
mp 27795 27807 27816
all 22133
imp 27818 89
= 5875 3030
imp 27820 89
all 27821
imp 27822 89
= 22068 5891
imp 27824 89
all 27825
imp 27826 89
+ 5891 1
= 27828 5
imp 27829 89
all 27830
imp 27831 89
imp 27832 27803
imp 27827 27833
+ 4662 1
= 27835 17
imp 27836 89
all 27837
imp 27838 89
= 27835 5
imp 27840 89
all 27841
imp 27842 89
imp 123 27843
imp 27839 27844
all 27845
spec 140 1620 3803
spec 27846 761 27847
spec 27834 127 27848
= 2669 542
imp 27850 89
all 27851
imp 27852 89
= 22068 3549
imp 27854 89
all 27855
imp 27856 89
imp 123 27857
imp 27853 27858
= 9721 549
imp 27860 89
all 27861
imp 27862 89
+ 27008 1
= 27864 4401
imp 27865 89
all 27866
imp 27867 89
imp 123 27868
imp 27863 27869
all 27870
= 9736 127
imp 27872 89
all 27873
imp 27874 89
+ 27163 1
= 27876 163
imp 27877 89
all 27878
imp 27879 89
imp 123 27880
imp 27875 27881
all 27882
all 27883
spec 172 142 3803
spec 27884 142 27885
spec 27871 1 27886
spec 27859 5 27887
spec 107 142 3803
mp 6861 27888 27889
imp 302 294
spec 221 5 3803
spec 27891 1 27892
mp 215 27893 3803
mp 219 27890 27894
mp 27823 27849 27895
= 3030 1
imp 27897 27832
spec 125 761 3803
spec 27898 127 27899
mp 24335 27900 3803
mp 27819 27896 27901
mp 27791 27817 27902
mp 27684 27789 27903
mp 27679 3803 27904
intro 27905
= 2719 142
imp 27907 89
all 27908
imp 27909 89
spec 27908 1 3803
= 6669 4189
= 4484 4456
= 3549 142
imp 27913 27914
+ 1 27008
= 27916 13
= 27008 5
imp 27917 27918
all 27919
spec 46 1588 3803
spec 27920 127 27921
spec 27915 142 27922
= 3550 1
+ 3030 1588
+ 5891 3549
= 27926 1
* 394 25
* 542 150
= 27929 1
= 27929 2719
refl 27928
law 27932
subst 27931 25 5 3803 27933
subst 27930 1586 4189 3803 27934
= 1 27929
* 542 128
+ 5891 2719
= 27937 27938
* 549 8
+ 4401 4403
= 27940 27941
all 27942
spec 74 394 3803
spec 27943 17 27944
spec 27939 1 27945
subst 27936 27928 27925 27946 27933
subst 27927 27928 4189 27935 27947
= 3550 4484
= 1 5891
refl 3030
law 27951
subst 27950 3030 142 3803 27952
refl 6669
law 27954
subst 27949 142 3030 27953 27955
subst 27924 27925 4189 27948 27956
mp 27912 27923 27957
mp 27676 27911 27958
intro 27959
mp 27910 3803 27960
intro 27961
gen 27962
mp 122 3803 27963
intro 27964
dne 27965
mp 27679 3803 27966
intro 27967
mp 215 27906 27968
intro 27969
dne 27970
mp 27679 3803 27971
intro 27972
gen 27973
mp 27675 3803 27974
intro 27975
dne 27976
mp 8539 3803 27977
intro 27978
gen 27979
mp 271 3803 27980
intro 27981
dne 27982
intro 27983
intro 27984
gen 27985
gen 27986
gen 27987
mp 1568 27672 27988
intro 27989
mp 1543 3803 3803
intro 27991
intro 27992
mp 1545 3803 27993
intro 27994
dne 27995
mp 1542 27996 8618
intro 27997
dne 27998
mp 298 3803 27999
mp 1545 3803 26642
intro 28001
dne 28002
mp 446 3803 28003
imp 527 446
imp 398 28005
all 28006
imp 28007 89
imp 2786 28008
imp 28009 89
imp 28010 89
imp 2806 28011
mp 28010 3803 3803
intro 28013
intro 28014
mp 28012 3803 28015
intro 28016
dne 28017
mp 28007 3803 3803
intro 28019
intro 28020
mp 28009 28018 28021
intro 28022
dne 28023
spec 28006 1 28024
mp 527 28025 3803
mp 446 28026 3803
intro 28027
intro 28028
gen 28029
mp 1549 28004 28030
intro 28031
mp 1552 28000 28032
intro 28033
intro 28034
gen 28035
gen 28036
gen 28037
mp 1559 27990 28038
intro 28039
imp 1514 89
all 28041
imp 28042 89
imp 25689 89
all 28044
imp 28045 89
spec 28044 1 3803
imp 791 25689
imp 766 25714
all 28049
imp 25794 25740
all 28051
all 28052
spec 1518 127 3803
spec 28053 17 28054
spec 28050 5 28055
spec 28048 1 28056
mp 822 28057 3803
mp 1514 28047 28058
intro 28059
mp 28046 3803 28060
intro 28061
gen 28062
mp 1493 3803 28063
intro 28064
dne 28065
mp 28043 3803 28066
intro 28067
gen 28068
mp 1496 26447 28069
intro 28070
dne 28071
mp 1535 3803 28072
intro 28073
= 5 5
imp 206 28075
+ 59 17
= 28077 17
imp 28078 89
all 28079
imp 28080 89
imp 28081 89
imp 201 28082
imp 28083 89
imp 259 28084
imp 28085 89
imp 28076 28086
imp 28087 89
spec 1533 5 3803
intro 6502
mp 28076 3803 28090
mp 28085 28091 26507
intro 28092
mp 28088 28089 28093
intro 28094
mp 1535 3803 28095
intro 28096
mp 207 28074 28097
intro 28098
dne 28099
gen 28100
gen 28101
mp 1537 28040 28102
intro 28103
mp 1502 3803 26536
mp 453 3803 26530
spec 1505 5 3803
mp 821 3803 25809
intro 28108
dne 28109
mp 819 28107 28110
intro 28111
mp 1507 28106 28112
intro 28113
intro 28114
mp 1511 28105 28115
intro 28116
intro 28117
gen 28118
gen 28119
gen 28120
gen 28121
mp 1519 28104 28122
intro 28123
imp 807 89
all 28125
imp 28126 89
imp 25641 89
all 28128
imp 28129 89
+ 20136 5
= 28131 142
imp 28132 89
all 28133
imp 28134 89
imp 28135 89
imp 22523 28136
imp 28137 89
imp 28138 89
all 28139
spec 330 1 3803
spec 329 17 28141
+ 11319 1
= 28143 394
imp 28144 89
imp 7744 28145
imp 28146 89
imp 28147 89
all 28148
imp 28149 89
imp 28150 89
all 28151
imp 28152 89
+ 598 1
= 28154 542
imp 28155 89
imp 7818 28156
imp 28157 89
imp 28158 89
all 28159
imp 28160 89
imp 28161 89
all 28162
imp 28163 89
spec 28162 1 3803
imp 616 28133
imp 28166 89
spec 28148 5 3803
mp 28132 16343 3803
intro 28169
mp 28167 28168 28170
intro 28171
mp 28150 28165 28172
intro 28173
mp 28164 3803 28174
intro 28175
gen 28176
mp 28134 3803 28177
intro 28178
dne 28179
intro 28180
mp 28135 3803 3803
intro 28182
intro 28183
mp 28137 3803 28184
intro 28185
dne 28186
mp 28135 28181 28187
intro 28188
mp 22523 3803 3803
intro 28190
intro 28191
mp 28137 3803 28192
intro 28193
dne 28194
mp 22523 28189 28195
intro 28196
mp 28138 28197 3803
mp 28153 3803 28198
intro 28199
gen 28200
mp 28140 28142 28201
intro 28202
dne 28203
subst 28130 208 5 20152 28204
mp 28127 3803 28205
intro 28206
gen 28207
mp 211 20135 28208
intro 28209
dne 28210
intro 28211
gen 28212
gen 28213
mp 1500 28124 28214
intro 28215
= 319 183
imp 28217 89
all 28218
imp 28219 89
imp 28220 89
imp 317 28221
imp 28222 89
imp 28223 89
all 28224
imp 28225 89
imp 329 28226
all 28227
= 28131 0
imp 28229 89
all 28230
imp 28231 89
imp 28232 89
imp 22523 28233
imp 28234 89
imp 28235 89
all 28236
imp 28237 89
ind 329
+ 58 0
= 28240 0
imp 28241 89
all 28242
imp 28243 89
imp 28244 89
imp 250 28245
imp 28246 89
spec 28236 0 3803
* 208 0
+ 28249 0
= 28250 0
spec 28242 0 3803
* 6 0
+ 28253 0
= 28254 1
mul0 208
law 28256
add0 28249
law 28258
subst 28255 28249 0 28257 28259
mp 28251 28252 28260
intro 28261
mp 28244 21046 28262
intro 28263
mp 28247 28248 28264
intro 28265
mp 28238 28239 28266
+ 601 5
= 28268 313
imp 28269 89
all 28270
imp 28271 89
imp 28272 89
imp 7744 28273
imp 28274 89
imp 28275 89
all 28276
imp 28277 89
mp 323 3803 3803
intro 28279
intro 28280
mp 325 3803 28281
intro 28282
dne 28283
+ 16177 5
= 28285 591
imp 28286 89
all 28287
imp 28288 89
imp 28289 89
imp 7818 28290
imp 28291 89
imp 28292 89
all 28293
imp 28294 89
= 6 313
imp 28296 89
= 14351 591
imp 28298 89
all 28299
imp 28300 89
+ 601 183
= 28302 313
imp 28303 89
all 28304
imp 28305 89
imp 28306 89
imp 28301 28307
imp 28308 89
spec 28293 6 3803
imp 9070 89
imp 28311 23974
imp 6634 28312
spec 225 6 3803
spec 28313 313 28314
mp 9221 28315 3803
mp 28297 28316 3803
mp 28301 3803 28317
+ 318 6
= 28319 183
spec 28304 1 3803
+ 598 183
= 28322 1
s 319
s 16164
= 28325 208
refl 28324
law 28327
subst 28326 319 17 3803 28328
addS 318 5
law 28330
subst 28323 28324 183 28329 28331
mp 28320 28321 28332
intro 28333
mp 28306 28318 28334
intro 28335
mp 28309 28310 28336
intro 28337
mp 28295 3803 28338
intro 28339
+ 601 0
= 28341 313
imp 28342 89
all 28343
imp 28344 89
imp 28345 89
imp 5388 28346
imp 28347 89
spec 28293 0 3803
spec 250 127 3803
mp 5388 3803 28350
* 313 208
+ 28352 0
= 28353 183
spec 28343 208 3803
+ 26341 0
= 28356 1
+ 318 313
= 26188 1
+ 64 1
+ 64 183
= 28360 28361
= 1 591
refl 6
law 28364
subst 21120 6 313 3803 28365
refl 313
law 28367
subst 28363 313 6 28366 28368
+ 58 6
refl 28370
law 28371
subst 28362 6 313 28369 28372
subst 28359 28319 183 28332 28373
mulS 313 1
law 28375
add0 28352
law 28377
subst 28357 28352 28358 28376 28378
subst 28357 28358 183 28374 28379
mp 28354 28355 28380
intro 28381
mp 28345 28351 28382
intro 28383
mp 28348 28349 28384
intro 28385
mp 28295 3803 28386
intro 28387
mp 28297 28340 28388
intro 28389
dne 28390
mp 28295 3803 28391
intro 28392
gen 28393
mp 322 28284 28394
intro 28395
dne 28396
intro 28397
mp 325 3803 16327
intro 28399
dne 28400
mp 317 28398 28401
mp 28278 3803 28402
intro 28403
gen 28404
mp 328 3803 28405
intro 28406
dne 28407
intro 28408
gen 28409
mp 28228 28267 28410
gen 28411
mp 331 28216 28412
intro 28413
gen 26526
mp 251 28414 28415
intro 28416
spec 213 1 3803
mp 207 28418 26505
intro 28419
gen 28420
mp 368 28417 28421
intro 28422
mp 102 3803 25075
mp 92 3803 22601
intro 3803
intro 28426
gen 28427
mp 1484 28425 28428
intro 28429
mp 1487 28424 28430
intro 28431
gen 28432
mp 1491 28423 28433
intro 28434
spec 228 0 7290
mp 1479 28436 3803
mp 112 28437 7311
intro 28438
gen 28439
mp 1481 28435 28440
intro 28441
= 3098 17
imp 28443 89
all 28444
imp 28445 89
spec 2789 845 3803
mp 1135 28447 9138
mp 28446 28448 3803
= 17 3103
imp 28450 89
all 28451
* 845 208
= 28453 5
spec 1183 208 3803
spec 6605 183 6606
= 184 1072
imp 28457 89
all 28458
imp 28459 89
spec 14563 183 14564
+ 127 845
= 28462 1
+ 51 9002
= 1 1072
= 1072 1
+ 9002 51
+ 12776 51
= 28468 1
+ 51 3746
+ 51 3749
= 28471 246
refl 28470
law 28473
subst 28472 3746 9002 12798 28474
+ 12776 1
= 28476 12823
spec 8942 17 8943
spec 28477 51 28478
subst 28469 28470 28464 28475 28479
s 9002
= 1 28468
+ 9002 0
s 28483
+ 12776 0
s 28485
= 28486 208
add0 9002
law 28488
refl 28484
law 28490
subst 28487 28483 9002 28489 28491
addS 9002 0
law 28493
subst 28469 28484 28481 28492 28494
refl 28467
law 28496
subst 28482 28467 28481 28495 28497
= 1072 208
refl 1974
law 28500
subst 28499 183 9002 12811 28501
subst 28466 28481 28467 28498 28502
subst 28466 28467 28464 28480 28503
subst 28465 1974 28464 28504 28501
+ 17 5090
+ 127 5090
= 28507 1
spec 12824 51 12825
subst 28508 28470 28464 28475 28509
= 28462 128
refl 3108
law 28512
subst 28511 845 5090 5103 28513
subst 28463 28506 28464 28510 28514
subst 28463 28464 1974 28505 28515
subst 6634 3108 1974 28516 3803
mp 28460 28461 28517
mp 25284 28456 28518
imp 37 89
imp 6960 5392
imp 665 28521
spec 225 17 3803
spec 28522 5 28523
imp 2029 89
spec 22831 17 22832
mp 28525 28526 3803
mp 132 28524 28527
subst 1501 17 5 3803 7381
mp 1714 3803 28529
intro 28530
mp 28520 28528 28531
mp 5259 28519 28532
subst 1399 5 183 28533 6502
= 1 313
refl 183
law 28536
subst 28535 183 9002 12811 28537
subst 12799 9002 183 28538 12798
subst 12799 183 5 28534 28539
= 8833 8966
subst 1501 17 3103 3803 7381
+ 51 3417
+ 51 28543
+ 3103 51
+ 1175 51
= 1 28546
= 28546 1
+ 28543 51
= 8895 1
+ 3417 51
+ 51 28551
= 8900 246
= 8899 1
+ 1 246
spec 18362 1 18364
+ 1 8966
= 8916 8
refl 28557
law 28559
subst 28558 8966 246 19408 28560
+ 4308 1
+ 5 8
= 28562 28563
spec 22 1 16915
spec 28564 51 28565
subst 28554 28557 28555 28561 28566
subst 28554 28555 28543 28556 28567
refl 28552
law 28569
subst 28553 28551 28543 28568 28570
+ 8891 1
+ 51 28562
= 28572 28573
spec 8942 3417 8943
spec 28574 51 28575
subst 28550 28552 28544 28571 28576
= 28546 8966
= 1175 8966
refl 3103
law 28580
subst 28579 1111 3417 7257 28581
subst 8852 28551 28543 28568 28582
refl 28545
law 28584
subst 28578 3103 28543 28583 28585
subst 28548 28549 28544 28577 28586
subst 28547 28545 28544 28587 28585
* 5090 246
= 9001 1
+ 246 246
= 9005 1
+ 51 28555
= 9008 246
refl 28593
law 28595
subst 28594 28555 28543 28556 28596
spec 8941 246 19403
subst 28592 28593 28544 28597 28598
+ 9044 9044
= 9021 1
+ 246 9044
= 9025 8939
refl 28602
law 28604
subst 28603 9044 246 20577 28605
+ 1 9020
= 9021 28607
refl 28600
law 28609
subst 28608 9044 246 20577 28610
subst 28601 28602 28591 28606 28611
spec 7243 246 7250
subst 28590 28600 28591 28612 28613
subst 28590 28591 28544 28599 28614
* 5090 208
= 9067 7224
refl 28616
law 28618
subst 28617 208 246 19424 28619
= 8833 20591
refl 28453
law 28622
subst 28621 845 5090 5103 28623
subst 8834 28616 28589 28620 28624
subst 8834 28589 28544 28615 28625
subst 8834 28544 28545 28588 28626
subst 28541 3103 17 28542 28627
subst 8834 3746 5 28540 28628
mp 28454 28455 28629
intro 28630
mp 1185 3803 28631
intro 28632
gen 28633
mp 28452 3803 28634
intro 28635
dne 28636
mp 1115 8832 28637
mp 446 28638 3803
mp 5134 28449 28639
mp 89 3803 28640
intro 28641
subst 527 1 5 3803 3803
mp 2786 3803 28643
mp 89 3803 28644
intro 28645
mp 1321 28642 28646
intro 28647
dne 28648
mp 89 3803 28649
intro 28650
mp 446 8591 3803
mp 89 3803 28652
intro 28653
mp 1349 28651 28654
intro 28655
dne 28656
intro 28657
intro 28658
intro 28659
gen 28660
intro 28661
intro 28662
intro 28663
intro 28664
gen 28665
gen 28666
mp 3121 28442 28667
intro 28668
mp 201 3803 26419
intro 28670
dne 28671
intro 28672
gen 28673
gen 28674
mp 1163 28669 28675
intro 28676
mp 219 24147 27894
imp 768 136
spec 125 5 3803
spec 28679 1 28680
subst 1205 1 5 3803 5198
mp 119 28681 28682
mp 123 3803 28683
intro 28684
mp 1321 28678 28685
intro 28686
gen 28687
gen 28688
mp 590 28677 28689
intro 28690
imp 760 2787
imp 1120 28692
spec 28693 1 3803
mp 1120 28694 3803
mp 786 28695 3803
mp 446 28696 8598
intro 28697
intro 28698
intro 28699
gen 28700
intro 28701
intro 28702
gen 28703
gen 28704
gen 28705
mp 3097 28691 28706
intro 28707
subst 446 1 845 9170 3803
mp 1185 3803 28709
intro 28710
intro 28711
intro 28712
gen 28713
intro 28714
gen 28715
mp 1131 28708 28716
intro 28717
+ 3746 1
= 28719 3718
imp 28720 89
all 28721
imp 28722 89
= 4467 18
imp 28724 89
all 28725
imp 28726 89
imp 28727 2503
all 28728
spec 181 5 3803
spec 28729 1 28730
spec 179 51 28731
= 184 3718
imp 28733 89
all 28734
imp 28735 89
= 28719 183
imp 28737 89
all 28738
imp 28739 89
+ 3749 1
= 28741 313
imp 28742 89
all 28743
imp 28744 89
= 28741 5
imp 28746 89
all 28747
imp 28748 89
imp 6634 28749
imp 28745 28750
+ 3831 1
= 28752 17
imp 28753 89
all 28754
imp 28755 89
= 28752 5
imp 28757 89
all 28758
imp 28759 89
imp 123 28760
imp 28756 28761
all 28762
spec 140 3718 3803
spec 28763 6 28764
spec 28751 8966 28765
= 3718 6
imp 9071 28749
spec 125 3718 3803
spec 28768 6 28769
subst 21120 6 7244 9084 28365
subst 9071 7244 6 28771 8919
mp 28767 28770 28772
mp 28740 28766 28773
= 7 3718
imp 28775 89
all 28776
imp 28777 89
spec 23025 8966 23026
mp 188 28779 3803
= 208 8966
spec 23516 8966 23517
subst 19409 8966 246 19408 19422
subst 19406 246 8966 28783 19424
mp 28781 28782 28784
mp 28778 28780 28785
mp 28736 28774 28786
mp 28723 28732 28787
intro 28788
gen 28789
gen 28790
mp 283 28718 28791
intro 28792
mp 781 11157 22486
intro 28794
mp 206 28795 7313
intro 28796
mp 5173 7312 28797
mp 259 22541 28798
mp 10952 28799 22545
mp 1120 8589 28800
mp 409 28801 24149
mp 446 28802 8598
intro 28803
dne 28804
intro 28805
intro 28806
gen 28807
mp 1208 8588 28808
intro 28809
intro 28810
intro 28811
intro 28812
gen 28813
gen 28814
mp 3086 28793 28815
intro 28816
= 12721 17
spec 27677 59 3803
* 394 69
= 28820 1
* 3030 5
= 28822 1
= 28822 64
refl 12720
law 28825
subst 28824 761 127 3803 28826
subst 28823 268 17 3803 28827
= 1 28822
spec 24382 1 24383
subst 28829 12720 12721 28830 28826
subst 28821 12720 17 28828 28831
mp 28818 28819 28832
intro 28833
mp 27679 3803 28834
intro 28835
gen 28836
mp 271 3803 28837
intro 28838
dne 28839
mp 8539 3803 28840
intro 28841
gen 28842
mp 271 3803 28843
intro 28844
dne 28845
intro 28846
intro 28847
gen 28848
gen 28849
gen 28850
mp 1159 28817 28851
intro 28852
all 829
imp 28854 89
= 128 163
imp 28856 89
all 28857
imp 28858 89
= 143 161
imp 28860 89
all 28861
imp 28862 89
= 162 5
imp 28864 89
all 28865
imp 28866 89
imp 28867 665
imp 28863 28868
spec 15338 70 15339
spec 28869 5 28870
= 143 761
imp 28872 89
all 28873
imp 28874 89
imp 259 28875
spec 289 17 3803
spec 28876 1 28877
mp 259 28878 7316
mp 28859 28871 28879
imp 26794 28867
spec 125 70 3803
spec 28881 5 28882
mp 839 28883 3803
mp 28855 28880 28884
intro 28885
= 163 268
subst 28887 1 0 3803 21467
subst 26794 5816 0 25671 28888
subst 768 70 0 28889 26807
mp 781 3803 28890
intro 28891
mp 207 28886 28892
mp 132 3803 28893
intro 28894
gen 28895
mp 943 3803 28896
intro 28897
dne 28898
intro 28899
intro 28900
gen 28901
gen 28902
mp 1348 28853 28903
intro 28904
+ 16968 1
= 28906 69
imp 28907 89
all 28908
imp 28909 89
= 25 16968
imp 28911 89
all 28912
imp 28913 89
= 128 17748
imp 28915 89
all 28916
imp 28917 89
+ 17748 1
= 28919 5
imp 28920 89
all 28921
imp 28922 89
imp 28923 136
imp 28918 28924
spec 6789 16965 6790
spec 28925 59 28926
= 5 16965
spec 28679 16965 28680
= 1 16968
refl 16965
law 28931
subst 28930 16965 5 12497 28932
mp 28928 28929 28933
mp 28914 28927 28934
= 28919 163
imp 28936 89
all 28937
imp 28938 89
imp 259 28939
imp 6843 28940
= 162 761
imp 28942 89
all 28943
imp 28944 89
imp 123 28945
imp 6847 28946
all 28947
spec 23188 5 23189
spec 28948 51 28949
spec 28941 1 28950
mp 9196 28951 9198
mp 259 28952 3803
mp 28910 28935 28953
intro 28954
gen 28955
gen 28956
mp 290 28905 28957
intro 28958
subst 22190 48 5 3803 22187
subst 768 48 0 6526 28960
mp 781 3803 28961
intro 28962
gen 28963
mp 1336 3803 28964
intro 28965
dne 28966
intro 28967
gen 28968
mp 1339 28959 28969
intro 28970
mp 2931 3803 3803
mp 3078 28972 3803
intro 28973
mp 3081 28971 28974
intro 28975
mp 2955 3803 3803
mp 2964 3803 3803
mp 3046 3803 3803
mp 3069 28979 3803
intro 28980
mp 3072 28978 28981
intro 28982
mp 3075 28977 28983
intro 28984
mp 3078 28976 28985
intro 28986
imp 8539 89
imp 3056 28988
imp 28988 3056
imp 28990 89
imp 28989 28991
imp 1204 5345
imp 1777 28993
all 28994
imp 28995 89
imp 2424 28996
imp 28997 89
imp 24502 2462
imp 2462 24502
imp 29000 89
imp 28999 29001
imp 29002 89
imp 28998 29003
spec 2942 127 3803
spec 29004 5 29005
mp 3053 29006 3803
mp 28990 3803 3803
intro 29008
intro 29009
mp 28992 29007 29010
intro 29011
dne 29012
imp 1154 2461
imp 27679 29014
imp 944 2762
imp 7848 29016
all 29017
spec 1158 127 3803
spec 29018 5 29019
spec 29015 17 29020
mp 8539 29021 3803
mp 2786 29022 3803
mp 1645 3803 29023
intro 29024
mp 28988 29013 29025
mp 3056 3803 29026
imp 3058 2603
imp 2603 3058
imp 29029 89
imp 29028 29030
spec 29004 1 29005
mp 3053 29032 3803
mp 29029 3803 3803
intro 29034
intro 29035
mp 29031 29033 29036
intro 29037
dne 29038
spec 29018 1 29019
spec 24917 17 29040
mp 2602 29041 3803
imp 811 2783
imp 1773 29043
spec 10539 17 10540
spec 29044 1 29045
mp 2786 29046 3803
mp 1682 29047 3803
subst 8090 59 17 29048 8535
mp 23069 23070 29049
intro 29050
mp 446 29042 29051
mp 1645 3803 29052
intro 29053
mp 2603 29039 29054
mp 3058 29027 29055
intro 29056
intro 29057
intro 29058
intro 29059
intro 29060
gen 29061
gen 29062
gen 29063
gen 29064
mp 3069 28987 29065
intro 29066
= 17 5891
= 235 24342
* 5913 208
= 7386 29070
= 127 5913
imp 29071 29072
spec 7392 5891 7393
spec 29073 1 29074
* 5913 1
= 268 29076
= 2086 1
* 5891 142
= 2326 1
= 22268 1
* 542 751
* 549 21424
= 29083 1
* 127 14088
* 5913 394
= 1 29086
= 29086 1
* 11545 142
* 24829 394
= 29090 1
* 127 3007
* 142 3012
= 29093 1620
spec 19973 142 19974
refl 29092
law 29096
subst 29094 3007 14088 29095 29097
* 24829 1
* 142 4403
= 29099 29100
spec 12726 542 12727
spec 29101 142 29102
subst 29091 29092 29085 29098 29103
= 29086 4429
spec 19973 127 19974
refl 29079
law 29107
subst 29105 5891 11545 29106 29108
subst 29088 29089 29085 29104 29109
subst 29087 29079 29085 29110 29108
* 542 7397
* 549 16811
= 29113 1
* 549 1620
= 29076 29115
spec 19986 127 19987
spec 29116 142 29117
subst 29087 29079 29112 29118 29108
subst 29114 29079 29089 29109 29119
subst 29114 29089 29092 29103 29120
subst 29114 29092 29085 29098 29121
= 29083 4403
refl 29082
law 29124
subst 29123 751 7397 24357 29125
subst 29084 29112 29085 29122 29126
subst 29084 29085 29079 29111 29127
= 22268 4403
imp 25848 89
all 29130
imp 29131 89
imp 3523 29132
imp 29133 89
imp 2676 29134
imp 29135 89
= 2719 549
imp 29137 89
all 29138
imp 29139 89
imp 5901 89
all 29141
imp 29142 89
imp 5615 29143
imp 29144 89
imp 22080 29145
imp 29146 89
imp 29147 24987
imp 29140 29148
imp 5663 206
= 5923 17
imp 29151 89
imp 5922 29152
imp 29153 89
imp 29154 89
all 29155
imp 29156 89
imp 5668 29157
imp 29158 89
imp 29150 29159
imp 29160 89
imp 29161 2759
imp 7981 29162
all 29163
spec 843 142 3803
spec 29164 394 29165
spec 29149 127 29166
mp 24990 29167 3803
mp 29136 29168 3803
subst 24358 751 394 29169 24360
refl 2993
law 29171
subst 29129 394 751 29170 29172
subst 29081 29082 29079 29128 29173
= 22042 22268
imp 29175 89
imp 5632 29176
imp 29177 89
imp 29178 89
all 29179
imp 29180 89
imp 3523 29181
imp 29182 89
imp 22041 29183
imp 29184 89
= 1588 22268
imp 29186 89
all 29187
imp 29188 89
* 720 549
= 2719 29190
imp 29191 89
all 29192
imp 29193 89
= 5897 29190
imp 29195 89
imp 5685 29196
imp 29197 89
imp 29198 89
all 29199
imp 29200 89
imp 5615 29201
imp 29202 89
imp 22080 29203
imp 29204 89
imp 29205 29186
imp 29194 29206
spec 29164 2993 29165
spec 29207 17 29208
= 2719 22268
imp 29210 89
all 29211
imp 29212 89
imp 7882 2762
imp 29140 29214
imp 944 7882
imp 7981 29216
all 29217
spec 1158 142 3803
spec 29218 394 29219
spec 29215 2993 29220
mp 24990 29221 3803
= 16828 2993
spec 29211 542 3803
= 1 22268
spec 19973 394 19974
subst 29225 2993 16828 29226 29172
mp 29223 29224 29227
intro 29228
mp 29213 29222 29229
mp 29189 29209 29230
mp 29185 29231 3803
subst 29080 2993 29079 29174 29232
= 1 2326
refl 161
law 29235
subst 29234 161 945 25114 29236
subst 29078 161 29079 29233 29237
subst 29077 142 208 3803 29238
mp 29069 29075 29239
mp 29068 3803 29240
intro 29241
gen 29242
mp 24319 25093 29243
intro 29244
dne 29245
mp 3031 3803 29246
= 3007 208
imp 29248 89
all 29249
imp 3005 89
spec 213 2326 3803
= 0 2326
spec 5174 2326 5175
= 246 4401
imp 29255 89
all 29256
imp 29257 89
imp 259 29258
imp 5668 29259
spec 266 394 3803
spec 29260 127 29261
= 0 394
imp 29263 89
= 2 542
imp 29265 89
all 29266
imp 29267 89
spec 6031 394 6032
spec 112 394 3803
mp 29268 29269 29270
spec 5174 394 5175
spec 8771 394 8772
mp 3400 29273 8774
mp 2717 3803 3803
intro 29275
intro 29276
mp 2974 3803 29277
intro 29278
dne 29279
mp 2717 29274 29280
mp 5615 29272 29281
subst 2969 394 0 3803 8434
mp 29263 29282 29283
intro 29284
subst 206 0 394 3803 5808
mp 5609 29285 29286
intro 29287
mp 29264 29271 29288
mp 5615 29262 29289
mp 389 29290 6039
mp 3011 29254 29291
= 1 3007
refl 2326
law 29294
subst 29293 2326 0 3803 29295
mp 29253 29292 29296
intro 29297
mp 29251 29252 29298
= 236 7386
= 235 7389
imp 29301 5533
= 7386 236
imp 29303 767
all 29304
spec 244 5 3803
spec 29305 127 29306
spec 29302 1 29307
= 70 1620
* 17 3012
= 29310 1
* 3012 17
= 29312 1
= 1 29093
subst 29314 29092 29085 29098 29097
subst 29084 29085 29092 29315 29127
subst 29081 29082 29092 29316 29173
= 3007 0
imp 29318 781
= 246 3012
imp 29320 89
all 29321
imp 29322 89
* 720 542
= 7 29324
imp 29325 89
all 29326
imp 29327 89
+ 29312 1
= 29329 22268
imp 29330 89
imp 29328 29331
imp 29332 89
imp 29333 89
all 29334
imp 29335 89
imp 29323 29336
imp 29337 89
imp 29319 29338
imp 29339 89
* 3012 1
= 29341 22268
imp 29342 89
all 29343
imp 29344 89
* 29324 1
= 29346 29190
imp 29347 89
all 29348
imp 29349 89
= 3012 0
imp 29351 206
= 246 29324
imp 29353 89
all 29354
imp 29355 89
* 896 549
= 7 29357
imp 29358 89
all 29359
imp 29360 89
* 29324 5
+ 29362 1
= 29363 29190
imp 29364 89
imp 29361 29365
imp 29366 89
imp 29367 89
all 29368
imp 29369 89
imp 29356 29370
imp 29371 89
imp 29352 29372
imp 29373 89
imp 29374 29342
imp 29350 29375
* 29357 1
= 29377 17
imp 29378 89
all 29379
imp 29380 89
= 29324 0
imp 29382 206
= 246 29357
imp 29384 89
all 29385
imp 29386 89
* 903 720
= 7 29388
imp 29389 89
all 29390
imp 29391 89
* 29357 5
+ 29393 1
= 29394 17
imp 29395 89
imp 29392 29396
imp 29397 89
imp 29398 89
all 29399
imp 29400 89
imp 29387 29401
imp 29402 89
imp 29383 29403
imp 29404 89
= 29346 5
imp 29405 29406
imp 29381 29407
all 29408
spec 843 3007 3803
spec 29409 2993 29410
spec 29376 5 29411
= 29346 5698
imp 29413 89
all 29414
imp 29415 89
imp 2762 29416
* 896 17
* 29418 1
= 29419 6195
imp 29420 89
all 29421
imp 29422 89
imp 944 29423
all 29424
spec 1758 542 3803
spec 29425 142 29426
spec 29417 394 29427
mp 24990 29428 3803
mp 29345 29412 29429
mp 29340 29430 3803
subst 29313 2993 29092 29317 29431
* 5 14088
= 1 29312
* 14088 5
* 14115 17
= 29436 1
* 394 4506
= 29438 1
* 12708 542
spec 24371 542 24372
* 3030 549
= 29442 12605
refl 12695
law 29444
subst 29443 761 12708 24376 29445
= 1 29442
spec 24382 542 24383
subst 29447 12695 12698 29448 29445
subst 29439 12695 29440 29446 29449
subst 29439 29440 29433 29441 29450
* 142 3549
* 394 27008
= 29453 1588
refl 29452
law 29455
subst 29454 3549 2126 27011 29456
* 14115 1
* 394 4403
= 29458 29459
spec 17442 542 17443
spec 29460 5 29461
subst 29437 29452 12698 29457 29462
subst 29437 12698 29433 29451 29463
= 29312 2552
refl 3017
law 29466
subst 29465 3007 14088 29095 29467
subst 29313 29435 29433 29464 29468
subst 29434 3017 29433 29469 29467
= 29310 70
* 5 3007
refl 29472
law 29473
subst 29471 3007 14088 29095 29474
subst 29311 29433 3017 29470 29475
subst 29311 3017 29092 29432 29476
subst 29309 3007 208 3803 29477
mp 29300 29308 29478
mp 3518 3803 29479
intro 29480
gen 29481
mp 29250 29299 29482
intro 29483
dne 29484
mp 1399 29247 29485
intro 29486
intro 29487
intro 29488
intro 29489
intro 29490
intro 29491
intro 29492
gen 29493
gen 29494
gen 29495
gen 29496
gen 29497
gen 29498
mp 3046 29067 29499
intro 29500
mp 267 29501 21268
intro 29502
intro 29048
mp 2956 3803 29504
spec 2784 1 3803
mp 295 29506 3803
intro 29507
intro 29508
mp 2957 29505 29509
intro 29510
intro 29511
gen 29512
gen 29513
gen 29514
mp 2964 29503 29515
intro 29516
mp 844 29517 22212
intro 29518
mp 817 29519 22363
intro 29520
imp 3058 8487
spec 2933 17 3803
spec 29522 1 29523
imp 3123 2648
imp 2648 3123
imp 29526 89
imp 29525 29527
imp 29031 89
imp 3053 29529
spec 2942 17 3803
spec 29530 1 29531
mp 1867 29532 3803
mp 29526 3803 3803
intro 29534
intro 29535
mp 29528 29533 29536
intro 29537
dne 29538
mp 2648 29539 3803
mp 3123 29524 29540
mp 1848 24619 29541
mp 24618 29542 24623
intro 29543
dne 29544
mp 1799 29545 24627
mp 298 3803 29546
intro 29547
dne 29548
intro 29549
mp 2950 3803 29550
intro 29551
= 17 1620
imp 29553 2787
imp 29554 89
imp 29555 89
all 29556
imp 29557 89
spec 29556 1 3803
mp 2944 3803 25028
= 12720 751
imp 29561 89
all 29562
imp 29563 89
spec 25019 17 25025
mp 2560 29565 24333
subst 24496 5 268 25028 3803
mp 29564 29566 29567
mp 446 29560 29568
intro 29569
mp 2946 29559 29570
intro 29571
mp 29558 3803 29572
intro 29573
gen 29574
mp 1153 3803 29575
intro 29576
dne 29577
intro 29578
mp 2950 3803 29579
intro 29580
mp 2648 29552 29581
intro 29582
dne 29583
intro 29584
intro 29585
gen 29586
gen 29587
gen 29588
mp 2955 29521 29589
intro 29590
mp 2943 29591 24486
intro 29592
mp 2934 29593 24612
intro 29594
mp 1845 29595 24763
intro 29596
mp 280 29597 24796
intro 29598
mp 1829 29599 24814
intro 29600
mp 1810 29601 24818
intro 29602
mp 1807 29603 25089
intro 29604
mp 1765 29605 25174
intro 29606
mp 1759 29607 25256
intro 29608
mp 1159 29609 28851
intro 29610
mp 1750 29611 25278
intro 29612
mp 1748 29613 25512
intro 29614
mp 1741 29615 25634
intro 29616
mp 1712 29617 25782
intro 29618
mp 1700 29619 25836
intro 29620
mp 1694 29621 25897
intro 29622
mp 779 29623 26109
intro 29624
mp 612 29625 26431
intro 29626
mp 590 29627 28689
intro 29628
mp 1687 29629 26518
intro 29630
mp 827 29631 26548
intro 29632
mp 1677 29633 26775
intro 29634
mp 1654 29635 26827
intro 29636
mp 1651 29637 27097
intro 29638
mp 1641 29639 27127
intro 29640
mp 1618 29641 27567
intro 29642
mp 1585 29643 27640
intro 29644
mp 1573 29645 27670
intro 29646
mp 1568 29647 27988
intro 29648
mp 1559 29649 28038
intro 29650
mp 283 29651 28791
intro 29652
mp 1537 29653 28102
intro 29654
mp 1519 29655 28122
intro 29656
mp 1500 29657 28214
intro 29658
mp 331 29659 28412
intro 29660
mp 251 29661 28415
intro 29662
mp 368 29663 28421
intro 29664
mp 1491 29665 28433
intro 29666
mp 1481 29667 28440
intro 29668
mp 2125 3803 3803
mp 2782 3803 3803
mp 2843 3803 3803
mp 2892 29672 3803
intro 29673
mp 2895 29671 29674
intro 29675
mp 2898 29670 29676
intro 29677
mp 2901 7351 29678
intro 29679
mp 2904 7350 29680
intro 29681
mp 2907 7349 29682
intro 29683
mp 2910 7348 29684
intro 29685
mp 2913 7347 29686
intro 29687
mp 2916 7346 29688
intro 29689
mp 2919 7345 29690
intro 29691
mp 2922 7344 29692
intro 29693
mp 2925 7343 29694
intro 29695
mp 2928 7342 29696
intro 29697
mp 2931 29669 29698
intro 29699
imp 10209 123
imp 7643 29701
imp 5538 29702
all 29703
all 29704
all 29705
imp 5632 29706
all 29707
= 695 14929
imp 29709 89
all 29710
imp 29711 89
+ 14934 127
= 720 29713
imp 29714 89
all 29715
imp 29716 89
imp 29717 89
imp 29712 29718
imp 29719 89
imp 7467 136
imp 29720 29721
imp 23788 29722
= 184 18718
imp 29724 89
all 29725
imp 29726 89
* 1 18718
+ 29728 17
= 896 29729
imp 29730 89
all 29731
imp 29732 89
imp 29733 89
imp 29727 29734
imp 29735 89
= 7 9968
imp 29737 89
all 29738
imp 29739 89
+ 9973 5
= 896 29741
imp 29742 89
all 29743
imp 29744 89
imp 29745 89
imp 29740 29746
imp 29747 89
imp 29748 123
imp 29736 29749
imp 23798 29750
all 29751
imp 9338 123
imp 912 29753
imp 895 29754
all 29755
all 29756
spec 29707 17 3803
mp 750 29758 3803
spec 29757 127 29759
spec 29752 5 29760
spec 29723 1 29761
mp 1294 29762 3803
mp 2858 29763 3803
mp 1068 29764 3803
intro 29765
+ 14575 1
= 29767 542
imp 29768 89
all 29769
imp 29770 89
= 695 591
imp 29772 89
all 29773
imp 29774 89
= 7 8038
imp 29776 89
all 29777
imp 29778 89
+ 8043 5
= 949 29780
imp 29781 89
all 29782
imp 29783 89
imp 29784 89
imp 29779 29785
imp 29786 89
imp 29787 123
imp 7643 29788
imp 29775 29789
all 29790
all 29791
all 29792
imp 29771 29793
imp 29707 29794
all 29795
imp 7625 123
imp 912 29797
imp 9256 29798
all 29799
all 29800
all 29801
imp 3523 29802
ind 29707
= 592 0
imp 29805 89
all 29806
imp 29807 89
imp 112 5392
imp 29808 29809
spec 22954 0 22955
spec 29810 17 29811
mp 9256 29812 3803
mp 5404 29813 5408
mp 23344 23345 29814
intro 29815
dne 29816
intro 29817
intro 29818
intro 29819
gen 29820
gen 29821
gen 29822
intro 29823
mp 29803 29804 29824
imp 7878 89
all 29826
imp 9707 89
all 29828
imp 29829 89
= 8131 348
imp 29831 89
all 29832
imp 29833 89
imp 29834 89
imp 337 29835
imp 29836 89
imp 29837 89
all 29838
imp 29839 89
all 29840
spec 365 903 3803
spec 29841 896 29842
spec 29830 127 29843
= 127 142
imp 29845 89
spec 6788 5 21167
* 591 949
s 29848
= 695 29849
imp 29850 89
all 29851
imp 29852 89
* 1 29849
+ 29854 127
= 956 29855
imp 29856 89
all 29857
imp 29858 89
imp 29859 89
imp 29853 29860
imp 29861 89
* 593 956
s 29863
= 592 29864
imp 29865 89
all 29866
imp 29867 89
* 1 29864
+ 29869 142
= 8100 29870
imp 29871 89
all 29872
imp 29873 89
imp 29874 89
imp 29868 29875
imp 29876 89
= 7 8235
imp 29878 89
all 29879
imp 29880 89
+ 8240 5
= 8100 29882
imp 29883 89
all 29884
imp 29885 89
imp 29886 89
imp 29881 29887
imp 29888 89
imp 29889 665
imp 29877 29890
imp 5869 29891
* 2078 8100
s 29893
= 184 29894
imp 29895 89
all 29896
imp 29897 89
* 1 29894
+ 29899 17
= 8131 29900
imp 29901 89
all 29902
imp 29903 89
imp 29904 89
imp 29898 29905
imp 29906 89
= 7 10339
imp 29908 89
all 29909
imp 29910 89
+ 10344 5
= 8131 29912
imp 29913 89
all 29914
imp 29915 89
imp 29916 89
imp 29911 29917
imp 29918 89
imp 29919 123
imp 29907 29920
imp 5890 29921
all 29922
= 7 10572
imp 29924 89
all 29925
imp 29926 89
+ 10577 5
= 8157 29928
imp 29929 89
all 29930
imp 29931 89
imp 29932 89
imp 29927 29933
imp 29934 89
imp 29935 123
imp 9446 29936
imp 5912 29937
all 29938
all 29939
= 5865 903
imp 29941 89
all 29942
imp 29943 89
imp 22871 22871
imp 13799 29945
= 7819 17
imp 29947 89
all 29948
imp 29949 89
imp 123 9729
imp 29950 29951
all 29952
spec 140 591 3803
spec 29953 591 29954
spec 29946 896 29955
mp 13795 29956 13833
+ 948 1
= 29958 903
imp 29959 89
all 29960
imp 29961 89
= 5865 948
imp 29963 89
all 29964
imp 29965 89
= 5886 8093
imp 29967 89
all 29968
imp 29969 89
+ 8093 1
= 29971 5
imp 29972 89
all 29973
imp 29974 89
imp 29975 22871
imp 29970 29976
spec 29953 2089 29954
spec 29977 896 29978
spec 117 591 3803
mp 29966 29979 29980
mp 29962 29981 3803
mp 29944 29957 29982
mp 29944 3803 29983
spec 29940 127 29984
spec 29923 17 29985
spec 29892 1 29986
spec 9764 142 9765
spec 9775 142 9776
mp 597 29989 3803
mp 23169 29988 29990
mp 29846 29991 3803
mp 5859 29987 29992
mp 29862 29993 3803
mp 7878 29994 3803
mp 136 29847 29995
= 184 951
imp 29997 89
all 29998
imp 29999 89
+ 957 17
= 956 30001
imp 30002 89
all 30003
imp 30004 89
imp 30005 89
imp 30000 30006
imp 30007 89
= 29971 949
imp 30009 89
all 30010
imp 30011 89
imp 8121 123
imp 8248 30013
imp 30012 30014
+ 9371 1
= 30016 956
imp 30017 89
all 30018
imp 30019 89
= 7 10217
imp 30021 89
all 30022
imp 30023 89
+ 10222 5
= 8131 30025
imp 30026 89
all 30027
imp 30028 89
imp 30029 89
imp 30024 30030
imp 30031 89
imp 30032 123
imp 10352 30033
imp 30020 30034
all 30035
= 1273 8100
imp 30037 89
all 30038
imp 30039 89
= 7 9626
imp 30041 89
all 30042
imp 30043 89
+ 9631 5
= 8157 30045
imp 30046 89
all 30047
imp 30048 89
imp 30049 89
imp 30044 30050
imp 30051 89
imp 30052 123
imp 9446 30053
imp 30040 30054
all 30055
all 30056
spec 30057 142 3803
spec 30036 1 30058
spec 30015 5 30059
mp 29962 30060 3803
mp 7878 30061 3803
mp 30008 30062 3803
mp 219 29996 30063
mp 132 3803 30064
intro 30065
= 592 8235
imp 30067 89
all 30068
imp 30069 89
+ 8240 142
= 8100 30071
imp 30072 89
all 30073
imp 30074 89
imp 30075 89
imp 30070 30076
imp 30077 89
imp 29889 6959
imp 30078 30079
imp 29919 119
imp 10352 30081
all 30082
spec 9462 142 9484
spec 30083 17 30084
spec 30080 1 30085
* 6 956
s 30087
= 592 30088
imp 30089 89
all 30090
imp 30091 89
* 1 30088
+ 30093 142
= 8100 30094
imp 30095 89
all 30096
imp 30097 89
imp 30098 89
imp 30092 30099
imp 30100 89
subst 30101 127 142 3803 3803
mp 8197 30086 30102
mp 7878 30103 3803
subst 1501 17 1 30104 7381
subst 294 1 17 30105 30063
mp 132 3803 30106
intro 30107
mp 29846 30066 30108
intro 30109
dne 30110
mp 132 3803 30111
intro 30112
gen 30113
mp 29827 29844 30114
intro 30115
dne 30116
intro 30117
intro 30118
intro 30119
gen 30120
gen 30121
gen 30122
intro 30123
intro 30124
gen 30125
mp 29796 29825 30126
mp 29708 29766 30127
intro 30128
intro 30129
intro 30130
intro 30131
intro 30132
gen 30133
gen 30134
gen 30135
gen 30136
gen 30137
gen 30138
gen 30139
mp 2892 29700 30140
intro 30141
imp 1777 89
imp 786 30143
imp 1120 30144
all 30145
imp 30146 89
imp 1769 30147
imp 30148 89
imp 30149 89
imp 1861 30150
imp 30151 89
imp 398 136
imp 1120 30153
imp 30152 30154
imp 2968 89
imp 453 30156
imp 1120 30157
all 30158
imp 30159 89
imp 26737 30160
imp 30161 89
imp 30162 89
imp 1221 30163
imp 30164 89
imp 1777 123
imp 1120 30166
imp 30165 30167
all 30168
spec 2801 127 3803
spec 30169 5 30170
spec 30155 1 30171
mp 2816 30172 3803
mp 1120 30173 3803
imp 2602 944
imp 2806 30175
spec 1157 17 8594
spec 30176 127 30177
mp 446 30178 3803
spec 1771 5 3803
= 800 394
imp 30181 89
imp 786 30182
imp 30183 89
imp 30184 89
all 30185
imp 30186 89
imp 523 30187
imp 30188 89
imp 799 30189
imp 30190 89
imp 30191 2803
imp 1769 30192
spec 10539 127 10540
spec 30193 17 30194
mp 2806 30195 3803
mp 2836 30196 3803
subst 23201 1069 127 30197 19071
mp 3146 30180 30198
intro 30199
mp 1773 30179 30200
mp 527 30174 30201
intro 30202
mp 2819 3803 3803
intro 30204
intro 30205
mp 2821 3803 30206
intro 30207
dne 30208
mp 2819 30203 30209
intro 30210
mp 2821 3803 26642
intro 30212
dne 30213
mp 446 30211 30214
intro 30215
mp 2822 3803 3803
intro 30217
intro 30218
mp 2824 3803 30219
intro 30220
dne 30221
mp 2822 30216 30222
intro 30223
mp 2824 3803 8633
intro 30225
dne 30226
mp 1120 30224 30227
intro 30228
mp 2825 30229 3803
intro 30230
mp 2810 3803 3803
intro 30232
intro 30233
mp 2812 3803 30234
intro 30235
dne 30236
mp 2810 30231 30237
intro 30238
mp 2806 3803 3803
intro 30240
intro 30241
mp 2812 3803 30242
intro 30243
dne 30244
mp 2806 30239 30245
intro 30246
mp 2813 3803 3803
intro 30248
intro 30249
mp 2815 3803 30250
intro 30251
dne 30252
mp 2813 30247 30253
intro 30254
mp 2815 3803 21993
intro 30256
dne 30257
mp 1221 30255 30258
intro 30259
mp 2816 30260 3803
intro 30261
intro 30262
intro 30263
gen 30264
gen 30265
gen 30266
gen 30267
mp 2843 30142 30268
intro 30269
intro 28652
mp 1349 23340 30271
intro 30272
mp 2790 3803 3803
intro 30274
intro 30275
mp 2792 3803 30276
intro 30277
dne 30278
mp 2790 30273 30279
intro 30280
mp 2786 3803 3803
intro 30282
intro 30283
mp 2792 3803 30284
intro 30285
dne 30286
mp 2786 30281 30287
intro 30288
mp 2793 3803 3803
intro 30290
intro 30291
mp 2795 3803 30292
intro 30293
dne 30294
mp 2793 30289 30295
intro 30296
mp 2795 3803 21993
intro 30298
dne 30299
mp 1221 30297 30300
intro 30301
mp 2796 30302 3803
intro 30303
intro 30304
intro 30305
gen 30306
gen 30307
gen 30308
mp 2802 30270 30309
intro 30310
imp 2673 89
imp 15081 5880
imp 6851 30313
spec 229 127 3803
spec 30314 5 30315
imp 2706 1777
all 30317
imp 30318 2503
imp 2503 30318
imp 30320 89
imp 30319 30321
imp 2751 2752
all 30323
imp 2368 11752
all 30325
all 30326
imp 30327 2540
imp 30328 89
imp 30329 89
imp 1966 30330
imp 30331 89
imp 30332 89
all 30333
imp 30334 89
imp 30335 89
all 30336
imp 30337 89
= 64 542
imp 30338 30339
all 30340
imp 7882 89
imp 11881 2968
all 30343
imp 30344 23180
imp 23180 30344
imp 30346 89
imp 30345 30347
imp 30348 89
imp 30342 30349
imp 30341 30350
imp 25020 30351
imp 7962 30352
imp 5663 89
imp 2199 11904
all 30355
all 30356
imp 30357 2234
imp 30358 89
imp 30359 89
imp 1966 30360
imp 30361 89
imp 30362 89
all 30363
imp 30364 89
imp 30365 89
all 30366
imp 30367 89
= 64 549
imp 30368 30369
all 30370
imp 8017 89
imp 11958 7966
all 30373
imp 30374 7933
imp 7933 30374
imp 30376 89
imp 30375 30377
imp 30378 89
imp 30372 30379
imp 30371 30380
imp 30354 30381
imp 7993 30382
all 30383
= 846 896
imp 30385 89
all 30386
imp 30387 89
imp 12002 2455
all 30389
= 6197 5
imp 30391 89
all 30392
imp 30393 89
imp 30394 89
= 184 956
imp 30396 89
all 30397
imp 30398 89
imp 30399 11977
all 30400
all 30401
* 14220 5
s 30403
= 695 30404
imp 30405 89
all 30406
imp 30407 89
* 1 30404
+ 30409 127
= 17 30410
imp 30411 89
all 30412
imp 30413 89
imp 30414 89
imp 30408 30415
imp 30416 89
imp 30417 89
imp 30402 30418
imp 30419 89
imp 30420 89
imp 1966 30421
imp 30422 89
imp 30423 89
all 30424
imp 30425 89
imp 30426 89
all 30427
imp 30428 89
imp 30429 527
all 30430
imp 30431 15144
imp 15144 30431
imp 30433 89
imp 30432 30434
imp 30435 89
imp 30395 30436
imp 30390 30437
imp 1760 30438
imp 30388 30439
all 30440
all 30441
= 846 903
imp 30443 89
all 30444
imp 30445 89
imp 2199 12258
all 30447
all 30448
imp 30449 2234
imp 30450 89
imp 30451 89
imp 1966 30452
imp 30453 89
imp 30454 89
all 30455
imp 30456 89
imp 30457 89
all 30458
imp 30459 89
imp 30460 2455
all 30461
* 903 1
= 30463 5
imp 30464 89
all 30465
imp 30466 89
imp 30467 89
imp 2466 12258
all 30469
all 30470
imp 30471 2486
imp 30472 89
imp 30473 89
imp 1966 30474
imp 30475 89
imp 30476 89
all 30477
imp 30478 89
imp 30479 89
all 30480
imp 30481 89
imp 30482 527
all 30483
imp 30484 2503
imp 2503 30484
imp 30486 89
imp 30485 30487
imp 30488 89
imp 30468 30489
imp 30462 30490
imp 1760 30491
imp 30446 30492
all 30493
all 30494
all 30495
spec 2516 394 3803
spec 30496 127 30497
spec 30442 142 30498
spec 30384 5 30499
spec 30353 1 30500
imp 9733 89
imp 30502 5685
spec 589 394 3803
spec 30503 51 30504
mp 30312 30505 3803
mp 2717 30501 30506
mp 2718 30507 3803
= 9721 51
imp 30509 89
all 30510
imp 30511 89
imp 30512 780
imp 5609 780
imp 30339 89
imp 30338 30515
imp 30516 89
imp 30517 89
all 30518
imp 30519 89
imp 25020 30342
imp 7962 30521
imp 30522 89
imp 30520 30523
imp 30524 89
imp 30525 89
imp 30514 30526
imp 30527 89
imp 30528 89
imp 30513 30529
imp 30530 89
imp 30531 30341
= 9736 51
imp 30533 89
all 30534
imp 30535 89
imp 30536 781
imp 5663 781
imp 30369 89
imp 30368 30539
imp 30540 89
imp 30541 89
all 30542
imp 30543 89
imp 30354 30372
imp 7993 30545
imp 30546 89
imp 30544 30547
imp 30548 89
imp 30549 89
imp 30538 30550
imp 30551 89
imp 30552 89
imp 30537 30553
imp 30554 89
imp 30555 30371
all 30556
= 10650 51
imp 30558 89
all 30559
imp 30560 89
imp 30561 781
imp 12002 2589
imp 30563 89
imp 30564 89
all 30565
imp 30566 89
imp 1760 30395
imp 30388 30568
imp 30569 89
imp 30567 30570
imp 30571 89
imp 30572 89
imp 782 30573
imp 30574 89
imp 30575 89
imp 30562 30576
imp 30577 89
imp 30578 30390
all 30579
all 30580
spec 2619 394 3803
spec 30581 142 30582
spec 30557 5 30583
spec 30532 1 30584
mp 2774 30585 3803
mp 30324 30508 30586
imp 30531 30522
imp 30555 30546
all 30589
imp 30578 30569
all 30591
all 30592
spec 2624 394 3803
spec 30593 142 30594
spec 30590 5 30595
spec 30588 1 30596
mp 2774 30597 3803
mp 2717 30598 30506
mp 2718 30599 3803
mp 2763 30587 30600
mp 30319 3803 3803
intro 30602
intro 30603
mp 30322 30601 30604
intro 30605
dne 30606
imp 30512 2675
imp 5609 2675
imp 11881 30515
imp 30610 89
imp 30611 89
all 30612
imp 30613 89
imp 30614 30523
imp 30615 89
imp 30616 89
imp 30609 30617
imp 30618 89
imp 30619 89
imp 30608 30620
imp 30621 89
imp 30622 30344
imp 30368 7966
all 30624
imp 30555 30625
all 30626
imp 12002 527
all 30628
imp 30578 30629
all 30630
all 30631
spec 2631 394 3803
spec 30632 142 30633
spec 30627 127 30634
spec 30623 17 30635
mp 2735 30636 3803
mp 30318 30607 30637
mp 2503 30316 30638
imp 2751 1777
all 30640
imp 30641 16485
imp 16485 30641
imp 30643 89
imp 30642 30644
imp 2706 2707
all 30646
imp 11881 30339
all 30648
imp 30338 2968
all 30650
imp 30651 16489
imp 16489 30651
imp 30653 89
imp 30652 30654
imp 30655 89
imp 30342 30656
imp 30649 30657
imp 25020 30658
imp 7962 30659
imp 2466 11904
all 30661
all 30662
imp 30663 2486
imp 30664 89
imp 30665 89
imp 1966 30666
imp 30667 89
imp 30668 89
all 30669
imp 30670 89
imp 30671 89
all 30672
imp 30673 89
imp 30674 7966
all 30675
imp 30676 2503
imp 2503 30676
imp 30678 89
imp 30677 30679
imp 30680 89
imp 30372 30681
imp 30371 30682
imp 30354 30683
imp 7993 30684
all 30685
imp 11825 11977
all 30687
all 30688
imp 30689 11870
imp 30690 89
imp 30691 89
imp 1966 30692
imp 30693 89
imp 30694 89
all 30695
imp 30696 89
imp 30697 89
all 30698
imp 30699 89
imp 30700 527
all 30701
imp 30702 15335
imp 15335 30702
imp 30704 89
imp 30703 30705
imp 30706 89
imp 30395 30707
imp 30390 30708
imp 1760 30709
imp 30388 30710
all 30711
all 30712
spec 30496 5 30497
spec 30713 142 30714
spec 30686 127 30715
spec 30660 17 30716
mp 2717 30717 30506
mp 2718 30718 3803
imp 30622 30649
spec 30557 127 30583
spec 30720 17 30721
mp 2735 30722 3803
mp 30647 30719 30723
imp 30622 30522
spec 30590 127 30595
spec 30725 17 30726
mp 2735 30727 3803
mp 2717 30728 30506
mp 2718 30729 3803
mp 2724 30724 30730
mp 30642 3803 3803
intro 30732
intro 30733
mp 30645 30731 30734
intro 30735
dne 30736
imp 30531 30651
spec 30627 5 30634
spec 30738 1 30739
mp 2774 30740 3803
mp 30641 30737 30741
mp 16485 30639 30742
mp 767 3803 30743
intro 30744
imp 2751 2641
imp 30746 89
imp 30747 89
all 30748
imp 30749 89
imp 2647 2763
imp 2717 30751
imp 30752 89
imp 30750 30753
imp 30754 89
imp 30755 89
imp 2639 30756
imp 30757 89
imp 30758 89
imp 2736 30759
imp 30760 89
imp 2638 780
imp 30338 2641
imp 30763 89
imp 30764 89
all 30765
imp 30766 89
imp 2647 30342
imp 7962 30768
imp 30769 89
imp 30767 30770
imp 30771 89
imp 30772 89
imp 30762 30773
imp 30774 89
imp 30775 89
imp 30513 30776
imp 30777 89
imp 30778 780
imp 30368 2641
imp 30780 89
imp 30781 89
all 30782
imp 30783 89
imp 2647 30372
imp 7993 30785
imp 30786 89
imp 30784 30787
imp 30788 89
imp 30789 89
imp 2639 30790
imp 30791 89
imp 30792 89
imp 30537 30793
imp 30794 89
imp 30795 781
all 30796
spec 2662 394 3803
spec 30797 5 30798
spec 30779 1 30799
imp 206 780
= 2552 5
imp 30802 89
imp 30338 30803
imp 30804 89
imp 30805 89
all 30806
imp 30807 89
imp 207 7982
imp 7962 30809
imp 30810 89
imp 30808 30811
imp 30812 89
imp 30813 89
imp 30801 30814
imp 30815 89
imp 30816 89
imp 30513 30817
imp 30818 89
subst 30819 142 0 3803 3803
mp 30761 30800 30820
subst 1399 5 0 30821 6502
imp 2638 1713
imp 25071 89
imp 2706 30824
imp 30825 89
imp 30826 89
all 30827
imp 30828 89
imp 2647 2724
imp 2717 30830
imp 30831 89
imp 30829 30832
imp 30833 89
imp 30834 89
imp 30823 30835
imp 30836 89
imp 30837 89
imp 2674 30838
imp 30839 89
imp 2638 2675
imp 11881 2641
imp 30842 89
imp 30843 89
all 30844
imp 30845 89
imp 30846 30770
imp 30847 89
imp 30848 89
imp 30841 30849
imp 30850 89
imp 30851 89
imp 30608 30852
imp 30853 89
imp 30854 2675
spec 30797 127 30798
spec 30855 17 30856
imp 206 2675
= 7401 5
imp 30859 89
imp 11881 30860
imp 30861 89
imp 30862 89
all 30863
imp 30864 89
= 4403 142
imp 30866 89
all 30867
imp 30868 89
imp 30869 89
imp 207 30870
imp 7962 30871
imp 30872 89
imp 30865 30873
imp 30874 89
imp 30875 89
imp 30858 30876
imp 30877 89
imp 30878 89
imp 30608 30879
imp 30880 89
subst 30881 142 0 3803 3803
mp 30840 30857 30882
subst 5880 0 5 30822 30883
mp 767 3803 30884
intro 30885
mp 2718 30745 30886
intro 30887
dne 30888
mp 767 3803 30889
intro 30890
imp 30531 30513
imp 30555 30537
all 30893
imp 30578 30562
all 30895
all 30896
spec 2667 394 3803
spec 30897 142 30898
spec 30894 5 30899
spec 30892 1 30900
mp 2774 30901 3803
mp 2673 30902 3803
subst 1399 5 0 30903 6502
imp 30622 30608
spec 30894 127 30899
spec 30905 17 30906
mp 2735 30907 3803
mp 2673 30908 3803
subst 5880 0 5 30904 30909
mp 767 3803 30910
intro 30911
mp 30312 30891 30912
intro 30913
dne 30914
intro 30915
intro 30916
gen 30917
gen 30918
gen 30919
gen 30920
gen 30921
gen 30922
mp 2782 30311 30923
intro 30924
mp 2587 3803 3803
intro 30926
mp 2605 3803 3803
intro 30928
intro 30929
mp 2607 3803 30930
intro 30931
dne 30932
mp 2605 30927 30933
intro 30934
mp 2594 3803 3803
intro 30936
intro 30937
mp 2607 3803 30938
intro 30939
dne 30940
mp 2594 30935 30941
intro 30942
mp 2608 3803 3803
intro 30944
intro 30945
mp 2610 3803 30946
intro 30947
dne 30948
mp 2608 30943 30949
intro 30950
mp 2610 3803 22347
intro 30952
dne 30953
mp 782 30951 30954
intro 30955
mp 2611 3803 3803
intro 30957
intro 30958
mp 2613 3803 30959
intro 30960
dne 30961
mp 2611 30956 30962
intro 30963
mp 2588 3803 3803
intro 30965
intro 30966
mp 2613 3803 30967
intro 30968
dne 30969
mp 2588 30964 30970
intro 30971
mp 2614 30972 3803
intro 30973
intro 30974
gen 30975
gen 30976
gen 30977
gen 30978
mp 2668 30925 30979
intro 30980
mp 2638 3803 5808
intro 30982
mp 2650 3803 3803
intro 30984
intro 30985
mp 2652 3803 30986
intro 30987
dne 30988
mp 2650 30983 30989
intro 30990
mp 2646 3803 3803
intro 30992
intro 30993
mp 2652 3803 30994
intro 30995
dne 30996
mp 2646 30991 30997
intro 30998
mp 2653 3803 3803
intro 31000
intro 31001
mp 2655 3803 31002
intro 31003
dne 31004
mp 2653 30999 31005
intro 31006
mp 2639 3803 3803
intro 31008
intro 31009
mp 2655 3803 31010
intro 31011
dne 31012
mp 2639 31007 31013
intro 31014
mp 2656 3803 3803
intro 31016
intro 31017
mp 2658 3803 31018
intro 31019
dne 31020
mp 2656 31015 31021
intro 31022
mp 2637 3803 3803
intro 31024
intro 31025
mp 2658 3803 31026
intro 31027
dne 31028
mp 2637 31023 31029
intro 31030
mp 2659 31031 3803
intro 31032
gen 31033
gen 31034
gen 31035
mp 2663 30981 31036
intro 31037
spec 525 5 3803
imp 2551 2553
imp 2735 31040
= 2552 542
imp 31042 89
imp 11881 31043
imp 31044 89
imp 31045 89
all 31046
imp 31047 89
imp 25020 7982
imp 7962 31049
imp 31050 89
imp 31048 31051
imp 31052 89
imp 31053 89
imp 30609 31054
imp 31055 89
imp 31056 89
imp 30608 31057
imp 31058 89
imp 2706 2752
imp 31059 31060
all 31061
imp 30536 780
imp 5663 780
imp 2368 11904
all 31065
all 31066
imp 31067 2540
imp 31068 89
imp 31069 89
imp 1966 31070
imp 31071 89
imp 31072 89
all 31073
imp 31074 89
imp 31075 89
all 31076
imp 31077 89
= 2552 549
imp 31079 89
imp 31078 31080
imp 31081 89
imp 31082 89
all 31083
imp 31084 89
imp 30354 8013
imp 7993 31086
imp 31087 89
imp 31085 31088
imp 31089 89
imp 31090 89
imp 31064 31091
imp 31092 89
imp 31093 89
imp 31063 31094
imp 31095 89
imp 12051 30339
imp 31096 31097
all 31098
all 31099
imp 30561 780
imp 2368 11977
all 31102
all 31103
imp 31104 2540
imp 31105 89
imp 31106 89
imp 1966 31107
imp 31108 89
imp 31109 89
all 31110
imp 31111 89
imp 31112 89
all 31113
imp 31114 89
imp 31115 2554
imp 31116 89
imp 31117 89
all 31118
imp 31119 89
= 6197 17
imp 31121 89
all 31122
imp 31123 89
imp 31124 89
imp 2560 31125
imp 30388 31126
imp 31127 89
imp 31120 31128
imp 31129 89
imp 31130 89
imp 2524 31131
imp 31132 89
imp 31133 89
imp 31101 31134
imp 31135 89
imp 30368 2455
imp 31136 31137
all 31138
all 31139
all 31140
spec 2582 142 3803
spec 31141 127 31142
spec 31100 17 31143
spec 31062 5 31144
spec 31041 1 31145
mp 2576 31146 3803
mp 2412 31147 3803
mp 2455 31039 31148
intro 31149
intro 31150
gen 31151
intro 31152
gen 31153
gen 31154
gen 31155
gen 31156
mp 2632 31038 31157
intro 31158
mp 1760 24324 3803
intro 31160
mp 2605 31161 30933
intro 31162
mp 2594 31163 30941
intro 31164
mp 2608 31165 30949
intro 31166
mp 782 31167 30954
intro 31168
mp 2611 31169 30962
intro 31170
mp 2588 31171 30970
intro 31172
mp 2614 31173 3803
intro 31174
intro 31175
intro 31176
gen 31177
gen 31178
gen 31179
gen 31180
mp 2625 31159 31181
intro 31182
intro 31148
gen 31184
intro 31185
gen 31186
gen 31187
gen 31188
gen 31189
mp 2620 31183 31190
intro 31191
= 1069 142
imp 2527 2387
imp 31194 89
imp 31195 89
imp 1966 31196
imp 31197 89
imp 31198 89
all 31199
imp 31200 89
imp 31201 89
all 31202
imp 31203 89
imp 2695 13351
imp 31205 89
imp 31206 89
imp 1966 31207
imp 31208 89
imp 31209 89
all 31210
imp 31211 89
imp 31212 89
all 31213
imp 31214 89
imp 2706 119
imp 31215 31216
= 592 11832
imp 31218 89
all 31219
imp 31220 89
+ 11837 142
= 17 31222
imp 31223 89
all 31224
imp 31225 89
imp 31226 89
imp 31221 31227
imp 31228 89
imp 31229 89
imp 11828 31230
imp 31231 89
imp 31232 89
imp 1966 31233
imp 31234 89
imp 31235 89
all 31236
imp 31237 89
imp 31238 89
all 31239
imp 31240 89
imp 11881 119
imp 31241 31242
all 31243
imp 30357 2270
imp 31245 89
imp 31246 89
imp 1966 31247
imp 31248 89
imp 31249 89
all 31250
imp 31251 89
imp 31252 89
all 31253
imp 31254 89
imp 30368 119
imp 31255 31256
all 31257
all 31258
spec 2286 394 3803
spec 31259 127 31260
spec 31244 1 31261
spec 31217 5 31262
mp 2551 31263 3803
mp 31204 31264 3803
subst 2707 1 5 31265 3803
intro 31266
mp 2553 3803 3803
intro 31268
intro 31269
mp 2555 3803 31270
intro 31271
dne 31272
mp 2553 31267 31273
intro 31274
mp 2551 3803 3803
intro 31276
intro 31277
mp 2555 3803 31278
intro 31279
dne 31280
mp 2551 31275 31281
intro 31282
mp 2556 31283 3803
mp 31193 3803 31284
intro 31285
gen 31286
mp 2558 3803 31287
intro 31288
dne 31289
intro 31290
mp 2567 3803 3803
intro 31292
intro 31293
mp 2569 3803 31294
intro 31295
dne 31296
mp 2567 31291 31297
intro 31298
mp 2559 3803 3803
intro 31300
intro 31301
mp 2569 3803 31302
intro 31303
dne 31304
mp 2559 31299 31305
intro 31306
mp 2570 3803 3803
intro 31308
intro 31309
mp 2572 3803 31310
intro 31311
dne 31312
mp 2570 31307 31313
intro 31314
mp 2524 3803 3803
intro 31316
intro 31317
mp 2572 3803 31318
intro 31319
dne 31320
mp 2524 31315 31321
intro 31322
mp 2573 3803 3803
intro 31324
intro 31325
mp 2575 3803 31326
intro 31327
dne 31328
mp 2573 31323 31329
intro 31330
mp 2523 3803 3803
intro 31332
intro 31333
mp 2575 3803 31334
intro 31335
dne 31336
mp 2523 31331 31337
intro 31338
mp 2576 31339 3803
intro 31340
intro 31341
gen 31342
gen 31343
gen 31344
gen 31345
gen 31346
mp 2583 31192 31347
intro 31348
imp 2454 89
all 31350
imp 11736 89
spec 2124 142 3803
spec 31352 5 31353
imp 13320 89
all 31355
spec 11769 142 11770
= 27038 394
imp 31358 89
all 31359
imp 31360 89
= 4403 127
imp 31362 89
all 31363
imp 31364 89
= 27038 929
imp 31366 89
all 31367
imp 31368 89
* 27186 1
= 31370 163
imp 31371 89
all 31372
imp 31373 89
imp 31374 8017
imp 1760 31375
= 19698 761
imp 31377 89
all 31378
imp 31379 89
imp 31380 944
imp 2560 31381
all 31382
spec 1764 5 3803
spec 31383 542 31384
spec 31376 17 31385
subst 25070 1069 142 3803 10677
subst 5902 1069 0 25073 31387
mp 2675 3803 31388
intro 31389
mp 1340 31386 31390
= 31370 5
imp 31392 89
all 31393
imp 31394 89
subst 31395 142 1069 31387 3803
mp 31369 31391 31396
mp 31365 3803 31397
intro 31398
= 27038 5
imp 31400 89
all 31401
imp 31402 89
= 31370 17
imp 31404 89
all 31405
imp 31406 89
imp 944 31395
imp 31407 31408
* 27353 1
= 31410 17
imp 31411 89
all 31412
imp 31413 89
= 31410 5
imp 31415 89
all 31416
imp 31417 89
imp 944 31418
imp 31414 31419
all 31420
spec 1158 2126 3803
spec 31421 1 31422
spec 31409 142 31423
imp 13184 2692
all 31425
all 31426
s 27353
+ 31428 1
= 31429 13189
imp 31430 89
all 31431
imp 31432 89
+ 13194 27353
= 17 31434
imp 31435 89
all 31436
imp 31437 89
imp 31438 89
imp 31433 31439
imp 31440 89
imp 31441 89
imp 31427 31442
imp 31443 89
imp 31444 89
imp 1966 31445
imp 31446 89
imp 31447 89
all 31448
imp 31449 89
imp 31450 89
all 31451
imp 31452 89
imp 13279 11752
all 31454
all 31455
* 394 903
s 31457
+ 31458 1
= 31459 13284
imp 31460 89
all 31461
imp 31462 89
+ 13289 31457
= 17 31464
imp 31465 89
all 31466
imp 31467 89
imp 31468 89
imp 31463 31469
imp 31470 89
imp 31471 89
imp 31456 31472
imp 31473 89
imp 31474 89
imp 1966 31475
imp 31476 89
imp 31477 89
all 31478
imp 31479 89
imp 31480 89
all 31481
imp 31482 89
imp 12187 31395
imp 31483 31484
imp 9675 31485
imp 14224 11904
all 31487
all 31488
= 592 14232
imp 31490 89
all 31491
imp 31492 89
+ 14237 142
= 17 31494
imp 31495 89
all 31496
imp 31497 89
imp 31498 89
imp 31493 31499
imp 31500 89
imp 31501 89
imp 31489 31502
imp 31503 89
imp 31504 89
imp 1966 31505
imp 31506 89
imp 31507 89
all 31508
imp 31509 89
imp 31510 89
all 31511
imp 31512 89
imp 30399 11904
all 31514
all 31515
imp 31516 30418
imp 31517 89
imp 31518 89
imp 1966 31519
imp 31520 89
imp 31521 89
all 31522
imp 31523 89
imp 31524 89
all 31525
imp 31526 89
imp 31527 944
imp 31513 31528
imp 9506 31529
all 31530
imp 14444 11977
all 31532
all 31533
* 10369 5
s 31535
= 592 31536
imp 31537 89
all 31538
imp 31539 89
* 1 31536
+ 31541 142
= 17 31542
imp 31543 89
all 31544
imp 31545 89
imp 31546 89
imp 31540 31547
imp 31548 89
imp 31549 89
imp 31534 31550
imp 31551 89
imp 31552 89
imp 1966 31553
imp 31554 89
imp 31555 89
all 31556
imp 31557 89
imp 31558 89
all 31559
imp 31560 89
imp 12002 944
imp 31561 31562
imp 23809 31563
all 31564
all 31565
imp 2368 12258
all 31567
all 31568
imp 31569 2387
imp 31570 89
imp 31571 89
imp 1966 31572
imp 31573 89
imp 31574 89
all 31575
imp 31576 89
imp 31577 89
all 31578
imp 31579 89
imp 30460 944
imp 31580 31581
imp 147 31582
all 31583
all 31584
all 31585
spec 2419 542 3803
spec 31586 313 31587
spec 31566 394 31588
spec 31531 2126 31589
spec 31486 1 31590
= 2669 142
imp 31592 89
all 31593
imp 31594 89
imp 31595 89
spec 30503 127 30504
mp 31596 31597 3803
mp 9671 31591 31598
imp 2466 11752
all 31600
all 31601
imp 31602 2486
imp 31603 89
imp 31604 89
imp 1966 31605
imp 31606 89
imp 31607 89
all 31608
imp 31609 89
imp 31610 89
all 31611
imp 31612 89
= 12980 13284
imp 31614 89
all 31615
imp 31616 89
+ 13289 12978
= 17 31618
imp 31619 89
all 31620
imp 31621 89
imp 31622 89
imp 31617 31623
imp 31624 89
imp 31625 89
imp 31456 31626
imp 31627 89
imp 31628 89
imp 1966 31629
imp 31630 89
imp 31631 89
all 31632
imp 31633 89
imp 31634 89
all 31635
imp 31636 89
imp 31613 31637
imp 2082 11904
all 31639
all 31640
* 127 949
s 31642
+ 31643 1
= 31644 2091
imp 31645 89
all 31646
imp 31647 89
+ 2096 31642
= 17 31649
imp 31650 89
all 31651
imp 31652 89
imp 31653 89
imp 31648 31654
imp 31655 89
imp 31656 89
imp 31641 31657
imp 31658 89
imp 31659 89
imp 1966 31660
imp 31661 89
imp 31662 89
all 31663
imp 31664 89
imp 31665 89
all 31666
imp 31667 89
imp 12105 31668
all 31669
spec 2119 542 3803
spec 31670 127 31671
spec 31638 5 31672
mp 11501 31673 3803
mp 31453 31599 31674
mp 13320 31675 3803
mp 31403 31424 31676
imp 12187 1777
spec 31678 1 3803
mp 13320 31679 3803
mp 398 31677 31680
mp 31361 31399 31681
intro 31682
imp 31613 2707
spec 31684 5 3803
mp 11501 31685 3803
mp 31193 31683 31686
mp 89 3803 31687
intro 31688
gen 31689
mp 31356 31357 31690
intro 31691
dne 31692
mp 89 3803 31693
intro 31694
gen 31695
mp 31351 31354 31696
intro 31697
dne 31698
intro 31699
dne 31700
intro 31701
mp 2504 3803 31702
imp 12582 89
all 31704
spec 11769 17 11770
spec 21444 1 21445
spec 1156 142 31707
imp 12149 31230
imp 31709 89
imp 31710 89
imp 1966 31711
imp 31712 89
imp 31713 89
all 31714
imp 31715 89
imp 31716 89
all 31717
imp 31718 89
= 9721 394
imp 31720 89
all 31721
imp 31722 89
= 5865 11909
imp 31724 89
all 31725
imp 31726 89
+ 11914 394
= 17 31728
imp 31729 89
all 31730
imp 31731 89
imp 31732 89
imp 31727 31733
imp 31734 89
imp 31735 89
imp 12176 31736
imp 31737 89
imp 31738 89
imp 1966 31739
imp 31740 89
imp 31741 89
all 31742
imp 31743 89
imp 31744 89
all 31745
imp 31746 89
imp 31613 1154
imp 31747 31748
imp 31723 31749
= 9736 542
imp 31751 89
all 31752
imp 31753 89
= 592 30404
imp 31755 89
all 31756
imp 31757 89
+ 30409 142
= 17 31759
imp 31760 89
all 31761
imp 31762 89
imp 31763 89
imp 31758 31764
imp 31765 89
imp 31766 89
imp 31516 31767
imp 31768 89
imp 31769 89
imp 1966 31770
imp 31771 89
imp 31772 89
all 31773
imp 31774 89
imp 31775 89
all 31776
imp 31777 89
imp 11825 11904
all 31779
all 31780
imp 31781 11870
imp 31782 89
imp 31783 89
imp 1966 31784
imp 31785 89
imp 31786 89
all 31787
imp 31788 89
imp 31789 89
all 31790
imp 31791 89
imp 31792 944
imp 31778 31793
imp 31754 31794
all 31795
= 10650 127
imp 31797 89
all 31798
imp 31799 89
= 184 8100
imp 31801 89
all 31802
imp 31803 89
imp 31804 11977
all 31805
all 31806
* 14440 5
s 31808
= 592 31809
imp 31810 89
all 31811
imp 31812 89
* 1 31809
+ 31814 142
= 17 31815
imp 31816 89
all 31817
imp 31818 89
imp 31819 89
imp 31813 31820
imp 31821 89
imp 31822 89
imp 31807 31823
imp 31824 89
imp 31825 89
imp 1966 31826
imp 31827 89
imp 31828 89
all 31829
imp 31830 89
imp 31831 89
all 31832
imp 31833 89
imp 31834 31562
imp 31800 31835
all 31836
all 31837
spec 31586 394 31587
spec 31838 127 31839
spec 31796 5 31840
spec 31750 1 31841
mp 31595 31842 3803
mp 31719 31843 3803
mp 12582 31844 3803
mp 944 31708 31845
spec 396 17 3803
spec 31684 1 3803
mp 12582 31848 3803
mp 2553 31847 31849
intro 31850
mp 398 31846 31851
mp 24646 3803 31852
intro 31853
gen 31854
mp 31705 31706 31855
intro 31856
dne 31857
intro 31858
gen 31859
intro 31860
mp 2505 31703 31861
intro 31862
intro 31863
intro 31864
intro 31865
intro 31866
gen 31867
gen 31868
gen 31869
gen 31870
gen 31871
mp 2517 31349 31872
intro 31873
mp 2420 31874 12330
intro 31875
mp 2364 31876 13072
intro 31877
mp 2287 31878 13452
intro 31879
mp 2257 31880 13896
intro 31881
mp 2171 31882 14026
intro 31883
mp 2125 31884 14085
intro 31885
mp 2120 31886 14880
intro 31887
mp 2046 31888 15024
intro 31889
mp 2006 31890 21416
intro 31891
mp 1951 31892 7424
intro 31893
mp 1945 31894 8478
intro 31895
mp 1886 31896 24455
intro 31897
mp 1878 31898 8578
intro 31899
mp 1857 31900 24640
intro 31901
mp 1845 31902 24763
intro 31903
mp 1829 31904 24814
intro 31905
mp 1810 31906 24818
intro 31907
mp 1807 31908 25089
intro 31909
mp 1765 31910 25174
intro 31911
mp 1759 31912 25256
intro 31913
mp 1750 31914 25278
intro 31915
mp 1748 31916 25512
intro 31917
mp 1741 31918 25634
intro 31919
mp 1712 31920 25782
intro 31921
mp 1700 31922 25836
intro 31923
mp 1694 31924 25897
intro 31925
mp 1687 31926 26518
intro 31927
mp 1677 31928 26775
intro 31929
mp 1654 31930 26827
intro 31931
mp 1651 31932 27097
intro 31933
mp 1641 31934 27127
intro 31935
mp 1618 31936 27567
intro 31937
mp 1585 31938 27640
intro 31939
mp 1573 31940 27670
intro 31941
mp 1568 31942 27988
intro 31943
mp 1559 31944 28038
intro 31945
mp 1537 31946 28102
intro 31947
mp 1519 31948 28122
intro 31949
mp 1500 31950 28214
intro 31951
mp 1491 31952 28433
intro 31953
mp 1481 31954 28440
intro 31955
mp 1476 31956 22455
intro 31957
mp 1473 31958 22464
intro 31959
mp 1467 31960 22510
intro 31961
mp 1463 31962 8642
intro 31963
mp 1454 31964 8721
intro 31965
mp 1442 31966 8766
intro 31967
mp 1423 31968 8821
intro 31969
mp 1410 31970 23007
intro 31971
mp 1395 31972 23337
intro 31973
mp 1382 31974 23434
intro 31975
mp 1360 31976 24195
intro 31977
mp 1348 31978 28903
intro 31979
mp 1344 31980 24203
intro 31981
mp 1339 31982 28969
intro 31983
mp 1333 31984 24235
intro 31985
mp 1320 31986 23446
intro 31987
mp 1317 31988 23490
intro 31989
mp 1313 31990 23573
intro 31991
mp 1307 31992 23833
intro 31993
mp 1290 31994 23939
intro 31995
mp 1286 31996 24021
intro 31997
mp 1257 31998 24029
intro 31999
mp 1248 32000 24098
intro 32001
mp 1240 32002 24122
intro 32003
mp 1226 32004 23856
intro 32005
mp 1217 32006 23874
intro 32007
mp 1200 32008 9135
intro 32009
mp 1163 32010 28675
intro 32011
mp 1159 32012 28851
intro 32013
mp 1150 32014 9159
intro 32015
mp 1131 32016 9177
intro 32017
mp 1110 32018 9929
intro 32019
mp 1013 32020 10898
intro 32021
mp 844 32022 22212
intro 32023
mp 827 32024 26548
intro 32025
mp 817 32026 22363
intro 32027
mp 779 32028 26109
intro 32029
mp 746 32030 15506
intro 32031
mp 694 32032 15986
intro 32033
mp 661 32034 16114
intro 32035
mp 642 32036 16159
intro 32037
mp 637 32038 16357
intro 32039
mp 612 32040 26431
intro 32041
mp 590 32042 28689
intro 32043
mp 587 32044 16380
intro 32045
mp 582 32046 16758
intro 32047
mp 519 32048 17544
intro 32049
mp 486 32050 18453
intro 32051
mp 473 32052 18809
intro 32053
mp 442 32054 19354
intro 32055
mp 431 32056 20071
intro 32057
mp 385 32058 20132
intro 32059
mp 377 32060 20903
intro 32061
mp 368 32062 28421
intro 32063
mp 366 32064 20969
intro 32065
mp 360 32066 21000
intro 32067
mp 331 32068 28412
intro 32069
mp 312 32070 21220
intro 32071
mp 290 32072 28957
intro 32073
mp 283 32074 28791
intro 32075
mp 280 32076 24796
intro 32077
mp 267 32078 21268
intro 32079
mp 251 32080 28415
intro 32081
= 236 235
= 235 7386
imp 32084 25387
imp 19376 32085
imp 2503 29304
all 32087
spec 241 5 3803
spec 32088 17 32089
spec 32086 1 32090
mp 405 32091 23197
* 127 6
= 1 32093
refl 235
law 32095
subst 32094 235 236 3803 32096
mp 32083 32092 32097
subst 1399 5 17 32098 6502
mp 37 3803 32099
intro 32100
imp 147 7388
imp 15335 7391
all 32103
spec 241 17 3803
spec 32104 5 32105
spec 32102 1 32106
mp 132 32107 3803
mp 237 32108 3803
mp 37 3803 32109
intro 32110
mp 23193 32101 32111
intro 32112
dne 32113
intro 32114
gen 32115
gen 32116
gen 32117
mp 245 32082 32118
intro 32119
= 20591 0
= 142 143
= 1 7097
refl 6533
law 32124
subst 32123 6533 127 6535 32125
subst 32122 0 1 6967 32126
subst 5880 128 17 3803 32127
intro 32128
= 28360 0
= 17586 0
imp 32131 206
spec 233 64 3803
spec 32132 1 32133
+ 1069 5
= 32135 1
= 1 21086
mulS 1 5
law 32138
refl 20591
law 32140
subst 32137 20591 28360 32139 32141
subst 32136 20591 0 3803 32142
mp 32130 32134 32143
mp 206 32129 32144
intro 32145
+ 32093 20591
+ 32093 0
= 32147 32148
+ 1 21086
= 32150 5110
= 21086 0
imp 32151 32152
+ 1 21091
= 32154 13
= 21091 5
imp 32155 32156
all 32157
spec 46 20591 3803
spec 32158 0 32159
spec 32153 32093 32160
* 142 183
+ 32162 21086
= 32163 1
* 128 6
* 4466 183
= 32166 1
* 17 6
* 127 183
= 32169 1
+ 32162 0
= 1 32171
add0 32093
law 32173
refl 32148
law 32175
subst 32172 32148 32093 32174 32176
= 1 32162
refl 32093
law 32179
subst 32178 32093 32168 3803 32180
subst 32170 32093 32148 32177 32181
= 32166 9088
refl 32165
law 32184
subst 32183 128 17 3803 32185
subst 32167 32168 32148 32182 32186
+ 7399 127
+ 64 32188
+ 1 32189
= 1 32166
* 4516 7244
* 6608 9002
= 32193 1
+ 1 64
+ 32195 32188
+ 19644 1
+ 5 17586
= 32197 32198
spec 22 64 16915
spec 32199 32188 32200
* 1 7244
* 127 7244
+ 32202 32203
* 5 9002
* 142 9002
+ 32205 32206
= 32207 1
+ 32195 32203
+ 19644 32206
= 32210 32197
= 32206 1
+ 127 7399
spec 4457 7399 4458
+ 17748 163
+ 24691 161
= 32216 1
+ 127 163
+ 142 161
= 32219 143
refl 32218
law 32221
subst 32220 163 7399 7404 32222
= 32216 19937
spec 53 127 3803
refl 32215
law 32226
subst 32224 17748 127 32225 32227
subst 32217 32218 32213 32223 32228
* 142 246
+ 24691 1620
= 32230 32231
spec 19722 51 19723
spec 32232 5 32233
subst 32212 32215 32213 32229 32234
subst 32212 32213 32188 32214 32235
refl 32209
law 32237
subst 32211 32203 32188 32236 32238
+ 1 32206
= 32207 32240
= 32205 1
+ 52 64
+ 16965 1069
+ 1 1069
= 32244 32245
refl 32243
law 32247
subst 32246 52 1 17026 32248
spec 17033 5 17034
subst 32242 32243 32195 32249 32250
refl 32204
law 32252
subst 32241 32202 32195 32251 32253
subst 32208 32209 32196 32239 32254
* 6608 1
+ 59 1620
= 32256 32257
spec 79 127 17044
spec 32258 7244 32259
subst 32194 32204 32196 32255 32260
subst 32194 32196 32190 32201 32261
* 4516 6
* 6608 183
= 32264 32256
refl 32263
law 32266
subst 32265 6 7244 9084 32267
spec 4457 1 4458
subst 32183 128 4516 32269 32185
subst 32167 32263 32192 32268 32270
subst 32167 32192 32190 32262 32271
subst 32191 32165 32190 32272 32185
+ 32188 32195
+ 945 142
+ 32275 19644
= 32276 1
+ 64 127
+ 1 32278
+ 7399 32279
+ 1069 142
+ 5 32281
+ 945 32282
= 32283 1
+ 7399 32278
+ 1 32285
+ 945 32281
+ 5 32287
= 32288 8
+ 945 17586
+ 1069 18851
= 32290 32291
spec 19829 64 19830
spec 32292 127 32293
refl 32286
law 32295
subst 32289 32285 32189 32294 32296
spec 19829 1 19830
spec 18853 32278 32298
subst 32284 32286 32190 32297 32299
+ 127 32195
+ 7399 32301
+ 142 19644
+ 945 32303
= 32304 18851
= 32303 1
+ 127 64
+ 1 32307
+ 142 1069
+ 5 32309
= 32310 8
spec 4457 64 4458
refl 32308
law 32313
subst 32311 32307 32278 32312 32314
spec 4446 64 17358
subst 32306 32308 32279 32315 32316
refl 32302
law 32318
subst 32305 32301 32279 32317 32319
+ 32275 1
+ 945 143
= 32321 32322
+ 2086 5
+ 32324 1
= 32325 19825
all 32326
spec 23 7399 3803
spec 32327 127 32328
spec 32323 32195 32329
subst 32277 32302 32280 32320 32330
subst 32277 32280 32190 32300 32331
+ 32188 20591
+ 32275 21086
= 32334 32321
= 21086 1
= 21086 59
subst 32337 6 7244 9084 32141
subst 32336 32202 32195 32251 32338
refl 32333
law 32340
subst 32335 20591 32195 32339 32341
= 32163 32150
= 32162 1
= 32162 1620
subst 32345 6 7244 9084 32180
subst 32344 32203 32188 32236 32346
refl 32147
law 32348
subst 32343 32093 32188 32347 32349
subst 32164 32333 32274 32342 32350
subst 32164 32274 32190 32332 32351
subst 32164 32190 32165 32273 32352
subst 32164 32165 32148 32187 32353
mp 32149 32161 32354
mp 32121 32146 32355
mp 5851 3803 32356
intro 32357
gen 32358
mp 131 3803 32359
intro 32360
dne 32361
intro 32362
intro 32363
gen 32364
gen 32365
gen 32366
mp 242 32120 32367
intro 32368
+ 5 208
= 32370 0
= 208 0
imp 32371 32372
imp 232 32373
all 32374
= 5110 0
imp 32376 2638
ind 232
mp 32377 32378 5809
= 9 0
nz 8
law 32381
s 18
= 32383 1
+ 17 6
= 1 32385
addS 5 1
law 32387
refl 32370
law 32389
subst 32386 32370 9 32388 32390
subst 32384 32370 0 3803 32391
mp 32380 32382 32392
intro 32393
dne 32394
intro 32395
intro 32396
gen 32397
mp 32375 32379 32398
gen 32399
mp 234 32369 32400
intro 32401
spec 6643 1 6644
spec 6700 5 32403
spec 14556 1 14557
mp 123 32405 3803
mp 202 32406 3803
mp 201 32404 32407
mp 219 32408 3803
mp 6725 6726 32409
intro 32410
dne 32411
intro 32412
intro 32413
gen 32414
gen 32415
mp 230 32402 32416
intro 32417
mp 207 28418 3803
spec 1292 1 3803
+ 591 5
= 32421 1
= 1 148
refl 150
law 32424
subst 32423 150 17 3803 32425
subst 1501 17 150 32426 7381
= 32421 143
+ 51 4516
+ 127 208
+ 142 6
= 1 32431
= 32431 1
+ 142 7244
= 32434 1
+ 51 4466
= 32436 246
refl 12823
law 32438
subst 32437 128 4516 32269 32439
+ 142 246
+ 51 143
= 32441 32442
spec 17350 51 17351
spec 32443 1 32444
subst 32435 12823 32429 32440 32445
= 32431 143
refl 32430
law 32448
subst 32447 208 246 19424 32449
subst 32433 12822 32429 32446 32450
subst 32432 32430 32429 32451 32449
+ 12820 5
= 32453 1
+ 12820 1
= 32455 32442
spec 8942 127 8943
spec 32456 1 32457
subst 32454 12823 32429 32440 32458
= 32421 13
refl 695
law 32461
subst 32460 313 12776 17915 32462
subst 32422 28476 32429 32459 32463
subst 32422 32429 32430 32452 32464
subst 32428 208 5 20152 32465
subst 32422 150 17 32427 32466
mp 5256 32420 32467
intro 32468
mp 1294 3803 32469
intro 32470
gen 32471
mp 211 32419 32472
intro 32473
dne 32474
mp 5259 3803 32475
intro 32476
= 127 128
subst 32478 0 1 6967 6973
subst 6959 25 5 3803 32479
mp 37 3803 32480
intro 32481
dne 32482
mp 5259 3803 32483
intro 32484
mp 207 32477 32485
intro 32486
dne 32487
mp 5259 3803 32488
intro 32489
gen 32490
mp 122 3803 32491
intro 32492
dne 32493
intro 32494
intro 32495
gen 32496
gen 32497
mp 226 32418 32498
intro 32499
= 8 183
imp 32501 89
all 32502
imp 32503 89
imp 1160 32504
all 32505
imp 221 32506
all 32507
imp 112 89
imp 32509 1479
all 32510
ind 221
mp 112 3803 7311
intro 32513
dne 32514
intro 32515
gen 32516
mp 32511 32512 32517
spec 189 17 8801
spec 23194 1 3803
imp 665 25920
spec 190 17 3803
spec 32521 1 32522
mp 136 32523 3803
subst 5392 208 5 20152 32524
mp 5259 3803 32525
intro 32526
mp 302 32520 32527
mp 294 32519 32528
subst 21073 208 5 20152 32529
mp 25284 3803 32530
intro 32531
gen 32532
mp 211 32419 32533
intro 32534
dne 32535
mp 32504 3803 32536
intro 32537
spec 112 6 3803
subst 21006 0 1 6967 32539
mp 32504 3803 32540
intro 32541
mp 207 32538 32542
intro 32543
dne 32544
intro 32545
gen 32546
intro 32547
gen 32548
mp 32508 32518 32549
mp 222 32500 32550
intro 32551
imp 32372 89
= 6 208
imp 32554 89
all 32555
imp 32556 89
imp 32553 32557
imp 213 32558
all 32559
= 0 208
imp 32561 89
all 32562
imp 32563 89
imp 2647 32564
ind 213
dne 30983
intro 32567
mp 32565 32566 32568
= 208 208
spec 32555 1 3803
refl 208
law 32572
mp 32570 32571 32573
intro 32574
intro 32575
intro 32576
gen 32577
mp 32560 32569 32578
mp 214 32552 32579
intro 32580
mp 201 32404 3803
spec 125 1 3803
spec 124 5 32583
mp 1205 32584 6503
mp 219 32582 32585
mp 6725 6726 32586
intro 32587
intro 32588
gen 32589
gen 32590
mp 205 32581 32591
intro 32592
nz 1
law 32594
= 32370 7062
+ 1 6
= 32597 5110
= 6 0
imp 32598 32599
+ 1 183
= 32601 13
= 183 5
imp 32602 32603
all 32604
spec 46 208 3803
spec 32605 0 32606
spec 32600 5 32607
= 32385 1
subst 19386 5 7062 7068 3803
+ 17 7244
= 32611 1
spec 8908 1 8914
subst 32612 8940 19383 19393 32613
= 32385 25
subst 32615 208 246 19424 32390
subst 32609 18361 19383 32614 32616
subst 32609 19383 7 19401 32617
subst 32609 7 7062 32610 32618
mp 32596 32608 32619
mp 32372 32595 32620
mp 89 3803 32621
intro 32622
gen 32623
mp 194 3803 32624
intro 32625
dne 32626
intro 32627
gen 32628
mp 197 32593 32629
intro 32630
spec 23021 1 3803
+ 313 5
= 32633 208
subst 1399 5 25 6945 6502
= 32633 1
+ 51 42
s 25
s 150
= 1 32639
= 32639 1
+ 42 51
+ 3475 51
= 32643 1
+ 1 9002
spec 18362 17 18364
+ 1 3746
+ 5 3749
= 32648 8
refl 32647
law 32650
subst 32649 3746 9002 12798 32651
= 6727 8910
spec 22 17 16915
spec 32653 51 32654
subst 32644 32647 32645 32652 32655
subst 32644 32645 32637 32646 32656
s 42
= 1 32643
+ 42 0
s 32660
+ 3475 0
s 32662
= 32663 208
add0 42
law 32665
refl 32661
law 32667
subst 32664 32660 42 32666 32668
addS 42 0
law 32670
subst 32644 32661 32658 32669 32671
refl 32642
law 32673
subst 32659 32642 32658 32672 32674
= 32639 208
refl 32638
law 32677
subst 32676 25 42 6651 32678
subst 32641 32658 32642 32675 32679
subst 32641 32642 32637 32657 32680
subst 32640 32638 32637 32681 32678
+ 12776 5
= 32683 1
+ 51 150
= 32685 246
refl 8907
law 32687
subst 32686 25 42 6651 32688
spec 28477 1 28478
subst 32684 8907 32637 32689 32690
= 32633 13
refl 184
law 32693
subst 32692 183 9002 12811 32694
subst 32636 9015 32637 32691 32695
subst 32636 32637 32638 32682 32696
subst 32634 25 5 32635 32697
mp 185 32632 32698
intro 32699
mp 23023 3803 32700
intro 32701
gen 32702
mp 122 3803 32703
intro 32704
dne 32705
intro 32706
gen 32707
gen 32708
mp 191 32631 32709
intro 32710
spec 145 1 3803
+ 128 5
= 32713 18
= 4467 128
= 4466 127
imp 32715 32716
= 6862 8
= 4148 5
imp 32718 32719
all 32720
spec 40 128 3803
spec 32721 17 32722
spec 32717 5 32723
+ 4466 17
= 32725 1
+ 1 3475
+ 148 5
= 1 32728
= 32728 1
+ 3428 5
= 32731 1
+ 5 4516
spec 32 127 17216
+ 17 4466
= 32735 25
refl 8910
law 32737
subst 32736 128 4516 32269 32738
+ 17 143
= 6736 32740
spec 8927 127 8928
spec 32741 1 32742
subst 32732 8910 32733 32739 32743
subst 32732 32733 32727 32734 32744
= 32728 13
refl 174
law 32747
subst 32746 150 3475 27523 32748
subst 32730 6727 32727 32745 32749
subst 32729 174 32727 32750 32748
+ 4516 5
+ 6608 17
= 32753 1
+ 1 150
+ 5 148
= 32756 8
refl 32755
law 32758
subst 32757 150 3475 27523 32759
+ 6608 1
= 32761 4445
spec 22 127 16915
spec 32762 5 32763
subst 32754 32755 32727 32760 32764
= 32725 42
refl 32713
law 32767
subst 32766 128 4516 32269 32768
subst 32726 32752 32727 32765 32769
subst 32726 32727 174 32751 32770
subst 32726 174 18 3803 32771
mp 32714 32724 32772
mp 129 32712 32773
intro 32774
mp 147 3803 32775
intro 32776
gen 32777
mp 177 3803 32778
intro 32779
dne 32780
intro 32781
gen 32782
gen 32783
gen 32784
mp 182 32711 32785
intro 32786
= 22042 161
imp 32788 89
all 32789
imp 32790 89
= 23728 2326
imp 32792 89
all 32793
imp 32794 89
+ 7399 1620
+ 2326 32796
= 32797 161
spec 32793 32796 3803
+ 945 64
+ 3007 32800
= 32801 2246
= 1 6874
refl 505
law 32804
subst 32803 505 142 3803 32805
subst 5345 142 505 32806 16135
* 6874 5
+ 945 32808
+ 3007 32809
* 6874 1
= 32810 32811
= 1 4466
refl 128
law 32814
subst 32813 128 17 3803 32815
subst 1501 17 128 32816 7381
= 32810 1
+ 7399 2086
+ 4429 32819
+ 64 32820
* 505 128
* 6874 4466
= 1 32823
= 32823 1
* 6615 4516
+ 17 542
* 32827 6608
= 32828 1
+ 64 7399
+ 4429 2086
+ 32830 32831
+ 1069 945
+ 2126 14088
+ 32833 32834
= 32835 1
+ 7399 32831
+ 64 32837
+ 945 32834
+ 1069 32839
= 32840 17586
+ 945 4440
+ 2126 18851
= 32842 32843
spec 19829 4429 19830
spec 32844 2086 32845
refl 32838
law 32847
subst 32841 32837 32820 32846 32848
+ 32833 1
= 32850 32291
spec 17695 7399 17696
spec 32851 32831 32852
subst 32836 32838 32821 32849 32853
* 5 4516
* 394 4516
+ 32855 32856
* 17 6608
* 542 6608
+ 32858 32859
= 32860 1
+ 32830 32856
+ 32833 32859
= 32863 32850
= 32859 1
+ 1588 2326
+ 3549 3007
= 32867 1
+ 4429 2326
+ 2126 3007
= 32870 4440
spec 4478 127 4479
refl 32869
law 32873
subst 32871 2326 2086 32872 32874
+ 1 3007
= 32867 32876
refl 32866
law 32878
subst 32877 1588 4429 4480 32879
subst 32868 32869 32831 32875 32880
* 542 8
+ 3549 2719
= 32882 32883
spec 27943 1 27944
spec 32884 127 32885
subst 32865 32866 32831 32881 32886
refl 32862
law 32888
subst 32864 32856 32831 32887 32889
+ 1 32859
= 32860 32891
= 32858 1
+ 59 7399
+ 69 945
= 32895 19666
refl 32894
law 32897
subst 32896 59 64 8532 32898
spec 16982 1 16983
spec 72 127 32900
subst 32893 32894 32830 32899 32901
refl 32857
law 32903
subst 32892 32855 32830 32902 32904
subst 32861 32862 32832 32890 32905
* 32827 1
+ 70 2719
= 32907 32908
* 150 1
+ 268 59
= 32910 32911
all 32912
spec 80 5 3803
spec 32913 394 32914
spec 32909 4516 32915
subst 32829 32857 32832 32906 32916
subst 32829 32832 32821 32854 32917
* 6615 128
* 32827 4466
= 32920 32907
refl 32919
law 32922
subst 32921 128 4516 32269 32923
* 1 4466
= 32823 32925
spec 17074 5 17075
refl 32822
law 32928
subst 32926 505 6615 32927 32929
subst 32825 32919 32826 32924 32930
subst 32825 32826 32821 32918 32931
subst 32824 32822 32821 32932 32929
+ 4429 7399
+ 64 32934
+ 2086 32935
+ 2126 945
+ 1069 32937
+ 14088 32938
= 32939 1
+ 2086 32934
+ 64 32941
+ 14088 32937
+ 1069 32943
= 32944 17586
= 32943 1
+ 2086 7399
+ 4429 32947
+ 14088 945
+ 2126 32949
= 32950 4440
+ 14088 1
+ 1 14088
= 32952 32953
spec 15 2086 3803
spec 32954 7399 32955
refl 32948
law 32957
subst 32951 32947 32819 32956 32958
+ 14088 4440
+ 2126 32952
= 32960 32961
+ 14115 8
+ 14115 1
+ 5 32964
= 32963 32965
all 32966
spec 34 2086 3803
spec 32967 4429 32968
spec 32962 7399 32969
subst 32946 32948 32820 32959 32970
refl 32942
law 32972
subst 32945 32941 32820 32971 32973
+ 14088 17586
+ 1069 32952
= 32975 32976
spec 32967 64 32968
spec 32977 32934 32978
subst 32940 32942 32821 32974 32979
* 505 1
+ 7399 32981
+ 2086 32982
+ 14088 32809
= 32984 32952
= 32809 1
+ 64 4429
+ 7399 32987
+ 1069 2126
+ 945 32989
= 32990 1
+ 7399 4429
+ 64 32992
+ 945 2126
+ 1069 32994
= 32995 17586
spec 19667 4429 19668
refl 32993
law 32998
subst 32996 32992 32934 32997 32999
spec 32292 4429 32293
subst 32991 32993 32935 33000 33001
= 32809 18851
= 32808 1
* 6615 1
* 32827 5
= 33006 1
+ 59 1588
+ 69 3549
= 33009 1
+ 64 1588
+ 1069 3549
= 33012 17586
refl 33011
law 33014
subst 33013 1588 4429 4480 33015
= 33009 4484
refl 33008
law 33018
subst 33017 59 64 8532 33019
subst 33010 33011 32987 33016 33020
spec 32909 1 32915
subst 33007 33008 32987 33021 33022
= 32808 64
refl 32981
law 33025
subst 33024 505 6615 32927 33026
subst 33004 33005 32987 33023 33027
refl 32982
law 33029
subst 33003 32981 32987 33028 33030
subst 32986 32988 32935 33002 33031
refl 32983
law 33033
subst 32985 32982 32935 33032 33034
+ 1 32809
= 32810 33036
+ 2326 32982
refl 33038
law 33039
subst 33037 2326 2086 32872 33040
subst 32818 32983 32936 33035 33041
subst 32818 32936 32821 32980 33042
subst 32818 32821 32822 32933 33043
subst 32812 128 17 32817 33044
subst 32802 505 142 32807 33045
mp 32798 32799 33046
intro 33047
mp 32795 3803 33048
intro 33049
gen 33050
mp 131 3803 33051
intro 33052
dne 33053
mp 32791 3803 33054
intro 33055
gen 33056
mp 146 3803 33057
intro 33058
dne 33059
intro 33060
intro 33061
gen 33062
gen 33063
gen 33064
gen 33065
mp 173 32787 33066
intro 33067
+ 4391 1
= 33069 148
imp 33070 89
all 33071
imp 33072 89
+ 2329 1
= 33074 4391
imp 33075 89
all 33076
imp 33077 89
+ 4391 8
= 33079 148
spec 33076 8 3803
+ 2329 18
= 33082 4516
= 33082 6875
= 33082 1
+ 5 4579
+ 1 33086
+ 505 128
+ 6874 4466
= 1 33089
= 33089 1
+ 6615 4516
+ 32827 6608
= 33093 1
+ 1 4579
+ 5 33095
spec 32 4579 17216
+ 394 4516
+ 5 33098
+ 542 6608
+ 17 33100
= 33101 25
= 33100 1
+ 1 4391
+ 5 2329
= 33105 8
spec 17074 127 17075
refl 33104
law 33108
subst 33106 4391 4579 33107 33109
+ 549 8
+ 5 9721
= 33111 33112
all 33113
spec 34 394 3803
spec 33114 1 33115
spec 12790 127 33116
subst 33103 33104 33095 33110 33117
refl 33099
law 33119
subst 33102 33098 33095 33118 33120
+ 32827 1
+ 17 2669
= 33122 33123
spec 8927 394 8928
spec 33124 4516 33125
subst 33094 33099 33096 33121 33126
subst 33094 33096 33087 33097 33127
+ 6615 128
+ 32827 4466
= 33130 33122
refl 33129
law 33132
subst 33131 128 4516 32269 33133
+ 1 4466
= 33089 33135
refl 33088
law 33137
subst 33136 505 6615 32927 33138
subst 33091 33129 33092 33134 33139
subst 33091 33092 33087 33128 33140
subst 33090 33088 33087 33141 33138
+ 4579 13
+ 7139 6698
= 33144 1
+ 1 6615
+ 127 33146
+ 5 32827
+ 142 33148
= 33149 1
+ 127 6615
+ 1 33151
+ 142 32827
+ 5 33153
= 33154 8
+ 142 25
= 33156 32740
spec 17350 5 17351
spec 33157 394 33158
refl 33152
law 33160
subst 33155 33151 33086 33159 33161
spec 4446 6615 17358
subst 33150 33152 33087 33162 33163
+ 394 13
+ 127 33165
+ 542 6698
+ 142 33167
= 33168 143
= 33167 1
+ 1 505
+ 5 6874
= 33172 8
refl 33171
law 33174
subst 33173 505 6615 32927 33175
spec 12790 5 33116
subst 33170 33171 33146 33176 33177
refl 33166
law 33179
subst 33169 33165 33146 33178 33180
+ 7139 1
+ 142 2669
= 33182 33183
= 27708 17347
all 33185
spec 23 127 3803
spec 33186 394 33187
spec 33184 13 33188
subst 33145 33166 33147 33181 33189
subst 33145 33147 33087 33164 33190
+ 4579 8
+ 7139 18
= 33193 33182
refl 33192
law 33195
subst 33194 8 13 3882 33196
+ 1 18
= 33082 33198
refl 33079
law 33200
subst 33199 4391 4579 33107 33201
subst 33085 33192 33143 33197 33202
subst 33085 33143 33087 33191 33203
subst 33085 33087 33088 33142 33204
subst 33084 128 17 32817 33205
subst 33083 505 142 32807 33206
mp 33080 33081 33207
intro 33208
mp 33078 3803 33209
intro 33210
gen 33211
mp 131 3803 33212
intro 33213
dne 33214
mp 33073 3803 33215
intro 33216
gen 33217
mp 146 3803 33218
intro 33219
dne 33220
intro 33221
intro 33222
gen 33223
gen 33224
gen 33225
gen 33226
mp 160 33068 33227
intro 33228
= 4444 17
spec 23178 8 3803
+ 394 18
= 33232 1
= 33232 13
= 1 4148
subst 33235 4466 127 3803 15154
subst 3047 127 4466 33236 10674
+ 1 6608
+ 4148 5
= 1 33239
= 33239 1
+ 6748 5
= 33242 1
+ 5 4456
spec 32 142 17216
+ 17 505
= 33246 25
spec 4547 1 4548
refl 4445
law 33249
subst 33247 143 4456 33248 33250
+ 17 2518
= 6749 33252
spec 8927 142 8928
spec 33253 1 33254
subst 33243 4445 33244 33251 33255
subst 33243 33244 33238 33245 33256
= 33239 13
spec 4547 5 4548
refl 4467
law 33260
subst 33258 4466 6608 33259 33261
subst 33241 32761 33238 33257 33262
subst 33240 4467 33238 33263 33261
+ 142 13
+ 394 6698
= 33266 1
+ 5 4148
= 33268 8
refl 33135
law 33270
subst 33269 4466 6608 33259 33271
spec 12791 1 12792
spec 17349 5 33273
subst 33267 33135 33238 33272 33274
= 33232 2518
refl 4444
law 33277
subst 33276 8 13 3882 33278
subst 33233 33265 33238 33275 33279
subst 33233 33238 4467 33264 33280
subst 33234 4466 127 33237 33281
subst 33233 128 17 32817 33282
mp 33230 33231 33283
intro 33284
mp 23180 3803 33285
intro 33286
gen 33287
mp 131 3803 33288
intro 33289
dne 33290
mp 2503 3803 33291
intro 33292
gen 33293
mp 131 3803 33294
intro 33295
dne 33296
intro 33297
intro 33298
gen 33299
gen 33300
gen 33301
mp 141 33229 33302
intro 33303
= 7062 1
spec 121 0 3803
= 6522 1
subst 33307 5 1 3803 7065
mp 33305 33306 33308
intro 33309
intro 33310
gen 33311
gen 33312
mp 126 33304 33313
intro 33314
= 8966 208
spec 115 51 3803
= 1 6
subst 33318 208 246 19424 32573
subst 19410 246 208 33319 19408
mp 33316 33317 33320
intro 33321
gen 33322
mp 118 33315 33323
intro 33324
spec 110 1 3803
mp 3 33326 25816
intro 33327
gen 33328
mp 113 33325 33329
intro 33330
= 5110 1
spec 105 0 3803
mp 33332 33333 19414
intro 33334
gen 33335
mp 108 33331 33336
intro 33337
* 1 0
= 33339 0
spec 100 0 3803
mul0 1
law 33342
mp 33340 33341 33343
intro 33344
gen 33345
mp 103 33338 33346
intro 33347
spec 95 1 3803
mp 56 33349 7233
intro 33350
gen 33351
mp 98 33348 33352
intro 33353
spec 90 51 3803
mp 53 33355 17026
intro 33356
gen 33357
mp 93 33354 33358
intro 33359
* 69 208
* 17 236
= 33361 33362
imp 84 33363
all 33364
* 59 0
* 5 33339
= 33366 33367
ind 84
* 69 0
= 33370 1
= 5816 70
= 1 5812
refl 33339
law 33374
subst 33373 33339 0 33343 33375
refl 5812
law 33377
subst 33372 0 33339 33376 33378
= 1 5816
subst 33380 5812 0 5824 33378
subst 5172 5812 33367 33379 33381
mul0 59
law 33383
subst 33371 0 33367 33382 33384
mp 33368 33369 33385
* 378 6
= 33387 1
+ 82 69
* 378 5
+ 33390 378
= 33391 1
+ 83 69
+ 20077 378
= 33394 1
+ 59 5
* 17 33396
+ 69 17
* 127 33398
= 33399 268
= 1 32168
mulS 5 1
law 33402
refl 236
law 33404
subst 33401 236 33396 33403 33405
refl 33397
law 33407
subst 33400 33396 236 33406 33408
= 1 33399
* 127 818
+ 20077 268
= 33411 33412
spec 17761 59 17762
spec 33413 5 33414
subst 33410 33397 33393 33415 33408
subst 33395 33397 33362 33409 33416
= 33391 19194
refl 33389
law 33419
subst 33418 82 83 3803 33420
subst 33392 33393 33362 33417 33421
mulS 69 1
law 33423
subst 33388 33389 33362 33422 33424
intro 33425
gen 33426
mp 33365 33386 33427
gen 33428
gen 33429
mp 87 33360 33430
intro 33431
* 3387 5
= 33433 1
* 1 18
* 5 3387
= 33436 1
+ 2552 64
+ 7399 1069
= 33439 1
+ 70 64
+ 163 1069
= 33442 800
spec 66 1 3803
spec 65 5 33444
refl 33441
law 33446
subst 33443 64 59 33445 33447
= 33439 32245
spec 65 17 33444
refl 33438
law 33451
subst 33449 2552 70 33450 33452
subst 33440 33441 77 33448 33453
* 5 128
+ 7399 59
= 33455 33456
spec 73 17 17018
spec 33457 5 33458
subst 33437 33438 77 33454 33459
* 3387 1
* 1 3387
= 33461 33462
spec 66 18 3803
spec 33463 1 33464
subst 33434 33435 77 33460 33465
gen 33466
gen 33467
gen 33468
mp 81 33432 33469
intro 33470
* 17 32370
+ 69 235
= 33472 33473
imp 72 33474
all 33475
* 5 5110
+ 59 5812
= 33477 33478
ind 72
* 17 7062
= 33481 1
= 69 1
+ 59 0
+ 69 0
= 33485 818
refl 33484
law 33487
subst 33486 0 5812 33381 33488
= 1 33485
add0 59
law 33491
subst 33490 33484 59 33492 33488
subst 33483 33484 33478 33489 33493
= 33481 70
refl 33477
law 33496
subst 33495 5110 1 19414 33497
subst 33482 59 33478 33494 33498
mp 33479 33480 33499
* 127 32385
= 33501 1
* 17 9
* 127 32383
= 33504 1
+ 68 17
* 127 18
+ 33507 127
= 33508 1
+ 71 17
+ 378 163
+ 33511 127
= 33512 1
+ 70 17
+ 69 33514
+ 163 127
+ 378 33516
= 33517 787
mulS 17 1
law 33519
subst 32094 235 33514 33520 32096
refl 33515
law 33522
subst 33518 33514 235 33521 33523
+ 33511 1
+ 378 800
= 33525 33526
+ 22240 1
+ 751 8
= 33528 33529
all 33530
spec 23 69 3803
spec 33531 70 33532
spec 33527 17 33533
subst 33513 33515 33473 33524 33534
= 33508 4516
refl 33506
law 33537
subst 33536 68 71 3803 33538
subst 33509 33510 33473 33535 33539
mulS 17 8
law 33541
subst 33505 33506 33473 33540 33542
= 33501 268
refl 33472
law 33545
subst 33544 32370 9 32388 33546
subst 33502 33503 33473 33543 33547
intro 33548
gen 33549
mp 33476 33500 33550
gen 33551
gen 33552
mp 75 33471 33553
intro 33554
= 236 20918
imp 65 33556
all 33557
= 33339 48
ind 65
= 5812 1
subst 33561 0 48 22191 33343
mp 33559 33560 33562
= 32168 1
= 33398 1
+ 64 5
* 6 17
= 1 33567
spec 62 1 3803
spec 61 5 33569
refl 20918
law 33571
subst 33568 20918 33566 33570 33572
= 33398 42
refl 33396
law 33575
subst 33574 59 64 3803 33576
subst 33565 33566 20918 33573 33577
subst 33564 33396 20918 33578 33403
intro 33579
gen 33580
mp 33558 33563 33581
gen 33582
mp 67 33555 33583
intro 33584
* 6 208
+ 236 208
= 33586 33587
imp 61 33588
all 33589
+ 33339 0
= 28249 33591
ind 61
= 28253 1
= 1 5813
add0 33339
law 33596
refl 33591
law 33598
subst 33595 33591 33339 33597 33599
subst 5172 33339 33591 33600 33376
subst 33594 0 33591 33601 28257
mp 33592 33593 33602
* 183 6
= 33604 1
+ 19631 183
= 33606 1
+ 60 6
+ 69 5
+ 33609 183
= 33610 1
+ 60 5
s 33612
+ 33609 17
s 33614
= 33615 1
+ 33396 1
s 33617
+ 33398 5
s 33619
= 33620 1
+ 33396 208
+ 33398 6
= 33623 32597
refl 33622
law 33625
subst 33624 33396 236 33406 33626
= 1 33623
addS 33396 1
law 33629
subst 33628 33622 33618 33630 33626
subst 33621 33622 33587 33627 33631
= 33615 208
+ 33609 1
+ 818 5
= 33634 33635
+ 475 1
+ 787 5
= 33637 33638
all 33639
spec 29 59 3803
spec 33640 1 33641
spec 33636 5 33642
refl 33613
law 33644
subst 33633 33612 33617 33643 33645
subst 33616 33618 33587 33632 33646
addS 60 5
law 33648
subst 33611 33613 33587 33647 33649
= 33606 32601
subst 33651 58 60 3803 28372
subst 33607 33608 33587 33650 33652
mulS 6 1
law 33654
subst 33605 28370 33587 33653 33655
intro 33656
gen 33657
mp 33590 33603 33658
gen 33659
mp 63 33585 33660
intro 33661
* 51 208
= 33663 208
imp 56 33664
all 33665
* 51 0
= 33667 0
ind 56
mul0 51
law 33670
mp 33668 33669 33671
* 51 6
= 33673 1
+ 55 51
+ 1952 51
= 33676 1
+ 55 0
s 33678
+ 1952 0
s 33680
= 33681 1
subst 23521 55 1 3803 23523
= 33681 208
add0 55
law 33685
refl 33679
law 33687
subst 33684 33678 55 33686 33688
subst 33682 23512 208 33683 33689
addS 55 0
law 33691
subst 33677 33679 208 33690 33692
mulS 51 1
law 33694
subst 33674 33675 208 33693 33695
intro 33696
gen 33697
mp 33666 33672 33698
mp 57 33662 33699
intro 33700
= 16965 1
+ 33339 1
+ 5812 5
= 33704 1
= 33704 13
refl 33703
law 33707
subst 33706 33339 0 33343 33708
subst 33705 2 1 25816 33709
mulS 1 0
law 33711
subst 33702 33703 1 33710 33712
gen 33713
mp 54 33701 33714
intro 33715
* 0 208
= 33717 0
imp 49 33718
all 33719
= 1227 0
ind 49
mp 33721 33722 24107
* 0 6
= 33724 1
+ 48 0
+ 3501 0
= 33727 1
add0 48
law 33729
subst 33728 48 0 3803 33730
mulS 0 1
law 33732
subst 33725 33726 0 33731 33733
intro 33734
gen 33735
mp 33720 33723 33736
mp 50 33716 33737
intro 33738
= 128 25
imp 33740 5851
= 143 8
imp 33742 3902
all 33743
spec 40 17 3803
spec 33744 5 33745
spec 33741 1 33746
= 3475 1
spec 14 5 19407
subst 33748 13 8 33749 3803
subst 6952 42 8 33750 6651
mp 36 33747 33751
intro 33752
gen 33753
gen 33754
gen 33755
mp 47 33739 33756
intro 33757
+ 17 208
= 33759 32370
imp 33760 37
imp 38 33761
all 33762
= 7062 5110
imp 33764 119
ind 38
subst 33307 5110 1 19414 3803
subst 768 7062 1 33767 7068
intro 33768
mp 33765 33766 33769
= 32638 9
inj 25 8
law 33772
+ 127 6
= 33774 1
subst 33775 32370 9 32388 3803
= 1 33774
addS 17 1
law 33778
refl 33759
law 33780
subst 33777 33759 32638 33779 33781
subst 32641 33759 9 33776 33782
mp 33771 33773 33783
mp 36 3803 33784
intro 33785
intro 33786
gen 33787
mp 33763 33770 33788
gen 33789
gen 33790
mp 41 33758 33791
intro 33792
+ 127 18
= 33794 1
+ 3387 5
= 33796 1
+ 6698 1
= 3465 17613
spec 8927 17 8928
spec 33799 1 33800
= 33796 13
refl 19
law 33803
subst 33802 18 6698 6708 33804
subst 33797 33798 31 33801 33805
= 1 33796
+ 3387 1
= 33808 17612
spec 4469 5 4470
spec 33809 1 33810
subst 33807 19 20 33811 33804
subst 33795 19 31 33806 33812
gen 33813
gen 33814
gen 33815
mp 35 33793 33816
intro 33817
+ 17 13
+ 150 17
= 1 33820
spec 4469 1 4470
spec 8926 5 33822
refl 26
law 33824
subst 33821 26 33819 33823 33825
= 33794 128
refl 20
law 33828
subst 33827 8 13 3882 33829
subst 33795 33819 26 33826 33830
subst 33797 20 26 33831 33811
gen 33832
gen 33833
gen 33834
mp 30 33818 33835
intro 33836
+ 18 208
+ 17 32370
= 33838 33839
imp 21 33840
all 33841
+ 8 0
+ 5 5110
= 33843 33844
ind 21
+ 18 0
= 33847 1
= 18 25
= 1 7062
refl 5110
law 33851
subst 33850 5110 1 19414 33852
subst 33849 1 5110 33853 7070
add0 8
law 33855
subst 33848 8 33844 33854 33856
mp 33845 33846 33857
+ 3387 6
= 33859 1
s 19
s 33796
= 33862 1
s 20
s 33794
= 33865 1
+ 17 9
+ 127 32383
= 33868 128
refl 33867
law 33870
subst 33869 9 32370 32391 33871
= 1 33868
addS 17 8
law 33874
subst 33873 33867 33864 33875 33871
subst 33866 33867 33839 33872 33876
= 33862 208
refl 33861
law 33879
subst 33878 19 20 3803 33880
subst 33863 33864 33839 33877 33881
addS 18 1
law 33883
subst 33860 33861 33839 33882 33884
intro 33885
gen 33886
mp 33842 33858 33887
gen 33888
gen 33889
mp 24 33837 33890
intro 33891
= 32370 19378
imp 14 33893
all 33894
= 5110 2
ind 14
= 1 27698
refl 2
law 33899
subst 33898 2 1 25816 33900
subst 33305 1 2 33901 19414
mp 33896 33897 33902
s 13
= 1 19381
spec 11 1 3803
spec 10 5 33906
subst 33905 19378 33904 33907 19426
= 32383 208
refl 9
law 33910
subst 33909 8 13 3803 33911
subst 32384 33904 19378 33908 33912
subst 32609 9 19378 33913 32388
intro 33914
gen 33915
mp 33895 33903 33916
gen 33917
mp 16 33892 33918
intro 33919
+ 6 208
s 32370
= 33921 33922
imp 10 33923
all 33924
+ 208 0
= 33926 19411
ind 10
+ 6 0
= 33929 1
subst 32554 1 5110 33853 32573
add0 208
law 33932
subst 33930 208 19411 33931 33933
mp 33927 33928 33934
+ 183 6
= 33936 1
s 7
s 19384
= 33939 1
s 9
s 32383
= 33942 208
refl 33941
law 33944
subst 33943 9 32370 32391 33945
= 33939 208
refl 33938
law 33948
subst 33947 7 9 3803 33949
subst 33940 33941 33922 33946 33950
addS 6 1
law 33952
subst 33937 33938 33922 33951 33953
intro 33954
gen 33955
mp 33925 33935 33956
gen 33957
mp 12 33920 33958
intro 33959
+ 0 208
= 33961 208
imp 3 33962
all 33963
= 5819 0
ind 3
mp 33965 33966 5821
+ 0 6
= 33968 1
s 2
s 27698
= 33971 208
refl 33970
law 33973
subst 33972 2 1 3803 33974
addS 0 1
law 33976
subst 33969 33970 208 33975 33977
intro 33978
gen 33979
mp 33964 33967 33980
mp 4 33960 33981"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → (n2 = n4))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((n2 = 0) → (n1 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n1) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n8 + n10) = n9) → False)) → False))))))) → ((∀ n7 : Nat, (((n5 + n7) = n6) → False)) → False))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = (n0 * n1)) → False)) → False) → ((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, ((((n2 = (n0 * n3)) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → ((n1 * n2) = n0)) → ((((n1 * n2) = n0) → ((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → (((n2 = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n1) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n3) + n6) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n4) + n6) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → ((((((n0 * n2) = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 * n2)) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (n0 * n2)) → False)) → False) → (((((n0 * n2) * n5) + n6) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → (((n4 = (n0 * n3)) → ((n5 = n3) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((((∀ n4 : Nat, (((n0 * n4) = n1) → False)) → False) → False) → (((∀ n4 : Nat, (((n2 * n4) = n1) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n3) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0))))) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False)))) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n1 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((n1 * n2) = n0) → ((((∀ n4 : Nat, (((n1 * n4) = n2) → False)) → False) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n0) → False)) → False) → ((∀ n4 : Nat, ((((n3 * n3) * n4) = n2) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n1 = (Nat.succ 0)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → ((((n0 * n2) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((n0 * n2) = n1)))))) → (((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))))) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (n0 = n1)) → (((n0 = n1) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = (n0 * n1)) → False)) → False) → False))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False))) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n1) → False)) → False) → False))) → False)) → False) → False)) → False)) → (((((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False))) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n1) → False)) → False) → False))) → False)) → False) → False)) → False) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = (n0 * n1)) → False)) → False) → False)))) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n2) → False)) → False) → False))) → (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n0) → False)) → False) → False))) → ((n1 = (Nat.succ 0)) → False)) → False)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n0) → False)) → False) → False))) → ((n1 = (Nat.succ 0)) → False)) → False) → (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n2) → False)) → False) → False)))) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → (((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (n0 + (Nat.succ 0)))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n1) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((n1 + n2) = (Nat.succ 0))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n3) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n3)) → False)))))) → ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False)))))) → (n2 = n4))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → False)))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → False)))))) → ((((n2 = 0) → (n1 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n1) + n4) = n0))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)))) → (∃ n10 : Nat, ((n8 + n10) = n9)))))))) → (∃ n7 : Nat, ((n5 + n7) = n6))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∃ n3 : Nat, ((n2 * n3) = (n0 * n1))) → (((∃ n3 : Nat, ((n2 * n3) = n1)) → False) → (∃ n3 : Nat, ((n2 = (n0 * n3)) ∧ (∃ n4 : Nat, ((n3 * n4) = n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → (((∃ n3 : Nat, ((n1 * n3) = n0)) → ((n1 * n2) = n0)) ∧ (((n1 * n2) = n0) → (∃ n3 : Nat, ((n1 * n3) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (((n2 = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n1)) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n3) + n6) = n1))))) → ((((n2 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n4) + n6) = (n0 * n1)))))) → (((((n0 * n2) = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 * n2))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (n0 * n2))) ∧ ((((n0 * n2) * n5) + n6) = (n0 * n1)))))) → ((n4 = (n0 * n3)) ∧ (n5 = n3)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (((∃ n4 : Nat, ((n0 * n4) = n1)) → False) → ((∃ n4 : Nat, ((n2 * n4) = n1)) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n3) + n4) = n1))))) → ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0)))))))))))))))))) ∧ ((((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → False)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1)) → ((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, ((n1 * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (n1 + (Nat.succ (Nat.succ 0))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → (((n1 * n2) = n0) → (((∃ n4 : Nat, ((n1 * n4) = n2)) → False) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n0)) → (∃ n4 : Nat, (((n3 * n3) * n4) = n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n1 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) ∧ (∃ n3 : Nat, (((n2 * n2) * n3) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (((n0 * n2) + n3) = n1))))) → ((n0 * n2) = n1)))))) ∧ (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0)))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((∃ n2 : Nat, ((n0 * n2) = n1)) → (n0 = n1)) ∧ ((n0 = n1) → (∃ n2 : Nat, ((n0 * n2) = n1))))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → False))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = (n0 * n1))) → False))) → ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) ∧ ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) → False))) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n1)) → False)))))) ∧ (((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) ∧ ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) → False))) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n1)) → False))))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = (n0 * n1))) → False))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (((∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n2)) → False))) → ((∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n0)) → False))) ∧ (n1 = (Nat.succ 0)))) ∧ (((∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n0)) → False))) ∧ (n1 = (Nat.succ 0))) → (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n2)) → False))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) ∧ ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) ∧ (∃ n3 : Nat, ((n2 + n3) = n1))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))))))))))) ∧ (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0)))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (n0 + (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n1) = (n0 + (Nat.succ 0))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = n0))))) → ((n1 + n2) = (Nat.succ 0)))))))))) :=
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
