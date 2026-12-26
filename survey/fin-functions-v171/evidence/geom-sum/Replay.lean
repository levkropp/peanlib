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
v n5
s 82
= 26 83
z
s 85
+ 86 2
= 87 26
imp 88 10
all 89
imp 90 10
* 86 6
s 92
= 87 93
imp 94 10
all 95
imp 96 10
* 2 93
+ 98 85
= 14 99
imp 100 10
all 101
imp 102 10
imp 103 10
imp 97 104
imp 105 10
s 26
+ 107 2
s 33
* 109 6
s 110
= 108 111
imp 112 10
all 113
imp 114 10
* 2 111
+ 116 26
= 14 117
imp 118 10
all 119
imp 120 10
imp 121 10
imp 115 122
imp 123 10
= 32 40
imp 125 10
all 126
imp 127 10
* 1 4
s 129
= 25 130
imp 131 10
all 132
imp 133 10
* 2 130
+ 135 14
= 82 136
imp 137 10
all 138
imp 139 10
imp 140 10
imp 134 141
imp 142 10
s 86
+ 144 2
= 145 93
imp 146 10
all 147
imp 148 10
+ 98 86
= 14 150
imp 151 10
all 152
imp 153 10
imp 154 10
imp 149 155
imp 156 10
= 25 33
imp 158 10
all 159
imp 160 10
v n16
* 6 162
s 163
+ 164 2
s 24
* 166 0
s 167
= 165 168
imp 169 10
all 170
imp 171 10
* 2 168
+ 173 163
= 4 174
imp 175 10
all 176
imp 177 10
imp 178 10
imp 172 179
imp 180 10
imp 64 181
imp 161 182
all 183
all 184
* 83 6
s 186
= 3 187
imp 188 10
all 189
imp 190 10
* 2 187
+ 192 0
= 14 193
imp 194 10
all 195
imp 196 10
imp 197 10
imp 191 198
imp 199 10
imp 200 10
imp 185 201
imp 202 10
imp 203 10
imp 157 204
imp 205 10
imp 206 10
all 207
imp 208 10
imp 209 10
all 210
imp 211 10
+ 14 6
s 213
+ 214 2
s 1
* 216 4
s 217
= 215 218
imp 219 10
all 220
imp 221 10
* 2 218
+ 223 213
= 82 224
imp 225 10
all 226
imp 227 10
imp 228 10
imp 222 229
imp 230 10
imp 231 10
imp 212 232
imp 233 10
imp 234 10
imp 143 235
imp 236 10
imp 237 10
all 238
imp 239 10
imp 240 10
all 241
imp 242 10
imp 128 243
all 244
imp 245 10
imp 124 246
imp 247 10
imp 248 10
imp 106 249
imp 250 10
imp 251 10
all 252
imp 253 10
imp 254 10
all 255
imp 256 10
v n9
= 25 258
imp 259 10
all 260
imp 261 10
v n11
* 6 263
s 264
+ 265 2
= 266 168
imp 267 10
all 268
imp 269 10
+ 173 264
= 4 271
imp 272 10
all 273
imp 274 10
imp 275 10
imp 270 276
imp 277 10
imp 64 278
imp 262 279
all 280
all 281
+ 83 2
= 283 111
imp 284 10
all 285
imp 286 10
+ 116 82
= 14 288
imp 289 10
all 290
imp 291 10
imp 292 10
imp 287 293
imp 294 10
imp 295 10
imp 282 296
imp 297 10
imp 298 10
imp 157 299
imp 300 10
imp 301 10
all 302
imp 303 10
imp 304 10
all 305
imp 306 10
= 87 0
imp 308 10
all 309
imp 310 10
+ 86 6
= 312 14
imp 311 313
+ 0 2
= 315 86
imp 316 10
all 317
imp 318 10
= 6 85
imp 319 320
imp 321 10
imp 314 322
imp 323 10
= 82 85
= 2 85
imp 325 326
= 32 33
imp 328 10
all 329
imp 330 10
* 26 6
+ 332 2
= 333 14
imp 334 10
imp 331 335
imp 336 10
imp 337 10
all 338
imp 339 10
imp 91 340
imp 341 10
imp 327 342
imp 343 10
= 0 2
imp 344 345
imp 324 346
imp 307 347
imp 257 348
imp 91 349
imp 84 350
all 351
all 352
all 353
all 354
all 355
all 356
all 357
imp 358 10
imp 81 359
imp 360 10"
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
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
= 665 364
imp 717 89
all 718
imp 719 89
* 127 112
+ 721 17
= 722 364
imp 723 89
imp 720 724
imp 725 89
= 7 364
imp 727 89
all 728
imp 729 89
* 127 5
+ 731 1
= 732 364
imp 733 89
imp 730 734
imp 735 89
= 112 5
= 17 1
imp 738 89
imp 737 739
imp 740 89
imp 736 741
imp 726 742
all 743
all 744
all 745
all 746
all 747
all 748
= 17 0
= 5 0
imp 750 751
= 7 127
imp 753 89
all 754
imp 755 89
+ 348 1
= 757 127
imp 758 89
imp 756 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 493 764
imp 765 89
imp 752 766
imp 767 89
imp 750 191
+ 148 1
= 770 127
imp 771 89
imp 756 772
imp 773 89
imp 774 89
all 775
imp 776 89
imp 493 777
imp 778 89
imp 769 779
imp 780 89
imp 781 104
imp 768 782
all 783
all 784
all 785
all 786
+ 69 1
= 788 112
imp 789 89
imp 423 790
imp 791 89
imp 792 768
all 793
all 794
all 795
all 796
* 51 5
s 798
= 216 799
imp 800 89
all 801
imp 802 89
* 1 799
+ 804 0
= 17 805
imp 806 89
all 807
imp 808 89
imp 809 89
imp 803 810
imp 811 89
= 665 799
imp 813 89
all 814
imp 815 89
+ 804 112
= 17 817
imp 818 89
all 819
imp 820 89
imp 821 89
imp 816 822
imp 823 89
= 7 0
imp 825 89
all 826
imp 827 89
s 51
+ 829 1
= 830 799
imp 831 89
all 832
imp 833 89
+ 804 51
= 17 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 834 840
imp 841 89
= 169 519
imp 843 89
all 844
imp 845 89
v n11
* 5 847
s 848
+ 849 1
s 168
* 851 112
s 852
= 850 853
imp 854 89
all 855
imp 856 89
* 1 853
+ 858 848
= 127 859
imp 860 89
all 861
imp 862 89
imp 863 89
imp 857 864
imp 865 89
imp 325 866
imp 846 867
all 868
all 869
* 563 5
s 871
= 665 872
imp 873 89
all 874
imp 875 89
* 1 872
+ 877 112
= 17 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 876 883
imp 884 89
imp 885 89
imp 870 886
imp 887 89
imp 888 89
imp 842 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
s 18
+ 898 1
s 283
* 900 127
s 901
= 899 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 18
= 364 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 89
imp 897 916
imp 917 89
imp 918 89
imp 469 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 828 927
all 928
imp 929 89
imp 824 930
imp 931 89
imp 932 89
imp 812 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 191
all 942
all 943
= 169 0
imp 945 89
all 946
imp 947 89
* 5 512
s 949
+ 950 1
= 951 853
imp 952 89
all 953
imp 954 89
+ 858 949
= 127 956
imp 957 89
all 958
imp 959 89
imp 960 89
imp 955 961
imp 962 89
imp 325 963
imp 948 964
all 965
all 966
imp 824 89
imp 967 968
imp 969 89
imp 970 89
imp 842 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
= 1 51
imp 979 980
all 981
all 982
s 561
* 984 5
s 985
= 665 986
imp 987 89
all 988
imp 989 89
* 1 986
+ 991 112
= 17 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 990 997
imp 998 89
= 7 563
imp 1000 89
all 1001
imp 1002 89
v n12
* 5 1004
s 1005
+ 1006 1
= 1007 853
imp 1008 89
all 1009
imp 1010 89
+ 858 1005
= 127 1012
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
imp 1011 1017
imp 1018 89
imp 325 1019
imp 846 1020
all 1021
all 1022
imp 1023 886
imp 1024 89
imp 1025 89
imp 842 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 916
imp 1035 89
imp 1036 89
imp 469 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 1003 1045
all 1046
imp 1047 89
imp 999 1048
imp 1049 89
imp 1050 89
imp 812 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
s 512
* 1060 5
s 1061
= 562 1062
imp 1063 89
all 1064
imp 1065 89
* 1 1062
+ 1067 127
= 17 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1066 1073
imp 1074 89
= 7 519
imp 1076 89
all 1077
imp 1078 89
v n14
* 5 1080
s 1081
+ 1082 1
= 1083 853
imp 1084 89
all 1085
imp 1086 89
+ 858 1081
= 127 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 1087 1093
imp 1094 89
imp 325 1095
imp 846 1096
all 1097
all 1098
imp 1099 886
imp 1100 89
imp 1101 89
imp 842 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 916
imp 1111 89
imp 1112 89
imp 469 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1079 1121
all 1122
imp 1123 89
imp 1075 1124
imp 1125 89
imp 1126 89
imp 812 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
= 169 690
imp 1136 89
all 1137
imp 1138 89
v n9
* 5 1140
s 1141
+ 1142 1
= 1143 853
imp 1144 89
all 1145
imp 1146 89
+ 858 1141
= 127 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1147 1153
imp 1154 89
imp 325 1155
imp 1139 1156
all 1157
all 1158
= 665 1062
imp 1160 89
all 1161
imp 1162 89
+ 1067 112
= 17 1164
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 1163 1169
imp 1170 89
imp 1171 89
imp 1159 1172
imp 1173 89
imp 1174 89
imp 842 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
= 17 8
imp 1184 89
imp 1183 1185
imp 1186 89
imp 1187 89
imp 1135 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1059 1196
all 1197
all 1198
all 1199
= 169 1060
imp 1201 89
all 1202
imp 1203 89
* 5 519
s 1205
+ 1206 1
= 1207 853
imp 1208 89
all 1209
imp 1210 89
+ 858 1205
= 127 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1211 1217
imp 1218 89
imp 325 1219
imp 1204 1220
all 1221
all 1222
imp 999 89
imp 1223 1224
imp 1225 89
imp 1226 89
imp 842 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
* 5 690
s 1236
+ 1237 1
= 1238 853
imp 1239 89
all 1240
imp 1241 89
+ 858 1236
= 127 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1242 1248
imp 1249 89
imp 325 1250
imp 846 1251
all 1252
all 1253
imp 1254 886
imp 1255 89
imp 1256 89
imp 842 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
* 1 112
= 5 1266
imp 1267 89
imp 1265 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1235 1273
all 1274
all 1275
all 1276
= 562 872
imp 1278 89
all 1279
imp 1280 89
+ 877 127
= 17 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
imp 1281 1287
imp 1288 89
imp 1289 89
imp 1254 1290
imp 1291 89
imp 1292 89
imp 842 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1265 104
imp 1301 1302
all 1303
all 1304
all 1305
all 1306
* 168 690
s 1308
= 7 1309
imp 1310 89
all 1311
imp 1312 89
* 1 1309
+ 1314 5
= 1140 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 1313 1320
imp 1321 89
imp 1322 528
imp 511 1323
all 1324
all 1325
= 169 112
imp 1327 89
all 1328
imp 1329 89
= 364 643
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 641 1335
imp 1336 89
imp 1337 528
imp 1330 1338
imp 1326 1339
all 1340
all 1341
all 1342
all 1343
all 1344
all 1345
all 1346
imp 683 1220
all 1348
all 1349
imp 679 89
imp 1350 1351
imp 1352 89
imp 1353 89
imp 842 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
* 112 364
s 1363
+ 1364 1
= 1365 986
imp 1366 89
all 1367
imp 1368 89
+ 991 1363
= 17 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1369 1375
imp 1376 89
imp 1377 89
imp 1223 1378
imp 1379 89
imp 1380 89
imp 842 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1362 1389
all 1390
all 1391
all 1392
s 519
= 169 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 1251
all 1399
all 1400
s 563
* 1402 5
s 1403
= 665 1404
imp 1405 89
all 1406
imp 1407 89
* 1 1404
+ 1409 112
= 17 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 1408 1415
imp 1416 89
imp 1417 89
imp 1401 1418
imp 1419 89
imp 1420 89
imp 842 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
* 5 112
= 1 1430
imp 1429 1431
imp 1301 1432
all 1433
all 1434
all 1435
all 1436
= 7 512
imp 1438 89
all 1439
imp 1440 89
imp 1441 1121
all 1442
imp 1443 89
imp 1289 1444
imp 1445 89
imp 1446 89
imp 812 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 846 1156
all 1456
all 1457
imp 1458 886
imp 1459 89
imp 1460 89
imp 842 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
+ 148 51
= 1470 1
imp 1469 1471
imp 1455 1472
all 1473
all 1474
all 1475
imp 194 1476
all 1477
all 1478
= 512 563
= 216 512
imp 1481 89
all 1482
imp 1483 89
+ 1060 1
* 1394 5
s 1486
= 1485 1487
imp 1488 89
all 1489
imp 1490 89
* 1 1487
+ 1492 512
= 17 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1491 1498
imp 1499 89
= 7 690
imp 1501 89
all 1502
imp 1503 89
v n16
* 5 1505
s 1506
+ 1507 1
= 1508 853
imp 1509 89
all 1510
imp 1511 89
+ 858 1506
= 127 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 1512 1518
imp 1519 89
imp 325 1520
imp 846 1521
all 1522
all 1523
imp 1524 886
imp 1525 89
imp 1526 89
imp 842 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 916
imp 1536 89
imp 1537 89
imp 469 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1504 1546
all 1547
imp 1548 89
imp 1500 1549
imp 1550 89
imp 1551 89
imp 812 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
= 169 1140
imp 1561 89
all 1562
imp 1563 89
imp 1564 867
all 1565
all 1566
+ 563 1
= 1568 1487
imp 1569 89
all 1570
imp 1571 89
+ 1492 364
= 17 1573
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
imp 1572 1578
imp 1579 89
imp 1580 89
imp 1567 1581
imp 1582 89
imp 1583 89
imp 842 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
+ 51 5
= 1593 17
imp 493 1594
= 113 51
imp 1596 89
all 1597
imp 1598 89
imp 1599 751
imp 1600 89
imp 1595 1601
imp 1602 89
= 364 0
imp 1604 191
* 512 5
+ 1606 1
= 1607 17
imp 1608 89
imp 1079 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1484 1614
imp 1615 89
imp 1605 1616
imp 1617 89
= 112 1
imp 1618 1619
imp 1603 1620
imp 1592 1621
imp 1560 1622
imp 1484 1623
imp 1480 1624
all 1625
all 1626
all 1627
all 1628
all 1629
all 1630
all 1631
hyp
mp 716 1633 1633
mp 1632 1634 1633
intro 1635
intro 1636
= 112 0
imp 1604 1638
* 512 127
+ 1640 1
= 1641 17
imp 1642 89
imp 1079 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1484 1648
imp 1649 89
imp 1639 1650
imp 1651 89
= 512 0
= 127 0
imp 1653 1654
= 216 519
imp 1656 89
all 1657
imp 1658 89
* 519 364
+ 1660 1
= 1661 112
imp 1662 89
imp 1504 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1659 1668
imp 1669 89
imp 1655 1670
imp 1671 89
imp 1653 191
* 519 5
+ 1674 1
= 1675 112
imp 1676 89
imp 1504 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1659 1682
imp 1683 89
imp 1673 1684
imp 1685 89
= 127 1
imp 1686 1687
imp 1672 1688
= 519 0
imp 1690 751
= 216 690
imp 1692 89
all 1693
imp 1694 89
= 7 1140
imp 1696 89
all 1697
imp 1698 89
* 690 17
+ 1700 1
= 1701 127
imp 1702 89
imp 1699 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1695 1708
imp 1709 89
imp 1691 1710
imp 1711 89
imp 1690 191
* 690 5
+ 1714 1
= 1715 127
imp 1716 89
imp 1699 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1695 1722
imp 1723 89
imp 1713 1724
imp 1725 89
imp 1726 104
imp 1712 1727
all 1728
= 757 364
imp 1730 89
imp 756 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 493 1736
imp 1737 89
imp 752 1738
imp 1739 89
= 770 364
imp 1741 89
imp 756 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 493 1747
imp 1748 89
imp 769 1749
imp 1750 89
imp 1751 104
imp 1740 1752
all 1753
all 1754
spec 786 5 1633
spec 1755 364 1756
spec 1729 112 1757
spec 1689 1 1758
* 364 112
+ 1760 0
= 1761 5
imp 1762 89
imp 1484 1763
imp 1764 89
imp 1645 1672
imp 1679 1712
all 1767
= 788 127
imp 1769 89
imp 423 1770
imp 1771 89
imp 1772 1740
all 1773
all 1774
spec 796 5 1633
spec 1775 364 1776
spec 1768 112 1777
spec 1766 0 1778
mp 1484 1633 1633
+ 1640 0
= 1781 1
= 1 17
+ 51 1760
= 1593 1784
+ 1 1640
= 42 1786
= 17 1640
imp 1787 1788
+ 1 112
= 1790 13
imp 1791 737
all 1792
spec 46 5 1633
spec 1793 1760 1794
spec 1789 51 1795
+ 51 17
= 1797 1
+ 51 1640
= 1 1799
= 1799 1
+ 1760 51
+ 1394 1
s 690
* 1804 5
s 1805
= 1803 1806
imp 1807 89
all 1808
imp 1809 89
* 1 1806
+ 1811 519
= 17 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 1810 1817
imp 1818 89
v n17
* 5 1820
s 1821
+ 1822 1
= 1823 853
imp 1824 89
all 1825
imp 1826 89
+ 858 1821
= 127 1828
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1827 1833
imp 1834 89
imp 325 1835
imp 846 1836
all 1837
all 1838
imp 1839 886
imp 1840 89
imp 1841 89
imp 842 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 916
imp 1851 89
imp 1852 89
imp 469 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1699 1861
all 1862
imp 1863 89
imp 1819 1864
imp 1865 89
imp 1866 89
imp 812 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
v n10
= 169 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 1020
all 1881
all 1882
= 665 1806
imp 1884 89
all 1885
imp 1886 89
+ 1811 112
= 17 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1887 1893
imp 1894 89
imp 1895 89
imp 1883 1896
imp 1897 89
imp 1898 89
imp 842 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
+ 1640 51
= 1908 1
imp 1907 1909
imp 1875 1910
s 1140
* 1912 5
s 1913
= 562 1914
imp 1915 89
all 1916
imp 1917 89
* 1 1914
+ 1919 127
= 17 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1918 1925
imp 1926 89
= 7 1876
imp 1928 89
all 1929
imp 1930 89
v n18
* 5 1932
s 1933
+ 1934 1
= 1935 853
imp 1936 89
all 1937
imp 1938 89
+ 858 1933
= 127 1940
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 1939 1945
imp 1946 89
imp 325 1947
imp 846 1948
all 1949
all 1950
imp 1951 886
imp 1952 89
imp 1953 89
imp 842 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 916
imp 1963 89
imp 1964 89
imp 469 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1931 1973
all 1974
imp 1975 89
imp 1927 1976
imp 1977 89
imp 1978 89
imp 812 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
= 169 847
imp 1988 89
all 1989
imp 1990 89
v n13
* 5 1992
s 1993
+ 1994 1
= 1995 853
imp 1996 89
all 1997
imp 1998 89
+ 858 1993
= 127 2000
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
imp 1999 2005
imp 2006 89
imp 325 2007
imp 1991 2008
all 2009
all 2010
= 665 1914
imp 2012 89
all 2013
imp 2014 89
+ 1919 112
= 17 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 2015 2021
imp 2022 89
imp 2023 89
imp 2011 2024
imp 2025 89
imp 2026 89
imp 842 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
+ 1674 51
= 2036 1
imp 2035 2037
imp 1987 2038
all 2039
v n19
* 5 2041
s 2042
+ 2043 1
= 2044 853
imp 2045 89
all 2046
imp 2047 89
+ 858 2042
= 127 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 2048 2054
imp 2055 89
imp 325 2056
imp 846 2057
all 2058
all 2059
imp 2060 886
imp 2061 89
imp 2062 89
imp 842 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 916
imp 2072 89
imp 2073 89
imp 469 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 1441 2082
all 2083
imp 2084 89
imp 1289 2085
imp 2086 89
imp 2087 89
imp 812 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
+ 1714 51
= 2097 1
imp 1110 2098
imp 2096 2099
all 2100
all 2101
= 519 193
v n20
* 5 2104
s 2105
+ 2106 1
= 2107 853
imp 2108 89
all 2109
imp 2110 89
+ 858 2105
= 127 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2111 2117
imp 2118 89
imp 325 2119
imp 846 2120
all 2121
all 2122
imp 2123 886
imp 2124 89
imp 2125 89
imp 842 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 916
imp 2135 89
imp 2136 89
imp 469 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 1441 2145
all 2146
imp 2147 89
imp 1289 2148
imp 2149 89
imp 2150 89
imp 812 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
v n15
* 5 2160
s 2161
+ 2162 1
= 2163 853
imp 2164 89
all 2165
imp 2166 89
+ 858 2161
= 127 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2167 2173
imp 2174 89
imp 325 2175
imp 846 2176
all 2177
all 2178
imp 2179 886
imp 2180 89
imp 2181 89
imp 842 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 1471
imp 2159 2191
all 2192
all 2193
all 2194
imp 2103 2195
spec 1478 512 1633
spec 2196 364 2197
mp 1480 2198 1633
spec 2102 127 2199
spec 2040 112 2200
spec 1911 17 2201
mp 1560 2202 1633
mp 1592 2203 1633
+ 51 1363
= 1 1908
+ 1363 51
* 127 512
+ 2208 1
+ 1 2208
= 2209 2210
spec 15 1363 1633
spec 2211 51 2212
+ 1 51
= 1908 2214
* 512 1
* 1 512
= 2216 2217
spec 66 364 1633
spec 2218 112 2219
refl 1802
law 2221
subst 2215 1760 1363 2220 2222
subst 1909 2207 2205 2213 2223
subst 2206 1802 2205 2224 2222
= 1799 216
refl 1784
law 2227
subst 2226 1760 1363 2220 2228
subst 1801 2205 1802 2225 2229
subst 1801 1802 17 2204 2230
subst 1800 1784 17 2231 2228
mp 1595 1633 1633
intro 2233
intro 2234
mp 1602 1633 2235
intro 2236
dne 2237
= 1784 17
spec 491 1760 1633
mp 2239 2240 2231
intro 2241
mp 493 2238 2242
subst 1798 17 1784 2232 2243
mp 1785 1796 2244
refl 5
law 2246
subst 1783 5 1760 2245 2247
= 1 1640
refl 1760
law 2250
subst 2249 1760 1363 2220 2251
+ 1363 0
add0 1363
law 2254
+ 1 0
= 1781 2256
refl 1761
law 2258
subst 2257 1760 1363 2220 2259
subst 1782 2253 1363 2255 2260
subst 1782 1363 1760 2252 2261
subst 1782 1760 5 2248 2262
mp 1762 1780 2263
intro 2264
mp 1765 1779 2265
mp 1652 1759 2266
mp 1618 2267 1633
intro 2268
intro 2269
intro 2270
intro 2271
intro 2272
intro 2273
gen 2274
gen 2275
gen 2276
gen 2277
gen 2278
gen 2279
gen 2280
mp 1632 1637 2281
intro 2282
= 562 1404
imp 2284 89
all 2285
imp 2286 89
+ 1409 127
= 17 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2287 2293
imp 2294 89
= 7 1060
imp 2296 89
all 2297
imp 2298 89
imp 2299 1121
all 2300
imp 2301 89
imp 2295 2302
imp 2303 89
imp 2304 89
imp 812 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 1398 1156
all 2314
all 2315
imp 2316 1418
imp 2317 89
imp 2318 89
imp 842 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 1471
imp 2313 2328
all 2329
all 2330
imp 1475 2331
all 2332
= 562 799
imp 2334 89
all 2335
imp 2336 89
+ 804 127
= 17 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2337 2343
imp 2344 89
imp 846 2008
all 2346
all 2347
imp 2348 886
imp 2349 89
imp 2350 89
imp 842 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 916
imp 2360 89
imp 2361 89
imp 469 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 828 2370
all 2371
imp 2372 89
imp 2345 2373
imp 2374 89
imp 2375 89
imp 812 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 948 1251
all 2385
all 2386
imp 2387 968
imp 2388 89
imp 2389 89
imp 842 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
+ 69 51
= 2399 1
imp 2398 2400
imp 2384 2401
all 2402
all 2403
ind 1475
+ 348 51
= 2406 1
* 17 0
+ 2408 51
* 112 0
+ 2410 51
= 2411 1
= 1 5
imp 948 1156
all 2414
all 2415
imp 2416 968
imp 2417 89
imp 2418 89
imp 842 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 980
spec 982 112 1633
spec 2428 1 2429
mp 2398 2430 1633
refl 1
law 2432
subst 2413 1 51 2431 2433
+ 0 51
spec 3 51 1633
= 2411 2214
mul0 17
law 2438
refl 2409
law 2440
subst 2437 2408 0 2439 2441
subst 2412 2435 51 2436 2442
subst 2412 51 1 2434 2443
+ 238 51
= 2406 2445
imp 828 1121
all 2447
imp 2448 89
imp 824 2449
imp 2450 89
imp 2451 89
imp 812 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 191
spec 943 112 1633
spec 2461 5 2462
mp 2384 2463 1633
refl 2399
law 2465
subst 2446 5 0 2464 2466
subst 2407 2409 1 2444 2467
intro 2468
intro 2469
gen 2470
gen 2471
mp 2404 2405 2472
= 562 1487
imp 2474 89
all 2475
imp 2476 89
+ 1492 127
= 17 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2477 2483
imp 2484 89
imp 2485 1549
imp 2486 89
imp 2487 89
imp 812 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
= 665 1487
imp 2497 89
all 2498
imp 2499 89
+ 1492 112
= 17 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2500 2506
imp 2507 89
imp 2508 89
imp 1567 2509
imp 2510 89
imp 2511 89
imp 842 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
= 112 8
imp 2521 89
imp 2520 2522
imp 2523 89
imp 2524 89
imp 2496 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
s 1060
* 2533 5
s 2534
= 665 2535
imp 2536 89
all 2537
imp 2538 89
* 1 2535
+ 2540 112
= 17 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2539 2546
imp 2547 89
= 7 1394
imp 2549 89
all 2550
imp 2551 89
imp 2190 916
imp 2553 89
imp 2554 89
imp 469 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2552 2563
all 2564
imp 2565 89
imp 2548 2566
imp 2567 89
imp 2568 89
imp 812 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
= 562 1806
imp 2578 89
all 2579
imp 2580 89
+ 1811 127
= 17 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2581 2587
imp 2588 89
imp 2589 1864
imp 2590 89
imp 2591 89
imp 812 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 1907 1185
imp 2601 89
imp 2602 89
imp 2600 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2577 2611
imp 1003 1546
all 2613
imp 2614 89
imp 999 2615
imp 2616 89
imp 2617 89
imp 812 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 1079 1973
all 2627
imp 2628 89
imp 1075 2629
imp 2630 89
imp 2631 89
imp 812 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 1139 2008
all 2641
all 2642
imp 2643 1172
imp 2644 89
imp 2645 89
imp 842 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 1185
imp 2655 89
imp 2656 89
imp 2640 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2626 2665
all 2666
spec 1199 127 1633
spec 2667 17 2668
spec 2612 5 2669
mp 2313 2670 1633
+ 146 51
= 2672 5
= 1802 17
* 364 8
+ 2675 51
* 512 18
+ 2677 51
= 2678 1
* 364 5
+ 2680 51
* 364 1
+ 2681 2682
* 512 17
+ 2684 51
+ 2685 1606
= 2686 1
+ 1 2682
+ 5 1606
= 2689 1
* 1 563
* 5 1060
= 2692 1
= 1 112
= 169 1912
imp 2695 89
all 2696
imp 2697 89
imp 2698 867
all 2699
all 2700
s 1394
* 2702 5
s 2703
= 1568 2704
imp 2705 89
all 2706
imp 2707 89
* 1 2704
+ 2709 364
= 17 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2708 2715
imp 2716 89
imp 2717 89
imp 2701 2718
imp 2719 89
imp 2720 89
imp 842 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2589 89
imp 1883 2730
imp 2731 89
imp 2732 89
imp 842 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
s 1876
= 169 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 1020
all 2747
all 2748
s 1804
* 2750 5
s 2751
= 665 2752
imp 2753 89
all 2754
imp 2755 89
* 1 2752
+ 2757 112
= 17 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2756 2763
imp 2764 89
imp 2765 89
imp 2749 2766
imp 2767 89
imp 2768 89
imp 842 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
= 1 1205
imp 2777 2778
imp 2741 2779
imp 1927 89
imp 2011 2781
imp 2782 89
imp 2783 89
imp 842 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
s 847
= 169 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 2008
all 2798
all 2799
s 1912
* 2801 5
s 2802
= 665 2803
imp 2804 89
all 2805
imp 2806 89
* 1 2803
+ 2808 112
= 17 2809
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
imp 2807 2814
imp 2815 89
imp 2816 89
imp 2800 2817
imp 2818 89
imp 2819 89
imp 842 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
= 1 1236
imp 2828 2829
imp 2792 2830
all 2831
imp 1099 1290
imp 2833 89
imp 2834 89
imp 842 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 1398 1096
all 2844
all 2845
imp 2846 1418
imp 2847 89
imp 2848 89
imp 842 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
= 1 1141
imp 2857 2858
imp 2843 2859
all 2860
all 2861
spec 1436 512 1633
spec 2862 127 2863
spec 2832 1 2864
spec 2780 17 2865
mp 2520 2866 1633
mp 2729 2867 1633
refl 17
law 2869
subst 2694 17 2217 2868 2870
= 2692 59
= 1 519
refl 512
law 2874
subst 2873 512 563 1633 2875
refl 2691
law 2877
subst 2872 563 512 2876 2878
subst 2693 2217 17 2871 2879
* 1 364
+ 1 2881
= 1 2692
+ 51 364
* 1 2884
+ 51 512
* 5 2886
= 2887 1
+ 52 2881
* 5 51
+ 2890 949
+ 1 949
= 2891 2892
spec 53 1 1633
refl 2889
law 2895
subst 2893 52 1 2894 2896
* 5 216
+ 2890 59
= 2898 2899
spec 74 1 1633
spec 73 51 2901
spec 2900 364 2902
subst 2888 2889 2882 2897 2903
= 1060 1
+ 364 51
+ 512 1
+ 1 512
= 2907 2908
spec 15 364 1633
spec 2909 51 2910
+ 512 51
= 1 2912
= 2912 1
+ 364 0
s 2915
+ 512 0
s 2917
= 2918 193
add0 364
law 2920
refl 2916
law 2922
subst 2919 2915 364 2921 2923
addS 364 0
law 2925
subst 2914 2916 563 2924 2926
refl 2906
law 2928
subst 2913 2906 563 2927 2929
subst 2905 2906 2884 2911 2930
subst 2872 563 2884 2931 2878
subst 2693 2885 2882 2904 2932
subst 2883 2691 2882 2933 2878
= 2689 8
spec 2218 1 2219
refl 2688
law 2937
subst 2935 2682 2881 2936 2938
subst 2690 2882 2691 2934 2939
subst 2690 2691 17 2880 2940
+ 1 1606
= 2686 2942
= 1568 1806
imp 2944 89
all 2945
imp 2946 89
+ 1811 364
= 17 2948
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 2947 2953
imp 2954 89
imp 2955 1864
imp 2956 89
imp 2957 89
imp 812 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
= 2685 1
imp 1907 2967
imp 2966 2968
spec 2040 5 1633
spec 2969 1 2970
mp 2496 2971 1633
mp 2520 2972 1633
refl 2683
law 2974
subst 2943 2681 1 2973 2975
subst 2687 2688 17 2941 2976
* 5 364
+ 2881 2978
+ 51 2979
= 1 2686
+ 51 2978
+ 2982 2881
* 17 512
+ 51 2984
+ 2985 949
= 2986 1
+ 2978 2881
+ 51 2988
+ 2984 949
+ 51 2990
= 2991 216
+ 2984 1
+ 1 2984
= 2993 2994
spec 15 2978 1633
spec 2995 2881 2996
refl 2989
law 2998
subst 2992 2988 2979 2997 2999
+ 2985 1
+ 51 2993
= 3001 3002
+ 1593 1
+ 51 8
= 3004 3005
all 3006
spec 23 51 1633
spec 3007 2978 3008
spec 3003 2881 3009
subst 2987 2989 2980 3000 3010
+ 2982 2682
+ 2985 1606
= 3013 3001
refl 3012
law 3015
subst 3014 2682 2881 2936 3016
+ 2978 51
spec 2995 51 2996
= 2685 2214
spec 2218 5 2219
refl 2681
law 3022
subst 3020 2680 2978 3021 3023
subst 2967 3018 2982 3019 3024
subst 2943 2681 2982 3025 2975
subst 2687 3012 2983 3017 3026
subst 2687 2983 2980 3011 3027
subst 2981 2683 2980 3028 2975
+ 2979 51
+ 949 2984
+ 3031 51
= 3032 1
+ 2881 2982
+ 949 216
+ 949 1
+ 51 3036
= 3035 3037
* 17 519
+ 3039 8
+ 3039 1
+ 5 3041
= 3040 3042
all 3043
spec 34 2881 1633
spec 3044 51 3045
spec 3038 2978 3046
+ 2881 3018
+ 2984 51
+ 949 3049
= 3050 3036
refl 3048
law 3052
subst 3051 3018 2982 3019 3053
+ 3031 1
+ 949 2993
= 3055 3056
+ 3039 5
+ 3058 1
= 3059 3040
all 3060
spec 23 2881 1633
spec 3061 2978 3062
spec 3057 51 3063
subst 3033 3048 3034 3054 3064
subst 3033 3034 2980 3047 3065
= 2678 2214
= 2677 1
* 364 13
+ 5 17
* 512 3070
= 3071 1
+ 2682 2680
+ 1606 2684
= 3074 1
+ 2881 2680
+ 949 2684
= 3077 3036
refl 3076
law 3079
subst 3078 2680 2978 3021 3080
+ 1 2684
= 3074 3082
refl 3073
law 3084
subst 3083 2682 2881 2936 3085
subst 3075 3076 2979 3081 3086
* 512 8
+ 1606 2216
= 3088 3089
* 519 8
* 519 1
+ 1674 3092
= 3091 3093
all 3094
spec 74 364 1633
spec 3095 1 3096
spec 3090 5 3097
subst 3072 3073 2979 3087 3098
= 2677 2216
= 25 42
spec 15 5 1633
spec 3101 1 3102
refl 2675
law 3104
subst 3100 8 13 3103 3105
subst 3068 3069 2979 3099 3106
refl 2676
law 3108
subst 3067 2675 2979 3107 3109
subst 2679 3030 2980 3066 3110
subst 2679 2980 2683 3029 3111
subst 2679 2683 17 2977 3112
+ 2216 51
= 1908 3114
subst 3115 112 8 1633 2222
subst 1909 2676 17 3113 3116
intro 3117
mp 2521 1633 1633
intro 3119
intro 3120
mp 2523 1633 3121
intro 3122
dne 3123
mp 2521 3118 3124
intro 3125
mp 2520 1633 1633
intro 3127
intro 3128
mp 2523 1633 3129
intro 3130
dne 3131
mp 2520 3126 3132
intro 3133
mp 2524 1633 1633
intro 3135
intro 3136
mp 2526 1633 3137
intro 3138
dne 3139
mp 2524 3134 3140
intro 3141
mp 2496 1633 1633
intro 3143
intro 3144
mp 2526 1633 3145
intro 3146
dne 3147
mp 2496 3142 3148
intro 3149
mp 2527 3150 1633
mp 2674 1633 3151
intro 3152
gen 3153
mp 2529 1633 3154
intro 3155
dne 3156
mp 2673 1633 3157
intro 3158
gen 3159
mp 2532 2671 3160
intro 3161
dne 3162
intro 3163
intro 3164
gen 3165
gen 3166
intro 3167
gen 3168
mp 2333 2473 3169
intro 3170
gen 3171
gen 3172
mp 1479 2283 3173
intro 3174
s 2208
+ 3176 1
= 3177 1404
imp 3178 89
all 3179
imp 3180 89
+ 1409 2208
= 17 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3181 3187
imp 3188 89
imp 3189 89
imp 1401 3190
imp 3191 89
imp 3192 89
imp 842 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
= 169 1804
imp 3202 89
all 3203
imp 3204 89
imp 3205 1156
all 3206
all 3207
= 562 2535
imp 3209 89
all 3210
imp 3211 89
+ 2540 127
= 17 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3212 3218
imp 3219 89
imp 3220 89
imp 3208 3221
imp 3222 89
imp 3223 89
imp 842 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 2548 89
imp 3208 3233
imp 3234 89
imp 3235 89
imp 842 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 104
imp 3232 3245
* 5 1876
s 3247
+ 3248 1
= 3249 853
imp 3250 89
all 3251
imp 3252 89
+ 858 3247
= 127 3254
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
imp 3253 3259
imp 3260 89
imp 325 3261
imp 2698 3262
all 3263
all 3264
= 562 2704
imp 3266 89
all 3267
imp 3268 89
+ 2709 127
= 17 3270
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
imp 3269 3275
imp 3276 89
imp 3277 89
imp 3265 3278
imp 3279 89
imp 3280 89
imp 842 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
= 665 2704
imp 3290 89
all 3291
imp 3292 89
+ 2709 112
= 17 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3293 3299
imp 3300 89
imp 3301 89
imp 3265 3302
imp 3303 89
imp 3304 89
imp 842 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 104
imp 3289 3314
all 3315
imp 870 1290
imp 3317 89
imp 3318 89
imp 842 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 897 104
imp 3327 3328
all 3329
all 3330
spec 1306 112 1633
spec 3331 168 3332
spec 3316 1 3333
spec 3246 1430 3334
mp 1429 3335 1633
* 112 519
s 3337
+ 3338 1
= 3339 2535
imp 3340 89
all 3341
imp 3342 89
+ 2540 3337
= 17 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 3343 3349
imp 3350 89
imp 3351 89
imp 3208 3352
imp 3353 89
imp 3354 89
imp 842 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 1183 3363
imp 683 3262
all 3365
all 3366
imp 3367 1351
imp 3368 89
imp 3369 89
imp 842 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 1204 3262
all 3379
all 3380
* 112 690
s 3382
+ 3383 1
= 3384 986
imp 3385 89
all 3386
imp 3387 89
+ 991 3382
= 17 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3388 3394
imp 3395 89
imp 3396 89
imp 3381 3397
imp 3398 89
imp 3399 89
imp 842 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3378 3408
all 3409
spec 1392 112 1633
spec 3410 17 3411
spec 3364 5 3412
mp 1301 3413 1633
mp 3201 3336 3414
intro 3415
intro 3416
gen 3417
gen 3418
gen 3419
gen 3420
mp 1437 3175 3421
intro 3422
* 364 519
s 3424
+ 3425 1
= 3426 2535
imp 3427 89
all 3428
imp 3429 89
+ 2540 3424
= 17 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3430 3436
imp 3437 89
imp 3438 89
imp 3208 3439
imp 3440 89
imp 3441 89
imp 842 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
= 7 381
imp 3451 89
all 3452
imp 3453 89
* 1 381
+ 3455 5
= 512 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3454 3461
imp 3462 89
imp 3463 325
imp 3205 3464
all 3465
all 3466
imp 3467 89
imp 3438 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 528 325
imp 2698 3476
all 3477
all 3478
imp 3479 89
imp 3301 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
* 17 127
= 1140 692
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
imp 689 3494
imp 3495 89
imp 3496 325
imp 683 3497
all 3498
all 3499
imp 3500 89
imp 679 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
all 3509
all 3510
spec 715 5 1633
spec 3511 1 3512
spec 713 283 3513
spec 3488 3489 3514
* 512 690
s 3516
+ 3517 1
= 3518 2704
imp 3519 89
all 3520
imp 3521 89
+ 2709 3516
= 17 3523
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 3522 3528
imp 3529 89
imp 3530 89
imp 3265 3531
imp 3532 89
imp 3533 89
imp 842 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 2746 867
all 3543
all 3544
* 519 1140
s 3546
+ 3547 1
= 3548 2752
imp 3549 89
all 3550
imp 3551 89
+ 2757 3546
= 17 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3552 3558
imp 3559 89
imp 3560 89
imp 3545 3561
imp 3562 89
imp 3563 89
imp 842 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
= 112 835
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 834 3577
imp 3578 89
= 364 318
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 307 3584
imp 3585 89
= 364 3254
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3253 3591
imp 3592 89
imp 3586 3593
imp 2698 3594
all 3595
all 3596
= 112 3523
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3522 3602
imp 3603 89
imp 3604 89
imp 3597 3605
imp 3606 89
imp 3607 89
imp 3579 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
spec 3570 5 1633
spec 3611 1 1633
* 51 112
s 3616
= 830 3617
imp 3618 89
all 3619
imp 3620 89
* 1 3617
+ 3622 51
= 127 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3621 3628
imp 3629 89
= 216 1060
imp 3631 89
all 3632
imp 3633 89
= 216 1394
imp 3635 89
all 3636
imp 3637 89
* 51 127
s 3639
= 7 3640
imp 3641 89
all 3642
imp 3643 89
* 1 3640
+ 3645 5
= 364 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 3644 3651
imp 3652 89
* 51 17
s 3654
= 7 3655
imp 3656 89
all 3657
imp 3658 89
* 1 3655
+ 3660 5
= 112 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3659 3666
imp 3667 89
imp 3653 3668
imp 3638 3669
spec 3466 0 1633
spec 3670 51 3671
spec 220 364 1633
mp 3634 3672 3673
mp 3630 3674 1633
mp 842 1633 3675
= 5 519
imp 3677 89
* 851 364
s 3679
= 1143 3680
imp 3681 89
all 3682
imp 3683 89
* 1 3680
+ 3685 1141
= 512 3686
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
imp 3684 3691
imp 3692 89
+ 851 1
= 3694 1804
imp 3695 89
all 3696
imp 3697 89
+ 900 1
= 3699 1912
imp 3700 89
all 3701
imp 3702 89
* 900 512
s 3704
= 7 3705
imp 3706 89
all 3707
imp 3708 89
* 1 3705
+ 3710 5
= 519 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 3709 3716
imp 3717 89
= 7 902
imp 3719 89
all 3720
imp 3721 89
+ 907 5
= 364 3723
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
imp 3722 3728
imp 3729 89
imp 3718 3730
imp 3703 3731
* 1 690
imp 699 3463
imp 2746 3734
all 3735
spec 3736 6 1633
spec 3732 3733 3737
= 665 5
imp 3739 89
all 3740
imp 3741 89
= 3699 6
imp 3743 89
all 3744
imp 3745 89
imp 3742 3746
spec 175 6 1633
spec 3747 519 3748
mp 1139 3749 1633
mp 3698 3738 3750
= 665 1140
imp 3752 89
all 3753
imp 3754 89
* 283 512
s 3756
= 7 3757
imp 3758 89
all 3759
imp 3760 89
* 1 3757
+ 3762 5
= 519 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3761 3768
imp 3769 89
= 3249 3705
imp 3771 89
all 3772
imp 3773 89
+ 3710 3247
= 519 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3774 3780
imp 3781 89
imp 3770 3782
imp 3755 3783
* 851 519
s 3785
= 850 3786
imp 3787 89
all 3788
imp 3789 89
* 1 3786
+ 3791 848
= 690 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 3790 3797
imp 3798 89
imp 699 3799
imp 1880 3800
all 3801
spec 3802 5 1633
spec 3784 1 3803
mp 1139 3804 1633
all 3736
imp 2797 1323
all 3807
all 3808
= 665 1912
imp 3810 89
all 3811
imp 3812 89
imp 624 3770
imp 3813 3814
imp 3809 3815
s 1004
= 169 3817
imp 3818 89
all 3819
imp 3820 89
* 168 1140
s 3822
= 7 3823
imp 3824 89
all 3825
imp 3826 89
* 1 3823
+ 3828 5
= 1876 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 3827 3834
imp 3835 89
imp 3836 699
imp 3821 3837
all 3838
all 3839
imp 3463 699
imp 2746 3841
imp 3840 3842
all 3843
* 168 1876
s 3845
= 7 3846
imp 3847 89
all 3848
imp 3849 89
* 1 3846
+ 3851 5
= 847 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3850 3857
imp 3858 89
imp 3859 1322
imp 511 3860
all 3861
all 3862
imp 528 1322
imp 1330 3864
imp 3863 3865
all 3866
all 3867
* 168 847
s 3869
= 7 3870
imp 3871 89
all 3872
imp 3873 89
* 1 3870
+ 3875 5
= 1004 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3874 3881
imp 3882 89
= 1876 521
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 518 3888
imp 3889 89
imp 3883 3890
imp 511 3891
all 3892
all 3893
= 690 643
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 641 3899
imp 3900 89
imp 3901 3836
imp 1330 3902
imp 3894 3903
all 3904
all 3905
all 3906
* 168 1004
s 3908
= 7 3909
imp 3910 89
all 3911
imp 3912 89
* 1 3909
+ 3914 5
= 1992 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 3913 3920
imp 3921 89
imp 3922 528
imp 511 3923
all 3924
all 3925
imp 1337 3859
imp 1330 3927
imp 3926 3928
all 3929
all 3930
all 3931
all 3932
= 1080 1315
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 1313 3938
imp 3939 89
imp 3940 528
imp 511 3941
all 3942
all 3943
= 1004 521
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
imp 518 3949
imp 3950 89
imp 1337 3951
imp 1330 3952
imp 3944 3953
all 3954
all 3955
all 3956
all 3957
all 3958
spec 1346 364 1633
spec 3959 127 3960
spec 3933 112 3961
spec 3907 17 3962
spec 3868 1394 3963
spec 3844 5 3964
spec 3816 1 3965
mp 3806 3966 1633
mp 3205 3967 1633
mp 325 3968 1633
mp 3463 3805 3969
mp 3693 3751 3970
intro 3971
= 25 690
imp 3973 89
all 3974
imp 3975 89
imp 739 3742
imp 121 3977
spec 210 5 1633
spec 3978 519 3979
= 665 6
imp 3981 89
all 3982
imp 3983 89
imp 3984 121
spec 252 5 1633
spec 3985 519 3986
mp 3205 3987 1633
mp 3976 3980 3988
mp 3678 3989 1633
mp 1139 3972 3990
mp 1155 1633 3991
intro 3992
* 17 1876
s 3994
+ 3995 1
s 6
* 3997 127
s 3998
= 3996 3999
imp 4000 89
all 4001
imp 4002 89
* 1 3999
+ 4004 3994
= 364 4005
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
imp 4003 4010
imp 4011 89
subst 1783 5 519 1633 2247
* 2801 127
s 4014
= 3249 4015
imp 4016 89
all 4017
imp 4018 89
* 1 4015
+ 4020 3247
= 364 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4019 4026
imp 4027 89
* 1804 112
s 4029
= 7 4030
imp 4031 89
all 4032
imp 4033 89
* 1 4030
+ 4035 5
= 127 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
imp 4034 4041
imp 4042 89
= 1803 4030
imp 4044 89
all 4045
imp 4046 89
+ 4035 519
= 127 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 4047 4053
imp 4054 89
+ 1804 1
* 1912 127
s 4057
= 4056 4058
imp 4059 89
all 4060
imp 4061 89
* 1 4058
+ 4063 690
= 364 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4062 4069
imp 4070 89
= 7 4058
imp 4072 89
all 4073
imp 4074 89
+ 4063 5
= 364 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4075 4081
imp 4082 89
= 519 1
imp 4083 4084
imp 4071 4085
* 2742 364
s 4087
= 169 4088
imp 4089 89
all 4090
imp 4091 89
* 1 4088
+ 4093 17
= 512 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4092 4099
imp 4100 89
= 7 4088
imp 4102 89
all 4103
imp 4104 89
+ 4093 5
= 512 4106
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 4105 4111
imp 4112 89
imp 4113 104
imp 4101 4114
all 4115
= 169 3757
imp 4117 89
all 4118
imp 4119 89
+ 3762 17
= 519 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 4120 4126
imp 4127 89
imp 3770 104
imp 4128 4129
all 4130
all 4131
= 690 462
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 460 4137
imp 4138 89
= 690 617
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
imp 616 4144
imp 4145 89
imp 4146 104
imp 4139 4147
all 4148
all 4149
all 4150
spec 630 112 1633
spec 4151 17 4152
spec 4132 519 4153
spec 4116 512 4154
spec 4086 1 4155
* 1804 364
s 4157
= 1803 4158
imp 4159 89
all 4160
imp 4161 89
* 1 4158
+ 4163 519
= 512 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4162 4169
imp 4170 89
= 4056 1804
imp 4172 89
all 4173
imp 4174 89
+ 1912 1
= 4176 1912
imp 4177 89
all 4178
imp 4179 89
* 1912 512
s 4181
= 7 4182
imp 4183 89
all 4184
imp 4185 89
* 1 4182
+ 4187 5
= 519 4188
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
imp 4186 4193
imp 4194 89
imp 4195 4083
imp 4180 4196
spec 3736 519 1633
spec 4197 512 4198
spec 92 1394 1633
mp 4175 4199 4200
mp 4171 4201 1633
mp 4055 4156 4202
= 169 425
imp 4204 89
all 4205
imp 4206 89
* 1 425
+ 4208 17
= 364 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4207 4214
imp 4215 89
subst 4216 5 519 1633 1633
mp 4043 4203 4217
subst 4028 512 1 4218 1633
subst 4012 519 5 4013 4219
mp 1155 1633 4220
intro 4221
mp 3678 3993 4222
intro 4223
dne 4224
intro 4225
intro 4226
gen 4227
gen 4228
mp 3208 1633 4229
mp 3438 4230 1633
intro 4231
mp 3441 3676 4232
intro 4233
mp 3444 3615 4234
intro 4235
mp 3613 3614 4236
intro 4237
intro 4238
mp 3467 1633 1633
intro 4240
intro 4241
mp 3469 1633 4242
intro 4243
dne 4244
mp 3467 4239 4245
intro 4246
mp 3438 1633 1633
intro 4248
intro 4249
mp 3469 1633 4250
intro 4251
dne 4252
mp 3438 4247 4253
intro 4254
mp 3470 4255 1633
mp 3572 1633 4256
intro 4257
gen 4258
mp 3472 1633 4259
intro 4260
dne 4261
mp 3542 1633 4262
intro 4263
gen 4264
mp 3475 3515 4265
intro 4266
dne 4267
intro 4268
mp 679 1633 1633
intro 4270
intro 4271
mp 1352 1633 4272
intro 4273
dne 4274
mp 679 4269 4275
intro 4276
mp 1350 1633 1633
intro 4278
intro 4279
mp 1352 1633 4280
intro 4281
dne 4282
mp 1350 4277 4283
intro 4284
mp 1353 1633 1633
intro 4286
intro 4287
mp 1355 1633 4288
intro 4289
dne 4290
mp 1353 4285 4291
intro 4292
mp 842 1633 1633
intro 4294
intro 4295
mp 1355 1633 4296
intro 4297
dne 4298
mp 842 4293 4299
intro 4300
mp 1356 4301 1633
mp 3450 1633 4302
intro 4303
gen 4304
mp 1358 1633 4305
intro 4306
dne 4307
mp 3201 1633 4308
intro 4309
gen 4310
mp 1361 1633 4311
intro 4312
dne 4313
intro 4314
gen 4315
gen 4316
gen 4317
mp 1393 3423 4318
intro 4319
* 283 519
s 4321
= 7 4322
imp 4323 89
all 4324
imp 4325 89
* 1 4322
+ 4327 5
= 690 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4326 4333
imp 4334 89
imp 4335 89
all 4336
imp 1322 89
all 4338
imp 4339 89
= 1876 318
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
imp 307 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
all 4350
spec 335 512 1633
spec 4351 364 4352
spec 4340 5 4353
= 169 4322
imp 4355 89
all 4356
imp 4357 89
+ 4327 17
= 690 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4358 4364
imp 4365 89
* 561 690
s 4367
= 7 4368
imp 4369 89
all 4370
imp 4371 89
* 1 4368
+ 4373 5
= 1140 4374
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 4372 4379
imp 4380 89
= 169 384
imp 4382 89
all 4383
imp 4384 89
* 1 384
+ 4386 17
= 512 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 4385 4392
imp 4393 89
= 7 384
imp 4395 89
all 4396
imp 4397 89
+ 4386 5
= 512 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 4398 4404
imp 4405 89
* 561 512
s 4407
= 169 4408
imp 4409 89
all 4410
imp 4411 89
* 1 4408
+ 4413 17
= 519 4414
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 4412 4419
imp 4420 89
= 7 4408
imp 4422 89
all 4423
imp 4424 89
+ 4413 5
= 519 4426
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
imp 4425 4431
imp 4432 89
imp 4433 104
imp 4421 4434
* 563 519
s 4436
= 169 4437
imp 4438 89
all 4439
imp 4440 89
* 1 4437
+ 4442 17
= 690 4443
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
imp 4441 4448
imp 4449 89
= 7 4437
imp 4451 89
all 4452
imp 4453 89
+ 4442 5
= 690 4455
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 4454 4460
imp 4461 89
imp 4462 104
imp 4450 4463
all 4464
* 283 690
s 4466
= 169 4467
imp 4468 89
all 4469
imp 4470 89
* 1 4467
+ 4472 17
= 1140 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
imp 4471 4478
imp 4479 89
= 7 4467
imp 4481 89
all 4482
imp 4483 89
+ 4472 5
= 1140 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4484 4490
imp 4491 89
imp 4492 104
imp 4480 4493
all 4494
all 4495
= 1876 462
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
imp 460 4501
imp 4502 89
= 1876 617
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
imp 616 4508
imp 4509 89
imp 4510 104
imp 4503 4511
all 4512
all 4513
all 4514
spec 630 364 1633
spec 4515 127 4516
spec 4496 17 4517
spec 4465 1 4518
spec 4435 5 4519
= 665 127
imp 4521 89
all 4522
imp 4523 89
= 562 364
imp 4525 89
all 4526
imp 4527 89
imp 4381 4433
imp 4528 4529
imp 683 3837
all 4531
spec 4532 17 1633
spec 4530 1 4533
mp 4524 4534 1633
mp 4335 4535 1633
mp 4406 4520 4536
mp 4394 4537 1633
subst 4381 1 5 4538 1633
mp 4366 1633 4539
intro 4540
gen 4541
mp 4337 4354 4542
intro 4543
dne 4544
intro 4545
intro 4546
intro 4547
gen 4548
gen 4549
gen 4550
gen 4551
gen 4552
gen 4553
gen 4554
mp 1347 4320 4555
intro 4556
imp 2295 89
imp 1401 4558
imp 4559 89
imp 4560 89
imp 842 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 1429 104
imp 4569 4570
all 4571
all 4572
imp 1305 4573
all 4574
imp 948 1220
all 4576
all 4577
imp 2345 89
imp 4578 4579
imp 4580 89
imp 4581 89
imp 842 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4578 968
imp 4591 89
imp 4592 89
imp 842 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 104
imp 4590 4602
all 4603
all 4604
ind 1305
imp 2398 980
spec 982 17 1633
spec 4607 1 4608
mp 4601 4609 1633
subst 2413 1 51 4610 2433
spec 4607 5 4608
mp 4590 4612 1633
subst 738 51 1 4611 4613
intro 4614
intro 4615
gen 4616
gen 4617
mp 4605 4606 4618
* 1 127
= 17 4620
imp 4621 89
imp 1183 4622
imp 4623 89
imp 4624 89
all 4625
imp 1564 3262
all 4627
all 4628
imp 4629 2509
imp 4630 89
imp 4631 89
imp 842 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
= 5 2881
imp 4641 89
imp 4640 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 3244 4647
imp 3381 1224
imp 4649 89
imp 4650 89
imp 842 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
= 5 2217
imp 4660 89
imp 897 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4659 4666
all 4667
spec 1276 112 1633
spec 4668 17 4669
spec 4648 5 4670
mp 4569 4671 1633
= 17 2881
imp 4673 89
imp 4640 4674
imp 4675 89
imp 4676 89
all 4677
imp 1880 867
all 4679
all 4680
imp 4681 1896
imp 4682 89
imp 4683 89
imp 842 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 4661
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 3313 4697
imp 1204 867
all 4699
all 4700
imp 4701 1224
imp 4702 89
imp 4703 89
imp 842 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
* 1 519
= 5 4713
imp 4714 89
imp 1034 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4712 4720
all 4721
spec 1276 127 1633
spec 4722 112 4723
spec 4698 5 4724
mp 3232 4725 1633
= 112 17
= 2984 1
mp 4673 1633 1633
intro 4729
intro 4730
mp 4675 1633 4731
intro 4732
dne 4733
subst 2694 17 2881 4734 2870
= 2984 2217
imp 2485 89
imp 4629 4737
imp 4738 89
imp 4739 89
imp 842 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 2955 89
imp 4681 4749
imp 4750 89
imp 4751 89
imp 842 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4692 738
imp 4760 4761
imp 1991 1020
all 4763
all 4764
imp 4765 2781
imp 4766 89
imp 4767 89
imp 842 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4765 2024
imp 4777 89
imp 4778 89
imp 842 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 104
imp 4776 4788
all 4789
spec 4790 5 1633
spec 4762 1 4791
= 112 2978
imp 4793 89
imp 4748 4794
mp 4748 1633 1633
intro 4796
intro 4797
mp 4795 1633 4798
intro 4799
dne 4800
mp 4748 4792 4801
mp 4640 1633 1633
intro 4803
intro 4804
mp 4675 1633 4805
intro 4806
dne 4807
mp 4640 4802 4808
refl 2978
law 4810
subst 4736 5 1 4809 4811
subst 4728 2881 17 4735 4812
mp 4793 1633 1633
intro 4814
intro 4815
mp 4795 1633 4816
intro 4817
dne 4818
subst 1687 2978 17 4813 4819
mp 4727 1633 4820
intro 4821
gen 4822
mp 4678 4726 4823
intro 4824
dne 4825
mp 37 1633 4826
intro 4827
gen 4828
mp 4626 4672 4829
intro 4830
dne 4831
intro 4832
intro 4833
gen 4834
gen 4835
intro 4836
gen 4837
mp 4575 4619 4838
gen 4839
mp 1307 4557 4840
intro 4841
imp 4626 89
= 112 2881
imp 4844 89
imp 4640 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
* 563 17
s 4851
= 7 4852
imp 4853 89
all 4854
imp 4855 89
* 1 4852
+ 4857 5
= 112 4858
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 4856 4863
imp 4864 89
imp 4865 89
all 4866
imp 3586 89
all 4868
imp 4869 89
all 4870
spec 335 5 1633
spec 4871 1 4872
spec 333 112 4873
= 127 2217
imp 4875 89
imp 4692 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
spec 4879 1 1633
= 127 835
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 834 4887
imp 4888 89
= 512 318
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 307 4894
imp 4895 89
= 512 1148
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 1147 4901
imp 4902 89
imp 4896 4903
imp 1139 4904
all 4905
all 4906
= 169 1062
imp 4908 89
all 4909
imp 4910 89
+ 1067 17
= 127 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4911 4917
imp 4918 89
imp 4919 89
imp 4907 4920
imp 4921 89
imp 4922 89
imp 4889 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
spec 4638 17 1633
= 830 3655
imp 4930 89
all 4931
imp 4932 89
+ 3660 51
= 112 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 4933 4939
imp 4940 89
* 851 127
s 4942
= 1238 4943
imp 4944 89
all 4945
imp 4946 89
* 1 4943
+ 4948 1236
= 364 4949
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 4947 4954
imp 4955 89
imp 1337 4956
imp 846 4957
all 4958
all 4959
imp 4960 4866
imp 4961 89
imp 4962 89
imp 4941 4963
imp 4964 89
spec 4926 5 1633
mp 4941 1633 1633
= 665 1804
imp 4968 89
all 4969
imp 4970 89
* 900 364
s 4972
= 1143 4973
imp 4974 89
all 4975
imp 4976 89
* 1 4973
+ 4978 1141
= 512 4979
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 4977 4984
imp 4985 89
imp 4406 4986
imp 4971 4987
* 851 512
s 4989
= 3249 4990
imp 4991 89
all 4992
imp 4993 89
* 1 4990
+ 4995 3247
= 519 4996
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 4994 5001
imp 5002 89
imp 528 5003
imp 2698 5004
all 5005
spec 5006 5 1633
spec 4988 1 5007
+ 519 1
= 5009 1394
imp 5010 89
all 5011
imp 5012 89
= 665 690
imp 5014 89
all 5015
imp 5016 89
+ 690 1
= 5018 5
imp 5019 89
all 5020
imp 5021 89
imp 5022 3742
imp 5017 5023
= 562 17
imp 5025 89
all 5026
imp 5027 89
= 562 5
imp 5029 89
all 5030
imp 5031 89
imp 108 5032
imp 5028 5033
all 5034
spec 125 6 1633
spec 5035 512 5036
spec 5024 1060 5037
mp 846 5038 1633
spec 102 512 1633
mp 5013 5039 5040
mp 1398 5008 5041
mp 1337 5042 1633
intro 5043
intro 5044
gen 5045
gen 5046
mp 4960 1633 5047
mp 4865 5048 1633
intro 5049
mp 4962 4967 5050
intro 5051
mp 4965 4966 5052
intro 5053
mp 4928 4929 5054
intro 5055
mp 4640 1633 5056
* 1402 17
s 5058
= 951 5059
imp 5060 89
all 5061
imp 5062 89
* 1 5059
+ 5064 949
= 112 5065
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 5063 5070
imp 5071 89
= 562 5059
imp 5073 89
all 5074
imp 5075 89
+ 5064 127
= 112 5077
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
imp 5076 5082
imp 5083 89
* 2533 112
s 5085
= 1568 5086
imp 5087 89
all 5088
imp 5089 89
* 1 5086
+ 5091 364
= 127 5092
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 5090 5097
imp 5098 89
= 7 5086
imp 5100 89
all 5101
imp 5102 89
+ 5091 5
= 127 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5103 5109
imp 5110 89
imp 5111 1687
imp 5099 5112
* 2702 127
s 5114
= 169 5115
imp 5116 89
all 5117
imp 5118 89
* 1 5115
+ 5120 17
= 364 5121
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 5119 5126
imp 5127 89
= 7 5115
imp 5129 89
all 5130
imp 5131 89
+ 5120 5
= 364 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5132 5138
imp 5139 89
imp 5140 104
imp 5128 5141
all 5142
imp 4406 104
imp 4394 5144
all 5145
all 5146
= 519 462
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 460 5152
imp 5153 89
= 519 617
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 616 5159
imp 5160 89
imp 5161 104
imp 5154 5162
all 5163
all 5164
all 5165
spec 630 17 1633
spec 5166 5 5167
spec 5147 561 5168
spec 5143 112 5169
spec 5113 2881 5170
mp 5084 5171 1633
= 1568 563
imp 5173 89
all 5174
imp 5175 89
= 1485 1060
imp 5177 89
all 5178
imp 5179 89
* 1060 112
s 5181
= 7 5182
imp 5183 89
all 5184
imp 5185 89
* 1 5182
+ 5187 5
= 127 5188
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 5186 5193
imp 5194 89
= 1207 5086
imp 5196 89
all 5197
imp 5198 89
+ 5091 1205
= 127 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5199 5205
imp 5206 89
imp 5195 5207
imp 5180 5208
imp 1398 4957
all 5210
spec 5211 127 1633
spec 5209 1 5212
spec 92 561 1633
mp 5176 5213 5214
mp 4865 5215 1633
mp 5072 5172 5216
mp 4844 5057 5217
intro 5218
mp 4847 4882 5219
intro 5220
mp 4881 1633 5221
intro 5222
gen 5223
mp 4867 4874 5224
intro 5225
dne 5226
intro 5227
mp 999 1633 1633
intro 5229
intro 5230
mp 1225 1633 5231
intro 5232
dne 5233
mp 999 5228 5234
intro 5235
mp 1223 1633 1633
intro 5237
intro 5238
mp 1225 1633 5239
intro 5240
dne 5241
mp 1223 5236 5242
intro 5243
mp 1226 1633 1633
intro 5245
intro 5246
mp 1228 1633 5247
intro 5248
dne 5249
mp 1226 5244 5250
intro 5251
mp 1228 1633 4296
intro 5253
dne 5254
mp 842 5252 5255
intro 5256
mp 1229 5257 1633
mp 4850 1633 5258
intro 5259
gen 5260
mp 1231 1633 5261
intro 5262
dne 5263
mp 4843 1633 5264
intro 5265
gen 5266
mp 1234 1633 5267
intro 5268
dne 5269
intro 5270
gen 5271
gen 5272
gen 5273
mp 1277 4842 5274
intro 5275
imp 1504 2563
all 5277
imp 5278 89
imp 2485 5279
imp 5280 89
imp 5281 89
imp 812 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 4640 2522
imp 5291 89
imp 5292 89
imp 5290 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 1699 1546
all 5302
imp 5303 89
imp 2589 5304
imp 5305 89
imp 5306 89
imp 812 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
= 127 8
imp 5316 89
imp 4692 5317
imp 5318 89
imp 5319 89
imp 5315 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
= 169 5182
imp 5329 89
all 5330
imp 5331 89
+ 5187 17
= 127 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 5332 5338
imp 5339 89
= 899 5086
imp 5341 89
all 5342
imp 5343 89
+ 5091 18
= 127 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5344 5350
imp 5351 89
imp 5352 89
imp 4692 5353
imp 5354 89
imp 5355 89
imp 5340 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
= 562 561
imp 5364 89
all 5365
imp 5366 89
spec 1046 112 1633
spec 92 283 1633
mp 5367 5368 5369
imp 1931 1861
all 5371
imp 5372 89
imp 1927 5373
imp 5374 89
imp 5375 89
imp 812 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
= 364 8
imp 5385 89
imp 4787 5386
imp 5387 89
imp 5388 89
imp 5384 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
* 2742 5
s 5398
= 562 5399
imp 5400 89
all 5401
imp 5402 89
* 1 5399
+ 5404 127
= 17 5405
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 5403 5410
imp 5411 89
= 7 847
imp 5413 89
all 5414
imp 5415 89
imp 5416 1973
all 5417
imp 5418 89
imp 5412 5419
imp 5420 89
imp 5421 89
imp 812 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
= 169 1004
imp 5431 89
all 5432
imp 5433 89
imp 5434 2008
all 5435
all 5436
= 665 5399
imp 5438 89
all 5439
imp 5440 89
+ 5404 112
= 17 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
imp 5441 5447
imp 5448 89
imp 5449 89
imp 5437 5450
imp 5451 89
imp 5452 89
imp 842 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
= 512 8
imp 5462 89
imp 5461 5463
imp 5464 89
imp 5465 89
imp 5430 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
= 1568 1914
imp 5475 89
all 5476
imp 5477 89
+ 1919 364
= 17 5479
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
imp 5478 5484
imp 5485 89
imp 5486 5373
imp 5487 89
imp 5488 89
imp 812 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
= 364 25
imp 5498 89
imp 4787 5499
imp 5500 89
imp 5501 89
imp 5497 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
spec 5472 5 1633
spec 5505 1 1633
= 364 805
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 803 5514
imp 5515 89
= 364 2501
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 2500 5521
imp 5522 89
= 690 908
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
imp 906 5528
imp 5529 89
imp 5530 89
imp 2190 5531
imp 5532 89
imp 5533 89
imp 4139 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 1504 5542
all 5543
imp 5544 89
imp 5523 5545
imp 5546 89
imp 5547 89
imp 5516 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
spec 5313 112 1633
= 216 3617
imp 5555 89
all 5556
imp 5557 89
+ 3622 0
= 127 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5558 5564
imp 5565 89
= 899 3705
imp 5567 89
all 5568
imp 5569 89
+ 3710 18
= 519 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5570 5576
imp 5577 89
imp 5578 89
imp 1110 5579
imp 5580 89
imp 5581 89
imp 4128 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 1079 5590
all 5591
imp 5592 89
imp 5340 5593
imp 5594 89
imp 5595 89
imp 5566 5596
imp 5597 89
spec 5551 17 1633
mp 5566 1633 1633
mp 5340 1633 1633
= 7 1804
imp 5602 89
all 5603
imp 5604 89
* 900 519
s 5606
= 899 5607
imp 5608 89
all 5609
imp 5610 89
* 1 5607
+ 5612 18
= 690 5613
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 5611 5618
imp 5619 89
imp 5620 89
imp 2190 5621
imp 5622 89
imp 5623 89
imp 4366 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5605 5632
spec 5633 1 1633
imp 5022 186
imp 1139 5635
= 665 17
imp 5637 89
all 5638
imp 5639 89
imp 108 3742
imp 5640 5641
all 5642
spec 125 193 1633
spec 5643 512 5644
spec 5636 1060 5645
mp 1079 5646 1633
mp 5013 5647 5040
mp 2552 5634 5648
intro 5649
gen 5650
mp 5592 5601 5651
intro 5652
mp 5595 5600 5653
intro 5654
mp 5598 5599 5655
intro 5656
mp 5553 5554 5657
intro 5658
mp 5315 1633 5659
mp 4692 1633 1633
= 1485 5115
imp 5662 89
all 5663
imp 5664 89
+ 5120 512
= 364 5666
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
imp 5665 5671
imp 5672 89
= 364 1
imp 5140 5674
imp 5673 5675
* 2750 364
s 5677
= 169 5678
imp 5679 89
all 5680
imp 5681 89
* 1 5678
+ 5683 17
= 512 5684
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 5682 5689
imp 5690 89
= 7 5678
imp 5692 89
all 5693
imp 5694 89
+ 5683 5
= 512 5696
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 5695 5701
imp 5702 89
imp 5703 104
imp 5691 5704
all 5705
spec 4132 563 4153
spec 5706 127 5707
spec 5676 8 5708
mp 5099 5709 1633
mp 5352 5710 1633
mp 5316 5661 5711
intro 5712
mp 5319 5660 5713
intro 5714
mp 5322 5509 5715
intro 5716
mp 5507 5508 5717
intro 5718
intro 5719
mp 5352 1633 1633
intro 5721
intro 5722
mp 5354 1633 5723
intro 5724
dne 5725
mp 5352 5720 5726
intro 5727
intro 5661
intro 5729
mp 5354 1633 5730
intro 5731
dne 5732
mp 4692 5728 5733
intro 5734
mp 5355 1633 1633
intro 5736
intro 5737
mp 5357 1633 5738
intro 5739
dne 5740
mp 5355 5735 5741
intro 5742
intro 5601
intro 5744
mp 5357 1633 5745
intro 5746
dne 5747
mp 5340 5743 5748
intro 5749
mp 5358 5750 1633
mp 5474 1633 5751
intro 5752
gen 5753
mp 5360 1633 5754
intro 5755
dne 5756
mp 5397 1633 5757
intro 5758
gen 5759
mp 5363 5370 5760
intro 5761
dne 5762
intro 5763
mp 1047 1633 1633
intro 5765
intro 5766
mp 1049 1633 5767
intro 5768
dne 5769
mp 1047 5764 5770
intro 5771
mp 1049 1633 5231
intro 5773
dne 5774
mp 999 5772 5775
intro 5776
mp 1050 1633 1633
intro 5778
intro 5779
mp 1052 1633 5780
intro 5781
dne 5782
mp 1050 5777 5783
intro 5784
mp 812 1633 1633
intro 5786
intro 5787
mp 1052 1633 5788
intro 5789
dne 5790
mp 812 5785 5791
intro 5792
mp 1053 5793 1633
mp 5328 1633 5794
intro 5795
gen 5796
mp 1055 1633 5797
intro 5798
dne 5799
mp 5301 1633 5800
intro 5801
gen 5802
mp 1058 1633 5803
intro 5804
dne 5805
intro 5806
gen 5807
gen 5808
gen 5809
mp 1200 5276 5810
intro 5811
= 5 51
= 17 51
= 562 3655
imp 5815 89
all 5816
imp 5817 89
+ 3660 127
= 112 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5818 5824
imp 5825 89
imp 3668 1619
imp 5826 5827
= 169 3617
imp 5829 89
all 5830
imp 5831 89
+ 3622 17
= 127 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5832 5838
imp 5839 89
= 7 3617
imp 5841 89
all 5842
imp 5843 89
+ 3622 5
= 127 5845
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
imp 5844 5850
imp 5851 89
imp 5852 104
imp 5840 5853
all 5854
= 512 462
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 460 5860
imp 5861 89
= 512 617
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 616 5867
imp 5868 89
imp 5869 104
imp 5862 5870
all 5871
all 5872
all 5873
spec 630 5 1633
spec 5874 1 5875
spec 628 0 5876
spec 5855 17 5877
spec 5828 51 5878
mp 824 5879 1633
mp 842 5880 1633
intro 5881
mp 824 1633 1633
intro 5883
intro 5884
mp 969 1633 5885
intro 5886
dne 5887
mp 824 5882 5888
intro 5889
mp 967 1633 1633
intro 5891
intro 5892
mp 969 1633 5893
intro 5894
dne 5895
mp 967 5890 5896
intro 5897
mp 970 1633 1633
intro 5899
intro 5900
mp 972 1633 5901
intro 5902
dne 5903
mp 970 5898 5904
intro 5905
mp 972 1633 4296
intro 5907
dne 5908
mp 842 5906 5909
intro 5910
mp 973 5911 1633
mp 5814 1633 5912
intro 5913
gen 5914
mp 975 1633 5915
intro 5916
dne 5917
mp 5813 1633 5918
intro 5919
gen 5920
mp 978 1633 5921
intro 5922
dne 5923
intro 5924
gen 5925
gen 5926
mp 983 5812 5927
intro 5928
spec 5828 0 5878
mp 824 5930 1633
mp 812 5931 1633
intro 5932
mp 929 1633 1633
intro 5934
intro 5935
mp 931 1633 5936
intro 5937
dne 5938
mp 929 5933 5939
intro 5940
mp 931 1633 5885
intro 5942
dne 5943
mp 824 5941 5944
intro 5945
mp 932 1633 1633
intro 5947
intro 5948
mp 934 1633 5949
intro 5950
dne 5951
mp 932 5946 5952
intro 5953
mp 934 1633 5788
intro 5955
dne 5956
mp 812 5954 5957
intro 5958
mp 935 5959 1633
mp 750 1633 5960
intro 5961
gen 5962
mp 937 1633 5963
intro 5964
dne 5965
mp 751 1633 5966
intro 5967
gen 5968
mp 940 1633 5969
intro 5970
dne 5971
intro 5972
gen 5973
gen 5974
mp 944 5929 5975
intro 5976
= 0 17
= 0 1
imp 5979 89
imp 229 5980
spec 189 0 1633
spec 5981 17 5982
= 216 168
imp 5984 89
all 5985
imp 5986 89
imp 186 229
imp 5987 5988
imp 108 229
imp 225 5990
all 5991
spec 125 51 1633
spec 5992 193 5993
spec 5989 17 5994
imp 97 220
spec 175 0 1633
spec 5996 1 5997
spec 97 1 1633
mp 97 5998 5999
mp 220 5995 6000
mp 423 1633 1633
intro 6002
intro 6003
mp 791 1633 6004
intro 6005
dne 6006
mp 423 6001 6007
mp 493 5983 6008
subst 2694 17 0 1633 2870
mp 5978 6009 6010
intro 6011
dne 6012
intro 6013
mp 752 1633 6014
spec 762 1 1633
mp 792 6016 1633
intro 6017
intro 6018
mp 765 6015 6019
intro 6020
intro 6021
gen 6022
gen 6023
gen 6024
gen 6025
mp 797 5977 6026
intro 6027
imp 750 89
mp 765 1633 1633
intro 6030
intro 6031
mp 767 1633 6032
intro 6033
dne 6034
imp 5978 89
= 2 112
imp 6037 89
all 6038
imp 6039 89
imp 5980 229
imp 97 6041
spec 210 0 1633
spec 6042 17 6043
spec 97 17 1633
mp 6040 6044 6045
refl 0
law 6047
subst 191 0 17 1633 6048
mp 750 1633 6049
intro 6050
mp 6036 6046 6051
mp 493 6035 6052
= 147 364
imp 6054 89
imp 730 6055
imp 6056 89
imp 6057 89
all 6058
imp 1638 751
imp 6059 89
imp 359 6061
imp 6062 89
imp 6060 6063
mp 6062 1633 1633
intro 6065
intro 6066
mp 6064 1633 6067
intro 6068
dne 6069
= 0 112
imp 6071 89
= 2 127
imp 6073 89
all 6074
imp 6075 89
spec 6042 112 6043
spec 97 112 1633
mp 6076 6077 6078
subst 191 0 112 1633 6048
mp 1638 1633 6080
intro 6081
mp 6072 6079 6082
mp 359 6070 6083
imp 4727 187
+ 721 5
= 6086 364
imp 6087 89
imp 511 6088
imp 6089 89
= 665 512
imp 6091 89
all 6092
imp 6093 89
* 364 127
+ 6095 17
= 6096 512
imp 6097 89
imp 6094 6098
imp 6099 89
+ 1760 1
= 6101 512
imp 6102 89
imp 1441 6103
imp 6104 89
= 127 112
imp 6106 739
imp 6107 89
imp 6105 6108
imp 6100 6109
= 562 519
imp 6111 89
all 6112
imp 6113 89
* 512 364
+ 6115 112
= 6116 519
imp 6117 89
imp 6114 6118
imp 6119 89
= 1607 519
imp 6121 89
imp 1079 6122
imp 6123 89
= 364 5
imp 1619 89
imp 6125 6126
imp 6127 89
imp 6124 6128
imp 6120 6129
all 6130
* 519 512
+ 6132 17
= 6133 690
imp 6134 89
imp 5017 6135
imp 6136 89
= 1675 690
imp 6138 89
imp 1504 6139
imp 6140 89
= 512 5
imp 6142 739
imp 6143 89
imp 6141 6144
imp 6137 6145
all 6146
all 6147
* 690 112
+ 6149 17
= 6150 1140
imp 6151 89
imp 3755 6152
imp 6153 89
= 1715 1140
imp 6155 89
imp 1699 6156
imp 6157 89
imp 6158 741
imp 6154 6159
all 6160
all 6161
all 6162
= 722 1876
imp 6164 89
imp 720 6165
imp 6166 89
= 732 1876
imp 6168 89
imp 730 6169
imp 6170 89
imp 6171 741
imp 6167 6172
all 6173
all 6174
all 6175
all 6176
spec 748 364 1633
spec 6177 127 6178
spec 6163 112 6179
spec 6148 5 6180
spec 6131 17 6181
spec 6110 1 6182
mp 6090 6183 1633
mp 6057 6184 1633
mp 4727 1633 1633
intro 6186
intro 6187
mp 6085 6185 6188
intro 6189
dne 6190
intro 6191
mp 6054 1633 1633
intro 6193
intro 6194
mp 6056 1633 6195
intro 6196
dne 6197
mp 6054 6192 6198
intro 6199
mp 730 1633 1633
intro 6201
intro 6202
mp 6056 1633 6203
intro 6204
dne 6205
mp 730 6200 6206
intro 6207
mp 6057 6208 1633
mp 4727 1633 6209
intro 6210
gen 6211
mp 6059 6084 6212
intro 6213
dne 6214
intro 6215
mp 758 1633 1633
intro 6217
intro 6218
mp 760 1633 6219
intro 6220
dne 6221
mp 758 6216 6222
intro 6223
mp 756 1633 1633
intro 6225
intro 6226
mp 760 1633 6227
intro 6228
dne 6229
mp 756 6224 6230
intro 6231
mp 761 6232 1633
mp 37 1633 6233
intro 6234
gen 6235
mp 763 6053 6236
intro 6237
dne 6238
mp 104 1633 6239
intro 6240
mp 769 1633 1633
intro 6242
intro 6243
mp 780 1633 6244
intro 6245
dne 6246
mp 750 6247 1633
subst 2413 1 0 6248 2433
mp 752 1633 1633
intro 6250
intro 6251
mp 767 1633 6252
intro 6253
dne 6254
mp 750 6255 1633
subst 738 0 1 6249 6256
mp 104 1633 6257
intro 6258
mp 6029 6241 6259
intro 6260
dne 6261
intro 6262
intro 6263
gen 6264
gen 6265
gen 6266
gen 6267
mp 787 6028 6268
intro 6269
= 364 193
imp 6271 89
all 6272
= 216 364
imp 6274 89
all 6275
imp 6276 89
spec 337 127 1633
= 216 283
imp 6279 89
all 6280
imp 6281 89
= 216 561
imp 6283 89
all 6284
imp 6285 89
imp 5032 229
imp 6286 6287
spec 5992 168 5993
spec 6288 127 6289
spec 5996 17 5997
mp 6040 6291 6045
mp 6282 6290 6292
mp 720 1633 1633
intro 6294
intro 6295
mp 725 1633 6296
intro 6297
dne 6298
mp 720 6293 6299
mp 6277 6278 6300
= 127 17
imp 737 89
imp 6302 6303
imp 6304 89
= 562 6
imp 6306 89
all 6307
imp 6308 89
* 193 127
+ 6310 112
= 6311 512
imp 6312 89
imp 6309 6313
imp 6314 89
* 193 17
+ 6316 5
= 6317 512
imp 6318 89
imp 173 6319
imp 6320 89
= 113 364
imp 6322 89
all 6323
imp 6324 89
+ 364 1
= 6326 112
imp 6327 89
all 6328
imp 6329 89
= 2907 5
imp 6331 89
all 6332
imp 6333 89
= 8 512
imp 6335 89
all 6336
imp 6337 89
imp 6338 5674
imp 6334 6339
spec 214 127 1633
spec 6340 17 6341
= 665 168
imp 6343 89
all 6344
imp 6345 89
* 6 112
+ 6347 17
= 6348 519
+ 58 127
= 6350 519
imp 6351 363
imp 6349 6352
imp 6346 6353
= 562 283
imp 6355 89
all 6356
imp 6357 89
* 168 5
+ 6359 112
= 6360 690
* 168 1
+ 6362 364
= 6363 690
imp 6364 204
imp 6361 6365
imp 6358 6366
all 6367
= 1568 561
imp 6369 89
all 6370
imp 6371 89
* 283 5
+ 6373 127
= 6374 1140
= 587 1140
imp 6376 204
imp 6375 6377
imp 6372 6378
all 6379
all 6380
= 569 1876
= 572 1876
imp 6383 204
imp 6382 6384
imp 567 6385
all 6386
all 6387
all 6388
= 569 847
= 572 847
imp 6391 204
imp 6390 6392
imp 567 6393
all 6394
all 6395
all 6396
all 6397
spec 581 512 1633
spec 6398 1 6399
spec 6389 5 6400
spec 6381 112 6401
spec 6368 17 6402
spec 6354 127 6403
mp 173 6404 1633
mp 6318 6405 1633
mp 6312 6406 1633
mp 6330 6342 6407
= 1568 168
imp 6409 89
all 6410
imp 6411 89
* 6 364
+ 6413 127
= 6414 519
+ 58 17
= 6416 519
imp 6417 6338
imp 6415 6418
imp 6412 6419
= 1485 283
imp 6421 89
all 6422
imp 6423 89
+ 6359 364
= 6425 690
+ 6362 112
= 6427 690
imp 6428 204
imp 6426 6429
imp 6424 6430
all 6431
= 1803 561
imp 6433 89
all 6434
imp 6435 89
+ 6373 512
= 6437 1140
imp 6438 6377
imp 6436 6439
all 6440
all 6441
spec 6389 112 6400
spec 6442 5 6443
spec 6432 127 6444
spec 6420 17 6445
mp 6309 6446 1633
mp 6312 6447 1633
mp 6318 6448 1633
mp 6325 6408 6449
mp 6302 1633 6450
+ 6310 5
= 6311 6452
+ 1 127
= 6454 42
imp 6455 6302
+ 1 364
= 6457 13
imp 6458 6125
all 6459
spec 46 112 1633
spec 6460 5 6461
spec 6456 6310 6462
= 6414 1
= 6348 6416
= 1 364
refl 127
law 6467
subst 6466 127 17 6450 6468
refl 6317
law 6470
subst 6465 17 127 6469 6471
= 1 6348
subst 6473 6317 512 1633 6471
subst 4084 6317 6452 6472 6474
subst 6464 512 6452 6475 1633
mp 6453 6463 6476
mp 737 6451 6477
intro 6478
intro 6479
mp 6318 1633 1633
intro 6481
intro 6482
mp 6320 1633 6483
intro 6484
dne 6485
mp 6318 6480 6486
intro 6487
mp 173 1633 1633
intro 6489
intro 6490
mp 6320 1633 6491
intro 6492
dne 6493
mp 173 6488 6494
intro 6495
+ 1266 17
= 6497 519
imp 6498 89
imp 3742 6499
imp 6500 89
subst 6501 364 193 1633 1633
mp 6321 6496 6502
intro 6503
mp 6312 1633 1633
intro 6505
intro 6506
mp 6314 1633 6507
intro 6508
dne 6509
mp 6312 6504 6510
intro 6511
mp 6309 1633 1633
intro 6513
intro 6514
mp 6314 1633 6515
intro 6516
dne 6517
mp 6309 6512 6518
intro 6519
= 1568 5
imp 6521 89
all 6522
imp 6523 89
+ 2881 127
= 6525 519
imp 6526 89
imp 6524 6527
imp 6528 89
subst 6529 364 193 1633 1633
mp 6315 6520 6530
mp 6305 1633 6531
intro 6532
gen 6533
mp 6273 6301 6534
intro 6535
dne 6536
intro 6537
intro 6538
gen 6539
gen 6540
gen 6541
gen 6542
gen 6543
gen 6544
mp 749 6270 6545
intro 6546
imp 363 268
imp 229 6548
all 6549
+ 364 17
+ 6551 1
= 6552 5
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 6550 6557
imp 6558 89
imp 6559 89
imp 229 6560
imp 6561 89
imp 6562 89
all 6563
+ 512 112
+ 6565 1
= 6566 5
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 271 6571
imp 6572 89
imp 6573 89
imp 229 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
spec 281 113 1633
spec 6579 5 6580
imp 1322 325
imp 846 6582
all 6583
all 6584
imp 6585 89
imp 1289 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 699 650
imp 683 6595
all 6596
all 6597
imp 6598 89
all 6599
= 6326 5
imp 6601 89
all 6602
imp 6603 89
= 8 364
imp 6605 89
all 6606
imp 6607 89
imp 6608 268
imp 229 6609
all 6610
imp 1322 650
imp 846 6612
all 6613
all 6614
imp 6615 89
all 6616
imp 6617 89
imp 6334 6618
imp 6611 6619
imp 229 6620
= 5009 5
imp 6622 89
all 6623
imp 6624 89
imp 3836 650
imp 511 6626
all 6627
all 6628
imp 6629 89
all 6630
imp 6631 89
imp 6625 6632
imp 271 6633
imp 229 6634
all 6635
= 847 521
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 518 6641
imp 6642 89
imp 6643 650
imp 511 6644
all 6645
all 6646
imp 6647 89
all 6648
imp 6649 89
imp 5022 6650
imp 271 6651
imp 229 6652
all 6653
all 6654
spec 663 127 1633
spec 6655 112 6656
spec 6636 17 6657
spec 6621 1 6658
mp 229 6659 1633
mp 6550 6660 1633
= 6326 6551
imp 6662 89
all 6663
imp 6664 89
= 2907 6565
imp 6666 89
all 6667
imp 6668 89
imp 6570 6334
imp 6669 6670
= 5009 17
imp 6672 89
all 6673
imp 6674 89
imp 108 6625
imp 6675 6676
all 6677
+ 127 5
spec 125 127 1633
spec 6678 6679 6680
spec 6671 1 6681
= 6679 6679
spec 6663 5 1633
refl 6679
law 6685
mp 6683 6684 6686
intro 6687
mp 6665 6682 6688
mp 6556 6689 1633
mp 6604 6661 6690
= 1568 1062
imp 6692 89
all 6693
imp 6694 89
+ 1067 364
= 17 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6695 6701
imp 6702 89
imp 3836 325
imp 1139 6704
all 6705
all 6706
imp 6707 89
imp 6703 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
* 563 112
s 6717
= 562 6718
imp 6719 89
all 6720
imp 6721 89
* 1 6718
+ 6723 127
= 5 6724
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 6722 6729
imp 6730 89
= 127 3456
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 3454 6736
imp 6737 89
= 112 3456
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 3454 6743
imp 6744 89
imp 6738 6745
imp 846 6746
all 6747
all 6748
imp 6749 89
imp 6731 6750
imp 6751 89
imp 6752 89
all 6753
imp 6608 416
imp 229 6755
all 6756
imp 6338 497
imp 229 6758
all 6759
* 1060 127
s 6761
= 169 6762
imp 6763 89
all 6764
imp 6765 89
* 1 6762
+ 6767 17
= 5 6768
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
imp 6766 6773
imp 6774 89
= 364 521
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
imp 518 6780
imp 6781 89
imp 6782 535
imp 1139 6783
all 6784
all 6785
imp 6786 89
imp 6775 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 264 6792
imp 6760 6793
imp 493 6794
imp 264 368
imp 229 6796
all 6797
= 5 4387
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 4385 6803
imp 6804 89
= 512 692
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
imp 689 6810
imp 6811 89
= 112 692
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
imp 689 6817
imp 6818 89
imp 6812 6819
imp 511 6820
all 6821
all 6822
imp 6823 89
imp 6805 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 363 6829
imp 6798 6830
imp 359 6831
all 6832
spec 551 1 1633
spec 550 5 6834
spec 6833 112 6835
spec 6795 17 6836
mp 225 6837 1633
mp 6757 6838 1633
= 6566 17
imp 6840 89
all 6841
imp 6842 89
= 113 6565
imp 6844 89
all 6845
imp 6846 89
+ 519 127
= 128 6848
imp 6849 89
all 6850
imp 6851 89
+ 6848 1
= 6853 5
imp 6854 89
all 6855
imp 6856 89
imp 6857 635
imp 6852 6858
= 6326 17
imp 6860 89
all 6861
imp 6862 89
imp 108 6604
imp 6863 6864
all 6865
spec 125 17 1633
spec 6866 6551 6867
spec 6859 5 6868
+ 17 364
= 6870 6551
spec 6845 364 1633
= 113 1790
spec 15 17 1633
spec 6873 364 6874
mp 6871 6872 6875
intro 6876
mp 6847 6869 6877
mp 6843 6878 1633
mp 117 6839 6879
imp 3859 325
imp 1564 6881
all 6882
all 6883
imp 6884 89
imp 1500 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
spec 6891 1 1633
imp 1322 6745
imp 846 6895
all 6896
all 6897
imp 6898 89
imp 6731 6899
imp 6900 89
spec 6711 17 1633
mp 6731 1633 1633
= 364 3763
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
imp 3761 6908
imp 6909 89
= 127 3763
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 3761 6915
imp 6916 89
imp 6910 6917
imp 5017 6918
= 364 692
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
imp 689 6924
imp 6925 89
imp 6812 6926
imp 1564 6927
all 6928
spec 6929 5 1633
spec 6919 1 6930
mp 846 6931 1633
* 283 1140
s 6933
= 7 6934
imp 6935 89
all 6936
imp 6937 89
* 1 6934
+ 6939 5
= 1876 6940
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 6938 6945
imp 6946 89
imp 6947 6910
imp 5017 6948
imp 3859 6812
imp 1564 6950
all 6951
spec 6952 5 1633
spec 6949 1 6953
mp 846 6954 1633
mp 1322 6955 1633
mp 6738 6932 6956
intro 6957
intro 6958
gen 6959
gen 6960
mp 6898 6903 6961
intro 6962
mp 6901 6902 6963
intro 6964
mp 6713 6894 6965
intro 6966
intro 6967
mp 6749 1633 1633
intro 6969
intro 6970
mp 6751 1633 6971
intro 6972
dne 6973
mp 6749 6968 6974
intro 6975
intro 6903
intro 6977
mp 6751 1633 6978
intro 6979
dne 6980
mp 6731 6976 6981
intro 6982
mp 6752 6983 1633
mp 6893 1633 6984
intro 6985
gen 6986
mp 6754 6880 6987
intro 6988
dne 6989
mp 6716 1633 6990
intro 6991
gen 6992
mp 6600 6691 6993
intro 6994
dne 6995
intro 6996
mp 6556 1633 1633
intro 6998
intro 6999
mp 6558 1633 7000
intro 7001
dne 7002
mp 6556 6997 7003
intro 7004
mp 6550 1633 1633
intro 7006
intro 7007
mp 6558 1633 7008
intro 7009
dne 7010
mp 6550 7005 7011
intro 7012
mp 6559 1633 1633
intro 7014
intro 7015
mp 6561 1633 7016
intro 7017
dne 7018
mp 6559 7013 7019
intro 7020
mp 229 1633 1633
intro 7022
intro 7023
mp 6561 1633 7024
intro 7025
dne 7026
mp 229 7021 7027
intro 7028
mp 6562 7029 1633
mp 6594 1633 7030
intro 7031
gen 7032
mp 6564 6581 7033
intro 7034
dne 7035
gen 7036
gen 7037
gen 7038
gen 7039
mp 716 6547 7040
intro 7041
= 169 127
imp 7043 89
all 7044
imp 7045 89
imp 699 6745
imp 7046 7047
all 7048
all 7049
imp 7050 89
all 7051
imp 7052 89
imp 264 7053
all 7054
= 25 17
imp 7056 89
all 7057
imp 7058 89
spec 7054 5 1633
spec 92 5 1633
mp 7059 7060 7061
intro 7062
= 169 561
imp 7064 89
all 7065
imp 7066 89
imp 7067 7047
all 7068
all 7069
imp 7070 89
all 7071
imp 7072 89
imp 423 7073
imp 7054 7074
all 7075
= 2 17
imp 7077 89
all 7078
imp 7079 89
imp 948 651
all 7081
all 7082
imp 7083 89
all 7084
imp 7085 89
imp 7080 7086
ind 7054
= 0 318
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
imp 307 7093
imp 7094 89
imp 3463 7095
imp 948 7096
all 7097
all 7098
spec 7084 0 1633
= 169 17
imp 7101 89
all 7102
imp 7103 89
spec 181 5 1633
= 665 0
imp 7106 89
all 7107
imp 7108 89
imp 97 3742
imp 7109 7110
spec 5035 0 5036
spec 7111 5 7112
mp 948 7113 1633
spec 97 5 1633
mp 7080 7114 7115
mp 7104 7105 7116
intro 7117
dne 7118
intro 7119
intro 7120
gen 7121
gen 7122
mp 7099 7100 7123
intro 7124
intro 7125
mp 7087 7088 7126
mp 264 1633 1633
= 169 563
imp 7129 89
all 7130
imp 7131 89
imp 1322 535
imp 7132 7133
all 7134
all 7135
imp 7136 89
all 7137
imp 7138 89
imp 3770 89
all 7140
imp 699 89
all 7142
imp 7143 89
= 1140 318
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
imp 307 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
all 7154
spec 335 364 1633
spec 7155 127 7156
spec 7144 5 7157
imp 3836 6819
imp 1204 7159
all 7160
all 7161
imp 7162 89
all 7163
imp 7164 89
* 561 364
s 7166
= 169 7167
imp 7168 89
all 7169
imp 7170 89
* 1 7167
+ 7172 17
= 5 7173
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
imp 7171 7178
imp 7179 89
imp 6926 6819
imp 683 7181
all 7182
all 7183
imp 7184 89
imp 7180 7185
imp 7186 89
imp 7187 89
all 7188
= 59 512
imp 7190 89
all 7191
imp 7192 89
imp 6608 7193
imp 229 7194
all 7195
* 563 512
s 7197
= 169 7198
imp 7199 89
all 7200
imp 7201 89
* 1 7198
+ 7203 17
= 5 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7202 7209
imp 7210 89
= 512 1315
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 1313 7216
imp 7217 89
= 112 1315
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 1313 7223
imp 7224 89
imp 7218 7225
imp 846 7226
all 7227
all 7228
imp 7229 89
imp 7211 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 6608 7235
imp 7196 7236
imp 6277 7237
= 59 519
imp 7239 89
all 7240
imp 7241 89
imp 264 7242
imp 229 7243
all 7244
= 5 4359
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 4358 7250
imp 7251 89
= 519 3829
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
imp 3827 7257
imp 7258 89
= 112 3829
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 3827 7264
imp 7265 89
imp 7259 7266
imp 511 7267
all 7268
all 7269
imp 7270 89
imp 7252 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
imp 6338 7276
imp 7245 7277
imp 1484 7278
all 7279
= 690 521
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
imp 518 7285
imp 7286 89
imp 7287 535
imp 511 7288
all 7289
all 7290
imp 7291 89
imp 507 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 264 7297
imp 500 7298
imp 493 7299
all 7300
all 7301
spec 551 5 1633
spec 7302 112 7303
spec 7280 17 7304
spec 7238 1 7305
mp 359 7306 1633
= 8 519
imp 7308 89
all 7309
imp 7310 89
imp 7311 7193
imp 229 7312
spec 7313 1 1633
mp 229 7314 1633
= 128 512
imp 7316 89
all 7317
imp 7318 89
= 25 364
imp 7320 89
all 7321
imp 7322 89
imp 6604 108
imp 7323 7324
spec 125 1 1633
spec 124 112 7326
spec 7325 364 7327
mp 363 7328 1633
mp 7319 7329 1633
mp 6338 7315 7330
intro 7331
intro 7332
gen 7333
mp 371 7307 7334
= 5009 127
imp 7336 89
all 7337
imp 7338 89
imp 5022 108
imp 3976 7340
spec 124 512 7326
spec 7341 112 7342
* 561 519
s 7344
= 7 7345
imp 7346 89
all 7347
imp 7348 89
* 1 7345
+ 7350 5
= 690 7351
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 7349 7356
imp 7357 89
= 8 690
imp 7359 89
all 7360
imp 7361 89
imp 7358 7362
= 8 1140
imp 7364 89
all 7365
imp 7366 89
imp 1322 7367
all 7368
= 8 1876
imp 7370 89
all 7371
imp 7372 89
imp 4347 7373
all 7374
all 7375
spec 556 512 1633
spec 7376 364 7377
spec 7369 17 7378
spec 7363 1 7379
mp 3770 7380 1633
mp 7311 7343 7381
mp 7339 7382 1633
mp 363 7335 7383
imp 3859 7225
imp 1398 7385
all 7386
all 7387
imp 7388 89
all 7389
imp 7390 89
spec 7389 1 1633
= 5 364
imp 7393 89
= 665 519
imp 7395 89
all 7396
imp 7397 89
= 512 4485
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
imp 4484 7403
imp 7404 89
= 127 4485
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 4484 7410
imp 7411 89
imp 7405 7412
imp 7398 7413
= 364 3829
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 3827 7419
imp 7420 89
imp 7259 7421
imp 1139 7422
all 7423
spec 7424 5 1633
spec 7414 1 7425
mp 683 7426 1633
* 283 1876
s 7428
= 7 7429
imp 7430 89
all 7431
imp 7432 89
* 1 7429
+ 7434 5
= 847 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 7433 7440
imp 7441 89
imp 7442 7405
imp 7398 7443
imp 3883 7259
imp 1139 7445
all 7446
spec 7447 5 1633
spec 7444 1 7448
mp 683 7449 1633
mp 3836 7450 1633
mp 6926 7427 7451
intro 7452
= 25 512
imp 7454 89
all 7455
imp 7456 89
spec 3978 364 3979
spec 3985 364 3986
mp 1204 7459 1633
mp 7457 7458 7460
mp 7394 7461 1633
mp 683 7453 7462
mp 6819 1633 7463
intro 7464
* 6 690
s 7466
= 169 7467
imp 7468 89
all 7469
imp 7470 89
* 1 7467
+ 7472 17
= 127 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 7471 7478
imp 7479 89
subst 1783 5 364 1633 2247
* 1060 1140
s 7482
= 7 7483
imp 7484 89
all 7485
imp 7486 89
* 1 7483
+ 7488 5
= 1876 7489
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
imp 7487 7494
imp 7495 89
* 1394 690
s 7497
= 7 7498
imp 7499 89
all 7500
imp 7501 89
* 1 7498
+ 7503 5
= 127 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7502 7509
imp 7510 89
= 562 7483
imp 7512 89
all 7513
imp 7514 89
+ 7488 127
= 1876 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
imp 7515 7521
imp 7522 89
* 1394 1876
s 7524
= 1568 7525
imp 7526 89
all 7527
imp 7528 89
* 1 7525
+ 7530 364
= 847 7531
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
imp 7529 7536
imp 7537 89
= 7 7525
imp 7539 89
all 7540
imp 7541 89
+ 7530 5
= 847 7543
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
imp 7542 7548
imp 7549 89
imp 7550 1687
imp 7538 7551
* 1804 847
s 7553
= 169 7554
imp 7555 89
all 7556
imp 7557 89
* 1 7554
+ 7559 17
= 1004 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 7558 7565
imp 7566 89
= 7 7554
imp 7568 89
all 7569
imp 7570 89
+ 7559 5
= 1004 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 7571 7577
imp 7578 89
imp 7579 104
imp 7567 7580
all 7581
* 283 1004
s 7583
= 169 7584
imp 7585 89
all 7586
imp 7587 89
* 1 7584
+ 7589 17
= 1992 7590
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
imp 7588 7595
imp 7596 89
= 7 7584
imp 7598 89
all 7599
imp 7600 89
+ 7589 5
= 1992 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 7601 7607
imp 7608 89
imp 7609 104
imp 7597 7610
all 7611
all 7612
= 1080 462
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
imp 460 7618
imp 7619 89
= 1080 617
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 616 7625
imp 7626 89
imp 7627 104
imp 7620 7628
all 7629
all 7630
all 7631
spec 630 1140 1633
spec 7632 690 7633
spec 7613 364 7634
spec 7582 112 7635
spec 7552 1 7636
mp 7523 7637 1633
mp 7496 7638 1633
subst 7511 112 1 7639 1633
intro 7640
* 6 1876
s 7642
= 169 7643
imp 7644 89
all 7645
imp 7646 89
* 1 7643
+ 7648 17
= 847 7649
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
imp 7647 7654
imp 7655 89
= 1 512
refl 364
law 7658
subst 7657 364 5 7481 7659
subst 7656 5 364 7660 1633
mp 7496 7641 7661
subst 7480 364 5 7481 7662
mp 6819 1633 7663
intro 7664
mp 7394 7465 7665
intro 7666
dne 7667
intro 7668
intro 7669
gen 7670
gen 7671
mp 7162 7392 7672
intro 7673
intro 7674
mp 7184 1633 1633
intro 7676
intro 7677
mp 7186 1633 7678
intro 7679
dne 7680
mp 7184 7675 7681
intro 7682
mp 7180 1633 1633
intro 7684
intro 7685
mp 7186 1633 7686
intro 7687
dne 7688
mp 7180 7683 7689
intro 7690
mp 7187 7691 1633
mp 7391 1633 7692
intro 7693
gen 7694
mp 7189 7384 7695
intro 7696
dne 7697
mp 7165 1633 7698
intro 7699
gen 7700
mp 7141 7158 7701
intro 7702
dne 7703
mp 7139 1633 7704
intro 7705
gen 7706
mp 7052 7128 7707
intro 7708
dne 7709
intro 7710
= 25 168
imp 7712 89
all 7713
imp 7714 89
imp 186 108
imp 7715 7716
spec 124 193 7326
spec 7717 17 7718
spec 102 1 1633
mp 102 7719 7720
mp 423 7721 1633
mp 264 7711 7722
intro 7723
intro 7724
gen 7725
mp 7076 7127 7726
mp 7055 7063 7727
intro 7728
intro 7729
intro 7730
gen 7731
gen 7732
gen 7733
gen 7734
mp 664 7042 7735
intro 7736
+ 470 5
= 7738 364
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 616 7743
imp 7744 89
+ 470 17
= 7746 364
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 460 7751
imp 7752 89
= 665 7167
imp 7754 89
all 7755
imp 7756 89
* 7167 1
+ 7758 112
= 7759 512
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 7757 7764
imp 7765 89
= 7 7167
imp 7767 89
all 7768
imp 7769 89
+ 7758 5
= 7771 512
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 7770 7776
imp 7777 89
imp 7778 738
imp 7766 7779
* 7198 1
+ 7781 17
= 7782 519
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
imp 7202 7787
imp 7788 89
= 7 7198
imp 7790 89
all 7791
imp 7792 89
+ 7781 5
= 7794 519
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
imp 7793 7799
imp 7800 89
imp 7801 104
imp 7789 7802
all 7803
= 587 690
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 586 7809
imp 7810 89
= 289 690
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
imp 287 7816
imp 7817 89
imp 7818 104
imp 7811 7819
all 7820
all 7821
spec 606 127 1633
spec 7822 302 7823
spec 7804 5 7824
spec 7780 1 7825
+ 7172 5
= 512 7827
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
imp 7770 7832
imp 7833 89
imp 7834 7778
* 514 1
+ 7836 5
= 7837 519
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 518 7842
imp 7843 89
imp 528 7844
all 7845
= 690 318
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 307 7851
imp 7852 89
= 309 690
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 307 7858
imp 7859 89
imp 7853 7860
all 7861
all 7862
spec 611 127 1633
spec 7863 112 7864
spec 7846 17 7865
spec 7835 5 7866
mp 469 7867 1633
mp 7753 7826 7868
spec 7835 1 7866
mp 624 7870 1633
mp 7745 7869 7871
intro 7872
intro 7873
gen 7874
gen 7875
gen 7876
gen 7877
gen 7878
mp 631 7737 7879
intro 7880
mp 307 1633 1633
intro 7882
intro 7883
mp 324 1633 7884
intro 7885
dne 7886
mp 307 1633 7887
mp 322 1633 1633
intro 7889
intro 7890
mp 324 1633 7891
intro 7892
dne 7893
spec 7748 1 1633
* 428 5
+ 7896 17
= 7897 1
subst 6466 127 318 1633 6468
= 7897 42
= 470 461
spec 66 303 1633
spec 7901 1 7902
refl 309
law 7904
subst 7900 308 317 7903 7905
subst 7898 318 127 7899 7906
mp 310 7895 7907
intro 7908
mp 7750 1633 7909
intro 7910
gen 7911
mp 321 7894 7912
intro 7913
dne 7914
mp 313 7888 7915
intro 7916
intro 7917
gen 7918
gen 7919
gen 7920
gen 7921
mp 612 7881 7922
intro 7923
imp 573 89
all 7925
+ 568 17
= 569 7927
= 6454 1790
imp 7929 6106
spec 6460 17 6461
spec 7930 568 7931
+ 4851 127
= 7933 1
= 512 1
* 563 1
+ 7936 112
+ 4851 112
= 7937 7938
imp 264 738
imp 121 7940
spec 214 5 1633
spec 7941 1 7942
= 665 563
imp 7944 89
all 7945
imp 7946 89
= 562 1060
imp 7948 89
all 7949
imp 7950 89
+ 871 112
= 7952 512
+ 7936 127
= 7954 512
imp 7955 204
imp 7953 7956
imp 7951 7957
= 1568 1394
imp 7959 89
all 7960
imp 7961 89
+ 1061 127
= 7963 519
* 1060 1
+ 7965 364
= 7966 519
imp 7967 204
imp 7964 7968
imp 7962 7969
all 7970
= 1485 1804
imp 7972 89
all 7973
imp 7974 89
+ 1486 364
= 7976 690
* 1394 1
+ 7978 17
= 7979 690
imp 7980 204
imp 7977 7981
imp 7975 7982
all 7983
all 7984
= 562 1912
imp 7986 89
all 7987
imp 7988 89
+ 1805 112
= 7990 1140
* 1804 1
+ 7992 17
= 7993 1140
imp 7994 204
imp 7991 7995
imp 7989 7996
all 7997
all 7998
all 7999
all 6389
spec 581 364 1633
spec 8001 127 8002
spec 8000 17 8003
spec 7985 112 8004
spec 7971 1 8005
spec 7958 5 8006
mp 7947 8007 1633
mp 573 8008 1633
mp 570 8009 1633
mp 108 7943 8010
= 1568 1060
imp 8012 89
all 8013
imp 8014 89
= 7933 512
= 7937 512
imp 8017 264
imp 8016 8018
imp 8015 8019
= 1485 1394
imp 8021 89
all 8022
imp 8023 89
+ 1061 364
= 8025 519
+ 7965 127
= 8027 519
imp 8028 204
imp 8026 8029
imp 8024 8030
all 8031
= 1803 1804
imp 8033 89
all 8034
imp 8035 89
+ 1486 512
= 8037 690
imp 8038 7981
imp 8036 8039
all 8040
all 8041
spec 8000 112 8003
spec 8042 17 8043
spec 8032 5 8044
spec 8020 1 8045
mp 567 8046 1633
mp 570 8047 1633
mp 573 8048 1633
mp 204 8011 8049
subst 1783 5 1 8050 2247
subst 2413 1 5 8051 2433
refl 7927
law 8053
subst 7939 5 1 8052 8054
= 1 7952
refl 572
law 8057
subst 8056 572 364 1633 8058
subst 7935 572 7927 8055 8059
subst 7934 364 7927 8060 1633
mp 7928 7932 8061
mp 4727 1633 8062
intro 8063
gen 8064
mp 7926 1633 8065
intro 8066
dne 8067
mp 37 1633 8068
intro 8069
gen 8070
mp 590 1633 8071
intro 8072
dne 8073
intro 8074
mp 598 1633 1633
intro 8076
intro 8077
mp 600 1633 8078
intro 8079
dne 8080
mp 598 8075 8081
intro 8082
mp 287 1633 1633
intro 8084
intro 8085
mp 600 1633 8086
intro 8087
dne 8088
mp 287 8083 8089
intro 8090
mp 601 8091 1633
intro 8092
mp 591 1633 1633
intro 8094
intro 8095
mp 593 1633 8096
intro 8097
dne 8098
mp 591 8093 8099
intro 8100
mp 586 1633 1633
intro 8102
intro 8103
mp 593 1633 8104
intro 8105
dne 8106
mp 586 8101 8107
intro 8108
mp 594 8109 1633
intro 8110
intro 8111
gen 8112
gen 8113
gen 8114
gen 8115
mp 607 7924 8116
intro 8117
s 7933
+ 8119 1
= 8120 7933
imp 8121 89
all 8122
imp 8123 89
spec 181 569 1633
+ 7952 1
= 8126 7933
imp 8127 89
all 8128
imp 8129 89
= 8120 7952
imp 8131 89
all 8132
imp 8133 89
+ 5181 364
s 8135
+ 8136 1
* 1060 17
+ 8138 127
= 8137 8139
imp 8140 89
all 8141
imp 8142 89
+ 8139 1
= 8144 5
imp 8145 89
all 8146
imp 8147 89
= 8137 5
imp 8149 89
all 8150
imp 8151 89
imp 8148 8152
imp 8143 8153
* 1394 127
+ 8155 512
s 8156
+ 8157 1
= 8158 17
imp 8159 89
all 8160
imp 8161 89
= 8158 5
imp 8163 89
all 8164
imp 8165 89
imp 108 8166
imp 8162 8167
all 8168
s 569
spec 125 8170 1633
spec 8169 572 8171
spec 8154 569 8172
+ 4851 563
+ 8174 1
= 8175 7952
imp 8176 89
all 8177
imp 8178 89
= 8120 8174
imp 8180 89
all 8181
imp 8182 89
+ 5181 1060
= 8137 8184
imp 8185 89
all 8186
imp 8187 89
+ 8184 1
= 8189 5
imp 8190 89
all 8191
imp 8192 89
imp 8193 8152
imp 8188 8194
+ 568 561
spec 8169 8196 8171
spec 8195 572 8197
+ 4851 561
+ 8199 1
= 8200 8174
imp 8201 89
all 8202
imp 8203 89
= 8120 8199
imp 8205 89
all 8206
imp 8207 89
+ 5181 563
= 8137 8209
imp 8210 89
all 8211
imp 8212 89
+ 8209 1
= 8214 5
imp 8215 89
all 8216
imp 8217 89
imp 8218 8152
imp 8213 8219
+ 568 283
spec 8169 8221 8171
spec 8220 8196 8222
= 8170 8221
= 8119 1
imp 8225 8152
spec 110 8170 1633
spec 8226 8221 8227
= 1 8199
addS 568 112
law 8230
refl 8221
law 8232
subst 8229 8221 8170 8231 8233
mp 8224 8228 8234
mp 8208 8223 8235
+ 4851 1
= 8237 4851
imp 8238 89
all 8239
imp 8240 89
+ 5181 1
= 8242 5181
imp 8243 89
all 8244
imp 8245 89
+ 5181 5
= 8214 8247
imp 8248 89
all 8249
imp 8250 89
imp 6524 8251
imp 8246 8252
+ 8155 1
= 8254 8155
imp 8255 89
all 8256
imp 8257 89
+ 8155 17
+ 8259 1
+ 8155 5
= 8260 8261
imp 8262 89
all 8263
imp 8264 89
imp 108 8265
imp 8258 8266
all 8267
+ 4157 1
= 8269 112
imp 8270 89
all 8271
imp 8272 89
+ 4157 17
+ 8274 1
= 8275 135
imp 8276 89
all 8277
imp 8278 89
imp 108 8279
imp 8273 8280
all 8281
all 8282
spec 144 568 1633
spec 8283 568 8284
spec 8268 283 8285
spec 8253 561 8286
spec 92 568 1633
mp 8241 8287 8288
mp 567 8289 1633
mp 8204 8236 8290
mp 8183 8198 8291
+ 871 1
= 8293 7952
imp 8294 89
all 8295
imp 8296 89
= 8175 871
imp 8298 89
all 8299
imp 8300 89
= 8189 8138
imp 8302 89
all 8303
imp 8304 89
+ 8138 1
= 8306 5
imp 8307 89
all 8308
imp 8309 89
imp 8310 8193
imp 8305 8311
+ 8155 1394
+ 8313 1
= 8314 17
imp 8315 89
all 8316
imp 8317 89
= 8314 5
imp 8319 89
all 8320
imp 8321 89
imp 108 8322
imp 8318 8323
all 8324
spec 125 8196 1633
spec 8325 571 8326
spec 8312 572 8327
* 563 168
+ 8329 1
= 8330 871
imp 8331 89
all 8332
imp 8333 89
= 8175 8329
imp 8335 89
all 8336
imp 8337 89
* 1060 283
= 8189 8339
imp 8340 89
all 8341
imp 8342 89
+ 8339 1
= 8344 5
imp 8345 89
all 8346
imp 8347 89
imp 8348 8193
imp 8343 8349
* 561 6
spec 8325 8351 8326
spec 8350 571 8352
= 8196 8351
= 8174 1
imp 8355 8193
spec 110 8196 1633
spec 8356 8351 8357
= 1 8329
mulS 561 5
law 8360
refl 8351
law 8362
subst 8359 8351 8196 8361 8363
mp 8354 8358 8364
mp 8338 8353 8365
= 8344 1061
imp 8367 89
all 8368
imp 8369 89
imp 3742 8370
imp 5180 8371
= 1803 1394
imp 8373 89
all 8374
imp 8375 89
* 1394 17
+ 8377 1
= 8378 1486
imp 8379 89
all 8380
imp 8381 89
imp 108 8382
imp 8376 8383
all 8384
= 4056 112
imp 8386 89
all 8387
imp 8388 89
* 1804 17
+ 8390 1
= 8391 148
imp 8392 89
all 8393
imp 8394 89
imp 108 8395
imp 8389 8396
all 8397
all 8398
spec 157 561 1633
spec 8399 561 8400
spec 8385 6 8401
spec 8372 1 8402
mp 5176 8403 5214
mp 186 8404 1633
mp 8334 8366 8405
mp 8301 8328 8406
= 572 572
spec 8295 17 1633
mp 8408 8409 8058
intro 8410
mp 8297 8407 8411
mp 8179 8292 8412
mp 8134 8173 8413
= 572 569
= 7952 1
imp 8416 8148
spec 110 572 1633
spec 8417 569 8418
= 1 7933
refl 569
law 8421
subst 8420 569 364 1633 8422
subst 8416 364 569 8423 1633
mp 8415 8419 8424
mp 8130 8414 8425
mp 8124 8125 8426
intro 8427
imp 204 89
spec 559 1 1633
spec 558 5 8430
mp 8429 8431 1633
mp 186 8428 8432
intro 8433
dne 8434
intro 8435
intro 8436
intro 8437
gen 8438
gen 8439
gen 8440
gen 8441
gen 8442
gen 8443
mp 582 8118 8444
intro 8445
imp 2413 89
spec 210 1 1633
spec 209 5 8448
imp 272 264
spec 206 5 1633
spec 8450 1 8451
mp 200 8452 1633
mp 204 8449 8453
imp 738 121
spec 110 5 1633
spec 8455 1 8456
subst 2413 1 5 1633 2433
mp 104 8457 8458
mp 108 1633 8459
intro 8460
mp 8447 8454 8461
intro 8462
gen 8463
gen 8464
mp 560 8446 8465
intro 8466
+ 5 317
= 8468 127
spec 7321 317 1633
* 5 428
+ 17 8471
= 8472 1
spec 3101 317 3102
subst 8473 318 127 7899 8474
mp 8469 8470 8475
intro 8476
mp 7323 1633 8477
intro 8478
gen 8479
mp 321 7894 8480
intro 8481
dne 8482
intro 8483
gen 8484
gen 8485
gen 8486
gen 8487
mp 557 8467 8488
intro 8489
s 6413
* 8491 1
* 7167 17
s 8493
= 8492 8494
imp 8495 89
all 8496
imp 8497 89
imp 756 8498
all 8499
imp 8500 89
all 8501
imp 204 368
imp 229 8503
all 8504
* 6 512
s 8506
* 8507 1
* 3757 17
s 8509
= 8508 8510
imp 8511 89
all 8512
imp 8513 89
imp 423 8514
all 8515
imp 8516 89
all 8517
imp 8518 89
imp 8505 8519
imp 359 8520
spec 442 17 1633
spec 8521 5 8522
mp 493 8523 1633
mp 500 8524 1633
+ 7172 112
= 5 8526
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 7757 8531
imp 8532 89
imp 699 6819
imp 683 8534
all 8535
all 8536
imp 8537 89
imp 8533 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
s 7896
* 427 364
+ 8545 17
* 8544 8546
+ 364 8547
= 8548 462
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
imp 460 8553
imp 8554 89
* 7198 112
s 8556
* 7197 519
+ 8558 127
* 8557 8559
+ 519 8560
= 8561 521
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
imp 518 8566
imp 8567 89
imp 528 8568
imp 511 8569
all 8570
all 8571
imp 8572 89
imp 8555 8573
imp 8574 89
s 308
* 302 127
+ 8577 5
* 8576 8578
+ 127 8579
spec 8541 8580 1633
= 25 427
imp 8582 89
all 8583
imp 8584 89
imp 121 3984
spec 175 5 1633
spec 8586 302 8587
= 128 427
imp 8589 89
all 8590
imp 8591 89
= 25 127
imp 8593 89
all 8594
imp 8595 89
imp 6604 121
imp 6325 8597
= 128 17
imp 8599 89
all 8600
imp 8601 89
imp 108 635
imp 8602 8603
all 8604
spec 125 5 1633
spec 8605 112 8606
spec 8598 302 8607
mp 8596 8608 1633
+ 3639 1
= 8610 427
imp 8611 89
all 8612
imp 8613 89
= 128 3639
imp 8615 89
all 8616
imp 8617 89
* 51 364
= 6326 8619
imp 8620 89
all 8621
imp 8622 89
+ 8619 1
= 8624 5
imp 8625 89
all 8626
imp 8627 89
imp 8628 6604
imp 8623 8629
= 2907 17
imp 8631 89
all 8632
imp 8633 89
imp 108 6334
imp 8634 8635
all 8636
spec 125 112 1633
spec 8637 3616 8638
spec 8630 302 8639
= 112 3616
imp 1687 6604
spec 110 112 1633
spec 8642 3616 8643
= 1 3639
spec 56 112 1633
refl 3616
law 8647
subst 8645 3616 112 8646 8648
mp 8641 8644 8649
mp 8618 8640 8650
= 128 127
imp 8652 89
all 8653
imp 8654 89
= 8624 568
imp 8656 89
all 8657
imp 8658 89
imp 6604 8659
imp 6286 8660
= 216 563
imp 8662 89
all 8663
imp 8664 89
+ 3654 1
= 8666 871
imp 8667 89
all 8668
imp 8669 89
imp 108 8670
imp 8665 8671
all 8672
= 8666 148
imp 8674 89
all 8675
imp 8676 89
imp 108 8677
imp 493 8678
all 8679
all 8680
spec 157 51 1633
spec 8681 168 8682
spec 8673 112 8683
spec 8661 112 8684
spec 220 17 1633
mp 6282 8685 8686
spec 92 112 1633
mp 8655 8687 8688
mp 8614 8651 8689
mp 8592 8609 8690
mp 8585 8588 8691
mp 460 1633 8692
* 1 8578
+ 8694 127
* 8695 303
+ 8696 5
= 8580 8697
spec 8550 8695 1633
s 470
* 8700 8546
+ 364 8701
* 1 8546
+ 8703 364
* 8704 428
+ 8705 17
= 8702 8706
s 7758
* 7166 512
+ 8709 5
* 8708 8710
+ 512 8711
* 1 8710
+ 8713 512
* 8714 7167
+ 8715 5
= 8712 8716
all 8717
s 7781
* 7197 17
+ 8720 5
* 8719 8721
+ 17 8722
* 1 8721
+ 8724 17
* 8725 7198
+ 8726 5
= 8723 8727
all 8728
all 8729
spec 455 302 1633
spec 8730 127 8731
spec 8718 5 8732
spec 8707 1 8733
mp 8698 8699 8734
intro 8735
mp 8552 8693 8736
intro 8737
mp 8555 1633 8738
= 7836 8560
imp 8740 89
all 8741
imp 8742 89
* 4322 1
= 8744 5
imp 8745 89
all 8746
imp 8747 89
+ 690 5
= 8749 4359
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 4358 8754
imp 8755 89
imp 8748 8756
imp 4366 8757
+ 8709 112
* 8494 8759
= 169 4368
imp 8761 89
all 8762
imp 8763 89
+ 4373 17
= 1140 8765
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
imp 8764 8770
imp 8771 89
* 4368 1
= 8773 5
imp 8774 89
all 8775
imp 8776 89
+ 1140 5
= 8778 8765
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 8764 8783
imp 8784 89
imp 8777 8785
imp 8772 8786
all 8787
= 169 6934
imp 8789 89
all 8790
imp 8791 89
+ 6939 17
= 1876 8793
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
imp 8792 8798
imp 8799 89
* 6934 1
= 8801 5
imp 8802 89
all 8803
imp 8804 89
+ 1876 5
= 8806 8793
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
imp 8792 8811
imp 8812 89
imp 8805 8813
imp 8800 8814
all 8815
all 8816
= 847 462
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 460 8822
imp 8823 89
+ 847 5
= 8825 462
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 460 8830
imp 8831 89
imp 474 8832
imp 8824 8833
all 8834
all 8835
all 8836
spec 488 512 1633
spec 8837 364 8838
spec 8817 5 8839
spec 8788 1 8840
spec 8758 8760 8841
mp 528 8842 1633
= 7836 8557
imp 8844 89
all 8845
imp 8846 89
* 1060 519
s 8848
* 8849 127
s 8850
= 8744 8851
imp 8852 89
all 8853
imp 8854 89
* 8851 5
= 8744 8856
imp 8857 89
all 8858
imp 8859 89
imp 8855 8860
= 8773 17
imp 8862 89
all 8863
imp 8864 89
= 8773 69
imp 8866 89
all 8867
imp 8868 89
imp 8865 8869
all 8870
spec 249 8491 1633
spec 8871 8494 8872
spec 8861 8759 8873
* 6 519
s 8875
* 8876 1
= 8877 8851
imp 8878 89
all 8879
imp 8880 89
imp 1441 8881
spec 8882 5 1633
mp 511 8883 1633
mp 8847 8874 8884
mp 8743 8843 8885
intro 8886
intro 8887
gen 8888
gen 8889
mp 8572 8739 8890
intro 8891
mp 8575 8581 8892
intro 8893
mp 8543 1633 8894
intro 8895
gen 8896
mp 8502 8525 8897
intro 8898
dne 8899
intro 8900
intro 8901
intro 8902
gen 8903
gen 8904
gen 8905
gen 8906
mp 552 8490 8907
intro 8908
mp 460 1633 1633
intro 8910
intro 8911
mp 468 1633 8912
intro 8913
dne 8914
mp 460 1633 8915
mp 466 1633 1633
intro 8917
intro 8918
mp 468 1633 8919
intro 8920
dne 8921
+ 512 17
= 8923 8526
imp 8924 89
all 8925
imp 8926 89
= 7758 17
imp 8928 89
all 8929
+ 519 112
+ 7203 127
= 8931 8932
imp 8933 89
all 8934
imp 8935 89
* 8 7167
+ 8937 112
= 8923 8938
spec 8934 8 1633
* 18 7198
+ 8941 127
= 1790 8942
* 5 7167
+ 8944 112
subst 2873 512 8945 1633 2875
* 17 7198
+ 8947 127
+ 8948 1
= 8949 8942
* 7198 5
= 1 8951
refl 7758
law 8953
subst 8952 7758 17 1633 8954
subst 2694 17 7758 8955 2870
+ 8948 8951
= 8957 1
* 127 364
* 1 8959
* 5 8959
+ 2978 112
+ 8961 8962
+ 5 8963
+ 2881 8964
+ 8960 8965
+ 1 8966
= 1 8942
= 8942 1
+ 8961 2978
+ 5 8970
+ 2881 8971
+ 8960 8972
+ 1 8973
+ 8974 112
* 364 512
* 5 8976
* 17 8976
+ 8978 2984
+ 17 8979
+ 949 8980
+ 8977 8981
+ 5 8982
+ 8983 127
= 8984 1
+ 8973 112
+ 1 8986
+ 8982 127
+ 5 8988
= 8989 8
= 8988 1
+ 8972 112
+ 8960 8992
+ 8981 127
+ 8977 8994
+ 8977 1
= 8995 8996
= 8994 1
+ 8971 112
+ 2881 8999
+ 8980 127
+ 949 9001
= 9002 3036
= 9001 1
+ 8970 112
+ 5 9005
+ 8979 127
+ 17 9007
= 9008 25
+ 8979 1
+ 8978 2993
= 9010 9011
* 512 519
* 112 9013
+ 9014 5
+ 9015 1
+ 9014 8
= 9016 9017
all 9018
spec 23 8961 1633
spec 9019 2978 9020
spec 9012 112 9021
refl 9006
law 9023
subst 9009 9005 8963 9022 9024
+ 8980 1
+ 17 9010
= 9026 9027
+ 112 8
= 159 9029
all 9030
spec 23 5 1633
spec 9031 8970 9032
spec 9028 112 9033
subst 9004 9006 8964 9025 9034
refl 9000
law 9036
subst 9003 8999 8964 9035 9037
+ 8981 1
+ 949 9026
= 9039 9040
spec 3061 8971 3062
spec 9041 112 9042
subst 8998 9000 8965 9038 9043
refl 8993
law 9045
subst 8997 8992 8965 9044 9046
+ 8982 1
+ 8977 9039
= 9048 9049
* 17 9013
+ 9051 5
+ 9052 1
+ 9051 8
= 9053 9054
all 9055
spec 23 8960 1633
spec 9056 8972 9057
spec 9050 112 9058
subst 8991 8993 8966 9047 9059
refl 8987
law 9061
subst 8990 8986 8966 9060 9062
+ 8983 1
+ 5 9048
= 9064 9065
spec 23 1 1633
spec 22 8973 9067
spec 9066 112 9068
subst 8985 8987 8967 9063 9069
= 8942 6454
= 8941 1
+ 8959 364
+ 51 9073
* 13 9074
+ 8976 512
+ 51 9076
* 3070 9077
= 9078 1
+ 8960 2881
+ 1 9080
+ 9081 8971
+ 8977 949
+ 5 9083
+ 9084 8980
= 9085 1
+ 9080 8971
+ 1 9087
+ 9083 8980
+ 5 9089
= 9090 8
+ 9083 1
+ 8977 3036
= 9092 9093
spec 9056 2881 9057
spec 9094 8971 9095
refl 9088
law 9097
subst 9091 9087 8973 9096 9098
+ 9084 1
+ 5 9092
= 9100 9101
spec 22 9080 9067
spec 9102 8971 9103
subst 9086 9088 8974 9099 9104
* 1 9074
* 5 9074
+ 9106 9107
* 5 9077
* 17 9077
+ 9109 9110
= 9111 1
+ 9081 9107
+ 9084 9110
= 9114 9100
= 9110 1
* 5 9073
+ 2890 9117
* 17 51
* 17 9076
+ 9119 9120
= 9121 1
+ 5 9117
+ 17 9120
= 9124 25
+ 8976 1
* 17 9126
+ 8978 70
= 9127 9128
* 112 8
+ 148 238
= 9130 9131
all 9132
spec 74 5 1633
spec 9133 8959 9134
spec 9129 364 9135
refl 9123
law 9137
subst 9125 9117 8970 9136 9138
+ 1 9120
= 9121 9140
spec 53 5 1633
refl 9118
law 9143
subst 9141 2890 5 9142 9144
subst 9122 9123 8971 9139 9145
* 17 216
+ 9119 70
= 9147 9148
spec 9133 51 9134
spec 9149 9073 9150
subst 9116 9118 8971 9146 9151
refl 9113
law 9153
subst 9115 9107 8971 9152 9154
+ 1 9110
= 9111 9156
= 9109 1
* 1 9073
+ 52 9159
* 5 9076
+ 2890 9161
= 9162 1
+ 1 9159
+ 5 9161
= 9165 8
* 5 9126
+ 8977 59
= 9167 9168
spec 73 8959 2901
spec 9169 364 9170
refl 9164
law 9172
subst 9166 9159 9080 9171 9173
+ 1 9161
= 9162 9175
refl 9160
law 9177
subst 9176 52 1 2894 9178
subst 9163 9164 9081 9174 9179
spec 2900 9073 2902
subst 9158 9160 9081 9180 9181
refl 9108
law 9183
subst 9157 9106 9081 9182 9184
subst 9112 9113 9082 9155 9185
* 3070 1
+ 59 70
= 9187 9188
spec 80 1 1633
spec 79 5 9190
spec 9189 9074 9191
subst 9079 9108 9082 9186 9192
subst 9079 9082 8974 9105 9193
* 13 7167
* 3070 7198
= 9196 9187
= 7198 1
+ 9073 51
+ 9076 51
= 9200 1
+ 8959 2884
+ 8976 216
+ 51 9126
= 9203 9204
+ 9013 8
+ 9013 1
+ 5 9207
= 9206 9208
all 9209
spec 34 8959 1633
spec 9210 51 9211
spec 9205 364 9212
+ 8959 2906
+ 8976 2912
= 9215 9126
refl 9214
law 9217
subst 9216 2906 2884 2911 9218
+ 9076 1
+ 8976 2907
= 9220 9221
+ 9013 5
+ 9223 1
= 9224 9206
all 9225
spec 23 8959 1633
spec 9226 364 9227
spec 9222 51 9228
subst 9201 9214 9202 9219 9229
subst 9201 9202 9074 9213 9230
s 9073
= 1 9200
+ 9073 0
s 9234
+ 9076 0
s 9236
= 9237 193
add0 9073
law 9239
refl 9235
law 9241
subst 9238 9234 9073 9240 9242
addS 9073 0
law 9244
subst 9201 9235 9232 9243 9245
refl 9199
law 9247
subst 9233 9199 9232 9246 9248
= 7198 193
= 7197 1
+ 51 127
* 9252 364
* 2884 512
= 9254 1
+ 364 8959
spec 2909 8959 2910
+ 8619 8959
* 51 512
+ 9259 8976
+ 1 8976
= 9260 9261
spec 56 364 1633
refl 9258
law 9264
subst 9262 8619 364 9263 9265
* 2884 1
+ 55 2682
= 9267 9268
* 1593 1
+ 55 59
= 9270 9271
all 9272
spec 80 51 1633
spec 9273 127 9274
spec 9269 364 9275
subst 9255 9258 9256 9266 9276
subst 9255 9256 9073 9257 9277
= 7197 2217
= 563 1
+ 127 51
= 6326 6457
spec 15 127 1633
spec 9282 51 9283
= 1 2906
= 2906 1
+ 127 0
s 9287
= 2916 193
add0 127
law 9290
refl 9288
law 9292
subst 9289 9287 127 9291 9293
addS 127 0
law 9295
subst 9286 9288 561 9294 9296
refl 9281
law 9298
subst 9285 9281 561 9297 9299
subst 9280 9281 9252 9284 9300
refl 7166
law 9302
subst 9279 561 9252 9301 9303
subst 9251 9253 9073 9278 9304
refl 7167
law 9306
subst 9250 7166 9073 9305 9307
subst 9198 9232 9199 9249 9308
subst 9198 9199 9074 9231 9309
refl 9195
law 9311
subst 9197 7167 9074 9310 9312
= 8941 7203
refl 8937
law 9315
subst 9314 8 13 3103 9316
subst 9072 9195 9075 9313 9317
subst 9072 9075 8974 9194 9318
refl 8938
law 9320
subst 9071 8937 8974 9319 9321
subst 8969 8975 8967 9070 9322
subst 8968 8938 8967 9323 9321
+ 8964 9081
+ 2984 127
+ 8978 9326
+ 17 9327
+ 9328 9084
= 9329 1
+ 2881 8963
+ 8960 9331
+ 1 9332
+ 5 9333
+ 949 9327
+ 8977 9335
+ 5 9336
+ 17 9337
= 9338 1
+ 5 9332
+ 1 9340
+ 17 9336
+ 5 9342
= 9343 8
= 9342 1
+ 5 9331
+ 8960 9346
+ 17 9335
+ 8977 9348
= 9349 8996
+ 17 3036
+ 949 25
= 9351 9352
+ 5 113
= 9029 9354
all 9355
spec 34 5 1633
spec 9356 2881 9357
spec 9353 8963 9358
refl 9347
law 9360
subst 9350 9346 8965 9359 9361
+ 17 8996
+ 8977 25
= 9363 9364
spec 9356 8960 9357
spec 9365 9331 9366
subst 9345 9347 8966 9362 9367
refl 9341
law 9369
subst 9344 9340 8966 9368 9370
spec 9356 1 9357
spec 32 9332 9372
subst 9339 9341 8967 9371 9373
+ 8963 9081
+ 5 9375
+ 9327 9084
+ 17 9377
= 9378 25
= 9377 1
+ 2881 8962
+ 8960 9381
+ 1 9382
+ 8961 9383
+ 949 9326
+ 8977 9385
+ 5 9386
+ 8978 9387
= 9388 1
+ 8961 9382
+ 1 9390
+ 8978 9386
+ 5 9392
= 9393 8
= 9392 1
+ 8961 9381
+ 8960 9396
+ 8978 9385
+ 8977 9398
= 9399 8996
+ 8978 3036
+ 8978 1
+ 949 9402
= 9401 9403
+ 9014 1
+ 5 9405
= 9017 9406
all 9407
spec 34 8961 1633
spec 9408 2881 9409
spec 9404 8962 9410
refl 9397
law 9412
subst 9400 9396 9331 9411 9413
+ 8978 8996
+ 8977 9402
= 9415 9416
spec 9408 8960 9409
spec 9417 9381 9418
subst 9395 9397 9332 9414 9419
refl 9391
law 9421
subst 9394 9390 9332 9420 9422
+ 8978 8
+ 5 9402
= 9424 9425
spec 9408 1 9409
spec 9426 9382 9427
subst 9389 9391 9333 9423 9428
+ 8962 9081
+ 8961 9430
+ 9326 9084
+ 8978 9432
= 9433 9402
= 9432 1
+ 2881 112
+ 8960 9436
+ 1 9437
+ 2978 9438
+ 949 127
+ 8977 9440
+ 5 9441
+ 2984 9442
= 9443 1
+ 2978 9437
+ 1 9445
+ 2984 9441
+ 5 9447
= 9448 8
= 9447 1
+ 2978 9436
+ 8960 9451
+ 2984 9440
+ 8977 9453
= 9454 8996
+ 2984 3036
= 9456 3056
+ 3337 8
+ 3337 1
+ 5 9459
= 9458 9460
all 9461
spec 34 2978 1633
spec 9462 2881 9463
spec 9457 112 9464
refl 9452
law 9466
subst 9455 9451 9381 9465 9467
+ 2984 8996
+ 8977 2993
= 9469 9470
spec 9462 8960 9463
spec 9471 9436 9472
subst 9450 9452 9382 9468 9473
refl 9446
law 9475
subst 9449 9445 9382 9474 9476
+ 2984 8
+ 5 2993
= 9478 9479
spec 9462 1 9463
spec 9480 9437 9481
subst 9444 9446 9383 9477 9482
+ 112 9081
+ 2978 9484
+ 127 9084
+ 2984 9486
= 9487 2993
= 9486 1
+ 112 9080
+ 1 9490
+ 127 9083
+ 5 9492
= 9493 8
= 9492 1
+ 112 2881
+ 8960 9496
+ 127 949
+ 8977 9498
= 9499 8996
= 128 6454
spec 15 112 1633
spec 9501 2881 9502
refl 9497
law 9504
subst 9500 9496 9436 9503 9505
+ 127 8996
+ 8977 128
= 9507 9508
+ 364 8
+ 5 6326
= 9510 9511
all 9512
spec 34 112 1633
spec 9513 8960 9514
spec 9509 2881 9515
subst 9495 9497 9437 9506 9516
refl 9491
law 9518
subst 9494 9490 9437 9517 9519
+ 127 8
+ 5 128
= 9521 9522
spec 9513 1 9514
spec 9523 9080 9524
subst 9489 9491 9438 9520 9525
refl 9485
law 9527
subst 9488 9484 9438 9526 9528
+ 9326 1
+ 2984 128
= 9530 9531
+ 3337 5
+ 9533 1
= 9534 9458
all 9535
spec 23 2978 1633
spec 9536 112 9537
spec 9532 9081 9538
subst 9435 9485 9439 9529 9539
subst 9435 9439 9383 9483 9540
refl 9431
law 9542
subst 9434 9430 9383 9541 9543
+ 9327 1
+ 8978 9530
= 9545 9546
spec 9019 8962 9020
spec 9547 9081 9548
subst 9380 9431 9384 9544 9549
subst 9380 9384 9333 9429 9550
refl 9376
law 9552
subst 9379 9375 9333 9551 9553
+ 9328 1
+ 17 9545
= 9555 9556
spec 9031 8963 9032
spec 9557 9081 9558
subst 9330 9376 9334 9554 9559
subst 9330 9334 8967 9374 9560
+ 8964 7758
+ 9328 8951
= 9563 9555
= 8951 1
* 9074 1
* 9077 5
= 9567 1
* 9073 1
+ 55 9569
* 9076 5
+ 798 9571
= 9572 1
+ 1 9569
+ 5 9571
= 9575 8
= 9571 1
* 8959 1
+ 9578 2682
* 8976 5
+ 9580 1606
= 9581 1
+ 8960 2682
+ 8977 1606
= 9584 8996
refl 9583
law 9586
subst 9585 2682 2881 2936 9587
= 9581 2942
= 9580 1
* 127 2881
* 364 949
= 9592 1
* 4620 364
* 2978 1
* 5 2682
= 9595 9596
spec 86 1 1633
spec 85 127 9598
spec 9597 364 9599
* 127 1
* 9601 364
* 2680 512
= 9603 2217
= 2682 2881
spec 66 127 1633
spec 9605 1 9606
refl 9602
law 9608
subst 9604 9601 4620 9607 9609
= 1 9603
* 2680 1
* 364 59
= 9612 9613
* 1606 1
* 512 59
= 9615 9616
all 9617
spec 86 127 1633
spec 9618 1 9619
spec 9614 364 9620
subst 9611 9602 9591 9621 9609
subst 9593 9602 9594 9610 9622
subst 9593 9594 8960 9600 9623
* 127 2682
* 364 1606
= 9626 2682
refl 9625
law 9628
subst 9627 2682 2881 2936 9629
* 8976 1
* 364 2216
= 9631 9632
spec 9618 364 9619
spec 9633 1 9634
subst 9590 9625 9591 9630 9635
subst 9590 9591 8960 9624 9636
refl 9579
law 9638
subst 9589 9578 8960 9637 9639
subst 9582 9583 9080 9588 9640
* 9076 1
+ 9631 2216
= 9642 9643
* 9223 1
* 9013 1
+ 9646 59
= 9645 9647
all 9648
spec 80 8959 1633
spec 9649 364 9650
spec 9644 1 9651
subst 9577 9579 9080 9641 9652
refl 9574
law 9654
subst 9576 9569 9080 9653 9655
+ 1 9571
= 9572 9657
spec 56 1 1633
refl 9570
law 9660
subst 9658 55 1 9659 9661
subst 9573 9574 9081 9656 9662
* 9077 1
+ 55 9642
= 9664 9665
spec 9273 9073 9274
spec 9666 1 9667
subst 9568 9570 9081 9663 9668
= 8951 64
subst 9670 7167 9074 9310 8954
subst 9565 9566 9081 9669 9671
refl 9562
law 9673
subst 9564 7758 9081 9672 9674
+ 1 8951
= 8957 9676
= 8948 1
= 8948 6454
= 8947 1
= 8947 70
refl 8944
law 9682
subst 9681 7167 9074 9310 9683
subst 9680 9107 8971 9152 9684
refl 8945
law 9686
subst 9679 8944 8971 9685 9687
subst 9678 8999 8964 9035 9688
+ 8945 7758
refl 9690
law 9691
subst 9677 8945 8964 9689 9692
subst 8958 9562 9325 9675 9693
subst 8958 9325 8967 9561 9694
subst 8958 8967 8938 9324 9695
subst 8950 7758 17 8956 9696
subst 8943 8945 512 8946 9697
mp 8939 8940 9698
intro 9699
mp 8936 1633 9700
intro 9701
gen 9702
mp 8930 1633 9703
intro 9704
dne 9705
mp 8927 1633 9706
intro 9707
gen 9708
mp 465 8922 9709
intro 9710
dne 9711
mp 479 8916 9712
intro 9713
intro 9714
intro 9715
gen 9716
gen 9717
gen 9718
gen 9719
gen 9720
mp 489 8909 9721
intro 9722
* 666 722
+ 112 9724
= 9725 1
* 1 1430
* 17 112
* 1 9728
* 112 112
* 17 9730
* 1 9731
+ 17 9728
+ 5 9733
+ 9732 9734
+ 9729 9735
+ 9727 9736
+ 64 9737
* 5 722
+ 9739 112
* 9740 561
+ 9741 17
= 1 9742
= 9742 1
+ 9732 9733
+ 9729 9745
+ 9727 9746
+ 64 9747
+ 9748 5
* 5 17
* 5 3489
* 112 127
* 5 9752
* 127 127
* 112 9754
* 5 9755
+ 112 9752
+ 9756 9757
+ 9753 9758
+ 9751 9759
+ 9750 9760
+ 9761 17
= 9762 1
+ 9747 5
+ 64 9764
+ 9760 17
+ 9750 9766
+ 9750 1
= 9767 9768
= 9766 1
+ 9746 5
+ 9727 9771
+ 9759 17
+ 9751 9773
+ 9751 1
= 9774 9775
= 9773 1
+ 9745 5
+ 9729 9778
+ 9758 17
+ 9753 9780
+ 9753 1
= 9781 9782
= 9780 1
+ 9733 5
+ 9732 9785
+ 9757 17
+ 9756 9787
+ 9756 1
= 9788 9789
= 9787 1
+ 5 9728
+ 17 9792
+ 112 25
+ 17 113
= 9794 9795
all 9523
spec 34 17 1633
spec 9797 5 9798
spec 9796 9728 9799
+ 9728 5
+ 17 9801
+ 9752 17
+ 112 9803
= 9804 113
+ 9752 1
+ 1 9752
= 9806 9807
spec 15 9728 1633
spec 9808 5 9809
refl 9802
law 9811
subst 9805 9801 9792 9810 9812
+ 9757 1
+ 112 9806
= 9814 9815
+ 6679 1
= 9817 9521
all 9818
spec 23 17 1633
spec 9819 9728 9820
spec 9816 5 9821
subst 9791 9802 9793 9813 9822
subst 9791 9793 9734 9800 9823
refl 9786
law 9825
subst 9790 9785 9734 9824 9826
+ 9758 1
+ 9756 9814
= 9828 9829
* 364 364
* 127 9831
* 17 9832
+ 9833 5
+ 9834 1
+ 9833 8
= 9835 9836
all 9837
spec 23 9732 1633
spec 9838 9733 9839
spec 9830 5 9840
subst 9784 9786 9735 9827 9841
refl 9779
law 9843
subst 9783 9778 9735 9842 9844
+ 9759 1
+ 9753 9828
= 9846 9847
* 17 8959
+ 9849 5
+ 9850 1
+ 9849 8
= 9851 9852
all 9853
spec 23 9729 1633
spec 9854 9745 9855
spec 9848 5 9856
subst 9777 9779 9736 9845 9857
refl 9772
law 9859
subst 9776 9771 9736 9858 9860
+ 9760 1
+ 9751 9846
= 9862 9863
* 17 1363
+ 9865 5
+ 9866 1
+ 9865 8
= 9867 9868
all 9869
spec 23 9727 1633
spec 9870 9746 9871
spec 9864 5 9872
subst 9770 9772 9737 9861 9873
refl 9765
law 9875
subst 9769 9764 9737 9874 9876
+ 9761 1
+ 9750 9862
= 9878 9879
+ 9801 1
+ 9728 8
= 9881 9882
all 9883
spec 23 64 1633
spec 9884 9747 9885
spec 9880 5 9886
subst 9763 9765 9738 9877 9887
= 9742 42
= 9741 1
+ 9729 17
+ 64 9891
+ 51 112
* 9892 9893
+ 9753 112
+ 9750 9895
* 9896 9252
= 9897 1
+ 64 9727
+ 9899 9746
+ 9750 9751
+ 9901 1
+ 9750 9775
= 9902 9903
spec 9884 9727 9885
spec 9904 9746 9905
* 64 9893
* 9891 9893
+ 9907 9908
* 9750 9252
* 9895 9252
+ 9910 9911
= 9912 1
+ 9899 9908
+ 9901 9911
= 9915 9902
= 9911 1
+ 9729 9732
+ 9918 9733
+ 9753 9756
+ 9920 1
+ 9753 9789
= 9921 9922
spec 9854 9732 9855
spec 9923 9733 9924
* 9729 9893
* 17 9893
+ 9926 9927
* 9753 9252
* 112 9252
+ 9929 9930
= 9931 1
+ 9918 9927
+ 9920 9930
= 9934 9921
= 9930 1
+ 9119 9728
* 112 51
+ 9938 9752
= 9939 9807
spec 53 17 1633
refl 9937
law 9942
subst 9940 9119 17 9941 9943
* 112 216
+ 9938 238
= 9945 9946
* 127 8
+ 731 9601
= 9948 9949
all 9950
spec 74 17 1633
spec 9951 51 9952
spec 9947 112 9953
subst 9936 9937 9733 9944 9954
refl 9933
law 9956
subst 9935 9927 9733 9955 9957
+ 1 9930
= 9931 9959
= 9929 1
* 9729 51
* 9729 112
+ 9962 9963
* 9753 51
* 9753 127
+ 9965 9966
= 9967 1
+ 9729 9963
+ 9753 9966
= 9970 9782
= 9966 1
* 9728 112
* 1 9973
* 9752 127
* 5 9975
= 9976 59
* 9752 1
* 112 9601
= 9978 9979
* 731 1
* 127 59
= 9981 9982
all 9983
spec 86 17 1633
spec 9984 112 9985
spec 9980 112 9986
refl 9974
law 9988
subst 9977 9973 9731 9987 9989
* 9753 1
* 5 9978
= 9991 9992
spec 85 9728 9598
spec 9993 112 9994
subst 9972 9974 9732 9990 9995
refl 9969
law 9997
subst 9971 9963 9732 9996 9998
+ 1 9966
= 9967 10000
spec 53 9729 1633
refl 9964
law 10003
subst 10001 9962 9729 10002 10004
subst 9968 9969 9918 9999 10005
* 9753 216
+ 9965 9991
= 10007 10008
* 9849 8
* 9849 5
* 9849 1
+ 10011 10012
= 10010 10013
all 10014
spec 74 9729 1633
spec 10015 51 10016
spec 10009 112 10017
subst 9961 9964 9918 10006 10018
refl 9928
law 10020
subst 9960 9926 9918 10019 10021
subst 9932 9933 9919 9958 10022
* 9895 1
+ 9991 238
= 10024 10025
* 9850 1
+ 10012 59
= 10027 10028
all 10029
spec 80 9729 1633
spec 10030 17 10031
spec 10026 9893 10032
subst 9917 9928 9919 10023 10033
subst 9917 9919 9746 9925 10034
refl 9914
law 10036
subst 9916 9908 9746 10035 10037
+ 1 9911
= 9912 10039
= 9910 1
* 64 51
* 64 112
+ 10042 10043
* 9750 51
* 9750 127
+ 10045 10046
= 10047 1
+ 64 10043
+ 9750 10046
= 10050 9768
* 9750 1
* 5 70
= 10052 10053
spec 85 5 9598
spec 10054 112 10055
refl 10049
law 10057
subst 10051 10043 9727 10056 10058
+ 1 10046
= 10047 10060
spec 53 64 1633
refl 10044
law 10063
subst 10061 10042 64 10062 10064
subst 10048 10049 9899 10059 10065
* 9750 216
+ 10045 10052
= 10067 10068
* 9728 8
* 9728 5
* 9728 1
+ 10071 10072
= 10070 10073
all 10074
spec 74 64 1633
spec 10075 51 10076
spec 10069 112 10077
subst 10041 10044 9899 10066 10078
refl 9909
law 10080
subst 10040 9907 9899 10079 10081
subst 9913 9914 9900 10038 10082
* 9896 1
+ 10052 10024
= 10084 10085
* 9801 1
+ 10072 59
= 10087 10088
all 10089
spec 80 64 1633
spec 10090 9891 10091
spec 10086 9893 10092
subst 9898 9909 9900 10083 10093
subst 9898 9900 9748 9906 10094
* 9892 283
* 9896 561
= 10097 10084
= 561 1
+ 112 51
spec 9501 51 9502
= 1 9281
= 9281 1
+ 112 0
s 10104
= 9288 193
add0 112
law 10107
refl 10105
law 10109
subst 10106 10104 112 10108 10110
addS 112 0
law 10112
subst 10103 10105 283 10111 10113
refl 10100
law 10115
subst 10102 10100 283 10114 10116
subst 10099 10100 9893 10101 10117
refl 10096
law 10119
subst 10098 283 9893 10118 10120
* 1 561
= 9741 10122
= 9740 1
+ 64 9729
+ 10125 17
+ 9750 9753
+ 10127 1
+ 9750 9782
= 10128 10129
spec 9884 9729 9885
spec 10130 17 10131
= 9740 1790
= 9739 1
* 1 9792
* 5 25
+ 9750 59
= 10136 10137
spec 73 5 2901
spec 10138 9728 10139
= 9739 59
= 722 1
= 722 42
= 9601 4620
spec 66 112 1633
spec 10144 17 10145
refl 445
law 10147
subst 10143 348 9728 10146 10148
subst 10142 9801 9792 9810 10149
refl 448
law 10151
subst 10141 445 9792 10150 10152
subst 10134 10135 10125 10140 10153
refl 449
law 10155
subst 10133 448 10125 10154 10156
subst 10124 10126 9892 10132 10157
refl 450
law 10159
subst 10123 449 9892 10158 10160
subst 9890 10096 9894 10121 10161
subst 9890 9894 9748 10095 10162
refl 451
law 10164
subst 9889 450 9748 10163 10165
subst 9744 9749 9738 9888 10166
subst 9743 451 9738 10167 10165
+ 9732 9792
+ 9729 10169
+ 9727 10170
+ 64 10171
+ 17 10172
+ 17 9752
+ 9756 10174
+ 9753 10175
+ 9751 10176
+ 9750 10177
+ 112 10178
= 10179 1
+ 17 10171
+ 64 10181
+ 112 10177
+ 9750 10183
= 10184 9768
= 10183 1
+ 17 10170
+ 9727 10187
+ 112 10176
+ 9751 10189
= 10190 9775
= 10189 1
+ 17 10169
+ 9729 10193
+ 112 10175
+ 9753 10195
= 10196 9782
= 10195 1
+ 9732 9793
+ 112 10174
+ 9756 10200
= 10201 9789
refl 10199
law 10203
subst 10202 9793 9734 9800 10204
+ 112 9789
+ 9756 113
= 10206 10207
spec 9797 9732 9798
spec 10208 9792 10209
subst 10198 10199 9735 10205 10210
refl 10194
law 10212
subst 10197 10193 9735 10211 10213
+ 112 9782
+ 9753 113
= 10215 10216
spec 9797 9729 9798
spec 10217 10169 10218
subst 10192 10194 9736 10214 10219
refl 10188
law 10221
subst 10191 10187 9736 10220 10222
+ 112 9775
+ 9751 113
= 10224 10225
spec 9797 9727 9798
spec 10226 10170 10227
subst 10186 10188 9737 10223 10228
refl 10182
law 10230
subst 10185 10181 9737 10229 10231
+ 112 9768
+ 9750 113
= 10233 10234
spec 9797 64 9798
spec 10235 10171 10236
subst 10180 10182 9738 10232 10237
= 9725 113
= 9724 1
+ 1 1266
+ 51 10241
* 10242 9792
* 5 127
+ 5 10244
+ 51 10245
* 10246 10174
= 10247 1
+ 9727 9918
+ 64 10249
+ 9792 10250
+ 9751 9920
+ 9750 10252
+ 10174 10253
= 10254 1
+ 9732 9728
+ 9729 10256
+ 9727 10257
+ 64 10258
+ 5 10259
+ 9756 9752
+ 9753 10261
+ 9751 10262
+ 9750 10263
+ 17 10264
= 10265 1
+ 5 10258
+ 64 10267
+ 17 10263
+ 9750 10269
= 10270 9768
= 10269 1
+ 5 10257
+ 9727 10273
+ 17 10262
+ 9751 10275
= 10276 9775
= 10275 1
+ 5 10256
+ 9729 10279
+ 17 10261
+ 9753 10281
= 10282 9782
+ 17 9789
+ 9756 25
= 10284 10285
spec 9356 9732 9357
spec 10286 9728 10287
refl 10280
law 10289
subst 10283 10279 10169 10288 10290
+ 17 9782
+ 9753 25
= 10292 10293
spec 9356 9729 9357
spec 10294 10256 10295
subst 10278 10280 10170 10291 10296
refl 10274
law 10298
subst 10277 10273 10170 10297 10299
+ 17 9775
+ 9751 25
= 10301 10302
spec 9356 9727 9357
spec 10303 10257 10304
subst 10272 10274 10171 10300 10305
refl 10268
law 10307
subst 10271 10267 10171 10306 10308
+ 17 9768
+ 9750 25
= 10310 10311
spec 9356 64 9357
spec 10312 10258 10313
subst 10266 10268 10172 10309 10314
+ 9728 10250
+ 5 10316
+ 9752 10253
+ 17 10318
= 10319 25
= 10318 1
+ 9728 10249
+ 64 10322
+ 9752 10252
+ 9750 10324
= 10325 9768
= 10324 1
+ 9728 9918
+ 9727 10328
+ 9752 9920
+ 9751 10330
= 10331 9775
= 10330 1
+ 9728 9732
+ 9729 10334
+ 9752 9756
+ 9753 10336
= 10337 9782
spec 9808 9732 9809
refl 10335
law 10340
subst 10338 10334 10256 10339 10341
+ 9752 9782
+ 9753 9806
= 10343 10344
+ 8959 8
+ 8959 1
+ 5 10347
= 10346 10348
all 10349
spec 34 9728 1633
spec 10350 9729 10351
spec 10345 9732 10352
subst 10333 10335 10257 10342 10353
refl 10329
law 10355
subst 10332 10328 10257 10354 10356
+ 9752 9775
+ 9751 9806
= 10358 10359
spec 10350 9727 10351
spec 10360 9918 10361
subst 10327 10329 10258 10357 10362
refl 10323
law 10364
subst 10326 10322 10258 10363 10365
+ 9752 9768
+ 9750 9806
= 10367 10368
spec 10350 64 10351
spec 10369 10249 10370
subst 10321 10323 10259 10366 10371
refl 10317
law 10373
subst 10320 10316 10259 10372 10374
+ 10174 1
+ 17 9806
= 10376 10377
spec 9031 9728 9032
spec 10378 10250 10379
subst 10255 10317 10260 10375 10380
subst 10255 10260 10172 10315 10381
* 51 9792
* 10241 9792
+ 10383 10384
* 51 10174
* 10245 10174
+ 10386 10387
= 10388 1
+ 9792 10384
+ 10174 10387
= 10391 10376
= 10387 1
+ 9727 9732
+ 10125 10394
+ 9751 9756
+ 10127 10396
= 10397 1
+ 9729 10394
+ 64 10399
+ 9753 10396
+ 9750 10401
= 10402 9768
+ 9753 9775
+ 9751 9782
= 10404 10405
+ 9849 1
+ 5 10407
= 9852 10408
all 10409
spec 34 9729 1633
spec 10410 9727 10411
spec 10406 9732 10412
refl 10400
law 10414
subst 10403 10399 10249 10413 10415
spec 10130 10394 10131
subst 10398 10400 10250 10416 10417
* 1266 9792
+ 10135 10419
* 5 10174
* 10244 10174
+ 10421 10422
= 10423 1
+ 10125 10419
+ 10127 10422
= 10426 10128
= 10422 1
* 1266 5
* 1266 9728
+ 10429 10430
* 10244 17
* 10244 9752
+ 10432 10433
= 10434 1
+ 9727 10430
+ 9751 10433
= 10437 9775
= 10433 1
* 112 9728
* 1 10440
* 127 9752
* 5 10442
= 10443 59
= 10442 1
* 348 112
* 721 127
= 10447 4620
refl 10446
law 10449
subst 10448 348 9728 10146 10450
= 1 10447
* 721 1
* 127 238
= 10453 10454
all 9614
spec 86 112 1633
spec 10456 17 10457
spec 10455 112 10458
subst 10452 10446 10440 10459 10450
subst 10445 10446 9973 10451 10460
subst 10445 9973 9731 9987 10461
refl 10441
law 10463
subst 10444 10440 9731 10462 10464
* 10244 1
* 5 9601
= 10466 10467
spec 85 112 9598
spec 10468 9728 10469
subst 10439 10441 9732 10465 10470
refl 10436
law 10472
subst 10438 10430 9732 10471 10473
+ 1 10433
= 10434 10475
= 10432 1
* 1 148
* 5 146
= 10479 59
spec 10144 5 10145
refl 10478
law 10482
subst 10480 148 1430 10481 10483
spec 10468 5 10469
subst 10477 10478 9727 10484 10485
refl 10431
law 10487
subst 10476 10429 9727 10486 10488
subst 10435 10436 10394 10474 10489
* 10244 25
+ 10432 10466
= 10491 10492
* 17 364
* 10494 8
* 10494 5
* 10494 1
+ 10496 10497
= 10495 10498
all 10499
spec 74 1266 1633
spec 10500 5 10501
spec 10493 9728 10502
subst 10428 10431 10394 10490 10503
refl 10425
law 10505
subst 10427 10419 10394 10504 10506
+ 1 10422
= 10423 10508
refl 10420
law 10510
subst 10509 10135 10125 10140 10511
subst 10424 10425 10395 10507 10512
* 10245 1
+ 59 10466
= 10514 10515
spec 79 1266 9190
spec 10516 9792 10517
subst 10393 10420 10395 10513 10518
subst 10393 10395 10250 10418 10519
refl 10390
law 10521
subst 10392 10384 10250 10520 10522
+ 1 10387
= 10388 10524
= 10386 1
* 51 9728
+ 798 10527
* 51 9752
+ 3654 10529
= 10530 1
+ 5 10527
+ 17 10529
= 10533 25
spec 56 9728 1633
refl 10532
law 10536
subst 10534 10527 9728 10535 10537
+ 1 10529
= 10530 10539
spec 56 5 1633
refl 10528
law 10542
subst 10540 798 5 10541 10543
subst 10531 10532 9792 10538 10544
* 51 25
+ 3654 55
= 10546 10547
* 51 8
+ 798 55
= 10549 10550
all 10551
spec 74 51 1633
spec 10552 5 10553
spec 10548 9728 10554
subst 10526 10528 9792 10545 10555
refl 10385
law 10557
subst 10525 10383 9792 10556 10558
subst 10389 10390 10251 10523 10559
* 10246 1
+ 55 10514
= 10561 10562
spec 9273 10241 9274
spec 10563 9792 10564
subst 10248 10385 10251 10560 10565
subst 10248 10251 10172 10382 10566
* 10242 445
* 10246 722
= 10569 10561
refl 10568
law 10571
subst 10570 445 9792 10150 10572
* 1 722
= 9724 10574
= 666 1
+ 10241 51
+ 10245 51
= 10578 1
+ 51 1266
+ 1 10580
+ 5 216
= 10582 3005
spec 34 1 1633
spec 33 51 10584
spec 10583 1266 10585
+ 1266 51
+ 1 10587
+ 10244 51
+ 5 10589
= 10590 8
+ 10244 1
+ 1 10244
= 10592 10593
spec 15 1266 1633
spec 10594 51 10595
refl 10588
law 10597
subst 10591 10587 10580 10596 10598
+ 10245 1
+ 5 10592
= 10600 10601
spec 22 1266 9067
spec 10602 51 10603
subst 10579 10588 10581 10599 10604
subst 10579 10581 10242 10586 10605
s 10241
= 1 10578
+ 10241 0
s 10609
+ 10245 0
s 10611
= 10612 193
add0 10241
law 10614
refl 10610
law 10616
subst 10613 10609 10241 10615 10617
addS 10241 0
law 10619
subst 10579 10610 10607 10618 10620
refl 10577
law 10622
subst 10608 10577 10607 10621 10623
= 666 193
= 568 1
* 9893 1
* 9252 5
= 10628 1
+ 55 238
+ 798 731
= 10631 1
+ 1 238
+ 5 731
= 10634 8
spec 10144 1 10145
refl 10633
law 10637
subst 10635 238 1266 10636 10638
+ 1 731
= 10631 10640
refl 10630
law 10642
subst 10641 55 1 9659 10643
subst 10632 10633 10241 10639 10644
* 9252 1
+ 55 9601
= 10646 10647
spec 9273 112 9274
spec 10648 1 10649
subst 10629 10630 10241 10645 10650
= 568 64
refl 288
law 10653
subst 10652 283 9893 10118 10654
subst 10626 10627 10241 10651 10655
refl 444
law 10657
subst 10625 288 10241 10656 10658
subst 10576 10607 10577 10624 10659
subst 10576 10577 10242 10606 10660
refl 446
law 10662
subst 10575 444 10242 10661 10663
subst 10240 10568 10243 10573 10664
subst 10240 10243 10172 10567 10665
refl 447
law 10667
subst 10239 446 10172 10666 10668
subst 9726 10173 9738 10238 10669
subst 9726 9738 451 10168 10670
gen 10671
gen 10672
gen 10673
gen 10674
mp 456 9723 10675
intro 10676
imp 423 8498
all 10678
imp 10679 89
all 10680
imp 10681 89
imp 204 10682
all 10683
spec 10683 1 1633
spec 92 1 1633
mp 92 10685 10686
intro 10687
imp 287 8498
all 10689
imp 10690 89
all 10691
imp 10692 89
imp 379 10693
imp 10683 10694
all 10695
imp 828 434
all 10697
imp 10698 89
all 10699
imp 10700 89
imp 97 10701
ind 10683
s 6347
* 10704 1
* 303 0
s 10706
= 10705 10707
imp 10708 89
all 10709
imp 10710 89
imp 828 10711
all 10712
spec 10699 0 1633
spec 181 1 1633
imp 97 186
imp 948 10716
spec 5643 0 5644
spec 10717 1 10718
mp 828 10719 1633
mp 97 10720 5999
mp 180 10715 10721
intro 10722
dne 10723
intro 10724
gen 10725
mp 10713 10714 10726
intro 10727
intro 10728
mp 10702 10703 10729
spec 7717 5 7718
mp 102 10731 7720
mp 379 10732 1633
mp 204 1633 10733
= 7 561
imp 10735 89
all 10736
imp 10737 89
* 7198 17
s 10739
= 8508 10740
imp 10741 89
all 10742
imp 10743 89
imp 10738 10744
all 10745
imp 10746 89
all 10747
imp 10748 89
* 384 5
= 10750 8708
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
all 10755
= 113 112
imp 10757 89
all 10758
imp 10759 89
* 514 5
= 10761 8719
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 756 10768
imp 8655 10769
imp 7196 10770
imp 6277 10771
imp 6338 7242
imp 229 10773
all 10774
* 685 5
s 8744
= 10776 10777
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
all 10782
imp 10783 89
imp 379 10784
imp 7323 10785
imp 10775 10786
imp 1484 10787
all 10788
= 59 690
imp 10790 89
all 10791
imp 10792 89
imp 363 10793
imp 229 10794
all 10795
* 1309 5
* 4467 1
s 10798
= 10797 10799
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
imp 379 10806
imp 375 10807
imp 10796 10808
imp 1659 10809
all 10810
all 10811
spec 400 112 1633
spec 10812 17 10813
spec 10789 17 10814
spec 10772 5 10815
mp 359 10816 1633
mp 371 10817 1633
spec 92 17 1633
mp 10760 10818 10819
mp 1330 10820 1633
* 8849 17
s 10822
= 8877 10823
imp 10824 89
all 10825
imp 10826 89
imp 1003 10827
all 10828
imp 10829 89
all 10830
imp 10831 89
* 7467 1
* 7498 17
s 10834
= 10833 10835
imp 10836 89
all 10837
imp 10838 89
imp 2299 10839
all 10840
imp 10841 89
all 10842
imp 10843 89
* 127 10823
+ 10845 17
* 8849 10846
s 10847
= 8877 10848
imp 10849 89
all 10850
imp 10851 89
imp 1003 10852
all 10853
* 17 8708
+ 10855 1
spec 10842 10856 1633
* 1309 1
= 10858 5
imp 10859 89
all 10860
imp 10861 89
s 8951
* 8557 10863
* 112 10863
+ 10865 5
* 7198 10866
s 10867
= 1 10848
* 8849 1
s 10870
* 127 10871
+ 10872 1
* 8849 10873
s 10874
* 8851 10871
= 10875 10876
* 7498 1
s 10878
* 5 10879
+ 10880 1
* 7498 10881
s 10882
* 7498 5
s 10884
* 10885 10879
= 10883 10886
all 10887
spec 411 7198 1633
spec 10888 112 10889
spec 10877 5 10890
refl 10868
law 10892
subst 10869 10868 10864 10891 10893
= 1 127
imp 10895 89
* 8851 10823
= 8877 10897
imp 10898 89
all 10899
imp 10900 89
* 7498 364
s 10902
= 10858 10903
imp 10904 89
all 10905
imp 10906 89
* 10903 5
= 10858 10908
imp 10909 89
all 10910
imp 10911 89
imp 10907 10912
= 8801 17
imp 10914 89
all 10915
imp 10916 89
= 8801 69
imp 10918 89
all 10919
imp 10920 89
imp 10917 10921
all 10922
* 193 512
s 10924
spec 249 10925 1633
spec 10923 8557 10926
spec 10913 10863 10927
= 10833 10903
imp 10929 89
all 10930
imp 10931 89
imp 1441 10932
spec 10933 1 1633
spec 209 127 8448
spec 252 1 1633
spec 251 127 10936
mp 1003 10937 1633
mp 6608 10935 10938
mp 10896 10939 1633
mp 730 10934 10940
mp 8881 10928 10941
mp 10901 1633 10942
intro 10943
* 7498 112
s 10945
* 10903 10946
= 10833 10947
imp 10948 89
all 10949
imp 10950 89
subst 2413 1 127 1633 2433
* 1060 690
s 10953
* 10954 1
= 10955 5
imp 10956 89
all 10957
imp 10958 89
* 10863 8557
= 1 10897
* 8851 1
* 1 8851
= 10962 10963
spec 66 8557 1633
spec 10964 10863 10965
refl 10864
law 10967
subst 10961 10864 10960 10966 10968
* 4437 1
= 10970 10823
imp 10971 89
all 10972
imp 10973 89
= 10955 10946
imp 10975 89
all 10976
imp 10977 89
* 10946 5
= 10955 10979
imp 10980 89
all 10981
imp 10982 89
imp 10978 10983
* 1394 1140
s 10985
* 10986 1
= 10987 17
imp 10988 89
all 10989
imp 10990 89
= 10987 69
imp 10992 89
all 10993
imp 10994 89
imp 10991 10995
all 10996
spec 249 4408 1633
spec 10997 10863 10998
spec 10984 8557 10999
* 4408 17
= 11001 10863
spec 10972 17 1633
mp 11002 11003 1633
intro 11004
mp 10974 11000 11005
subst 10959 10960 10864 10969 11006
subst 10951 127 1 10952 11007
mp 10901 1633 11008
intro 11009
mp 10896 10944 11010
intro 11011
dne 11012
subst 10862 10864 10868 10894 11013
intro 11014
gen 11015
mp 10854 10857 11016
intro 11017
mp 10844 1633 11018
intro 11019
gen 11020
mp 10753 1633 11021
intro 11022
dne 11023
mp 10832 1633 11024
intro 11025
gen 11026
mp 10756 10821 11027
intro 11028
dne 11029
mp 10749 1633 11030
intro 11031
gen 11032
mp 10681 10734 11033
intro 11034
dne 11035
intro 11036
intro 11037
gen 11038
mp 10696 10730 11039
mp 10684 10688 11040
intro 11041
intro 11042
gen 11043
gen 11044
mp 443 10677 11045
intro 11046
s 148
* 17 11048
+ 11049 5
* 112 11050
s 11051
= 11052 1
* 17 17
* 5 11054
* 1 11055
* 1 17
+ 11057 9750
+ 11056 11058
+ 51 11059
s 348
* 11061 11048
= 1 11062
= 11062 1
+ 51 9750
+ 51 11057
* 11065 11066
+ 51 9728
+ 51 1430
* 11068 11069
= 11070 1
+ 11056 9750
+ 11066 11072
* 5 9731
+ 11074 9728
+ 11069 11075
= 11076 1
+ 11057 11072
+ 51 11078
+ 1430 11075
+ 51 11080
= 11081 216
+ 11074 1
+ 1430 11083
+ 1430 1
+ 11074 11085
= 11084 11086
+ 3489 8
+ 3489 1
+ 5 11089
= 11088 11090
all 11091
spec 34 11057 1633
spec 11092 11056 11093
spec 11087 9750 11094
refl 11079
law 11096
subst 11082 11078 11059 11095 11097
+ 11069 1
+ 51 11085
= 11099 11100
spec 3007 11057 3008
spec 11101 11072 11102
subst 11077 11079 11060 11098 11103
* 51 11066
* 9750 11066
+ 11105 11106
* 51 11069
* 9728 11069
+ 11108 11109
= 11110 1
+ 11066 11106
+ 11069 11109
= 11113 11099
= 11109 1
+ 9750 11056
+ 9728 1
+ 1 9728
= 11117 11118
spec 15 9750 1633
spec 11119 11056 11120
* 9750 11057
+ 10045 11122
* 9728 51
* 9728 1430
+ 11124 11125
= 11126 1
+ 9750 11122
+ 9728 11125
= 11129 11117
= 11125 1
* 1 11054
* 5 11132
* 5 9730
* 17 11134
= 11135 1
* 64 11054
spec 10054 11054 10055
* 59 11054
* 69 9730
* 1 9730
= 11140 11141
= 70 11057
spec 66 5 1633
spec 11143 1 11144
refl 11139
law 11146
subst 11142 59 64 11145 11147
= 1 11140
* 148 1
* 112 59
= 11150 11151
all 11152
spec 86 5 1633
spec 11153 1 11154
spec 84 11054 11155
subst 11149 11139 11133 11156 11147
subst 11136 11139 11137 11148 11157
subst 11136 11137 11056 11138 11158
* 17 11057
* 5 11160
* 112 1430
* 17 11162
= 11163 70
= 11162 1
* 11057 17
* 1430 1
* 5 238
= 11167 11168
spec 85 17 9598
spec 11169 17 11170
* 70 17
* 148 112
= 11173 1266
= 238 1266
spec 66 17 1633
spec 11175 1 11176
refl 11172
law 11178
subst 11174 70 11057 11177 11179
= 1 11173
spec 9984 1 9985
spec 11152 17 11182
subst 11181 11172 11160 11183 11179
subst 11165 11172 11166 11180 11184
subst 11165 11166 11132 11171 11185
refl 11161
law 11187
subst 11164 11160 11132 11186 11188
* 17 238
= 10072 11190
spec 11153 17 11154
spec 11191 11057 11192
subst 11131 11161 11133 11189 11193
subst 11131 11133 11056 11159 11194
refl 11128
law 11196
subst 11130 11122 11056 11195 11197
+ 1 11125
= 11126 11199
spec 53 9750 1633
refl 11123
law 11202
subst 11200 10045 9750 11201 11203
subst 11127 11128 11116 11198 11204
* 9728 216
+ 11124 10072
= 11206 11207
* 9752 8
* 9752 5
+ 11210 9978
= 11209 11211
all 11212
spec 74 9750 1633
spec 11213 51 11214
spec 11208 11057 11215
subst 11115 11123 11116 11205 11216
subst 11115 11116 11072 11121 11217
refl 11112
law 11219
subst 11114 11106 11072 11218 11220
+ 1 11109
= 11110 11222
= 11108 1
* 51 51
* 51 11057
+ 11225 11226
* 51 1430
+ 11225 11228
= 11229 1
+ 51 11226
+ 51 11228
= 11232 216
spec 56 11057 1633
refl 11231
law 11235
subst 11233 11226 11057 11234 11236
+ 1 11228
= 11229 11238
spec 56 51 1633
refl 11227
law 11241
subst 11239 11225 51 11240 11242
subst 11230 11231 11066 11237 11243
* 51 216
+ 11225 55
= 11245 11246
spec 10552 51 10553
spec 11247 11057 11248
subst 11224 11227 11066 11244 11249
refl 11107
law 11251
subst 11223 11105 11066 11250 11252
subst 11111 11112 11073 11221 11253
* 11068 1
+ 55 10072
= 11255 11256
spec 9273 9750 9274
spec 11257 11066 11258
subst 11071 11107 11073 11254 11259
subst 11071 11073 11060 11104 11260
* 11065 402
* 11068 11048
= 11263 11255
= 11048 1
+ 11057 51
+ 1 1430
= 11085 11267
spec 15 11057 1633
spec 11268 51 11269
s 11057
+ 1430 51
= 1 11272
= 11272 1
+ 11057 0
s 11275
+ 1430 0
s 11277
= 11278 193
add0 11057
law 11280
refl 11276
law 11282
subst 11279 11275 11057 11281 11283
addS 11057 0
law 11285
subst 11274 11276 11271 11284 11286
refl 11266
law 11288
subst 11273 11266 11271 11287 11289
= 11048 193
refl 402
law 11292
subst 11291 70 11057 11177 11293
subst 11265 11271 11266 11290 11294
subst 11265 11266 11066 11270 11295
refl 11262
law 11297
subst 11264 402 11066 11296 11298
* 1 11048
= 11062 11300
= 11061 1
+ 9750 51
spec 11119 51 11120
s 9750
+ 9728 51
= 1 11306
= 11306 1
+ 9750 0
s 11309
+ 9728 0
s 11311
= 11312 193
add0 9750
law 11314
refl 11310
law 11316
subst 11313 11309 9750 11315 11317
addS 9750 0
law 11319
subst 11308 11310 11305 11318 11320
refl 11303
law 11322
subst 11307 11303 11305 11321 11323
= 11061 193
spec 11175 5 11176
refl 407
law 11327
subst 11325 69 9750 11326 11328
subst 11302 11305 11303 11324 11329
subst 11302 11303 11065 11304 11330
refl 408
law 11332
subst 11301 407 11065 11331 11333
subst 11064 11262 11067 11299 11334
subst 11064 11067 11060 11261 11335
subst 11063 408 11060 11336 11333
+ 11059 51
+ 1430 9728
+ 11074 11339
+ 11340 51
= 11341 1
+ 51 11058
+ 11056 11343
+ 11074 216
+ 51 11083
= 11345 11346
* 17 9755
+ 11348 8
+ 11348 1
+ 5 11350
= 11349 11351
all 11352
spec 34 11056 1633
spec 11353 51 11354
spec 11347 11058 11355
+ 11058 51
+ 11056 11357
+ 11339 51
+ 11074 11359
= 11360 11083
= 11359 1
+ 11057 11065
+ 1430 216
= 11364 11100
spec 11092 51 11093
spec 11365 9750 11366
+ 11057 11303
+ 1430 11306
= 11369 11085
refl 11368
law 11371
subst 11370 11303 11065 11304 11372
+ 11339 1
+ 1430 11117
= 11374 11375
+ 3489 5
+ 11377 1
= 11378 11088
all 11379
spec 23 11057 1633
spec 11380 9750 11381
spec 11376 51 11382
subst 11362 11368 11363 11373 11383
subst 11362 11363 11343 11367 11384
refl 11358
law 11386
subst 11361 11357 11343 11385 11387
+ 11340 1
+ 11074 11374
= 11389 11390
+ 11348 5
+ 11392 1
= 11393 11349
all 11394
spec 23 11056 1633
spec 11395 11058 11396
spec 11391 51 11397
subst 11342 11358 11344 11388 11398
subst 11342 11344 11060 11356 11399
s 11059
= 1 11341
+ 11059 0
s 11403
+ 11340 0
s 11405
= 11406 193
add0 11059
law 11408
refl 11404
law 11410
subst 11407 11403 11059 11409 11411
addS 11059 0
law 11413
subst 11342 11404 11401 11412 11414
refl 11338
law 11416
subst 11402 11338 11401 11415 11417
= 11052 193
= 11051 1
* 1 9750
+ 11421 5
+ 1 11422
* 17 11423
* 5 9728
+ 11425 17
+ 5 11426
* 112 11427
= 11428 1
* 17 11422
+ 70 11430
* 112 11426
+ 148 11432
= 11433 1
+ 11057 11430
+ 1430 11432
= 11436 11085
= 11432 1
* 17 11421
+ 11439 69
* 112 11425
+ 11441 348
= 11442 1
+ 11056 69
+ 11074 348
= 11445 11083
refl 11444
law 11447
subst 11446 69 9750 11326 11448
+ 1 348
= 11442 11450
= 11441 1
* 17 9750
* 1 11453
* 5 10440
= 11455 59
= 10440 1
* 9750 17
spec 11191 17 11192
* 69 17
= 10446 1266
refl 11460
law 11462
subst 11461 69 9750 11326 11463
= 1 10446
* 348 1
* 112 70
= 11466 11467
spec 9984 5 9985
spec 11468 17 11469
subst 11465 11460 11453 11470 11463
subst 11457 11460 11458 11464 11471
subst 11457 11458 11055 11459 11472
refl 11454
law 11474
subst 11456 11453 11055 11473 11475
* 11057 9750
spec 11169 9750 11170
* 70 9750
* 148 9728
= 11480 9729
refl 11479
law 11482
subst 11481 70 11057 11177 11483
= 1 11480
spec 11152 9750 11182
subst 11485 11479 11439 11486 11483
subst 11452 11479 11477 11484 11487
subst 11452 11477 11454 11478 11488
subst 11452 11454 11056 11476 11489
refl 11440
law 11491
subst 11451 11439 11056 11490 11492
subst 11443 11444 11072 11449 11493
+ 11425 1
* 112 11495
+ 11441 238
= 11496 11497
spec 9951 11421 9952
spec 11498 5 11499
subst 11438 11440 11072 11494 11500
refl 11435
law 11502
subst 11437 11430 11072 11501 11503
+ 1 11432
= 11433 11505
refl 11431
law 11507
subst 11506 70 11057 11177 11508
subst 11434 11435 11078 11504 11509
spec 9951 1 9952
spec 9132 11422 11511
subst 11429 11431 11078 11510 11512
subst 11429 11078 11059 11095 11513
= 11051 238
= 11050 1
+ 11422 1
+ 11426 5
= 11518 1
+ 11421 13
+ 11425 8
+ 5 11495
= 11521 11522
* 17 9752
+ 11524 8
+ 11524 1
+ 5 11526
= 11525 11527
all 11528
spec 34 11421 1633
spec 11529 1 11530
spec 11523 5 11531
+ 11421 8
+ 11425 18
= 11534 11495
refl 11533
law 11536
subst 11535 8 13 3103 11537
+ 11426 1
+ 11425 25
= 11539 11540
+ 11524 5
+ 11542 1
= 11543 11525
all 11544
spec 23 11421 1633
spec 11545 5 11546
spec 11541 1 11547
subst 11519 11533 11520 11538 11548
subst 11519 11520 11423 11532 11549
= 11050 13
= 11049 1
* 5 11066
* 17 11069
= 11554 1
+ 5 11421
spec 3101 11421 3102
* 5 11057
+ 2890 11558
* 17 1430
+ 9119 11560
= 11561 1
+ 5 11558
+ 17 11560
= 11564 25
= 11560 1
* 64 17
spec 10054 17 10055
* 59 17
* 69 112
= 11570 1266
refl 11569
law 11572
subst 11571 59 64 11145 11573
= 1 11570
spec 84 17 11155
subst 11575 11569 11558 11576 11573
subst 11566 11569 11567 11574 11577
subst 11566 11567 11421 11568 11578
refl 11563
law 11580
subst 11565 11558 11421 11579 11581
+ 1 11560
= 11561 11583
refl 11559
law 11585
subst 11584 2890 5 9142 11586
subst 11562 11563 11556 11582 11587
spec 9149 11057 9150
subst 11555 11559 11556 11588 11589
subst 11555 11556 11422 11557 11590
= 11049 70
refl 403
law 11593
subst 11592 402 11066 11296 11594
subst 11552 11553 11422 11591 11595
refl 404
law 11597
subst 11551 403 11422 11596 11598
subst 11516 11517 11423 11550 11599
refl 405
law 11601
subst 11515 404 11423 11600 11602
subst 11420 11424 11059 11514 11603
refl 406
law 11605
subst 11419 405 11059 11604 11606
subst 11053 11401 11338 11418 11607
subst 11053 11338 11060 11400 11608
subst 11053 11060 408 11337 11609
gen 11610
gen 11611
gen 11612
mp 412 11047 11613
intro 11614
* 3757 5
* 4408 1
s 11617
= 11616 11618
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
= 58 364
imp 11626 89
all 11627
spec 7195 193 1633
spec 220 1 1633
mp 220 11629 11630
= 113 127
imp 11632 89
all 11633
imp 11634 89
imp 635 186
imp 7046 11636
spec 5643 17 5644
spec 11637 112 11638
+ 193 5
= 11640 17
spec 421 5 1633
+ 6 17
= 11643 1
+ 51 13
+ 168 5
= 1 11646
= 11646 1
+ 1797 5
= 11649 1
+ 51 18
= 11651 216
refl 3005
law 11653
subst 11652 8 13 3103 11654
+ 1797 1
+ 51 25
= 11656 11657
spec 3007 5 3008
spec 11658 1 11659
subst 11650 3005 11645 11655 11660
= 11646 13
= 168 1
+ 5 51
spec 3101 51 3102
+ 17 51
= 1 11666
= 11666 1
+ 5 0
s 11669
+ 17 0
s 11671
= 11672 193
add0 5
law 11674
refl 11670
law 11676
subst 11673 11669 5 11675 11677
addS 5 0
law 11679
subst 11668 11670 6 11678 11680
refl 11664
law 11682
subst 11667 11664 6 11681 11683
subst 11663 11664 1593 11665 11684
refl 7
law 11686
subst 11662 6 1593 11685 11687
subst 11648 3004 11645 11661 11688
subst 11647 7 11645 11689 11687
+ 216 5
spec 3007 1 3008
spec 3006 5 11692
= 11643 42
= 6 1
spec 15 1 1633
spec 14 51 11696
= 1 11664
= 11664 1
s 2256
= 11670 193
add0 1
law 11702
refl 11700
law 11704
subst 11701 2256 1 11703 11705
addS 1 0
law 11707
subst 11699 11700 193 11706 11708
refl 2214
law 11710
subst 11698 2214 193 11709 11711
subst 11695 2214 216 11697 11712
refl 11640
law 11714
subst 11694 193 216 11713 11715
subst 11644 11691 11645 11693 11716
subst 11644 11645 7 11690 11717
subst 11644 7 17 1633 11718
mp 11641 11642 11719
intro 11720
mp 423 11639 11721
mp 11635 11722 1633
mp 756 11631 11723
* 7345 5
s 10970
= 11725 11726
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
* 3757 1
* 3756 3756
* 3756 11735
s 11736
= 11734 11737
imp 11738 89
all 11739
= 216 3756
imp 11741 89
all 11742
imp 11743 89
spec 346 380 1633
= 216 568
imp 11746 89
all 11747
imp 11748 89
imp 229 11749
imp 6286 11750
spec 236 168 1633
spec 11751 364 11752
mp 6282 11753 8686
mp 1484 11754 1633
mp 11744 11745 11755
* 563 690
s 11757
* 11758 5
s 10955
= 11759 11760
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
all 11765
imp 11766 89
* 561 17
* 561 7344
* 11768 11769
+ 11770 5
* 7345 11771
= 11772 11726
imp 11773 89
all 11774
imp 11775 89
* 283 3756
* 6373 11777
+ 11778 1
spec 11765 11779 1633
* 3757 11779
* 4408 11778
s 11782
= 11781 11783
spec 11774 11778 1633
= 11772 1
* 3757 11778
+ 11787 11734
* 7345 11770
+ 11789 11725
= 11790 1
+ 11787 11737
* 7344 7344
* 7344 11793
s 11794
+ 11789 11795
= 11796 1
* 513 11778
s 11798
+ 11787 11799
* 4321 11770
s 11801
+ 11789 11802
= 11803 1
+ 3757 513
* 11805 11778
s 11806
+ 7345 4321
* 11808 11770
s 11809
* 1 11770
s 11811
= 11810 11812
= 1 4437
= 4437 1
+ 283 168
* 11816 512
s 11817
+ 561 283
* 11819 519
s 11820
= 11821 1
+ 3756 513
s 11823
= 1 11808
+ 7345 1
+ 7344 1
s 11827
= 11826 11828
spec 11 3756 1633
spec 11829 513 11830
refl 11805
law 11832
subst 11825 11805 11824 11831 11833
= 11821 193
* 11819 1
+ 571 288
= 11836 11837
+ 563 5
* 11839 1
+ 7936 59
= 11840 11841
all 11842
spec 80 283 1633
spec 11843 168 11844
spec 11838 512 11845
refl 11818
law 11847
subst 11835 11817 11823 11846 11848
subst 11822 11824 11805 11834 11849
s 4713
= 4437 11851
+ 283 17
s 11853
= 1 11819
addS 283 17
law 11856
refl 11816
law 11858
subst 11855 11816 11854 11857 11859
= 563 193
+ 561 112
= 1 11862
refl 11853
law 11864
subst 11863 11853 127 1633 11865
refl 561
law 11867
subst 11861 127 11853 11866 11868
subst 9280 11854 11816 11860 11869
refl 4408
law 11871
subst 11852 561 11816 11870 11872
subst 11815 11818 11805 11850 11873
subst 11814 4408 11805 11874 11872
refl 11807
law 11876
subst 11813 11805 4408 11875 11877
+ 11787 11798
s 11879
+ 11789 11801
s 11881
= 11882 193
= 1 11809
* 11808 1
* 7345 1
* 4321 1
+ 11886 11887
= 11885 11888
+ 11758 5
* 11890 1
* 11758 1
+ 11892 59
= 11891 11893
all 11894
spec 80 3757 1633
spec 11895 513 11896
spec 11889 11778 11897
refl 11806
law 11899
subst 11884 11806 11879 11898 11900
refl 11880
law 11902
subst 11883 11879 11806 11901 11903
addS 11787 11798
law 11905
subst 11804 11880 11807 11904 11906
subst 11804 11807 11783 11878 11907
+ 11789 193
= 11796 11909
= 1 11801
= 11801 1
* 168 6373
* 512 11777
* 11913 11914
* 519 11769
* 1 11916
= 11917 11794
* 283 11768
= 1 11919
= 11919 1
* 283 6359
* 283 17
* 561 11923
= 11924 571
refl 11922
law 11926
subst 11925 6359 512 1633 11927
+ 11425 1430
+ 9750 11929
+ 5 11930
= 1 11924
= 11924 1
+ 5 9750
* 9893 11934
* 9252 9733
= 11936 1
+ 11934 11929
+ 9733 1
+ 17 11117
= 11939 11940
spec 9031 9750 9032
spec 11941 11929 11942
* 51 11934
* 112 11934
+ 11944 11945
* 51 9733
* 127 9733
+ 11947 11948
= 11949 1
+ 11934 11945
+ 9733 11948
= 11952 11939
= 11948 1
+ 1430 11425
+ 1 3489
= 11089 11956
spec 15 1430 1633
spec 11957 11425 11958
* 112 9750
+ 148 11960
* 127 9728
+ 146 11962
= 11963 1
+ 1430 11960
+ 3489 11962
= 11966 11089
= 11962 1
* 5 348
* 17 721
= 11970 70
refl 11969
law 11972
subst 11971 348 9728 10146 11973
* 1430 17
* 3489 1
* 17 9601
= 11976 11977
spec 11153 112 11154
spec 11978 17 11979
* 148 17
* 146 112
= 11982 1266
refl 11981
law 11984
subst 11983 148 1430 10481 11985
= 1 11982
* 146 1
* 127 70
= 11988 11989
spec 10456 5 10457
spec 11990 17 11991
subst 11987 11981 11960 11992 11985
subst 11968 11981 11975 11986 11993
subst 11968 11975 11969 11980 11994
subst 11968 11969 11425 11974 11995
refl 11965
law 11997
subst 11967 11960 11425 11996 11998
+ 1 11962
= 11963 12000
refl 11961
law 12002
subst 12001 148 1430 10481 12003
subst 11964 11965 11955 11999 12004
* 127 25
+ 146 9601
= 12006 12007
+ 2680 2682
= 2675 12009
all 12010
spec 74 112 1633
spec 12011 5 12012
spec 12008 9750 12013
subst 11954 11961 11955 12005 12014
subst 11954 11955 11929 11959 12015
refl 11951
law 12017
subst 11953 11945 11929 12016 12018
+ 1 11948
= 11949 12020
= 11947 1
* 51 9750
+ 798 12023
+ 3654 10527
= 12025 1
+ 5 12023
+ 17 10527
= 12028 25
spec 56 9750 1633
refl 12027
law 12031
subst 12029 12023 9750 12030 12032
+ 1 10527
= 12025 12034
refl 12024
law 12036
subst 12035 798 5 10541 12037
subst 12026 12027 11934 12033 12038
spec 10548 9750 10554
subst 12022 12024 11934 12039 12040
refl 11946
law 12042
subst 12021 11944 11934 12041 12043
subst 11950 11951 11938 12019 12044
spec 10648 11934 10649
subst 11937 11946 11938 12045 12046
subst 11937 11938 11931 11943 12047
* 9893 6359
* 9252 11923
= 12050 10646
= 11923 1
* 1797 5
* 9893 17
= 12054 1
+ 798 69
+ 3654 348
= 12057 1
+ 5 69
+ 17 348
= 12060 25
refl 12059
law 12062
subst 12061 69 9750 11326 12063
= 12057 11450
refl 12056
law 12066
subst 12065 798 5 10541 12067
subst 12058 12059 11934 12064 12068
= 10627 10630
spec 9273 17 9274
spec 12070 5 12071
subst 12055 12056 11934 12069 12072
= 11923 11057
= 283 1
spec 6873 51 6874
= 1 10100
= 10100 1
= 10105 193
add0 17
law 12080
refl 11672
law 12082
subst 12079 11671 17 12081 12083
addS 17 0
law 12085
subst 12078 11672 168 12084 12086
refl 11666
law 12088
subst 12077 11666 168 12087 12089
subst 12075 11666 1797 12076 12090
refl 6359
law 12092
subst 12074 168 1797 12091 12093
subst 12052 12053 11934 12073 12094
refl 12049
law 12096
subst 12051 6359 11934 12095 12097
* 1 11923
= 11924 12099
subst 12100 283 9893 10118 11927
subst 11933 12049 11935 12098 12101
subst 11933 11935 11931 12048 12102
subst 11932 11922 11931 12103 11927
+ 5 1430
* 1797 12105
+ 17 3489
* 9893 12107
= 12108 1
+ 9750 11425
+ 12105 12110
+ 9728 11524
+ 12107 12112
= 12113 1
+ 1430 12110
+ 5 12115
+ 3489 12112
+ 17 12117
= 12118 25
= 12117 1
+ 9750 11955
+ 3489 11524
+ 9728 12122
= 12123 11117
refl 12121
law 12125
subst 12124 11955 11929 11959 12126
+ 3489 11117
+ 9728 11089
= 12128 12129
+ 1363 8
+ 1363 1
+ 5 12132
= 12131 12133
all 12134
spec 34 1430 1633
spec 12135 9750 12136
spec 12130 11425 12137
subst 12120 12121 11930 12127 12138
refl 12116
law 12140
subst 12119 12115 11930 12139 12141
+ 12107 1
+ 17 11089
= 12143 12144
spec 9031 1430 9032
spec 12145 12110 12146
subst 12114 12116 11931 12142 12147
* 51 12105
* 17 12105
+ 12149 12150
* 51 12107
* 112 12107
+ 12152 12153
= 12154 1
+ 12105 12150
+ 12107 12153
= 12157 12143
= 12153 1
+ 69 11560
* 112 3489
+ 348 12161
= 12162 1
+ 9750 11560
+ 9728 12161
= 12165 11117
= 12161 1
* 9750 112
spec 11191 112 11192
* 348 127
= 12170 4620
refl 11570
law 12172
subst 12171 69 9750 11326 12173
= 1 12170
spec 11468 112 11469
subst 12175 11570 11560 12176 12173
subst 12167 11570 12168 12174 12177
subst 12167 12168 11425 12169 12178
refl 12164
law 12180
subst 12166 11560 11425 12179 12181
+ 1 12161
= 12162 12183
refl 12160
law 12185
subst 12184 69 9750 11326 12186
subst 12163 12164 12110 12182 12187
* 112 25
+ 348 238
= 12189 12190
spec 9951 5 9952
spec 12191 1430 12192
subst 12159 12160 12110 12188 12193
refl 12156
law 12195
subst 12158 12150 12110 12194 12196
+ 1 12153
= 12154 12198
= 12152 1
+ 798 11228
* 51 3489
+ 3654 12202
= 12203 1
+ 5 11228
+ 17 12202
= 12206 25
spec 56 1430 1633
refl 12205
law 12209
subst 12207 11228 1430 12208 12210
+ 1 12202
= 12203 12212
refl 12201
law 12214
subst 12213 798 5 10541 12215
subst 12204 12205 12105 12211 12216
spec 10548 1430 10554
subst 12200 12201 12105 12217 12218
refl 12151
law 12220
subst 12199 12149 12105 12219 12221
subst 12155 12156 12111 12197 12222
spec 12070 12105 12071
subst 12109 12151 12111 12223 12224
subst 12109 12111 11931 12148 12225
* 1797 6373
* 9893 11768
= 12228 10627
= 11768 1
* 9893 5
* 9252 17
= 12232 1
+ 798 148
+ 3654 146
= 12235 1
+ 5 148
+ 17 146
= 12238 25
refl 12237
law 12240
subst 12239 148 1430 10481 12241
+ 1 146
= 12235 12243
refl 12234
law 12245
subst 12244 798 5 10541 12246
subst 12236 12237 12105 12242 12247
spec 10648 5 10649
subst 12233 12234 12105 12248 12249
= 11768 11057
refl 6373
law 12252
subst 12251 283 9893 10118 12253
subst 12230 12231 12105 12250 12254
refl 12227
law 12256
subst 12229 6373 12105 12255 12257
* 1 11768
= 11919 12259
refl 11913
law 12261
subst 12260 168 1797 12091 12262
subst 11921 12227 12106 12258 12263
subst 11921 12106 11931 12226 12264
subst 11921 11931 11922 12104 12265
subst 11921 11922 3756 11928 12266
subst 11920 11913 3756 12267 12262
* 7344 1
= 12269 11794
= 1 11916
= 11916 1
* 512 283
* 12273 3756
* 519 561
* 12275 7344
* 1 7344
= 12276 12277
= 3092 4713
spec 66 512 1633
spec 12279 283 12280
refl 12274
law 12282
subst 12278 12273 3756 12281 12283
= 1 12276
* 12275 1
* 519 571
= 12286 12287
* 1714 1
* 690 59
= 12289 12290
all 12291
spec 86 512 1633
spec 12292 283 12293
spec 12288 3756 12294
subst 12285 12274 11914 12295 12283
subst 12272 12274 11735 12284 12296
refl 11914
law 12298
subst 12271 11914 11735 12297 12299
refl 11736
law 12301
subst 12270 11735 11914 12300 12302
subst 11918 3756 11913 12268 12303
* 11768 1
* 4321 12305
* 11919 3092
= 12306 12307
* 4367 59
* 690 1
* 568 12310
= 12309 12311
all 12312
* 4851 59
* 871 70
= 12314 12315
all 12316
all 12317
spec 354 168 1633
spec 12318 512 12319
spec 12313 6373 12320
spec 12308 11777 12321
subst 11912 11915 11736 12304 12322
refl 11798
law 12324
subst 11911 11798 11736 12323 12325
refl 11792
law 12327
subst 11910 11736 11798 12326 12328
subst 11797 11800 11783 11908 12329
+ 11789 1
= 11790 12331
refl 11788
law 12333
subst 12332 11734 11737 1633 12334
subst 11791 11792 11783 12330 12335
+ 11770 1
* 7345 12337
+ 11789 11886
= 12338 12339
* 11758 8
+ 11759 11892
= 12341 12342
all 12343
spec 74 3757 1633
spec 12344 11778 12345
spec 12340 1 12346
subst 11786 11788 11783 12336 12347
mp 11784 11785 12348
intro 12349
mp 11776 11780 12350
intro 12351
mp 11767 1633 12352
intro 12353
gen 12354
mp 11740 11756 12355
intro 12356
dne 12357
mp 11733 1633 12358
intro 12359
gen 12360
mp 11628 11724 12361
intro 12362
dne 12363
mp 11625 1633 12364
intro 12365
gen 12366
mp 378 1633 12367
intro 12368
dne 12369
intro 12370
intro 12371
intro 12372
intro 12373
gen 12374
gen 12375
gen 12376
gen 12377
mp 401 11615 12378
intro 12379
* 721 69
= 12381 1
* 112 83
* 112 69
* 127 12384
= 12385 1
* 112 10053
* 146 148
= 1 12388
spec 11990 70 11991
refl 350
law 12391
subst 12389 350 12387 12390 12392
= 12385 9601
= 12384 1
* 17 148
= 1 12396
= 12396 1
= 12396 70
refl 10053
law 12400
subst 12399 70 11057 11177 12401
subst 12398 11558 11421 11579 12402
subst 12397 10053 11421 12403 12401
* 17 64
= 11960 1
* 1 69
= 11969 59
refl 12407
law 12409
subst 12408 69 9750 11326 12410
* 11057 5
spec 11169 5 11170
* 70 5
= 11981 11057
refl 12414
law 12416
subst 12415 70 11057 11177 12417
= 1 11981
spec 11152 5 11182
subst 12419 12414 12405 12420 12417
subst 12406 12414 12412 12418 12421
subst 12406 12412 12407 12413 12422
subst 12406 12407 11421 12411 12423
= 12384 238
refl 83
law 12426
subst 12425 59 64 11145 12427
subst 12395 12405 11421 12424 12428
subst 12395 11421 10053 12404 12429
refl 12383
law 12431
subst 12394 83 10053 12430 12432
subst 12386 12387 350 12393 12433
spec 10455 59 10458
subst 12382 12383 350 12434 12435
gen 12436
gen 12437
gen 12438
gen 12439
mp 355 12380 12440
intro 12441
spec 337 1 1633
mp 229 12443 1633
* 17 11054
s 12445
= 6362 12446
imp 12447 89
all 12448
imp 12449 89
s 59
* 6 12451
= 12452 341
spec 12448 12451 1633
s 64
* 193 12455
* 1 1
* 1 12457
s 12458
= 12456 12459
subst 1783 5 193 1633 2247
* 6 5
s 12462
* 3997 12463
= 12464 1
+ 12457 12458
+ 12457 12466
+ 12457 12467
+ 1 12468
+ 1 12469
+ 1 12470
+ 51 12471
+ 51 12472
* 193 193
* 193 12474
s 12475
* 6 6
* 6 12477
s 12478
= 1 12479
= 12479 1
+ 12472 51
+ 339 340
+ 339 12483
+ 339 12484
+ 5 12485
+ 5 12486
+ 5 12487
+ 51 12488
+ 12489 51
= 12490 1
+ 12471 51
+ 51 12492
+ 12488 51
+ 51 12494
= 12495 216
= 12494 1
+ 51 12470
+ 1 12498
spec 10583 12470 10585
+ 12470 51
+ 1 12501
+ 12487 51
+ 5 12503
= 12504 8
= 12503 1
+ 51 12469
+ 1 12507
spec 10583 12469 10585
+ 12469 51
+ 1 12510
+ 12486 51
+ 5 12512
= 12513 8
= 12512 1
+ 51 12468
+ 1 12516
spec 10583 12468 10585
+ 12468 51
+ 1 12519
+ 12485 51
+ 5 12521
= 12522 8
= 12521 1
+ 51 12467
+ 12457 12525
+ 339 216
+ 339 1
+ 51 12528
= 12527 12529
+ 11054 8
+ 11054 1
+ 5 12532
= 12531 12533
all 12534
spec 34 12457 1633
spec 12535 51 12536
spec 12530 12467 12537
+ 12467 51
+ 12457 12539
+ 12484 51
+ 339 12541
= 12542 12528
= 12541 1
+ 51 12466
+ 12457 12545
spec 12530 12466 12537
+ 12466 51
+ 12457 12548
+ 12483 51
+ 339 12550
= 12551 12528
= 12550 1
+ 51 12458
+ 12457 12554
spec 12530 12458 12537
+ 12458 51
+ 12457 12557
+ 340 51
+ 339 12559
= 12560 12528
+ 340 1
+ 1 340
= 12562 12563
spec 15 12458 1633
spec 12564 51 12565
refl 12558
law 12567
subst 12561 12557 12554 12566 12568
+ 12483 1
+ 339 12562
= 12570 12571
+ 11054 5
+ 12573 1
= 12574 12531
all 12575
spec 23 12457 1633
spec 12576 12458 12577
spec 12572 51 12578
subst 12553 12558 12555 12569 12579
subst 12553 12555 12545 12556 12580
refl 12549
law 12582
subst 12552 12548 12545 12581 12583
+ 12484 1
+ 339 12570
= 12585 12586
spec 12576 12466 12577
spec 12587 51 12588
subst 12544 12549 12546 12584 12589
subst 12544 12546 12525 12547 12590
refl 12540
law 12592
subst 12543 12539 12525 12591 12593
+ 12485 1
+ 339 12585
= 12595 12596
spec 12576 12467 12577
spec 12597 51 12598
subst 12524 12540 12526 12594 12599
subst 12524 12526 12516 12538 12600
refl 12520
law 12602
subst 12523 12519 12516 12601 12603
+ 12486 1
+ 5 12595
= 12605 12606
spec 22 12468 9067
spec 12607 51 12608
subst 12515 12520 12517 12604 12609
subst 12515 12517 12507 12518 12610
refl 12511
law 12612
subst 12514 12510 12507 12611 12613
+ 12487 1
+ 5 12605
= 12615 12616
spec 22 12469 9067
spec 12617 51 12618
subst 12506 12511 12508 12614 12619
subst 12506 12508 12498 12509 12620
refl 12502
law 12622
subst 12505 12501 12498 12621 12623
+ 12488 1
+ 5 12615
= 12625 12626
spec 22 12470 9067
spec 12627 51 12628
subst 12497 12502 12499 12624 12629
subst 12497 12499 12472 12500 12630
refl 12493
law 12632
subst 12496 12492 12472 12631 12633
+ 12489 1
+ 51 12625
= 12635 12636
spec 3007 12471 3008
spec 12637 51 12638
subst 12491 12493 12473 12634 12639
s 12472
= 1 12490
+ 12472 0
s 12643
+ 12489 0
s 12645
= 12646 193
add0 12472
law 12648
refl 12644
law 12650
subst 12647 12643 12472 12649 12651
addS 12472 0
law 12653
subst 12491 12644 12641 12652 12654
refl 12482
law 12656
subst 12642 12482 12641 12655 12657
= 12479 193
= 12478 1
+ 1 12457
+ 1 12661
+ 51 12662
* 216 12663
+ 5 339
+ 5 12665
+ 51 12666
* 1593 12667
= 12668 1
+ 1 12467
+ 12663 12670
+ 5 12484
+ 12667 12672
= 12673 1
+ 12662 12670
+ 51 12675
+ 12666 12672
+ 51 12677
= 12678 216
= 12677 1
+ 12661 12670
+ 1 12681
+ 12665 12672
+ 5 12683
= 12684 8
= 12683 1
+ 12457 12670
+ 1 12687
+ 339 12672
+ 5 12689
= 12690 8
+ 339 8
+ 5 12528
= 12692 12693
spec 12535 1 12536
spec 12694 12467 12695
refl 12688
law 12697
subst 12691 12687 12469 12696 12698
+ 12665 1
= 12700 12693
spec 22 12457 9067
spec 12701 12670 12702
subst 12686 12688 12470 12699 12703
refl 12682
law 12705
subst 12685 12681 12470 12704 12706
+ 12666 1
+ 5 12700
= 12708 12709
spec 22 12661 9067
spec 12710 12670 12711
subst 12680 12682 12471 12707 12712
refl 12676
law 12714
subst 12679 12675 12471 12713 12715
+ 12667 1
+ 51 12708
= 12717 12718
spec 3007 12662 3008
spec 12719 12670 12720
subst 12674 12676 12472 12716 12721
* 51 12663
* 1 12663
+ 12723 12724
* 51 12667
* 5 12667
+ 12726 12727
= 12728 1
+ 12663 12724
+ 12667 12727
= 12731 12717
= 12727 1
* 1 12662
+ 52 12734
* 5 12666
+ 2890 12736
= 12737 1
+ 1 12734
+ 5 12736
= 12740 8
= 12736 1
* 1 12661
+ 12457 12743
* 5 12665
+ 339 12745
= 12746 12528
* 5 8
+ 339 59
= 12748 12749
spec 73 1 2901
spec 12750 12457 12751
refl 12744
law 12753
subst 12747 12743 12466 12752 12754
spec 12750 12661 12751
subst 12742 12744 12467 12755 12756
refl 12739
law 12758
subst 12741 12734 12467 12757 12759
+ 1 12736
= 12737 12761
refl 12735
law 12763
subst 12762 52 1 2894 12764
subst 12738 12739 12670 12760 12765
spec 2900 12662 2902
subst 12733 12735 12670 12766 12767
refl 12730
law 12769
subst 12732 12724 12670 12768 12770
+ 1 12727
= 12728 12772
= 12726 1
* 51 12662
+ 11225 12775
* 51 12666
+ 11225 12777
= 12778 1
+ 51 12775
+ 51 12777
= 12781 216
= 12777 1
* 51 12661
+ 55 12784
* 51 12665
+ 798 12786
= 12787 1
+ 1 12784
+ 5 12786
= 12790 8
= 12786 1
* 51 12457
+ 55 12793
* 51 339
+ 798 12795
= 12796 1
+ 1 12793
+ 5 12795
= 12799 8
spec 56 12457 1633
refl 12798
law 12802
subst 12800 12793 12457 12801 12803
+ 1 12795
= 12796 12805
refl 12794
law 12807
subst 12806 55 1 9659 12808
subst 12797 12798 12661 12804 12809
spec 10552 1 10553
spec 10551 12457 12811
subst 12792 12794 12661 12810 12812
refl 12789
law 12814
subst 12791 12784 12661 12813 12815
+ 1 12786
= 12787 12817
refl 12785
law 12819
subst 12818 55 1 9659 12820
subst 12788 12789 12662 12816 12821
spec 10551 12661 12811
subst 12783 12785 12662 12822 12823
refl 12780
law 12825
subst 12782 12775 12662 12824 12826
+ 1 12777
= 12778 12828
refl 12776
law 12830
subst 12829 11225 51 11240 12831
subst 12779 12780 12663 12827 12832
spec 11247 12662 11248
subst 12774 12776 12663 12833 12834
refl 12725
law 12836
subst 12773 12723 12663 12835 12837
subst 12729 12730 12671 12771 12838
spec 9273 1 9274
spec 9272 12663 12840
subst 12669 12725 12671 12839 12841
subst 12669 12671 12472 12722 12842
* 216 12474
* 1593 12477
= 12845 9270
= 12477 1
* 216 216
* 1593 1593
= 12849 1
+ 216 12661
spec 3006 12661 11692
* 1 216
+ 11245 12853
* 51 1593
* 5 1593
+ 12855 12856
= 12857 1
+ 216 12853
+ 1593 12856
= 12860 3004
= 12856 1
+ 52 12457
+ 2890 339
+ 1 339
= 12864 12865
refl 12863
law 12867
subst 12866 52 1 2894 12868
spec 2900 1 2902
subst 12862 12863 12661 12869 12870
refl 12859
law 12872
subst 12861 12853 12661 12871 12873
+ 1 12856
= 12857 12875
= 12855 1
+ 11225 798
= 12878 1
+ 51 55
+ 51 798
= 12881 216
refl 12880
law 12883
subst 12882 55 1 9659 12884
+ 1 798
= 12878 12886
refl 11246
law 12888
subst 12887 11225 51 11240 12889
subst 12879 12880 216 12885 12890
spec 11247 1 11248
subst 12877 11246 216 12891 12892
refl 12854
law 12894
subst 12876 11245 216 12893 12895
subst 12858 12859 12851 12874 12896
spec 9272 216 12840
subst 12850 12854 12851 12897 12898
subst 12850 12851 12663 12852 12899
* 216 193
* 1593 6
= 12902 9270
refl 12901
law 12904
subst 12903 193 216 11713 12905
* 1 6
= 12477 12907
refl 12474
law 12909
subst 12908 193 216 11713 12910
subst 12847 12901 12848 12906 12911
subst 12847 12848 12663 12900 12912
refl 12844
law 12914
subst 12846 12474 12663 12913 12915
* 1 12477
= 12478 12917
refl 12475
law 12919
subst 12918 193 216 11713 12920
subst 12660 12844 12664 12916 12921
subst 12660 12664 12472 12843 12922
refl 12476
law 12924
subst 12659 12475 12472 12923 12925
subst 12481 12641 12482 12658 12926
subst 12481 12482 12473 12640 12927
subst 12480 12476 12473 12928 12925
+ 51 216
+ 51 12661
* 12930 12931
+ 51 1593
+ 51 12665
* 12933 12934
= 12935 1
+ 1 12670
+ 51 12937
+ 12931 12938
+ 5 12672
+ 51 12940
+ 12934 12941
= 12942 1
+ 12661 12938
+ 51 12944
+ 12665 12941
+ 51 12946
= 12947 216
= 12946 1
+ 12457 12938
+ 1 12950
+ 339 12941
+ 5 12952
= 12953 8
= 12952 1
+ 12457 12937
+ 51 12956
+ 339 12940
+ 51 12958
= 12959 216
= 12958 1
spec 12694 12670 12695
subst 12961 12688 12470 12699 12962
refl 12957
law 12964
subst 12960 12956 12470 12963 12965
spec 12530 12937 12537
subst 12955 12957 12498 12966 12967
refl 12951
law 12969
subst 12954 12950 12498 12968 12970
spec 12701 12938 12702
subst 12949 12951 12499 12971 12972
subst 12949 12499 12472 12500 12973
refl 12945
law 12975
subst 12948 12944 12472 12974 12976
+ 12934 1
+ 51 12700
= 12978 12979
spec 3007 12661 3008
spec 12980 12938 12981
subst 12943 12945 12473 12977 12982
* 51 12931
* 216 12931
+ 12984 12985
* 51 12934
* 1593 12934
+ 12987 12988
= 12989 1
+ 12931 12985
+ 12934 12988
= 12992 12978
= 12988 1
+ 1 12466
+ 12931 12995
+ 5 12483
+ 12934 12997
= 12998 1
+ 12661 12995
+ 51 13000
+ 12665 12997
+ 51 13002
= 13003 216
= 13002 1
+ 12457 12995
+ 1 13006
+ 339 12997
+ 5 13008
= 13009 8
spec 12694 12466 12695
refl 13007
law 13012
subst 13010 13006 12670 13011 13013
spec 12701 12995 12702
subst 13005 13007 12937 13014 13015
refl 13001
law 13017
subst 13004 13000 12937 13016 13018
spec 12980 12995 12981
subst 12999 13001 12938 13019 13020
* 1 12931
+ 12984 13022
* 5 12934
+ 12987 13024
= 13025 1
+ 12931 13022
+ 12934 13024
= 13028 12978
= 13024 1
+ 52 12743
+ 2890 12745
= 13032 1
+ 1 12743
+ 5 12745
= 13035 8
refl 13034
law 13037
subst 13036 12743 12466 12752 13038
+ 1 12745
= 13032 13040
refl 13031
law 13042
subst 13041 52 1 2894 13043
subst 13033 13034 12995 13039 13044
spec 2900 12661 2902
subst 13030 13031 12995 13045 13046
refl 13027
law 13048
subst 13029 13022 12995 13047 13049
+ 1 13024
= 13025 13051
= 12987 1
+ 11225 12784
+ 11225 12786
= 13055 1
+ 51 12784
+ 51 12786
= 13058 216
refl 13057
law 13060
subst 13059 12784 12661 12813 13061
= 13055 12817
refl 13054
law 13064
subst 13063 11225 51 11240 13065
subst 13056 13057 12931 13062 13066
spec 11247 12661 11248
subst 13053 13054 12931 13067 13068
refl 13023
law 13070
subst 13052 12984 12931 13069 13071
subst 13026 13027 12996 13050 13072
spec 9272 12931 12840
subst 12994 13023 12996 13073 13074
subst 12994 12996 12938 13021 13075
refl 12991
law 13077
subst 12993 12985 12938 13076 13078
+ 1 12988
= 12989 13080
refl 12986
law 13082
subst 13081 12984 12931 13069 13083
subst 12990 12991 12939 13079 13084
* 12933 1
+ 55 9270
= 13086 13087
spec 9273 216 9274
spec 13088 12931 13089
subst 12936 12986 12939 13085 13090
subst 12936 12939 12473 12983 13091
* 193 1
s 13093
* 12930 13094
* 12933 12463
= 13096 13086
= 12463 1
+ 12661 51
+ 12665 51
= 13100 1
+ 51 12457
+ 1 13102
spec 10583 12457 10585
+ 12457 51
+ 1 13105
+ 339 51
+ 5 13107
= 13108 8
= 12528 12865
spec 15 12457 1633
spec 13110 51 13111
refl 13106
law 13113
subst 13109 13105 13102 13112 13114
spec 12701 51 12702
subst 13101 13106 13103 13115 13116
subst 13101 13103 12931 13104 13117
s 12661
= 1 13100
+ 12661 0
s 13121
+ 12665 0
s 13123
= 13124 193
add0 12661
law 13126
refl 13122
law 13128
subst 13125 13121 12661 13127 13129
addS 12661 0
law 13131
subst 13101 13122 13119 13130 13132
refl 13099
law 13134
subst 13120 13099 13119 13133 13135
= 12463 193
= 12462 1
* 216 1
* 1593 5
= 13140 1
+ 55 12457
+ 798 339
= 13143 12865
refl 13142
law 13145
subst 13144 55 1 9659 13146
spec 9272 1 12840
subst 13141 13142 12661 13147 13148
= 12462 64
refl 13093
law 13151
subst 13150 193 216 11713 13152
subst 13138 13139 12661 13149 13153
refl 13094
law 13155
subst 13137 13093 12661 13154 13156
subst 13098 13119 13099 13136 13157
subst 13098 13099 12931 13118 13158
refl 13095
law 13160
subst 13097 13094 12931 13159 13161
* 1 12463
= 12464 13163
s 193
= 3997 1
+ 216 51
+ 1593 51
= 13168 1
+ 51 2214
+ 51 11664
= 13171 216
refl 13170
law 13173
subst 13172 2214 216 11697 13174
spec 3006 51 11692
subst 13169 13170 12930 13175 13176
s 216
= 1 13168
+ 216 0
s 13180
+ 1593 0
s 13182
= 13183 193
add0 216
law 13185
refl 13181
law 13187
subst 13184 13180 216 13186 13188
addS 216 0
law 13190
subst 13169 13181 13178 13189 13191
refl 13167
law 13193
subst 13179 13167 13178 13192 13194
= 3997 193
refl 13165
law 13197
subst 13196 193 216 11713 13198
subst 13166 13178 13167 13195 13199
subst 13166 13167 12930 13177 13200
* 13165 13094
refl 13202
law 13203
subst 13164 13165 12930 13201 13204
subst 12465 13095 12932 13162 13205
subst 12465 12932 12473 13092 13206
subst 12465 12473 12476 12929 13207
subst 12460 193 5 12461 13208
mp 12453 12454 13209
intro 13210
mp 12450 1633 13211
intro 13212
gen 13213
mp 196 12444 13214
intro 13215
dne 13216
intro 13217
gen 13218
mp 347 12442 13219
intro 13220
spec 198 1 1633
spec 5981 1 5982
mp 229 13223 1633
subst 2413 1 0 1633 2433
mp 5979 13224 13225
intro 13226
mp 192 13222 13227
intro 13228
gen 13229
mp 338 13221 13230
intro 13231
imp 316 89
all 13233
= 7738 17
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
imp 616 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
* 193 5
spec 300 13245 1633
spec 13244 17 13246
imp 624 89
all 13248
imp 13249 89
spec 13248 1 1633
imp 7745 624
* 381 1
+ 13253 5
= 13254 512
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
imp 3454 13259
imp 13260 89
imp 13261 3463
all 13262
= 309 519
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
imp 307 13268
imp 13269 89
= 519 318
imp 13271 89
all 13272
imp 13273 89
imp 13274 89
imp 307 13275
imp 13276 89
imp 13270 13277
all 13278
all 13279
spec 329 112 1633
spec 13280 17 13281
spec 13263 5 13282
spec 13252 1 13283
mp 316 13284 1633
mp 325 13251 13285
intro 13286
mp 13250 1633 13287
intro 13288
gen 13289
mp 13234 13247 13290
intro 13291
dne 13292
gen 13293
gen 13294
gen 13295
mp 336 13232 13296
intro 13297
mp 315 1633 7884
intro 13299
dne 13300
mp 307 1633 13301
mp 313 1633 1633
intro 13303
intro 13304
mp 315 1633 13305
intro 13306
dne 13307
spec 464 1 1633
= 1 7897
subst 13310 309 127 1633 7905
subst 5674 309 318 7906 13311
mp 319 13309 13312
intro 13313
mp 466 1633 13314
intro 13315
gen 13316
mp 312 13308 13317
intro 13318
dne 13319
mp 322 13302 13320
intro 13321
intro 13322
gen 13323
gen 13324
gen 13325
gen 13326
mp 330 13298 13327
intro 13328
= 289 168
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
imp 287 13334
imp 13335 89
imp 13336 89
all 13337
imp 13338 89
imp 299 13339
all 13340
= 7 168
imp 13342 89
all 13343
imp 13344 89
+ 6362 5
= 13346 0
imp 13347 89
all 13348
imp 13349 89
imp 13350 89
imp 13345 13351
imp 13352 89
imp 13353 89
all 13354
imp 13355 89
ind 299
+ 58 0
= 13358 0
imp 13359 89
all 13360
imp 13361 89
imp 13362 89
imp 220 13363
imp 13364 89
spec 13354 0 1633
mp 220 1633 11630
* 193 0
+ 13368 0
= 13369 0
spec 13360 0 1633
* 6 0
+ 13372 0
= 13373 1
mul0 193
law 13375
add0 13368
law 13377
subst 13374 13368 0 13376 13378
mp 13370 13371 13379
intro 13380
mp 13362 13367 13381
intro 13382
mp 13365 13366 13383
intro 13384
mp 13356 13357 13385
+ 571 5
= 13387 283
imp 13388 89
all 13389
imp 13390 89
imp 13391 89
imp 10738 13392
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
mp 293 1633 1633
intro 13398
intro 13399
mp 295 1633 13400
intro 13401
dne 13402
+ 7936 5
= 13404 561
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
imp 1003 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
= 6 283
imp 13415 89
= 3694 561
imp 13417 89
all 13418
imp 13419 89
+ 571 168
= 13421 283
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
imp 13420 13426
imp 13427 89
spec 13412 6 1633
imp 11663 89
= 3699 5
imp 13431 89
all 13432
imp 13433 89
imp 13430 13434
imp 3742 13435
spec 210 6 1633
spec 13436 283 13437
mp 7067 13438 1633
mp 13416 13439 1633
mp 13420 1633 13440
+ 288 6
= 13442 168
spec 13423 1 1633
+ 568 168
= 13445 1
s 289
s 7927
= 13448 193
refl 13447
law 13450
subst 13449 289 17 1633 13451
addS 288 5
law 13453
subst 13446 13447 168 13452 13454
mp 13443 13444 13455
intro 13456
mp 13425 13441 13457
intro 13458
mp 13428 13429 13459
intro 13460
mp 13414 1633 13461
intro 13462
+ 571 0
= 13464 283
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
imp 6286 13469
imp 13470 89
spec 13412 0 1633
spec 220 112 1633
mp 6286 1633 13473
* 283 193
+ 13475 0
= 13476 168
spec 13466 193 1633
+ 8351 0
= 13479 1
+ 288 283
= 8196 1
+ 64 1
+ 64 168
= 13483 13484
= 1 561
= 1 168
refl 6
law 13488
subst 13487 6 283 1633 13489
refl 283
law 13491
subst 13486 283 6 13490 13492
+ 58 6
refl 13494
law 13495
subst 13485 6 283 13493 13496
subst 13482 13442 168 13455 13497
mulS 283 1
law 13499
add0 13475
law 13501
subst 13480 13475 13481 13500 13502
subst 13480 13481 168 13498 13503
mp 13477 13478 13504
intro 13505
mp 13468 13474 13506
intro 13507
mp 13471 13472 13508
intro 13509
mp 13414 1633 13510
intro 13511
mp 13416 13463 13512
intro 13513
dne 13514
mp 13414 1633 13515
intro 13516
gen 13517
mp 292 13403 13518
intro 13519
dne 13520
intro 13521
mp 295 1633 8086
intro 13523
dne 13524
mp 287 13522 13525
mp 13397 1633 13526
intro 13527
gen 13528
mp 298 1633 13529
intro 13530
dne 13531
intro 13532
gen 13533
mp 13341 13386 13534
gen 13535
mp 301 13329 13536
intro 13537
= 8 283
imp 13539 89
all 13540
imp 13541 89
imp 13542 268
imp 229 13543
all 13544
imp 13545 272
imp 13546 89
imp 13547 89
imp 229 13548
imp 13549 89
imp 13550 89
all 13551
imp 13552 89
imp 280 13553
all 13554
= 8 0
imp 13556 89
all 13557
imp 13558 89
imp 13559 268
imp 229 13560
all 13561
imp 13562 200
imp 13563 89
imp 13564 89
imp 229 13565
imp 13566 89
imp 13567 89
all 13568
imp 13569 89
ind 280
= 59 168
imp 13572 89
all 13573
imp 13574 89
imp 13559 13575
imp 229 13576
all 13577
imp 102 89
imp 13578 13579
imp 13580 89
imp 13581 89
imp 220 13582
imp 13583 89
spec 13568 193 1633
= 216 0
imp 13586 89
all 13587
imp 13588 89
spec 181 0 1633
spec 5992 1 5993
spec 5991 0 13591
mp 229 13592 1633
mp 13559 13593 1633
mp 13589 13590 13594
intro 13595
dne 13596
intro 13597
intro 13598
gen 13599
mp 13578 1633 13600
mp 102 13601 7720
intro 13602
mp 13581 13367 13603
intro 13604
mp 13584 13585 13605
intro 13606
mp 13570 13571 13607
= 8 561
imp 13609 89
all 13610
imp 13611 89
imp 13612 268
imp 229 13613
all 13614
imp 635 89
imp 13615 13616
imp 13617 89
imp 13618 89
imp 229 13619
imp 13620 89
imp 13621 89
all 13622
imp 13623 89
* 5 168
= 216 13625
imp 13626 89
all 13627
imp 13628 89
* 17 283
= 59 13630
imp 13631 89
all 13632
imp 13633 89
imp 13542 13634
imp 229 13635
all 13636
= 113 13625
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
imp 13637 13642
imp 13643 89
imp 13644 89
imp 13629 13645
imp 13646 89
spec 13622 12907 1633
spec 236 1 1633
spec 235 6 13649
mp 229 13650 1633
spec 220 5 1633
mp 5987 13651 13652
mp 13629 1633 13653
imp 13487 89
= 70 112
imp 13656 89
all 13657
imp 13658 89
= 70 148
imp 13660 89
all 13661
imp 13662 89
imp 13659 13663
spec 249 1 1633
spec 248 5 13665
spec 13664 168 13666
imp 363 416
imp 229 13668
spec 13669 1 1633
mp 229 13670 1633
spec 251 17 10936
spec 209 168 8448
mp 13542 13673 1633
mp 13655 13674 1633
mp 287 13672 13675
mp 264 13671 13676
mp 268 13667 13677
mp 13634 1633 13678
intro 13679
= 64 13625
spec 13632 5 1633
= 11057 13630
subst 2413 1 168 1633 2433
* 1 283
= 288 13685
spec 66 168 1633
spec 13686 5 13687
subst 13683 168 1 13684 13688
mp 13681 13682 13689
intro 13690
mp 13634 1633 13691
intro 13692
mp 13655 13680 13693
intro 13694
dne 13695
intro 13696
intro 13697
gen 13698
mp 13637 1633 13699
= 8 13625
imp 13701 89
all 13702
imp 13703 89
spec 6866 1 6867
spec 8604 12907 13705
mp 121 13706 1633
spec 259 1 1633
spec 258 6 13708
mp 5987 13709 13652
mp 13704 13707 13710
mp 13641 13700 13711
intro 13712
mp 13644 13654 13713
intro 13714
mp 13647 13648 13715
intro 13716
intro 13717
mp 121 1633 1633
intro 13719
intro 13720
mp 273 1633 13721
intro 13722
dne 13723
mp 121 13718 13724
intro 13725
mp 271 1633 1633
intro 13727
intro 13728
mp 273 1633 13729
intro 13730
dne 13731
mp 271 13726 13732
intro 13733
mp 274 1633 1633
intro 13735
intro 13736
mp 276 1633 13737
intro 13738
dne 13739
mp 274 13734 13740
intro 13741
mp 276 1633 7024
intro 13743
dne 13744
mp 229 13742 13745
intro 13746
mp 277 13747 1633
mp 13624 1633 13748
intro 13749
gen 13750
mp 279 1633 13751
intro 13752
dne 13753
intro 13754
gen 13755
mp 13555 13608 13756
gen 13757
mp 282 13538 13758
intro 13759
+ 9119 1
= 13761 69
imp 13762 89
all 13763
imp 13764 89
= 25 9119
imp 13766 89
all 13767
imp 13768 89
= 113 9938
imp 13770 89
all 13771
imp 13772 89
+ 9938 1
= 13774 5
imp 13775 89
all 13776
imp 13777 89
imp 13778 121
imp 13773 13779
spec 8605 2890 8606
spec 13780 59 13781
= 5 2890
spec 8455 2890 8456
= 1 9119
refl 2890
law 13786
subst 13785 2890 5 9142 13787
mp 13783 13784 13788
mp 13769 13782 13789
= 13774 148
imp 13791 89
all 13792
imp 13793 89
imp 229 13794
imp 10760 13795
= 147 731
imp 13797 89
all 13798
imp 13799 89
imp 108 13800
imp 8655 13801
all 13802
* 364 17
+ 13804 1
= 13805 148
imp 13806 89
all 13807
imp 13808 89
imp 108 13809
imp 6330 13810
all 13811
all 13812
spec 157 5 1633
spec 13813 5 13814
spec 13803 51 13815
spec 13796 1 13816
mp 7059 13817 7061
mp 229 13818 1633
mp 13765 13790 13819
intro 13820
gen 13821
gen 13822
mp 260 13760 13823
intro 13824
+ 11666 1
= 13826 11664
imp 13827 89
all 13828
imp 13829 89
= 9817 18
imp 13831 89
all 13832
imp 13833 89
imp 13834 8602
all 13835
spec 166 5 1633
spec 13836 1 13837
spec 164 51 13838
= 169 11664
imp 13840 89
all 13841
imp 13842 89
= 13826 168
imp 13844 89
all 13845
imp 13846 89
+ 10100 1
= 13848 283
imp 13849 89
all 13850
imp 13851 89
= 13848 5
imp 13853 89
all 13854
imp 13855 89
imp 3742 13856
imp 13852 13857
+ 9281 1
= 13859 17
imp 13860 89
all 13861
imp 13862 89
= 13859 5
imp 13864 89
all 13865
imp 13866 89
imp 108 13867
imp 13863 13868
all 13869
spec 125 11664 1633
spec 13870 6 13871
spec 13858 2214 13872
= 11664 6
imp 11668 13856
spec 110 11664 1633
spec 13875 6 13876
subst 13487 6 1593 11685 13489
subst 11668 1593 6 13878 11665
mp 13874 13877 13879
mp 13847 13873 13880
= 7 11664
imp 13882 89
all 13883
imp 13884 89
imp 186 3742
imp 6346 13886
spec 5035 193 5036
spec 13887 2214 13888
mp 173 13889 1633
= 193 2214
imp 11695 186
spec 110 193 1633
spec 13892 2214 13893
subst 11698 2214 216 11697 11711
subst 11695 216 2214 13895 11713
mp 13891 13894 13896
mp 13885 13890 13897
mp 13843 13881 13898
mp 13830 13839 13899
intro 13900
gen 13901
gen 13902
mp 253 13825 13903
intro 13904
= 9601 348
imp 13906 89
all 13907
imp 13908 89
* 112 64
= 13910 69
spec 13907 64 1633
* 127 9750
= 13913 1
* 238 5
* 731 17
= 13916 11057
refl 13915
law 13918
subst 13917 238 17 1633 13919
= 1 13916
spec 10456 1 10457
spec 9983 5 13922
subst 13921 13915 13910 13923 13919
subst 13914 13915 69 13920 13924
mp 13911 13912 13925
intro 13926
mp 13909 1633 13927
intro 13928
gen 13929
mp 241 1633 13930
intro 13931
dne 13932
intro 13933
gen 13934
gen 13935
gen 13936
mp 250 13905 13937
intro 13938
+ 11225 1
= 13940 69
imp 13941 89
all 13942
imp 13943 89
= 216 11225
imp 13945 89
all 13946
imp 13947 89
= 13940 5
imp 13949 89
all 13950
imp 13951 89
imp 13952 229
imp 13948 13953
spec 5992 11225 5993
spec 13954 59 13955
= 51 11225
= 51 1
imp 13958 229
spec 110 51 1633
spec 13959 11225 13960
= 1 11225
refl 11225
law 13963
subst 13962 11225 51 11240 13964
mp 13957 13961 13965
mp 13948 13956 13966
= 13940 148
imp 13968 89
all 13969
imp 13970 89
imp 229 13971
imp 493 13972
= 8666 731
imp 13974 89
all 13975
imp 13976 89
imp 108 13977
imp 359 13978
all 13979
spec 8681 5 8682
spec 13980 51 13981
spec 13973 1 13982
mp 225 13983 1633
mp 229 13984 1633
mp 13944 13967 13985
intro 13986
intro 13987
gen 13988
gen 13989
mp 237 13939 13990
intro 13991
gen 6000
mp 221 13992 13993
intro 13994
spec 5035 1 5036
spec 5642 5 13996
spec 3978 1 3979
mp 108 13998 1633
mp 187 13999 1633
mp 186 13997 14000
mp 204 14001 1633
mp 7104 7105 14002
intro 14003
dne 14004
intro 14005
intro 14006
gen 14007
gen 14008
mp 215 13995 14009
intro 14010
mp 192 13222 1633
= 562 112
imp 14013 89
all 14014
imp 14015 89
spec 14014 1 1633
+ 561 5
= 14018 1
= 1 133
refl 135
law 14021
subst 14020 135 17 1633 14022
subst 2694 17 135 14023 2870
= 14018 128
+ 51 1790
+ 112 193
+ 127 6
= 1 14028
= 14028 1
+ 112 216
+ 127 1593
= 14032 1
+ 51 113
+ 51 6679
= 14035 216
spec 9501 1 9502
refl 14034
law 14038
subst 14036 113 1790 14037 14039
+ 127 216
+ 51 128
= 14041 14042
spec 9513 51 9514
spec 14043 1 14044
subst 14033 14034 14026 14040 14045
= 14028 128
refl 14027
law 14048
subst 14047 193 216 11713 14049
subst 14030 14031 14026 14046 14050
subst 14029 14027 14026 14051 14049
+ 9893 1
+ 9252 5
= 14054 1
+ 9252 1
= 14056 14042
spec 3007 112 3008
spec 14057 1 14058
subst 14055 14034 14026 14040 14059
= 14018 13
refl 665
law 14062
subst 14061 283 9893 10118 14063
subst 14019 14053 14026 14060 14064
subst 14019 14026 14027 14052 14065
subst 14025 193 5 12461 14066
subst 14019 135 17 14024 14067
mp 5637 14017 14068
intro 14069
mp 14016 1633 14070
intro 14071
gen 14072
mp 196 14012 14073
intro 14074
dne 14075
mp 5640 1633 14076
intro 14077
= 112 113
= 1 10104
refl 11671
law 14081
subst 14080 11671 17 12081 14082
subst 14079 0 1 13225 14083
subst 1619 25 5 1633 14084
mp 37 1633 14085
intro 14086
dne 14087
mp 5640 1633 14088
intro 14089
mp 192 14078 14090
intro 14091
dne 14092
mp 5640 1633 14093
intro 14094
gen 14095
mp 107 1633 14096
intro 14097
dne 14098
intro 14099
intro 14100
gen 14101
gen 14102
mp 211 14011 14103
intro 14104
imp 186 89
= 8 168
imp 14107 89
all 14108
imp 14109 89
imp 14106 14110
all 14111
imp 206 14112
all 14113
imp 97 89
imp 14115 13559
all 14116
ind 206
mp 97 1633 5999
intro 14119
dne 14120
intro 14121
gen 14122
mp 14117 14118 14123
= 25 283
imp 14125 89
all 14126
imp 14127 89
spec 175 1 1633
spec 174 17 14129
imp 13616 363
spec 14131 1 1633
imp 635 6309
spec 175 17 1633
spec 14133 1 14134
mp 121 14135 1633
subst 5032 193 5 12461 14136
mp 5640 1633 14137
intro 14138
mp 272 14132 14139
mp 264 14130 14140
subst 13612 193 5 12461 14141
mp 14128 1633 14142
intro 14143
gen 14144
mp 196 14012 14145
intro 14146
dne 14147
mp 14110 1633 14148
intro 14149
spec 97 6 1633
subst 13542 0 1 13225 14151
mp 14110 1633 14152
intro 14153
mp 192 14150 14154
intro 14155
dne 14156
intro 14157
gen 14158
intro 14159
gen 14160
mp 14114 14124 14161
mp 207 14105 14162
intro 14163
= 193 0
imp 14165 89
= 6 193
imp 14167 89
all 14168
imp 14169 89
imp 14166 14170
imp 198 14171
all 14172
= 0 0
imp 14174 89
= 0 193
imp 14176 89
all 14177
imp 14178 89
imp 14175 14179
ind 198
mp 14174 1633 6048
intro 14182
dne 14183
intro 14184
mp 14180 14181 14185
= 193 193
spec 14168 1 1633
refl 193
law 14189
mp 14187 14188 14190
intro 14191
intro 14192
intro 14193
gen 14194
mp 14173 14186 14195
mp 199 14164 14196
intro 14197
mp 186 13997 1633
spec 110 1 1633
spec 109 5 14200
subst 1783 5 1 1633 2247
mp 2413 14201 14202
mp 204 14199 14203
mp 7104 7105 14204
intro 14205
intro 14206
gen 14207
gen 14208
mp 190 14198 14209
intro 14210
nz 1
law 14212
+ 5 193
= 14214 11669
+ 1 6
= 14216 2256
= 6 0
imp 14217 14218
+ 1 168
= 14220 13
= 168 5
imp 14221 14222
all 14223
spec 46 193 1633
spec 14224 0 14225
spec 14219 5 14226
+ 17 6
= 14228 1
= 1 11671
refl 11669
law 14231
subst 14230 11669 5 11675 14232
subst 11648 5 11669 14233 1633
+ 17 1593
= 14235 1
+ 17 216
= 14237 11657
spec 9356 51 9357
spec 14238 1 14239
subst 14236 3005 11645 11655 14240
= 14228 25
refl 14214
law 14243
subst 14242 193 216 11713 14244
subst 14229 10582 11645 14241 14245
subst 14229 11645 7 11690 14246
subst 14229 7 11669 14234 14247
mp 14215 14227 14248
mp 14165 14213 14249
mp 89 1633 14250
intro 14251
gen 14252
mp 179 1633 14253
intro 14254
dne 14255
intro 14256
gen 14257
mp 182 14211 14258
intro 14259
spec 6344 1 1633
+ 283 5
= 14262 193
= 1 135
refl 25
law 14265
subst 14264 25 5 1633 14266
subst 1783 5 25 14267 2247
= 14262 1
+ 51 42
s 25
s 135
= 1 14272
= 14272 1
+ 42 51
+ 5 112
+ 14276 51
= 14277 1
+ 1 1797
spec 10583 17 10585
+ 1 11666
+ 5 10100
= 14282 8
refl 14281
law 14284
subst 14283 11666 1797 12076 14285
+ 14276 1
= 14287 9354
spec 22 17 9067
spec 14288 51 14289
subst 14278 14281 14279 14286 14290
subst 14278 14279 14270 14280 14291
s 42
= 1 14277
+ 42 0
s 14295
+ 14276 0
s 14297
= 14298 193
add0 42
law 14300
refl 14296
law 14302
subst 14299 14295 42 14301 14303
addS 42 0
law 14305
subst 14278 14296 14293 14304 14306
refl 14275
law 14308
subst 14294 14275 14293 14307 14309
= 14272 193
spec 6873 1 6874
refl 14271
law 14313
subst 14311 25 42 14312 14314
subst 14274 14293 14275 14310 14315
subst 14274 14275 14270 14292 14316
subst 14273 14271 14270 14317 14314
+ 9893 5
= 14319 1
+ 51 135
= 14321 216
refl 11657
law 14323
subst 14322 25 42 14312 14324
= 14053 14034
spec 3007 17 3008
spec 14326 1 14327
subst 14320 11657 14270 14325 14328
= 14262 13
refl 169
law 14331
subst 14330 168 1797 12091 14332
subst 14269 11656 14270 14329 14333
subst 14269 14270 14271 14318 14334
subst 14263 25 5 14268 14335
mp 170 14261 14336
intro 14337
mp 6346 1633 14338
intro 14339
gen 14340
mp 107 1633 14341
intro 14342
dne 14343
intro 14344
gen 14345
gen 14346
mp 176 14260 14347
intro 14348
spec 130 1 1633
+ 113 5
= 14351 18
= 9817 113
= 6679 112
imp 14353 14354
= 6552 8
= 6551 5
imp 14356 14357
all 14358
spec 40 113 1633
spec 14359 17 14360
spec 14355 5 14361
+ 6679 17
= 14363 1
+ 1 14276
+ 133 5
= 1 14366
= 14366 1
+ 17 127
+ 14369 5
= 14370 1
+ 5 1790
spec 32 112 9372
+ 17 6679
= 14374 25
refl 9354
law 14376
subst 14375 113 1790 14037 14377
+ 14369 1
+ 17 128
= 14379 14380
spec 9031 112 9032
spec 14381 1 14382
subst 14371 9354 14372 14378 14383
subst 14371 14372 14365 14373 14384
= 14366 13
spec 9501 5 9502
refl 159
law 14388
subst 14386 135 14276 14387 14389
subst 14368 14287 14365 14385 14390
subst 14367 159 14365 14391 14389
+ 1790 5
+ 5 127
+ 14394 17
= 14395 1
+ 1 135
+ 5 133
= 14398 8
refl 14397
law 14400
subst 14399 135 14276 14387 14401
+ 14394 1
= 14403 9522
spec 22 112 9067
spec 14404 5 14405
subst 14396 14397 14365 14402 14406
= 14363 42
refl 14351
law 14409
subst 14408 113 1790 14037 14410
subst 14364 14393 14365 14407 14411
subst 14364 14365 159 14392 14412
subst 14364 159 18 1633 14413
mp 14352 14362 14414
mp 114 14350 14415
intro 14416
mp 132 1633 14417
intro 14418
gen 14419
mp 162 1633 14420
intro 14421
dne 14422
intro 14423
gen 14424
gen 14425
gen 14426
mp 167 14349 14427
intro 14428
= 6101 146
imp 14430 89
all 14431
imp 14432 89
= 1641 1760
imp 14434 89
all 14435
imp 14436 89
+ 1430 9601
+ 1760 14438
= 14439 146
spec 14435 14438 1633
+ 3489 64
+ 1640 14442
= 14443 1266
= 1 8923
refl 475
law 14446
subst 14445 475 127 1633 14447
subst 6466 127 475 14448 6468
* 8923 5
+ 3489 14450
+ 1640 14451
* 8923 1
= 14452 14453
= 1 6679
refl 113
law 14456
subst 14455 113 17 1633 14457
subst 2694 17 113 14458 2870
= 14452 1
+ 1430 1363
+ 2881 14461
+ 64 14462
* 475 113
* 8923 6679
= 1 14465
= 14465 1
+ 5 364
* 14468 1790
+ 17 512
* 14470 14394
= 14471 1
+ 64 1430
+ 2881 1363
+ 14473 14474
+ 9750 3489
+ 949 2208
+ 14476 14477
= 14478 1
+ 1430 14474
+ 64 14480
+ 3489 14477
+ 9750 14482
= 14483 9768
+ 3489 3036
+ 949 11089
= 14485 14486
spec 12135 2881 12136
spec 14487 1363 14488
refl 14481
law 14490
subst 14484 14480 14462 14489 14491
+ 14476 1
+ 9750 11089
= 14493 14494
spec 9884 1430 9885
spec 14495 14474 14496
subst 14479 14481 14463 14492 14497
* 5 1790
* 364 1790
+ 14499 14500
* 17 14394
* 512 14394
+ 14502 14503
= 14504 1
+ 14473 14500
+ 14476 14503
= 14507 14493
= 14503 1
+ 2682 1760
+ 1606 1640
= 14511 1
+ 2881 1760
+ 949 1640
= 14514 3036
refl 14513
law 14516
subst 14515 1760 1363 2220 14517
= 14511 1786
refl 14510
law 14520
subst 14519 2682 2881 2936 14521
subst 14512 14513 14474 14518 14522
spec 3090 112 3097
subst 14509 14510 14474 14523 14524
refl 14506
law 14526
subst 14508 14500 14474 14525 14527
+ 1 14503
= 14504 14529
= 14502 1
+ 59 1430
+ 69 3489
= 14533 11956
refl 14532
law 14535
subst 14534 59 64 11145 14536
spec 9133 1 9134
spec 72 112 14538
subst 14531 14532 14473 14537 14539
refl 14501
law 14541
subst 14530 14499 14473 14540 14542
subst 14505 14506 14475 14528 14543
* 14470 1
+ 70 2216
= 14545 14546
* 135 1
+ 238 59
= 14548 14549
all 14550
spec 80 5 1633
spec 14551 364 14552
spec 14547 1790 14553
subst 14472 14501 14475 14544 14554
subst 14472 14475 14463 14498 14555
* 14468 113
* 14470 6679
= 14558 14545
refl 14557
law 14560
subst 14559 113 1790 14037 14561
* 1 6679
= 14465 14563
spec 2909 5 2910
refl 14464
law 14566
subst 14564 475 14468 14565 14567
subst 14467 14557 14469 14562 14568
subst 14467 14469 14463 14556 14569
subst 14466 14464 14463 14570 14567
+ 2881 1430
+ 64 14572
+ 1363 14573
+ 949 3489
+ 9750 14575
+ 2208 14576
= 14577 1
+ 1363 14572
+ 64 14579
+ 2208 14575
+ 9750 14581
= 14582 9768
= 14581 1
+ 1363 1430
+ 2881 14585
+ 2208 3489
+ 949 14587
= 14588 3036
spec 2211 1430 2212
refl 14586
law 14591
subst 14589 14585 14461 14590 14592
+ 2208 3036
+ 949 2209
= 14594 14595
+ 3424 8
+ 3424 1
+ 5 14598
= 14597 14599
all 14600
spec 34 1363 1633
spec 14601 2881 14602
spec 14596 1430 14603
subst 14584 14586 14462 14593 14604
refl 14580
law 14606
subst 14583 14579 14462 14605 14607
+ 2208 9768
+ 9750 2209
= 14609 14610
spec 14601 64 14602
spec 14611 14572 14612
subst 14578 14580 14463 14608 14613
* 475 1
+ 1430 14615
+ 1363 14616
+ 2208 14451
= 14618 2209
= 14451 1
+ 64 2881
+ 1430 14621
+ 9750 949
+ 3489 14623
= 14624 1
+ 1430 2881
+ 64 14626
+ 3489 949
+ 9750 14628
= 14629 9768
spec 11957 2881 11958
refl 14627
law 14632
subst 14630 14626 14572 14631 14633
+ 3489 9768
= 14635 14494
spec 12135 64 12136
spec 14636 2881 14637
subst 14625 14627 14573 14634 14638
= 14451 11089
= 14450 1
* 14468 1
* 14470 5
= 14643 1
+ 59 2682
+ 69 1606
= 14646 1
+ 64 2682
+ 9750 1606
= 14649 9768
refl 14648
law 14651
subst 14650 2682 2881 2936 14652
= 14646 2942
refl 14645
law 14655
subst 14654 59 64 11145 14656
subst 14647 14648 14621 14653 14657
spec 14547 1 14553
subst 14644 14645 14621 14658 14659
= 14450 64
refl 14615
law 14662
subst 14661 475 14468 14565 14663
subst 14641 14642 14621 14660 14664
refl 14616
law 14666
subst 14640 14615 14621 14665 14667
subst 14620 14622 14573 14639 14668
refl 14617
law 14670
subst 14619 14616 14573 14669 14671
+ 1 14451
= 14452 14673
+ 1760 14616
refl 14675
law 14676
subst 14674 1760 1363 2220 14677
subst 14460 14617 14574 14672 14678
subst 14460 14574 14463 14614 14679
subst 14460 14463 14464 14571 14680
subst 14454 113 17 14459 14681
subst 14444 475 127 14449 14682
mp 14440 14441 14683
intro 14684
mp 14437 1633 14685
intro 14686
gen 14687
mp 116 1633 14688
intro 14689
dne 14690
mp 14433 1633 14691
intro 14692
gen 14693
mp 131 1633 14694
intro 14695
dne 14696
intro 14697
intro 14698
gen 14699
gen 14700
gen 14701
gen 14702
mp 158 14429 14703
intro 14704
+ 364 112
+ 14706 1
= 14707 133
imp 14708 89
all 14709
imp 14710 89
+ 512 127
+ 14712 1
= 14713 14706
imp 14714 89
all 14715
imp 14716 89
+ 14706 8
= 14718 133
spec 14715 8 1633
+ 14712 18
= 14721 1790
+ 8923 1
= 14721 14723
= 14721 1
+ 112 364
+ 5 14726
+ 1 14727
+ 475 113
+ 8923 6679
= 1 14730
= 14730 1
+ 14468 1790
+ 14470 14394
= 14734 1
+ 1 14726
+ 5 14736
spec 32 14726 9372
+ 364 1790
+ 5 14739
+ 512 14394
+ 17 14741
= 14742 25
= 14741 1
+ 1 14706
+ 5 14712
= 14746 8
spec 2909 112 2910
refl 14745
law 14749
subst 14747 14706 14726 14748 14750
+ 512 8
+ 5 2907
= 14752 14753
+ 519 8
+ 5 5009
= 14755 14756
all 14757
spec 34 364 1633
spec 14758 1 14759
spec 14754 112 14760
subst 14744 14745 14736 14751 14761
refl 14740
law 14763
subst 14743 14739 14736 14762 14764
+ 14470 1
+ 17 2907
= 14766 14767
spec 9031 364 9032
spec 14768 1790 14769
subst 14735 14740 14737 14765 14770
subst 14735 14737 14728 14738 14771
+ 14468 113
+ 14470 6679
= 14774 14766
refl 14773
law 14776
subst 14775 113 1790 14037 14777
+ 1 6679
= 14730 14779
refl 14729
law 14781
subst 14780 475 14468 14565 14782
subst 14732 14773 14733 14778 14783
subst 14732 14733 14728 14772 14784
subst 14731 14729 14728 14785 14782
+ 14726 13
+ 127 512
+ 14788 3070
= 14789 1
+ 1 14468
+ 112 14791
+ 5 14470
+ 127 14793
= 14794 1
+ 112 14468
+ 1 14796
+ 127 14470
+ 5 14798
= 14799 8
+ 127 25
= 14801 14380
spec 9513 5 9514
spec 14802 364 14803
refl 14797
law 14805
subst 14800 14796 14727 14804 14806
spec 9523 14468 9524
subst 14795 14797 14728 14807 14808
+ 364 13
+ 112 14810
+ 512 3070
+ 127 14812
= 14813 128
= 14812 1
+ 1 475
+ 5 8923
= 14817 8
refl 14816
law 14819
subst 14818 475 14468 14565 14820
spec 14754 5 14760
subst 14815 14816 14791 14821 14822
refl 14811
law 14824
subst 14814 14810 14791 14823 14825
+ 14788 1
+ 127 2907
= 14827 14828
+ 475 1
= 14830 9510
all 14831
spec 23 112 1633
spec 14832 364 14833
spec 14829 13 14834
subst 14790 14811 14792 14826 14835
subst 14790 14792 14728 14809 14836
+ 14726 8
+ 14788 18
= 14839 14827
refl 14838
law 14841
subst 14840 8 13 3103 14842
+ 1 18
= 14721 14844
refl 14718
law 14846
subst 14845 14706 14726 14748 14847
subst 14725 14838 14787 14843 14848
subst 14725 14787 14728 14837 14849
subst 14725 14728 14729 14786 14850
subst 14724 113 17 14459 14851
subst 14722 475 127 14449 14852
mp 14719 14720 14853
intro 14854
mp 14717 1633 14855
intro 14856
gen 14857
mp 116 1633 14858
intro 14859
dne 14860
mp 14711 1633 14861
intro 14862
gen 14863
mp 131 1633 14864
intro 14865
dne 14866
intro 14867
intro 14868
gen 14869
gen 14870
gen 14871
gen 14872
mp 145 14705 14873
intro 14874
= 9521 17
spec 6328 8 1633
+ 364 18
= 14878 1
= 14878 13
= 1 6551
subst 14881 6679 112 1633 6686
refl 112
law 14883
subst 10895 112 6679 14882 14884
+ 1 14394
+ 6551 5
= 1 14887
= 14887 1
+ 6870 5
= 14890 1
+ 5 6454
spec 32 127 9372
+ 17 475
= 14894 25
spec 9282 1 9283
refl 9522
law 14897
subst 14895 128 6454 14896 14898
+ 6870 1
+ 17 6326
= 14900 14901
spec 9031 127 9032
spec 14902 1 14903
subst 14891 9522 14892 14899 14904
subst 14891 14892 14886 14893 14905
= 14887 13
spec 9282 5 9283
refl 9817
law 14909
subst 14907 6679 14394 14908 14910
subst 14889 14403 14886 14906 14911
subst 14888 9817 14886 14912 14910
+ 127 13
+ 364 3070
= 14915 1
+ 5 6551
= 14917 8
refl 14779
law 14919
subst 14918 6679 14394 14908 14920
all 14754
spec 34 127 1633
spec 14922 1 14923
spec 9512 5 14924
subst 14916 14779 14886 14921 14925
= 14878 6326
refl 9521
law 14928
subst 14927 8 13 3103 14929
subst 14879 14914 14886 14926 14930
subst 14879 14886 9817 14913 14931
subst 14880 6679 112 14885 14932
subst 14879 113 17 14459 14933
mp 14876 14877 14934
intro 14935
mp 6330 1633 14936
intro 14937
gen 14938
mp 116 1633 14939
intro 14940
dne 14941
mp 8602 1633 14942
intro 14943
gen 14944
mp 116 1633 14945
intro 14946
dne 14947
intro 14948
intro 14949
gen 14950
gen 14951
gen 14952
mp 126 14875 14953
intro 14954
= 11669 1
spec 106 0 1633
= 11671 1
subst 14958 5 1 1633 11675
mp 14956 14957 14959
intro 14960
intro 14961
gen 14962
gen 14963
mp 111 14955 14964
intro 14965
= 2214 193
spec 100 51 1633
= 1 6
subst 14969 193 216 11713 14190
subst 11699 216 193 14970 11697
mp 14967 14968 14971
intro 14972
gen 14973
mp 103 14966 14974
intro 14975
spec 95 1 1633
spec 3 1 1633
mp 3 14977 14978
intro 14979
gen 14980
mp 98 14976 14981
intro 14982
= 2256 1
spec 90 0 1633
mp 14984 14985 11703
intro 14986
gen 14987
mp 93 14983 14988
intro 14989
* 69 193
* 5 193
* 17 14992
= 14991 14993
imp 84 14994
all 14995
* 59 0
* 1 0
* 5 14998
= 14997 14999
ind 84
* 69 0
= 15002 1
* 5 0
= 2408 70
= 1 15004
mul0 1
law 15007
refl 14998
law 15009
subst 15006 14998 0 15008 15010
refl 15004
law 15012
subst 15005 0 14998 15011 15013
= 1 2408
mul0 5
law 15016
subst 15015 15004 0 15017 15013
subst 5979 15004 14999 15014 15018
mul0 59
law 15020
subst 15003 0 14999 15019 15021
mp 15000 15001 15022
* 348 6
= 15024 1
+ 82 69
* 348 5
+ 15027 348
= 15028 1
+ 83 69
+ 12384 348
= 15031 1
+ 59 5
* 17 15033
+ 69 17
* 112 15035
= 15036 238
* 17 6
= 1 15038
mulS 5 1
law 15040
refl 14992
law 15042
subst 15039 14992 15033 15041 15043
refl 15034
law 15045
subst 15037 15033 14992 15044 15046
= 1 15036
* 112 788
+ 12384 238
= 15049 15050
spec 9951 59 9952
spec 15051 5 15052
subst 15048 15034 15030 15053 15046
subst 15032 15034 14993 15047 15054
= 15028 11450
refl 15026
law 15057
subst 15056 82 83 1633 15058
subst 15029 15030 14993 15055 15059
mulS 69 1
law 15061
subst 15025 15026 14993 15060 15062
intro 15063
gen 15064
mp 14996 15023 15065
gen 15066
gen 15067
mp 87 14990 15068
intro 15069
+ 112 17
* 15071 5
= 15072 1
* 1 18
* 5 15071
= 15075 1
+ 11057 64
+ 1430 9750
= 15078 1
+ 70 64
+ 148 9750
= 15081 770
spec 66 1 1633
spec 65 5 15083
refl 15080
law 15085
subst 15082 64 59 15084 15086
+ 1 9750
= 15078 15088
spec 65 17 15083
refl 15077
law 15091
subst 15089 11057 70 15090 15092
subst 15079 15080 77 15087 15093
* 5 113
+ 1430 59
= 15095 15096
spec 73 17 2901
spec 15097 5 15098
subst 15076 15077 77 15094 15099
* 15071 1
* 1 15071
= 15101 15102
spec 66 18 1633
spec 15103 1 15104
subst 15073 15074 77 15100 15105
gen 15106
gen 15107
gen 15108
mp 81 15070 15109
intro 15110
* 17 14214
* 17 193
+ 69 15113
= 15112 15114
imp 72 15115
all 15116
* 5 2256
+ 59 15004
= 15118 15119
ind 72
* 17 11669
= 15122 1
= 69 1
+ 59 0
+ 69 0
= 15126 788
refl 15125
law 15128
subst 15127 0 15004 15018 15129
= 1 15126
add0 59
law 15132
subst 15131 15125 59 15133 15129
subst 15124 15125 15119 15130 15134
= 15122 70
refl 15118
law 15137
subst 15136 2256 1 11703 15138
subst 15123 59 15119 15135 15139
mp 15120 15121 15140
* 112 14228
= 15142 1
* 17 9
* 112 898
= 15145 1
+ 68 17
* 112 18
+ 15148 112
= 15149 1
+ 71 17
+ 348 148
+ 15152 112
= 15153 1
+ 70 17
+ 69 15155
+ 148 112
+ 348 15157
= 15158 757
* 112 6
= 1 15160
mulS 17 1
law 15162
refl 15113
law 15164
subst 15161 15113 15155 15163 15165
refl 15156
law 15167
subst 15159 15155 15113 15166 15168
+ 15152 1
+ 348 770
= 15170 15171
+ 6086 1
+ 721 8
= 15173 15174
all 15175
spec 23 69 1633
spec 15176 70 15177
spec 15172 17 15178
subst 15154 15156 15114 15169 15179
= 15149 1790
refl 15147
law 15182
subst 15181 68 71 1633 15183
subst 15150 15151 15114 15180 15184
mulS 17 8
law 15186
subst 15146 15147 15114 15185 15187
= 15142 238
addS 5 1
law 15190
refl 15112
law 15192
subst 15189 14214 9 15191 15193
subst 15143 15144 15114 15188 15194
intro 15195
gen 15196
mp 15117 15141 15197
gen 15198
gen 15199
mp 75 15111 15200
intro 15201
= 14992 13245
imp 65 15203
all 15204
= 14998 48
ind 65
= 15004 1
* 0 5
= 1 15209
spec 49 1 1633
refl 48
law 15212
subst 15210 48 0 15211 15213
subst 15208 0 48 15214 15008
mp 15206 15207 15215
= 15038 1
= 15035 1
+ 64 5
* 6 17
= 1 15220
spec 62 1 1633
spec 61 5 15222
refl 13245
law 15224
subst 15221 13245 15219 15223 15225
= 15035 42
refl 15033
law 15228
subst 15227 59 64 1633 15229
subst 15218 15219 13245 15226 15230
subst 15217 15033 13245 15231 15041
intro 15232
gen 15233
mp 15205 15216 15234
gen 15235
mp 67 15202 15236
intro 15237
* 6 193
+ 14992 193
= 15239 15240
imp 61 15241
all 15242
+ 14998 0
= 13368 15244
ind 61
= 13372 1
+ 15004 0
= 1 15248
add0 14998
law 15250
refl 15244
law 15252
subst 15249 15244 14998 15251 15253
subst 5979 14998 15244 15254 15011
subst 15247 0 15244 15255 13376
mp 15245 15246 15256
* 168 6
= 15258 1
+ 6359 168
= 15260 1
+ 60 6
+ 69 5
+ 15263 168
= 15264 1
+ 60 5
s 15266
+ 15263 17
s 15268
= 15269 1
+ 15033 1
s 15271
+ 15035 5
s 15273
= 15274 1
+ 15033 193
+ 15035 6
= 15277 14216
refl 15276
law 15279
subst 15278 15033 14992 15044 15280
= 1 15277
addS 15033 1
law 15283
subst 15282 15276 15272 15284 15280
subst 15275 15276 15240 15281 15285
= 15269 193
+ 15263 1
+ 788 5
= 15288 15289
+ 445 1
+ 757 5
= 15291 15292
all 15293
spec 29 59 1633
spec 15294 1 15295
spec 15290 5 15296
refl 15267
law 15298
subst 15287 15266 15271 15297 15299
subst 15270 15272 15240 15286 15300
addS 60 5
law 15302
subst 15265 15267 15240 15301 15303
= 15260 14220
subst 15305 58 60 1633 13496
subst 15261 15262 15240 15304 15306
mulS 6 1
law 15308
subst 15259 13494 15240 15307 15309
intro 15310
gen 15311
mp 15243 15257 15312
gen 15313
mp 63 15238 15314
intro 15315
* 51 193
= 15317 193
imp 56 15318
all 15319
* 51 0
= 15321 0
ind 56
mul0 51
law 15324
mp 15322 15323 15325
* 51 6
= 15327 1
+ 55 51
+ 798 51
= 15330 1
+ 55 0
s 15332
+ 798 0
s 15334
= 15335 1
s 55
= 799 193
refl 15337
law 15339
subst 15338 55 1 1633 15340
= 15335 193
add0 55
law 15343
refl 15333
law 15345
subst 15342 15332 55 15344 15346
subst 15336 15337 193 15341 15347
addS 55 0
law 15349
subst 15331 15333 193 15348 15350
mulS 51 1
law 15352
subst 15328 15329 193 15351 15353
intro 15354
gen 15355
mp 15320 15326 15356
mp 57 15316 15357
intro 15358
= 2890 1
+ 14998 1
+ 15004 5
= 15362 1
= 15362 13
refl 15361
law 15365
subst 15364 14998 0 15008 15366
subst 15363 2 1 14978 15367
mulS 1 0
law 15369
subst 15360 15361 1 15368 15370
gen 15371
mp 54 15359 15372
intro 15373
* 0 193
= 15375 0
imp 49 15376
all 15377
* 0 0
= 15379 0
ind 49
mul0 0
law 15382
mp 15380 15381 15383
* 0 6
= 15385 1
+ 48 0
+ 15209 0
= 15388 1
add0 48
law 15390
subst 15389 48 0 1633 15391
mulS 0 1
law 15393
subst 15386 15387 0 15392 15394
intro 15395
gen 15396
mp 15378 15384 15397
mp 50 15374 15398
intro 15399
= 113 25
imp 15401 4727
= 128 8
= 127 5
imp 15403 15404
all 15405
spec 40 17 1633
spec 15406 5 15407
spec 15402 1 15408
= 135 1
= 14276 1
spec 14 5 11696
subst 15411 13 8 15412 1633
subst 15410 42 8 15413 14312
mp 36 15409 15414
intro 15415
gen 15416
gen 15417
gen 15418
mp 47 15400 15419
intro 15420
+ 17 193
= 15422 14214
imp 15423 37
imp 38 15424
all 15425
= 11669 2256
imp 15427 104
ind 38
subst 14958 2256 1 11703 1633
subst 738 11669 1 15430 14233
intro 15431
mp 15428 15429 15432
= 14271 9
inj 25 8
law 15435
+ 112 6
= 15437 1
subst 15438 14214 9 15191 1633
= 1 15437
addS 17 1
law 15441
refl 15422
law 15443
subst 15440 15422 14271 15442 15444
subst 14274 15422 9 15439 15445
mp 15434 15436 15446
mp 36 1633 15447
intro 15448
intro 15449
gen 15450
mp 15426 15433 15451
gen 15452
gen 15453
mp 41 15421 15454
intro 15455
+ 112 18
= 15457 1
+ 15071 5
= 15459 1
+ 3070 1
+ 17 112
+ 15462 1
= 15463 9795
spec 9031 17 9032
spec 15464 1 15465
= 15459 13
spec 6873 5 6874
refl 19
law 15469
subst 15467 18 3070 15468 15470
subst 15460 15461 31 15466 15471
= 1 15459
+ 15071 1
= 15474 9794
spec 9819 5 9820
spec 15475 1 15476
subst 15473 19 20 15477 15470
subst 15458 19 31 15472 15478
gen 15479
gen 15480
gen 15481
mp 35 15456 15482
intro 15483
+ 17 13
+ 135 17
= 1 15486
spec 9819 1 9820
spec 9030 5 15488
refl 26
law 15490
subst 15487 26 15485 15489 15491
= 15457 113
refl 20
law 15494
subst 15493 8 13 3103 15495
subst 15458 15485 26 15492 15496
subst 15460 20 26 15497 15477
gen 15498
gen 15499
gen 15500
mp 30 15484 15501
intro 15502
+ 18 193
+ 17 14214
= 15504 15505
imp 21 15506
all 15507
+ 8 0
+ 5 2256
= 15509 15510
ind 21
+ 18 0
= 15513 1
= 18 25
= 1 11669
refl 2256
law 15517
subst 15516 2256 1 11703 15518
refl 8
law 15520
subst 15515 1 2256 15519 15521
add0 8
law 15523
subst 15514 8 15510 15522 15524
mp 15511 15512 15525
+ 15071 6
= 15527 1
s 19
s 15459
= 15530 1
s 20
s 15457
= 15533 1
+ 17 9
+ 112 898
= 15536 113
= 1 14228
subst 15538 14214 9 15191 14244
refl 15535
law 15540
subst 15537 9 14214 15539 15541
= 1 15536
addS 17 8
law 15544
subst 15543 15535 15532 15545 15541
subst 15534 15535 15505 15542 15546
= 15530 193
refl 15529
law 15549
subst 15548 19 20 1633 15550
subst 15531 15532 15505 15547 15551
addS 18 1
law 15553
subst 15528 15529 15505 15552 15554
intro 15555
gen 15556
mp 15508 15526 15557
gen 15558
gen 15559
mp 24 15503 15560
intro 15561
= 14214 11640
imp 14 15563
all 15564
= 2256 2
ind 14
+ 0 5
= 1 15568
refl 2
law 15570
subst 15569 2 1 14978 15571
subst 14956 1 2 15572 11703
mp 15566 15567 15573
= 898 1
s 13
= 1 11643
spec 11 1 1633
spec 10 5 15578
subst 15577 11640 15576 15579 11715
= 898 193
refl 9
law 15582
subst 15581 8 13 1633 15583
subst 15575 15576 11640 15580 15584
subst 14229 9 11640 15585 15191
intro 15586
gen 15587
mp 15565 15574 15588
gen 15589
mp 16 15562 15590
intro 15591
+ 6 193
s 14214
= 15593 15594
imp 10 15595
all 15596
+ 193 0
= 15598 11700
ind 10
+ 6 0
= 15601 1
subst 14167 1 2256 15519 14190
add0 193
law 15604
subst 15602 193 11700 15603 15605
mp 15599 15600 15606
+ 168 6
= 15608 1
s 7
s 11646
= 15611 1
s 9
s 898
= 15614 193
refl 15613
law 15616
subst 15615 9 14214 15539 15617
= 15611 193
refl 15610
law 15620
subst 15619 7 9 1633 15621
subst 15612 15613 15594 15618 15622
addS 6 1
law 15624
subst 15609 15610 15594 15623 15625
intro 15626
gen 15627
mp 15597 15607 15628
gen 15629
mp 12 15592 15630
intro 15631
+ 0 193
= 15633 193
imp 3 15634
all 15635
+ 0 0
= 15637 0
ind 3
add0 0
law 15640
mp 15638 15639 15641
+ 0 6
= 15643 1
s 2
s 15568
= 15646 193
refl 15645
law 15648
subst 15647 2 1 1633 15649
addS 0 1
law 15651
subst 15644 15645 193 15650 15652
intro 15653
gen 15654
mp 15636 15642 15655
mp 4 15632 15656"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((n0 = (Nat.succ n1)) → (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n9) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → (((Nat.succ 0) + n5) = n4)) → ((((∀ n7 : Nat, (((n4 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → (((((n1 = 0) → (n6 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → ((((n1 * n6) + n7) = n5) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n6)))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((n0 = (Nat.succ n1)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n1)) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n2)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n9)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n11)))))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))) → ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) → (((Nat.succ 0) + n5) = n4)) ∧ ((∃ n7 : Nat, ((n4 + n7) = (Nat.succ 0))) → (n5 = 0))) → ((((n1 = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n1)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) ∧ (((n1 * n6) + n7) = n5))))) → (n3 = n6))))))))))))))) :=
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
