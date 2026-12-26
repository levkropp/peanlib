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
v n0
+ 0 1
v n1
= 2 3
v n4
v n5
* 6 3
+ 5 7
v n3
* 6 1
+ 9 10
= 8 11
bot
imp 12 13
all 14
imp 15 13
imp 16 13
all 17
imp 18 13
* 5 1
= 20 3
imp 21 13
all 22
imp 23 13
imp 19 24
imp 24 19
imp 26 13
imp 25 27
imp 28 13
imp 4 29
all 30
all 31
all 32
all 33
* 5 3
+ 9 35
+ 0 20
= 36 37
imp 38 13
all 39
imp 40 13
imp 41 13
all 42
imp 43 13
s 0
+ 45 1
= 46 9
imp 47 13
all 48
imp 49 13
s 3
+ 51 1
= 52 9
imp 53 13
all 54
imp 55 13
= 3 1
imp 56 57
imp 50 58
imp 44 59
all 60
all 61
all 62
* 5 9
+ 64 0
+ 65 35
= 66 37
imp 67 13
all 68
imp 69 13
imp 70 13
all 71
imp 72 13
all 73
all 74
all 75
* 0 1
= 77 3
imp 78 13
all 79
imp 80 13
* 3 1
= 82 0
imp 83 13
all 84
imp 85 13
imp 86 57
imp 81 87
all 88
all 89
* 9 3
+ 0 91
z
* 9 1
+ 93 94
= 92 95
imp 96 13
all 97
imp 98 13
imp 99 13
all 100
imp 101 13
imp 102 81
imp 81 102
imp 104 13
imp 103 105
imp 106 13
all 107
all 108
imp 109 13
imp 90 110
imp 111 13
imp 112 13
imp 76 113
imp 114 13
imp 115 13
imp 63 116
imp 117 13
imp 118 13
imp 34 119
imp 120 13"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
+ 131 1
= 155 18
imp 156 80
all 157
imp 158 80
imp 159 113
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 80
all 167
imp 168 80
imp 104 169
all 170
all 171
= 7 5
imp 173 80
all 174
imp 175 80
imp 176 80
all 177
= 165 5
imp 179 80
all 180
imp 181 80
imp 100 80
imp 182 183
all 184
all 185
= 1 0
imp 187 80
s 1
= 5 189
imp 190 80
all 191
imp 192 80
imp 188 193
all 194
imp 104 80
= 8 17
imp 197 80
all 198
imp 199 80
imp 196 200
all 201
all 202
imp 183 182
imp 104 204
all 205
all 206
imp 200 100
imp 104 208
all 209
all 210
= 8 0
imp 212 80
all 213
imp 214 80
imp 215 187
all 216
* 108 1
= 218 17
imp 219 80
all 220
imp 221 80
= 218 18
imp 223 80
all 224
imp 225 80
= 218 5
imp 227 80
all 228
imp 229 80
imp 226 230
imp 222 231
all 232
all 233
all 234
imp 226 222
imp 230 236
all 237
all 238
all 239
+ 17 144
+ 0 218
= 241 242
imp 243 80
all 244
imp 245 80
imp 246 80
all 247
imp 248 80
= 67 5
imp 250 80
all 251
imp 252 80
imp 249 253
all 254
all 255
+ 17 123
v n5
* 258 5
+ 257 259
+ 17 108
* 258 1
+ 261 262
= 260 263
imp 264 80
all 265
imp 266 80
imp 267 80
all 268
imp 269 80
+ 123 259
+ 108 262
= 271 272
imp 273 80
all 274
imp 275 80
imp 276 80
all 277
imp 278 80
imp 270 279
all 280
all 281
all 282
all 283
* 123 5
+ 108 285
* 123 1
+ 17 287
= 286 288
imp 289 80
all 290
imp 291 80
imp 292 80
all 293
imp 294 80
+ 17 285
+ 108 287
= 296 297
imp 298 80
all 299
imp 300 80
imp 301 80
all 302
imp 303 80
imp 295 304
all 305
all 306
all 307
imp 279 270
all 309
all 310
all 311
all 312
imp 253 249
all 314
all 315
+ 108 17
+ 317 287
= 286 318
imp 319 80
all 320
imp 321 80
imp 322 80
all 323
imp 324 80
imp 325 230
imp 230 325
imp 327 80
imp 326 328
imp 329 80
all 330
all 331
all 332
= 287 5
imp 334 80
all 335
imp 336 80
imp 279 337
imp 337 279
imp 339 80
imp 338 340
imp 341 80
imp 101 342
all 343
all 344
all 345
all 346
+ 51 1
= 348 5
imp 349 80
all 350
imp 351 80
= 25 66
imp 353 80
all 354
imp 355 80
imp 352 356
all 357
all 358
imp 188 104
imp 253 360
all 361
all 362
+ 261 1
= 364 5
imp 365 80
all 366
imp 367 80
imp 182 368
imp 295 369
all 370
all 371
all 372
= 7 17
imp 374 80
all 375
imp 376 80
imp 196 377
all 378
all 379
+ 5 108
= 165 381
imp 382 80
all 383
imp 384 80
imp 385 104
imp 295 386
all 387
all 388
all 389
= 165 108
imp 391 80
all 392
imp 393 80
= 7 108
imp 395 80
all 396
imp 397 80
imp 398 100
imp 394 399
imp 295 400
all 401
all 402
all 403
* 123 108
+ 405 17
+ 406 285
= 407 288
imp 408 80
all 409
imp 410 80
imp 411 80
all 412
imp 413 80
all 414
all 415
all 416
= 48 5
imp 418 80
all 419
imp 420 80
imp 421 187
all 422
= 56 17
imp 424 80
all 425
imp 426 80
imp 427 100
imp 253 428
all 429
all 430
imp 314 80
imp 254 432
imp 433 80
all 434
all 435
imp 436 80
imp 431 437
imp 438 80
imp 439 80
imp 417 440
imp 441 80
imp 442 80
imp 404 443
imp 444 80
hyp
mp 347 446 446
mp 404 446 446
mp 417 446 446
mp 431 446 446
mp 436 450 446
intro 451
mp 439 449 452
intro 453
mp 442 448 454
intro 455
mp 445 447 456
intro 457
intro 458
+ 0 287
= 296 460
imp 461 80
all 462
imp 463 80
imp 464 80
all 465
imp 466 80
imp 467 230
spec 255 5 446
spec 468 1 469
mp 254 446 470
imp 230 467
spec 315 5 446
spec 472 1 473
mp 314 471 474
intro 475
gen 476
gen 477
mp 436 459 478
intro 479
= 5 0
imp 481 80
= 8 108
imp 483 80
all 484
imp 485 80
= 17 1
imp 486 487
imp 117 488
spec 210 5 446
spec 489 1 490
imp 188 117
imp 230 492
spec 362 5 446
spec 493 1 494
mp 253 495 446
mp 188 496 446
mp 104 491 497
spec 362 1 446
spec 361 5 499
mp 427 500 446
mp 482 501 446
mp 200 498 502
mp 100 446 503
intro 504
= 1 5
= 1 17
refl 5
law 508
subst 507 5 0 446 509
subst 100 0 5 510 446
intro 511
= 48 17
imp 513 80
all 514
imp 515 80
spec 422 5 446
= 56 108
imp 518 80
all 519
imp 520 80
subst 521 1 0 446 446
mp 516 517 522
mp 481 512 523
refl 1
law 525
subst 506 1 5 524 526
mp 100 446 527
intro 528
mp 188 505 529
intro 530
dne 531
mp 100 446 532
intro 533
subst 506 1 0 446 526
subst 487 0 1 535 446
intro 536
spec 422 1 446
subst 427 5 0 446 446
mp 421 538 539
mp 187 537 540
mp 100 446 541
intro 542
mp 482 534 543
intro 544
dne 545
intro 546
intro 547
gen 548
gen 549
mp 431 480 550
intro 551
spec 49 1 446
* 0 5
= 1 554
refl 48
law 556
subst 555 48 5 446 557
subst 487 48 0 553 558
mp 481 446 559
intro 560
gen 561
mp 420 446 562
intro 563
dne 564
intro 565
gen 566
mp 423 552 567
intro 568
* 108 17
+ 570 5
* 108 0
+ 571 572
+ 5 218
= 573 574
imp 575 80
all 576
imp 577 80
spec 412 0 446
+ 66 1
* 17 0
+ 580 581
+ 1 66
= 582 583
spec 576 5 446
= 573 1
* 5 17
+ 1 587
+ 5 570
= 1 589
= 589 8
* 1 108
= 218 592
spec 63 17 446
spec 593 5 594
refl 583
law 596
subst 591 66 587 595 597
subst 590 583 588 598 597
+ 588 0
add0 588
law 601
+ 588 581
* 17 108
+ 5 604
+ 605 572
+ 605 1
= 606 607
mul0 17
law 609
refl 603
law 611
subst 608 581 0 610 612
+ 1 572
= 573 614
= 571 1
+ 587 1
+ 604 1
+ 1 604
= 618 619
spec 15 587 446
spec 620 1 621
= 571 13
refl 580
law 624
subst 623 66 587 595 625
subst 616 617 588 622 626
refl 582
law 628
subst 615 580 588 627 629
subst 586 603 600 613 630
subst 586 600 588 602 631
subst 586 588 583 599 632
mp 584 585 633
intro 634
mp 578 579 635
intro 636
gen 637
gen 638
gen 639
mp 417 569 640
intro 641
+ 17 262
= 271 643
imp 644 80
all 645
imp 646 80
imp 647 80
all 648
imp 649 80
s 108
+ 651 1
+ 5 123
= 652 653
imp 654 80
all 655
imp 656 80
imp 657 117
imp 650 658
v n6
* 660 5
+ 108 661
* 660 1
+ 17 663
= 662 664
imp 665 80
all 666
imp 667 80
imp 668 80
all 669
imp 670 80
+ 5 258
= 165 672
imp 673 80
all 674
imp 675 80
imp 676 104
imp 671 677
all 678
spec 389 17 446
spec 679 5 680
spec 659 1 681
mp 295 682 446
= 109 381
imp 684 80
all 685
imp 686 80
= 652 123
imp 688 80
all 689
imp 690 80
= 124 5
imp 692 80
all 693
imp 694 80
= 652 5
imp 696 80
all 697
imp 698 80
imp 695 699
imp 691 700
s 123
+ 702 1
= 703 17
imp 704 80
all 705
imp 706 80
= 703 5
imp 708 80
all 709
imp 710 80
imp 104 711
imp 707 712
all 713
spec 121 6 446
spec 714 17 715
spec 701 42 716
mp 394 717 446
= 25 42
spec 685 1 446
+ 1 108
= 109 721
spec 15 17 446
spec 722 1 723
mp 719 720 724
intro 725
mp 687 718 726
mp 385 683 727
mp 104 491 728
= 7 261
imp 730 80
all 731
imp 732 80
+ 108 259
= 734 643
imp 735 80
all 736
imp 737 80
imp 738 80
all 739
imp 740 80
= 165 653
imp 742 80
all 743
imp 744 80
imp 745 104
imp 741 746
spec 679 1 680
spec 747 5 748
+ 17 259
+ 123 262
= 750 751
imp 752 80
all 753
imp 754 80
imp 755 80
all 756
imp 757 80
imp 650 758
+ 17 661
+ 108 663
= 760 761
imp 762 80
all 763
imp 764 80
imp 765 80
all 766
imp 767 80
imp 671 768
all 769
spec 307 17 446
spec 770 5 771
spec 759 1 772
mp 295 773 446
mp 304 749 774
= 109 261
imp 776 80
all 777
imp 778 80
= 165 123
imp 780 80
all 781
imp 782 80
imp 695 182
imp 783 784
+ 5 17
= 652 17
imp 787 80
all 788
imp 789 80
imp 104 699
imp 790 791
all 792
spec 121 189 446
spec 793 17 794
spec 785 786 795
mp 398 796 446
= 18 786
spec 777 5 446
spec 722 5 723
mp 798 799 800
intro 801
mp 779 797 802
mp 733 775 803
mp 200 729 804
intro 805
intro 806
intro 807
gen 808
gen 809
gen 810
mp 404 642 811
intro 812
= 165 17
imp 814 80
all 815
imp 816 80
spec 177 5 446
+ 381 1
= 819 17
imp 820 80
all 821
imp 822 80
= 652 257
imp 824 80
all 825
imp 826 80
+ 257 1
= 828 5
imp 829 80
all 830
imp 831 80
imp 832 699
imp 827 833
spec 714 42 715
spec 834 5 835
mp 385 836 446
imp 182 832
imp 741 838
+ 17 258
+ 840 1
= 841 5
imp 842 80
all 843
imp 844 80
imp 182 845
imp 671 846
all 847
spec 372 17 446
spec 848 1 849
spec 839 5 850
mp 304 851 774
imp 117 80
imp 853 398
spec 379 5 446
spec 854 1 855
mp 196 856 446
mp 377 852 857
mp 823 837 858
mp 817 818 859
intro 860
dne 861
intro 862
intro 863
gen 864
gen 865
gen 866
mp 390 813 867
intro 868
imp 506 80
spec 206 1 446
spec 205 5 871
imp 853 486
spec 202 5 446
spec 873 1 874
mp 196 875 446
mp 200 872 876
imp 487 117
spec 106 5 446
spec 878 1 879
subst 506 1 5 446 526
mp 100 880 881
mp 104 446 882
intro 883
mp 870 877 884
intro 885
gen 886
gen 887
mp 380 869 888
intro 889
= 25 164
imp 891 80
all 892
imp 893 80
= 109 651
imp 895 80
all 896
imp 897 80
imp 699 117
imp 898 899
= 124 17
imp 901 80
all 902
imp 903 80
imp 104 695
imp 904 905
all 906
spec 121 5 446
spec 907 6 908
spec 900 1 909
spec 98 5 446
mp 894 910 911
mp 182 912 446
+ 108 123
+ 914 1
= 915 17
imp 916 80
all 917
imp 918 80
= 155 17
imp 920 80
all 921
imp 922 80
= 915 131
imp 924 80
all 925
imp 926 80
+ 123 258
+ 928 1
= 929 129
imp 930 80
all 931
imp 932 80
= 130 5
imp 934 80
all 935
imp 936 80
= 929 5
imp 938 80
all 939
imp 940 80
imp 937 941
imp 933 942
+ 258 660
+ 944 1
= 945 17
imp 946 80
all 947
imp 948 80
= 945 5
imp 950 80
all 951
imp 952 80
imp 104 953
imp 949 954
all 955
spec 121 261 446
spec 956 25 957
spec 943 5 958
= 109 108
imp 960 80
all 961
imp 962 80
= 124 123
imp 964 80
all 965
imp 966 80
+ 258 1
= 968 5
imp 969 80
all 970
imp 971 80
+ 123 5
= 929 973
imp 974 80
all 975
imp 976 80
imp 972 977
imp 967 978
= 968 258
imp 980 80
all 981
imp 982 80
+ 258 17
+ 984 1
+ 258 5
= 985 986
imp 987 80
all 988
imp 989 80
imp 104 990
imp 983 991
all 992
+ 660 1
= 994 108
imp 995 80
all 996
imp 997 80
+ 660 17
+ 999 1
= 1000 131
imp 1001 80
all 1002
imp 1003 80
imp 104 1004
imp 998 1005
all 1006
all 1007
spec 140 17 446
spec 1008 17 1009
spec 993 108 1010
spec 979 1 1011
spec 88 17 446
mp 963 1012 1013
= 262 5
imp 1015 80
all 1016
imp 1017 80
imp 188 972
imp 1018 1019
spec 362 108 446
spec 1020 1 1021
+ 129 262
= 271 1023
imp 1024 80
all 1025
imp 1026 80
imp 1027 80
all 1028
imp 1029 80
imp 1030 337
imp 337 1030
imp 1032 80
imp 1031 1033
+ 258 661
+ 984 663
= 1035 1036
imp 1037 80
all 1038
imp 1039 80
imp 1040 80
all 1041
imp 1042 80
imp 1043 1018
imp 1018 1043
imp 1045 80
imp 1044 1046
imp 1047 80
v n7
* 1049 5
+ 108 1050
* 1049 1
+ 317 1052
= 1051 1053
imp 1054 80
all 1055
imp 1056 80
imp 1057 80
all 1058
imp 1059 80
= 663 5
imp 1061 80
all 1062
imp 1063 80
imp 1060 1064
imp 1064 1060
imp 1066 80
imp 1065 1067
imp 1068 80
all 1069
spec 332 108 446
spec 1070 17 1071
spec 1048 1 1072
mp 1031 446 446
intro 1074
intro 1075
mp 1034 1073 1076
intro 1077
dne 1078
= 1035 664
imp 1080 80
all 1081
imp 1082 80
imp 1083 80
all 1084
imp 1085 80
= 1 131
refl 25
law 1088
subst 1087 25 5 446 1089
subst 1086 5 25 1090 446
mp 1030 1079 1091
mp 337 1022 1092
mp 188 1093 446
mp 695 1014 1094
mp 927 959 1095
= 131 1
imp 1097 937
spec 106 25 446
spec 1098 5 1099
mp 101 1100 446
mp 923 1096 1101
intro 1102
= 108 1
imp 1104 80
imp 711 1105
spec 185 17 446
spec 1106 5 1107
mp 790 1108 446
+ 17 0
+ 108 0
= 1111 1
= 1111 109
refl 1110
law 1114
subst 1113 0 1 535 1115
subst 1112 25 5 446 1116
= 1 1111
add0 17
law 1119
subst 1118 1110 17 1120 1115
subst 1104 1110 5 1117 1121
mp 37 1109 1122
intro 1123
mp 188 1103 1124
mp 919 446 1125
intro 1126
gen 1127
mp 103 913 1128
intro 1129
dne 1130
intro 1131
intro 1132
gen 1133
gen 1134
gen 1135
mp 373 890 1136
intro 1137
+ 144 1
= 1139 17
imp 1140 80
all 1141
imp 1142 80
= 109 144
imp 1144 80
all 1145
imp 1146 80
= 124 142
imp 1148 80
all 1149
imp 1150 80
= 143 5
imp 1152 80
all 1153
imp 1154 80
imp 1155 695
imp 1151 1156
= 968 17
imp 1158 80
all 1159
imp 1160 80
imp 104 972
imp 1161 1162
all 1163
spec 121 17 446
spec 1164 67 1165
spec 1157 5 1166
= 124 285
imp 1168 80
all 1169
imp 1170 80
imp 352 1171
spec 358 17 446
spec 1172 1 1173
= 0 1
imp 1175 80
imp 1176 352
imp 93 1177
spec 206 0 446
spec 1178 1 1179
spec 93 1 446
mp 93 1180 1181
refl 0
law 1183
subst 187 0 1 446 1184
mp 187 446 1185
intro 1186
mp 1176 1182 1187
mp 352 1174 1188
mp 1147 1167 1189
= 144 1
imp 1191 1155
spec 106 67 446
spec 1192 5 1193
mp 250 1194 446
mp 1143 1190 1195
intro 1196
= 144 218
refl 67
law 1199
subst 1198 1 0 446 1200
subst 1191 581 0 610 1201
= 1 144
subst 1203 67 5 446 1200
subst 487 67 0 1202 1204
mp 481 446 1205
intro 1206
mp 188 1197 1207
mp 113 446 1208
intro 1209
gen 1210
mp 252 446 1211
intro 1212
dne 1213
intro 1214
intro 1215
gen 1216
gen 1217
mp 363 1138 1218
intro 1219
* 17 51
+ 1221 1
= 1222 66
imp 1223 80
all 1224
imp 1225 80
= 25 1221
imp 1227 80
all 1228
imp 1229 80
* 108 51
= 109 1231
imp 1232 80
all 1233
imp 1234 80
+ 1231 1
= 1236 5
imp 1237 80
all 1238
imp 1239 80
imp 1240 117
imp 1235 1241
* 5 51
spec 907 1243 908
spec 1242 56 1244
= 5 1243
spec 878 1243 879
= 1 1221
spec 53 5 446
refl 1243
law 1250
subst 1248 1243 5 1249 1251
mp 1246 1247 1252
mp 1230 1245 1253
= 25 17
imp 1255 80
all 1256
imp 1257 80
= 1236 144
imp 1259 80
all 1260
imp 1261 80
imp 352 1262
imp 963 1263
= 143 285
imp 1265 80
all 1266
imp 1267 80
imp 104 1268
imp 967 1269
all 1270
= 968 108
imp 1272 80
all 1273
imp 1274 80
* 258 17
+ 1276 1
= 1277 144
imp 1278 80
all 1279
imp 1280 80
imp 104 1281
imp 1275 1282
all 1283
all 1284
spec 153 5 446
spec 1285 5 1286
spec 1271 51 1287
spec 1264 1 1288
spec 88 5 446
mp 1258 1289 1290
mp 352 1291 446
mp 1226 1254 1292
intro 1293
gen 1294
gen 1295
mp 359 1220 1296
intro 1297
intro 1092
mp 338 446 1299
mp 1032 446 446
intro 1301
intro 1302
mp 1034 1073 1303
intro 1304
dne 1305
mp 337 1306 446
subst 1086 25 5 446 1307
intro 1308
mp 339 1300 1309
intro 1310
intro 1311
gen 1312
gen 1313
gen 1314
gen 1315
mp 347 1298 1316
intro 1317
+ 0 262
= 750 1319
imp 1320 80
all 1321
imp 1322 80
imp 1323 80
all 1324
imp 1325 80
imp 1326 337
spec 255 17 446
spec 1327 1 1328
+ 317 285
+ 1111 287
= 1330 1331
imp 1332 80
all 1333
imp 1334 80
imp 1335 80
all 1336
imp 1337 80
+ 261 259
+ 1110 262
= 1339 1340
imp 1341 80
all 1342
imp 1343 80
imp 1344 80
all 1345
imp 1346 80
= 734 1319
imp 1348 80
all 1349
imp 1350 80
imp 1351 80
all 1352
imp 1353 80
imp 1347 1354
+ 257 661
+ 261 663
= 1356 1357
imp 1358 80
all 1359
imp 1360 80
imp 1361 80
all 1362
imp 1363 80
+ 123 661
= 1365 761
imp 1366 80
all 1367
imp 1368 80
imp 1369 80
all 1370
imp 1371 80
imp 1364 1372
all 1373
+ 257 1050
+ 261 1052
= 1375 1376
imp 1377 80
all 1378
imp 1379 80
imp 1380 80
all 1381
imp 1382 80
+ 123 1050
+ 108 1052
= 1384 1385
imp 1386 80
all 1387
imp 1388 80
imp 1389 80
all 1390
imp 1391 80
imp 1383 1392
all 1393
all 1394
spec 283 17 446
spec 1395 1 1396
spec 1374 0 1397
spec 1355 5 1398
+ 123 108
+ 1400 259
= 1401 643
imp 1402 80
all 1403
imp 1404 80
imp 1405 80
all 1406
imp 1407 80
+ 5 0
= 1 1110
add0 5
law 1411
refl 1409
law 1413
subst 1410 1409 5 1412 1414
refl 8
law 1416
spec 759 8 772
mp 325 1418 446
subst 758 8 8 1417 1419
subst 1408 5 1409 1415 1420
mp 1338 1399 1421
mp 467 1329 1422
intro 1423
mp 326 446 1424
= 1330 297
imp 1426 80
all 1427
imp 1428 80
imp 1429 80
all 1430
imp 1431 80
+ 1400 262
= 750 1433
imp 1434 80
all 1435
imp 1436 80
imp 1437 80
all 1438
imp 1439 80
imp 1408 1440
spec 770 8 771
spec 1441 5 1442
+ 123 0
+ 1444 262
= 750 1445
imp 1446 80
all 1447
imp 1448 80
imp 1449 80
all 1450
imp 1451 80
imp 1354 1347
imp 1372 1364
all 1454
imp 1392 1383
all 1456
all 1457
spec 312 17 446
spec 1458 1 1459
spec 1455 0 1460
spec 1453 5 1461
imp 337 1326
spec 315 17 446
spec 1463 1 1464
mp 230 1465 446
mp 467 1462 1466
subst 1452 8 8 1417 1467
subst 1408 1409 5 1412 1468
mp 1432 1443 1469
intro 1470
mp 327 1425 1471
intro 1472
gen 1473
gen 1474
gen 1475
mp 333 1318 1476
intro 1477
= 286 460
imp 1479 80
all 1480
imp 1481 80
imp 1482 80
all 1483
imp 1484 80
+ 17 572
= 1486 242
imp 1487 80
all 1488
imp 1489 80
spec 1483 0 446
+ 5 581
+ 0 67
= 1492 1493
spec 1488 1 446
= 1486 1
* 1 17
+ 0 144
= 1 1498
= 1498 1
+ 0 1497
spec 3 1497 446
= 1498 2
spec 593 1 594
refl 1493
law 1505
subst 1503 67 1497 1504 1506
subst 1500 1501 1497 1502 1507
subst 1499 1493 1497 1508 1506
subst 1191 1497 1493 1509 1504
subst 487 67 1493 1510 1204
= 1486 25
refl 1492
law 1513
subst 1512 581 0 610 1514
subst 1496 1409 5 1412 1515
subst 1496 5 1493 1511 1516
mp 1494 1495 1517
intro 1518
mp 1490 1491 1519
intro 1520
mp 1485 446 1521
intro 1522
gen 1523
mp 252 446 1524
intro 1525
dne 1526
intro 1527
gen 1528
gen 1529
mp 316 1478 1530
intro 1531
+ 108 258
+ 1533 661
+ 914 663
= 1534 1535
imp 1536 80
all 1537
imp 1538 80
imp 1539 80
all 1540
imp 1541 80
+ 123 660
+ 1543 1050
+ 928 1052
= 1544 1545
imp 1546 80
all 1547
imp 1548 80
imp 1549 80
all 1550
imp 1551 80
* 660 17
+ 1533 1553
= 1554 1535
imp 1555 80
all 1556
imp 1557 80
spec 1550 5 446
spec 1556 1 446
= 1554 1
+ 17 271
+ 258 1553
+ 108 1563
= 1564 1
+ 17 272
+ 108 1365
= 1567 1
* 1 258
+ 1569 261
+ 914 661
= 1 1571
= 1571 1
+ 261 1569
* 5 660
+ 914 1575
= 1576 1
+ 1569 108
+ 17 1578
+ 1575 1
+ 108 1580
+ 1575 109
= 1581 1582
+ 123 8
+ 5 124
= 1584 1585
all 1586
spec 34 17 446
spec 1587 1569 1588
spec 1583 108 1589
+ 108 1569
+ 17 1591
+ 123 1575
+ 108 1593
= 1594 109
+ 1 123
= 124 1596
spec 15 108 446
spec 1597 1569 1598
refl 1592
law 1600
subst 1595 1591 1578 1599 1601
+ 108 124
= 915 1603
+ 973 1
= 1605 1584
all 1606
spec 23 17 446
spec 1607 108 1608
spec 1604 1569 1609
subst 1577 1592 1579 1602 1610
subst 1577 1579 1570 1590 1611
= 1571 915
* 1 660
= 663 1614
spec 63 258 446
spec 1615 1 1616
refl 263
law 1618
subst 1613 262 1569 1617 1619
subst 1573 1574 1570 1612 1620
subst 1572 263 1570 1621 1619
= 1567 109
= 1365 1
= 1365 124
refl 272
law 1626
subst 1625 262 1569 1617 1627
subst 1624 1591 1578 1599 1628
refl 1566
law 1630
subst 1623 272 1578 1629 1631
subst 1568 1579 1570 1590 1632
subst 1568 1570 263 1622 1633
= 1564 109
refl 1562
law 1636
subst 1635 271 272 446 1637
subst 1565 1566 263 1634 1638
* 5 258
+ 1640 257
= 1 1564
+ 1640 123
+ 17 1643
* 17 660
+ 1645 1
+ 108 1646
+ 1645 109
= 1647 1648
spec 1587 1640 1588
spec 1649 123 1650
= 1563 1
+ 123 1640
+ 1 258
= 968 1654
spec 15 123 446
spec 1655 1640 1656
= 1563 968
spec 1615 5 1616
refl 271
law 1660
subst 1658 259 1640 1659 1661
subst 1652 1653 1643 1657 1662
subst 1635 271 1643 1663 1637
subst 1565 1644 1641 1651 1664
subst 1642 1562 1641 1665 1637
+ 257 1640
+ 1533 1645
= 1668 1
+ 17 1653
+ 258 1645
+ 108 1671
= 1672 109
refl 1670
law 1674
subst 1673 1653 1643 1657 1675
+ 1533 1
+ 108 968
= 1677 1678
spec 1607 123 1608
spec 1679 1640 1680
subst 1669 1670 1644 1676 1681
subst 1669 1644 1641 1651 1682
= 1554 1677
refl 260
law 1685
subst 1684 259 1640 1659 1686
subst 1561 1667 1641 1683 1687
subst 1561 1641 1562 1666 1688
subst 1561 1562 263 1639 1689
mp 264 1560 1690
intro 1691
mp 1558 1559 1692
intro 1693
mp 1552 446 1694
intro 1695
gen 1696
mp 275 446 1697
intro 1698
dne 1699
mp 1542 446 1700
intro 1701
gen 1702
mp 278 446 1703
intro 1704
dne 1705
intro 1706
gen 1707
gen 1708
gen 1709
gen 1710
mp 313 1532 1711
intro 1712
= 734 751
imp 1714 80
all 1715
imp 1716 80
imp 1717 80
all 1718
imp 1719 80
+ 258 663
= 1365 1721
imp 1722 80
all 1723
imp 1724 80
imp 1725 80
all 1726
imp 1727 80
spec 1726 1 446
= 288 286
spec 1715 5 446
+ 123 1276
= 1 1732
refl 286
law 1734
subst 1733 286 288 446 1735
mp 1730 1731 1736
intro 1737
mp 1717 1729 1738
intro 1739
mp 1728 446 1740
intro 1741
gen 1742
mp 291 446 1743
intro 1744
dne 1745
mp 1720 446 1746
intro 1747
gen 1748
mp 294 446 1749
intro 1750
dne 1751
intro 1752
gen 1753
gen 1754
gen 1755
mp 308 1713 1756
intro 1757
+ 123 663
= 1035 1759
imp 1760 80
all 1761
imp 1762 80
imp 1763 80
all 1764
imp 1765 80
+ 660 1050
+ 258 1052
= 1767 1768
imp 1769 80
all 1770
imp 1771 80
imp 1772 80
all 1773
imp 1774 80
= 1563 1759
imp 1776 80
all 1777
imp 1778 80
spec 1773 5 446
spec 1777 1 446
= 1562 1566
+ 1 1563
+ 1 1365
= 1783 1784
= 1563 1365
imp 1785 1786
* 1049 108
+ 660 1788
+ 1 1789
= 1790 13
= 1789 5
imp 1791 1792
all 1793
spec 46 271 446
spec 1794 272 1795
spec 1787 17 1796
= 1 1567
subst 1798 1566 1570 1633 1631
subst 1573 1570 1566 1799 1621
subst 1561 263 1566 1800 446
= 1 1554
subst 1802 260 1641 1688 1686
subst 1565 1641 260 1803 1665
subst 1565 260 1566 1801 1804
mp 1782 1797 1805
mp 273 1781 1806
intro 1807
mp 1779 1780 1808
intro 1809
mp 1775 446 1810
intro 1811
gen 1812
mp 266 446 1813
intro 1814
dne 1815
mp 1766 446 1816
intro 1817
gen 1818
mp 269 446 1819
intro 1820
dne 1821
intro 1822
gen 1823
gen 1824
gen 1825
gen 1826
mp 284 1758 1827
intro 1828
= 287 108
imp 1830 80
all 1831
imp 1832 80
+ 108 142
= 287 1834
imp 1835 80
all 1836
imp 1837 80
= 287 142
imp 1839 80
all 1840
imp 1841 80
= 262 973
imp 1843 80
all 1844
imp 1845 80
= 262 123
imp 1847 80
all 1848
imp 1849 80
imp 1846 1850
imp 1018 1851
= 663 18
imp 1853 80
all 1854
imp 1855 80
= 663 17
imp 1857 80
all 1858
imp 1859 80
imp 1856 1860
imp 1064 1861
all 1862
spec 239 108 446
spec 1863 17 1864
spec 1852 144 1865
= 144 144
spec 1840 5 446
refl 144
law 1869
mp 1867 1868 1870
intro 1871
mp 1842 1866 1872
= 218 241
spec 1836 1 446
= 285 1
= 1 1834
refl 241
law 1878
subst 1877 241 242 446 1879
+ 0 285
= 1 1881
= 1881 1
+ 0 592
spec 3 592 446
= 1881 2
* 1 123
= 287 1887
spec 63 108 446
spec 1888 1 1889
refl 242
law 1891
subst 1886 218 592 1890 1892
subst 1883 1884 592 1885 1893
subst 1882 242 592 1894 1892
subst 1876 592 242 1895 1890
subst 1876 242 241 1880 1896
mp 1874 1875 1897
intro 1898
mp 1838 1873 1899
mp 1833 446 1900
intro 1901
gen 1902
mp 245 446 1903
intro 1904
dne 1905
mp 222 446 1906
intro 1907
gen 1908
mp 248 446 1909
intro 1910
dne 1911
intro 1912
gen 1913
gen 1914
mp 256 1829 1915
intro 1916
= 218 786
imp 1918 80
all 1919
imp 1920 80
= 287 17
imp 1922 80
all 1923
imp 1924 80
= 287 18
imp 1926 80
all 1927
imp 1928 80
imp 1929 337
imp 1925 1930
= 262 17
imp 1932 80
all 1933
imp 1934 80
= 262 18
imp 1936 80
all 1937
imp 1938 80
imp 1939 1018
imp 1935 1940
all 1941
spec 234 17 446
spec 1942 1 1943
spec 1931 5 1944
mp 230 1945 446
spec 15 5 446
spec 719 1 1947
subst 337 8 13 1948 446
mp 1921 1946 1949
intro 1950
intro 1951
gen 1952
gen 1953
gen 1954
mp 240 1917 1955
intro 1956
= 287 317
imp 1958 80
all 1959
= 262 108
imp 1961 80
all 1962
imp 1963 80
+ 1400 1
= 1965 123
imp 1966 80
all 1967
imp 1968 80
= 17 0
= 1 108
refl 17
law 1972
subst 1971 17 0 446 1973
spec 83 123 446
subst 1064 0 17 1974 1975
intro 1976
= 109 0
imp 1978 80
all 1979
imp 1980 80
spec 216 17 446
+ 0 123
= 915 1983
imp 1984 80
all 1985
imp 1986 80
+ 0 5
= 1605 1988
imp 1989 80
all 1990
imp 1991 80
= 124 0
imp 1993 80
all 1994
imp 1995 80
imp 1992 1996
+ 986 1
= 1998 18
imp 1999 80
all 2000
imp 2001 80
imp 2002 1161
all 2003
spec 162 17 446
spec 2004 0 2005
spec 1997 108 2006
= 1965 1983
imp 2008 80
all 2009
imp 2010 80
= 915 1400
imp 2012 80
all 2013
imp 2014 80
+ 258 123
= 929 2016
imp 2017 80
all 2018
imp 2019 80
+ 2016 1
= 2021 5
imp 2022 80
all 2023
imp 2024 80
imp 2025 941
imp 2020 2026
+ 0 108
spec 956 317 957
spec 2027 2028 2029
= 261 317
= 914 1
imp 2032 941
spec 106 261 446
spec 2033 317 2034
= 1 1400
spec 1597 17 1598
refl 317
law 2038
subst 2036 317 261 2037 2039
mp 2031 2035 2040
mp 2015 2030 2041
= 124 1983
imp 2043 80
all 2044
imp 2045 80
= 2021 258
imp 2047 80
all 2048
imp 2049 80
imp 972 2025
imp 2050 2051
+ 660 258
+ 2053 1
= 2054 17
imp 2055 80
all 2056
imp 2057 80
= 2054 5
imp 2059 80
all 2060
imp 2061 80
imp 104 2062
imp 2058 2063
all 2064
spec 121 317 446
spec 2065 108 2066
spec 2052 2028 2067
mp 1969 2068 446
= 108 2028
= 123 1
imp 2071 972
spec 106 108 446
spec 2072 2028 2073
= 1 1983
spec 3 108 446
refl 2028
law 2077
subst 2075 2028 108 2076 2078
mp 2070 2074 2079
mp 2046 2069 2080
mp 2011 2042 2081
mp 1987 2007 2082
mp 1981 1982 2083
mp 1970 1977 2084
intro 2085
+ 259 1
= 2087 123
imp 2088 80
all 2089
imp 2090 80
= 1965 259
imp 2092 80
all 2093
imp 2094 80
= 2021 1553
imp 2096 80
all 2097
imp 2098 80
+ 1553 1
= 2100 5
imp 2101 80
all 2102
imp 2103 80
imp 2104 2025
imp 2099 2105
spec 2065 287 2066
spec 2106 108 2107
= 317 287
= 1400 1
imp 2110 2025
spec 106 317 446
spec 2111 287 2112
= 1 259
refl 287
law 2115
subst 2114 287 317 446 2116
mp 2109 2113 2117
mp 2095 2108 2118
= 1277 123
imp 2120 80
all 2121
imp 2122 80
= 2087 1276
imp 2124 80
all 2125
imp 2126 80
* 660 108
= 2100 2128
imp 2129 80
all 2130
imp 2131 80
+ 2128 1
= 2133 5
imp 2134 80
all 2135
imp 2136 80
imp 2137 2104
imp 2132 2138
+ 1788 1
= 2140 17
imp 2141 80
all 2142
imp 2143 80
= 2140 5
imp 2145 80
all 2146
imp 2147 80
imp 104 2148
imp 2144 2149
all 2150
spec 121 287 446
spec 2151 285 2152
spec 2139 108 2153
= 994 660
imp 2155 80
all 2156
imp 2157 80
= 2100 661
imp 2159 80
all 2160
imp 2161 80
imp 104 2162
imp 2158 2163
+ 1049 1
= 2165 1049
imp 2166 80
all 2167
imp 2168 80
* 1049 17
+ 2170 1
= 2171 1050
imp 2172 80
all 2173
imp 2174 80
imp 104 2175
imp 2169 2176
all 2177
v n8
+ 2179 1
= 2180 108
imp 2181 80
all 2182
imp 2183 80
* 2179 17
+ 2185 1
= 2186 144
imp 2187 80
all 2188
imp 2189 80
imp 104 2190
imp 2184 2191
all 2192
all 2193
spec 153 123 446
spec 2194 123 2195
spec 2178 1 2196
spec 2164 5 2197
spec 88 123 446
mp 983 2198 2199
mp 200 2200 876
mp 2127 2154 2201
= 285 108
= 1276 1
imp 2204 2137
spec 106 285 446
spec 2205 108 2206
mp 2203 2207 446
mp 2123 2202 2208
mp 2091 2119 2209
mp 1969 2086 2210
mp 1964 446 2211
intro 2212
= 663 123
imp 2214 80
all 2215
imp 2216 80
spec 2215 1 446
= 751 1400
+ 1 661
= 2220 1596
= 661 123
imp 2221 2222
+ 1 2170
= 2224 13
= 2170 5
imp 2225 2226
all 2227
spec 46 262 446
spec 2228 108 2229
spec 2223 123 2230
= 1035 1
+ 1276 262
+ 2128 661
= 2234 1
* 258 25
* 660 131
= 2237 1
= 2237 663
refl 2236
law 2240
subst 2239 25 5 446 2241
subst 2238 259 1400 446 2242
= 1 2237
* 660 109
+ 2128 663
= 2245 2246
* 1049 8
+ 1050 1052
= 2248 2249
all 2250
spec 71 258 446
spec 2251 17 2252
spec 2247 1 2253
subst 2244 2236 2233 2254 2241
subst 2235 2236 1400 2243 2255
= 1035 2220
= 1 2128
refl 1276
law 2259
subst 2258 1276 123 446 2260
refl 751
law 2262
subst 2257 123 1276 2261 2263
subst 2232 2233 1400 2256 2264
mp 2219 2231 2265
mp 1961 2218 2266
intro 2267
mp 2217 446 2268
intro 2269
gen 2270
mp 103 446 2271
intro 2272
dne 2273
mp 1964 446 2274
intro 2275
mp 196 2213 2276
intro 2277
dne 2278
mp 1964 446 2279
intro 2280
gen 2281
mp 1960 446 2282
intro 2283
dne 2284
mp 1925 446 2285
intro 2286
gen 2287
mp 221 446 2288
intro 2289
dne 2290
intro 2291
intro 2292
gen 2293
gen 2294
gen 2295
mp 235 1957 2296
intro 2297
spec 210 1 446
spec 209 0 2299
mp 215 2300 446
mp 93 2301 1181
intro 2302
gen 2303
mp 217 2298 2304
intro 2305
spec 714 1 715
spec 792 5 2307
imp 487 80
imp 2309 699
imp 117 2310
spec 206 5 446
spec 2311 1 2312
mp 104 2313 446
mp 183 2314 446
mp 182 2308 2315
mp 200 2316 446
mp 817 818 2317
intro 2318
dne 2319
intro 2320
intro 2321
gen 2322
gen 2323
mp 211 2306 2324
intro 2325
spec 194 1 446
mp 188 2327 446
= 703 108
imp 2329 80
all 2330
imp 2331 80
spec 2330 1 446
+ 702 5
= 2334 1
= 1 129
refl 131
law 2337
subst 2336 131 17 446 2338
subst 1971 17 131 2339 1973
= 2334 124
subst 507 5 189 446 509
+ 51 721
+ 108 189
+ 123 6
= 1 2345
= 2345 1
+ 108 348
+ 51 5
+ 123 2349
= 2350 1
+ 51 109
+ 51 973
= 2353 348
spec 1597 1 1598
refl 2352
law 2356
subst 2354 109 721 2355 2357
+ 123 348
+ 51 124
= 2359 2360
+ 258 8
+ 5 968
= 2362 2363
all 2364
spec 34 108 446
spec 2365 51 2366
spec 2361 1 2367
subst 2351 2352 2343 2358 2368
= 2345 124
= 6 1
+ 1 51
spec 15 1 446
spec 14 51 2373
+ 5 51
= 1 2375
= 2375 1
+ 1 0
s 2378
s 1409
= 2380 189
add0 1
law 2382
refl 2379
law 2384
subst 2381 2378 1 2383 2385
addS 1 0
law 2387
subst 2377 2379 189 2386 2388
refl 2372
law 2390
subst 2376 2372 189 2389 2391
subst 2371 2372 348 2374 2392
refl 2344
law 2394
subst 2370 189 348 2393 2395
subst 2347 2348 2343 2369 2396
subst 2346 2344 2343 2397 2395
+ 51 108
+ 2399 1
+ 51 123
+ 2401 5
= 2402 1
+ 2401 1
= 2404 2360
+ 2349 1
+ 51 8
= 2406 2407
all 2408
spec 23 51 446
spec 2409 108 2410
spec 2405 1 2411
subst 2403 2352 2343 2358 2412
= 2334 13
= 702 1
+ 108 51
spec 1597 51 1598
+ 123 51
= 1 2418
= 2418 1
s 1111
s 1444
= 2422 189
add0 108
law 2424
refl 2421
law 2426
subst 2423 1111 108 2425 2427
addS 108 0
law 2429
subst 2420 2421 651 2428 2430
refl 2416
law 2432
subst 2419 2416 651 2431 2433
subst 2415 2416 2399 2417 2434
refl 652
law 2436
subst 2414 651 2399 2435 2437
subst 2335 2400 2343 2413 2438
subst 2335 2343 2344 2398 2439
subst 2341 189 5 2342 2440
subst 2335 131 17 2340 2441
mp 787 2333 2442
intro 2443
mp 2332 446 2444
intro 2445
gen 2446
mp 192 2328 2447
intro 2448
dne 2449
mp 790 446 2450
intro 2451
= 108 109
subst 2453 0 1 535 1121
subst 1104 25 5 446 2454
mp 37 446 2455
intro 2456
dne 2457
mp 790 446 2458
intro 2459
mp 188 2452 2460
intro 2461
dne 2462
mp 790 446 2463
intro 2464
gen 2465
mp 103 446 2466
intro 2467
dne 2468
intro 2469
intro 2470
gen 2471
gen 2472
mp 207 2326 2473
intro 2474
imp 182 80
= 8 164
imp 2477 80
all 2478
imp 2479 80
imp 2476 2480
all 2481
imp 202 2482
all 2483
imp 93 80
imp 2485 215
all 2486
ind 202
mp 93 446 1181
intro 2489
dne 2490
intro 2491
gen 2492
mp 2487 2488 2493
= 25 651
imp 2495 80
all 2496
imp 2497 80
= 8 702
imp 2499 80
all 2500
imp 2501 80
spec 171 1 446
spec 170 17 2503
imp 695 80
= 8 123
imp 2506 80
all 2507
imp 2508 80
imp 2505 2509
spec 2510 1 446
= 703 6
imp 2512 80
all 2513
imp 2514 80
imp 695 2515
spec 171 17 446
spec 2516 1 2517
mp 117 2518 446
subst 711 189 5 2342 2519
mp 790 446 2520
intro 2521
mp 853 2511 2522
mp 486 2504 2523
subst 2502 189 5 2342 2524
mp 2498 446 2525
intro 2526
gen 2527
mp 192 2328 2528
intro 2529
dne 2530
mp 2480 446 2531
intro 2532
= 8 651
imp 2534 80
all 2535
imp 2536 80
spec 93 6 446
subst 2537 0 1 535 2538
mp 2480 446 2539
intro 2540
mp 188 2533 2541
intro 2542
dne 2543
intro 2544
gen 2545
intro 2546
gen 2547
mp 2484 2494 2548
mp 203 2475 2549
intro 2550
= 189 0
imp 2552 80
= 6 189
imp 2554 80
all 2555
imp 2556 80
imp 2553 2557
imp 194 2558
all 2559
= 0 0
imp 2561 80
= 0 189
imp 2563 80
all 2564
imp 2565 80
imp 2562 2566
ind 194
mp 2561 446 1184
intro 2569
dne 2570
intro 2571
mp 2567 2568 2572
= 189 189
spec 2555 1 446
refl 189
law 2576
mp 2574 2575 2577
intro 2578
intro 2579
intro 2580
gen 2581
mp 2560 2573 2582
mp 195 2551 2583
intro 2584
mp 182 2308 446
spec 106 1 446
spec 105 5 2587
subst 507 5 1 446 509
mp 506 2588 2589
mp 200 2586 2590
mp 817 818 2591
intro 2592
intro 2593
gen 2594
gen 2595
mp 186 2585 2596
intro 2597
nz 1
law 2599
+ 5 189
= 2601 1409
+ 1 6
= 2603 2378
= 6 0
imp 2604 2605
+ 1 164
= 2607 13
= 164 5
imp 2608 2609
all 2610
spec 46 189 446
spec 2611 0 2612
spec 2606 5 2613
+ 17 6
= 2615 1
+ 164 5
= 2617 1
subst 2618 5 1409 1415 446
+ 51 13
= 1 2617
+ 51 17
+ 2622 5
= 2623 1
+ 51 18
= 2625 348
refl 2407
law 2627
subst 2626 8 13 1948 2628
+ 2622 1
+ 51 25
= 2630 2631
spec 2409 5 2410
spec 2632 1 2633
subst 2624 2407 2620 2629 2634
= 2617 13
= 164 1
spec 719 51 1947
+ 17 51
= 1 2639
= 2639 1
s 1110
= 2642 189
refl 2380
law 2644
subst 2643 1409 5 1412 2645
addS 5 0
law 2647
subst 2641 2380 6 2646 2648
refl 2375
law 2650
subst 2640 2375 6 2649 2651
subst 2637 2375 2349 2638 2652
refl 7
law 2654
subst 2636 6 2349 2653 2655
subst 2618 2406 2620 2635 2656
subst 2621 7 2620 2657 2655
+ 5 348
+ 17 2349
= 2660 1
+ 17 348
= 2662 2631
+ 108 8
+ 5 109
= 2664 2665
all 2666
spec 34 5 446
spec 2667 51 2668
spec 2663 1 2669
subst 2661 2407 2620 2629 2670
= 2615 25
refl 2601
law 2673
subst 2672 189 348 2393 2674
subst 2616 2659 2620 2671 2675
subst 2616 2620 7 2658 2676
subst 2616 7 1409 2619 2677
mp 2602 2614 2678
mp 2552 2600 2679
mp 80 446 2680
intro 2681
gen 2682
mp 175 446 2683
intro 2684
dne 2685
intro 2686
gen 2687
mp 178 2598 2688
intro 2689
= 652 164
imp 2691 80
all 2692
imp 2693 80
spec 2692 1 446
+ 651 5
= 2696 189
subst 507 5 25 1090 509
= 2696 1
+ 51 42
s 25
s 131
= 1 2702
= 2702 1
+ 42 51
+ 381 51
= 2706 1
+ 1 2622
= 2659 2407
spec 34 1 446
spec 33 51 2710
spec 2709 17 2711
+ 1 2639
+ 5 2416
= 2714 8
spec 722 51 723
refl 2713
law 2717
subst 2715 2639 2622 2716 2718
= 819 2665
spec 23 1 446
spec 22 17 2721
spec 2720 51 2722
subst 2707 2713 2708 2719 2723
subst 2707 2708 2700 2712 2724
s 42
= 1 2706
+ 42 0
s 2728
+ 381 0
s 2730
= 2731 189
add0 42
law 2733
refl 2729
law 2735
subst 2732 2728 42 2734 2736
addS 42 0
law 2738
subst 2707 2729 2726 2737 2739
refl 2705
law 2741
subst 2727 2705 2726 2740 2742
= 2702 189
refl 2701
law 2745
subst 2744 25 42 724 2746
subst 2704 2726 2705 2743 2747
subst 2704 2705 2700 2725 2748
subst 2703 2701 2700 2749 2746
+ 2399 5
= 2751 1
+ 51 131
= 2753 348
refl 2631
law 2755
subst 2754 25 42 724 2756
= 2400 2352
spec 2409 17 2410
spec 2758 1 2759
subst 2752 2631 2700 2757 2760
= 2696 13
= 651 1
= 1 2416
= 2416 1
= 2421 189
refl 2642
law 2767
subst 2766 1110 17 1120 2768
addS 17 0
law 2770
subst 2765 2642 164 2769 2771
refl 2639
law 2773
subst 2764 2639 164 2772 2774
subst 2763 2639 2622 2716 2775
refl 165
law 2777
subst 2762 164 2622 2776 2778
subst 2699 2630 2700 2761 2779
subst 2699 2700 2701 2750 2780
subst 2697 25 5 2698 2781
mp 166 2695 2782
intro 2783
mp 2694 446 2784
intro 2785
gen 2786
mp 103 446 2787
intro 2788
dne 2789
intro 2790
gen 2791
gen 2792
mp 172 2690 2793
intro 2794
spec 126 1 446
+ 109 5
= 2797 18
= 1605 109
= 973 108
imp 2799 2800
= 985 8
= 984 5
imp 2802 2803
all 2804
spec 40 109 446
spec 2805 17 2806
spec 2801 5 2807
+ 973 17
= 2809 1
+ 1 381
+ 129 5
= 1 2812
= 2812 1
+ 257 5
= 2815 1
+ 5 721
spec 2667 1 2668
spec 32 108 2818
+ 17 973
= 2820 25
refl 2665
law 2822
subst 2821 109 721 2355 2823
+ 17 124
= 828 2825
= 155 2664
all 2827
spec 23 5 446
spec 2828 108 2829
spec 2826 1 2830
subst 2816 2665 2817 2824 2831
subst 2816 2817 2811 2819 2832
= 2812 13
spec 1597 5 1598
refl 155
law 2836
subst 2834 131 381 2835 2837
subst 2814 819 2811 2833 2838
subst 2813 155 2811 2839 2837
+ 721 5
+ 653 17
= 2842 1
+ 1 131
+ 5 129
= 2845 8
refl 2844
law 2847
subst 2846 131 381 2835 2848
+ 653 1
= 2850 1585
spec 22 108 2721
spec 2851 5 2852
subst 2843 2844 2811 2849 2853
= 2809 42
refl 2797
law 2856
subst 2855 109 721 2355 2857
subst 2810 2841 2811 2854 2858
subst 2810 2811 155 2840 2859
subst 2810 155 18 446 2860
mp 2798 2808 2861
mp 110 2796 2862
intro 2863
mp 128 446 2864
intro 2865
gen 2866
mp 158 446 2867
intro 2868
dne 2869
intro 2870
gen 2871
gen 2872
gen 2873
mp 163 2795 2874
intro 2875
* 258 108
+ 2877 1
= 2878 142
imp 2879 80
all 2880
imp 2881 80
* 660 123
+ 2883 1
= 2884 2877
imp 2885 80
all 2886
imp 2887 80
* 5 108
+ 2889 287
+ 2877 2890
= 2891 142
spec 2886 2890 446
* 17 123
+ 2894 61
+ 2883 2895
= 2896 592
= 1 258
= 1 999
refl 986
law 2900
subst 2899 986 123 446 2901
refl 123
law 2903
subst 2898 123 986 2902 2904
* 999 5
+ 2894 2906
+ 2883 2907
* 999 1
= 2908 2909
= 1 973
refl 109
law 2912
subst 2911 109 17 446 2913
subst 1971 17 109 2914 1973
= 2908 1
* 108 258
+ 2889 2917
+ 1569 2918
+ 61 2919
* 986 109
* 999 973
= 1 2922
= 2922 1
* 672 721
+ 17 660
* 2926 653
= 2927 1
+ 61 2889
+ 1569 2917
+ 2929 2930
+ 587 2894
* 123 660
+ 1575 2933
+ 2932 2934
= 2935 1
+ 2889 2930
+ 61 2937
+ 2894 2934
+ 587 2939
= 2940 617
+ 2894 1580
+ 2894 1
+ 1575 2943
= 2942 2944
+ 2917 8
+ 2917 1
+ 5 2947
= 2946 2948
all 2949
spec 34 2889 446
spec 2950 1569 2951
spec 2945 2917 2952
refl 2938
law 2954
subst 2941 2937 2919 2953 2955
+ 2932 1
+ 587 2943
= 2957 2958
+ 604 5
+ 2960 1
+ 604 8
= 2961 2962
all 2963
spec 23 61 446
spec 2964 2889 2965
spec 2959 2930 2966
subst 2936 2938 2920 2956 2967
* 5 721
* 258 721
+ 2969 2970
* 17 653
* 660 653
+ 2972 2973
= 2974 1
+ 2929 2970
+ 2932 2973
= 2977 2957
= 2973 1
+ 262 2877
+ 661 2883
= 2981 1
+ 1569 2877
+ 1575 2883
= 2984 1580
spec 1615 108 1616
refl 2983
law 2987
subst 2985 2877 2917 2986 2988
+ 1 2883
= 2981 2990
refl 2980
law 2992
subst 2991 262 1569 1617 2993
subst 2982 2983 2930 2989 2994
* 660 8
+ 661 663
= 2996 2997
spec 2251 1 2252
spec 2998 108 2999
subst 2979 2980 2930 2995 3000
refl 2976
law 3002
subst 2978 2970 2930 3001 3003
+ 1 2973
= 2974 3005
= 2972 1
+ 56 2889
+ 66 2894
+ 1 2894
= 3009 3010
= 67 1497
spec 63 5 446
spec 3012 1 3013
refl 3008
law 3015
subst 3011 56 61 3014 3016
* 108 8
+ 144 218
= 3018 3019
all 3020
spec 71 5 446
spec 3021 1 3022
spec 69 108 3023
subst 3007 3008 2929 3017 3024
refl 2971
law 3026
subst 3006 2969 2929 3025 3027
subst 2975 2976 2931 3004 3028
* 2926 1
+ 67 663
= 3030 3031
* 131 1
+ 218 56
= 3033 3034
all 3035
spec 77 5 446
spec 3036 258 3037
spec 3032 721 3038
subst 2928 2971 2931 3029 3039
subst 2928 2931 2920 2968 3040
* 672 109
* 2926 973
= 3043 3030
refl 3042
law 3045
subst 3044 109 721 2355 3046
* 1 973
= 2922 3048
+ 1 660
= 994 3050
spec 15 258 446
spec 3051 5 3052
refl 2921
law 3054
subst 3049 986 672 3053 3055
subst 2924 3042 2925 3047 3056
subst 2924 2925 2920 3041 3057
subst 2923 2921 2920 3058 3055
+ 1569 2889
+ 61 3060
+ 2917 3061
+ 1575 2894
+ 587 3063
+ 2933 3064
= 3065 1
+ 2917 3060
+ 61 3067
+ 2933 3063
+ 587 3069
= 3070 617
= 3069 1
+ 2917 2889
+ 1569 3073
+ 2933 2894
+ 1575 3075
= 3076 1580
+ 2933 1
+ 1 2933
= 3078 3079
spec 15 2917 446
spec 3080 2889 3081
refl 3074
law 3083
subst 3077 3073 2918 3082 3084
+ 2933 1580
+ 1575 3078
= 3086 3087
* 258 1049
+ 3089 8
+ 3089 1
+ 5 3091
= 3090 3092
all 3093
spec 34 2917 446
spec 3094 1569 3095
spec 3088 2889 3096
subst 3072 3074 2919 3085 3097
refl 3068
law 3099
subst 3071 3067 2919 3098 3100
+ 2933 617
+ 587 3078
= 3102 3103
spec 3094 61 3095
spec 3104 3060 3105
subst 3066 3068 2920 3101 3106
* 986 1
+ 2889 3108
+ 2917 3109
+ 2933 2907
= 3111 3078
= 2907 1
+ 61 1569
+ 2889 3114
+ 587 1575
+ 2894 3116
= 3117 1
+ 2889 1569
+ 61 3119
+ 2894 1575
+ 587 3121
= 3122 617
= 2943 3010
spec 15 2889 446
spec 3124 1569 3125
refl 3120
law 3127
subst 3123 3119 3060 3126 3128
+ 2894 617
= 3130 2958
spec 2950 61 2951
spec 3131 1569 3132
subst 3118 3120 3061 3129 3133
= 2907 2943
= 2906 1
* 672 1
* 2926 5
= 3138 1
+ 56 262
+ 66 661
= 3141 1
+ 61 262
+ 587 661
= 3144 617
refl 3143
law 3146
subst 3145 262 1569 1617 3147
= 3141 2220
refl 3140
law 3150
subst 3149 56 61 3014 3151
subst 3142 3143 3114 3148 3152
spec 3032 1 3038
subst 3139 3140 3114 3153 3154
= 2906 61
refl 3108
law 3157
subst 3156 986 672 3053 3158
subst 3136 3137 3114 3155 3159
refl 3109
law 3161
subst 3135 3108 3114 3160 3162
subst 3113 3115 3061 3134 3163
refl 3110
law 3165
subst 3112 3109 3061 3164 3166
+ 1 2907
= 2908 3168
+ 2877 3109
refl 3170
law 3171
subst 3169 2877 2917 2986 3172
subst 2916 3110 3062 3167 3173
subst 2916 3062 2920 3107 3174
subst 2916 2920 2921 3059 3175
subst 2910 109 17 2915 3176
subst 2897 986 123 2905 3177
mp 2892 2893 3178
intro 3179
mp 2888 446 3180
intro 3181
gen 3182
mp 112 446 3183
intro 3184
dne 3185
mp 2882 446 3186
intro 3187
gen 3188
mp 127 446 3189
intro 3190
dne 3191
intro 3192
intro 3193
gen 3194
gen 3195
gen 3196
gen 3197
mp 154 2876 3198
intro 3199
+ 258 108
+ 3201 1
= 3202 129
imp 3203 80
all 3204
imp 3205 80
+ 660 123
+ 3207 1
= 3208 3201
imp 3209 80
all 3210
imp 3211 80
+ 3201 8
= 3213 129
spec 3210 8 446
+ 3207 18
= 3216 721
= 3216 1000
= 3216 1
+ 5 1533
+ 1 3220
+ 986 109
+ 999 973
= 1 3223
= 3223 1
+ 672 721
+ 2926 653
= 3227 1
+ 1 1533
+ 5 3229
spec 32 1533 2818
+ 258 721
+ 5 3232
+ 660 653
+ 17 3234
= 3235 25
= 3234 1
+ 1 3201
+ 5 3207
= 3239 8
spec 3051 108 3052
refl 3238
law 3242
subst 3240 3201 1533 3241 3243
+ 660 8
+ 5 994
= 3245 3246
+ 1049 8
+ 5 2165
= 3248 3249
all 3250
spec 34 258 446
spec 3251 1 3252
spec 3247 108 3253
subst 3237 3238 3229 3244 3254
refl 3233
law 3256
subst 3236 3232 3229 3255 3257
+ 2926 1
+ 17 994
= 3259 3260
spec 2828 258 2829
spec 3261 721 3262
subst 3228 3233 3230 3258 3263
subst 3228 3230 3221 3231 3264
+ 672 109
+ 2926 973
= 3267 3259
refl 3266
law 3269
subst 3268 109 721 2355 3270
+ 1 973
= 3223 3272
refl 3222
law 3274
subst 3273 986 672 3053 3275
subst 3225 3266 3226 3271 3276
subst 3225 3226 3221 3265 3277
subst 3224 3222 3221 3278 3275
+ 1533 13
+ 1543 786
= 3281 1
+ 1 672
+ 108 3283
+ 5 2926
+ 123 3285
= 3286 1
+ 108 672
+ 1 3288
+ 123 2926
+ 5 3290
= 3291 8
+ 123 25
= 3293 2825
spec 2365 5 2366
spec 3294 258 3295
refl 3289
law 3297
subst 3292 3288 3220 3296 3298
spec 2365 1 2366
spec 1586 672 3300
subst 3287 3289 3221 3299 3301
+ 258 13
+ 108 3303
+ 660 786
+ 123 3305
= 3306 124
= 3305 1
+ 1 986
+ 5 999
= 3310 8
refl 3309
law 3312
subst 3311 986 672 3053 3313
spec 3247 5 3253
subst 3308 3309 3283 3314 3315
refl 3304
law 3317
subst 3307 3303 3283 3316 3318
+ 1543 1
+ 123 994
= 3320 3321
= 1998 2362
all 3323
spec 23 108 446
spec 3324 258 3325
spec 3322 13 3326
subst 3282 3304 3284 3319 3327
subst 3282 3284 3221 3302 3328
+ 1533 8
+ 1543 18
= 3331 3320
refl 3330
law 3333
subst 3332 8 13 1948 3334
+ 1 18
= 3216 3336
refl 3213
law 3338
subst 3337 3201 1533 3241 3339
subst 3219 3330 3280 3335 3340
subst 3219 3280 3221 3329 3341
subst 3219 3221 3222 3279 3342
subst 3218 109 17 2915 3343
subst 3217 986 123 2905 3344
mp 3214 3215 3345
intro 3346
mp 3212 446 3347
intro 3348
gen 3349
mp 112 446 3350
intro 3351
dne 3352
mp 3206 446 3353
intro 3354
gen 3355
mp 127 446 3356
intro 3357
dne 3358
intro 3359
intro 3360
gen 3361
gen 3362
gen 3363
gen 3364
mp 141 3200 3365
intro 3366
= 1584 17
spec 1273 8 446
+ 258 18
= 3370 1
= 3370 13
= 1 123
= 1 984
refl 973
law 3375
subst 3374 973 108 446 3376
refl 108
law 3378
subst 3373 108 973 3377 3379
+ 1 653
+ 984 5
= 1 3382
= 3382 1
+ 840 5
= 3385 1
+ 5 1596
spec 32 123 2818
+ 17 986
= 3389 25
spec 1655 1 1656
refl 1585
law 3392
subst 3390 124 1596 3391 3393
+ 17 968
= 841 3395
spec 2828 123 2829
spec 3396 1 3397
subst 3386 1585 3387 3394 3398
subst 3386 3387 3381 3388 3399
= 3382 13
spec 1655 5 1656
refl 1605
law 3403
subst 3401 973 653 3402 3404
subst 3384 2850 3381 3400 3405
subst 3383 1605 3381 3406 3404
+ 123 13
+ 258 786
= 3409 1
+ 5 984
= 3411 8
refl 3272
law 3413
subst 3412 973 653 3402 3414
all 3247
spec 34 123 446
spec 3416 1 3417
spec 2364 5 3418
subst 3410 3272 3381 3415 3419
= 3370 968
refl 1584
law 3422
subst 3421 8 13 1948 3423
subst 3371 3408 3381 3420 3424
subst 3371 3381 1605 3407 3425
subst 3372 973 108 3380 3426
subst 3371 109 17 2915 3427
mp 3368 3369 3428
intro 3429
mp 1275 446 3430
intro 3431
gen 3432
mp 112 446 3433
intro 3434
dne 3435
mp 904 446 3436
intro 3437
gen 3438
mp 112 446 3439
intro 3440
dne 3441
intro 3442
intro 3443
gen 3444
gen 3445
gen 3446
mp 122 3367 3447
intro 3448
= 1409 1
spec 102 0 446
= 1110 1
subst 3452 5 1 446 1412
mp 3450 3451 3453
intro 3454
intro 3455
gen 3456
gen 3457
mp 107 3449 3458
intro 3459
= 2372 189
spec 96 51 446
= 1 6
subst 3463 189 348 2393 2577
subst 2377 348 189 3464 2374
mp 3461 3462 3465
intro 3466
gen 3467
mp 99 3460 3468
intro 3469
spec 91 1 446
spec 3 1 446
mp 3 3471 3472
intro 3473
gen 3474
mp 94 3470 3475
intro 3476
= 2378 1
spec 86 0 446
mp 3478 3479 2383
intro 3480
gen 3481
mp 89 3477 3482
intro 3483
* 1 0
= 3485 0
spec 81 0 446
mul0 1
law 3488
mp 3486 3487 3489
intro 3490
gen 3491
mp 84 3484 3492
intro 3493
* 317 5
= 3495 1
* 1 18
* 5 317
= 3498 1
+ 1497 61
+ 2889 587
= 3501 1
+ 67 61
+ 144 587
= 3504 1139
spec 63 1 446
spec 62 5 3506
refl 3503
law 3508
subst 3505 61 56 3507 3509
= 3501 588
spec 62 17 3506
refl 3500
law 3513
subst 3511 1497 67 3512 3514
subst 3502 3503 74 3510 3515
* 5 109
+ 2889 56
= 3517 3518
spec 71 1 446
spec 70 17 3520
spec 3519 5 3521
subst 3499 3500 74 3516 3522
* 317 1
* 1 317
= 3524 3525
spec 63 18 446
spec 3526 1 3527
subst 3496 3497 74 3523 3528
gen 3529
gen 3530
gen 3531
mp 78 3494 3532
intro 3533
* 17 2601
* 17 189
+ 66 3536
= 3535 3537
imp 69 3538
all 3539
* 5 2378
* 5 0
+ 56 3542
= 3541 3543
ind 69
* 17 1409
= 3546 1
= 66 1
+ 56 0
+ 66 0
= 3550 580
= 1 581
mul0 5
law 3553
refl 3542
law 3555
subst 3552 3542 0 3554 3556
refl 3549
law 3558
subst 3551 0 3542 3557 3559
= 1 3550
add0 56
law 3562
subst 3561 3549 56 3563 3559
subst 3548 3549 3543 3560 3564
= 3546 67
refl 3541
law 3567
subst 3566 2378 1 2383 3568
subst 3547 56 3543 3565 3569
mp 3544 3545 3570
* 108 2615
= 3572 1
* 17 9
s 18
* 108 3575
= 3576 1
+ 65 17
* 108 18
+ 3579 108
= 3580 1
+ 68 17
+ 570 144
+ 3583 108
= 3584 1
+ 67 17
+ 66 3586
+ 144 108
+ 570 3588
+ 570 1
= 3589 3590
* 108 6
= 1 3592
mulS 17 1
law 3594
refl 3536
law 3596
subst 3593 3536 3586 3595 3597
refl 3587
law 3599
subst 3591 3586 3536 3598 3600
+ 3583 1
+ 570 1139
= 3602 3603
+ 405 5
+ 3605 1
+ 405 8
= 3606 3607
all 3608
spec 23 66 446
spec 3609 67 3610
spec 3604 17 3611
subst 3585 3587 3537 3601 3612
= 3580 721
refl 3578
law 3615
subst 3614 65 68 446 3616
subst 3581 3582 3537 3613 3617
mulS 17 8
law 3619
subst 3577 3578 3537 3618 3620
= 3572 218
addS 5 1
law 3623
refl 3535
law 3625
subst 3622 2601 9 3624 3626
subst 3573 3574 3537 3621 3627
intro 3628
gen 3629
mp 3540 3571 3630
gen 3631
gen 3632
mp 72 3534 3633
intro 3634
* 5 189
* 189 5
= 3636 3637
imp 62 3638
all 3639
= 3485 48
ind 62
= 3542 1
subst 555 48 0 553 557
subst 3643 0 48 3644 3489
mp 3641 3642 3645
* 17 6
= 3647 1
+ 56 5
+ 66 17
= 3650 1
+ 61 5
* 6 17
= 1 3653
spec 59 1 446
spec 58 5 3655
refl 3637
law 3657
subst 3654 3637 3652 3656 3658
= 3650 42
refl 3649
law 3661
subst 3660 56 61 446 3662
subst 3651 3652 3637 3659 3663
mulS 5 1
law 3665
subst 3648 3649 3637 3664 3666
intro 3667
gen 3668
mp 3640 3646 3669
gen 3670
mp 64 3635 3671
intro 3672
* 6 189
+ 3636 189
= 3674 3675
imp 58 3676
all 3677
* 189 0
+ 3485 0
= 3679 3680
ind 58
* 6 0
= 3683 1
+ 3542 0
= 1 3685
add0 3485
law 3687
refl 3680
law 3689
subst 3686 3680 3485 3688 3690
= 1 3542
refl 3485
law 3693
subst 3692 3485 0 3489 3694
subst 1175 3485 3680 3691 3695
mul0 189
law 3697
subst 3684 0 3680 3696 3698
mp 3681 3682 3699
* 164 6
= 3701 1
+ 55 6
* 164 5
+ 3704 164
= 3705 1
+ 57 6
+ 66 5
+ 3708 164
= 3709 1
+ 57 5
s 3711
+ 3708 17
s 3713
= 3714 1
+ 3649 1
s 3716
+ 3650 5
s 3718
= 3719 1
+ 3649 189
+ 3650 6
= 3722 2603
= 1 3647
refl 3636
law 3725
subst 3724 3636 3649 3666 3726
refl 3721
law 3728
subst 3723 3649 3636 3727 3729
= 1 3722
addS 3649 1
law 3732
subst 3731 3721 3717 3733 3729
subst 3720 3721 3675 3730 3734
= 3714 189
+ 3708 1
+ 580 5
= 3737 3738
+ 571 1
+ 3590 5
= 3740 3741
all 3742
spec 29 56 446
spec 3743 1 3744
spec 3739 5 3745
refl 3712
law 3747
subst 3736 3711 3716 3746 3748
subst 3715 3717 3675 3735 3749
addS 57 5
law 3751
subst 3710 3712 3675 3750 3752
= 3705 2607
refl 3703
law 3755
subst 3754 55 57 446 3756
subst 3706 3707 3675 3753 3757
mulS 6 1
law 3759
subst 3702 3703 3675 3758 3760
intro 3761
gen 3762
mp 3678 3700 3763
gen 3764
mp 60 3673 3765
intro 3766
= 1243 1
+ 3485 1
+ 3542 5
= 3770 1
= 3770 13
refl 3769
law 3773
subst 3772 3485 0 3489 3774
subst 3771 2 1 3472 3775
mulS 1 0
law 3777
subst 3768 3769 1 3776 3778
gen 3779
mp 54 3767 3780
intro 3781
* 0 189
= 3783 0
imp 49 3784
all 3785
* 0 0
= 3787 0
ind 49
mul0 0
law 3790
mp 3788 3789 3791
* 0 6
= 3793 1
+ 48 0
+ 554 0
= 3796 1
add0 48
law 3798
subst 3797 48 0 446 3799
mulS 0 1
law 3801
subst 3794 3795 0 3800 3802
intro 3803
gen 3804
mp 3786 3792 3805
mp 50 3782 3806
intro 3807
= 109 25
= 108 17
imp 3809 3810
= 124 8
= 123 5
imp 3812 3813
all 3814
spec 40 17 446
spec 3815 5 3816
spec 3811 1 3817
= 381 1
spec 14 5 2373
subst 3819 13 8 3820 446
subst 1097 42 8 3821 724
mp 36 3818 3822
intro 3823
gen 3824
gen 3825
gen 3826
mp 47 3808 3827
intro 3828
+ 17 189
= 3830 2601
imp 3831 37
imp 38 3832
all 3833
= 1409 2378
imp 3835 100
ind 38
subst 3452 2378 1 2383 446
subst 487 1409 1 3838 1415
intro 3839
mp 3836 3837 3840
= 2701 9
inj 25 8
law 3843
+ 108 6
= 3845 1
subst 3846 2601 9 3624 446
= 1 3845
addS 17 1
law 3849
refl 3830
law 3851
subst 3848 3830 2701 3850 3852
subst 2704 3830 9 3847 3853
mp 3842 3844 3854
mp 36 446 3855
intro 3856
intro 3857
gen 3858
mp 3834 3841 3859
gen 3860
gen 3861
mp 41 3829 3862
intro 3863
+ 108 18
= 3865 1
+ 317 5
= 3867 1
+ 786 1
+ 17 109
= 364 3870
spec 2828 17 2829
spec 3871 1 3872
= 3867 13
refl 19
law 3875
subst 3874 18 786 800 3876
subst 3868 3869 31 3873 3877
= 1 3867
+ 317 1
+ 108 25
= 3880 3881
spec 1607 5 1608
spec 3882 1 3883
subst 3879 19 20 3884 3876
subst 3866 19 31 3878 3885
gen 3886
gen 3887
gen 3888
mp 35 3864 3889
intro 3890
+ 17 13
+ 131 17
= 1 3893
spec 1607 1 1608
spec 2827 5 3895
refl 26
law 3897
subst 3894 26 3892 3896 3898
= 3865 109
refl 20
law 3901
subst 3900 8 13 1948 3902
subst 3866 3892 26 3899 3903
subst 3868 20 26 3904 3884
gen 3905
gen 3906
gen 3907
mp 30 3891 3908
intro 3909
+ 18 189
+ 17 2601
= 3911 3912
imp 21 3913
all 3914
+ 8 0
+ 5 2378
= 3916 3917
ind 21
+ 18 0
= 3920 1
= 18 25
= 1 1409
refl 2378
law 3924
subst 3923 2378 1 2383 3925
subst 3922 1 2378 3926 1417
add0 8
law 3928
subst 3921 8 3917 3927 3929
mp 3918 3919 3930
+ 317 6
= 3932 1
s 19
s 3867
= 3935 1
s 20
s 3865
= 3938 1
+ 17 9
+ 108 3575
= 3941 109
= 1 2615
subst 3943 2601 9 3624 2674
refl 3940
law 3945
subst 3942 9 2601 3944 3946
= 1 3941
addS 17 8
law 3949
subst 3948 3940 3937 3950 3946
subst 3939 3940 3912 3947 3951
= 3935 189
refl 3934
law 3954
subst 3953 19 20 446 3955
subst 3936 3937 3912 3952 3956
addS 18 1
law 3958
subst 3933 3934 3912 3957 3959
intro 3960
gen 3961
mp 3915 3931 3962
gen 3963
gen 3964
mp 24 3910 3965
intro 3966
+ 189 5
= 2601 3968
imp 14 3969
all 3970
= 2378 2
ind 14
= 1 1988
refl 2
law 3975
subst 3974 2 1 3472 3976
subst 3450 1 2 3977 2383
mp 3972 3973 3978
= 3575 1
s 13
+ 6 17
= 1 3982
spec 11 1 446
spec 10 5 3984
refl 3968
law 3986
subst 3983 3968 3981 3985 3987
= 3575 189
refl 9
law 3990
subst 3989 8 13 446 3991
subst 3980 3981 3968 3988 3992
subst 2616 9 3968 3993 3624
intro 3994
gen 3995
mp 3971 3979 3996
gen 3997
mp 16 3967 3998
intro 3999
+ 6 189
s 2601
= 4001 4002
imp 10 4003
all 4004
+ 189 0
= 4006 2379
ind 10
+ 6 0
= 4009 1
subst 2554 1 2378 3926 2577
add0 189
law 4012
subst 4010 189 2379 4011 4013
mp 4007 4008 4014
+ 164 6
= 4016 1
s 7
s 2617
= 4019 1
s 9
s 3575
= 4022 189
refl 4021
law 4024
subst 4023 9 2601 3944 4025
= 4019 189
refl 4018
law 4028
subst 4027 7 9 446 4029
subst 4020 4021 4002 4026 4030
addS 6 1
law 4032
subst 4017 4018 4002 4031 4033
intro 4034
gen 4035
mp 4005 4015 4036
gen 4037
mp 12 4000 4038
intro 4039
+ 0 189
= 4041 189
imp 3 4042
all 4043
+ 0 0
= 4045 0
ind 3
add0 0
law 4048
mp 4046 4047 4049
+ 0 6
= 4051 1
s 2
s 1988
= 4054 189
refl 4053
law 4056
subst 4055 2 1 446 4057
addS 0 1
law 4059
subst 4052 4053 189 4058 4060
intro 4061
gen 4062
mp 4044 4050 4063
mp 4 4040 4064"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + n3) = n2) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False)) → ((((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (n1 = n2))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((((n0 * n1) + n2) + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (n0 = n1))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)) → ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False)) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + n3) = n2) → (((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5))))) → (∃ n4 : Nat, ((n0 * n4) = n3))) ∧ ((∃ n4 : Nat, ((n0 * n4) = n3)) → (∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → (n1 = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((((n0 * n1) + n2) + (n0 * n3)) = (n2 + (n0 * n4)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (n0 = n1))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (∃ n3 : Nat, ((n1 + (n0 * n2)) = (0 + (n0 * n3))))) → (∃ n2 : Nat, ((n0 * n2) = n1))) ∧ ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∃ n2 : Nat, (∃ n3 : Nat, ((n1 + (n0 * n2)) = (0 + (n0 * n3))))))))))))) :=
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
