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
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
+ 10 4
v n5
v n1
* 18 19
+ 17 20
+ 10 0
* 18 2
+ 22 23
= 21 24
imp 25 6
all 26
imp 27 6
imp 28 6
all 29
imp 30 6
= 10 19
imp 31 32
imp 16 33
imp 9 34
all 35
all 36
all 37
all 38
+ 4 10
+ 40 20
+ 0 10
+ 42 23
= 41 43
imp 44 6
all 45
imp 46 6
imp 47 6
all 48
imp 49 6
imp 50 32
imp 16 51
imp 9 52
all 53
all 54
all 55
all 56
imp 57 6
imp 39 58
imp 59 6"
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
+ 51 1
= 212 5
imp 213 80
all 214
imp 215 80
= 25 66
imp 217 80
all 218
imp 219 80
imp 216 220
all 221
all 222
= 67 5
imp 224 80
all 225
imp 226 80
imp 188 104
imp 227 228
all 229
all 230
= 8 0
imp 232 80
all 233
imp 234 80
imp 235 187
all 236
* 108 1
= 238 17
imp 239 80
all 240
imp 241 80
= 238 18
imp 243 80
all 244
imp 245 80
= 238 5
imp 247 80
all 248
imp 249 80
imp 246 250
imp 242 251
all 252
all 253
all 254
imp 246 242
imp 250 256
all 257
all 258
all 259
+ 17 144
+ 0 238
= 261 262
imp 263 80
all 264
imp 265 80
imp 266 80
all 267
imp 268 80
imp 269 227
all 270
all 271
+ 17 123
v n5
* 274 5
+ 273 275
+ 17 108
* 274 1
+ 277 278
= 276 279
imp 280 80
all 281
imp 282 80
imp 283 80
all 284
imp 285 80
+ 123 275
+ 108 278
= 287 288
imp 289 80
all 290
imp 291 80
imp 292 80
all 293
imp 294 80
imp 286 295
all 296
all 297
all 298
all 299
* 123 5
+ 108 301
* 123 1
+ 17 303
= 302 304
imp 305 80
all 306
imp 307 80
imp 308 80
all 309
imp 310 80
+ 17 301
+ 108 303
= 312 313
imp 314 80
all 315
imp 316 80
imp 317 80
all 318
imp 319 80
imp 311 320
all 321
all 322
all 323
imp 295 286
all 325
all 326
all 327
all 328
imp 227 269
all 330
all 331
+ 108 17
+ 333 303
= 302 334
imp 335 80
all 336
imp 337 80
imp 338 80
all 339
imp 340 80
imp 341 250
imp 250 341
imp 343 80
imp 342 344
imp 345 80
all 346
all 347
all 348
+ 277 1
= 350 5
imp 351 80
all 352
imp 353 80
imp 182 354
imp 311 355
all 356
all 357
all 358
= 7 17
imp 360 80
all 361
imp 362 80
imp 196 363
all 364
all 365
+ 5 108
= 165 367
imp 368 80
all 369
imp 370 80
imp 371 104
imp 311 372
all 373
all 374
all 375
= 165 108
imp 377 80
all 378
imp 379 80
= 7 108
imp 381 80
all 382
imp 383 80
imp 384 100
imp 380 385
imp 311 386
all 387
all 388
all 389
s 108
+ 391 1
= 392 123
imp 393 80
all 394
imp 395 80
= 165 123
imp 397 80
all 398
imp 399 80
imp 286 37
imp 400 401
imp 396 402
all 403
all 404
all 405
all 406
+ 129 275
+ 333 278
= 408 409
imp 410 80
all 411
imp 412 80
imp 413 80
all 414
imp 415 80
imp 416 295
all 417
all 418
all 419
all 420
imp 416 37
imp 400 422
imp 396 423
all 424
all 425
all 426
all 427
hyp
mp 407 429 429
mp 428 430 429
intro 431
intro 432
v n6
* 434 5
+ 274 435
* 434 1
+ 17 437
= 436 438
imp 439 80
all 440
imp 441 80
imp 442 80
all 443
imp 444 80
s 123
+ 446 1
= 447 274
imp 448 80
all 449
imp 450 80
= 7 274
imp 452 80
all 453
imp 454 80
= 108 1
imp 455 456
imp 451 457
imp 445 458
v n7
* 460 5
+ 108 461
* 460 1
+ 17 463
= 462 464
imp 465 80
all 466
imp 467 80
imp 468 80
all 469
imp 470 80
= 165 434
imp 472 80
all 473
imp 474 80
= 7 434
imp 476 80
all 477
imp 478 80
imp 479 100
imp 475 480
imp 471 481
all 482
spec 389 108 429
spec 483 17 484
spec 459 5 485
+ 274 17
+ 487 435
+ 129 437
= 488 489
imp 490 80
all 491
imp 492 80
imp 493 80
all 494
imp 495 80
+ 123 437
= 436 497
imp 498 80
all 499
imp 500 80
imp 501 80
all 502
imp 503 80
imp 496 504
+ 434 17
+ 506 461
+ 333 463
= 507 508
imp 509 80
all 510
imp 511 80
imp 512 80
all 513
imp 514 80
+ 434 461
+ 108 463
= 516 517
imp 518 80
all 519
imp 520 80
imp 521 80
all 522
imp 523 80
imp 515 524
all 525
v n8
* 527 5
+ 129 528
* 527 1
+ 333 530
= 529 531
imp 532 80
all 533
imp 534 80
imp 535 80
all 536
imp 537 80
+ 123 528
+ 108 530
= 539 540
imp 541 80
all 542
imp 543 80
imp 544 80
all 545
imp 546 80
imp 538 547
all 548
all 549
spec 420 108 429
spec 550 17 551
spec 526 5 552
spec 505 1 553
mp 416 554 429
mp 295 486 555
mp 396 556 429
mp 400 557 429
intro 558
intro 559
intro 560
gen 561
gen 562
gen 563
gen 564
mp 428 433 565
intro 566
+ 274 463
= 516 568
imp 569 80
all 570
imp 571 80
imp 572 80
all 573
imp 574 80
* 434 17
+ 274 576
= 577 497
imp 578 80
all 579
imp 580 80
spec 573 5 429
spec 579 1 429
+ 17 287
+ 17 288
= 584 585
+ 1 577
+ 123 435
+ 1 588
= 587 589
= 577 588
imp 590 591
* 460 108
+ 434 593
+ 1 594
= 595 13
= 594 5
imp 596 597
all 598
spec 46 287 429
spec 599 288 600
spec 592 17 601
+ 108 577
= 603 1
+ 274 108
+ 605 576
= 606 1
+ 123 108
+ 608 435
= 609 1
* 1 274
+ 611 277
+ 108 588
= 1 613
= 613 1
+ 611 108
+ 17 616
* 5 434
+ 618 1
+ 108 619
+ 618 109
= 620 621
+ 123 8
+ 5 124
= 623 624
all 625
spec 34 17 429
spec 626 611 627
spec 622 108 628
= 613 109
= 588 1
+ 108 611
+ 1 123
= 124 633
spec 15 108 429
spec 634 611 635
= 588 124
* 1 434
= 437 638
spec 63 274 429
spec 639 1 640
refl 288
law 642
subst 637 278 611 641 643
subst 631 632 616 636 644
refl 585
law 646
subst 630 288 616 645 647
subst 615 617 612 629 648
subst 614 585 612 649 647
+ 277 611
+ 108 123
+ 652 618
= 653 1
+ 17 632
+ 123 618
+ 108 656
= 657 109
refl 655
law 659
subst 658 632 616 636 660
+ 652 1
+ 108 124
= 662 663
+ 123 5
+ 665 1
= 666 623
all 667
spec 23 17 429
spec 668 108 669
spec 664 611 670
subst 654 655 617 661 671
subst 654 617 612 629 672
+ 652 435
= 674 662
refl 279
law 676
subst 675 278 611 641 677
+ 1 435
= 609 679
spec 634 17 635
refl 409
law 682
subst 680 333 277 681 683
subst 610 279 651 678 684
subst 610 651 612 673 685
subst 610 612 585 650 686
subst 607 409 585 687 429
* 5 274
+ 689 273
= 1 606
+ 273 689
+ 108 274
* 17 434
+ 693 694
= 695 1
+ 689 123
+ 17 697
+ 694 1
+ 108 699
+ 694 109
= 700 701
spec 626 689 627
spec 702 123 703
+ 123 689
+ 17 705
+ 274 694
+ 108 707
= 708 109
+ 274 1
+ 1 274
= 710 711
spec 15 123 429
spec 712 689 713
refl 706
law 715
subst 709 705 697 714 716
+ 693 1
+ 108 710
= 718 719
spec 668 123 669
spec 720 689 721
subst 696 706 698 717 722
subst 696 698 690 704 723
+ 693 576
= 725 718
spec 639 5 640
refl 276
law 728
subst 726 275 689 727 729
+ 1 576
= 606 731
spec 712 17 713
refl 408
law 734
subst 732 129 273 733 735
subst 607 276 692 730 736
subst 607 692 690 724 737
subst 691 408 690 738 735
= 603 109
= 577 1
= 577 710
refl 287
law 743
subst 742 275 689 727 744
subst 741 705 697 714 745
refl 584
law 747
subst 740 287 697 746 748
subst 604 698 690 704 749
subst 604 690 408 739 750
subst 604 408 585 688 751
mp 586 602 752
mp 289 583 753
intro 754
mp 581 582 755
intro 756
mp 575 429 757
intro 758
gen 759
mp 412 429 760
intro 761
dne 762
mp 504 429 763
intro 764
gen 765
mp 415 429 766
intro 767
dne 768
intro 769
gen 770
gen 771
gen 772
gen 773
mp 421 567 774
intro 775
+ 17 274
+ 777 435
+ 273 437
= 778 779
imp 780 80
all 781
imp 782 80
imp 783 80
all 784
imp 785 80
imp 786 504
+ 17 434
+ 788 461
+ 277 463
= 789 790
imp 791 80
all 792
imp 793 80
imp 794 80
all 795
imp 796 80
imp 797 524
all 798
+ 273 528
+ 277 530
= 800 801
imp 802 80
all 803
imp 804 80
imp 805 80
all 806
imp 807 80
imp 808 547
all 809
all 810
spec 299 108 429
spec 811 17 812
spec 799 5 813
spec 787 1 814
mp 286 815 429
mp 295 486 816
mp 396 817 429
mp 400 818 429
intro 819
intro 820
intro 821
gen 822
gen 823
gen 824
gen 825
mp 407 776 826
intro 827
= 8 108
imp 829 80
all 830
imp 831 80
= 17 1
imp 832 833
imp 117 834
spec 210 5 429
spec 835 1 836
+ 17 278
= 287 838
imp 839 80
all 840
imp 841 80
imp 842 80
all 843
imp 844 80
+ 5 123
= 392 846
imp 847 80
all 848
imp 849 80
imp 850 117
imp 845 851
+ 108 435
= 853 438
imp 854 80
all 855
imp 856 80
imp 857 80
all 858
imp 859 80
+ 5 274
= 165 861
imp 862 80
all 863
imp 864 80
imp 865 104
imp 860 866
all 867
spec 375 17 429
spec 868 5 869
spec 852 1 870
mp 311 871 429
= 109 367
imp 873 80
all 874
imp 875 80
= 124 5
imp 877 80
all 878
imp 879 80
= 392 5
imp 881 80
all 882
imp 883 80
imp 880 884
imp 396 885
= 447 17
imp 887 80
all 888
imp 889 80
= 447 5
imp 891 80
all 892
imp 893 80
imp 104 894
imp 890 895
all 896
spec 121 6 429
spec 897 17 898
spec 886 42 899
mp 380 900 429
= 25 42
spec 874 1 429
+ 1 108
= 109 904
spec 15 17 429
spec 905 1 906
mp 902 903 907
intro 908
mp 876 901 909
mp 371 872 910
mp 104 837 911
= 7 277
imp 913 80
all 914
imp 915 80
+ 108 275
= 917 838
imp 918 80
all 919
imp 920 80
imp 921 80
all 922
imp 923 80
= 165 846
imp 925 80
all 926
imp 927 80
imp 928 104
imp 924 929
spec 868 1 869
spec 930 5 931
+ 17 275
+ 123 278
= 933 934
imp 935 80
all 936
imp 937 80
imp 938 80
all 939
imp 940 80
imp 845 941
+ 17 435
+ 108 437
= 943 944
imp 945 80
all 946
imp 947 80
imp 948 80
all 949
imp 950 80
imp 860 951
all 952
spec 323 17 429
spec 953 5 954
spec 942 1 955
mp 311 956 429
mp 320 932 957
= 109 277
imp 959 80
all 960
imp 961 80
imp 880 182
imp 400 963
+ 5 17
= 392 17
imp 966 80
all 967
imp 968 80
imp 104 884
imp 969 970
all 971
spec 121 189 429
spec 972 17 973
spec 964 965 974
mp 384 975 429
= 18 965
spec 960 5 429
spec 905 5 906
mp 977 978 979
intro 980
mp 962 976 981
mp 916 958 982
mp 200 912 983
intro 984
intro 985
intro 986
gen 987
gen 988
gen 989
mp 390 828 990
intro 991
= 165 17
imp 993 80
all 994
imp 995 80
spec 177 5 429
+ 367 1
= 998 17
imp 999 80
all 1000
imp 1001 80
= 392 273
imp 1003 80
all 1004
imp 1005 80
+ 273 1
= 1007 5
imp 1008 80
all 1009
imp 1010 80
imp 1011 884
imp 1006 1012
spec 897 42 898
spec 1013 5 1014
mp 371 1015 429
imp 182 1011
imp 924 1017
+ 777 1
= 1019 5
imp 1020 80
all 1021
imp 1022 80
imp 182 1023
imp 860 1024
all 1025
spec 358 17 429
spec 1026 1 1027
spec 1018 5 1028
mp 320 1029 957
imp 117 80
imp 1031 384
spec 365 5 429
spec 1032 1 1033
mp 196 1034 429
mp 363 1030 1035
mp 1002 1016 1036
mp 996 997 1037
intro 1038
dne 1039
intro 1040
intro 1041
gen 1042
gen 1043
gen 1044
mp 376 992 1045
intro 1046
= 1 5
imp 1048 80
spec 206 1 429
spec 205 5 1050
imp 1031 832
spec 202 5 429
spec 1052 1 1053
mp 196 1054 429
mp 200 1051 1055
imp 833 117
spec 106 5 429
spec 1057 1 1058
refl 1
law 1060
subst 1048 1 5 429 1061
mp 100 1059 1062
mp 104 429 1063
intro 1064
mp 1049 1056 1065
intro 1066
gen 1067
gen 1068
mp 366 1047 1069
intro 1070
= 25 164
imp 1072 80
all 1073
imp 1074 80
= 109 391
imp 1076 80
all 1077
imp 1078 80
imp 884 117
imp 1079 1080
= 124 17
imp 1082 80
all 1083
imp 1084 80
imp 104 880
imp 1085 1086
all 1087
spec 121 5 429
spec 1088 6 1089
spec 1081 1 1090
spec 98 5 429
mp 1075 1091 1092
mp 182 1093 429
= 662 17
imp 1095 80
all 1096
imp 1097 80
= 155 17
imp 1099 80
all 1100
imp 1101 80
= 662 131
imp 1103 80
all 1104
imp 1105 80
+ 123 274
+ 1107 1
= 1108 129
imp 1109 80
all 1110
imp 1111 80
= 130 5
imp 1113 80
all 1114
imp 1115 80
= 1108 5
imp 1117 80
all 1118
imp 1119 80
imp 1116 1120
imp 1112 1121
+ 274 434
+ 1123 1
= 1124 17
imp 1125 80
all 1126
imp 1127 80
= 1124 5
imp 1129 80
all 1130
imp 1131 80
imp 104 1132
imp 1128 1133
all 1134
spec 121 277 429
spec 1135 25 1136
spec 1122 5 1137
= 109 108
imp 1139 80
all 1140
imp 1141 80
= 124 123
imp 1143 80
all 1144
imp 1145 80
= 710 5
imp 1147 80
all 1148
imp 1149 80
= 1108 665
imp 1151 80
all 1152
imp 1153 80
imp 1150 1154
imp 1146 1155
= 710 274
imp 1157 80
all 1158
imp 1159 80
+ 487 1
+ 274 5
= 1161 1162
imp 1163 80
all 1164
imp 1165 80
imp 104 1166
imp 1160 1167
all 1168
+ 434 1
= 1170 108
imp 1171 80
all 1172
imp 1173 80
+ 506 1
= 1175 131
imp 1176 80
all 1177
imp 1178 80
imp 104 1179
imp 1174 1180
all 1181
all 1182
spec 140 17 429
spec 1183 17 1184
spec 1169 108 1185
spec 1156 1 1186
spec 88 17 429
mp 1142 1187 1188
= 303 5
imp 1190 80
all 1191
imp 1192 80
= 278 5
imp 1194 80
all 1195
imp 1196 80
imp 188 1150
imp 1197 1198
spec 230 108 429
spec 1199 1 1200
+ 129 278
= 287 1202
imp 1203 80
all 1204
imp 1205 80
imp 1206 80
all 1207
imp 1208 80
imp 1209 1193
imp 1193 1209
imp 1211 80
imp 1210 1212
+ 487 437
= 436 1214
imp 1215 80
all 1216
imp 1217 80
imp 1218 80
all 1219
imp 1220 80
imp 1221 1197
imp 1197 1221
imp 1223 80
imp 1222 1224
imp 1225 80
= 462 508
imp 1227 80
all 1228
imp 1229 80
imp 1230 80
all 1231
imp 1232 80
= 437 5
imp 1234 80
all 1235
imp 1236 80
imp 1233 1237
imp 1237 1233
imp 1239 80
imp 1238 1240
imp 1241 80
all 1242
spec 348 108 429
spec 1243 17 1244
spec 1226 1 1245
mp 1210 429 429
intro 1247
intro 1248
mp 1213 1246 1249
intro 1250
dne 1251
= 1 131
refl 25
law 1254
subst 1253 25 5 429 1255
subst 445 5 25 1256 429
mp 1209 1252 1257
mp 1193 1201 1258
mp 188 1259 429
mp 880 1189 1260
mp 1106 1138 1261
= 131 1
imp 1263 1116
spec 106 25 429
spec 1264 5 1265
mp 101 1266 429
mp 1102 1262 1267
intro 1268
imp 456 80
imp 894 1270
spec 185 17 429
spec 1271 5 1272
mp 969 1273 429
+ 17 0
+ 108 0
= 1276 1
= 1276 109
subst 1048 1 0 429 1061
refl 1275
law 1280
subst 1278 0 1 1279 1281
subst 1277 25 5 429 1282
= 1 1276
add0 17
law 1285
subst 1284 1275 17 1286 1281
subst 456 1275 5 1283 1287
mp 37 1274 1288
intro 1289
mp 188 1269 1290
mp 1098 429 1291
intro 1292
gen 1293
mp 103 1094 1294
intro 1295
dne 1296
intro 1297
intro 1298
gen 1299
gen 1300
gen 1301
mp 359 1071 1302
intro 1303
+ 0 303
= 312 1305
imp 1306 80
all 1307
imp 1308 80
imp 1309 80
all 1310
imp 1311 80
+ 0 278
= 933 1313
imp 1314 80
all 1315
imp 1316 80
imp 1317 80
all 1318
imp 1319 80
imp 1320 1193
spec 271 17 429
spec 1321 1 1322
+ 333 301
+ 1276 303
= 1324 1325
imp 1326 80
all 1327
imp 1328 80
imp 1329 80
all 1330
imp 1331 80
+ 277 275
+ 1275 278
= 1333 1334
imp 1335 80
all 1336
imp 1337 80
imp 1338 80
all 1339
imp 1340 80
= 917 1313
imp 1342 80
all 1343
imp 1344 80
imp 1345 80
all 1346
imp 1347 80
imp 1341 1348
+ 273 435
+ 277 437
= 1350 1351
imp 1352 80
all 1353
imp 1354 80
imp 1355 80
all 1356
imp 1357 80
= 588 944
imp 1359 80
all 1360
imp 1361 80
imp 1362 80
all 1363
imp 1364 80
imp 1358 1365
all 1366
+ 273 461
= 1368 790
imp 1369 80
all 1370
imp 1371 80
imp 1372 80
all 1373
imp 1374 80
+ 123 461
= 1376 517
imp 1377 80
all 1378
imp 1379 80
imp 1380 80
all 1381
imp 1382 80
imp 1375 1383
all 1384
all 1385
spec 299 17 429
spec 1386 1 1387
spec 1367 0 1388
spec 1349 5 1389
+ 608 275
= 1391 838
imp 1392 80
all 1393
imp 1394 80
imp 1395 80
all 1396
imp 1397 80
+ 5 0
= 1 1275
add0 5
law 1401
refl 1399
law 1403
subst 1400 1399 5 1402 1404
refl 8
law 1406
spec 942 8 955
mp 341 1408 429
subst 941 8 8 1407 1409
subst 1398 5 1399 1405 1410
mp 1332 1390 1411
mp 1312 1323 1412
intro 1413
mp 342 429 1414
= 1324 313
imp 1416 80
all 1417
imp 1418 80
imp 1419 80
all 1420
imp 1421 80
+ 608 278
= 933 1423
imp 1424 80
all 1425
imp 1426 80
imp 1427 80
all 1428
imp 1429 80
imp 1398 1430
spec 953 8 954
spec 1431 5 1432
+ 123 0
+ 1434 278
= 933 1435
imp 1436 80
all 1437
imp 1438 80
imp 1439 80
all 1440
imp 1441 80
imp 1348 1341
imp 1365 1358
all 1444
imp 1383 1375
all 1446
all 1447
spec 328 17 429
spec 1448 1 1449
spec 1445 0 1450
spec 1443 5 1451
imp 1193 1320
spec 331 17 429
spec 1453 1 1454
mp 250 1455 429
mp 1312 1452 1456
subst 1442 8 8 1407 1457
subst 1398 1399 5 1402 1458
mp 1422 1433 1459
intro 1460
mp 343 1415 1461
intro 1462
gen 1463
gen 1464
gen 1465
mp 349 1304 1466
intro 1467
= 302 1305
imp 1469 80
all 1470
imp 1471 80
imp 1472 80
all 1473
imp 1474 80
* 108 0
+ 17 1476
= 1477 262
imp 1478 80
all 1479
imp 1480 80
spec 1473 0 429
* 17 0
+ 5 1483
+ 0 67
= 1484 1485
spec 1479 1 429
= 1477 1
= 144 1
* 1 17
+ 0 144
= 1 1491
= 1491 1
+ 0 1490
spec 3 1490 429
= 1491 2
* 1 108
= 238 1497
spec 63 17 429
spec 1498 1 1499
refl 1485
law 1501
subst 1496 67 1490 1500 1502
subst 1493 1494 1490 1495 1503
subst 1492 1485 1490 1504 1502
subst 1489 1490 1485 1505 1500
= 1 144
refl 67
law 1508
subst 1507 67 5 429 1509
subst 833 67 1485 1506 1510
= 1477 25
mul0 17
law 1513
refl 1484
law 1515
subst 1512 1483 0 1514 1516
subst 1488 1399 5 1402 1517
subst 1488 5 1485 1511 1518
mp 1486 1487 1519
intro 1520
mp 1481 1482 1521
intro 1522
mp 1475 429 1523
intro 1524
gen 1525
mp 226 429 1526
intro 1527
dne 1528
intro 1529
gen 1530
gen 1531
mp 332 1468 1532
intro 1533
+ 693 435
+ 652 437
= 1535 1536
imp 1537 80
all 1538
imp 1539 80
imp 1540 80
all 1541
imp 1542 80
+ 123 434
+ 1544 461
+ 1107 463
= 1545 1546
imp 1547 80
all 1548
imp 1549 80
imp 1550 80
all 1551
imp 1552 80
= 725 1536
imp 1554 80
all 1555
imp 1556 80
spec 1551 5 429
spec 1555 1 429
= 725 1
= 1 674
= 674 1
subst 1562 651 612 673 678
subst 1561 279 612 1563 677
subst 615 612 279 1564 649
subst 740 287 288 429 748
subst 604 585 279 1565 1566
= 1 603
subst 1568 584 690 750 748
subst 1560 692 690 724 730
subst 1560 690 584 1569 1570
subst 1560 584 279 1567 1571
mp 280 1559 1572
intro 1573
mp 1557 1558 1574
intro 1575
mp 1553 429 1576
intro 1577
gen 1578
mp 291 429 1579
intro 1580
dne 1581
mp 1543 429 1582
intro 1583
gen 1584
mp 294 429 1585
intro 1586
dne 1587
intro 1588
gen 1589
gen 1590
gen 1591
gen 1592
mp 329 1534 1593
intro 1594
= 917 934
imp 1596 80
all 1597
imp 1598 80
imp 1599 80
all 1600
imp 1601 80
+ 274 437
= 588 1603
imp 1604 80
all 1605
imp 1606 80
imp 1607 80
all 1608
imp 1609 80
spec 1608 1 429
= 304 302
spec 1597 5 429
* 274 17
+ 123 1614
= 1 1615
refl 302
law 1617
subst 1616 302 304 429 1618
mp 1612 1613 1619
intro 1620
mp 1599 1611 1621
intro 1622
mp 1610 429 1623
intro 1624
gen 1625
mp 307 429 1626
intro 1627
dne 1628
mp 1602 429 1629
intro 1630
gen 1631
mp 310 429 1632
intro 1633
dne 1634
intro 1635
gen 1636
gen 1637
gen 1638
mp 324 1595 1639
intro 1640
subst 1562 612 585 650 1563
subst 1560 279 585 1642 429
= 1 725
subst 1644 276 690 1570 729
subst 604 690 276 1645 750
subst 604 276 585 1643 1646
mp 586 602 1647
mp 289 583 1648
intro 1649
mp 581 582 1650
intro 1651
mp 575 429 1652
intro 1653
gen 1654
mp 282 429 1655
intro 1656
dne 1657
mp 504 429 1658
intro 1659
gen 1660
mp 285 429 1661
intro 1662
dne 1663
intro 1664
gen 1665
gen 1666
gen 1667
gen 1668
mp 300 1641 1669
intro 1670
= 303 108
imp 1672 80
all 1673
imp 1674 80
+ 108 142
= 303 1676
imp 1677 80
all 1678
imp 1679 80
= 303 142
imp 1681 80
all 1682
imp 1683 80
= 278 665
imp 1685 80
all 1686
imp 1687 80
= 278 123
imp 1689 80
all 1690
imp 1691 80
imp 1688 1692
imp 1197 1693
= 437 18
imp 1695 80
all 1696
imp 1697 80
= 437 17
imp 1699 80
all 1700
imp 1701 80
imp 1698 1702
imp 1237 1703
all 1704
spec 259 108 429
spec 1705 17 1706
spec 1694 144 1707
= 144 144
spec 1682 5 429
refl 144
law 1711
mp 1709 1710 1712
intro 1713
mp 1684 1708 1714
= 238 261
spec 1678 1 429
= 301 1
= 1 1676
refl 261
law 1720
subst 1719 261 262 429 1721
+ 0 301
= 1 1723
= 1723 1
+ 0 1497
spec 3 1497 429
= 1723 2
* 1 123
= 303 1729
spec 63 108 429
spec 1730 1 1731
refl 262
law 1733
subst 1728 238 1497 1732 1734
subst 1725 1726 1497 1727 1735
subst 1724 262 1497 1736 1734
subst 1718 1497 262 1737 1732
subst 1718 262 261 1722 1738
mp 1716 1717 1739
intro 1740
mp 1680 1715 1741
mp 1675 429 1742
intro 1743
gen 1744
mp 265 429 1745
intro 1746
dne 1747
mp 242 429 1748
intro 1749
gen 1750
mp 268 429 1751
intro 1752
dne 1753
intro 1754
gen 1755
gen 1756
mp 272 1671 1757
intro 1758
= 238 965
imp 1760 80
all 1761
imp 1762 80
= 303 17
imp 1764 80
all 1765
imp 1766 80
= 303 18
imp 1768 80
all 1769
imp 1770 80
imp 1771 1193
imp 1767 1772
= 278 17
imp 1774 80
all 1775
imp 1776 80
= 278 18
imp 1778 80
all 1779
imp 1780 80
imp 1781 1197
imp 1777 1782
all 1783
spec 254 17 429
spec 1784 1 1785
spec 1773 5 1786
mp 250 1787 429
spec 15 5 429
spec 902 1 1789
subst 1193 8 13 1790 429
mp 1763 1788 1791
intro 1792
intro 1793
gen 1794
gen 1795
gen 1796
mp 260 1759 1797
intro 1798
= 303 333
imp 1800 80
all 1801
= 278 108
imp 1803 80
all 1804
imp 1805 80
+ 608 1
= 1807 123
imp 1808 80
all 1809
imp 1810 80
= 17 0
= 1 108
refl 17
law 1814
subst 1813 17 0 429 1815
spec 83 123 429
subst 1237 0 17 1816 1817
intro 1818
= 109 0
imp 1820 80
all 1821
imp 1822 80
spec 236 17 429
+ 0 123
= 662 1825
imp 1826 80
all 1827
imp 1828 80
+ 0 5
= 666 1830
imp 1831 80
all 1832
imp 1833 80
= 124 0
imp 1835 80
all 1836
imp 1837 80
imp 1834 1838
+ 1162 1
= 1840 18
imp 1841 80
all 1842
imp 1843 80
= 710 17
imp 1845 80
all 1846
imp 1847 80
imp 1844 1848
all 1849
spec 162 17 429
spec 1850 0 1851
spec 1839 108 1852
= 1807 1825
imp 1854 80
all 1855
imp 1856 80
= 662 608
imp 1858 80
all 1859
imp 1860 80
+ 274 123
= 1108 1862
imp 1863 80
all 1864
imp 1865 80
+ 1862 1
= 1867 5
imp 1868 80
all 1869
imp 1870 80
imp 1871 1120
imp 1866 1872
+ 0 108
spec 1135 333 1136
spec 1873 1874 1875
= 277 333
= 652 1
imp 1878 1120
spec 106 277 429
spec 1879 333 1880
= 1 608
refl 333
law 1883
subst 1882 333 277 681 1884
mp 1877 1881 1885
mp 1861 1876 1886
= 124 1825
imp 1888 80
all 1889
imp 1890 80
= 1867 274
imp 1892 80
all 1893
imp 1894 80
imp 1150 1871
imp 1895 1896
+ 434 274
+ 1898 1
= 1899 17
imp 1900 80
all 1901
imp 1902 80
= 1899 5
imp 1904 80
all 1905
imp 1906 80
imp 104 1907
imp 1903 1908
all 1909
spec 121 333 429
spec 1910 108 1911
spec 1897 1874 1912
mp 1811 1913 429
= 108 1874
= 123 1
imp 1916 1150
spec 106 108 429
spec 1917 1874 1918
= 1 1825
spec 3 108 429
refl 1874
law 1922
subst 1920 1874 108 1921 1923
mp 1915 1919 1924
mp 1891 1914 1925
mp 1857 1887 1926
mp 1829 1853 1927
mp 1823 1824 1928
mp 1812 1819 1929
intro 1930
+ 275 1
= 1932 123
imp 1933 80
all 1934
imp 1935 80
= 1807 275
imp 1937 80
all 1938
imp 1939 80
= 1867 576
imp 1941 80
all 1942
imp 1943 80
+ 576 1
= 1945 5
imp 1946 80
all 1947
imp 1948 80
imp 1949 1871
imp 1944 1950
spec 1910 303 1911
spec 1951 108 1952
= 333 303
= 608 1
imp 1955 1871
spec 106 333 429
spec 1956 303 1957
= 1 275
refl 303
law 1960
subst 1959 303 333 429 1961
mp 1954 1958 1962
mp 1940 1953 1963
+ 1614 1
= 1965 123
imp 1966 80
all 1967
imp 1968 80
= 1932 1614
imp 1970 80
all 1971
imp 1972 80
* 434 108
= 1945 1974
imp 1975 80
all 1976
imp 1977 80
+ 1974 1
= 1979 5
imp 1980 80
all 1981
imp 1982 80
imp 1983 1949
imp 1978 1984
+ 593 1
= 1986 17
imp 1987 80
all 1988
imp 1989 80
= 1986 5
imp 1991 80
all 1992
imp 1993 80
imp 104 1994
imp 1990 1995
all 1996
spec 121 303 429
spec 1997 301 1998
spec 1985 108 1999
= 1170 434
imp 2001 80
all 2002
imp 2003 80
= 1945 435
imp 2005 80
all 2006
imp 2007 80
imp 104 2008
imp 2004 2009
+ 460 1
= 2011 460
imp 2012 80
all 2013
imp 2014 80
* 460 17
+ 2016 1
= 2017 461
imp 2018 80
all 2019
imp 2020 80
imp 104 2021
imp 2015 2022
all 2023
+ 527 1
= 2025 108
imp 2026 80
all 2027
imp 2028 80
* 527 17
+ 2030 1
= 2031 144
imp 2032 80
all 2033
imp 2034 80
imp 104 2035
imp 2029 2036
all 2037
all 2038
spec 153 123 429
spec 2039 123 2040
spec 2024 1 2041
spec 2010 5 2042
spec 88 123 429
mp 1160 2043 2044
mp 200 2045 1055
mp 1973 2000 2046
= 301 108
= 1614 1
imp 2049 1983
spec 106 301 429
spec 2050 108 2051
mp 2048 2052 429
mp 1969 2047 2053
mp 1936 1964 2054
mp 1811 1931 2055
mp 1806 429 2056
intro 2057
= 437 123
imp 2059 80
all 2060
imp 2061 80
spec 2060 1 429
= 934 608
= 679 633
= 435 123
imp 2065 2066
+ 1 2016
= 2068 13
= 2016 5
imp 2069 2070
all 2071
spec 46 278 429
spec 2072 108 2073
spec 2067 123 2074
= 436 1
+ 1614 278
+ 1974 435
= 2078 1
* 274 25
* 434 131
= 2081 1
= 2081 437
refl 2080
law 2084
subst 2083 25 5 429 2085
subst 2082 275 608 429 2086
= 1 2081
* 434 109
+ 1974 437
= 2089 2090
* 460 8
+ 461 463
= 2092 2093
all 2094
spec 71 274 429
spec 2095 17 2096
spec 2091 1 2097
subst 2088 2080 2077 2098 2085
subst 2079 2080 608 2087 2099
= 436 679
= 1 1974
refl 1614
law 2103
subst 2102 1614 123 429 2104
refl 934
law 2106
subst 2101 123 1614 2105 2107
subst 2076 2077 608 2100 2108
mp 2064 2075 2109
mp 1803 2063 2110
intro 2111
mp 2062 429 2112
intro 2113
gen 2114
mp 103 429 2115
intro 2116
dne 2117
mp 1806 429 2118
intro 2119
mp 196 2058 2120
intro 2121
dne 2122
mp 1806 429 2123
intro 2124
gen 2125
mp 1802 429 2126
intro 2127
dne 2128
mp 1767 429 2129
intro 2130
gen 2131
mp 241 429 2132
intro 2133
dne 2134
intro 2135
intro 2136
gen 2137
gen 2138
gen 2139
mp 255 1799 2140
intro 2141
spec 210 1 429
spec 209 0 2143
mp 235 2144 429
spec 93 1 429
mp 93 2145 2146
intro 2147
gen 2148
mp 237 2142 2149
intro 2150
+ 144 1
= 2152 17
imp 2153 80
all 2154
imp 2155 80
= 109 144
imp 2157 80
all 2158
imp 2159 80
= 124 142
imp 2161 80
all 2162
imp 2163 80
= 143 5
imp 2165 80
all 2166
imp 2167 80
imp 2168 880
imp 2164 2169
imp 104 1150
imp 1848 2171
all 2172
spec 121 17 429
spec 2173 67 2174
spec 2170 5 2175
= 124 301
imp 2177 80
all 2178
imp 2179 80
imp 216 2180
spec 222 17 429
spec 2181 1 2182
= 0 1
imp 2184 80
imp 2185 216
imp 93 2186
spec 206 0 429
spec 2187 1 2188
mp 93 2189 2146
refl 0
law 2191
subst 187 0 1 429 2192
mp 187 429 2193
intro 2194
mp 2185 2190 2195
mp 216 2183 2196
mp 2160 2176 2197
imp 1489 2168
spec 106 67 429
spec 2199 5 2200
mp 224 2201 429
mp 2156 2198 2202
intro 2203
= 5 0
= 144 238
subst 2206 1 0 429 1509
subst 1489 1483 0 1514 2207
subst 833 67 0 2208 1510
mp 2205 429 2209
intro 2210
mp 188 2204 2211
mp 113 429 2212
intro 2213
gen 2214
mp 226 429 2215
intro 2216
dne 2217
intro 2218
intro 2219
gen 2220
gen 2221
mp 231 2151 2222
intro 2223
* 17 51
+ 2225 1
= 2226 66
imp 2227 80
all 2228
imp 2229 80
= 25 2225
imp 2231 80
all 2232
imp 2233 80
* 108 51
= 109 2235
imp 2236 80
all 2237
imp 2238 80
+ 2235 1
= 2240 5
imp 2241 80
all 2242
imp 2243 80
imp 2244 117
imp 2239 2245
* 5 51
spec 1088 2247 1089
spec 2246 56 2248
= 5 2247
spec 1057 2247 1058
= 1 2225
spec 53 5 429
refl 2247
law 2254
subst 2252 2247 5 2253 2255
mp 2250 2251 2256
mp 2234 2249 2257
= 25 17
imp 2259 80
all 2260
imp 2261 80
= 2240 144
imp 2263 80
all 2264
imp 2265 80
imp 216 2266
imp 1142 2267
= 143 301
imp 2269 80
all 2270
imp 2271 80
imp 104 2272
imp 1146 2273
all 2274
= 710 108
imp 2276 80
all 2277
imp 2278 80
= 1965 144
imp 2280 80
all 2281
imp 2282 80
imp 104 2283
imp 2279 2284
all 2285
all 2286
spec 153 5 429
spec 2287 5 2288
spec 2275 51 2289
spec 2268 1 2290
spec 88 5 429
mp 2262 2291 2292
mp 216 2293 429
mp 2230 2258 2294
intro 2295
gen 2296
gen 2297
mp 223 2224 2298
intro 2299
spec 897 1 898
spec 971 5 2301
imp 833 80
imp 2303 884
imp 117 2304
spec 206 5 429
spec 2305 1 2306
mp 104 2307 429
mp 183 2308 429
mp 182 2302 2309
mp 200 2310 429
mp 996 997 2311
intro 2312
dne 2313
intro 2314
intro 2315
gen 2316
gen 2317
mp 211 2300 2318
intro 2319
spec 194 1 429
mp 188 2321 429
= 447 108
imp 2323 80
all 2324
imp 2325 80
spec 2324 1 429
+ 446 5
= 2328 1
= 1 129
refl 131
law 2331
subst 2330 131 17 429 2332
subst 1813 17 131 2333 1815
= 2328 124
= 1 17
refl 5
law 2337
subst 2336 5 189 429 2338
+ 51 904
+ 108 189
+ 123 6
= 1 2342
= 2342 1
+ 108 212
+ 51 5
+ 123 2346
= 2347 1
+ 51 109
+ 51 665
= 2350 212
spec 634 1 635
refl 2349
law 2353
subst 2351 109 904 2352 2354
+ 123 212
+ 51 124
= 2356 2357
+ 274 8
+ 5 710
= 2359 2360
all 2361
spec 34 108 429
spec 2362 51 2363
spec 2358 1 2364
subst 2348 2349 2340 2355 2365
= 2342 124
= 6 1
+ 1 51
spec 15 1 429
spec 14 51 2370
+ 5 51
= 1 2372
= 2372 1
+ 1 0
s 2375
s 1399
= 2377 189
add0 1
law 2379
refl 2376
law 2381
subst 2378 2375 1 2380 2382
addS 1 0
law 2384
subst 2374 2376 189 2383 2385
refl 2369
law 2387
subst 2373 2369 189 2386 2388
subst 2368 2369 212 2371 2389
refl 2341
law 2391
subst 2367 189 212 2390 2392
subst 2344 2345 2340 2366 2393
subst 2343 2341 2340 2394 2392
+ 51 108
+ 2396 1
+ 51 123
+ 2398 5
= 2399 1
+ 2398 1
= 2401 2357
+ 2346 1
+ 51 8
= 2403 2404
all 2405
spec 23 51 429
spec 2406 108 2407
spec 2402 1 2408
subst 2400 2349 2340 2355 2409
= 2328 13
= 446 1
+ 108 51
spec 634 51 635
+ 123 51
= 1 2415
= 2415 1
s 1276
s 1434
= 2419 189
add0 108
law 2421
refl 2418
law 2423
subst 2420 1276 108 2422 2424
addS 108 0
law 2426
subst 2417 2418 391 2425 2427
refl 2413
law 2429
subst 2416 2413 391 2428 2430
subst 2412 2413 2396 2414 2431
refl 392
law 2433
subst 2411 391 2396 2432 2434
subst 2329 2397 2340 2410 2435
subst 2329 2340 2341 2395 2436
subst 2335 189 5 2339 2437
subst 2329 131 17 2334 2438
mp 966 2327 2439
intro 2440
mp 2326 429 2441
intro 2442
gen 2443
mp 192 2322 2444
intro 2445
dne 2446
mp 969 429 2447
intro 2448
= 108 109
subst 2450 0 1 1279 1287
subst 456 25 5 429 2451
mp 37 429 2452
intro 2453
dne 2454
mp 969 429 2455
intro 2456
mp 188 2449 2457
intro 2458
dne 2459
mp 969 429 2460
intro 2461
gen 2462
mp 103 429 2463
intro 2464
dne 2465
intro 2466
intro 2467
gen 2468
gen 2469
mp 207 2320 2470
intro 2471
imp 182 80
= 8 164
imp 2474 80
all 2475
imp 2476 80
imp 2473 2477
all 2478
imp 202 2479
all 2480
imp 93 80
imp 2482 235
all 2483
ind 202
mp 93 429 2146
intro 2486
dne 2487
intro 2488
gen 2489
mp 2484 2485 2490
= 25 391
imp 2492 80
all 2493
imp 2494 80
= 8 446
imp 2496 80
all 2497
imp 2498 80
spec 171 1 429
spec 170 17 2500
imp 880 80
= 8 123
imp 2503 80
all 2504
imp 2505 80
imp 2502 2506
spec 2507 1 429
= 447 6
imp 2509 80
all 2510
imp 2511 80
imp 880 2512
spec 171 17 429
spec 2513 1 2514
mp 117 2515 429
subst 894 189 5 2339 2516
mp 969 429 2517
intro 2518
mp 1031 2508 2519
mp 832 2501 2520
subst 2499 189 5 2339 2521
mp 2495 429 2522
intro 2523
gen 2524
mp 192 2322 2525
intro 2526
dne 2527
mp 2477 429 2528
intro 2529
= 8 391
imp 2531 80
all 2532
imp 2533 80
spec 93 6 429
subst 2534 0 1 1279 2535
mp 2477 429 2536
intro 2537
mp 188 2530 2538
intro 2539
dne 2540
intro 2541
gen 2542
intro 2543
gen 2544
mp 2481 2491 2545
mp 203 2472 2546
intro 2547
= 189 0
imp 2549 80
= 6 189
imp 2551 80
all 2552
imp 2553 80
imp 2550 2554
imp 194 2555
all 2556
= 0 0
imp 2558 80
= 0 189
imp 2560 80
all 2561
imp 2562 80
imp 2559 2563
ind 194
mp 2558 429 2192
intro 2566
dne 2567
intro 2568
mp 2564 2565 2569
= 189 189
spec 2552 1 429
refl 189
law 2573
mp 2571 2572 2574
intro 2575
intro 2576
intro 2577
gen 2578
mp 2557 2570 2579
mp 195 2548 2580
intro 2581
mp 182 2302 429
spec 106 1 429
spec 105 5 2584
subst 2336 5 1 429 2338
mp 1048 2585 2586
mp 200 2583 2587
mp 996 997 2588
intro 2589
intro 2590
gen 2591
gen 2592
mp 186 2582 2593
intro 2594
nz 1
law 2596
+ 5 189
= 2598 1399
+ 1 6
= 2600 2375
= 6 0
imp 2601 2602
+ 1 164
= 2604 13
= 164 5
imp 2605 2606
all 2607
spec 46 189 429
spec 2608 0 2609
spec 2603 5 2610
+ 17 6
= 2612 1
+ 164 5
= 2614 1
subst 2615 5 1399 1405 429
+ 51 13
= 1 2614
+ 51 17
+ 2619 5
= 2620 1
+ 51 18
= 2622 212
refl 2404
law 2624
subst 2623 8 13 1790 2625
+ 2619 1
+ 51 25
= 2627 2628
spec 2406 5 2407
spec 2629 1 2630
subst 2621 2404 2617 2626 2631
= 2614 13
= 164 1
spec 902 51 1789
+ 17 51
= 1 2636
= 2636 1
s 1275
= 2639 189
refl 2377
law 2641
subst 2640 1399 5 1402 2642
addS 5 0
law 2644
subst 2638 2377 6 2643 2645
refl 2372
law 2647
subst 2637 2372 6 2646 2648
subst 2634 2372 2346 2635 2649
refl 7
law 2651
subst 2633 6 2346 2650 2652
subst 2615 2403 2617 2632 2653
subst 2618 7 2617 2654 2652
+ 5 212
+ 17 2346
= 2657 1
+ 17 212
= 2659 2628
+ 108 8
+ 5 109
= 2661 2662
all 2663
spec 34 5 429
spec 2664 51 2665
spec 2660 1 2666
subst 2658 2404 2617 2626 2667
= 2612 25
refl 2598
law 2670
subst 2669 189 212 2390 2671
subst 2613 2656 2617 2668 2672
subst 2613 2617 7 2655 2673
subst 2613 7 1399 2616 2674
mp 2599 2611 2675
mp 2549 2597 2676
mp 80 429 2677
intro 2678
gen 2679
mp 175 429 2680
intro 2681
dne 2682
intro 2683
gen 2684
mp 178 2595 2685
intro 2686
= 392 164
imp 2688 80
all 2689
imp 2690 80
spec 2689 1 429
+ 391 5
= 2693 189
subst 2336 5 25 1256 2338
= 2693 1
+ 51 42
s 25
s 131
= 1 2699
= 2699 1
+ 42 51
+ 367 51
= 2703 1
+ 1 2619
= 2656 2404
spec 34 1 429
spec 33 51 2707
spec 2706 17 2708
+ 1 2636
+ 5 2413
= 2711 8
spec 905 51 906
refl 2710
law 2714
subst 2712 2636 2619 2713 2715
= 998 2662
spec 23 1 429
spec 22 17 2718
spec 2717 51 2719
subst 2704 2710 2705 2716 2720
subst 2704 2705 2697 2709 2721
s 42
= 1 2703
+ 42 0
s 2725
+ 367 0
s 2727
= 2728 189
add0 42
law 2730
refl 2726
law 2732
subst 2729 2725 42 2731 2733
addS 42 0
law 2735
subst 2704 2726 2723 2734 2736
refl 2702
law 2738
subst 2724 2702 2723 2737 2739
= 2699 189
refl 2698
law 2742
subst 2741 25 42 907 2743
subst 2701 2723 2702 2740 2744
subst 2701 2702 2697 2722 2745
subst 2700 2698 2697 2746 2743
+ 2396 5
= 2748 1
+ 51 131
= 2750 212
refl 2628
law 2752
subst 2751 25 42 907 2753
= 2397 2349
spec 2406 17 2407
spec 2755 1 2756
subst 2749 2628 2697 2754 2757
= 2693 13
= 391 1
= 1 2413
= 2413 1
= 2418 189
refl 2639
law 2764
subst 2763 1275 17 1286 2765
addS 17 0
law 2767
subst 2762 2639 164 2766 2768
refl 2636
law 2770
subst 2761 2636 164 2769 2771
subst 2760 2636 2619 2713 2772
refl 165
law 2774
subst 2759 164 2619 2773 2775
subst 2696 2627 2697 2758 2776
subst 2696 2697 2698 2747 2777
subst 2694 25 5 2695 2778
mp 166 2692 2779
intro 2780
mp 2691 429 2781
intro 2782
gen 2783
mp 103 429 2784
intro 2785
dne 2786
intro 2787
gen 2788
gen 2789
mp 172 2687 2790
intro 2791
spec 126 1 429
+ 109 5
= 2794 18
= 666 109
= 665 108
imp 2796 2797
= 1161 8
= 487 5
imp 2799 2800
all 2801
spec 40 109 429
spec 2802 17 2803
spec 2798 5 2804
+ 665 17
= 2806 1
+ 1 367
+ 129 5
= 1 2809
= 2809 1
+ 273 5
= 2812 1
+ 5 904
spec 2664 1 2665
spec 32 108 2815
+ 17 665
= 2817 25
refl 2662
law 2819
subst 2818 109 904 2352 2820
+ 17 124
= 1007 2822
= 155 2661
all 2824
spec 23 5 429
spec 2825 108 2826
spec 2823 1 2827
subst 2813 2662 2814 2821 2828
subst 2813 2814 2808 2816 2829
= 2809 13
spec 634 5 635
refl 155
law 2833
subst 2831 131 367 2832 2834
subst 2811 998 2808 2830 2835
subst 2810 155 2808 2836 2834
+ 904 5
+ 846 17
= 2839 1
+ 1 131
+ 5 129
= 2842 8
refl 2841
law 2844
subst 2843 131 367 2832 2845
+ 846 1
= 2847 624
spec 22 108 2718
spec 2848 5 2849
subst 2840 2841 2808 2846 2850
= 2806 42
refl 2794
law 2853
subst 2852 109 904 2352 2854
subst 2807 2838 2808 2851 2855
subst 2807 2808 155 2837 2856
subst 2807 155 18 429 2857
mp 2795 2805 2858
mp 110 2793 2859
intro 2860
mp 128 429 2861
intro 2862
gen 2863
mp 158 429 2864
intro 2865
dne 2866
intro 2867
gen 2868
gen 2869
gen 2870
mp 163 2792 2871
intro 2872
* 274 108
+ 2874 1
= 2875 142
imp 2876 80
all 2877
imp 2878 80
* 434 123
+ 2880 1
= 2881 2874
imp 2882 80
all 2883
imp 2884 80
* 5 108
+ 2886 303
+ 2874 2887
= 2888 142
spec 2883 2887 429
* 17 123
+ 2891 61
+ 2880 2892
= 2893 1497
= 1 274
= 1 506
refl 1162
law 2897
subst 2896 1162 123 429 2898
refl 123
law 2900
subst 2895 123 1162 2899 2901
* 506 5
+ 2891 2903
+ 2880 2904
* 506 1
= 2905 2906
= 1 665
refl 109
law 2909
subst 2908 109 17 429 2910
subst 1813 17 109 2911 1815
= 2905 1
* 108 274
+ 2886 2914
+ 611 2915
+ 61 2916
* 1162 109
* 506 665
= 1 2919
= 2919 1
* 861 904
* 788 846
= 2923 1
+ 61 2886
+ 611 2914
+ 2925 2926
* 5 17
+ 2928 2891
* 123 434
+ 618 2930
+ 2929 2931
= 2932 1
+ 2886 2926
+ 61 2934
+ 2891 2931
+ 2928 2936
+ 2928 1
= 2937 2938
+ 2891 619
+ 2891 1
+ 618 2941
= 2940 2942
+ 2914 8
+ 2914 1
+ 5 2945
= 2944 2946
all 2947
spec 34 2886 429
spec 2948 611 2949
spec 2943 2914 2950
refl 2935
law 2952
subst 2939 2934 2916 2951 2953
+ 2929 1
+ 2928 2941
= 2955 2956
* 17 108
+ 2958 5
+ 2959 1
+ 2958 8
= 2960 2961
all 2962
spec 23 61 429
spec 2963 2886 2964
spec 2957 2926 2965
subst 2933 2935 2917 2954 2966
* 5 904
* 274 904
+ 2968 2969
* 17 846
* 434 846
+ 2971 2972
= 2973 1
+ 2925 2969
+ 2929 2972
= 2976 2955
= 2972 1
+ 278 2874
+ 435 2880
= 2980 1
+ 611 2874
+ 618 2880
= 2983 619
spec 639 108 640
refl 2982
law 2986
subst 2984 2874 2914 2985 2987
+ 1 2880
= 2980 2989
refl 2979
law 2991
subst 2990 278 611 641 2992
subst 2981 2982 2926 2988 2993
* 434 8
+ 435 437
= 2995 2996
spec 2095 1 2096
spec 2997 108 2998
subst 2978 2979 2926 2994 2999
refl 2975
law 3001
subst 2977 2969 2926 3000 3002
+ 1 2972
= 2973 3004
= 2971 1
+ 56 2886
+ 66 2891
+ 1 2891
= 3008 3009
= 67 1490
spec 63 5 429
spec 3011 1 3012
refl 3007
law 3014
subst 3010 56 61 3013 3015
* 108 8
+ 144 238
= 3017 3018
all 3019
spec 71 5 429
spec 3020 1 3021
spec 69 108 3022
subst 3006 3007 2925 3016 3023
refl 2970
law 3025
subst 3005 2968 2925 3024 3026
subst 2974 2975 2927 3003 3027
* 788 1
+ 67 437
= 3029 3030
* 131 1
+ 238 56
= 3032 3033
all 3034
spec 77 5 429
spec 3035 274 3036
spec 3031 904 3037
subst 2924 2970 2927 3028 3038
subst 2924 2927 2917 2967 3039
* 861 109
* 788 665
= 3042 3029
refl 3041
law 3044
subst 3043 109 904 2352 3045
* 1 665
= 2919 3047
+ 1 434
= 1170 3049
spec 15 274 429
spec 3050 5 3051
refl 2918
law 3053
subst 3048 1162 861 3052 3054
subst 2921 3041 2922 3046 3055
subst 2921 2922 2917 3040 3056
subst 2920 2918 2917 3057 3054
+ 611 2886
+ 61 3059
+ 2914 3060
+ 618 2891
+ 2928 3062
+ 2930 3063
= 3064 1
+ 2914 3059
+ 61 3066
+ 2930 3062
+ 2928 3068
= 3069 2938
= 3068 1
+ 2914 2886
+ 611 3072
+ 2930 2891
+ 618 3074
= 3075 619
+ 2930 1
+ 1 2930
= 3077 3078
spec 15 2914 429
spec 3079 2886 3080
refl 3073
law 3082
subst 3076 3072 2915 3081 3083
+ 2930 619
+ 618 3077
= 3085 3086
* 274 460
+ 3088 8
+ 3088 1
+ 5 3090
= 3089 3091
all 3092
spec 34 2914 429
spec 3093 611 3094
spec 3087 2886 3095
subst 3071 3073 2916 3084 3096
refl 3067
law 3098
subst 3070 3066 2916 3097 3099
+ 2930 2938
+ 2928 3077
= 3101 3102
spec 3093 61 3094
spec 3103 3059 3104
subst 3065 3067 2917 3100 3105
* 1162 1
+ 2886 3107
+ 2914 3108
+ 2930 2904
= 3110 3077
= 2904 1
+ 61 611
+ 2886 3113
+ 2928 618
+ 2891 3115
= 3116 1
+ 2886 611
+ 61 3118
+ 2891 618
+ 2928 3120
= 3121 2938
= 2941 3009
spec 15 2886 429
spec 3123 611 3124
refl 3119
law 3126
subst 3122 3118 3059 3125 3127
+ 2891 2938
= 3129 2956
spec 2948 61 2949
spec 3130 611 3131
subst 3117 3119 3060 3128 3132
= 2904 2941
= 2903 1
* 861 1
* 788 5
= 3137 1
+ 56 278
+ 66 435
= 3140 1
+ 61 278
+ 2928 435
= 3143 2938
refl 3142
law 3145
subst 3144 278 611 641 3146
= 3140 679
refl 3139
law 3149
subst 3148 56 61 3013 3150
subst 3141 3142 3113 3147 3151
spec 3031 1 3037
subst 3138 3139 3113 3152 3153
= 2903 61
refl 3107
law 3156
subst 3155 1162 861 3052 3157
subst 3135 3136 3113 3154 3158
refl 3108
law 3160
subst 3134 3107 3113 3159 3161
subst 3112 3114 3060 3133 3162
refl 3109
law 3164
subst 3111 3108 3060 3163 3165
+ 1 2904
= 2905 3167
+ 2874 3108
refl 3169
law 3170
subst 3168 2874 2914 2985 3171
subst 2913 3109 3061 3166 3172
subst 2913 3061 2917 3106 3173
subst 2913 2917 2918 3058 3174
subst 2907 109 17 2912 3175
subst 2894 1162 123 2902 3176
mp 2889 2890 3177
intro 3178
mp 2885 429 3179
intro 3180
gen 3181
mp 112 429 3182
intro 3183
dne 3184
mp 2879 429 3185
intro 3186
gen 3187
mp 127 429 3188
intro 3189
dne 3190
intro 3191
intro 3192
gen 3193
gen 3194
gen 3195
gen 3196
mp 154 2873 3197
intro 3198
+ 605 1
= 3200 129
imp 3201 80
all 3202
imp 3203 80
+ 434 123
+ 3205 1
= 3206 605
imp 3207 80
all 3208
imp 3209 80
+ 605 8
= 3211 129
spec 3208 8 429
+ 3205 18
= 3214 904
= 3214 1175
= 3214 1
+ 5 693
+ 1 3218
+ 1162 109
+ 506 665
= 1 3221
= 3221 1
+ 861 904
+ 788 846
= 3225 1
+ 1 693
+ 5 3227
spec 32 693 2815
+ 274 904
+ 5 3230
+ 434 846
+ 17 3232
= 3233 25
= 3232 1
+ 1 605
+ 5 3205
= 3237 8
spec 3050 108 3051
refl 3236
law 3240
subst 3238 605 693 3239 3241
+ 434 8
+ 5 1170
= 3243 3244
+ 460 8
+ 5 2011
= 3246 3247
all 3248
spec 34 274 429
spec 3249 1 3250
spec 3245 108 3251
subst 3235 3236 3227 3242 3252
refl 3231
law 3254
subst 3234 3230 3227 3253 3255
+ 788 1
+ 17 1170
= 3257 3258
spec 2825 274 2826
spec 3259 904 3260
subst 3226 3231 3228 3256 3261
subst 3226 3228 3219 3229 3262
+ 861 109
+ 788 665
= 3265 3257
refl 3264
law 3267
subst 3266 109 904 2352 3268
+ 1 665
= 3221 3270
refl 3220
law 3272
subst 3271 1162 861 3052 3273
subst 3223 3264 3224 3269 3274
subst 3223 3224 3219 3263 3275
subst 3222 3220 3219 3276 3273
+ 693 13
+ 1544 965
= 3279 1
+ 1 861
+ 108 3281
+ 5 788
+ 123 3283
= 3284 1
+ 108 861
+ 1 3286
+ 123 788
+ 5 3288
= 3289 8
+ 123 25
= 3291 2822
spec 2362 5 2363
spec 3292 274 3293
refl 3287
law 3295
subst 3290 3286 3218 3294 3296
spec 2362 1 2363
spec 625 861 3298
subst 3285 3287 3219 3297 3299
+ 274 13
+ 108 3301
+ 434 965
+ 123 3303
= 3304 124
= 3303 1
+ 1 1162
+ 5 506
= 3308 8
refl 3307
law 3310
subst 3309 1162 861 3052 3311
spec 3245 5 3251
subst 3306 3307 3281 3312 3313
refl 3302
law 3315
subst 3305 3301 3281 3314 3316
+ 1544 1
+ 123 1170
= 3318 3319
= 1840 2359
all 3321
spec 23 108 429
spec 3322 274 3323
spec 3320 13 3324
subst 3280 3302 3282 3317 3325
subst 3280 3282 3219 3300 3326
+ 693 8
+ 1544 18
= 3329 3318
refl 3328
law 3331
subst 3330 8 13 1790 3332
+ 1 18
= 3214 3334
refl 3211
law 3336
subst 3335 605 693 3239 3337
subst 3217 3328 3278 3333 3338
subst 3217 3278 3219 3327 3339
subst 3217 3219 3220 3277 3340
subst 3216 109 17 2912 3341
subst 3215 1162 123 2902 3342
mp 3212 3213 3343
intro 3344
mp 3210 429 3345
intro 3346
gen 3347
mp 112 429 3348
intro 3349
dne 3350
mp 3204 429 3351
intro 3352
gen 3353
mp 127 429 3354
intro 3355
dne 3356
intro 3357
intro 3358
gen 3359
gen 3360
gen 3361
gen 3362
mp 141 3199 3363
intro 3364
= 623 17
spec 2277 8 429
+ 274 18
= 3368 1
= 3368 13
= 1 123
= 1 487
refl 665
law 3373
subst 3372 665 108 429 3374
refl 108
law 3376
subst 3371 108 665 3375 3377
+ 1 846
+ 487 5
= 1 3380
= 3380 1
+ 777 5
= 3383 1
+ 5 633
spec 32 123 2815
+ 17 1162
= 3387 25
spec 712 1 713
refl 624
law 3390
subst 3388 124 633 3389 3391
+ 17 710
= 1019 3393
spec 2825 123 2826
spec 3394 1 3395
subst 3384 624 3385 3392 3396
subst 3384 3385 3379 3386 3397
= 3380 13
spec 712 5 713
refl 666
law 3401
subst 3399 665 846 3400 3402
subst 3382 2847 3379 3398 3403
subst 3381 666 3379 3404 3402
+ 123 13
+ 274 965
= 3407 1
+ 5 487
= 3409 8
refl 3270
law 3411
subst 3410 665 846 3400 3412
all 3245
spec 34 123 429
spec 3414 1 3415
spec 2361 5 3416
subst 3408 3270 3379 3413 3417
= 3368 710
refl 623
law 3420
subst 3419 8 13 1790 3421
subst 3369 3406 3379 3418 3422
subst 3369 3379 666 3405 3423
subst 3370 665 108 3378 3424
subst 3369 109 17 2912 3425
mp 3366 3367 3426
intro 3427
mp 2279 429 3428
intro 3429
gen 3430
mp 112 429 3431
intro 3432
dne 3433
mp 1085 429 3434
intro 3435
gen 3436
mp 112 429 3437
intro 3438
dne 3439
intro 3440
intro 3441
gen 3442
gen 3443
gen 3444
mp 122 3365 3445
intro 3446
= 1399 1
spec 102 0 429
= 1275 1
subst 3450 5 1 429 1402
mp 3448 3449 3451
intro 3452
intro 3453
gen 3454
gen 3455
mp 107 3447 3456
intro 3457
= 2369 189
spec 96 51 429
= 1 6
subst 3461 189 212 2390 2574
subst 2374 212 189 3462 2371
mp 3459 3460 3463
intro 3464
gen 3465
mp 99 3458 3466
intro 3467
spec 91 1 429
spec 3 1 429
mp 3 3469 3470
intro 3471
gen 3472
mp 94 3468 3473
intro 3474
= 2375 1
spec 86 0 429
mp 3476 3477 2380
intro 3478
gen 3479
mp 89 3475 3480
intro 3481
* 1 0
= 3483 0
spec 81 0 429
mul0 1
law 3486
mp 3484 3485 3487
intro 3488
gen 3489
mp 84 3482 3490
intro 3491
* 333 5
= 3493 1
* 1 18
* 5 333
= 3496 1
+ 1490 61
+ 2886 2928
= 3499 1
+ 67 61
+ 144 2928
= 3502 2152
spec 63 1 429
spec 62 5 3504
refl 3501
law 3506
subst 3503 61 56 3505 3507
+ 1 2928
= 3499 3509
spec 62 17 3504
refl 3498
law 3512
subst 3510 1490 67 3511 3513
subst 3500 3501 74 3508 3514
* 5 109
+ 2886 56
= 3516 3517
spec 71 1 429
spec 70 17 3519
spec 3518 5 3520
subst 3497 3498 74 3515 3521
* 333 1
* 1 333
= 3523 3524
spec 63 18 429
spec 3525 1 3526
subst 3494 3495 74 3522 3527
gen 3528
gen 3529
gen 3530
mp 78 3492 3531
intro 3532
* 17 2598
* 17 189
+ 66 3535
= 3534 3536
imp 69 3537
all 3538
* 5 2375
* 5 0
+ 56 3541
= 3540 3542
ind 69
* 17 1399
= 3545 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 3549 3550
= 1 1483
mul0 5
law 3553
refl 3541
law 3555
subst 3552 3541 0 3554 3556
refl 3548
law 3558
subst 3551 0 3541 3557 3559
= 1 3549
add0 56
law 3562
subst 3561 3548 56 3563 3559
subst 3547 3548 3542 3560 3564
= 3545 67
refl 3540
law 3567
subst 3566 2375 1 2380 3568
subst 3546 56 3542 3565 3569
mp 3543 3544 3570
* 108 2612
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
* 108 17
+ 3583 144
+ 3584 108
= 3585 1
+ 67 17
+ 66 3587
+ 144 108
+ 3583 3589
+ 3583 1
= 3590 3591
* 108 6
= 1 3593
mulS 17 1
law 3595
refl 3535
law 3597
subst 3594 3535 3587 3596 3598
refl 3588
law 3600
subst 3592 3587 3535 3599 3601
+ 3584 1
+ 3583 2152
= 3603 3604
* 123 108
+ 3606 5
+ 3607 1
+ 3606 8
= 3608 3609
all 3610
spec 23 66 429
spec 3611 67 3612
spec 3605 17 3613
subst 3586 3588 3536 3602 3614
= 3580 904
refl 3578
law 3617
subst 3616 65 68 429 3618
subst 3581 3582 3536 3615 3619
mulS 17 8
law 3621
subst 3577 3578 3536 3620 3622
= 3572 238
addS 5 1
law 3625
refl 3534
law 3627
subst 3624 2598 9 3626 3628
subst 3573 3574 3536 3623 3629
intro 3630
gen 3631
mp 3539 3571 3632
gen 3633
gen 3634
mp 72 3533 3635
intro 3636
* 5 189
* 189 5
= 3638 3639
imp 62 3640
all 3641
= 3483 48
ind 62
= 3541 1
* 0 5
= 1 3646
spec 49 1 429
refl 48
law 3649
subst 3647 48 0 3648 3650
subst 3645 0 48 3651 3487
mp 3643 3644 3652
* 17 6
= 3654 1
+ 56 5
+ 66 17
= 3657 1
+ 61 5
* 6 17
= 1 3660
spec 59 1 429
spec 58 5 3662
refl 3639
law 3664
subst 3661 3639 3659 3663 3665
= 3657 42
refl 3656
law 3668
subst 3667 56 61 429 3669
subst 3658 3659 3639 3666 3670
mulS 5 1
law 3672
subst 3655 3656 3639 3671 3673
intro 3674
gen 3675
mp 3642 3653 3676
gen 3677
mp 64 3637 3678
intro 3679
* 6 189
+ 3638 189
= 3681 3682
imp 58 3683
all 3684
* 189 0
+ 3483 0
= 3686 3687
ind 58
* 6 0
= 3690 1
+ 3541 0
= 1 3692
add0 3483
law 3694
refl 3687
law 3696
subst 3693 3687 3483 3695 3697
= 1 3541
refl 3483
law 3700
subst 3699 3483 0 3487 3701
subst 2184 3483 3687 3698 3702
mul0 189
law 3704
subst 3691 0 3687 3703 3705
mp 3688 3689 3706
* 164 6
= 3708 1
+ 55 6
* 164 5
+ 3711 164
= 3712 1
+ 57 6
+ 66 5
+ 3715 164
= 3716 1
+ 57 5
s 3718
+ 3715 17
s 3720
= 3721 1
+ 3656 1
s 3723
+ 3657 5
s 3725
= 3726 1
+ 3656 189
+ 3657 6
= 3729 2600
= 1 3654
refl 3638
law 3732
subst 3731 3638 3656 3673 3733
refl 3728
law 3735
subst 3730 3656 3638 3734 3736
= 1 3729
addS 3656 1
law 3739
subst 3738 3728 3724 3740 3736
subst 3727 3728 3682 3737 3741
= 3721 189
+ 3715 1
+ 3550 5
= 3744 3745
+ 3583 5
+ 3747 1
+ 3591 5
= 3748 3749
all 3750
spec 29 56 429
spec 3751 1 3752
spec 3746 5 3753
refl 3719
law 3755
subst 3743 3718 3723 3754 3756
subst 3722 3724 3682 3742 3757
addS 57 5
law 3759
subst 3717 3719 3682 3758 3760
= 3712 2604
refl 3710
law 3763
subst 3762 55 57 429 3764
subst 3713 3714 3682 3761 3765
mulS 6 1
law 3767
subst 3709 3710 3682 3766 3768
intro 3769
gen 3770
mp 3685 3707 3771
gen 3772
mp 60 3680 3773
intro 3774
= 2247 1
+ 3483 1
+ 3541 5
= 3778 1
= 3778 13
refl 3777
law 3781
subst 3780 3483 0 3487 3782
subst 3779 2 1 3470 3783
mulS 1 0
law 3785
subst 3776 3777 1 3784 3786
gen 3787
mp 54 3775 3788
intro 3789
* 0 189
= 3791 0
imp 49 3792
all 3793
* 0 0
= 3795 0
ind 49
mul0 0
law 3798
mp 3796 3797 3799
* 0 6
= 3801 1
+ 48 0
+ 3646 0
= 3804 1
add0 48
law 3806
subst 3805 48 0 429 3807
mulS 0 1
law 3809
subst 3802 3803 0 3808 3810
intro 3811
gen 3812
mp 3794 3800 3813
mp 50 3790 3814
intro 3815
= 109 25
= 108 17
imp 3817 3818
= 124 8
= 123 5
imp 3820 3821
all 3822
spec 40 17 429
spec 3823 5 3824
spec 3819 1 3825
= 367 1
spec 14 5 2370
subst 3827 13 8 3828 429
subst 1263 42 8 3829 907
mp 36 3826 3830
intro 3831
gen 3832
gen 3833
gen 3834
mp 47 3816 3835
intro 3836
+ 17 189
= 3838 2598
imp 3839 37
imp 38 3840
all 3841
= 1399 2375
imp 3843 100
ind 38
subst 3450 2375 1 2380 429
subst 833 1399 1 3846 1405
intro 3847
mp 3844 3845 3848
= 2698 9
inj 25 8
law 3851
+ 108 6
= 3853 1
subst 3854 2598 9 3626 429
= 1 3853
addS 17 1
law 3857
refl 3838
law 3859
subst 3856 3838 2698 3858 3860
subst 2701 3838 9 3855 3861
mp 3850 3852 3862
mp 36 429 3863
intro 3864
intro 3865
gen 3866
mp 3842 3849 3867
gen 3868
gen 3869
mp 41 3837 3870
intro 3871
+ 108 18
= 3873 1
+ 333 5
= 3875 1
+ 965 1
+ 17 109
= 350 3878
spec 2825 17 2826
spec 3879 1 3880
= 3875 13
refl 19
law 3883
subst 3882 18 965 979 3884
subst 3876 3877 31 3881 3885
= 1 3875
+ 333 1
+ 108 25
= 3888 3889
spec 668 5 669
spec 3890 1 3891
subst 3887 19 20 3892 3884
subst 3874 19 31 3886 3893
gen 3894
gen 3895
gen 3896
mp 35 3872 3897
intro 3898
+ 17 13
+ 131 17
= 1 3901
spec 668 1 669
spec 2824 5 3903
refl 26
law 3905
subst 3902 26 3900 3904 3906
= 3873 109
refl 20
law 3909
subst 3908 8 13 1790 3910
subst 3874 3900 26 3907 3911
subst 3876 20 26 3912 3892
gen 3913
gen 3914
gen 3915
mp 30 3899 3916
intro 3917
+ 18 189
+ 17 2598
= 3919 3920
imp 21 3921
all 3922
+ 8 0
+ 5 2375
= 3924 3925
ind 21
+ 18 0
= 3928 1
= 18 25
= 1 1399
refl 2375
law 3932
subst 3931 2375 1 2380 3933
subst 3930 1 2375 3934 1407
add0 8
law 3936
subst 3929 8 3925 3935 3937
mp 3926 3927 3938
+ 333 6
= 3940 1
s 19
s 3875
= 3943 1
s 20
s 3873
= 3946 1
+ 17 9
+ 108 3575
= 3949 109
= 1 2612
subst 3951 2598 9 3626 2671
refl 3948
law 3953
subst 3950 9 2598 3952 3954
= 1 3949
addS 17 8
law 3957
subst 3956 3948 3945 3958 3954
subst 3947 3948 3920 3955 3959
= 3943 189
refl 3942
law 3962
subst 3961 19 20 429 3963
subst 3944 3945 3920 3960 3964
addS 18 1
law 3966
subst 3941 3942 3920 3965 3967
intro 3968
gen 3969
mp 3923 3939 3970
gen 3971
gen 3972
mp 24 3918 3973
intro 3974
+ 189 5
= 2598 3976
imp 14 3977
all 3978
= 2375 2
ind 14
= 1 1830
refl 2
law 3983
subst 3982 2 1 3470 3984
subst 3448 1 2 3985 2380
mp 3980 3981 3986
= 3575 1
s 13
+ 6 17
= 1 3990
spec 11 1 429
spec 10 5 3992
refl 3976
law 3994
subst 3991 3976 3989 3993 3995
= 3575 189
refl 9
law 3998
subst 3997 8 13 429 3999
subst 3988 3989 3976 3996 4000
subst 2613 9 3976 4001 3626
intro 4002
gen 4003
mp 3979 3987 4004
gen 4005
mp 16 3975 4006
intro 4007
+ 6 189
s 2598
= 4009 4010
imp 10 4011
all 4012
+ 189 0
= 4014 2376
ind 10
+ 6 0
= 4017 1
subst 2551 1 2375 3934 2574
add0 189
law 4020
subst 4018 189 2376 4019 4021
mp 4015 4016 4022
+ 164 6
= 4024 1
s 7
s 2614
= 4027 1
s 9
s 3575
= 4030 189
refl 4029
law 4032
subst 4031 9 2598 3952 4033
= 4027 189
refl 4026
law 4036
subst 4035 7 9 429 4037
subst 4028 4029 4010 4034 4038
addS 6 1
law 4040
subst 4025 4026 4010 4039 4041
intro 4042
gen 4043
mp 4013 4023 4044
gen 4045
mp 12 4008 4046
intro 4047
+ 0 189
= 4049 189
imp 3 4050
all 4051
+ 0 0
= 4053 0
ind 3
add0 0
law 4056
mp 4054 4055 4057
+ 0 6
= 4059 1
s 2
s 1830
= 4062 189
refl 4061
law 4064
subst 4063 2 1 429 4065
addS 0 1
law 4067
subst 4060 4061 189 4066 4068
intro 4069
gen 4070
mp 4052 4058 4071
mp 4 4048 4072"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n3 + n1) + (n0 * n4)) = ((n3 + n2) + (n0 * n5))) → False)) → False) → False)) → False) → (n1 = n2)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n1 + n3) + (n0 * n4)) = ((n2 + n3) + (n0 * n5))) → False)) → False) → False)) → False) → (n1 = n2)))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((n3 + n1) + (n0 * n4)) = ((n3 + n2) + (n0 * n5))))) → (n1 = n2)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((n1 + n3) + (n0 * n4)) = ((n2 + n3) + (n0 * n5))))) → (n1 = n2))))))))) :=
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
