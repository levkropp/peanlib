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
+ 83 2
= 84 6
imp 85 10
all 86
imp 87 10
= 84 14
imp 89 10
all 90
imp 91 10
* 2 2
* 93 6
= 94 14
* 6 6
* 96 2
= 97 0
imp 98 10
all 99
imp 100 10
= 2 83
imp 101 102
all 103
imp 104 10
imp 95 105
imp 106 10
imp 107 10
imp 88 108
imp 109 10
imp 110 10
imp 92 111
imp 112 10
imp 113 10
all 114
imp 115 10
imp 116 10
all 117
imp 118 10
imp 88 119
all 120
v n11
* 83 122
s 123
= 84 124
imp 125 10
all 126
imp 127 10
v n12
* 2 124
+ 130 82
= 129 131
imp 132 10
all 133
imp 134 10
imp 135 10
imp 128 136
imp 137 10
v n10
s 139
+ 140 2
v n13
s 142
* 143 122
s 144
= 141 145
imp 146 10
all 147
imp 148 10
* 2 145
+ 150 139
= 129 151
imp 152 10
all 153
imp 154 10
imp 155 10
imp 149 156
imp 157 10
v n16
= 3 159
imp 160 10
all 161
imp 162 10
v n14
* 1 164
s 165
= 25 166
imp 167 10
all 168
imp 169 10
v n15
* 2 166
+ 172 14
= 171 173
imp 174 10
all 175
imp 176 10
imp 177 10
imp 170 178
imp 179 10
s 1
* 181 164
s 182
= 32 183
imp 184 10
all 185
imp 186 10
* 2 183
+ 188 6
= 171 189
imp 190 10
all 191
imp 192 10
imp 193 10
imp 187 194
imp 195 10
v n18
+ 197 2
= 198 6
imp 199 10
all 200
imp 201 10
s 83
+ 203 2
= 204 6
imp 205 10
all 206
imp 207 10
* 6 2
= 209 14
imp 210 10
all 211
imp 212 10
imp 102 10
= 2 6
imp 214 215
imp 213 216
all 217
imp 218 10
imp 208 219
imp 220 10
imp 221 10
imp 202 222
imp 223 10
= 209 5
imp 225 10
all 226
imp 227 10
imp 228 10
imp 224 229
imp 230 10
imp 231 10
all 232
imp 233 10
= 2 31
imp 234 235
imp 234 10
imp 237 215
imp 238 10
imp 236 239
imp 240 10
imp 196 241
imp 180 242
imp 163 243
all 244
all 245
all 246
imp 247 10
imp 158 248
imp 249 10
imp 250 10
imp 138 251
imp 252 10
s 33
+ 254 2
* 143 40
s 256
= 255 257
imp 258 10
all 259
imp 260 10
v n9
* 2 257
+ 263 33
= 262 264
imp 265 10
all 266
imp 267 10
imp 268 10
imp 261 269
imp 270 10
+ 14 2
= 272 171
imp 273 10
all 274
imp 275 10
* 24 139
s 277
= 32 278
imp 279 10
all 280
imp 281 10
* 2 278
+ 283 6
= 122 284
imp 285 10
all 286
imp 287 10
imp 288 10
imp 282 289
imp 290 10
* 83 6
s 292
= 84 293
imp 294 10
all 295
imp 296 10
* 2 293
+ 298 82
= 14 299
imp 300 10
all 301
imp 302 10
imp 303 10
imp 297 304
imp 305 10
v n17
s 307
s 308
* 309 6
s 310
= 3 311
imp 312 10
all 313
imp 314 10
* 2 311
+ 316 0
= 14 317
imp 318 10
all 319
imp 320 10
imp 321 10
imp 315 322
imp 323 10
v n20
s 325
= 3 326
imp 327 10
all 328
imp 329 10
* 1 4
s 331
= 25 332
imp 333 10
all 334
imp 335 10
v n5
* 2 332
+ 338 14
= 337 339
imp 340 10
all 341
imp 342 10
imp 343 10
imp 336 344
imp 345 10
* 181 4
s 347
= 32 348
imp 349 10
all 350
imp 351 10
* 2 348
+ 353 6
= 337 354
imp 355 10
all 356
imp 357 10
imp 358 10
imp 352 359
imp 360 10
v n21
+ 362 2
= 363 0
imp 364 10
all 365
imp 366 10
= 204 0
imp 368 10
all 369
imp 370 10
= 209 4
imp 372 10
all 373
imp 374 10
= 2 0
imp 214 376
imp 375 377
all 378
imp 379 10
imp 371 380
imp 381 10
imp 382 10
imp 367 383
imp 384 10
= 0 82
= 2 82
imp 386 387
= 84 4
imp 389 10
all 390
imp 391 10
= 32 337
imp 393 10
all 394
imp 395 10
* 4 6
+ 397 2
= 398 40
imp 399 10
imp 396 400
imp 401 10
imp 402 10
all 403
imp 404 10
imp 392 405
imp 406 10
imp 388 407
imp 408 10
= 6 272
imp 410 10
imp 409 411
imp 412 10
imp 413 10
all 414
imp 415 10
imp 385 416
imp 385 10
imp 418 215
imp 419 10
imp 417 420
imp 421 10
imp 361 422
imp 346 423
imp 330 424
all 425
all 426
all 427
imp 428 10
imp 324 429
imp 430 10
imp 431 10
imp 306 432
imp 433 10
imp 434 10
all 435
imp 436 10
imp 437 10
all 438
imp 439 10
imp 291 440
imp 276 441
all 442
all 443
imp 444 10
imp 271 445
imp 446 10
* 83 337
s 448
= 204 449
imp 450 10
all 451
imp 452 10
* 2 449
+ 454 83
= 26 455
imp 456 10
all 457
imp 458 10
imp 459 10
imp 453 460
imp 461 10
* 83 0
s 463
= 84 464
imp 465 10
all 466
imp 467 10
* 2 464
+ 469 82
= 4 470
imp 471 10
all 472
imp 473 10
imp 474 10
imp 468 475
imp 476 10
s 143
* 478 337
s 479
= 25 480
imp 481 10
all 482
imp 483 10
* 2 480
+ 485 14
= 26 486
imp 487 10
all 488
imp 489 10
imp 490 10
imp 484 491
imp 492 10
* 478 0
s 494
= 32 495
imp 496 10
all 497
imp 498 10
* 2 495
+ 500 6
= 4 501
imp 502 10
all 503
imp 504 10
imp 505 10
imp 499 506
imp 507 10
s 337
+ 509 2
s 197
= 510 511
imp 512 10
all 513
imp 514 10
+ 5 2
* 509 139
s 517
= 516 518
imp 519 10
all 520
imp 521 10
* 2 518
+ 523 4
= 122 524
imp 525 10
all 526
imp 527 10
imp 528 10
imp 522 529
imp 530 10
* 509 40
s 532
= 3 533
imp 534 10
all 535
imp 536 10
* 2 533
+ 538 0
= 262 539
imp 540 10
all 541
imp 542 10
imp 543 10
imp 537 544
imp 545 10
s 509
* 547 139
s 548
= 25 549
imp 550 10
all 551
imp 552 10
* 2 549
+ 554 14
= 122 555
imp 556 10
all 557
imp 558 10
imp 559 10
imp 553 560
imp 561 10
* 547 40
s 563
= 32 564
imp 565 10
all 566
imp 567 10
* 2 564
+ 569 6
= 262 570
imp 571 10
all 572
imp 573 10
imp 574 10
imp 568 575
imp 576 10
v n19
+ 578 2
= 579 337
imp 580 10
all 581
imp 582 10
= 204 337
imp 584 10
all 585
imp 586 10
= 209 26
imp 588 10
all 589
imp 590 10
= 2 337
imp 214 592
imp 591 593
all 594
imp 595 10
imp 587 596
imp 597 10
imp 598 10
imp 583 599
imp 600 10
* 4 0
= 6 602
* 4 14
+ 0 604
= 2 605
imp 606 10
imp 603 607
imp 608 10
imp 601 609
imp 601 10
= 6 0
= 2 14
imp 613 10
imp 612 614
imp 615 10
imp 611 616
imp 617 10
imp 610 618
imp 619 10
imp 577 620
imp 562 621
imp 546 622
imp 531 623
imp 515 624
all 625
all 626
all 627
all 628
all 629
imp 630 10
imp 508 631
imp 632 10
imp 633 10
imp 493 634
imp 635 10
imp 636 10
imp 477 637
imp 638 10
imp 639 10
imp 462 640
imp 641 10
* 139 14
+ 643 2
* 142 6
= 644 645
imp 646 10
all 647
imp 648 10
imp 642 649
imp 447 650
imp 253 651
all 652
all 653
all 654
all 655
all 656
all 657
all 658
all 659
all 660
all 661
all 662
all 663
all 664
all 665
v n27
= 25 667
imp 668 10
all 669
imp 670 10
v n25
* 24 672
s 673
= 32 674
imp 675 10
all 676
imp 677 10
v n26
* 2 674
+ 680 6
= 679 681
imp 682 10
all 683
imp 684 10
imp 685 10
imp 678 686
imp 687 10
v n28
= 32 689
imp 690 10
all 691
imp 692 10
imp 693 10
imp 221 694
imp 695 10
imp 688 696
imp 671 697
all 698
all 699
= 32 667
imp 701 10
all 702
imp 703 10
* 31 672
s 705
= 25 706
imp 707 10
all 708
imp 709 10
* 2 706
+ 711 14
= 679 712
imp 713 10
all 714
imp 715 10
imp 716 10
imp 710 717
imp 718 10
imp 719 10
imp 704 720
imp 721 10
imp 722 10
all 723
imp 724 10
imp 704 725
imp 221 726
all 727
= 3 689
imp 729 10
all 730
imp 731 10
= 25 689
imp 733 10
all 734
imp 735 10
* 1 679
s 737
= 32 738
imp 739 10
all 740
imp 741 10
* 2 738
+ 743 6
= 667 744
imp 745 10
all 746
imp 747 10
imp 748 10
imp 742 749
imp 750 10
* 24 679
s 752
= 32 753
imp 754 10
all 755
imp 756 10
* 2 753
+ 758 6
= 667 759
imp 760 10
all 761
imp 762 10
imp 763 10
imp 757 764
imp 765 10
= 14 6
imp 766 767
imp 751 768
imp 736 769
imp 732 770
all 771
all 772
all 773
imp 774 10
imp 728 775
imp 776 10
imp 777 10
imp 700 778
imp 779 10
= 204 293
imp 781 10
all 782
imp 783 10
+ 298 83
= 14 785
imp 786 10
all 787
imp 788 10
imp 789 10
imp 784 790
imp 791 10
v n29
= 25 793
imp 794 10
all 795
imp 796 10
* 6 203
s 798
+ 799 2
s 24
* 801 0
s 802
= 800 803
imp 804 10
all 805
imp 806 10
* 2 803
+ 808 798
= 4 809
imp 810 10
all 811
imp 812 10
imp 813 10
imp 807 814
imp 815 10
imp 64 816
imp 797 817
all 818
all 819
v n24
s 821
+ 822 2
s 667
* 824 6
s 825
= 823 826
imp 827 10
all 828
imp 829 10
* 2 826
+ 831 821
= 14 832
imp 833 10
all 834
imp 835 10
imp 836 10
imp 830 837
imp 838 10
imp 839 10
imp 820 840
imp 841 10
imp 842 10
imp 792 843
imp 844 10
imp 845 10
all 846
imp 847 10
imp 848 10
all 849
imp 850 10
s 793
= 25 852
imp 853 10
all 854
imp 855 10
s 203
s 857
* 6 858
s 859
+ 860 2
= 861 803
imp 862 10
all 863
imp 864 10
+ 808 859
= 4 866
imp 867 10
all 868
imp 869 10
imp 870 10
imp 865 871
imp 872 10
imp 64 873
imp 856 874
all 875
all 876
v n23
s 878
+ 879 2
s 824
* 881 6
s 882
= 880 883
imp 884 10
all 885
imp 886 10
* 2 883
+ 888 878
= 14 889
imp 890 10
all 891
imp 892 10
imp 893 10
imp 887 894
imp 895 10
imp 896 10
imp 877 897
imp 898 10
imp 899 10
imp 792 900
imp 901 10
imp 902 10
all 903
imp 904 10
imp 905 10
all 906
imp 907 10
* 325 325
+ 909 2
= 910 362
imp 911 10
all 912
imp 913 10
s 362
+ 915 2
* 326 326
= 916 917
imp 918 10
all 919
imp 920 10
imp 921 10
imp 914 922
imp 923 10
* 83 197
s 925
= 84 926
imp 927 10
all 928
imp 929 10
* 2 926
+ 931 82
= 578 932
imp 933 10
all 934
imp 935 10
imp 936 10
imp 930 937
imp 938 10
+ 308 2
* 915 197
s 941
= 940 942
imp 943 10
all 944
imp 945 10
* 2 942
+ 947 307
= 578 948
imp 949 10
all 950
imp 951 10
imp 952 10
imp 946 953
imp 954 10
= 3 821
imp 956 10
all 957
imp 958 10
* 1 362
s 960
= 25 961
imp 962 10
all 963
imp 964 10
v n22
* 2 961
+ 967 14
= 966 968
imp 969 10
all 970
imp 971 10
imp 972 10
imp 965 973
imp 974 10
* 181 362
s 976
= 32 977
imp 978 10
all 979
imp 980 10
* 2 977
+ 982 6
= 966 983
imp 984 10
all 985
imp 986 10
imp 987 10
imp 981 988
imp 989 10
= 24 82
imp 991 10
v n30
= 32 993
imp 994 10
all 995
imp 996 10
imp 228 997
imp 221 998
all 999
imp 1000 10
imp 992 1001
imp 1002 10
imp 1003 235
imp 1003 10
imp 1005 215
imp 1006 10
imp 1004 1007
imp 1008 10
imp 990 1009
imp 975 1010
imp 959 1011
all 1012
all 1013
all 1014
imp 1015 10
imp 955 1016
imp 1017 10
imp 1018 10
imp 939 1019
imp 1020 10
* 915 122
s 1022
= 141 1023
imp 1024 10
all 1025
imp 1026 10
* 2 1023
+ 1028 139
= 129 1029
imp 1030 10
all 1031
imp 1032 10
imp 1033 10
imp 1027 1034
imp 1035 10
+ 993 2
= 1037 6
imp 1038 10
all 1039
imp 1040 10
imp 1041 222
imp 1042 10
imp 1043 229
imp 1044 10
imp 1045 10
all 1046
imp 1047 10
imp 1048 235
imp 1048 10
imp 1050 215
imp 1051 10
imp 1049 1052
imp 1053 10
imp 196 1054
imp 180 1055
imp 959 1056
all 1057
all 1058
all 1059
imp 1060 10
imp 1036 1061
imp 1062 10
imp 1063 10
imp 138 1064
imp 1065 10
= 25 578
imp 1067 10
all 1068
imp 1069 10
* 24 307
s 1071
= 32 1072
imp 1073 10
all 1074
imp 1075 10
* 2 1072
+ 1077 6
= 197 1078
imp 1079 10
all 1080
imp 1081 10
imp 1082 10
imp 1076 1083
imp 1084 10
+ 6 2
= 1086 878
imp 1087 10
all 1088
imp 1089 10
imp 387 10
= 32 793
imp 1092 10
all 1093
imp 1094 10
imp 213 1095
imp 221 1096
all 1097
imp 1098 10
imp 1091 1099
imp 1100 10
imp 1101 10
imp 1090 1102
imp 1103 10
imp 1104 10
imp 88 1105
imp 1106 10
imp 1085 1107
imp 1070 1108
all 1109
all 1110
= 1086 966
imp 1112 10
all 1113
imp 1114 10
imp 213 693
imp 221 1116
all 1117
imp 1118 10
imp 1091 1119
imp 1120 10
= 32 578
imp 1122 10
all 1123
imp 1124 10
* 31 307
s 1126
= 25 1127
imp 1128 10
all 1129
imp 1130 10
* 2 1127
+ 1132 14
= 197 1133
imp 1134 10
all 1135
imp 1136 10
imp 1137 10
imp 1131 1138
imp 1139 10
imp 1140 10
imp 1125 1141
imp 1142 10
imp 1143 10
all 1144
imp 1145 10
imp 1121 1146
imp 1115 1147
imp 88 1148
all 1149
= 3 325
imp 1151 10
all 1152
imp 1153 10
= 25 325
imp 1155 10
all 1156
imp 1157 10
* 1 197
s 1159
= 32 1160
imp 1161 10
all 1162
imp 1163 10
* 2 1160
+ 1165 6
= 578 1166
imp 1167 10
all 1168
imp 1169 10
imp 1170 10
imp 1164 1171
imp 1172 10
* 24 197
s 1174
= 32 1175
imp 1176 10
all 1177
imp 1178 10
* 2 1175
+ 1180 6
= 578 1181
imp 1182 10
all 1183
imp 1184 10
imp 1185 10
imp 1179 1186
imp 1187 10
imp 1188 767
imp 1173 1189
imp 1158 1190
imp 1154 1191
all 1192
all 1193
all 1194
imp 1195 10
imp 1150 1196
imp 1197 10
imp 1198 10
imp 1111 1199
imp 1200 10
= 25 1160
imp 1202 10
all 1203
imp 1204 10
+ 1165 14
= 578 1206
imp 1207 10
all 1208
imp 1209 10
imp 1210 10
imp 1205 1211
imp 1212 10
* 1 159
s 1214
= 32 1215
imp 1216 10
all 1217
imp 1218 10
* 2 1215
+ 1220 6
= 307 1221
imp 1222 10
all 1223
imp 1224 10
imp 1225 10
imp 1219 1226
imp 1227 10
= 84 33
imp 1229 10
all 1230
imp 1231 10
* 509 509
* 1233 26
= 1234 40
= 97 40
imp 1236 10
all 1237
imp 1238 10
imp 1239 102
all 1240
* 83 4
s 1242
= 84 1243
imp 1244 10
all 1245
imp 1246 10
* 2 1243
+ 1248 82
= 337 1249
imp 1250 10
all 1251
imp 1252 10
imp 1253 10
imp 1247 1254
imp 1255 10
v n35
s 1257
* 1258 4
s 1259
= 32 1260
imp 1261 10
all 1262
imp 1263 10
* 2 1260
+ 1265 6
= 337 1266
imp 1267 10
all 1268
imp 1269 10
imp 1270 10
imp 1264 1271
imp 1272 10
v n40
= 510 1274
imp 1275 10
all 1276
imp 1277 10
v n38
* 509 1279
s 1280
= 516 1281
imp 1282 10
all 1283
imp 1284 10
v n39
* 2 1281
+ 1287 4
= 1286 1288
imp 1289 10
all 1290
imp 1291 10
imp 1292 10
imp 1285 1293
imp 1294 10
* 509 33
s 1296
= 3 1297
imp 1298 10
all 1299
imp 1300 10
* 2 1297
+ 1302 0
= 40 1303
imp 1304 10
all 1305
imp 1306 10
imp 1307 10
imp 1301 1308
imp 1309 10
* 509 262
s 1311
= 25 1312
imp 1313 10
all 1314
imp 1315 10
* 2 1312
+ 1317 14
= 139 1318
imp 1319 10
all 1320
imp 1321 10
imp 1322 10
imp 1316 1323
imp 1324 10
* 547 262
s 1326
= 32 1327
imp 1328 10
all 1329
imp 1330 10
* 2 1327
+ 1332 6
= 139 1333
imp 1334 10
all 1335
imp 1336 10
imp 1337 10
imp 1331 1338
imp 1339 10
= 3 203
imp 1341 10
all 1342
imp 1343 10
= 14 83
* 4 2
= 1346 129
imp 1347 10
all 1348
imp 1349 10
imp 1345 1350
imp 1350 1345
imp 1352 10
imp 1351 1353
imp 1354 10
+ 798 14
= 2 1356
imp 1357 10
imp 1355 1358
imp 1359 10
imp 1360 10
imp 1344 1361
imp 1362 10
imp 1340 1363
imp 1325 1364
imp 1310 1365
imp 1295 1366
imp 1278 1367
all 1368
all 1369
all 1370
all 1371
all 1372
imp 1373 10
imp 1273 1374
imp 1375 10
imp 1376 10
imp 1256 1377
imp 1378 10
* 2 793
+ 1380 337
= 33 1381
imp 1382 10
imp 1379 1383
imp 1384 10
imp 1385 10
imp 1241 1386
imp 1387 10
imp 1388 10
imp 1235 1389
imp 1390 10
imp 1391 10
imp 1232 1392
imp 1393 10
imp 1394 10
all 1395
imp 1396 10
imp 1397 10
all 1398
imp 1399 10
imp 1400 10
all 1401
imp 1402 10
imp 1403 10
all 1404
imp 1405 10
imp 1406 10
all 1407
imp 1408 10
imp 1409 10
all 1410
imp 1411 10
imp 1412 10
all 1413
imp 1414 10
imp 1228 1415
imp 1213 1416
imp 1154 1417
all 1418
all 1419
all 1420
* 915 40
s 1422
= 255 1423
imp 1424 10
all 1425
imp 1426 10
* 2 1423
+ 1428 33
= 262 1429
imp 1430 10
all 1431
imp 1432 10
imp 1433 10
imp 1427 1434
imp 1435 10
= 272 878
imp 1437 10
all 1438
imp 1439 10
s 672
s 1441
* 1442 6
s 1443
= 3 1444
imp 1445 10
all 1446
imp 1447 10
* 2 1444
+ 1449 0
= 14 1450
imp 1451 10
all 1452
imp 1453 10
imp 1454 10
imp 1448 1455
imp 1456 10
s 689
= 3 1458
imp 1459 10
all 1460
imp 1461 10
v n33
+ 1463 2
= 1464 0
imp 1465 10
all 1466
imp 1467 10
imp 1468 383
imp 1469 10
imp 1470 416
imp 1470 10
imp 1472 215
imp 1473 10
imp 1471 1474
imp 1475 10
imp 361 1476
imp 346 1477
imp 1462 1478
all 1479
all 1480
all 1481
imp 1482 10
imp 1457 1483
imp 1484 10
imp 1485 10
imp 306 1486
imp 1487 10
imp 1488 10
all 1489
imp 1490 10
imp 1491 10
all 1492
imp 1493 10
imp 291 1494
imp 1440 1495
all 1496
all 1497
imp 1498 10
imp 1436 1499
imp 1500 10
s 915
* 1502 337
s 1503
= 25 1504
imp 1505 10
all 1506
imp 1507 10
* 2 1504
+ 1509 14
= 26 1510
imp 1511 10
all 1512
imp 1513 10
imp 1514 10
imp 1508 1515
imp 1516 10
* 1502 0
s 1518
= 32 1519
imp 1520 10
all 1521
imp 1522 10
* 2 1519
+ 1524 6
= 4 1525
imp 1526 10
all 1527
imp 1528 10
imp 1529 10
imp 1523 1530
imp 1531 10
s 679
= 510 1533
imp 1534 10
all 1535
imp 1536 10
v n31
+ 1538 2
= 1539 337
imp 1540 10
all 1541
imp 1542 10
imp 1543 599
imp 1544 10
imp 1545 609
imp 1545 10
imp 1547 616
imp 1548 10
imp 1546 1549
imp 1550 10
imp 577 1551
imp 562 1552
imp 546 1553
imp 531 1554
imp 1537 1555
all 1556
all 1557
all 1558
all 1559
all 1560
imp 1561 10
imp 1532 1562
imp 1563 10
imp 1564 10
imp 1517 1565
imp 1566 10
imp 1567 10
imp 477 1568
imp 1569 10
imp 1570 10
imp 462 1571
imp 1572 10
+ 6 6
= 272 1574
imp 1575 10
all 1576
imp 1577 10
imp 1573 1578
imp 1501 1579
imp 1421 1580
imp 1201 1581
imp 1066 1582
imp 1021 1583
imp 924 1584
imp 908 1585
imp 851 1586
imp 780 1587
all 1588
all 1589
all 1590
all 1591
all 1592
all 1593
all 1594
all 1595
all 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
all 1603
all 1604
all 1605
all 1606
all 1607
all 1608
all 1609
all 1610
all 1611
all 1612
all 1613
imp 1614 10
imp 666 1615
imp 1616 10
imp 1617 10
imp 121 1618
imp 1619 10
imp 1620 10
imp 81 1621
imp 1622 10"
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
= 592 127
imp 747 89
all 748
imp 749 89
s 161
+ 751 1
= 752 163
imp 753 89
all 754
imp 755 89
imp 123 756
imp 255 757
imp 750 758
all 759
all 760
all 761
all 762
* 1 1
* 764 5
= 765 17
* 369 1
= 767 127
imp 768 89
all 769
imp 770 89
= 1 51
imp 771 772
all 773
imp 774 89
imp 766 775
imp 776 89
imp 777 89
imp 259 778
imp 779 89
imp 780 89
imp 255 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 259 789
all 790
s 148
+ 792 1
= 793 150
imp 794 89
all 795
imp 796 89
imp 123 797
imp 750 798
all 799
all 800
all 801
all 802
* 51 549
s 804
= 246 805
imp 806 89
all 807
imp 808 89
* 1 805
+ 810 0
= 720 811
imp 812 89
all 813
imp 814 89
imp 815 89
imp 809 816
imp 817 89
* 51 394
s 819
= 246 820
imp 821 89
all 822
imp 823 89
* 1 820
+ 825 0
= 542 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 824 831
imp 832 89
* 591 549
s 834
= 695 835
imp 836 89
all 837
imp 838 89
* 1 835
+ 840 127
= 720 841
imp 842 89
all 843
imp 844 89
imp 845 89
imp 839 846
imp 847 89
* 591 394
s 849
= 184 850
imp 851 89
all 852
imp 853 89
* 1 850
+ 855 17
= 542 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 854 861
imp 862 89
+ 593 1
v n9
= 864 865
imp 866 89
all 867
imp 868 89
v n12
* 593 870
s 871
= 592 872
imp 873 89
all 874
imp 875 89
v n13
* 1 872
+ 878 142
= 877 879
imp 880 89
all 881
imp 882 89
imp 883 89
imp 876 884
imp 885 89
v n10
* 593 887
s 888
= 695 889
imp 890 89
all 891
imp 892 89
v n11
* 1 889
+ 895 127
= 894 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 893 901
imp 902 89
s 593
* 904 870
s 905
= 184 906
imp 907 89
all 908
imp 909 89
* 1 906
+ 911 17
= 877 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 910 917
imp 918 89
* 904 887
s 920
= 7 921
imp 922 89
all 923
imp 924 89
* 1 921
+ 926 5
= 894 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 925 932
imp 933 89
= 127 505
= 17 143
= 542 549
imp 937 201
imp 938 89
imp 123 939
imp 940 89
imp 941 89
imp 936 942
imp 943 89
imp 944 89
imp 935 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 934 953
imp 919 954
imp 903 955
imp 886 956
imp 869 957
all 958
all 959
all 960
all 961
all 962
= 7 142
imp 964 89
all 965
imp 966 89
= 695 17
imp 968 89
all 969
imp 970 89
imp 967 971
imp 972 89
imp 132 973
imp 974 89
imp 963 975
imp 863 976
imp 848 977
imp 833 978
imp 818 979
all 980
all 981
all 982
all 983
all 984
all 985
all 986
all 987
= 695 394
imp 989 89
all 990
imp 991 89
* 142 127
+ 993 17
= 994 394
imp 995 89
imp 992 996
imp 997 89
= 7 394
imp 999 89
all 1000
imp 1001 89
* 142 5
+ 1003 1
= 1004 394
imp 1005 89
imp 1002 1006
imp 1007 89
= 127 5
= 17 1
imp 1010 89
imp 1009 1011
imp 1012 89
imp 1008 1013
imp 998 1014
all 1015
all 1016
all 1017
all 1018
all 1019
all 1020
= 17 0
= 5 0
imp 1022 1023
+ 378 1
= 1025 142
imp 1026 89
imp 967 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 523 1032
imp 1033 89
imp 1024 1034
imp 1035 89
imp 1022 206
+ 163 1
= 1038 142
imp 1039 89
imp 967 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 523 1045
imp 1046 89
imp 1037 1047
imp 1048 89
imp 1049 119
imp 1036 1050
all 1051
all 1052
all 1053
all 1054
imp 231 89
all 1056
imp 1057 89
imp 1058 206
all 1059
= 268 18
imp 1061 89
all 1062
imp 1063 89
= 268 5
imp 1065 89
all 1066
imp 1067 89
imp 1064 1068
imp 272 1069
all 1070
all 1071
all 1072
imp 1064 272
imp 1068 1074
all 1075
all 1076
all 1077
+ 17 163
+ 0 268
= 1079 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
= 70 5
imp 1088 89
all 1089
imp 1090 89
imp 1087 1091
all 1092
all 1093
+ 127 1003
* 142 1
+ 17 1096
= 1095 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
+ 17 1003
+ 127 1096
= 1105 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1104 1113
all 1114
all 1115
all 1116
+ 69 1
= 1118 127
imp 1119 89
imp 453 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 259 1128
all 1129
all 1130
imp 1122 1036
all 1132
all 1133
all 1134
all 1135
imp 1023 206
imp 255 1125
imp 1138 89
imp 1137 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
all 1144
all 1145
= 1 127
imp 1022 1147
+ 268 5
= 1149 142
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 453 1154
imp 1155 89
imp 523 1156
imp 1157 89
imp 1148 1158
imp 1159 89
imp 1160 1122
imp 1036 1161
imp 523 1162
all 1163
all 1164
all 1165
all 1166
imp 1160 1119
imp 1036 1168
all 1169
all 1170
all 1171
all 1172
= 1 17
imp 1023 1174
+ 70 5
= 1176 127
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 409 1181
imp 1182 89
imp 255 1183
imp 1184 89
imp 1175 1185
imp 1186 89
+ 142 268
= 1079 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1187 1195
all 1196
all 1197
all 1198
imp 1122 1160
all 1200
all 1201
all 1202
all 1203
imp 1187 89
all 1205
imp 1206 89
all 1207
all 1208
imp 207 123
imp 1091 1210
all 1211
all 1212
+ 17 142
* 394 5
+ 1214 1215
+ 17 127
* 394 1
+ 1217 1218
= 1216 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
+ 142 1215
+ 127 1218
= 1227 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1226 1235
all 1236
all 1237
all 1238
all 1239
imp 1235 1226
all 1241
all 1242
all 1243
all 1244
imp 1091 1087
all 1246
all 1247
+ 127 17
+ 1249 1096
= 1095 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
imp 1257 1068
imp 1068 1257
imp 1259 89
imp 1258 1260
imp 1261 89
all 1262
all 1263
all 1264
+ 1217 1
= 1266 5
imp 1267 89
all 1268
imp 1269 89
imp 201 1270
imp 1104 1271
all 1272
all 1273
all 1274
+ 5 127
= 184 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 123
imp 1104 1281
all 1282
all 1283
all 1284
= 184 127
imp 1286 89
all 1287
imp 1288 89
imp 453 119
imp 1289 1290
imp 1104 1291
all 1292
all 1293
all 1294
+ 127 1215
+ 17 1218
= 1296 1297
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
= 1227 1297
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1304 1311
imp 1235 1312
all 1313
all 1314
all 1315
all 1316
+ 17 268
= 1079 1318
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
all 1325
all 1326
* 0 5
+ 127 1328
+ 17 48
= 1329 1330
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 119
imp 119 1337
imp 1339 89
imp 1338 1340
imp 1341 89
all 1342
all 1343
= 142 0
= 5 127
imp 1345 1346
= 246 394
imp 1348 89
all 1349
imp 1350 89
+ 1218 17
= 1352 142
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
imp 541 1357
imp 1358 89
imp 1351 1359
imp 1360 89
imp 1347 1361
imp 1362 89
imp 1345 1174
+ 1218 5
= 1365 127
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 1002 1370
imp 1371 89
imp 1351 1372
imp 1373 89
imp 1364 1374
imp 1375 89
* 542 5
+ 394 1377
* 542 1
+ 142 1379
= 1378 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 119
imp 119 1387
imp 1389 89
imp 1388 1390
imp 1391 89
imp 1376 1392
imp 1363 1393
all 1394
all 1395
all 1396
all 1397
all 1398
imp 1022 1346
+ 268 17
= 1401 142
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 1289 1406
imp 1407 89
imp 523 1408
imp 1409 89
imp 1400 1410
imp 1411 89
imp 1160 119
imp 1412 1413
all 1414
all 1415
all 1416
all 1417
= 1176 0
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 409 1423
imp 1424 89
imp 255 1425
imp 1426 89
imp 1137 1427
imp 1428 89
imp 1429 206
all 1430
all 1431
= 70 127
imp 1433 89
all 1434
imp 1435 89
imp 206 1436
imp 1436 206
imp 1438 89
imp 1437 1439
imp 1440 89
imp 1187 1441
all 1442
all 1443
all 1444
= 48 5
imp 1446 89
all 1447
imp 1448 89
imp 1449 206
all 1450
= 268 591
imp 1452 89
all 1453
imp 1454 89
= 1 6
imp 1455 1456
imp 1455 89
= 1 5
imp 1458 1459
imp 1460 89
imp 1457 1461
imp 1462 89
= 1038 591
imp 1464 89
imp 967 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 523 1470
imp 1471 89
imp 1037 1472
imp 1473 89
imp 1463 1474
imp 1036 1475
all 1476
all 1477
all 1478
all 1479
imp 1474 1463
imp 1036 1481
all 1482
all 1483
all 1484
all 1485
* 51 542
s 1487
= 246 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 0
= 549 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
s 720
* 1502 542
s 1503
= 864 1504
imp 1505 89
all 1506
imp 1507 89
* 1 1504
+ 1509 394
= 549 1510
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
imp 1508 1515
imp 1516 89
= 695 894
imp 1518 89
all 1519
imp 1520 89
* 313 865
s 1522
= 184 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 17
= 887 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
s 313
* 1537 865
s 1538
= 7 1539
imp 1540 89
all 1541
imp 1542 89
* 1 1539
+ 1544 5
= 887 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1543 1550
imp 1551 89
+ 877 1
= 1553 127
imp 1554 89
all 1555
imp 1556 89
s 51
+ 1558 1
= 1559 127
imp 1560 89
all 1561
imp 1562 89
imp 772 89
imp 1564 1147
imp 527 1565
all 1566
imp 1567 89
imp 1563 1568
imp 1569 89
imp 1570 89
imp 1557 1571
imp 1572 89
= 127 0
imp 1574 206
= 1004 877
imp 1576 89
imp 1002 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 389 1582
imp 1583 89
imp 1575 1584
imp 1585 89
= 5 25
imp 1587 89
imp 1586 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1573 1593
imp 1573 89
imp 1595 1459
imp 1596 89
imp 1594 1597
imp 1598 89
imp 1552 1599
imp 1536 1600
imp 1521 1601
all 1602
all 1603
all 1604
imp 1605 89
imp 1517 1606
imp 1607 89
imp 1608 89
imp 1501 1609
imp 1610 89
* 51 127
s 1612
= 246 1613
imp 1614 89
all 1615
imp 1616 89
* 1 1613
+ 1618 0
= 142 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1617 1624
imp 1625 89
* 1502 127
s 1627
= 184 1628
imp 1629 89
all 1630
imp 1631 89
* 1 1628
+ 1633 17
= 142 1634
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 1632 1639
imp 1640 89
* 313 542
s 1642
= 184 1643
imp 1644 89
all 1645
imp 1646 89
* 1 1643
+ 1648 17
= 549 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 1647 1654
imp 1655 89
* 1537 542
s 1657
= 7 1658
imp 1659 89
all 1660
imp 1661 89
* 1 1658
+ 1663 5
= 549 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1662 1669
imp 1670 89
s 877
= 1004 1672
imp 1673 89
imp 1002 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 389 1679
imp 1680 89
imp 1575 1681
imp 1682 89
imp 1683 1588
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1573 1688
imp 1689 1597
imp 1690 89
imp 1671 1691
imp 1656 1692
imp 1521 1693
all 1694
all 1695
all 1696
imp 1697 89
imp 1641 1698
imp 1699 89
imp 1700 89
imp 1626 1701
imp 1702 89
= 7 720
imp 1704 89
all 1705
imp 1706 89
+ 887 1
= 1708 5
imp 1709 89
all 1710
imp 1711 89
= 1559 5
imp 1713 89
all 1714
imp 1715 89
imp 1564 1459
imp 298 1717
all 1718
imp 1719 89
imp 1716 1720
imp 1721 89
imp 1722 89
imp 1712 1723
imp 1724 89
s 865
= 59 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1725 1731
imp 1732 89
imp 1707 1733
+ 394 1
= 1735 17
imp 1736 89
all 1737
imp 1738 89
= 864 17
imp 1740 89
all 1741
imp 1742 89
imp 1707 1743
imp 1744 89
imp 1739 1745
imp 1746 89
imp 1734 1747
imp 1703 1748
imp 1611 1749
all 1750
all 1751
all 1752
all 1753
all 1754
all 1755
all 1756
all 1757
all 1758
all 1759
= 695 142
imp 1761 89
all 1762
imp 1763 89
* 51 5
s 1765
= 246 1766
imp 1767 89
all 1768
imp 1769 89
* 1 1766
+ 1771 0
= 17 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1770 1777
imp 1778 89
s 542
s 1780
* 1781 5
s 1782
= 592 1783
imp 1784 89
all 1785
imp 1786 89
* 1 1783
+ 1788 142
= 17 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 1787 1794
imp 1795 89
= 695 1726
imp 1797 89
all 1798
imp 1799 89
* 1537 142
s 1801
= 7 1802
imp 1803 89
all 1804
imp 1805 89
* 1 1802
+ 1807 5
= 394 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1806 1813
imp 1814 89
= 1708 127
imp 1816 89
all 1817
imp 1818 89
imp 1819 1571
imp 1820 89
= 1004 865
imp 1822 89
imp 1002 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 389 1828
imp 1829 89
imp 1575 1830
imp 1831 89
imp 1832 1588
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1821 1837
imp 1821 89
imp 1839 1459
imp 1840 89
imp 1838 1841
imp 1842 89
imp 1815 1843
imp 499 1844
imp 1800 1845
all 1846
all 1847
all 1848
imp 1849 89
imp 1796 1850
imp 1851 89
imp 1852 89
imp 1779 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
= 695 1783
imp 1862 89
all 1863
imp 1864 89
+ 1788 127
= 17 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1865 1871
imp 1872 89
= 1004 1726
imp 1874 89
imp 1002 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 389 1880
imp 1881 89
imp 1575 1882
imp 1883 89
imp 1884 1588
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1821 1889
imp 1890 1841
imp 1891 89
imp 1815 1892
imp 499 1893
imp 1800 1894
all 1895
all 1896
all 1897
imp 1898 89
imp 1873 1899
imp 1900 89
imp 1901 89
imp 1779 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
+ 542 1
= 1911 5
imp 1912 89
all 1913
imp 1914 89
imp 1915 1723
imp 1916 89
= 59 591
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1917 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 201
imp 1928 89
imp 123 1929
imp 1930 89
imp 1910 1931
imp 1861 1932
imp 1764 1933
all 1934
all 1935
all 1936
all 1937
all 1938
s 549
* 1940 394
s 1941
= 592 1942
imp 1943 89
all 1944
imp 1945 89
* 1 1942
+ 1947 142
= 542 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1946 1953
imp 1954 89
= 695 887
imp 1956 89
all 1957
imp 1958 89
* 313 720
s 1960
= 184 1961
imp 1962 89
all 1963
imp 1964 89
* 1 1961
+ 1966 17
= 865 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1965 1972
imp 1973 89
* 1537 720
s 1975
= 7 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 5
= 865 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
+ 870 1
= 1990 5
imp 1991 89
all 1992
imp 1993 89
imp 1994 1723
imp 1995 89
imp 1996 1922
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 1456
imp 2001 89
imp 2003 1459
imp 2004 89
imp 2002 2005
imp 2006 89
imp 1989 2007
imp 1974 2008
imp 1959 2009
all 2010
all 2011
all 2012
imp 2013 89
imp 1955 2014
imp 2015 89
imp 2016 89
imp 833 2017
imp 2018 89
* 1940 17
s 2020
= 7 2021
imp 2022 89
all 2023
imp 2024 89
* 1 2021
+ 2026 5
= 127 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 2025 2032
imp 2033 89
= 25 865
imp 2035 89
all 2036
imp 2037 89
= 394 673
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 671 2043
imp 2044 89
s 894
s 2046
* 2047 5
s 2048
= 695 2049
imp 2050 89
all 2051
imp 2052 89
* 1 2049
+ 2054 127
= 17 2055
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 2053 2060
imp 2061 89
v n14
s 2063
= 695 2064
imp 2065 89
all 2066
imp 2067 89
v n15
+ 2069 1
= 2070 127
imp 2071 89
all 2072
imp 2073 89
imp 2074 1571
imp 2075 89
= 1004 720
imp 2077 89
imp 1002 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 389 2083
imp 2084 89
imp 1575 2085
imp 2086 89
imp 2087 1588
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2076 2092
imp 2076 89
imp 2094 1459
imp 2095 89
imp 2093 2096
imp 2097 89
imp 1815 2098
imp 499 2099
imp 2068 2100
all 2101
all 2102
all 2103
imp 2104 89
imp 2062 2105
imp 2106 89
imp 2107 89
imp 1779 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2045 2116
imp 2038 2117
all 2118
all 2119
imp 2120 89
imp 2034 2121
imp 2122 89
imp 2123 665
imp 2019 2124
all 2125
all 2126
all 2127
all 2128
all 2129
all 2130
all 2131
all 2132
* 394 142
+ 2134 1
= 2135 542
imp 2136 89
all 2137
imp 2138 89
= 1025 1377
imp 2140 89
all 2141
imp 2142 89
+ 142 127
* 394 17
* 2144 2145
+ 2146 1
+ 17 1215
* 542 2148
= 2147 2149
imp 2150 89
all 2151
imp 2152 89
imp 2143 2153
imp 2139 2154
all 2155
all 2156
all 2157
all 2158
all 2159
all 2160
all 1120
imp 2162 89
imp 1141 2163
all 2164
all 2165
all 2166
* 51 720
s 2168
= 246 2169
imp 2170 89
all 2171
imp 2172 89
* 1 2169
+ 2174 0
= 865 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2173 2180
imp 2181 89
+ 1940 1
s 887
s 2184
* 2185 720
s 2186
= 2183 2187
imp 2188 89
all 2189
imp 2190 89
* 1 2187
+ 2192 549
= 865 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2191 2198
imp 2199 89
= 695 1672
imp 2201 89
all 2202
imp 2203 89
* 313 894
s 2205
= 184 2206
imp 2207 89
all 2208
imp 2209 89
* 1 2206
+ 2211 17
= 870 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2210 2217
imp 2218 89
* 1537 894
s 2220
= 7 2221
imp 2222 89
all 2223
imp 2224 89
* 1 2221
+ 2226 5
= 870 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 2225 2232
imp 2233 89
+ 2063 1
= 2235 127
imp 2236 89
all 2237
imp 2238 89
imp 2239 1571
imp 2240 89
= 1004 2063
imp 2242 89
imp 1002 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 389 2248
imp 2249 89
imp 1575 2250
imp 2251 89
imp 2252 1588
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2241 2257
imp 2241 89
imp 2259 1459
imp 2260 89
imp 2258 2261
imp 2262 89
imp 2234 2263
imp 2219 2264
imp 2204 2265
all 2266
all 2267
all 2268
imp 2269 89
imp 2200 2270
imp 2271 89
imp 2272 89
imp 2182 2273
imp 2274 89
= 1559 820
imp 2276 89
all 2277
imp 2278 89
+ 825 51
= 542 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2279 2285
imp 2286 89
* 2185 394
s 2288
= 184 2289
imp 2290 89
all 2291
imp 2292 89
* 1 2289
+ 2294 17
= 542 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2293 2300
imp 2301 89
* 2185 127
s 2303
= 7 2304
imp 2305 89
all 2306
imp 2307 89
* 1 2304
+ 2309 5
= 142 2310
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 2308 2315
imp 2316 89
s 2069
= 864 2318
imp 2319 89
all 2320
imp 2321 89
= 592 889
imp 2323 89
all 2324
imp 2325 89
+ 895 142
= 894 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2326 2332
imp 2333 89
* 593 720
s 2335
= 695 2336
imp 2337 89
all 2338
imp 2339 89
* 1 2336
+ 2341 127
= 865 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2340 2347
imp 2348 89
= 184 921
imp 2350 89
all 2351
imp 2352 89
+ 926 17
= 894 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2353 2359
imp 2360 89
* 904 720
s 2362
= 7 2363
imp 2364 89
all 2365
imp 2366 89
* 1 2363
+ 2368 5
= 865 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 2367 2374
imp 2375 89
v n16
+ 2377 1
= 2378 394
imp 2379 89
all 2380
imp 2381 89
= 1559 394
imp 2383 89
all 2384
imp 2385 89
= 59 542
imp 2387 89
all 2388
imp 2389 89
= 1 394
imp 1564 2391
imp 2390 2392
all 2393
imp 2394 89
imp 2386 2395
imp 2396 89
imp 2397 89
imp 2382 2398
imp 2399 89
= 5 993
+ 127 161
= 1 2402
imp 2403 89
imp 2401 2404
imp 2405 89
imp 2400 2406
imp 2400 89
imp 1174 89
imp 1346 2409
imp 2410 89
imp 2408 2411
imp 2412 89
imp 2407 2413
imp 2414 89
imp 2376 2415
imp 2361 2416
imp 2349 2417
imp 2334 2418
imp 2322 2419
all 2420
all 2421
all 2422
all 2423
all 2424
imp 2425 89
imp 2317 2426
imp 2427 89
imp 2428 89
imp 2302 2429
imp 2430 89
imp 2431 89
imp 1626 2432
imp 2433 89
imp 2434 89
imp 2287 2435
imp 2436 89
* 549 17
+ 2438 1
* 887 5
= 2439 2440
imp 2441 89
all 2442
imp 2443 89
imp 2437 2444
imp 2275 2445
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
all 2456
* 51 894
s 2458
= 246 2459
imp 2460 89
all 2461
imp 2462 89
* 1 2459
+ 2464 0
= 870 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2463 2470
imp 2471 89
+ 2184 1
* 1672 894
s 2474
= 2473 2475
imp 2476 89
all 2477
imp 2478 89
* 1 2475
+ 2480 887
= 870 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2479 2486
imp 2487 89
= 695 2377
imp 2489 89
all 2490
imp 2491 89
* 313 2063
s 2493
= 184 2494
imp 2495 89
all 2496
imp 2497 89
* 1 2494
+ 2499 17
= 2069 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2498 2505
imp 2506 89
* 1537 2063
s 2508
= 7 2509
imp 2510 89
all 2511
imp 2512 89
* 1 2509
+ 2514 5
= 2069 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 2513 2520
imp 2521 89
v n18
+ 2523 1
= 2524 5
imp 2525 89
all 2526
imp 2527 89
imp 2528 1723
imp 2529 89
imp 2530 1922
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 1456
imp 2535 89
imp 2537 1459
imp 2538 89
imp 2536 2539
imp 2540 89
imp 2522 2541
imp 2507 2542
imp 2492 2543
all 2544
all 2545
all 2546
imp 2547 89
imp 2488 2548
imp 2549 89
imp 2550 89
imp 2472 2551
imp 2552 89
* 1672 720
s 2554
= 2183 2555
imp 2556 89
all 2557
imp 2558 89
* 1 2555
+ 2560 549
= 865 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2559 2566
imp 2567 89
= 25 2069
imp 2569 89
all 2570
imp 2571 89
* 183 887
s 2573
= 7 2574
imp 2575 89
all 2576
imp 2577 89
* 1 2574
+ 2579 5
= 894 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2578 2585
imp 2586 89
v n17
s 2588
s 2589
* 2590 5
s 2591
= 695 2592
imp 2593 89
all 2594
imp 2595 89
* 1 2592
+ 2597 127
= 17 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2596 2603
imp 2604 89
v n20
s 2606
= 695 2607
imp 2608 89
all 2609
imp 2610 89
v n21
+ 2612 1
= 2613 127
imp 2614 89
all 2615
imp 2616 89
imp 2617 1571
imp 2618 89
imp 2619 2092
imp 2619 89
imp 2621 1459
imp 2622 89
imp 2620 2623
imp 2624 89
imp 1815 2625
imp 499 2626
imp 2611 2627
all 2628
all 2629
all 2630
imp 2631 89
imp 2605 2632
imp 2633 89
imp 2634 89
imp 1779 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2587 2643
imp 2572 2644
all 2645
all 2646
imp 2647 89
imp 2568 2648
imp 2649 89
s 1672
* 2651 394
s 2652
= 184 2653
imp 2654 89
all 2655
imp 2656 89
* 1 2653
+ 2658 17
= 542 2659
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 2657 2664
imp 2665 89
* 2651 127
s 2667
= 7 2668
imp 2669 89
all 2670
imp 2671 89
* 1 2668
+ 2673 5
= 142 2674
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
imp 2672 2679
imp 2680 89
s 2523
= 864 2682
imp 2683 89
all 2684
imp 2685 89
v n19
+ 2687 1
= 2688 394
imp 2689 89
all 2690
imp 2691 89
imp 2692 2398
imp 2693 89
imp 2694 2406
imp 2694 89
imp 2696 2411
imp 2697 89
imp 2695 2698
imp 2699 89
imp 2376 2700
imp 2361 2701
imp 2349 2702
imp 2334 2703
imp 2686 2704
all 2705
all 2706
all 2707
all 2708
all 2709
imp 2710 89
imp 2681 2711
imp 2712 89
imp 2713 89
imp 2666 2714
imp 2715 89
imp 2716 89
imp 1626 2717
imp 2718 89
imp 2719 89
imp 2287 2720
imp 2721 89
* 887 17
+ 2723 1
* 877 5
= 2724 2725
imp 2726 89
all 2727
imp 2728 89
imp 2722 2729
imp 2650 2730
imp 2553 2731
all 2732
all 2733
all 2734
all 2735
all 2736
all 2737
all 2738
all 2739
all 2740
all 2741
all 2742
all 2743
all 2744
all 2745
= 1559 1766
imp 2747 89
all 2748
imp 2749 89
+ 1771 51
= 17 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 2750 2756
imp 2757 89
= 184 0
imp 2759 89
all 2760
imp 2761 89
* 5 542
s 2763
+ 2764 1
s 183
* 2766 127
s 2767
= 2765 2768
imp 2769 89
all 2770
imp 2771 89
* 1 2768
+ 2773 2763
= 142 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2772 2779
imp 2780 89
imp 355 2781
imp 2762 2782
all 2783
all 2784
= 695 1766
imp 2786 89
all 2787
imp 2788 89
+ 1771 127
= 17 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 2789 2795
imp 2796 89
imp 2797 89
imp 2785 2798
imp 2799 89
imp 2800 89
imp 2758 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 772
all 2810
all 2811
= 184 1780
imp 2813 89
all 2814
imp 2815 89
* 5 549
s 2817
+ 2818 1
= 2819 2768
imp 2820 89
all 2821
imp 2822 89
+ 2773 2817
= 142 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2823 2829
imp 2830 89
imp 355 2831
imp 2816 2832
all 2833
all 2834
s 591
* 2836 5
s 2837
= 695 2838
imp 2839 89
all 2840
imp 2841 89
* 1 2838
+ 2843 127
= 17 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 2842 2849
imp 2850 89
imp 2851 89
imp 2835 2852
imp 2853 89
imp 2854 89
imp 2758 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
= 184 549
imp 2864 89
all 2865
imp 2866 89
* 5 720
s 2868
+ 2869 1
= 2870 2768
imp 2871 89
all 2872
imp 2873 89
+ 2773 2868
= 142 2875
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
imp 2874 2880
imp 2881 89
imp 355 2882
imp 2867 2883
all 2884
all 2885
* 593 5
s 2887
= 695 2888
imp 2889 89
all 2890
imp 2891 89
* 1 2888
+ 2893 127
= 17 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2892 2899
imp 2900 89
imp 2901 89
imp 2886 2902
imp 2903 89
imp 2904 89
imp 2758 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
* 1 127
= 5 2914
imp 2915 89
imp 2913 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2863 2921
all 2922
all 2923
all 2924
imp 713 2832
all 2926
all 2927
imp 709 89
imp 2928 2929
imp 2930 89
imp 2931 89
imp 2758 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 259
all 2941
all 2942
imp 259 2943
all 2944
= 592 2888
imp 2946 89
all 2947
imp 2948 89
+ 2893 142
= 17 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2949 2955
imp 2956 89
imp 2957 89
imp 2886 2958
imp 2959 89
imp 2960 89
imp 2758 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2913 119
imp 2969 2970
all 2971
all 2972
all 2973
all 2974
* 183 720
s 2976
= 7 2977
imp 2978 89
all 2979
imp 2980 89
* 1 2977
+ 2982 5
= 865 2983
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
imp 2981 2988
imp 2989 89
imp 2990 558
imp 541 2991
all 2992
all 2993
imp 2045 558
imp 1289 2995
imp 2994 2996
all 2997
all 2998
all 2999
all 3000
all 3001
all 3002
all 3003
* 127 394
s 3005
+ 3006 1
= 3007 2838
imp 3008 89
all 3009
imp 3010 89
+ 2843 3005
= 17 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 3011 3017
imp 3018 89
imp 3019 89
imp 2835 3020
imp 3021 89
imp 3022 89
imp 2758 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 2940 3031
all 3032
all 3033
all 3034
* 5 394
s 3036
+ 3037 1
= 3038 2768
imp 3039 89
all 3040
imp 3041 89
+ 2773 3036
= 142 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
imp 355 3050
imp 2762 3051
all 3052
all 3053
imp 2758 89
imp 3054 3055
imp 3056 89
imp 3057 89
imp 2758 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
all 3066
* 5 865
s 3068
+ 3069 1
= 3070 2768
imp 3071 89
all 3072
imp 3073 89
+ 2773 3068
= 142 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3074 3080
imp 3081 89
imp 355 3082
imp 2867 3083
all 3084
all 3085
imp 3086 2958
imp 3087 89
imp 3088 89
imp 2758 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
* 865 720
* 5 3098
s 3099
+ 3100 1
= 3101 2768
imp 3102 89
all 3103
imp 3104 89
+ 2773 3099
= 142 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3105 3111
imp 3112 89
imp 355 3113
imp 2867 3114
all 3115
all 3116
s 993
+ 3118 1
= 3119 2888
imp 3120 89
all 3121
imp 3122 89
+ 2893 993
= 17 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 3123 3129
imp 3130 89
imp 3131 89
imp 3117 3132
imp 3133 89
imp 3134 89
imp 2758 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 2913 3143
imp 3097 3144
all 3145
all 3146
all 3147
all 3148
all 3149
imp 201 89
imp 3151 219
all 3152
all 3153
* 17 17
+ 3155 1
= 3156 127
imp 3157 89
all 3158
imp 3159 89
+ 369 1
= 3161 127
imp 3162 89
all 3163
imp 3164 89
* 6 6
= 695 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3165 3171
imp 3172 89
imp 3173 123
imp 3160 3174
all 3175
all 3176
all 3177
* 183 183
= 695 3179
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 3160 3184
imp 3185 89
imp 3173 119
imp 3186 3187
all 3188
all 3189
all 3190
s 369
+ 3192 1
= 3193 3166
imp 3194 89
all 3195
imp 3196 89
all 3197
= 3161 369
imp 3199 89
all 3200
imp 3201 89
imp 3197 89
imp 3202 3203
imp 3204 89
all 3205
= 184 865
imp 3207 89
all 3208
imp 3209 89
* 5 1558
s 3211
+ 3212 1
= 3213 2768
imp 3214 89
all 3215
imp 3216 89
+ 2773 3211
= 142 3218
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
imp 3217 3223
imp 3224 89
imp 355 3225
imp 3210 3226
all 3227
all 3228
+ 1780 1
* 1940 5
s 3231
= 3230 3232
imp 3233 89
all 3234
imp 3235 89
* 1 3232
+ 3237 542
= 17 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3236 3243
imp 3244 89
imp 3245 89
imp 3229 3246
imp 3247 89
imp 3248 89
imp 2758 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
= 184 1726
imp 3258 89
all 3259
imp 3260 89
s 1558
s 3262
* 5 3263
s 3264
+ 3265 1
= 3266 2768
imp 3267 89
all 3268
imp 3269 89
+ 2773 3264
= 142 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3270 3276
imp 3277 89
imp 355 3278
imp 3261 3279
all 3280
all 3281
s 1940
* 3283 5
s 3284
= 864 3285
imp 3286 89
all 3287
imp 3288 89
* 1 3285
+ 3290 394
= 17 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3289 3296
imp 3297 89
imp 3298 89
imp 3282 3299
imp 3300 89
imp 3301 89
imp 2758 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
= 8 161
imp 3311 89
all 3312
imp 3313 89
* 1558 142
* 3315 142
= 246 3316
imp 3317 89
all 3318
imp 3319 89
* 1558 127
* 3321 127
+ 3322 3322
= 17 3323
= 8 3316
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
imp 3324 3329
imp 3330 89
imp 3331 89
imp 3320 3332
imp 3333 89
imp 3314 3334
imp 3186 3335
imp 3310 3336
imp 3257 3337
all 3338
all 3339
all 3340
all 3341
all 3342
* 313 549
s 3344
= 7 3345
imp 3346 89
all 3347
imp 3348 89
* 1 3345
+ 3350 5
= 720 3351
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 3349 3356
imp 3357 89
= 5 142
imp 2391 3359
imp 2391 89
imp 3361 119
imp 3362 89
imp 3360 3363
imp 3364 89
imp 3365 89
imp 3358 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 409 3374
all 3375
= 7 1523
imp 3377 89
all 3378
imp 3379 89
+ 1528 5
= 887 3381
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 3380 3386
imp 3387 89
= 1 549
= 5 542
imp 3389 3390
imp 3389 89
imp 3392 119
imp 3393 89
imp 3391 3394
imp 3395 89
imp 3396 89
imp 3388 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 355 3402
imp 541 3403
all 3404
all 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3376 3412
all 3413
all 3414
all 3415
all 3416
all 3417
= 142 127
imp 3419 1174
imp 3419 89
imp 3421 1459
imp 3422 89
imp 3420 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
all 3428
all 3429
all 3430
all 3431
all 3412
all 3433
all 3434
all 3435
all 3436
= 128 142
imp 3438 89
all 3439
imp 3440 89
= 25 142
imp 3442 89
all 3443
imp 3444 89
= 5 17
imp 3446 89
imp 1346 1174
imp 1346 89
imp 3449 1459
imp 3450 89
imp 3448 3451
imp 3452 89
imp 3453 967
imp 3447 3454
imp 3445 3455
imp 3441 3456
all 3457
all 3458
all 3459
all 3460
= 17 127
imp 3462 89
= 17 142
imp 3464 1147
imp 3464 89
imp 3466 1174
imp 3467 89
imp 3465 3468
imp 3469 89
imp 3359 1147
imp 3359 89
imp 3472 1459
imp 3473 89
imp 3471 3474
imp 3475 89
imp 3476 37
imp 3470 3477
imp 3449 3478
imp 3463 3479
all 3480
all 3481
all 3482
all 3483
all 3484
= 184 593
imp 3486 89
all 3487
imp 3488 89
= 7 591
imp 3490 89
all 3491
imp 3492 89
imp 2990 3493
imp 3489 3494
all 3495
all 3496
= 695 1780
imp 3498 89
all 3499
imp 3500 89
* 183 865
s 3502
= 7 3503
imp 3504 89
all 3505
imp 3506 89
* 1 3503
+ 3508 5
= 887 3509
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
imp 3507 3514
imp 3515 89
imp 3516 37
imp 3388 3517
imp 2816 3518
imp 3501 3519
all 3520
all 3521
all 3522
= 7 1643
imp 3524 89
all 3525
imp 3526 89
+ 1648 5
= 549 3528
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 3527 3533
imp 3534 89
= 1 142
imp 3536 1346
imp 3536 89
imp 3538 119
imp 3539 89
imp 3537 3540
imp 3541 89
imp 3542 89
imp 3388 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 558 3548
imp 541 3549
all 3550
all 3551
imp 558 967
imp 541 3553
all 3554
all 3555
= 695 542
imp 3557 89
all 3558
imp 3559 89
imp 729 37
imp 3358 3561
imp 713 3562
imp 3560 3563
all 3564
all 3565
all 3566
imp 3567 89
imp 3556 3568
imp 3569 89
imp 3552 3570
imp 3535 3571
imp 3523 3572
imp 3497 3573
all 3574
all 3575
all 3576
all 3577
all 3578
all 3579
all 3580
= 7 865
imp 3582 89
all 3583
imp 3584 89
imp 355 3585
imp 541 3586
all 3587
all 3588
imp 2045 37
imp 654 3590
imp 713 3591
imp 3560 3592
all 3593
all 3594
all 3595
= 128 549
imp 3597 89
all 3598
imp 3599 89
imp 3596 3600
imp 3589 3601
all 3602
all 3603
all 3604
= 7 1780
imp 3606 89
all 3607
imp 3608 89
imp 355 3609
imp 3489 3610
all 3611
all 3612
imp 2816 3591
imp 3501 3614
all 3615
all 3616
all 3617
= 695 591
imp 3619 89
all 3620
imp 3621 89
imp 3618 3622
imp 3613 3623
imp 3605 3624
all 3625
all 3626
all 3627
all 3628
= 7 542
imp 3630 89
all 3631
imp 3632 89
imp 355 3633
imp 541 3634
all 3635
all 3636
imp 3596 3441
imp 3637 3638
all 3639
all 3640
all 3641
all 3642
= 592 17
imp 3644 89
all 3645
imp 3646 89
= 695 5
imp 3648 89
all 3649
imp 3650 89
+ 1003 127
s 3652
+ 3653 1
= 3654 69
imp 3655 89
all 3656
imp 3657 89
imp 3651 3658
imp 3647 3659
all 3660
all 3661
all 3662
all 3663
imp 2940 89
all 3665
imp 3666 89
all 3667
all 3668
= 184 1940
imp 3670 89
all 3671
imp 3672 89
imp 3673 2883
all 3674
all 3675
* 904 5
s 3677
= 695 3678
imp 3679 89
all 3680
imp 3681 89
* 1 3678
+ 3683 127
= 17 3684
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
imp 3682 3689
imp 3690 89
imp 3691 89
imp 3676 3692
imp 3693 89
imp 3694 89
imp 2758 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
* 5 127
= 1 3704
imp 3703 3705
imp 2969 3706
all 3707
all 3708
all 3709
all 3710
* 1502 394
s 3712
= 184 3713
imp 3714 89
all 3715
imp 3716 89
* 1 3713
+ 3718 17
= 542 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3717 3724
imp 3725 89
= 864 877
imp 3727 89
all 3728
imp 3729 89
* 593 2063
s 3731
= 592 3732
imp 3733 89
all 3734
imp 3735 89
* 1 3732
+ 3737 142
= 2069 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3736 3743
imp 3744 89
= 184 889
imp 3746 89
all 3747
imp 3748 89
+ 895 17
= 894 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3749 3755
imp 3756 89
= 695 1558
imp 3758 89
all 3759
imp 3760 89
= 17 51
= 1096 870
imp 3763 89
all 3764
imp 3765 89
imp 3762 3766
imp 3766 3762
imp 3768 89
imp 3767 3769
imp 3770 89
+ 3211 17
= 1 3772
imp 3773 89
imp 3771 3774
imp 3775 89
imp 3776 89
imp 3761 3777
imp 3778 89
imp 934 3779
imp 3757 3780
imp 2349 3781
imp 3745 3782
imp 3730 3783
all 3784
all 3785
all 3786
all 3787
all 3788
imp 3789 89
imp 3726 3790
imp 3791 89
imp 3792 89
imp 833 3793
imp 3794 89
= 184 870
imp 3796 89
all 3797
imp 3798 89
imp 3799 3226
all 3800
all 3801
* 2184 5
s 3803
= 695 3804
imp 3805 89
all 3806
imp 3807 89
* 1 3804
+ 3809 127
= 17 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3808 3815
imp 3816 89
imp 3817 89
imp 3802 3818
imp 3819 89
imp 3820 89
imp 2758 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 201
imp 3795 3830
all 3831
all 3832
all 3833
all 3834
all 3835
all 3836
all 3837
all 3838
all 3839
all 3840
* 142 142
* 3842 127
= 3843 17
= 3161 17
imp 3845 89
all 3846
imp 3847 89
= 184 3166
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
imp 3848 3853
imp 3854 89
= 1735 5
imp 3856 89
all 3857
imp 3858 89
imp 3855 3859
imp 132 3860
imp 3844 3861
imp 389 3862
all 3863
all 3864
all 3865
all 3866
all 3867
= 184 2063
imp 3869 89
all 3870
imp 3871 89
imp 3872 3226
all 3873
all 3874
+ 2046 1
s 870
* 3877 5
s 3878
= 3876 3879
imp 3880 89
all 3881
imp 3882 89
* 1 3879
+ 3884 894
= 17 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 3883 3890
imp 3891 89
imp 3892 89
imp 3875 3893
imp 3894 89
imp 3895 89
imp 2758 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
* 542 542
+ 3905 1
= 3906 549
imp 3907 89
all 3908
imp 3909 89
* 1780 1780
= 2183 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 3910 3916
imp 3917 89
= 8 865
imp 3919 89
all 3920
imp 3921 89
= 7 894
imp 3923 89
all 3924
imp 3925 89
imp 298 3926
imp 1722 3927
all 3928
imp 3929 89
imp 207 3930
imp 3931 89
imp 3932 89
imp 3922 3933
imp 3934 89
imp 3935 89
imp 259 3936
imp 3937 89
imp 558 3938
imp 541 3939
all 3940
all 3941
= 8 720
imp 3943 89
all 3944
imp 3945 89
= 7 887
imp 3947 89
all 3948
imp 3949 89
imp 298 3950
imp 1722 3951
all 3952
imp 3953 89
imp 207 3954
imp 3955 89
* 6 542
s 3957
= 184 3958
imp 3959 89
all 3960
imp 3961 89
* 1 3958
+ 3963 17
= 549 3964
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
imp 3962 3969
imp 3970 89
imp 3971 89
imp 1002 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3956 3977
imp 3946 3978
imp 259 3979
all 3980
imp 3981 3568
imp 3982 89
imp 3983 89
imp 3942 3984
imp 3985 89
= 184 3345
imp 3987 89
all 3988
imp 3989 89
+ 3350 17
= 720 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 3990 3996
imp 3997 89
= 246 549
imp 3999 89
all 4000
imp 4001 89
* 593 593
* 4003 542
= 4004 720
= 767 720
imp 4006 89
all 4007
imp 4008 89
imp 4009 772
all 4010
* 51 142
s 4012
= 246 4013
imp 4014 89
all 4015
imp 4016 89
* 1 4013
+ 4018 0
= 394 4019
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 4017 4024
imp 4025 89
* 2607 142
s 4027
= 7 4028
imp 4029 89
all 4030
imp 4031 89
* 1 4028
+ 4033 5
= 394 4034
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
imp 4032 4039
imp 4040 89
v n25
= 864 4042
imp 4043 89
all 4044
imp 4045 89
v n26
* 593 4047
s 4048
= 592 4049
imp 4050 89
all 4051
imp 4052 89
v n27
* 1 4049
+ 4055 142
= 4054 4056
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 4053 4061
imp 4062 89
* 593 549
s 4064
= 695 4065
imp 4066 89
all 4067
imp 4068 89
* 1 4065
+ 4070 127
= 720 4071
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 4069 4076
imp 4077 89
* 593 865
s 4079
= 184 4080
imp 4081 89
all 4082
imp 4083 89
* 1 4080
+ 4085 17
= 887 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 4084 4091
imp 4092 89
* 904 865
s 4094
= 7 4095
imp 4096 89
all 4097
imp 4098 89
* 1 4095
+ 4100 5
= 887 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 4099 4106
imp 4107 89
imp 4108 3779
imp 4093 4109
imp 4078 4110
imp 4063 4111
imp 4046 4112
all 4113
all 4114
all 4115
all 4116
all 4117
imp 4118 89
imp 4041 4119
imp 4120 89
imp 4121 89
imp 4026 4122
imp 4123 89
* 1 2069
+ 4125 394
= 549 4126
imp 4127 89
imp 4124 4128
imp 4129 89
imp 4130 89
imp 4011 4131
imp 4132 89
imp 4133 89
imp 4005 4134
imp 4135 89
imp 4136 89
imp 4002 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 654 4160
imp 3998 4161
imp 3560 4162
all 4163
all 4164
all 4165
* 894 720
= 7 4167
imp 4168 89
all 4169
imp 4170 89
imp 355 4171
imp 541 4172
all 4173
all 4174
imp 4166 4175
imp 3986 4176
imp 3918 4177
imp 3904 4178
all 4179
all 4180
all 4181
all 4182
all 4183
all 4184
all 4185
all 4186
all 4187
all 4188
all 4189
all 4190
= 592 5
imp 4192 89
all 4193
imp 4194 89
+ 1096 127
= 4196 1176
= 142 17
imp 1009 89
imp 4198 4199
imp 4200 89
imp 4197 4201
imp 201 4202
imp 4195 4203
all 4204
all 4205
all 4206
all 4207
all 4208
imp 1459 89
imp 4210 89
imp 1564 4211
imp 4212 89
imp 4213 89
imp 298 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 1723 4219
imp 1716 4220
all 4221
imp 1023 89
imp 207 4223
imp 1091 4224
all 4225
all 4226
imp 409 89
imp 1716 4228
imp 4229 89
imp 4230 89
imp 298 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 1723 4236
imp 1716 4237
all 4238
imp 1091 1068
imp 272 4240
all 4241
all 4242
all 4243
* 0 0
+ 4245 1
= 4246 0
imp 4247 89
all 4248
imp 4249 89
* 51 51
= 246 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4250 4256
imp 4257 89
= 3161 313
imp 4259 89
all 4260
imp 4261 89
+ 1537 1
= 4263 3166
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4262 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 3855 4273
all 4274
all 4275
imp 3855 89
all 4277
imp 4278 89
all 4279
= 5 51
imp 4281 89
imp 202 1723
imp 4282 4283
imp 1091 4284
all 4285
all 4286
= 1559 17
imp 4288 89
all 4289
imp 4290 89
imp 201 1723
imp 4291 4292
imp 1091 4293
all 4294
all 4295
= 7 369
imp 4297 89
all 4298
imp 4299 89
imp 1716 4300
all 4301
imp 3855 409
imp 4291 4303
all 4304
all 4305
all 4303
imp 1716 4307
all 4308
all 3174
imp 298 89
imp 4310 4311
imp 1716 4312
all 4313
imp 4314 89
imp 1716 4315
imp 4316 89
imp 1722 4317
imp 4317 1722
imp 4319 89
imp 4318 4320
imp 4321 89
all 4322
imp 446 89
imp 219 4324
imp 1716 4325
all 4326
imp 1564 1174
imp 446 4328
all 4329
imp 4330 89
imp 4291 4331
imp 4332 89
imp 4327 4333
imp 3852 4334
imp 4291 4335
all 4336
all 4337
= 1559 1558
imp 4339 89
all 4340
imp 4341 89
= 59 1558
imp 4343 89
all 4344
imp 4345 89
= 1 1558
imp 1564 4347
imp 4346 4348
all 4349
imp 4350 89
imp 4342 4351
imp 4352 89
imp 1722 4311
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 1564 4358
all 4359
imp 298 298
imp 102 4361
all 4362
imp 4363 89
imp 92 4364
imp 4365 89
imp 4366 89
imp 102 4367
imp 4368 89
all 4369
imp 446 298
imp 527 4371
all 4372
imp 4373 89
imp 298 4374
imp 4375 89
imp 4376 89
imp 446 4377
imp 4378 89
imp 527 298
imp 446 4380
all 4381
imp 4382 89
imp 446 4383
imp 4384 89
imp 4385 89
imp 298 4386
imp 4387 89
imp 4379 4388
all 4389
all 4390
all 4391
= 1096 127
imp 4393 89
all 4394
imp 4395 89
imp 1104 1304
imp 4396 4397
all 4398
all 4399
all 4400
all 4401
imp 398 298
imp 527 4403
all 4404
imp 4405 89
imp 527 4406
imp 4407 89
imp 4408 89
imp 446 4409
imp 4410 89
imp 446 4403
all 4412
imp 4413 89
imp 527 4414
imp 4415 89
imp 4416 89
imp 298 4417
imp 4418 89
imp 4411 4419
imp 1235 4420
all 4421
all 4422
all 4423
all 4424
imp 1574 3446
= 184 142
imp 4427 89
all 4428
imp 4429 89
+ 1096 17
= 4431 127
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
imp 4430 4436
imp 4437 89
imp 389 4438
imp 4439 89
imp 4426 4440
imp 4441 89
imp 398 4380
all 4443
imp 4444 89
imp 446 4445
imp 4446 89
imp 4447 89
imp 527 4448
imp 4449 89
imp 4419 4450
imp 4442 4451
all 4452
all 4453
all 4454
all 4455
imp 4379 89
all 4457
imp 4458 89
imp 405 4459
all 4460
all 4461
all 4462
all 4459
all 4464
* 378 1
= 4466 163
imp 4467 89
all 4468
imp 4469 89
imp 1091 4470
all 4471
all 4472
all 4473
imp 1022 89
imp 4470 1091
imp 4475 4476
all 4477
all 4478
all 4479
= 268 394
imp 4481 89
all 4482
imp 4483 89
= 268 142
imp 4485 89
all 4486
imp 4487 89
imp 398 527
imp 2390 4489
all 4490
imp 4491 89
imp 4488 4492
imp 4493 89
imp 4494 89
imp 4484 4495
imp 4496 89
* 17 394
= 59 4498
imp 4499 89
all 4500
imp 4501 89
* 17 142
= 59 4503
imp 4504 89
all 4505
imp 4506 89
* 17 127
= 59 4508
imp 4509 89
all 4510
imp 4511 89
imp 4507 4512
imp 4502 4513
imp 4497 4514
all 4515
all 4516
all 4517
all 4518
all 4519
imp 119 1091
all 4521
all 4522
imp 298 772
imp 446 4524
all 4525
= 55 17
imp 4527 89
all 4528
imp 4529 89
= 59 51
imp 4531 89
all 4532
imp 4533 89
imp 298 4534
imp 446 4535
all 4536
imp 4537 89
imp 97 4538
imp 4539 89
imp 4540 89
imp 4530 4541
imp 4542 89
imp 4526 4543
all 4544
all 4545
imp 446 772
imp 298 4547
all 4548
= 59 378
imp 4550 89
all 4551
imp 4552 89
imp 4553 446
imp 446 4553
imp 4555 89
imp 4554 4556
imp 4557 89
imp 4549 4558
all 4559
all 4560
all 4561
imp 527 772
imp 298 4563
all 4564
imp 4553 298
imp 298 4553
imp 4567 89
imp 4566 4568
imp 4569 89
imp 4565 4570
all 4571
all 4572
all 4573
imp 272 89
imp 4575 1068
imp 276 4576
imp 4576 276
imp 4578 89
imp 4577 4579
imp 4580 89
imp 1570 4581
all 4582
all 4583
all 4584
= 767 17
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 1722 4590
all 4591
imp 298 446
imp 1722 4593
all 4594
imp 4595 298
imp 4592 4596
imp 259 4597
all 4598
all 4599
imp 4589 772
all 4601
imp 1722 4371
all 4603
imp 4595 119
imp 4604 4605
imp 4602 4606
imp 774 4607
imp 259 4608
imp 255 4609
all 4610
all 4611
* 51 865
s 4613
= 246 4614
imp 4615 89
all 4616
imp 4617 89
* 1 4614
+ 4619 0
= 887 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 4618 4625
imp 4626 89
* 1672 865
s 4628
= 3230 4629
imp 4630 89
all 4631
imp 4632 89
* 1 4629
+ 4634 542
= 887 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 4633 4640
imp 4641 89
= 864 2523
imp 4643 89
all 4644
imp 4645 89
* 593 2687
s 4647
= 592 4648
imp 4649 89
all 4650
imp 4651 89
* 1 4648
+ 4653 142
= 2606 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4652 4659
imp 4660 89
= 695 872
imp 4662 89
all 4663
imp 4664 89
+ 878 127
= 877 4666
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
imp 4665 4671
imp 4672 89
= 184 3732
imp 4674 89
all 4675
imp 4676 89
+ 3737 17
= 2069 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4677 4683
imp 4684 89
* 904 2063
s 4686
= 7 4687
imp 4688 89
all 4689
imp 4690 89
* 1 4687
+ 4692 5
= 2069 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4691 4698
imp 4699 89
= 1096 2588
imp 4701 89
all 4702
imp 4703 89
imp 3762 4704
imp 4704 3762
imp 4706 89
imp 4705 4707
imp 4708 89
imp 4709 3774
imp 4710 89
imp 4711 89
imp 3761 4712
imp 4713 89
imp 4700 4714
imp 4685 4715
imp 4673 4716
imp 4661 4717
imp 4646 4718
all 4719
all 4720
all 4721
all 4722
all 4723
imp 4724 89
imp 4642 4725
imp 4726 89
imp 4727 89
imp 4627 4728
imp 4729 89
* 1672 142
s 4731
= 7 4732
imp 4733 89
all 4734
imp 4735 89
* 1 4732
+ 4737 5
= 394 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 4736 4743
imp 4744 89
= 1096 2377
imp 4746 89
all 4747
imp 4748 89
imp 3762 4749
imp 4749 3762
imp 4751 89
imp 4750 4752
imp 4753 89
imp 4754 3774
imp 4755 89
imp 4756 89
imp 3761 4757
imp 4758 89
imp 4108 4759
imp 4093 4760
imp 4078 4761
imp 4661 4762
imp 4646 4763
all 4764
all 4765
all 4766
all 4767
all 4768
imp 4769 89
imp 4745 4770
imp 4771 89
imp 4772 89
imp 4026 4773
imp 4774 89
= 394 1
= 184 2069
imp 4777 89
all 4778
imp 4779 89
* 183 2377
s 4781
= 7 4782
imp 4783 89
all 4784
imp 4785 89
* 1 4782
+ 4787 5
= 2588 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 4786 4793
imp 4794 89
= 59 2063
imp 4796 89
all 4797
imp 4798 89
= 59 877
imp 4800 89
all 4801
imp 4802 89
imp 4799 4803
imp 4795 4804
imp 4780 4805
all 4806
all 4807
imp 4776 4808
imp 4775 4809
imp 4730 4810
all 4811
all 4812
all 4813
all 4814
all 4815
all 4816
all 4817
all 4818
all 4819
all 4820
all 4821
all 4822
all 4823
all 4824
all 4825
= 184 894
imp 4827 89
all 4828
imp 4829 89
* 183 870
s 4831
= 7 4832
imp 4833 89
all 4834
imp 4835 89
* 1 4832
+ 4837 5
= 877 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4836 4843
imp 4844 89
imp 3950 89
imp 1722 4846
imp 4847 89
imp 4845 4848
imp 4830 4849
all 4850
all 4851
* 6 870
s 4853
= 184 4854
imp 4855 89
all 4856
imp 4857 89
* 1 4854
+ 4859 17
= 877 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4858 4865
imp 4866 89
imp 4867 89
imp 3926 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 3585 4873
imp 1722 4874
all 4875
= 695 870
imp 4877 89
all 4878
imp 4879 89
* 313 877
s 4881
= 7 4882
imp 4883 89
all 4884
imp 4885 89
* 1 4882
+ 4887 5
= 2063 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4886 4893
imp 4894 89
* 183 877
s 4896
= 7 4897
imp 4898 89
all 4899
imp 4900 89
* 1 4897
+ 4902 5
= 2063 4903
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 4901 4908
imp 4909 89
imp 4910 37
imp 4895 4911
imp 3799 4912
imp 4880 4913
all 4914
all 4915
all 4916
imp 4917 89
imp 4876 4918
imp 4919 89
imp 4920 89
imp 4852 4921
imp 4922 89
s 2687
* 4924 142
s 4925
= 7 4926
imp 4927 89
all 4928
imp 4929 89
* 1 4926
+ 4931 5
= 394 4932
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 4930 4937
imp 4938 89
v n24
= 864 4940
imp 4941 89
all 4942
imp 4943 89
* 593 4042
s 4945
= 592 4946
imp 4947 89
all 4948
imp 4949 89
* 1 4946
+ 4951 142
= 4047 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4950 4957
imp 4958 89
imp 4959 4111
imp 4944 4960
all 4961
all 4962
all 4963
all 4964
all 4965
imp 4966 89
imp 4939 4967
imp 4968 89
imp 4969 89
imp 4026 4970
imp 4971 89
imp 4972 4128
imp 4973 89
imp 4974 89
imp 4011 4975
imp 4976 89
imp 4977 89
imp 4005 4978
imp 4979 89
imp 4980 89
imp 4002 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 654 5004
imp 3998 5005
imp 3560 5006
all 5007
all 5008
all 5009
imp 5010 3596
imp 3986 5011
imp 4923 5012
imp 3918 5013
all 5014
all 5015
all 5016
all 5017
all 5018
all 5019
all 5020
all 5021
all 5022
all 5023
all 5024
imp 4910 4848
imp 3799 5026
all 5027
all 5028
= 7 870
imp 5030 89
all 5031
imp 5032 89
* 6 877
s 5034
= 184 5035
imp 5036 89
all 5037
imp 5038 89
* 1 5035
+ 5040 17
= 2063 5041
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 5039 5046
imp 5047 89
imp 5048 89
imp 5033 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 3585 5054
imp 1722 5055
all 5056
= 695 877
imp 5058 89
all 5059
imp 5060 89
= 184 877
imp 5062 89
all 5063
imp 5064 89
= 7 2494
imp 5066 89
all 5067
imp 5068 89
+ 2499 5
= 2069 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 5069 5075
imp 5076 89
* 183 2063
s 5078
= 7 5079
imp 5080 89
all 5081
imp 5082 89
* 1 5079
+ 5084 5
= 2069 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5083 5090
imp 5091 89
imp 5092 37
imp 5077 5093
imp 5065 5094
imp 5061 5095
all 5096
all 5097
all 5098
imp 5099 89
imp 5057 5100
imp 5101 89
imp 5102 89
imp 5029 5103
imp 5104 89
* 865 542
= 128 5106
imp 5107 89
all 5108
imp 5109 89
imp 4166 5110
imp 3986 5111
imp 5105 5112
imp 3918 5113
imp 3904 5114
all 5115
all 5116
all 5117
all 5118
all 5119
all 5120
all 5121
all 5122
all 5123
all 5124
all 5125
all 5126
+ 542 542
= 394 5128
= 2144 394
= 1735 549
imp 5131 89
all 5132
imp 5133 89
+ 5 5
= 25 5135
imp 5136 89
all 5137
imp 5138 89
imp 2143 5139
imp 147 5140
imp 5134 5141
imp 5130 5142
imp 5129 5143
imp 4002 5144
all 5145
all 5146
all 5147
all 5148
all 5149
all 5150
all 5151
imp 136 1723
imp 5153 89
imp 5154 4311
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 298 453
imp 1722 5161
all 5162
imp 5163 89
imp 207 5164
imp 5165 89
imp 5160 5166
imp 259 5167
all 5168
all 5169
imp 5166 89
imp 5159 5171
all 5172
all 5173
= 183 0
imp 5175 89
imp 1921 5033
imp 1722 5177
all 5178
imp 5179 89
imp 5176 5180
imp 5181 89
imp 5182 1456
imp 5182 89
imp 5184 1459
imp 5185 89
imp 5183 5186
imp 5187 89
imp 1989 5188
imp 1974 5189
imp 1959 5190
all 5191
all 5192
all 5193
imp 5194 89
imp 1955 5195
imp 5196 89
imp 5197 89
imp 833 5198
imp 5199 89
* 51 17
s 5201
= 246 5202
imp 5203 89
all 5204
imp 5205 89
* 1 5202
+ 5207 0
= 127 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5206 5213
imp 5214 89
= 184 414
imp 5216 89
all 5217
imp 5218 89
* 1 414
+ 5220 17
= 542 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 5219 5226
imp 5227 89
* 1537 394
s 5229
= 7 5230
imp 5231 89
all 5232
imp 5233 89
* 1 5230
+ 5235 5
= 542 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 5234 5241
imp 5242 89
imp 5243 2007
imp 5228 5244
imp 1959 5245
all 5246
all 5247
all 5248
imp 5249 89
imp 2034 5250
imp 5251 89
imp 5252 89
imp 5215 5253
imp 5254 89
= 128 542
imp 5255 5256
imp 5200 5257
all 5258
all 5259
all 5260
all 5261
all 5262
all 5263
all 5264
all 5265
= 184 4054
imp 5267 89
all 5268
imp 5269 89
* 183 4042
s 5271
= 7 5272
imp 5273 89
all 5274
imp 5275 89
* 1 5272
+ 5277 5
= 4047 5278
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 5276 5283
imp 5284 89
v n28
= 7 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 1722 5291
imp 5292 89
imp 5285 5293
imp 5270 5294
all 5295
all 5296
= 7 4054
imp 5298 89
all 5299
imp 5300 89
* 6 4042
s 5302
= 184 5303
imp 5304 89
all 5305
imp 5306 89
* 1 5303
+ 5308 17
= 4047 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 5307 5314
imp 5315 89
imp 5316 89
imp 5301 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5301 5322
imp 1722 5323
all 5324
= 695 5286
imp 5326 89
all 5327
imp 5328 89
= 184 5286
imp 5330 89
all 5331
imp 5332 89
* 313 4047
s 5334
= 7 5335
imp 5336 89
all 5337
imp 5338 89
* 1 5335
+ 5340 5
= 4054 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5339 5346
imp 5347 89
* 183 4047
s 5349
= 7 5350
imp 5351 89
all 5352
imp 5353 89
* 1 5350
+ 5355 5
= 4054 5356
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
imp 5354 5361
imp 5362 89
imp 5363 37
imp 5348 5364
imp 5333 5365
imp 5329 5366
all 5367
all 5368
all 5369
imp 5370 89
imp 5325 5371
imp 5372 89
imp 5373 89
imp 5297 5374
imp 5375 89
v n29
= 184 5377
imp 5378 89
all 5379
imp 5380 89
imp 5381 3226
all 5382
all 5383
s 4940
+ 5385 1
s 4054
* 5387 5
s 5388
= 5386 5389
imp 5390 89
all 5391
imp 5392 89
* 1 5389
+ 5394 4940
= 17 5395
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
imp 5393 5400
imp 5401 89
imp 5402 89
imp 5384 5403
imp 5404 89
imp 5405 89
imp 2758 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
s 5377
= 184 5415
imp 5416 89
all 5417
imp 5418 89
imp 5419 3279
all 5420
all 5421
v n23
s 5423
+ 5424 1
s 5387
* 5426 5
s 5427
= 5425 5428
imp 5429 89
all 5430
imp 5431 89
* 1 5428
+ 5433 5423
= 17 5434
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
imp 5432 5439
imp 5440 89
imp 5441 89
imp 5422 5442
imp 5443 89
imp 5444 89
imp 2758 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
* 2606 2606
+ 5454 1
= 5455 2612
imp 5456 89
all 5457
imp 5458 89
s 2612
+ 5460 1
* 2607 2607
= 5461 5462
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 5459 5467
imp 5468 89
* 51 2523
s 5470
= 246 5471
imp 5472 89
all 5473
imp 5474 89
* 1 5471
+ 5476 0
= 2687 5477
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
imp 5475 5482
imp 5483 89
+ 2589 1
* 5460 2523
s 5486
= 5485 5487
imp 5488 89
all 5489
imp 5490 89
* 1 5487
+ 5492 2588
= 2687 5493
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
imp 5491 5498
imp 5499 89
= 695 4940
imp 5501 89
all 5502
imp 5503 89
* 313 2612
s 5505
= 184 5506
imp 5507 89
all 5508
imp 5509 89
v n22
* 1 5506
+ 5512 17
= 5511 5513
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 5510 5518
imp 5519 89
* 1537 2612
s 5521
= 7 5522
imp 5523 89
all 5524
imp 5525 89
* 1 5522
+ 5527 5
= 5511 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 5526 5533
imp 5534 89
v n30
= 7 5536
imp 5537 89
all 5538
imp 5539 89
imp 1921 5540
imp 1722 5541
all 5542
imp 5543 89
imp 5176 5544
imp 5545 89
imp 5546 1456
imp 5546 89
imp 5548 1459
imp 5549 89
imp 5547 5550
imp 5551 89
imp 5535 5552
imp 5520 5553
imp 5504 5554
all 5555
all 5556
all 5557
imp 5558 89
imp 5500 5559
imp 5560 89
imp 5561 89
imp 5484 5562
imp 5563 89
* 5460 894
s 5565
= 2473 5566
imp 5567 89
all 5568
imp 5569 89
* 1 5566
+ 5571 887
= 870 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 5570 5577
imp 5578 89
+ 5536 1
= 5580 5
imp 5581 89
all 5582
imp 5583 89
imp 5584 1723
imp 5585 89
imp 5586 1922
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
imp 5591 1456
imp 5591 89
imp 5593 1459
imp 5594 89
imp 5592 5595
imp 5596 89
imp 2522 5597
imp 2507 5598
imp 5504 5599
all 5600
all 5601
all 5602
imp 5603 89
imp 5579 5604
imp 5605 89
imp 5606 89
imp 2472 5607
imp 5608 89
= 184 2687
imp 5610 89
all 5611
imp 5612 89
* 183 2588
s 5614
= 7 5615
imp 5616 89
all 5617
imp 5618 89
* 1 5615
+ 5620 5
= 2523 5621
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 5619 5626
imp 5627 89
= 8 5423
imp 5629 89
all 5630
imp 5631 89
= 7 5377
imp 5633 89
all 5634
imp 5635 89
imp 298 5636
imp 1722 5637
all 5638
imp 5639 89
imp 207 5640
imp 5641 89
imp 5642 89
imp 5632 5643
imp 5644 89
imp 5645 89
imp 259 5646
imp 5647 89
imp 5628 5648
imp 5613 5649
all 5650
all 5651
= 8 5511
imp 5653 89
all 5654
imp 5655 89
imp 298 5290
imp 1722 5657
all 5658
imp 5659 89
imp 207 5660
imp 5661 89
= 7 2687
imp 5663 89
all 5664
imp 5665 89
* 6 2588
s 5667
= 184 5668
imp 5669 89
all 5670
imp 5671 89
* 1 5668
+ 5673 17
= 2523 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5672 5679
imp 5680 89
imp 5681 89
imp 5666 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5662 5687
imp 5656 5688
imp 259 5689
all 5690
= 695 2606
imp 5692 89
all 5693
imp 5694 89
= 184 2606
imp 5696 89
all 5697
imp 5698 89
* 313 2523
s 5700
= 7 5701
imp 5702 89
all 5703
imp 5704 89
* 1 5701
+ 5706 5
= 2687 5707
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 5705 5712
imp 5713 89
* 183 2523
s 5715
= 7 5716
imp 5717 89
all 5718
imp 5719 89
* 1 5716
+ 5721 5
= 2687 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 5720 5727
imp 5728 89
imp 5729 37
imp 5714 5730
imp 5699 5731
imp 5695 5732
all 5733
all 5734
all 5735
imp 5736 89
imp 5691 5737
imp 5738 89
imp 5739 89
imp 5652 5740
imp 5741 89
= 184 5701
imp 5743 89
all 5744
imp 5745 89
+ 5706 17
= 2687 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5746 5752
imp 5753 89
* 313 2377
s 5755
= 7 5756
imp 5757 89
all 5758
imp 5759 89
* 1 5756
+ 5761 5
= 2588 5762
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
imp 5760 5767
imp 5768 89
v n35
s 5770
* 5771 142
s 5772
= 7 5773
imp 5774 89
all 5775
imp 5776 89
* 1 5773
+ 5778 5
= 394 5779
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 5777 5784
imp 5785 89
v n40
= 864 5787
imp 5788 89
all 5789
imp 5790 89
v n38
* 593 5792
s 5793
= 592 5794
imp 5795 89
all 5796
imp 5797 89
v n39
* 1 5794
+ 5800 142
= 5799 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 5798 5806
imp 5807 89
imp 5808 4111
imp 5791 5809
all 5810
all 5811
all 5812
all 5813
all 5814
imp 5815 89
imp 5786 5816
imp 5817 89
imp 5818 89
imp 4026 5819
imp 5820 89
* 1 5377
+ 5822 394
= 549 5823
imp 5824 89
imp 5821 5825
imp 5826 89
imp 5827 89
imp 4011 5828
imp 5829 89
imp 5830 89
imp 4005 5831
imp 5832 89
imp 5833 89
imp 4002 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5769 5857
imp 5754 5858
imp 5695 5859
all 5860
all 5861
all 5862
* 5460 720
s 5864
= 2183 5865
imp 5866 89
all 5867
imp 5868 89
* 1 5865
+ 5870 549
= 865 5871
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
imp 5869 5876
imp 5877 89
= 25 5423
imp 5879 89
all 5880
imp 5881 89
s 4042
s 5883
* 5884 5
s 5885
= 695 5886
imp 5887 89
all 5888
imp 5889 89
* 1 5886
+ 5891 127
= 17 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 5890 5897
imp 5898 89
s 5286
= 695 5900
imp 5901 89
all 5902
imp 5903 89
v n33
+ 5905 1
= 5906 127
imp 5907 89
all 5908
imp 5909 89
imp 5910 1571
imp 5911 89
imp 5912 2092
imp 5912 89
imp 5914 1459
imp 5915 89
imp 5913 5916
imp 5917 89
imp 1815 5918
imp 499 5919
imp 5904 5920
all 5921
all 5922
all 5923
imp 5924 89
imp 5899 5925
imp 5926 89
imp 5927 89
imp 1779 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 2587 5936
imp 5882 5937
all 5938
all 5939
imp 5940 89
imp 5878 5941
imp 5942 89
s 5460
* 5944 394
s 5945
= 184 5946
imp 5947 89
all 5948
imp 5949 89
* 1 5946
+ 5951 17
= 542 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 5950 5957
imp 5958 89
* 5944 127
s 5960
= 7 5961
imp 5962 89
all 5963
imp 5964 89
* 1 5961
+ 5966 5
= 142 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5965 5972
imp 5973 89
s 4047
= 864 5975
imp 5976 89
all 5977
imp 5978 89
v n31
+ 5980 1
= 5981 394
imp 5982 89
all 5983
imp 5984 89
imp 5985 2398
imp 5986 89
imp 5987 2406
imp 5987 89
imp 5989 2411
imp 5990 89
imp 5988 5991
imp 5992 89
imp 2376 5993
imp 2361 5994
imp 2349 5995
imp 2334 5996
imp 5979 5997
all 5998
all 5999
all 6000
all 6001
all 6002
imp 6003 89
imp 5974 6004
imp 6005 89
imp 6006 89
imp 5959 6007
imp 6008 89
imp 6009 89
imp 1626 6010
imp 6011 89
imp 6012 89
imp 2287 6013
imp 6014 89
imp 6015 5139
imp 5943 6016
imp 5863 6017
imp 5742 6018
imp 5609 6019
imp 5564 6020
imp 5469 6021
imp 5453 6022
imp 5414 6023
imp 5376 6024
all 6025
all 6026
all 6027
all 6028
all 6029
all 6030
all 6031
all 6032
all 6033
all 6034
all 6035
all 6036
all 6037
all 6038
all 6039
all 6040
all 6041
all 6042
all 6043
all 6044
all 6045
all 6046
all 6047
all 6048
all 6049
all 6050
imp 6051 89
imp 2746 6052
imp 6053 89
imp 6054 89
imp 791 6055
imp 6056 89
hyp
mp 746 6058 6058
mp 791 6058 6058
mp 2746 6058 6058
mp 6051 6061 6058
intro 6062
mp 6054 6060 6063
intro 6064
mp 6057 6059 6065
intro 6066
intro 6067
* 1558 5511
* 6069 5511
= 246 6070
imp 6071 89
all 6072
imp 6073 89
* 1558 2612
* 6075 2612
+ 6076 6076
= 2606 6077
+ 2588 1
= 6079 6070
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
imp 6078 6084
imp 6085 89
imp 6086 89
imp 6074 6087
imp 6088 89
* 2612 5
= 2439 6090
imp 6091 89
all 6092
imp 6093 89
= 1708 549
imp 6095 89
all 6096
imp 6097 89
+ 2377 865
= 6099 2606
* 1558 5423
* 6101 5423
= 246 6102
imp 6103 89
all 6104
imp 6105 89
+ 6070 6070
= 2612 6107
+ 2588 887
= 6109 2612
= 2524 6102
imp 6111 89
all 6112
imp 6113 89
+ 894 1
= 6115 720
imp 6116 89
all 6117
imp 6118 89
* 720 127
+ 6120 1
* 5511 5
= 6121 6122
imp 6123 89
all 6124
imp 6125 89
= 128 5135
imp 6127 89
all 6128
imp 6129 89
imp 6126 6130
imp 6119 6131
imp 6114 6132
imp 6110 6133
imp 6108 6134
imp 6106 6135
* 1558 4940
* 6137 4940
= 246 6138
imp 6139 89
all 6140
imp 6141 89
+ 6102 6102
= 5511 6143
+ 2523 894
= 6145 5511
= 2688 6138
imp 6147 89
all 6148
imp 6149 89
= 1990 865
imp 6151 89
all 6152
imp 6153 89
* 865 17
+ 6155 1
* 5423 5
= 6156 6157
imp 6158 89
all 6159
imp 6160 89
imp 6161 5139
imp 6154 6162
imp 6150 6163
imp 6146 6164
imp 6144 6165
imp 6142 6166
all 6167
* 1558 4042
* 6169 4042
= 246 6170
imp 6171 89
all 6172
imp 6173 89
+ 6138 6138
= 5423 6175
+ 2687 870
= 6177 5423
+ 2606 1
= 6179 6170
imp 6180 89
all 6181
imp 6182 89
* 4940 5
= 1025 6184
imp 6185 89
all 6186
imp 6187 89
imp 6188 5139
imp 1557 6189
imp 6183 6190
imp 6178 6191
imp 6176 6192
imp 6174 6193
all 6194
all 6195
* 1558 4047
* 6197 4047
= 246 6198
imp 6199 89
all 6200
imp 6201 89
+ 6170 6170
= 4940 6203
+ 2606 127
= 6205 4940
= 2613 6198
imp 6207 89
all 6208
imp 6209 89
* 4042 5
= 1025 6211
imp 6212 89
all 6213
imp 6214 89
imp 6215 5139
imp 147 6216
imp 6210 6217
imp 6206 6218
imp 6204 6219
imp 6202 6220
all 6221
all 6222
all 6223
* 1558 4054
* 6225 4054
= 246 6226
imp 6227 89
all 6228
imp 6229 89
+ 6198 6198
= 4042 6231
= 2144 4042
= 1735 6226
imp 6234 89
all 6235
imp 6236 89
* 4047 5
= 1025 6238
imp 6239 89
all 6240
imp 6241 89
imp 6242 5139
imp 147 6243
imp 6237 6244
imp 6233 6245
imp 6232 6246
imp 6230 6247
all 6248
all 6249
all 6250
all 6251
* 1558 5286
* 6253 5286
= 246 6254
imp 6255 89
all 6256
imp 6257 89
+ 6226 6226
= 394 6259
= 1735 6254
imp 6261 89
all 6262
imp 6263 89
imp 6264 5141
imp 5130 6265
imp 6260 6266
imp 6258 6267
all 6268
all 6269
all 6270
all 6271
all 6272
spec 5151 6076 6058
spec 6273 2606 6274
spec 6252 2377 6275
spec 6224 865 6276
spec 6196 542 6277
spec 6168 5 6278
spec 6136 1 6279
mp 6074 6280 6058
mp 6078 6281 6058
* 51 2687
s 6283
= 246 6284
imp 6285 89
all 6286
imp 6287 89
* 1 6284
+ 6289 0
= 2606 6290
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 6288 6295
imp 6296 89
+ 2682 1
s 5511
* 6299 2687
s 6300
= 6298 6301
imp 6302 89
all 6303
imp 6304 89
* 1 6301
+ 6306 2523
= 2606 6307
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 6305 6312
imp 6313 89
= 695 4042
imp 6315 89
all 6316
imp 6317 89
* 313 5511
s 6319
= 184 6320
imp 6321 89
all 6322
imp 6323 89
* 1 6320
+ 6325 17
= 5423 6326
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
imp 6324 6331
imp 6332 89
* 1537 5511
s 6334
= 7 6335
imp 6336 89
all 6337
imp 6338 89
* 1 6335
+ 6340 5
= 5423 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 6339 6346
imp 6347 89
= 7 5980
imp 6349 89
all 6350
imp 6351 89
imp 1921 6352
imp 1722 6353
all 6354
imp 6355 89
imp 5176 6356
imp 6357 89
imp 6358 1456
imp 6358 89
imp 6360 1459
imp 6361 89
imp 6359 6362
imp 6363 89
imp 6348 6364
imp 6333 6365
imp 6318 6366
all 6367
all 6368
all 6369
imp 6370 89
imp 6314 6371
imp 6372 89
imp 6373 89
imp 6297 6374
imp 6375 89
* 51 870
s 6377
= 246 6378
imp 6379 89
all 6380
imp 6381 89
* 1 6378
+ 6383 0
= 877 6384
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 6382 6389
imp 6390 89
* 6299 870
s 6392
= 7 6393
imp 6394 89
all 6395
imp 6396 89
* 1 6393
+ 6398 5
= 877 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6397 6404
imp 6405 89
* 313 2069
s 6407
= 184 6408
imp 6409 89
all 6410
imp 6411 89
* 1 6408
+ 6413 17
= 2377 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6412 6419
imp 6420 89
* 1537 2069
s 6422
= 7 6423
imp 6424 89
all 6425
imp 6426 89
* 1 6423
+ 6428 5
= 2377 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6427 6434
imp 6435 89
= 5981 5
imp 6437 89
all 6438
imp 6439 89
imp 6440 1723
imp 6441 89
imp 6442 1922
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 1456
imp 6447 89
imp 6449 1459
imp 6450 89
imp 6448 6451
imp 6452 89
imp 6436 6453
imp 6421 6454
imp 6318 6455
all 6456
all 6457
all 6458
imp 6459 89
imp 6406 6460
imp 6461 89
imp 6462 89
imp 6391 6463
imp 6464 89
= 6079 2612
imp 6465 6466
imp 6376 6467
* 51 2606
s 6469
= 246 6470
imp 6471 89
all 6472
imp 6473 89
* 1 6470
+ 6475 0
= 2612 6476
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 6474 6481
imp 6482 89
+ 4924 1
* 5424 2606
s 6485
= 6484 6486
imp 6487 89
all 6488
imp 6489 89
* 1 6486
+ 6491 2687
= 2612 6492
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 6490 6497
imp 6498 89
= 695 4047
imp 6500 89
all 6501
imp 6502 89
* 313 5423
s 6504
= 184 6505
imp 6506 89
all 6507
imp 6508 89
* 1 6505
+ 6510 17
= 4940 6511
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
imp 6509 6516
imp 6517 89
* 1537 5423
s 6519
= 7 6520
imp 6521 89
all 6522
imp 6523 89
* 1 6520
+ 6525 5
= 4940 6526
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 6524 6531
imp 6532 89
v n32
= 7 6534
imp 6535 89
all 6536
imp 6537 89
imp 1921 6538
imp 1722 6539
all 6540
imp 6541 89
imp 5176 6542
imp 6543 89
imp 6544 1456
imp 6544 89
imp 6546 1459
imp 6547 89
imp 6545 6548
imp 6549 89
imp 6533 6550
imp 6518 6551
imp 6503 6552
all 6553
all 6554
all 6555
imp 6556 89
imp 6499 6557
imp 6558 89
imp 6559 89
imp 6483 6560
imp 6561 89
= 2063 5208
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 5206 6567
imp 6568 89
* 5424 17
s 6570
= 7 6571
imp 6572 89
all 6573
imp 6574 89
* 1 6571
+ 6576 5
= 2063 6577
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 6575 6582
imp 6583 89
= 2588 5221
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 5219 6589
imp 6590 89
= 2588 5236
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 5234 6596
imp 6597 89
+ 6534 1
= 6599 5
imp 6600 89
all 6601
imp 6602 89
imp 6603 1723
imp 6604 89
imp 6605 1922
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 6610 1456
imp 6610 89
imp 6612 1459
imp 6613 89
imp 6611 6614
imp 6615 89
imp 6598 6616
imp 6591 6617
imp 6503 6618
all 6619
all 6620
all 6621
imp 6622 89
imp 6584 6623
imp 6624 89
imp 6625 89
imp 6569 6626
imp 6627 89
= 2524 5511
imp 6628 6629
imp 6562 6630
all 6631
* 51 2612
s 6633
= 246 6634
imp 6635 89
all 6636
imp 6637 89
* 1 6634
+ 6639 0
= 5511 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 6638 6645
imp 6646 89
+ 2607 1
* 5385 2612
s 6649
= 6648 6650
imp 6651 89
all 6652
imp 6653 89
* 1 6650
+ 6655 2606
= 5511 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 6654 6661
imp 6662 89
= 695 4054
imp 6664 89
all 6665
imp 6666 89
* 313 4940
s 6668
= 184 6669
imp 6670 89
all 6671
imp 6672 89
* 1 6669
+ 6674 17
= 4042 6675
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 6673 6680
imp 6681 89
* 1537 4940
s 6683
= 7 6684
imp 6685 89
all 6686
imp 6687 89
* 1 6684
+ 6689 5
= 4042 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6688 6695
imp 6696 89
= 7 5905
imp 6698 89
all 6699
imp 6700 89
imp 1921 6701
imp 1722 6702
all 6703
imp 6704 89
imp 5176 6705
imp 6706 89
imp 6707 1456
imp 6707 89
imp 6709 1459
imp 6710 89
imp 6708 6711
imp 6712 89
imp 6697 6713
imp 6682 6714
imp 6667 6715
all 6716
all 6717
all 6718
imp 6719 89
imp 6663 6720
imp 6721 89
imp 6722 89
imp 6647 6723
imp 6724 89
* 5385 17
s 6726
= 7 6727
imp 6728 89
all 6729
imp 6730 89
* 1 6727
+ 6732 5
= 127 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 6731 6738
imp 6739 89
= 5906 5
imp 6741 89
all 6742
imp 6743 89
imp 6744 1723
imp 6745 89
imp 6746 1922
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 1456
imp 6751 89
imp 6753 1459
imp 6754 89
imp 6752 6755
imp 6756 89
imp 5243 6757
imp 5228 6758
imp 6667 6759
all 6760
all 6761
all 6762
imp 6763 89
imp 6740 6764
imp 6765 89
imp 6766 89
imp 5215 6767
imp 6768 89
= 2688 5423
imp 6769 6770
imp 6725 6771
all 6772
all 6773
* 51 5511
s 6775
= 246 6776
imp 6777 89
all 6778
imp 6779 89
* 1 6776
+ 6781 0
= 5423 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6780 6787
imp 6788 89
* 5883 5511
s 6790
= 592 6791
imp 6792 89
all 6793
imp 6794 89
* 1 6791
+ 6796 142
= 5423 6797
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
imp 6795 6802
imp 6803 89
* 313 4042
s 6805
= 184 6806
imp 6807 89
all 6808
imp 6809 89
* 1 6806
+ 6811 17
= 4047 6812
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
imp 6810 6817
imp 6818 89
* 1537 4042
s 6820
= 7 6821
imp 6822 89
all 6823
imp 6824 89
* 1 6821
+ 6826 5
= 4047 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6825 6832
imp 6833 89
v n34
= 7 6835
imp 6836 89
all 6837
imp 6838 89
imp 1921 6839
imp 1722 6840
all 6841
imp 6842 89
imp 5176 6843
imp 6844 89
imp 6845 1456
imp 6845 89
imp 6847 1459
imp 6848 89
imp 6846 6849
imp 6850 89
imp 6834 6851
imp 6819 6852
imp 5329 6853
all 6854
all 6855
all 6856
imp 6857 89
imp 6804 6858
imp 6859 89
imp 6860 89
imp 6789 6861
imp 6862 89
* 5883 17
s 6864
= 7 6865
imp 6866 89
all 6867
imp 6868 89
* 1 6865
+ 6870 5
= 127 6871
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 6869 6876
imp 6877 89
+ 6835 1
= 6879 5
imp 6880 89
all 6881
imp 6882 89
imp 6883 1723
imp 6884 89
imp 6885 1922
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 1456
imp 6890 89
imp 6892 1459
imp 6893 89
imp 6891 6894
imp 6895 89
imp 5243 6896
imp 5228 6897
imp 5329 6898
all 6899
all 6900
all 6901
imp 6902 89
imp 6878 6903
imp 6904 89
imp 6905 89
imp 5215 6906
imp 6907 89
= 128 4940
imp 6908 6909
imp 6863 6910
all 6911
all 6912
all 6913
= 4940 826
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 824 6919
imp 6920 89
* 5975 394
s 6922
= 592 6923
imp 6924 89
all 6925
imp 6926 89
* 1 6923
+ 6928 142
= 4940 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6927 6934
imp 6935 89
= 695 5377
imp 6937 89
all 6938
imp 6939 89
= 4054 1967
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 1965 6945
imp 6946 89
= 4054 1982
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 1980 6952
imp 6953 89
= 7 5770
imp 6955 89
all 6956
imp 6957 89
imp 1921 6958
imp 1722 6959
all 6960
imp 6961 89
imp 5176 6962
imp 6963 89
imp 6964 1456
imp 6964 89
imp 6966 1459
imp 6967 89
imp 6965 6968
imp 6969 89
imp 6954 6970
imp 6947 6971
imp 6940 6972
all 6973
all 6974
all 6975
imp 6976 89
imp 6936 6977
imp 6978 89
imp 6979 89
imp 6921 6980
imp 6981 89
* 5975 17
s 6983
= 7 6984
imp 6985 89
all 6986
imp 6987 89
* 1 6984
+ 6989 5
= 127 6990
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 6988 6995
imp 6996 89
+ 5770 1
= 6998 5
imp 6999 89
all 7000
imp 7001 89
imp 7002 1723
imp 7003 89
imp 7004 1922
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 1456
imp 7009 89
imp 7011 1459
imp 7012 89
imp 7010 7013
imp 7014 89
imp 5243 7015
imp 5228 7016
imp 6940 7017
all 7018
all 7019
all 7020
imp 7021 89
imp 6997 7022
imp 7023 89
imp 7024 89
imp 5215 7025
imp 7026 89
= 128 4042
imp 7027 7028
imp 6982 7029
all 7030
all 7031
all 7032
all 7033
* 5387 394
s 7035
= 592 7036
imp 7037 89
all 7038
imp 7039 89
* 1 7036
+ 7041 142
= 542 7042
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
imp 7040 7047
imp 7048 89
= 695 5536
imp 7050 89
all 7051
imp 7052 89
v n36
= 7 7054
imp 7055 89
all 7056
imp 7057 89
imp 1921 7058
imp 1722 7059
all 7060
imp 7061 89
imp 5176 7062
imp 7063 89
imp 7064 1456
imp 7064 89
imp 7066 1459
imp 7067 89
imp 7065 7068
imp 7069 89
imp 1989 7070
imp 1974 7071
imp 7053 7072
all 7073
all 7074
all 7075
imp 7076 89
imp 7049 7077
imp 7078 89
imp 7079 89
imp 833 7080
imp 7081 89
* 5387 17
s 7083
= 7 7084
imp 7085 89
all 7086
imp 7087 89
* 1 7084
+ 7089 5
= 127 7090
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 7088 7095
imp 7096 89
+ 7054 1
= 7098 5
imp 7099 89
all 7100
imp 7101 89
imp 7102 1723
imp 7103 89
imp 7104 1922
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 1456
imp 7109 89
imp 7111 1459
imp 7112 89
imp 7110 7113
imp 7114 89
imp 5243 7115
imp 5228 7116
imp 7053 7117
all 7118
all 7119
all 7120
imp 7121 89
imp 7097 7122
imp 7123 89
imp 7124 89
imp 5215 7125
imp 7126 89
= 128 4047
imp 7127 7128
imp 7082 7129
all 7130
all 7131
all 7132
all 7133
all 7134
v n37
= 7 7136
imp 7137 89
all 7138
imp 7139 89
imp 1921 7140
imp 1722 7141
all 7142
imp 7143 89
imp 5176 7144
imp 7145 89
imp 7146 1456
imp 7146 89
imp 7148 1459
imp 7149 89
imp 7147 7150
imp 7151 89
imp 1989 7152
imp 1974 7153
imp 1959 7154
all 7155
all 7156
all 7157
imp 7158 89
imp 1955 7159
imp 7160 89
imp 7161 89
imp 833 7162
imp 7163 89
+ 7136 1
= 7165 5
imp 7166 89
all 7167
imp 7168 89
imp 7169 1723
imp 7170 89
imp 7171 1922
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7176 1456
imp 7176 89
imp 7178 1459
imp 7179 89
imp 7177 7180
imp 7181 89
imp 5243 7182
imp 5228 7183
imp 1959 7184
all 7185
all 7186
all 7187
imp 7188 89
imp 2034 7189
imp 7190 89
imp 7191 89
imp 5215 7192
imp 7193 89
imp 7194 5256
imp 7164 7195
all 7196
all 7197
all 7198
all 7199
all 7200
all 7201
spec 5265 4042 6058
spec 7202 2606 7203
spec 7135 2523 7204
spec 7034 2588 7205
spec 6914 2377 7206
spec 6774 894 7207
spec 6632 887 7208
spec 6468 865 7209
mp 5564 7210 6058
mp 5609 7211 6058
mp 6100 6282 7212
mp 6083 7213 6058
= 3876 6393
imp 7215 89
all 7216
imp 7217 89
+ 6398 894
= 877 7219
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
imp 7218 7224
imp 7225 89
imp 7226 6460
imp 7227 89
imp 7228 89
imp 6391 7229
imp 7230 89
* 6299 865
s 7232
= 7 7233
imp 7234 89
all 7235
imp 7236 89
* 1 7233
+ 7238 5
= 887 7239
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
imp 7237 7244
imp 7245 89
= 25 4940
imp 7247 89
all 7248
imp 7249 89
* 183 894
s 7251
= 7 7252
imp 7253 89
all 7254
imp 7255 89
* 1 7252
+ 7257 5
= 870 7258
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
imp 7256 7263
imp 7264 89
s 5975
* 7266 5
s 7267
= 695 7268
imp 7269 89
all 7270
imp 7271 89
* 1 7268
+ 7273 127
= 17 7274
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 7272 7279
imp 7280 89
= 695 5415
imp 7282 89
all 7283
imp 7284 89
= 6879 127
imp 7286 89
all 7287
imp 7288 89
imp 7289 1571
imp 7290 89
imp 7291 2092
imp 7291 89
imp 7293 1459
imp 7294 89
imp 7292 7295
imp 7296 89
imp 1815 7297
imp 499 7298
imp 7285 7299
all 7300
all 7301
all 7302
imp 7303 89
imp 7281 7304
imp 7305 89
imp 7306 89
imp 1779 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7265 7315
imp 7250 7316
all 7317
all 7318
imp 7319 89
imp 7246 7320
imp 7321 89
= 6115 5
imp 7323 89
all 7324
imp 7325 89
imp 7322 7326
imp 7231 7327
* 51 877
s 7329
= 246 7330
imp 7331 89
all 7332
imp 7333 89
* 1 7330
+ 7335 0
= 2063 7336
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
imp 7334 7341
imp 7342 89
+ 3877 1
* 5424 877
s 7345
= 7344 7346
imp 7347 89
all 7348
imp 7349 89
* 1 7346
+ 7351 870
= 2063 7352
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 7350 7357
imp 7358 89
= 184 5756
imp 7360 89
all 7361
imp 7362 89
+ 5761 17
= 2588 7364
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
imp 7363 7369
imp 7370 89
* 1537 2377
s 7372
= 7 7373
imp 7374 89
all 7375
imp 7376 89
* 1 7373
+ 7378 5
= 2588 7379
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 7377 7384
imp 7385 89
imp 7386 6616
imp 7371 7387
imp 6503 7388
all 7389
all 7390
all 7391
imp 7392 89
imp 7359 7393
imp 7394 89
imp 7395 89
imp 7343 7396
imp 7397 89
= 894 6577
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
imp 6575 7403
imp 7404 89
= 25 4042
imp 7406 89
all 7407
imp 7408 89
= 877 673
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
imp 671 7414
imp 7415 89
= 695 5428
imp 7417 89
all 7418
imp 7419 89
+ 5433 127
= 17 7421
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
imp 7420 7426
imp 7427 89
s 5536
= 695 7429
imp 7430 89
all 7431
imp 7432 89
= 6998 127
imp 7434 89
all 7435
imp 7436 89
imp 7437 1571
imp 7438 89
imp 7439 2092
imp 7439 89
imp 7441 1459
imp 7442 89
imp 7440 7443
imp 7444 89
imp 1815 7445
imp 499 7446
imp 7433 7447
all 7448
all 7449
all 7450
imp 7451 89
imp 7428 7452
imp 7453 89
imp 7454 89
imp 1779 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 7416 7463
imp 7409 7464
all 7465
all 7466
imp 7467 89
imp 7405 7468
imp 7469 89
imp 7470 1994
imp 7398 7471
all 7472
* 51 2063
s 7474
= 246 7475
imp 7476 89
all 7477
imp 7478 89
* 1 7475
+ 7480 0
= 2069 7481
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 7479 7486
imp 7487 89
+ 1672 1
* 5385 2063
s 7490
= 7489 7491
imp 7492 89
all 7493
imp 7494 89
* 1 7491
+ 7496 877
= 2069 7497
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 7495 7502
imp 7503 89
* 313 2588
s 7505
= 184 7506
imp 7507 89
all 7508
imp 7509 89
* 1 7506
+ 7511 17
= 2523 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7510 7517
imp 7518 89
* 1537 2588
s 7520
= 7 7521
imp 7522 89
all 7523
imp 7524 89
* 1 7521
+ 7526 5
= 2523 7527
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
imp 7525 7532
imp 7533 89
imp 7534 6757
imp 7519 7535
imp 6667 7536
all 7537
all 7538
all 7539
imp 7540 89
imp 7504 7541
imp 7542 89
imp 7543 89
imp 7488 7544
imp 7545 89
= 25 4047
imp 7547 89
all 7548
imp 7549 89
s 5900
* 7551 5
s 7552
= 695 7553
imp 7554 89
all 7555
imp 7556 89
* 1 7553
+ 7558 127
= 17 7559
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 7557 7564
imp 7565 89
s 5980
= 695 7567
imp 7568 89
all 7569
imp 7570 89
= 7098 127
imp 7572 89
all 7573
imp 7574 89
imp 7575 1571
imp 7576 89
imp 7577 2092
imp 7577 89
imp 7579 1459
imp 7580 89
imp 7578 7581
imp 7582 89
imp 1815 7583
imp 499 7584
imp 7571 7585
all 7586
all 7587
all 7588
imp 7589 89
imp 7566 7590
imp 7591 89
imp 7592 89
imp 1779 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 2045 7601
imp 7550 7602
all 7603
all 7604
imp 7605 89
imp 6740 7606
imp 7607 89
= 1553 5
imp 7609 89
all 7610
imp 7611 89
imp 7608 7612
imp 7546 7613
all 7614
all 7615
* 51 2069
s 7617
= 246 7618
imp 7619 89
all 7620
imp 7621 89
* 1 7618
+ 7623 0
= 2377 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
imp 7622 7629
imp 7630 89
* 5883 2069
s 7632
= 592 7633
imp 7634 89
all 7635
imp 7636 89
* 1 7633
+ 7638 142
= 2377 7639
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
imp 7637 7644
imp 7645 89
* 1537 2523
s 7647
= 7 7648
imp 7649 89
all 7650
imp 7651 89
* 1 7648
+ 7653 5
= 2687 7654
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
imp 7652 7659
imp 7660 89
imp 7661 6896
imp 5754 7662
imp 5329 7663
all 7664
all 7665
all 7666
imp 7667 89
imp 7646 7668
imp 7669 89
imp 7670 89
imp 7631 7671
imp 7672 89
= 25 4054
imp 7674 89
all 7675
imp 7676 89
s 5415
* 7678 5
s 7679
= 695 7680
imp 7681 89
all 7682
imp 7683 89
* 1 7680
+ 7685 127
= 17 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 7684 7691
imp 7692 89
s 6534
= 695 7694
imp 7695 89
all 7696
imp 7697 89
= 7165 127
imp 7699 89
all 7700
imp 7701 89
imp 7702 1571
imp 7703 89
imp 7704 2092
imp 7704 89
imp 7706 1459
imp 7707 89
imp 7705 7708
imp 7709 89
imp 1815 7710
imp 499 7711
imp 7698 7712
all 7713
all 7714
all 7715
imp 7716 89
imp 7693 7717
imp 7718 89
imp 7719 89
imp 1779 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 2045 7728
imp 7677 7729
all 7730
all 7731
imp 7732 89
imp 6878 7733
imp 7734 89
imp 7735 665
imp 7673 7736
all 7737
all 7738
all 7739
= 2588 826
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
imp 824 7745
imp 7746 89
= 2588 6929
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
imp 6927 7752
imp 7753 89
= 2606 1967
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 1965 7759
imp 7760 89
= 2606 1982
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 1980 7766
imp 7767 89
imp 7768 7015
imp 7761 7769
imp 6940 7770
all 7771
all 7772
all 7773
imp 7774 89
imp 7754 7775
imp 7776 89
imp 7777 89
imp 7747 7778
imp 7779 89
= 25 5286
imp 7781 89
all 7782
imp 7783 89
s 7429
* 7785 5
s 7786
= 695 7787
imp 7788 89
all 7789
imp 7790 89
* 1 7787
+ 7792 127
= 17 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 7791 7798
imp 7799 89
s 5905
= 695 7801
imp 7802 89
all 7803
imp 7804 89
+ 5792 1
= 7806 127
imp 7807 89
all 7808
imp 7809 89
imp 7810 1571
imp 7811 89
imp 7812 2092
imp 7812 89
imp 7814 1459
imp 7815 89
imp 7813 7816
imp 7817 89
imp 1815 7818
imp 499 7819
imp 7805 7820
all 7821
all 7822
all 7823
imp 7824 89
imp 7800 7825
imp 7826 89
imp 7827 89
imp 1779 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 2045 7836
imp 7784 7837
all 7838
all 7839
imp 7840 89
imp 6997 7841
imp 7842 89
imp 7843 665
imp 7780 7844
all 7845
all 7846
all 7847
all 7848
imp 1989 7115
imp 1974 7850
imp 7053 7851
all 7852
all 7853
all 7854
imp 7855 89
imp 7049 7856
imp 7857 89
imp 7858 89
imp 833 7859
imp 7860 89
= 25 5377
imp 7862 89
all 7863
imp 7864 89
s 7567
* 7866 5
s 7867
= 695 7868
imp 7869 89
all 7870
imp 7871 89
* 1 7868
+ 7873 127
= 17 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7872 7879
imp 7880 89
s 6835
= 695 7882
imp 7883 89
all 7884
imp 7885 89
+ 5799 1
= 7887 127
imp 7888 89
all 7889
imp 7890 89
imp 7891 1571
imp 7892 89
imp 7893 2092
imp 7893 89
imp 7895 1459
imp 7896 89
imp 7894 7897
imp 7898 89
imp 1815 7899
imp 499 7900
imp 7886 7901
all 7902
all 7903
all 7904
imp 7905 89
imp 7881 7906
imp 7907 89
imp 7908 89
imp 1779 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 2045 7917
imp 7865 7918
all 7919
all 7920
imp 7921 89
imp 7097 7922
imp 7923 89
imp 7924 665
imp 7861 7925
all 7926
all 7927
all 7928
all 7929
all 7930
imp 1989 7182
imp 1974 7932
imp 1959 7933
all 7934
all 7935
all 7936
imp 7937 89
imp 1955 7938
imp 7939 89
imp 7940 89
imp 833 7941
imp 7942 89
+ 5787 1
= 7944 127
imp 7945 89
all 7946
imp 7947 89
imp 7948 1571
imp 7949 89
imp 7950 2092
imp 7950 89
imp 7952 1459
imp 7953 89
imp 7951 7954
imp 7955 89
imp 1815 7956
imp 499 7957
imp 2068 7958
all 7959
all 7960
all 7961
imp 7962 89
imp 2062 7963
imp 7964 89
imp 7965 89
imp 1779 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 2045 7974
imp 2038 7975
all 7976
all 7977
imp 7978 89
imp 2034 7979
imp 7980 89
imp 7981 665
imp 7943 7982
all 7983
all 7984
all 7985
all 7986
all 7987
all 7988
spec 2132 4042 6058
spec 7989 2606 7990
spec 7931 894 7991
spec 7849 887 7992
spec 7740 865 7993
spec 7616 720 7994
spec 7473 549 7995
spec 7328 542 7996
mp 5609 7997 6058
mp 5943 7998 6058
mp 6098 7214 7999
+ 1726 1
s 5424
* 8002 5
s 8003
= 8001 8004
imp 8005 89
all 8006
imp 8007 89
* 1 8004
+ 8009 865
= 17 8010
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 8008 8015
imp 8016 89
= 695 5975
imp 8018 89
all 8019
imp 8020 89
= 5981 127
imp 8022 89
all 8023
imp 8024 89
imp 8025 1571
imp 8026 89
= 1004 4054
imp 8028 89
imp 1002 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 389 8034
imp 8035 89
imp 1575 8036
imp 8037 89
imp 8038 1588
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 8027 8043
imp 8027 89
imp 8045 1459
imp 8046 89
imp 8044 8047
imp 8048 89
imp 1815 8049
imp 499 8050
imp 8021 8051
all 8052
all 8053
all 8054
imp 8055 89
imp 8017 8056
imp 8057 89
imp 8058 89
imp 1779 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
= 2613 2612
imp 8067 89
all 8068
imp 8069 89
+ 5511 1
= 8071 5511
imp 8072 89
all 8073
imp 8074 89
s 5385
* 8076 5
s 8077
= 695 8078
imp 8079 89
all 8080
imp 8081 89
* 1 8078
+ 8083 127
= 17 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 8082 8089
imp 8090 89
= 695 5387
imp 8092 89
all 8093
imp 8094 89
= 6599 127
imp 8096 89
all 8097
imp 8098 89
imp 8099 1571
imp 8100 89
= 1004 5286
imp 8102 89
imp 1002 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 389 8108
imp 8109 89
imp 1575 8110
imp 8111 89
imp 8112 1588
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8101 8117
imp 8101 89
imp 8119 1459
imp 8120 89
imp 8118 8121
imp 8122 89
imp 1815 8123
imp 499 8124
imp 8095 8125
all 8126
all 8127
all 8128
imp 8129 89
imp 8091 8130
imp 8131 89
imp 8132 89
imp 1779 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 7246 8141
imp 8075 8142
spec 5939 2606 6058
spec 8143 542 8144
spec 107 2606 6058
mp 8070 8145 8146
mp 5878 8147 6058
intro 8148
mp 5940 6058 6058
intro 8150
intro 8151
mp 5942 6058 8152
intro 8153
dne 8154
mp 5940 8149 8155
intro 8156
mp 5878 6058 6058
intro 8158
intro 8159
mp 5942 6058 8160
intro 8161
dne 8162
mp 5878 8157 8163
intro 8164
mp 5943 8165 6058
* 5511 17
= 6121 8167
imp 8168 89
all 8169
imp 8170 89
* 865 142
+ 8172 1
* 5423 127
= 8173 8174
imp 8175 89
all 8176
imp 8177 89
= 1559 805
imp 8179 89
all 8180
imp 8181 89
+ 810 51
= 720 8183
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 8182 8188
imp 8189 89
* 8002 549
s 8191
= 592 8192
imp 8193 89
all 8194
imp 8195 89
* 1 8192
+ 8197 142
= 720 8198
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 8196 8203
imp 8204 89
* 8002 394
s 8206
= 695 8207
imp 8208 89
all 8209
imp 8210 89
* 1 8207
+ 8212 127
= 542 8213
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
imp 8211 8218
imp 8219 89
= 864 5900
imp 8221 89
all 8222
imp 8223 89
= 5906 394
imp 8225 89
all 8226
imp 8227 89
imp 8228 2398
imp 8229 89
imp 8230 2406
imp 8230 89
imp 8232 2411
imp 8233 89
imp 8231 8234
imp 8235 89
imp 934 8236
imp 919 8237
imp 903 8238
imp 886 8239
imp 8224 8240
all 8241
all 8242
all 8243
all 8244
all 8245
imp 8246 89
imp 8220 8247
imp 8248 89
imp 8249 89
imp 8205 8250
imp 8251 89
imp 8252 89
imp 833 8253
imp 8254 89
imp 8255 89
imp 8190 8256
imp 8257 89
* 8076 17
s 8259
= 2473 8260
imp 8261 89
all 8262
imp 8263 89
* 1 8260
+ 8265 887
= 127 8266
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 8264 8271
imp 8272 89
imp 5243 8123
imp 5228 8274
imp 8095 8275
all 8276
all 8277
all 8278
imp 8279 89
imp 8273 8280
imp 8281 89
imp 8282 89
imp 5215 8283
imp 8284 89
= 1559 2169
imp 8286 89
all 8287
imp 8288 89
+ 2174 51
= 865 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 8289 8295
imp 8296 89
* 8076 720
s 8298
= 864 8299
imp 8300 89
all 8301
imp 8302 89
* 1 8299
+ 8304 394
= 865 8305
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 8303 8310
imp 8311 89
* 8076 542
s 8313
= 7 8314
imp 8315 89
all 8316
imp 8317 89
* 1 8314
+ 8319 5
= 549 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 8318 8325
imp 8326 89
= 864 5415
imp 8328 89
all 8329
imp 8330 89
* 593 877
s 8332
= 592 8333
imp 8334 89
all 8335
imp 8336 89
* 1 8333
+ 8338 142
= 2063 8339
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 8337 8344
imp 8345 89
* 593 894
s 8347
= 695 8348
imp 8349 89
all 8350
imp 8351 89
* 1 8348
+ 8353 127
= 870 8354
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
imp 8352 8359
imp 8360 89
* 904 877
s 8362
= 184 8363
imp 8364 89
all 8365
imp 8366 89
* 1 8363
+ 8368 17
= 2063 8369
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 8367 8374
imp 8375 89
* 904 894
s 8377
= 7 8378
imp 8379 89
all 8380
imp 8381 89
* 1 8378
+ 8383 5
= 870 8384
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
imp 8382 8389
imp 8390 89
= 6879 394
imp 8392 89
all 8393
imp 8394 89
imp 8395 2398
imp 8396 89
imp 8397 2406
imp 8397 89
imp 8399 2411
imp 8400 89
imp 8398 8401
imp 8402 89
imp 8391 8403
imp 8376 8404
imp 8361 8405
imp 8346 8406
imp 8331 8407
all 8408
all 8409
all 8410
all 8411
all 8412
imp 8413 89
imp 8327 8414
imp 8415 89
imp 8416 89
imp 8312 8417
imp 8418 89
imp 8419 89
imp 1501 8420
imp 8421 89
imp 8422 89
imp 8297 8423
imp 8424 89
* 887 394
+ 8426 1
= 8427 6184
imp 8428 89
all 8429
imp 8430 89
imp 8425 8431
imp 8285 8432
* 5884 127
s 8434
= 3876 8435
imp 8436 89
all 8437
imp 8438 89
* 1 8435
+ 8440 894
= 142 8441
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 8439 8446
imp 8447 89
= 1004 5377
imp 8449 89
imp 1002 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 389 8455
imp 8456 89
imp 1575 8457
imp 8458 89
imp 8459 1588
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 5912 8464
imp 8465 5916
imp 8466 89
imp 1671 8467
imp 1656 8468
imp 5904 8469
all 8470
all 8471
all 8472
imp 8473 89
imp 8448 8474
imp 8475 89
imp 8476 89
imp 1626 8477
imp 8478 89
= 1559 4614
imp 8480 89
all 8481
imp 8482 89
+ 4619 51
= 887 8484
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
imp 8483 8489
imp 8490 89
* 5884 865
s 8492
= 184 8493
imp 8494 89
all 8495
imp 8496 89
* 1 8493
+ 8498 17
= 887 8499
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
imp 8497 8504
imp 8505 89
* 5884 549
s 8507
= 7 8508
imp 8509 89
all 8510
imp 8511 89
* 1 8508
+ 8513 5
= 720 8514
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
imp 8512 8519
imp 8520 89
= 864 7429
imp 8522 89
all 8523
imp 8524 89
= 184 4687
imp 8526 89
all 8527
imp 8528 89
+ 4692 17
= 2069 8530
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 8529 8535
imp 8536 89
= 7 906
imp 8538 89
all 8539
imp 8540 89
+ 911 5
= 877 8542
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 8541 8547
imp 8548 89
= 6998 394
imp 8550 89
all 8551
imp 8552 89
imp 8553 2398
imp 8554 89
imp 8555 2406
imp 8555 89
imp 8557 2411
imp 8558 89
imp 8556 8559
imp 8560 89
imp 8549 8561
imp 8537 8562
imp 4673 8563
imp 3745 8564
imp 8525 8565
all 8566
all 8567
all 8568
all 8569
all 8570
imp 8571 89
imp 8521 8572
imp 8573 89
imp 8574 89
imp 8506 8575
imp 8576 89
imp 8577 89
imp 818 8578
imp 8579 89
imp 8580 89
imp 8491 8581
imp 8582 89
* 894 17
+ 8584 1
= 8585 6211
imp 8586 89
all 8587
imp 8588 89
imp 8583 8589
imp 8479 8590
all 8591
* 7266 142
s 8593
= 7344 8594
imp 8595 89
all 8596
imp 8597 89
* 1 8594
+ 8599 870
= 394 8600
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
imp 8598 8605
imp 8606 89
* 1537 549
s 8608
= 7 8609
imp 8610 89
all 8611
imp 8612 89
* 1 8609
+ 8614 5
= 720 8615
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 8613 8620
imp 8621 89
= 1004 5536
imp 8623 89
imp 1002 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
imp 389 8629
imp 8630 89
imp 1575 8631
imp 8632 89
imp 8633 1588
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
imp 7291 8638
imp 8639 7295
imp 8640 89
imp 8622 8641
imp 3998 8642
imp 7285 8643
all 8644
all 8645
all 8646
imp 8647 89
imp 8607 8648
imp 8649 89
imp 8650 89
imp 4026 8651
imp 8652 89
* 51 887
s 8654
= 1559 8655
imp 8656 89
all 8657
imp 8658 89
* 1 8655
+ 8660 51
= 894 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 8659 8666
imp 8667 89
= 865 1619
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
imp 1617 8673
imp 8674 89
* 7266 887
s 8676
= 184 8677
imp 8678 89
all 8679
imp 8680 89
* 1 8677
+ 8682 17
= 894 8683
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
imp 8681 8688
imp 8689 89
* 7266 127
s 8691
= 7 8692
imp 8693 89
all 8694
imp 8695 89
* 1 8692
+ 8697 5
= 865 8698
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
imp 8696 8703
imp 8704 89
= 864 7567
imp 8706 89
all 8707
imp 8708 89
* 593 2069
s 8710
= 592 8711
imp 8712 89
all 8713
imp 8714 89
* 1 8711
+ 8716 142
= 2377 8717
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
imp 8715 8722
imp 8723 89
= 2063 2342
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
imp 2340 8729
imp 8730 89
* 904 2069
s 8732
= 184 8733
imp 8734 89
all 8735
imp 8736 89
* 1 8733
+ 8738 17
= 2377 8739
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
imp 8737 8744
imp 8745 89
= 2063 2369
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 2367 8751
imp 8752 89
= 7098 394
imp 8754 89
all 8755
imp 8756 89
imp 8757 2398
imp 8758 89
imp 8759 2406
imp 8759 89
imp 8761 2411
imp 8762 89
imp 8760 8763
imp 8764 89
imp 8753 8765
imp 8746 8766
imp 8731 8767
imp 8724 8768
imp 8709 8769
all 8770
all 8771
all 8772
all 8773
all 8774
imp 8775 89
imp 8705 8776
imp 8777 89
imp 8778 89
imp 8690 8779
imp 8780 89
imp 8781 89
imp 8675 8782
imp 8783 89
imp 8784 89
imp 8668 8785
imp 8786 89
* 870 17
+ 8788 1
= 8789 6238
imp 8790 89
all 8791
imp 8792 89
imp 8787 8793
imp 8653 8794
all 8795
all 8796
* 5426 394
s 8798
= 7489 8799
imp 8800 89
all 8801
imp 8802 89
* 1 8799
+ 8804 877
= 542 8805
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
imp 8803 8810
imp 8811 89
= 1004 5980
imp 8813 89
imp 1002 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 389 8819
imp 8820 89
imp 1575 8821
imp 8822 89
imp 8823 1588
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 7439 8828
imp 8829 7443
imp 8830 89
imp 1989 8831
imp 1974 8832
imp 7433 8833
all 8834
all 8835
all 8836
imp 8837 89
imp 8812 8838
imp 8839 89
imp 8840 89
imp 833 8841
imp 8842 89
= 1559 2459
imp 8844 89
all 8845
imp 8846 89
+ 2464 51
= 870 8848
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
imp 8847 8853
imp 8854 89
* 5426 894
s 8856
= 184 8857
imp 8858 89
all 8859
imp 8860 89
* 1 8857
+ 8862 17
= 870 8863
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
imp 8861 8868
imp 8869 89
* 5426 127
s 8871
= 7 8872
imp 8873 89
all 8874
imp 8875 89
* 1 8872
+ 8877 5
= 142 8878
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
imp 8876 8883
imp 8884 89
= 864 7694
imp 8886 89
all 8887
imp 8888 89
* 593 2377
s 8890
= 592 8891
imp 8892 89
all 8893
imp 8894 89
* 1 8891
+ 8896 142
= 2588 8897
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 8895 8902
imp 8903 89
* 904 2377
s 8905
= 184 8906
imp 8907 89
all 8908
imp 8909 89
* 1 8906
+ 8911 17
= 2588 8912
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
imp 8910 8917
imp 8918 89
= 7165 394
imp 8920 89
all 8921
imp 8922 89
imp 8923 2398
imp 8924 89
imp 8925 2406
imp 8925 89
imp 8927 2411
imp 8928 89
imp 8926 8929
imp 8930 89
imp 2376 8931
imp 8919 8932
imp 2349 8933
imp 8904 8934
imp 8889 8935
all 8936
all 8937
all 8938
all 8939
all 8940
imp 8941 89
imp 8885 8942
imp 8943 89
imp 8944 89
imp 8870 8945
imp 8946 89
imp 8947 89
imp 1626 8948
imp 8949 89
imp 8950 89
imp 8855 8951
imp 8952 89
* 877 17
+ 8954 1
* 4054 5
= 8955 8956
imp 8957 89
all 8958
imp 8959 89
imp 8953 8960
imp 8843 8961
all 8962
all 8963
all 8964
+ 2064 1
* 7551 542
s 8967
= 8966 8968
imp 8969 89
all 8970
imp 8971 89
* 1 8968
+ 8973 2063
= 549 8974
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 8972 8979
imp 8980 89
= 1004 6534
imp 8982 89
imp 1002 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 389 8988
imp 8989 89
imp 1575 8990
imp 8991 89
imp 8992 1588
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 7577 8997
imp 8998 7581
imp 8999 89
imp 1552 9000
imp 1536 9001
imp 7571 9002
all 9003
all 9004
all 9005
imp 9006 89
imp 8981 9007
imp 9008 89
imp 9009 89
imp 1501 9010
imp 9011 89
= 877 2280
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 2279 9017
imp 9018 89
* 7551 394
s 9020
= 184 9021
imp 9022 89
all 9023
imp 9024 89
* 1 9021
+ 9026 17
= 877 9027
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 9025 9032
imp 9033 89
* 7551 127
s 9035
= 7 9036
imp 9037 89
all 9038
imp 9039 89
* 1 9036
+ 9041 5
= 142 9042
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
imp 9040 9047
imp 9048 89
= 864 7801
imp 9050 89
all 9051
imp 9052 89
= 2523 2327
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
imp 2326 9058
imp 9059 89
= 2523 2354
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
imp 2353 9065
imp 9066 89
= 7806 394
imp 9068 89
all 9069
imp 9070 89
imp 9071 2398
imp 9072 89
imp 9073 2406
imp 9073 89
imp 9075 2411
imp 9076 89
imp 9074 9077
imp 9078 89
imp 2376 9079
imp 9067 9080
imp 2349 9081
imp 9060 9082
imp 9053 9083
all 9084
all 9085
all 9086
all 9087
all 9088
imp 9089 89
imp 9049 9090
imp 9091 89
imp 9092 89
imp 9034 9093
imp 9094 89
imp 9095 89
imp 1626 9096
imp 9097 89
imp 9098 89
imp 9019 9099
imp 9100 89
* 2063 17
+ 9102 1
* 5286 5
= 9103 9104
imp 9105 89
all 9106
imp 9107 89
imp 9101 9108
imp 9012 9109
all 9110
all 9111
all 9112
all 9113
+ 2318 1
* 7678 549
s 9116
= 9115 9117
imp 9118 89
all 9119
imp 9120 89
* 1 9117
+ 9122 2069
= 720 9123
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 9121 9128
imp 9129 89
* 313 887
s 9131
= 184 9132
imp 9133 89
all 9134
imp 9135 89
* 1 9132
+ 9137 17
= 894 9138
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 9136 9143
imp 9144 89
* 1537 887
s 9146
= 7 9147
imp 9148 89
all 9149
imp 9150 89
* 1 9147
+ 9152 5
= 894 9153
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
imp 9151 9158
imp 9159 89
= 1004 5905
imp 9161 89
imp 1002 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 389 9167
imp 9168 89
imp 1575 9169
imp 9170 89
imp 9171 1588
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 7704 9176
imp 9177 7708
imp 9178 89
imp 9160 9179
imp 9145 9180
imp 7698 9181
all 9182
all 9183
all 9184
imp 9185 89
imp 9130 9186
imp 9187 89
imp 9188 89
imp 818 9189
imp 9190 89
* 7678 394
s 9192
= 184 9193
imp 9194 89
all 9195
imp 9196 89
* 1 9193
+ 9198 17
= 542 9199
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
imp 9197 9204
imp 9205 89
* 7678 127
s 9207
= 7 9208
imp 9209 89
all 9210
imp 9211 89
* 1 9208
+ 9213 5
= 142 9214
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
imp 9212 9219
imp 9220 89
= 864 7882
imp 9222 89
all 9223
imp 9224 89
= 7887 394
imp 9226 89
all 9227
imp 9228 89
imp 9229 2398
imp 9230 89
imp 9231 2406
imp 9231 89
imp 9233 2411
imp 9234 89
imp 9232 9235
imp 9236 89
imp 2376 9237
imp 2361 9238
imp 2349 9239
imp 2334 9240
imp 9225 9241
all 9242
all 9243
all 9244
all 9245
all 9246
imp 9247 89
imp 9221 9248
imp 9249 89
imp 9250 89
imp 9206 9251
imp 9252 89
imp 9253 89
imp 1626 9254
imp 9255 89
imp 9256 89
imp 2287 9257
imp 9258 89
* 2069 17
+ 9260 1
* 5377 5
= 9261 9262
imp 9263 89
all 9264
imp 9265 89
imp 9259 9266
imp 9191 9267
all 9268
all 9269
all 9270
all 9271
all 9272
* 7785 720
s 9274
= 2183 9275
imp 9276 89
all 9277
imp 9278 89
* 1 9275
+ 9280 549
= 865 9281
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
imp 9279 9286
imp 9287 89
= 1004 6835
imp 9289 89
imp 1002 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 389 9295
imp 9296 89
imp 1575 9297
imp 9298 89
imp 9299 1588
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 7812 9304
imp 9305 7816
imp 9306 89
imp 2234 9307
imp 2219 9308
imp 7805 9309
all 9310
all 9311
all 9312
imp 9313 89
imp 9288 9314
imp 9315 89
imp 9316 89
imp 2182 9317
imp 9318 89
* 7785 394
s 9320
= 184 9321
imp 9322 89
all 9323
imp 9324 89
* 1 9321
+ 9326 17
= 542 9327
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 9325 9332
imp 9333 89
* 7785 127
s 9335
= 7 9336
imp 9337 89
all 9338
imp 9339 89
* 1 9336
+ 9341 5
= 142 9342
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
imp 9340 9347
imp 9348 89
= 864 5771
imp 9350 89
all 9351
imp 9352 89
= 7944 394
imp 9354 89
all 9355
imp 9356 89
imp 9357 2398
imp 9358 89
imp 9359 2406
imp 9359 89
imp 9361 2411
imp 9362 89
imp 9360 9363
imp 9364 89
imp 2376 9365
imp 2361 9366
imp 2349 9367
imp 2334 9368
imp 9353 9369
all 9370
all 9371
all 9372
all 9373
all 9374
imp 9375 89
imp 9349 9376
imp 9377 89
imp 9378 89
imp 9334 9379
imp 9380 89
imp 9381 89
imp 1626 9382
imp 9383 89
imp 9384 89
imp 2287 9385
imp 9386 89
* 5536 5
= 2439 9388
imp 9389 89
all 9390
imp 9391 89
imp 9387 9392
imp 9319 9393
all 9394
all 9395
all 9396
all 9397
all 9398
all 9399
= 887 2175
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
imp 2173 9405
imp 9406 89
* 7866 720
s 9408
= 2183 9409
imp 9410 89
all 9411
imp 9412 89
* 1 9409
+ 9414 549
= 887 9415
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
imp 9413 9420
imp 9421 89
= 877 2212
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
imp 2210 9427
imp 9428 89
= 877 2227
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
imp 2225 9434
imp 9435 89
= 1004 5770
imp 9437 89
imp 1002 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 389 9443
imp 9444 89
imp 1575 9445
imp 9446 89
imp 9447 1588
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 7893 9452
imp 9453 7897
imp 9454 89
imp 9436 9455
imp 9429 9456
imp 7886 9457
all 9458
all 9459
all 9460
imp 9461 89
imp 9422 9462
imp 9463 89
imp 9464 89
imp 9407 9465
imp 9466 89
* 7866 394
s 9468
= 184 9469
imp 9470 89
all 9471
imp 9472 89
* 1 9469
+ 9474 17
= 542 9475
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
imp 9473 9480
imp 9481 89
* 7866 127
s 9483
= 7 9484
imp 9485 89
all 9486
imp 9487 89
* 1 9484
+ 9489 5
= 142 9490
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 9488 9495
imp 9496 89
s 7054
= 864 9498
imp 9499 89
all 9500
imp 9501 89
v n41
+ 9503 1
= 9504 394
imp 9505 89
all 9506
imp 9507 89
imp 9508 2398
imp 9509 89
imp 9510 2406
imp 9510 89
imp 9512 2411
imp 9513 89
imp 9511 9514
imp 9515 89
imp 2376 9516
imp 2361 9517
imp 2349 9518
imp 2334 9519
imp 9502 9520
all 9521
all 9522
all 9523
all 9524
all 9525
imp 9526 89
imp 9497 9527
imp 9528 89
imp 9529 89
imp 9482 9530
imp 9531 89
imp 9532 89
imp 1626 9533
imp 9534 89
imp 9535 89
imp 2287 9536
imp 9537 89
* 5980 5
= 2439 9539
imp 9540 89
all 9541
imp 9542 89
imp 9538 9543
imp 9467 9544
all 9545
all 9546
all 9547
all 9548
all 9549
all 9550
all 9551
s 7694
* 9553 720
s 9554
= 2183 9555
imp 9556 89
all 9557
imp 9558 89
* 1 9555
+ 9560 549
= 865 9561
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
imp 9559 9566
imp 9567 89
= 695 5771
imp 9569 89
all 9570
imp 9571 89
= 1004 7054
imp 9573 89
imp 1002 9574
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
imp 389 9579
imp 9580 89
imp 1575 9581
imp 9582 89
imp 9583 1588
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 7950 9588
imp 9589 7954
imp 9590 89
imp 2234 9591
imp 2219 9592
imp 9572 9593
all 9594
all 9595
all 9596
imp 9597 89
imp 9568 9598
imp 9599 89
imp 9600 89
imp 2182 9601
imp 9602 89
* 9553 394
s 9604
= 184 9605
imp 9606 89
all 9607
imp 9608 89
* 1 9605
+ 9610 17
= 542 9611
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
imp 9609 9616
imp 9617 89
* 9553 127
s 9619
= 7 9620
imp 9621 89
all 9622
imp 9623 89
* 1 9620
+ 9625 5
= 142 9626
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
imp 9624 9631
imp 9632 89
s 7136
= 864 9634
imp 9635 89
all 9636
imp 9637 89
v n42
+ 9639 1
= 9640 394
imp 9641 89
all 9642
imp 9643 89
imp 9644 2398
imp 9645 89
imp 9646 2406
imp 9646 89
imp 9648 2411
imp 9649 89
imp 9647 9650
imp 9651 89
imp 2376 9652
imp 2361 9653
imp 2349 9654
imp 2334 9655
imp 9638 9656
all 9657
all 9658
all 9659
all 9660
all 9661
imp 9662 89
imp 9633 9663
imp 9664 89
imp 9665 89
imp 9618 9666
imp 9667 89
imp 9668 89
imp 1626 9669
imp 9670 89
imp 9671 89
imp 2287 9672
imp 9673 89
* 6534 5
= 2439 9675
imp 9676 89
all 9677
imp 9678 89
imp 9674 9679
imp 9603 9680
all 9681
all 9682
all 9683
all 9684
all 9685
all 9686
all 9687
all 9688
= 9504 127
imp 9690 89
all 9691
imp 9692 89
imp 9693 1571
imp 9694 89
imp 9695 2257
imp 9695 89
imp 9697 1459
imp 9698 89
imp 9696 9699
imp 9700 89
imp 2234 9701
imp 2219 9702
imp 2204 9703
all 9704
all 9705
all 9706
imp 9707 89
imp 2200 9708
imp 9709 89
imp 9710 89
imp 2182 9711
imp 9712 89
v n43
+ 9714 1
= 9715 394
imp 9716 89
all 9717
imp 9718 89
imp 9719 2398
imp 9720 89
imp 9721 2406
imp 9721 89
imp 9723 2411
imp 9724 89
imp 9722 9725
imp 9726 89
imp 2376 9727
imp 2361 9728
imp 2349 9729
imp 2334 9730
imp 2322 9731
all 9732
all 9733
all 9734
all 9735
all 9736
imp 9737 89
imp 2317 9738
imp 9739 89
imp 9740 89
imp 2302 9741
imp 9742 89
imp 9743 89
imp 1626 9744
imp 9745 89
imp 9746 89
imp 2287 9747
imp 9748 89
imp 9749 2444
imp 9713 9750
all 9751
all 9752
all 9753
all 9754
all 9755
all 9756
all 9757
all 9758
all 9759
spec 2456 4054 6058
spec 9760 5511 9761
spec 9689 5 9762
spec 9552 1 9763
spec 9400 720 9764
spec 9273 549 9765
spec 9114 542 9766
spec 8965 394 9767
spec 8797 142 9768
spec 8592 127 9769
spec 8433 17 9770
mp 8061 9771 6058
mp 8258 9772 6058
mp 8178 6058 9773
intro 9774
gen 9775
mp 8063 6058 9776
intro 9777
dne 9778
mp 8171 6058 9779
intro 9780
gen 9781
mp 8066 8166 9782
intro 9783
dne 9784
mp 6094 8000 9785
intro 9786
mp 6083 6058 6058
intro 9788
intro 9789
mp 6085 6058 9790
intro 9791
dne 9792
mp 6083 9787 9793
intro 9794
mp 6078 6058 6058
intro 9796
intro 9797
mp 6085 6058 9798
intro 9799
dne 9800
mp 6078 9795 9801
intro 9802
mp 6086 6058 6058
intro 9804
intro 9805
mp 6088 6058 9806
intro 9807
dne 9808
mp 6086 9803 9809
intro 9810
mp 6074 6058 6058
intro 9812
intro 9813
mp 6088 6058 9814
intro 9815
dne 9816
mp 6074 9811 9817
intro 9818
* 5511 2606
= 6079 9820
imp 9821 89
all 9822
imp 9823 89
= 184 5536
imp 9825 89
all 9826
imp 9827 89
imp 9828 3226
all 9829
all 9830
+ 5883 1
* 5900 5
s 9833
= 9832 9834
imp 9835 89
all 9836
imp 9837 89
* 1 9834
+ 9839 4042
= 17 9840
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
imp 9838 9845
imp 9846 89
imp 9847 89
imp 9831 9848
imp 9849 89
imp 9850 89
imp 2758 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
= 184 7429
imp 9860 89
all 9861
imp 9862 89
imp 9863 3279
all 9864
all 9865
= 5386 7553
imp 9867 89
all 9868
imp 9869 89
+ 7558 4940
= 17 9871
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 9870 9876
imp 9877 89
imp 9878 89
imp 9866 9879
imp 9880 89
imp 9881 89
imp 2758 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
* 2612 2612
+ 9891 1
= 9892 5511
imp 9893 89
all 9894
imp 9895 89
+ 6299 1
* 5460 5460
= 9897 9898
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
imp 9896 9903
imp 9904 89
* 5423 2612
= 8 9906
imp 9907 89
all 9908
imp 9909 89
= 8 6102
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
imp 6108 9915
imp 9916 89
imp 9917 89
imp 6106 9918
imp 9919 89
imp 9910 9920
imp 9905 9921
imp 9890 9922
imp 9859 9923
= 184 5980
imp 9925 89
all 9926
imp 9927 89
imp 9928 3226
all 9929
all 9930
+ 5975 1
* 5415 5
s 9933
= 9932 9934
imp 9935 89
all 9936
imp 9937 89
* 1 9934
+ 9939 4047
= 17 9940
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 9938 9945
imp 9946 89
imp 9947 89
imp 9931 9948
imp 9949 89
imp 9950 89
imp 2758 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
= 184 7567
imp 9960 89
all 9961
imp 9962 89
imp 9963 3279
all 9964
all 9965
= 9832 7680
imp 9967 89
all 9968
imp 9969 89
+ 7685 4042
= 17 9971
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
imp 9970 9976
imp 9977 89
imp 9978 89
imp 9966 9979
imp 9980 89
imp 9981 89
imp 2758 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
= 3156 5423
imp 9991 89
all 9992
imp 9993 89
= 5425 3179
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
imp 9994 9999
imp 10000 89
* 4940 17
= 8 10002
imp 10003 89
all 10004
imp 10005 89
= 8 6138
imp 10007 89
all 10008
imp 10009 89
imp 10010 89
imp 6144 10011
imp 10012 89
imp 10013 89
imp 6142 10014
imp 10015 89
imp 10006 10016
imp 10001 10017
imp 9990 10018
imp 9959 10019
all 10020
= 184 6534
imp 10022 89
all 10023
imp 10024 89
imp 10025 3226
all 10026
all 10027
+ 5387 1
* 7429 5
s 10030
= 10029 10031
imp 10032 89
all 10033
imp 10034 89
* 1 10031
+ 10036 4054
= 17 10037
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
imp 10035 10042
imp 10043 89
imp 10044 89
imp 10028 10045
imp 10046 89
imp 10047 89
imp 2758 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
= 184 7694
imp 10057 89
all 10058
imp 10059 89
imp 10060 3279
all 10061
all 10062
= 864 7787
imp 10064 89
all 10065
imp 10066 89
+ 7792 394
= 17 10068
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
imp 10067 10073
imp 10074 89
imp 10075 89
imp 10063 10076
imp 10077 89
imp 10078 89
imp 2758 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
* 4042 17
= 8 10088
imp 10089 89
all 10090
imp 10091 89
= 17 6175
= 8 6170
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
imp 10093 10098
imp 10099 89
imp 10100 89
imp 6174 10101
imp 10102 89
imp 10092 10103
imp 3186 10104
imp 10087 10105
imp 10056 10106
all 10107
all 10108
= 184 5905
imp 10110 89
all 10111
imp 10112 89
imp 10113 3226
all 10114
all 10115
* 7567 5
s 10117
= 3230 10118
imp 10119 89
all 10120
imp 10121 89
* 1 10118
+ 10123 542
= 17 10124
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
imp 10122 10129
imp 10130 89
imp 10131 89
imp 10116 10132
imp 10133 89
imp 10134 89
imp 2758 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
= 184 7801
imp 10144 89
all 10145
imp 10146 89
imp 10147 3279
all 10148
all 10149
= 864 7868
imp 10151 89
all 10152
imp 10153 89
+ 7873 394
= 17 10155
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
imp 10154 10160
imp 10161 89
imp 10162 89
imp 10150 10163
imp 10164 89
imp 10165 89
imp 2758 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10174 3336
imp 10143 10175
all 10176
all 10177
all 10178
spec 3342 4940 6058
spec 10179 2612 10180
spec 10109 2606 10181
spec 10021 2687 10182
spec 9924 2377 10183
mp 5414 10184 6058
mp 5453 10185 6058
mp 5469 10186 6058
imp 5636 89
imp 1722 10188
imp 10189 89
imp 5363 10190
imp 5333 10191
all 10192
all 10193
* 6 4047
s 10195
= 184 10196
imp 10197 89
all 10198
imp 10199 89
* 1 10196
+ 10201 17
= 4054 10202
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
imp 10200 10207
imp 10208 89
imp 10209 89
imp 5290 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
imp 5290 10215
imp 1722 10216
all 10217
* 313 4054
s 10219
= 7 10220
imp 10221 89
all 10222
imp 10223 89
* 1 10220
+ 10225 5
= 5286 10226
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
imp 10224 10231
imp 10232 89
* 183 4054
s 10234
= 7 10235
imp 10236 89
all 10237
imp 10238 89
* 1 10235
+ 10240 5
= 5286 10241
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
imp 10239 10246
imp 10247 89
imp 10248 37
imp 10233 10249
imp 5381 10250
imp 6940 10251
all 10252
all 10253
all 10254
imp 10255 89
imp 10218 10256
imp 10257 89
imp 10258 89
imp 10194 10259
imp 10260 89
= 8 4940
imp 10262 89
all 10263
imp 10264 89
imp 298 5540
imp 1722 10266
all 10267
imp 10268 89
imp 207 10269
imp 10270 89
imp 10271 89
imp 10265 10272
imp 10273 89
imp 10274 89
imp 259 10275
imp 10276 89
imp 5729 10277
imp 5699 10278
all 10279
all 10280
= 7 2606
imp 10282 89
all 10283
imp 10284 89
* 6 2523
s 10286
= 184 10287
imp 10288 89
all 10289
imp 10290 89
* 1 10287
+ 10292 17
= 2687 10293
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
imp 10291 10298
imp 10299 89
imp 10300 89
imp 10285 10301
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
imp 5642 10306
imp 5632 10307
imp 259 10308
all 10309
= 695 2612
imp 10311 89
all 10312
imp 10313 89
= 184 2612
imp 10315 89
all 10316
imp 10317 89
* 313 2687
s 10319
= 7 10320
imp 10321 89
all 10322
imp 10323 89
* 1 10320
+ 10325 5
= 2606 10326
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
imp 10324 10331
imp 10332 89
* 183 2687
s 10334
= 7 10335
imp 10336 89
all 10337
imp 10338 89
* 1 10335
+ 10340 5
= 2606 10341
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
imp 10339 10346
imp 10347 89
imp 10348 37
imp 10333 10349
imp 10318 10350
imp 10314 10351
all 10352
all 10353
all 10354
imp 10355 89
imp 10310 10356
imp 10357 89
imp 10358 89
imp 10281 10359
imp 10360 89
= 184 10320
imp 10362 89
all 10363
imp 10364 89
+ 10325 17
= 2606 10366
imp 10367 89
all 10368
imp 10369 89
imp 10370 89
imp 10365 10371
imp 10372 89
= 2523 647
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 646 10378
imp 10379 89
* 9498 142
s 10381
= 7 10382
imp 10383 89
all 10384
imp 10385 89
* 1 10382
+ 10387 5
= 394 10388
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
imp 10386 10393
imp 10394 89
= 864 9503
imp 10396 89
all 10397
imp 10398 89
* 593 5799
s 10400
= 592 10401
imp 10402 89
all 10403
imp 10404 89
* 1 10401
+ 10406 142
= 5787 10407
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
imp 10405 10412
imp 10413 89
imp 10414 4111
imp 10399 10415
all 10416
all 10417
all 10418
all 10419
all 10420
imp 10421 89
imp 10395 10422
imp 10423 89
imp 10424 89
imp 4026 10425
imp 10426 89
* 1 5536
+ 10428 394
= 549 10429
imp 10430 89
imp 10427 10431
imp 10432 89
imp 10433 89
imp 4011 10434
imp 10435 89
imp 10436 89
imp 4005 10437
imp 10438 89
imp 10439 89
imp 4002 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 10380 10463
imp 10373 10464
imp 10314 10465
all 10466
all 10467
all 10468
= 2524 9906
imp 10470 89
all 10471
imp 10472 89
imp 10469 10473
imp 10361 10474
imp 10261 10475
imp 9905 10476
imp 9859 10477
* 5511 5511
+ 10479 1
= 10480 5423
imp 10481 89
all 10482
imp 10483 89
* 6299 6299
= 5425 10485
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
imp 10484 10490
imp 10491 89
imp 5540 89
imp 1722 10493
imp 10494 89
imp 10248 10495
imp 5381 10496
all 10497
all 10498
* 6 4054
s 10500
= 184 10501
imp 10502 89
all 10503
imp 10504 89
* 1 10501
+ 10506 17
= 5286 10507
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
imp 10505 10512
imp 10513 89
imp 10514 89
imp 5636 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 5636 10520
imp 1722 10521
all 10522
* 313 5286
s 10524
= 7 10525
imp 10526 89
all 10527
imp 10528 89
* 1 10525
+ 10530 5
= 5377 10531
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
imp 10529 10536
imp 10537 89
* 183 5286
s 10539
= 7 10540
imp 10541 89
all 10542
imp 10543 89
* 1 10540
+ 10545 5
= 5377 10546
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
imp 10544 10551
imp 10552 89
imp 10553 37
imp 10538 10554
imp 9828 10555
imp 7053 10556
all 10557
all 10558
all 10559
imp 10560 89
imp 10523 10561
imp 10562 89
imp 10563 89
imp 10499 10564
imp 10565 89
= 8 4042
imp 10567 89
all 10568
imp 10569 89
imp 298 6352
imp 1722 10571
all 10572
imp 10573 89
imp 207 10574
imp 10575 89
imp 10576 89
imp 10570 10577
imp 10578 89
imp 10579 89
imp 259 10580
imp 10581 89
imp 10348 10582
imp 10318 10583
all 10584
all 10585
= 7 2612
imp 10587 89
all 10588
imp 10589 89
* 6 2687
s 10591
= 184 10592
imp 10593 89
all 10594
imp 10595 89
* 1 10592
+ 10597 17
= 2606 10598
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
imp 10596 10603
imp 10604 89
imp 10605 89
imp 10590 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 10271 10611
imp 10265 10612
imp 259 10613
all 10614
= 695 5511
imp 10616 89
all 10617
imp 10618 89
= 184 5511
imp 10620 89
all 10621
imp 10622 89
* 313 2606
s 10624
= 7 10625
imp 10626 89
all 10627
imp 10628 89
* 1 10625
+ 10630 5
= 2612 10631
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 10629 10636
imp 10637 89
* 183 2606
s 10639
= 7 10640
imp 10641 89
all 10642
imp 10643 89
* 1 10640
+ 10645 5
= 2612 10646
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
imp 10644 10651
imp 10652 89
imp 10653 37
imp 10638 10654
imp 10623 10655
imp 10619 10656
all 10657
all 10658
all 10659
imp 10660 89
imp 10615 10661
imp 10662 89
imp 10663 89
imp 10586 10664
imp 10665 89
= 184 10625
imp 10667 89
all 10668
imp 10669 89
+ 10630 17
= 2612 10671
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
imp 10670 10676
imp 10677 89
* 9634 142
s 10679
= 7 10680
imp 10681 89
all 10682
imp 10683 89
* 1 10680
+ 10685 5
= 394 10686
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
imp 10684 10691
imp 10692 89
= 864 9639
imp 10694 89
all 10695
imp 10696 89
* 593 5787
s 10698
= 592 10699
imp 10700 89
all 10701
imp 10702 89
* 1 10699
+ 10704 142
= 9503 10705
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
imp 10703 10710
imp 10711 89
imp 10712 4111
imp 10697 10713
all 10714
all 10715
all 10716
all 10717
all 10718
imp 10719 89
imp 10693 10720
imp 10721 89
imp 10722 89
imp 4026 10723
imp 10724 89
* 1 5980
+ 10726 394
= 549 10727
imp 10728 89
imp 10725 10729
imp 10730 89
imp 10731 89
imp 4011 10732
imp 10733 89
imp 10734 89
imp 4005 10735
imp 10736 89
imp 10737 89
imp 4002 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
all 10750
imp 10751 89
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 654 10761
imp 10678 10762
imp 10619 10763
all 10764
all 10765
all 10766
* 4940 5511
= 2688 10768
imp 10769 89
all 10770
imp 10771 89
imp 10767 10772
imp 10666 10773
imp 10566 10774
imp 10492 10775
imp 9959 10776
all 10777
* 5423 5423
+ 10779 1
= 10780 4940
imp 10781 89
all 10782
imp 10783 89
* 5424 5424
= 5386 10785
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
imp 10784 10790
imp 10791 89
imp 6352 89
imp 1722 10793
imp 10794 89
imp 10553 10795
imp 9828 10796
all 10797
all 10798
* 6 5286
s 10800
= 184 10801
imp 10802 89
all 10803
imp 10804 89
* 1 10801
+ 10806 17
= 5377 10807
imp 10808 89
all 10809
imp 10810 89
imp 10811 89
imp 10805 10812
imp 10813 89
imp 10814 89
imp 5540 10815
imp 10816 89
imp 10817 89
all 10818
imp 10819 89
imp 5540 10820
imp 1722 10821
all 10822
= 695 5980
imp 10824 89
all 10825
imp 10826 89
* 313 5377
s 10828
= 7 10829
imp 10830 89
all 10831
imp 10832 89
* 1 10829
+ 10834 5
= 5536 10835
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
imp 10833 10840
imp 10841 89
* 183 5377
s 10843
= 7 10844
imp 10845 89
all 10846
imp 10847 89
* 1 10844
+ 10849 5
= 5536 10850
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
imp 10848 10855
imp 10856 89
imp 10857 37
imp 10842 10858
imp 9928 10859
imp 10827 10860
all 10861
all 10862
all 10863
imp 10864 89
imp 10823 10865
imp 10866 89
imp 10867 89
imp 10799 10868
imp 10869 89
= 8 4047
imp 10871 89
all 10872
imp 10873 89
imp 298 6538
imp 1722 10875
all 10876
imp 10877 89
imp 207 10878
imp 10879 89
imp 10880 89
imp 10874 10881
imp 10882 89
imp 10883 89
imp 259 10884
imp 10885 89
imp 10653 10886
imp 541 10887
all 10888
all 10889
* 6 2606
s 10891
= 184 10892
imp 10893 89
all 10894
imp 10895 89
* 1 10892
+ 10897 17
= 2612 10898
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
imp 10896 10903
imp 10904 89
imp 10905 89
imp 1002 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
imp 10576 10911
imp 10570 10912
imp 259 10913
all 10914
= 7 5506
imp 10916 89
all 10917
imp 10918 89
+ 5512 5
= 5511 10920
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
imp 10919 10925
imp 10926 89
* 183 2612
s 10928
= 7 10929
imp 10930 89
all 10931
imp 10932 89
* 1 10929
+ 10934 5
= 5511 10935
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
imp 10933 10940
imp 10941 89
imp 10942 37
imp 10927 10943
imp 713 10944
imp 3560 10945
all 10946
all 10947
all 10948
imp 10949 89
imp 10915 10950
imp 10951 89
imp 10952 89
imp 10890 10953
imp 10954 89
s 5792
* 10956 142
s 10957
= 7 10958
imp 10959 89
all 10960
imp 10961 89
* 1 10958
+ 10963 5
= 394 10964
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 10962 10969
imp 10970 89
= 864 9714
imp 10972 89
all 10973
imp 10974 89
* 593 9503
s 10976
= 592 10977
imp 10978 89
all 10979
imp 10980 89
* 1 10977
+ 10982 142
= 9639 10983
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
imp 10981 10988
imp 10989 89
imp 10990 4111
imp 10975 10991
all 10992
all 10993
all 10994
all 10995
all 10996
imp 10997 89
imp 10971 10998
imp 10999 89
imp 11000 89
imp 4026 11001
imp 11002 89
* 1 6534
+ 11004 394
= 549 11005
imp 11006 89
imp 11003 11007
imp 11008 89
imp 11009 89
imp 4011 11010
imp 11011 89
imp 11012 89
imp 4005 11013
imp 11014 89
imp 11015 89
imp 4002 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
all 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
imp 654 11039
imp 5520 11040
imp 3560 11041
all 11042
all 11043
all 11044
* 4042 5423
= 128 11046
imp 11047 89
all 11048
imp 11049 89
imp 11045 11050
imp 10955 11051
imp 10870 11052
imp 10792 11053
imp 10056 11054
all 11055
all 11056
+ 5900 1
= 11058 10118
imp 11059 89
all 11060
imp 11061 89
+ 10123 5286
= 17 11063
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
imp 11062 11068
imp 11069 89
imp 11070 89
imp 10116 11071
imp 11072 89
imp 11073 89
imp 2758 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
* 4940 4940
+ 11083 1
= 11084 4042
imp 11085 89
all 11086
imp 11087 89
* 5385 5385
= 9832 11089
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
imp 11088 11094
imp 11095 89
imp 6538 89
imp 1722 11097
imp 11098 89
imp 10857 11099
imp 9928 11100
all 11101
all 11102
* 6 5377
s 11104
= 184 11105
imp 11106 89
all 11107
imp 11108 89
* 1 11105
+ 11110 17
= 5536 11111
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
imp 11109 11116
imp 11117 89
imp 11118 89
imp 6352 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
imp 6352 11124
imp 1722 11125
all 11126
= 695 6534
imp 11128 89
all 11129
imp 11130 89
* 313 5536
s 11132
= 7 11133
imp 11134 89
all 11135
imp 11136 89
* 1 11133
+ 11138 5
= 5980 11139
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
imp 11137 11144
imp 11145 89
* 183 5536
s 11147
= 7 11148
imp 11149 89
all 11150
imp 11151 89
* 1 11148
+ 11153 5
= 5980 11154
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
imp 11152 11159
imp 11160 89
imp 11161 37
imp 11146 11162
imp 10025 11163
imp 11131 11164
all 11165
all 11166
all 11167
imp 11168 89
imp 11127 11169
imp 11170 89
imp 11171 89
imp 11103 11172
imp 11173 89
= 5511 551
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
imp 548 11179
imp 11180 89
= 8 4054
imp 11182 89
all 11183
imp 11184 89
imp 298 6701
imp 1722 11186
all 11187
imp 11188 89
imp 207 11189
imp 11190 89
imp 11191 89
imp 11185 11192
imp 11193 89
imp 11194 89
imp 259 11195
imp 11196 89
imp 11181 11197
imp 541 11198
all 11199
all 11200
= 5511 3964
imp 11202 89
all 11203
imp 11204 89
imp 11205 89
imp 3962 11206
imp 11207 89
imp 11208 89
imp 1002 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 10880 11214
imp 10874 11215
imp 259 11216
all 11217
= 5423 3351
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
imp 3349 11223
imp 11224 89
= 5423 722
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 719 11230
imp 11231 89
imp 11232 37
imp 11225 11233
imp 713 11234
imp 3560 11235
all 11236
all 11237
all 11238
imp 11239 89
imp 11218 11240
imp 11241 89
imp 11242 89
imp 11201 11243
imp 11244 89
= 5423 3991
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
imp 3990 11250
imp 11251 89
s 5799
* 11253 142
s 11254
= 7 11255
imp 11256 89
all 11257
imp 11258 89
* 1 11255
+ 11260 5
= 394 11261
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
imp 11259 11266
imp 11267 89
v n44
= 864 11269
imp 11270 89
all 11271
imp 11272 89
* 593 9639
s 11274
= 592 11275
imp 11276 89
all 11277
imp 11278 89
* 1 11275
+ 11280 142
= 9714 11281
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
imp 11279 11286
imp 11287 89
imp 11288 4111
imp 11273 11289
all 11290
all 11291
all 11292
all 11293
all 11294
imp 11295 89
imp 11268 11296
imp 11297 89
imp 11298 89
imp 4026 11299
imp 11300 89
* 1 5905
+ 11302 394
= 549 11303
imp 11304 89
imp 11301 11305
imp 11306 89
imp 11307 89
imp 4011 11308
imp 11309 89
imp 11310 89
imp 4005 11311
imp 11312 89
imp 11313 89
imp 4002 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 654 11337
imp 11252 11338
imp 3560 11339
all 11340
all 11341
all 11342
* 4047 4940
= 128 11344
imp 11345 89
all 11346
imp 11347 89
imp 11343 11348
imp 11245 11349
imp 11174 11350
imp 11096 11351
imp 11082 11352
all 11353
all 11354
all 11355
= 184 6835
imp 11357 89
all 11358
imp 11359 89
imp 11360 3226
all 11361
all 11362
+ 5415 1
* 7694 5
s 11365
= 11364 11366
imp 11367 89
all 11368
imp 11369 89
* 1 11366
+ 11371 5377
= 17 11372
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
imp 11370 11377
imp 11378 89
imp 11379 89
imp 11363 11380
imp 11381 89
imp 11382 89
imp 2758 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
all 11389
imp 11390 89
* 4042 4042
+ 11392 1
= 11393 4047
imp 11394 89
all 11395
imp 11396 89
* 5883 5883
= 9932 11398
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 11397 11403
imp 11404 89
imp 6701 89
imp 1722 11406
imp 11407 89
imp 11161 11408
imp 10025 11409
all 11410
all 11411
* 6 5536
s 11413
= 184 11414
imp 11415 89
all 11416
imp 11417 89
* 1 11414
+ 11419 17
= 5980 11420
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
imp 11418 11425
imp 11426 89
imp 11427 89
imp 6538 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
imp 6538 11433
imp 1722 11434
all 11435
= 695 5905
imp 11437 89
all 11438
imp 11439 89
* 313 5980
s 11441
= 7 11442
imp 11443 89
all 11444
imp 11445 89
* 1 11442
+ 11447 5
= 6534 11448
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
imp 11446 11453
imp 11454 89
* 183 5980
s 11456
= 7 11457
imp 11458 89
all 11459
imp 11460 89
* 1 11457
+ 11462 5
= 6534 11463
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
imp 11461 11468
imp 11469 89
imp 11470 37
imp 11455 11471
imp 10113 11472
imp 11440 11473
all 11474
all 11475
all 11476
imp 11477 89
imp 11436 11478
imp 11479 89
imp 11480 89
imp 11412 11481
imp 11482 89
= 8 5286
imp 11484 89
all 11485
imp 11486 89
imp 298 6839
imp 1722 11488
all 11489
imp 11490 89
imp 207 11491
imp 11492 89
imp 11493 89
imp 11487 11494
imp 11495 89
imp 11496 89
imp 259 11497
imp 11498 89
imp 558 11499
imp 541 11500
all 11501
all 11502
imp 11191 3977
imp 11185 11504
imp 259 11505
all 11506
imp 11507 3568
imp 11508 89
imp 11509 89
imp 11503 11510
imp 11511 89
s 5787
* 11513 142
s 11514
= 7 11515
imp 11516 89
all 11517
imp 11518 89
* 1 11515
+ 11520 5
= 394 11521
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
imp 11519 11526
imp 11527 89
v n45
= 864 11529
imp 11530 89
all 11531
imp 11532 89
* 593 9714
s 11534
= 592 11535
imp 11536 89
all 11537
imp 11538 89
* 1 11535
+ 11540 142
= 11269 11541
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
imp 11539 11546
imp 11547 89
imp 11548 4111
imp 11533 11549
all 11550
all 11551
all 11552
all 11553
all 11554
imp 11555 89
imp 11528 11556
imp 11557 89
imp 11558 89
imp 4026 11559
imp 11560 89
* 1 6835
+ 11562 394
= 549 11563
imp 11564 89
imp 11561 11565
imp 11566 89
imp 11567 89
imp 4011 11568
imp 11569 89
imp 11570 89
imp 4005 11571
imp 11572 89
imp 11573 89
imp 4002 11574
imp 11575 89
imp 11576 89
all 11577
imp 11578 89
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
all 11586
imp 11587 89
imp 11588 89
all 11589
imp 11590 89
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 654 11597
imp 3998 11598
imp 3560 11599
all 11600
all 11601
all 11602
* 4054 4042
= 128 11604
imp 11605 89
all 11606
imp 11607 89
imp 11603 11608
imp 11512 11609
imp 11483 11610
imp 11405 11611
imp 11391 11612
all 11613
all 11614
all 11615
all 11616
= 184 5770
imp 11618 89
all 11619
imp 11620 89
imp 11621 3226
all 11622
all 11623
+ 7429 1
* 7801 5
s 11626
= 11625 11627
imp 11628 89
all 11629
imp 11630 89
* 1 11627
+ 11632 5536
= 17 11633
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
imp 11631 11638
imp 11639 89
imp 11640 89
imp 11624 11641
imp 11642 89
imp 11643 89
imp 2758 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
= 3906 4054
imp 11653 89
all 11654
imp 11655 89
= 10029 3911
imp 11657 89
all 11658
imp 11659 89
imp 11660 89
imp 11656 11661
imp 11662 89
imp 6839 89
imp 1722 11664
imp 11665 89
imp 11470 11666
imp 10113 11667
all 11668
all 11669
* 6 5980
s 11671
= 184 11672
imp 11673 89
all 11674
imp 11675 89
* 1 11672
+ 11677 17
= 6534 11678
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
imp 11676 11683
imp 11684 89
imp 11685 89
imp 6701 11686
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
imp 6701 11691
imp 1722 11692
all 11693
= 695 6835
imp 11695 89
all 11696
imp 11697 89
* 313 6534
s 11699
= 7 11700
imp 11701 89
all 11702
imp 11703 89
* 1 11700
+ 11705 5
= 5905 11706
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
imp 11704 11711
imp 11712 89
* 183 6534
s 11714
= 7 11715
imp 11716 89
all 11717
imp 11718 89
* 1 11715
+ 11720 5
= 5905 11721
imp 11722 89
all 11723
imp 11724 89
imp 11725 89
imp 11719 11726
imp 11727 89
imp 11728 37
imp 11713 11729
imp 11360 11730
imp 11698 11731
all 11732
all 11733
all 11734
imp 11735 89
imp 11694 11736
imp 11737 89
imp 11738 89
imp 11670 11739
imp 11740 89
= 8 5377
imp 11742 89
all 11743
imp 11744 89
imp 298 6958
imp 1722 11746
all 11747
imp 11748 89
imp 207 11749
imp 11750 89
imp 11751 89
imp 11745 11752
imp 11753 89
imp 11754 89
imp 259 11755
imp 11756 89
imp 558 11757
imp 541 11758
all 11759
all 11760
imp 11493 3977
imp 11487 11762
imp 259 11763
all 11764
imp 11765 3568
imp 11766 89
imp 11767 89
imp 11761 11768
imp 11769 89
s 9503
* 11771 142
s 11772
= 7 11773
imp 11774 89
all 11775
imp 11776 89
* 1 11773
+ 11778 5
= 394 11779
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
imp 11777 11784
imp 11785 89
v n46
= 864 11787
imp 11788 89
all 11789
imp 11790 89
* 593 11269
s 11792
= 592 11793
imp 11794 89
all 11795
imp 11796 89
* 1 11793
+ 11798 142
= 11529 11799
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
imp 11797 11804
imp 11805 89
imp 11806 4111
imp 11791 11807
all 11808
all 11809
all 11810
all 11811
all 11812
imp 11813 89
imp 11786 11814
imp 11815 89
imp 11816 89
imp 4026 11817
imp 11818 89
imp 11819 4128
imp 11820 89
imp 11821 89
imp 4011 11822
imp 11823 89
imp 11824 89
imp 4005 11825
imp 11826 89
imp 11827 89
imp 4002 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
imp 654 11851
imp 3998 11852
imp 3560 11853
all 11854
all 11855
all 11856
* 5286 542
= 128 11858
imp 11859 89
all 11860
imp 11861 89
imp 11857 11862
imp 11770 11863
imp 11741 11864
imp 11663 11865
imp 11652 11866
all 11867
all 11868
all 11869
all 11870
all 11871
= 184 7054
imp 11873 89
all 11874
imp 11875 89
imp 11876 3226
all 11877
all 11878
+ 7567 1
* 7882 5
s 11881
= 11880 11882
imp 11883 89
all 11884
imp 11885 89
* 1 11882
+ 11887 5980
= 17 11888
imp 11889 89
all 11890
imp 11891 89
imp 11892 89
imp 11886 11893
imp 11894 89
imp 11895 89
imp 11879 11896
imp 11897 89
imp 11898 89
imp 2758 11899
imp 11900 89
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
all 11905
imp 11906 89
imp 6958 89
imp 1722 11908
imp 11909 89
imp 11728 11910
imp 11360 11911
all 11912
all 11913
* 6 6534
s 11915
= 184 11916
imp 11917 89
all 11918
imp 11919 89
* 1 11916
+ 11921 17
= 5905 11922
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
imp 11920 11927
imp 11928 89
imp 11929 89
imp 6839 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 6839 11935
imp 1722 11936
all 11937
= 695 5770
imp 11939 89
all 11940
imp 11941 89
* 313 5905
s 11943
= 7 11944
imp 11945 89
all 11946
imp 11947 89
* 1 11944
+ 11949 5
= 6835 11950
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
imp 11948 11955
imp 11956 89
* 183 5905
s 11958
= 7 11959
imp 11960 89
all 11961
imp 11962 89
* 1 11959
+ 11964 5
= 6835 11965
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
imp 11963 11970
imp 11971 89
imp 11972 37
imp 11957 11973
imp 11621 11974
imp 11942 11975
all 11976
all 11977
all 11978
imp 11979 89
imp 11938 11980
imp 11981 89
imp 11982 89
imp 11914 11983
imp 11984 89
imp 298 7058
imp 1722 11986
all 11987
imp 11988 89
imp 207 11989
imp 11990 89
imp 11991 89
imp 3922 11992
imp 11993 89
imp 11994 89
imp 259 11995
imp 11996 89
imp 558 11997
imp 541 11998
all 11999
all 12000
imp 11751 3977
imp 3946 12002
imp 259 12003
all 12004
imp 12005 3568
imp 12006 89
imp 12007 89
imp 12001 12008
imp 12009 89
s 9639
* 12011 142
s 12012
= 7 12013
imp 12014 89
all 12015
imp 12016 89
* 1 12013
+ 12018 5
= 394 12019
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
imp 12017 12024
imp 12025 89
v n47
= 864 12027
imp 12028 89
all 12029
imp 12030 89
* 593 11529
s 12032
= 592 12033
imp 12034 89
all 12035
imp 12036 89
* 1 12033
+ 12038 142
= 11787 12039
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
imp 12037 12044
imp 12045 89
imp 12046 4111
imp 12031 12047
all 12048
all 12049
all 12050
all 12051
all 12052
imp 12053 89
imp 12026 12054
imp 12055 89
imp 12056 89
imp 4026 12057
imp 12058 89
imp 12059 4128
imp 12060 89
imp 12061 89
imp 4011 12062
imp 12063 89
imp 12064 89
imp 4005 12065
imp 12066 89
imp 12067 89
imp 4002 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
all 12089
imp 12090 89
imp 654 12091
imp 3998 12092
imp 3560 12093
all 12094
all 12095
all 12096
* 5377 542
= 128 12098
imp 12099 89
all 12100
imp 12101 89
imp 12097 12102
imp 12010 12103
imp 11985 12104
imp 3918 12105
imp 11907 12106
all 12107
all 12108
all 12109
all 12110
all 12111
all 12112
= 184 7136
imp 12114 89
all 12115
imp 12116 89
imp 12117 3226
all 12118
all 12119
+ 7694 1
* 5771 5
s 12122
= 12121 12123
imp 12124 89
all 12125
imp 12126 89
* 1 12123
+ 12128 6534
= 17 12129
imp 12130 89
all 12131
imp 12132 89
imp 12133 89
imp 12127 12134
imp 12135 89
imp 12136 89
imp 12120 12137
imp 12138 89
imp 12139 89
imp 2758 12140
imp 12141 89
imp 12142 89
all 12143
imp 12144 89
imp 12145 89
all 12146
imp 12147 89
imp 11972 4848
imp 11621 12149
all 12150
all 12151
* 6 5905
s 12153
= 184 12154
imp 12155 89
all 12156
imp 12157 89
* 1 12154
+ 12159 17
= 6835 12160
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
imp 12158 12165
imp 12166 89
imp 12167 89
imp 6958 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
imp 3585 12173
imp 1722 12174
all 12175
= 695 7054
imp 12177 89
all 12178
imp 12179 89
* 313 6835
s 12181
= 7 12182
imp 12183 89
all 12184
imp 12185 89
* 1 12182
+ 12187 5
= 5770 12188
imp 12189 89
all 12190
imp 12191 89
imp 12192 89
imp 12186 12193
imp 12194 89
* 183 6835
s 12196
= 7 12197
imp 12198 89
all 12199
imp 12200 89
* 1 12197
+ 12202 5
= 5770 12203
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
imp 12201 12208
imp 12209 89
imp 12210 37
imp 12195 12211
imp 11876 12212
imp 12180 12213
all 12214
all 12215
all 12216
imp 12217 89
imp 12176 12218
imp 12219 89
imp 12220 89
imp 12152 12221
imp 12222 89
s 9714
* 12224 142
s 12225
= 7 12226
imp 12227 89
all 12228
imp 12229 89
* 1 12226
+ 12231 5
= 394 12232
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
imp 12230 12237
imp 12238 89
v n48
= 864 12240
imp 12241 89
all 12242
imp 12243 89
* 593 11787
s 12245
= 592 12246
imp 12247 89
all 12248
imp 12249 89
* 1 12246
+ 12251 142
= 12027 12252
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
imp 12250 12257
imp 12258 89
imp 12259 4111
imp 12244 12260
all 12261
all 12262
all 12263
all 12264
all 12265
imp 12266 89
imp 12239 12267
imp 12268 89
imp 12269 89
imp 4026 12270
imp 12271 89
imp 12272 4128
imp 12273 89
imp 12274 89
imp 4011 12275
imp 12276 89
imp 12277 89
imp 4005 12278
imp 12279 89
imp 12280 89
imp 4002 12281
imp 12282 89
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
all 12302
imp 12303 89
imp 654 12304
imp 3998 12305
imp 3560 12306
all 12307
all 12308
all 12309
* 5536 542
= 128 12311
imp 12312 89
all 12313
imp 12314 89
imp 12310 12315
imp 3986 12316
imp 12223 12317
imp 3918 12318
imp 12148 12319
all 12320
all 12321
all 12322
all 12323
all 12324
all 12325
all 12326
= 184 5792
imp 12328 89
all 12329
imp 12330 89
imp 12331 3226
all 12332
all 12333
* 9498 5
s 12335
= 3876 12336
imp 12337 89
all 12338
imp 12339 89
* 1 12336
+ 12341 894
= 17 12342
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
imp 12340 12347
imp 12348 89
imp 12349 89
imp 12334 12350
imp 12351 89
imp 12352 89
imp 2758 12353
imp 12354 89
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
imp 12210 4848
imp 11876 12362
all 12363
all 12364
* 6 6835
s 12366
= 184 12367
imp 12368 89
all 12369
imp 12370 89
* 1 12367
+ 12372 17
= 5770 12373
imp 12374 89
all 12375
imp 12376 89
imp 12377 89
imp 12371 12378
imp 12379 89
imp 12380 89
imp 7058 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
imp 3585 12386
imp 1722 12387
all 12388
= 695 7136
imp 12390 89
all 12391
imp 12392 89
* 313 5770
s 12394
= 7 12395
imp 12396 89
all 12397
imp 12398 89
* 1 12395
+ 12400 5
= 7054 12401
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
imp 12399 12406
imp 12407 89
* 183 5770
s 12409
= 7 12410
imp 12411 89
all 12412
imp 12413 89
* 1 12410
+ 12415 5
= 7054 12416
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
imp 12414 12421
imp 12422 89
imp 12423 37
imp 12408 12424
imp 12117 12425
imp 12393 12426
all 12427
all 12428
all 12429
imp 12430 89
imp 12389 12431
imp 12432 89
imp 12433 89
imp 12365 12434
imp 12435 89
s 11269
* 12437 142
s 12438
= 7 12439
imp 12440 89
all 12441
imp 12442 89
* 1 12439
+ 12444 5
= 394 12445
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
imp 12443 12450
imp 12451 89
v n49
= 864 12453
imp 12454 89
all 12455
imp 12456 89
* 593 12027
s 12458
= 592 12459
imp 12460 89
all 12461
imp 12462 89
* 1 12459
+ 12464 142
= 12240 12465
imp 12466 89
all 12467
imp 12468 89
imp 12469 89
imp 12463 12470
imp 12471 89
imp 12472 4111
imp 12457 12473
all 12474
all 12475
all 12476
all 12477
all 12478
imp 12479 89
imp 12452 12480
imp 12481 89
imp 12482 89
imp 4026 12483
imp 12484 89
imp 12485 4128
imp 12486 89
imp 12487 89
imp 4011 12488
imp 12489 89
imp 12490 89
imp 4005 12491
imp 12492 89
imp 12493 89
imp 4002 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
all 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 654 12517
imp 3998 12518
imp 3560 12519
all 12520
all 12521
all 12522
imp 12523 5110
imp 3986 12524
imp 12436 12525
imp 3918 12526
imp 12361 12527
all 12528
all 12529
all 12530
all 12531
all 12532
all 12533
all 12534
all 12535
imp 12423 4848
imp 3799 12537
all 12538
all 12539
* 6 5770
s 12541
= 184 12542
imp 12543 89
all 12544
imp 12545 89
* 1 12542
+ 12547 17
= 7054 12548
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
imp 12546 12553
imp 12554 89
imp 12555 89
imp 5033 12556
imp 12557 89
imp 12558 89
all 12559
imp 12560 89
imp 3585 12561
imp 1722 12562
all 12563
* 313 7054
s 12565
= 7 12566
imp 12567 89
all 12568
imp 12569 89
* 1 12566
+ 12571 5
= 7136 12572
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
imp 12570 12577
imp 12578 89
* 183 7054
s 12580
= 7 12581
imp 12582 89
all 12583
imp 12584 89
* 1 12581
+ 12586 5
= 7136 12587
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
imp 12585 12592
imp 12593 89
imp 12594 37
imp 12579 12595
imp 5065 12596
imp 5061 12597
all 12598
all 12599
all 12600
imp 12601 89
imp 12564 12602
imp 12603 89
imp 12604 89
imp 12540 12605
imp 12606 89
* 593 12240
s 12608
= 592 12609
imp 12610 89
all 12611
imp 12612 89
* 1 12609
+ 12614 142
= 12453 12615
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
imp 12613 12620
imp 12621 89
imp 12622 4111
imp 4046 12623
all 12624
all 12625
all 12626
all 12627
all 12628
imp 12629 89
imp 4041 12630
imp 12631 89
imp 12632 89
imp 4026 12633
imp 12634 89
imp 12635 4128
imp 12636 89
imp 12637 89
imp 4011 12638
imp 12639 89
imp 12640 89
imp 4005 12641
imp 12642 89
imp 12643 89
imp 4002 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
imp 654 12667
imp 3998 12668
imp 3560 12669
all 12670
all 12671
all 12672
imp 12673 5110
imp 3986 12674
imp 12607 12675
imp 3918 12676
imp 3904 12677
all 12678
all 12679
all 12680
all 12681
all 12682
all 12683
all 12684
all 12685
all 12686
= 7136 4903
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
imp 4901 12692
imp 12693 89
imp 12694 4848
imp 3799 12695
all 12696
all 12697
= 7136 5041
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
imp 5039 12703
imp 12704 89
imp 12705 89
imp 5033 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
imp 3585 12711
imp 1722 12712
all 12713
= 5792 5070
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
imp 5069 12719
imp 12720 89
= 5792 5085
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
imp 5083 12726
imp 12727 89
imp 12728 37
imp 12721 12729
imp 5065 12730
imp 5061 12731
all 12732
all 12733
all 12734
imp 12735 89
imp 12714 12736
imp 12737 89
imp 12738 89
imp 12698 12739
imp 12740 89
v n50
= 12742 4056
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
imp 4053 12747
imp 12748 89
imp 12749 4111
imp 4046 12750
all 12751
all 12752
all 12753
all 12754
all 12755
imp 12756 89
imp 4041 12757
imp 12758 89
imp 12759 89
imp 4026 12760
imp 12761 89
imp 12762 4128
imp 12763 89
imp 12764 89
imp 4011 12765
imp 12766 89
imp 12767 89
imp 4005 12768
imp 12769 89
imp 12770 89
imp 4002 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
imp 654 12794
imp 3998 12795
imp 3560 12796
all 12797
all 12798
all 12799
imp 12800 5110
imp 3986 12801
imp 12741 12802
imp 3918 12803
imp 3904 12804
all 12805
all 12806
all 12807
all 12808
all 12809
all 12810
all 12811
all 12812
all 12813
all 12814
spec 5126 5423 6058
spec 12815 5511 12816
spec 12687 4940 12817
spec 12536 2612 12818
spec 12327 4042 12819
spec 12113 2606 12820
spec 11872 2687 12821
spec 11617 2069 12822
spec 11356 2063 12823
spec 11057 2377 12824
spec 10778 877 12825
spec 10478 870 12826
mp 5414 12827 6058
mp 5469 12828 6058
mp 5376 12829 6058
mp 5742 12830 6058
mp 5863 12831 6058
mp 9824 10187 12832
mp 6089 9819 12833
intro 12834
intro 12835
intro 12836
intro 12837
intro 12838
intro 12839
intro 12840
intro 12841
intro 12842
intro 12843
gen 12844
gen 12845
gen 12846
gen 12847
gen 12848
gen 12849
gen 12850
gen 12851
gen 12852
gen 12853
gen 12854
gen 12855
gen 12856
gen 12857
gen 12858
gen 12859
gen 12860
gen 12861
gen 12862
gen 12863
gen 12864
gen 12865
gen 12866
gen 12867
gen 12868
gen 12869
mp 6051 6068 12870
intro 12871
+ 549 1
= 12873 549
imp 12874 89
all 12875
imp 12876 89
+ 720 1
= 12878 720
imp 12879 89
all 12880
imp 12881 89
= 7 1628
imp 12883 89
all 12884
imp 12885 89
+ 1633 5
= 142 12887
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
imp 12886 12892
imp 12893 89
= 143 549
imp 12894 12895
imp 1517 12896
imp 12882 12897
+ 865 1
= 12899 865
imp 12900 89
all 12901
imp 12902 89
* 1726 549
s 12904
= 184 12905
imp 12906 89
all 12907
imp 12908 89
* 1 12905
+ 12910 17
= 720 12911
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
imp 12909 12916
imp 12917 89
* 1726 142
s 12919
= 7 12920
imp 12921 89
all 12922
imp 12923 89
* 1 12920
+ 12925 5
= 394 12926
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 12924 12931
imp 12932 89
imp 12933 3943
imp 12918 12934
imp 12903 12935
all 12936
= 128 887
imp 12938 89
all 12939
imp 12940 89
= 7 414
imp 12942 89
all 12943
imp 12944 89
+ 5220 5
= 542 12946
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
imp 12945 12951
imp 12952 89
imp 12953 216
imp 1974 12954
imp 12941 12955
all 12956
all 12957
= 184 1976
imp 12959 89
all 12960
imp 12961 89
+ 1981 17
= 865 12963
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
imp 12962 12968
imp 12969 89
= 8 183
imp 5243 12971
imp 12970 12972
imp 1959 12973
all 12974
all 12975
imp 12958 12976
all 12977
= 2 865
imp 12979 89
all 12980
imp 12981 89
= 184 805
imp 12983 89
all 12984
imp 12985 89
+ 810 17
= 720 12987
imp 12988 89
all 12989
imp 12990 89
imp 12991 89
imp 12986 12992
imp 12993 89
= 7 4013
imp 12995 89
all 12996
imp 12997 89
+ 4018 5
= 394 12999
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
imp 12998 13004
imp 13005 89
imp 13006 231
imp 12994 13007
imp 12982 13008
all 13009
all 13010
ind 12958
= 18 1
+ 0 5
= 13014 1
+ 0 0
add0 0
law 13017
= 13014 2
= 184 820
imp 13020 89
all 13021
imp 13022 89
+ 825 17
= 542 13024
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
imp 13023 13029
imp 13030 89
= 7 820
imp 13032 89
all 13033
imp 13034 89
+ 825 5
= 542 13036
imp 13037 89
all 13038
imp 13039 89
imp 13040 89
imp 13035 13041
imp 13042 89
imp 13043 119
imp 13031 13044
= 184 1488
imp 13046 89
all 13047
imp 13048 89
+ 1493 17
= 549 13050
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
imp 13049 13055
imp 13056 89
= 7 1488
imp 13058 89
all 13059
imp 13060 89
+ 1493 5
= 549 13062
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
imp 13061 13067
imp 13068 89
imp 13069 119
imp 13057 13070
all 13071
imp 3358 119
imp 3998 13073
all 13074
all 13075
= 865 492
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
imp 490 13081
imp 13082 89
= 865 647
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
imp 646 13088
imp 13089 89
imp 13090 119
imp 13083 13091
all 13092
all 13093
all 13094
spec 660 142 6058
spec 13095 127 13096
spec 13076 0 13097
spec 13072 1 13098
spec 13045 0 13099
mp 13006 13100 6058
mp 4026 13101 6058
refl 2
law 13103
subst 13019 1 0 13102 13104
subst 13015 13016 0 13018 13105
= 18 13
= 695 2169
imp 13108 89
all 13109
imp 13110 89
+ 2174 127
= 865 13112
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
imp 13111 13117
imp 13118 89
= 7 2169
imp 13120 89
all 13121
imp 13122 89
+ 2174 5
= 865 13124
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
imp 13123 13129
imp 13130 89
imp 13131 1010
imp 13119 13132
= 184 4614
imp 13134 89
all 13135
imp 13136 89
+ 4619 17
= 887 13138
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
imp 13137 13143
imp 13144 89
= 7 4614
imp 13146 89
all 13147
imp 13148 89
+ 4619 5
= 887 13150
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
imp 13149 13155
imp 13156 89
imp 13157 119
imp 13145 13158
all 13159
= 7 9132
imp 13161 89
all 13162
imp 13163 89
+ 9137 5
= 894 13165
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
imp 13164 13170
imp 13171 89
imp 13172 119
imp 9145 13173
all 13174
all 13175
= 870 492
imp 13177 89
all 13178
imp 13179 89
imp 13180 89
imp 490 13181
imp 13182 89
= 870 647
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
imp 646 13188
imp 13189 89
imp 13190 119
imp 13183 13191
all 13192
all 13193
all 13194
spec 660 549 6058
spec 13195 542 13196
spec 13176 0 13197
spec 13160 5 13198
spec 13133 0 13199
mp 12994 13200 6058
mp 818 13201 6058
refl 8
law 13203
subst 13107 5 0 13202 13204
subst 13013 2 0 13106 13205
intro 13206
intro 13207
intro 13208
gen 13209
gen 13210
mp 13011 13012 13211
* 591 865
s 13213
= 7 13214
imp 13215 89
all 13216
imp 13217 89
* 1 13214
+ 13219 5
= 887 13220
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
imp 13218 13225
imp 13226 89
imp 13227 89
all 13228
imp 2587 89
all 13230
imp 13231 89
= 870 348
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
imp 337 13237
imp 13238 89
imp 13239 89
all 13240
imp 13241 89
all 13242
spec 365 720 6058
spec 13243 549 13244
spec 13232 17 13245
= 18 313
= 7 4065
imp 13248 89
all 13249
imp 13250 89
+ 4070 5
= 720 13252
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
imp 13251 13257
imp 13258 89
imp 13259 89
all 13260
imp 2990 89
all 13262
imp 13263 89
= 887 348
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
imp 337 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
all 13274
spec 365 542 6058
spec 13275 394 13276
spec 13264 127 13277
= 1249 591
= 2235 5
imp 13280 89
all 13281
imp 13282 89
imp 13283 1723
imp 13284 89
= 59 1780
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
imp 13285 13290
imp 13291 89
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
= 2144 1
+ 6 17
+ 183 127
= 13299 1
+ 183 5
= 13301 1
s 18
= 13303 208
= 1735 870
imp 13305 89
all 13306
imp 13307 89
= 1911 877
imp 13309 89
all 13310
imp 13311 89
* 1780 894
s 13313
= 695 13314
imp 13315 89
all 13316
imp 13317 89
* 1 13314
+ 13319 127
= 870 13320
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
imp 13318 13325
imp 13326 89
* 1780 720
s 13328
= 7 13329
imp 13330 89
all 13331
imp 13332 89
* 1 13329
+ 13334 5
= 865 13335
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
imp 13333 13340
imp 13341 89
= 25 394
imp 13342 13343
imp 13327 13344
imp 13312 13345
= 12873 2063
imp 13347 89
all 13348
imp 13349 89
* 1940 870
s 13351
= 184 13352
imp 13353 89
all 13354
imp 13355 89
* 1 13352
+ 13357 17
= 877 13358
imp 13359 89
all 13360
imp 13361 89
imp 13362 89
imp 13356 13363
imp 13364 89
* 1940 865
s 13366
= 7 13367
imp 13368 89
all 13369
imp 13370 89
* 1 13367
+ 13372 5
= 887 13373
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
imp 13371 13378
imp 13379 89
= 8 542
imp 13380 13381
imp 13365 13382
imp 13350 13383
all 13384
spec 13385 5 6058
spec 13346 1 13386
= 864 870
imp 13388 89
all 13389
imp 13390 89
= 1735 593
imp 13392 89
all 13393
imp 13394 89
= 1911 1780
imp 13396 89
all 13397
imp 13398 89
= 3230 5
imp 13400 89
all 13401
imp 13402 89
imp 13403 1915
imp 13399 13404
= 12873 17
imp 13406 89
all 13407
imp 13408 89
= 12873 5
imp 13410 89
all 13411
imp 13412 89
imp 123 13413
imp 13409 13414
all 13415
spec 140 142 6058
spec 13416 591 13417
spec 13405 894 13418
spec 117 142 6058
mp 13395 13419 13420
mp 13391 13421 6058
mp 13308 13387 13422
mp 3757 13423 6058
mp 13259 13424 6058
refl 9
law 13426
subst 13304 8 142 13425 13427
+ 51 13
= 1 13303
= 13303 1
+ 13 51
+ 5 17
+ 13433 51
= 13434 1
+ 51 5
+ 1 13436
+ 5 246
+ 51 8
= 13438 13439
spec 34 1 6058
spec 33 51 13441
spec 13440 5 13442
+ 5 51
+ 1 13444
+ 17 51
+ 5 13446
= 13447 8
= 25 42
spec 15 5 6058
spec 13449 51 13450
refl 13445
law 13452
subst 13448 13444 13436 13451 13453
+ 13433 1
= 13455 31
spec 23 1 6058
spec 22 5 13457
spec 13456 51 13458
subst 13435 13445 13437 13454 13459
subst 13435 13437 13429 13443 13460
s 13
= 1 13434
+ 13 0
s 13464
+ 13433 0
s 13466
= 13467 208
add0 13
law 13469
refl 13465
law 13471
subst 13468 13464 13 13470 13472
addS 13 0
law 13474
subst 13435 13465 13462 13473 13475
refl 13432
law 13477
subst 13463 13432 13462 13476 13478
spec 13449 1 13450
subst 13304 8 13 13480 13427
subst 13431 13462 13432 13479 13481
subst 13431 13432 13429 13461 13482
subst 13430 9 13429 13483 13427
+ 13436 1
+ 51 17
+ 13486 5
= 13487 1
+ 51 18
= 13489 246
refl 13439
law 13491
subst 13490 8 13 13480 13492
+ 13486 1
+ 51 25
= 13494 13495
= 13485 13439
all 13497
spec 23 51 6058
spec 13498 5 13499
spec 13496 1 13500
subst 13488 13439 13429 13493 13501
= 13301 13
= 183 1
= 1 13446
= 13446 1
+ 5 0
s 13507
+ 17 0
s 13509
= 13510 208
add0 5
law 13512
refl 13508
law 13514
subst 13511 13507 5 13513 13515
addS 5 0
law 13517
subst 13506 13508 6 13516 13518
refl 13444
law 13520
subst 13505 13444 6 13519 13521
subst 13504 13444 13436 13451 13522
refl 7
law 13524
subst 13503 6 13436 13523 13525
subst 13302 13485 13429 13502 13526
subst 13302 13429 9 13484 13527
subst 13302 9 591 13428 13528
= 13299 184
= 17 208
imp 13295 13531
imp 13296 1010
imp 13533 89
imp 13532 13534
* 904 549
s 13536
= 695 13537
imp 13538 89
all 13539
imp 13540 89
* 1 13537
+ 13542 127
= 720 13543
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
imp 13541 13548
imp 13549 89
= 3230 877
imp 13551 89
all 13552
imp 13553 89
= 184 13329
imp 13555 89
all 13556
imp 13557 89
+ 13334 17
= 865 13559
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
imp 13558 13564
imp 13565 89
* 1781 720
s 13567
= 7 13568
imp 13569 89
all 13570
imp 13571 89
* 1 13568
+ 13573 5
= 865 13574
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
imp 13572 13579
imp 13580 89
= 2070 5
imp 13582 89
all 13583
imp 13584 89
imp 13585 1723
imp 13586 89
= 59 1940
imp 13588 89
all 13589
imp 13590 89
imp 13591 89
imp 13587 13592
imp 13593 89
imp 13594 89
all 13595
imp 13596 89
imp 13597 1456
imp 13597 89
imp 13599 1459
imp 13600 89
imp 13598 13601
imp 13602 89
imp 13581 13603
imp 13566 13604
imp 13554 13605
= 2183 2063
imp 13607 89
all 13608
imp 13609 89
= 184 13367
imp 13611 89
all 13612
imp 13613 89
+ 13372 17
= 887 13615
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
imp 13614 13620
imp 13621 89
* 3283 865
s 13623
= 7 13624
imp 13625 89
all 13626
imp 13627 89
* 1 13624
+ 13629 5
= 887 13630
imp 13631 89
all 13632
imp 13633 89
imp 13634 89
imp 13628 13635
imp 13636 89
= 2378 5
imp 13638 89
all 13639
imp 13640 89
imp 13641 1723
imp 13642 89
= 59 1502
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
imp 13643 13648
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
imp 13653 1456
imp 13653 89
imp 13655 1459
imp 13656 89
imp 13654 13657
imp 13658 89
imp 13637 13659
imp 13622 13660
imp 13610 13661
all 13662
= 695 2069
imp 13664 89
all 13665
imp 13666 89
= 6079 5
imp 13668 89
all 13669
imp 13670 89
imp 13671 1723
imp 13672 89
imp 13673 1922
imp 13674 89
imp 13675 89
all 13676
imp 13677 89
imp 13678 1456
imp 13678 89
imp 13680 1459
imp 13681 89
imp 13679 13682
imp 13683 89
imp 9160 13684
imp 9145 13685
imp 13667 13686
all 13687
all 13688
spec 13689 142 6058
spec 13663 1 13690
spec 13606 17 13691
mp 13391 13692 6058
mp 13259 13693 6058
mp 13550 13694 6058
mp 13533 6058 6058
intro 13696
intro 13697
mp 13535 13695 13698
intro 13699
dne 13700
mp 13296 13701 6058
refl 13298
law 13703
subst 13530 17 1 13702 13704
subst 13300 7 591 13529 13705
+ 1 127
= 2144 13707
= 591 0
imp 13709 89
= 7 2063
imp 13711 89
all 13712
imp 13713 89
imp 13289 13714
imp 1722 13715
all 13716
imp 13717 89
imp 13710 13718
imp 13719 89
= 127 6
imp 13720 13721
imp 13720 89
imp 13723 1009
imp 13724 89
imp 13722 13725
= 592 921
imp 13727 89
all 13728
imp 13729 89
+ 926 142
= 894 13731
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
imp 13730 13736
imp 13737 89
* 1781 894
s 13739
= 7 13740
imp 13741 89
all 13742
imp 13743 89
* 1 13740
+ 13745 5
= 870 13746
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
imp 13744 13751
imp 13752 89
= 593 0
imp 13754 89
= 7 2069
imp 13756 89
all 13757
imp 13758 89
imp 13591 13759
imp 1722 13760
all 13761
imp 13762 89
imp 13755 13763
imp 13764 89
= 1 183
imp 13765 13766
imp 13765 89
imp 13768 1174
imp 13769 89
imp 13767 13770
imp 13771 89
imp 13753 13772
imp 13327 13773
imp 13554 13774
* 3283 870
s 13776
= 7 13777
imp 13778 89
all 13779
imp 13780 89
* 1 13777
+ 13782 5
= 877 13783
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
imp 13781 13788
imp 13789 89
= 1780 0
imp 13791 89
= 7 2377
imp 13793 89
all 13794
imp 13795 89
imp 13647 13796
imp 1722 13797
all 13798
imp 13799 89
imp 13792 13800
imp 13801 89
imp 13802 1456
imp 13802 89
imp 13804 1459
imp 13805 89
imp 13803 13806
imp 13807 89
imp 13790 13808
imp 13365 13809
imp 13610 13810
all 13811
= 184 4882
imp 13813 89
all 13814
imp 13815 89
+ 4887 17
= 2063 13817
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
imp 13816 13822
imp 13823 89
* 1537 877
s 13825
= 7 13826
imp 13827 89
all 13828
imp 13829 89
* 1 13826
+ 13831 5
= 2063 13832
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
imp 13830 13837
imp 13838 89
= 7 2588
imp 13840 89
all 13841
imp 13842 89
imp 1921 13843
imp 1722 13844
all 13845
imp 13846 89
imp 5176 13847
imp 13848 89
imp 13849 1456
imp 13849 89
imp 13851 1459
imp 13852 89
imp 13850 13853
imp 13854 89
imp 13839 13855
imp 13824 13856
imp 13667 13857
all 13858
all 13859
spec 13860 142 6058
spec 13812 5 13861
spec 13775 127 13862
mp 13391 13863 6058
mp 3757 13864 6058
mp 13738 13865 6058
mp 13722 6058 6058
intro 13867
intro 13868
mp 13726 13866 13869
intro 13870
dne 13871
= 246 593
imp 13873 89
all 13874
imp 13875 89
imp 13587 4311
imp 13877 89
imp 13878 89
all 13879
imp 13880 89
imp 13881 89
imp 298 13759
imp 1722 13883
all 13884
imp 13885 89
imp 207 13886
imp 13887 89
imp 13882 13888
imp 259 13889
spec 5169 870 6058
spec 13890 591 13891
spec 250 142 6058
mp 13876 13892 13893
mp 13296 13894 6058
mp 13720 13872 13895
refl 1249
law 13897
subst 13708 127 6 13896 13898
subst 13297 13298 591 13706 13899
mp 13279 6058 13900
intro 13901
= 1217 1
+ 5 208
+ 17 6
= 13905 1
+ 17 13436
= 13907 1
+ 17 246
= 13909 13495
+ 127 8
+ 5 128
= 13911 13912
all 13913
spec 34 5 6058
spec 13914 51 13915
spec 13910 1 13916
subst 13908 13439 13429 13493 13917
= 13905 25
= 6 1
+ 1 51
spec 15 1 6058
spec 14 51 13922
= 1 13444
= 13444 1
+ 1 0
s 13926
= 13508 208
add0 1
law 13929
refl 13927
law 13931
subst 13928 13926 1 13930 13932
addS 1 0
law 13934
subst 13925 13927 208 13933 13935
refl 13921
law 13937
subst 13924 13921 208 13936 13938
subst 13920 13921 246 13923 13939
refl 13904
law 13941
subst 13919 208 246 13940 13942
subst 13906 13438 13429 13918 13943
subst 13906 13429 9 13484 13944
subst 13906 9 591 13428 13945
= 1217 25
mp 13532 6058 6058
intro 13948
intro 13949
mp 13535 13695 13950
intro 13951
dne 13952
mp 13295 13953 6058
refl 13433
law 13955
subst 13947 17 208 13954 13956
subst 13903 13904 591 13946 13957
mp 13724 6058 6058
intro 13959
intro 13960
mp 13726 13866 13961
intro 13962
dne 13963
imp 13888 89
imp 13881 13965
spec 5173 870 6058
spec 13966 591 13967
mp 13295 13968 6058
mp 13723 13964 13969
subst 13708 127 5 13970 13898
subst 13297 13433 591 13958 13971
mp 13279 6058 13972
intro 13973
mp 13296 13902 13974
intro 13975
dne 13976
mp 13279 6058 13977
intro 13978
gen 13979
mp 13261 13278 13980
intro 13981
dne 13982
mp 13247 6058 13983
intro 13984
gen 13985
mp 13229 13246 13986
intro 13987
dne 13988
intro 13989
intro 13990
intro 13991
gen 13992
gen 13993
intro 13994
gen 13995
mp 12978 13212 13996
spec 12958 542 13997
spec 12937 127 13998
spec 12898 1 13999
spec 107 542 6058
mp 12877 14000 14001
mp 1955 14002 6058
mp 2034 14003 6058
intro 14004
mp 5249 6058 6058
intro 14006
intro 14007
mp 5251 6058 14008
intro 14009
dne 14010
mp 5249 14005 14011
intro 14012
mp 2034 6058 6058
intro 14014
intro 14015
mp 5251 6058 14016
intro 14017
dne 14018
mp 2034 14013 14019
intro 14020
mp 5252 6058 6058
intro 14022
intro 14023
mp 5254 6058 14024
intro 14025
dne 14026
mp 5252 14021 14027
intro 14028
mp 5215 6058 6058
intro 14030
intro 14031
mp 5254 6058 14032
intro 14033
dne 14034
mp 5215 14029 14035
intro 14036
mp 5255 14037 6058
intro 14038
mp 5194 6058 6058
intro 14040
intro 14041
mp 5196 6058 14042
intro 14043
dne 14044
mp 5194 14039 14045
intro 14046
mp 1955 6058 6058
intro 14048
intro 14049
mp 5196 6058 14050
intro 14051
dne 14052
mp 1955 14047 14053
intro 14054
mp 5197 6058 6058
intro 14056
intro 14057
mp 5199 6058 14058
intro 14059
dne 14060
mp 5197 14055 14061
intro 14062
mp 833 6058 6058
intro 14064
intro 14065
mp 5199 6058 14066
intro 14067
dne 14068
mp 833 14063 14069
intro 14070
mp 5200 14071 6058
intro 14072
intro 14073
gen 14074
gen 14075
gen 14076
gen 14077
gen 14078
gen 14079
gen 14080
gen 14081
mp 5266 12872 14082
intro 14083
spec 196 1 6058
imp 665 201
imp 4430 14086
imp 123 3651
imp 971 14088
all 14089
spec 140 208 6058
spec 14090 17 14091
spec 14087 1 14092
imp 446 967
imp 1722 14094
all 14095
imp 14096 89
imp 4223 14097
mp 14096 6058 6058
intro 14099
intro 14100
mp 14098 6058 14101
intro 14102
dne 14103
spec 14095 1 14104
mp 1722 14105 6058
mp 298 14106 6058
mp 453 14093 14107
mp 136 14108 6058
mp 195 14085 14109
intro 14110
mp 1722 6058 6058
intro 14112
intro 14113
mp 5153 6058 14114
intro 14115
dne 14116
mp 1722 14111 14117
intro 14118
mp 136 6058 6058
intro 14120
intro 14121
mp 5153 6058 14122
intro 14123
dne 14124
mp 136 14119 14125
intro 14126
mp 5154 14127 6058
intro 14128
mp 298 6058 6058
intro 14130
intro 14131
mp 5155 6058 14132
intro 14133
dne 14134
mp 298 14129 14135
intro 14136
mp 5154 6058 6058
intro 14138
intro 14139
mp 5155 6058 14140
intro 14141
dne 14142
mp 5154 14137 14143
intro 14144
mp 5156 14145 6058
mp 89 6058 14146
intro 14147
gen 14148
mp 5158 6058 14149
intro 14150
dne 14151
intro 14152
intro 14153
gen 14154
gen 14155
mp 5174 14084 14156
intro 14157
= 0 1
imp 14159 89
imp 259 14160
spec 204 0 6058
spec 14161 1 14162
mp 259 14163 6058
refl 1
law 14165
subst 1459 1 0 6058 14166
mp 14159 14164 14167
intro 14168
mp 207 6058 14169
imp 665 1723
imp 14171 89
imp 14172 4324
imp 14173 89
imp 14174 89
all 14175
imp 14176 89
spec 14175 1 6058
imp 453 89
spec 3153 1 6058
spec 3152 17 14180
mp 14179 14181 6058
mp 136 6058 14182
mp 1722 14183 6058
intro 14184
mp 5154 6058 14185
mp 298 14186 6058
intro 14187
mp 5156 14178 14188
intro 14189
mp 14177 6058 14190
intro 14191
dne 14192
intro 14193
intro 14194
gen 14195
mp 5163 14170 14196
intro 14197
intro 14198
intro 14199
gen 14200
gen 14201
mp 5170 14158 14202
intro 14203
* 549 5135
s 14205
+ 14206 1
= 14207 14205
imp 14208 89
all 14209
imp 14210 89
+ 1 1
* 542 14212
spec 196 14213 6058
= 2439 14205
imp 14215 89
all 14216
imp 14217 89
= 14207 2438
imp 14219 89
all 14220
imp 14221 89
+ 17 17
* 720 14223
s 14224
+ 14225 1
= 14226 6120
imp 14227 89
all 14228
imp 14229 89
= 6121 5
imp 14231 89
all 14232
imp 14233 89
= 14226 5
imp 14235 89
all 14236
imp 14237 89
imp 14234 14238
imp 14230 14239
+ 127 127
* 865 14241
s 14242
+ 14243 1
= 14244 17
imp 14245 89
all 14246
imp 14247 89
= 14244 5
imp 14249 89
all 14250
imp 14251 89
imp 123 14252
imp 14248 14253
all 14254
s 14213
spec 140 14256 6058
spec 14255 1377 14257
spec 14240 14213 14258
= 7 6120
imp 14260 89
all 14261
imp 14262 89
* 14212 542
* 5135 549
= 14265 1
* 1 542
+ 14267 14267
= 1 14205
= 14205 1
+ 1379 1379
* 549 5
+ 14272 14272
= 14273 1
+ 14267 1379
+ 2817 14272
+ 2817 1
= 14276 14277
* 549 1
* 1 549
= 14279 14280
spec 66 542 6058
spec 14281 1 14282
refl 14275
law 14284
subst 14278 1379 14267 14283 14285
+ 1 14272
= 14273 14287
refl 14271
law 14289
subst 14288 1379 14267 14283 14290
subst 14274 14275 14268 14286 14291
* 549 8
+ 14272 14279
= 14293 14294
* 720 8
* 720 5
* 720 1
+ 14297 14298
= 14296 14299
all 14300
spec 74 542 6058
spec 14301 1 14302
spec 14295 1 14303
subst 14270 14271 14268 14292 14304
refl 14213
law 14306
subst 14269 14213 14268 14305 14307
* 5135 1
+ 59 59
= 14309 14310
spec 80 1 6058
spec 79 1 14312
spec 14311 542 14313
subst 14266 14268 14213 14308 14314
* 14223 720
s 14316
+ 14317 1
= 14318 5
imp 14319 89
all 14320
imp 14321 89
= 1 2438
spec 14281 5 14282
refl 1377
law 14325
subst 14323 1377 2763 14324 14326
s 5135
+ 14328 1
= 14329 17
imp 14330 89
all 14331
imp 14332 89
s 14223
+ 14334 1
= 14335 127
imp 14336 89
all 14337
imp 14338 89
= 246 720
imp 14340 89
all 14341
imp 14342 89
= 12878 5
imp 14344 89
all 14345
imp 14346 89
= 14318 163
imp 14348 89
all 14349
imp 14350 89
imp 14347 14351
imp 14343 14352
imp 14339 14353
s 14241
+ 14355 1
= 14356 142
imp 14357 89
all 14358
imp 14359 89
* 14241 17
s 14361
+ 14362 1
= 14363 1003
imp 14364 89
all 14365
imp 14366 89
imp 123 14367
imp 255 14368
imp 14360 14369
all 14370
+ 142 142
s 14372
+ 14373 1
= 14374 127
imp 14375 89
all 14376
imp 14377 89
* 14372 17
s 14379
+ 14380 1
= 14381 163
imp 14382 89
all 14383
imp 14384 89
imp 123 14385
imp 255 14386
imp 14378 14387
all 14388
all 14389
spec 762 14212 6058
spec 14390 5 14391
spec 14371 542 14392
spec 14354 542 14393
imp 5139 89
imp 302 453
spec 589 5 6058
spec 14396 14212 14397
mp 14395 14398 6058
mp 14333 14394 14399
mp 4002 14400 6058
mp 12877 14401 14001
subst 14322 2763 1377 14327 14402
subst 14263 14264 14213 14315 14403
mp 14222 14259 14404
= 1377 1
* 5128 1
+ 549 549
* 14408 5
= 14409 1
* 14408 1
+ 14279 14279
= 14411 14412
+ 720 5
* 14414 1
+ 14298 59
= 14415 14416
all 14417
spec 80 542 6058
spec 14418 542 14419
spec 14413 1 14420
subst 14410 14271 14268 14292 14421
subst 14410 14268 14213 14308 14422
= 1377 64
refl 1218
law 14425
subst 14424 394 5128 6058 14426
subst 14406 14407 14213 14423 14427
= 2439 378
imp 14429 89
all 14430
imp 14431 89
= 6121 993
imp 14433 89
all 14434
imp 14435 89
+ 993 1
= 14437 5
imp 14438 89
all 14439
imp 14440 89
imp 14441 14234
imp 14436 14442
= 8173 17
imp 14444 89
all 14445
imp 14446 89
= 8173 5
imp 14448 89
all 14449
imp 14450 89
imp 123 14451
imp 14447 14452
all 14453
spec 140 1377 6058
spec 14454 69 14455
spec 14443 1218 14456
= 25 17
imp 14458 89
all 14459
imp 14460 89
= 12873 127
imp 14462 89
all 14463
imp 14464 89
= 12878 142
imp 14466 89
all 14467
imp 14468 89
= 6121 1003
imp 14470 89
all 14471
imp 14472 89
imp 136 14473
imp 14469 14474
= 12899 394
imp 14476 89
all 14477
imp 14478 89
= 6156 1215
imp 14480 89
all 14481
imp 14482 89
imp 123 14483
imp 14479 14484
all 14485
= 2724 163
imp 14487 89
all 14488
imp 14489 89
imp 123 14490
imp 1819 14491
all 14492
all 14493
spec 172 542 6058
spec 14494 17 14495
spec 14486 5 14496
spec 14475 5 14497
= 12873 142
imp 14499 89
all 14500
imp 14501 89
= 12878 394
imp 14503 89
all 14504
imp 14505 89
imp 3859 14347
imp 14506 14507
= 12899 17
imp 14509 89
all 14510
imp 14511 89
= 12899 5
imp 14513 89
all 14514
imp 14515 89
imp 123 14516
imp 14512 14517
all 14518
spec 140 542 6058
spec 14519 127 14520
spec 14508 17 14521
= 3230 542
imp 14523 89
all 14524
imp 14525 89
spec 196 394 6058
= 7 549
imp 14528 89
all 14529
imp 14530 89
+ 542 394
s 14532
+ 14533 1
= 14534 5
imp 14535 89
all 14536
imp 14537 89
= 1 542
refl 394
law 14540
subst 14539 394 5128 6058 14541
+ 720 720
= 8 14543
imp 14544 89
all 14545
imp 14546 89
+ 142 313
s 2144
+ 394 591
= 14550 1
+ 127 142
+ 51 14552
+ 394 142
s 14554
= 1 14555
= 14555 1
+ 14552 51
+ 142 394
+ 14559 51
= 14560 1
+ 51 142
+ 127 14562
+ 142 246
+ 51 143
= 14564 14565
+ 394 8
+ 5 1735
= 14567 14568
all 14569
spec 34 127 6058
spec 14570 51 14571
spec 14566 142 14572
+ 142 51
+ 127 14574
+ 394 51
+ 142 14576
= 14577 143
+ 1 394
= 1735 14579
spec 15 142 6058
spec 14580 51 14581
refl 14575
law 14583
subst 14578 14574 14562 14582 14584
+ 14559 1
+ 142 1735
= 14586 14587
+ 505 1
= 14589 14567
all 14590
spec 23 127 6058
spec 14591 142 14592
spec 14588 51 14593
subst 14561 14575 14563 14585 14594
subst 14561 14563 14553 14573 14595
s 14552
= 1 14560
+ 14552 0
s 14599
+ 14559 0
s 14601
= 14602 208
add0 14552
law 14604
refl 14600
law 14606
subst 14603 14599 14552 14605 14607
addS 14552 0
law 14609
subst 14561 14600 14597 14608 14610
refl 14558
law 14612
subst 14598 14558 14597 14611 14613
= 14555 208
spec 14580 127 14581
refl 14549
law 14617
subst 14615 2144 14552 14616 14618
subst 14557 14597 14558 14614 14619
subst 14557 14558 14553 14596 14620
subst 14556 14549 14553 14621 14618
+ 51 127
+ 142 14623
+ 394 14562
= 14625 1
+ 51 2144
+ 51 14554
= 14628 246
refl 14627
law 14630
subst 14629 2144 14552 14616 14631
+ 394 246
+ 51 1735
= 14633 14634
+ 542 8
+ 5 1911
= 14636 14637
all 14638
spec 34 142 6058
spec 14639 51 14640
spec 14635 127 14641
subst 14626 14627 14553 14632 14642
= 14550 1735
= 591 1
+ 127 51
+ 1 142
= 143 14647
spec 15 127 6058
spec 14648 51 14649
= 1 14574
= 14574 1
+ 127 0
s 14653
+ 142 0
s 14655
= 14656 208
add0 127
law 14658
refl 14654
law 14660
subst 14657 14653 127 14659 14661
addS 127 0
law 14663
subst 14652 14654 313 14662 14664
refl 14646
law 14666
subst 14651 14646 313 14665 14667
subst 14645 14646 14623 14650 14668
refl 14548
law 14670
subst 14644 313 14623 14669 14671
subst 14551 14624 14553 14643 14672
subst 14551 14553 14549 14622 14673
= 592 549
imp 14675 89
all 14676
imp 14677 89
= 1911 720
imp 14679 89
all 14680
imp 14681 89
= 864 5
imp 14683 89
all 14684
imp 14685 89
+ 542 593
+ 14687 1
= 14688 14414
imp 14689 89
all 14690
imp 14691 89
imp 14686 14692
imp 14682 14693
= 12873 865
imp 14695 89
all 14696
imp 14697 89
+ 549 17
+ 14699 1
+ 865 5
= 14700 14701
imp 14702 89
all 14703
imp 14704 89
imp 123 14705
imp 14698 14706
all 14707
= 12878 127
imp 14709 89
all 14710
imp 14711 89
+ 720 17
+ 14713 1
= 14714 150
imp 14715 89
all 14716
imp 14717 89
imp 123 14718
imp 14712 14719
all 14720
all 14721
spec 159 142 6058
spec 14722 542 14723
spec 14708 313 14724
spec 14694 542 14725
mp 5134 14726 6058
imp 14502 89
imp 14347 89
imp 14729 1707
spec 589 542 6058
spec 14730 127 14731
mp 14728 14732 6058
mp 14678 14727 14733
subst 14547 14548 14549 14674 14734
subst 14538 5128 394 14542 14735
subst 14531 2144 394 6058 14736
mp 14526 14527 14737
intro 14738
dne 14739
mp 14502 14522 14740
mp 147 14741 6058
mp 14465 14498 14742
spec 107 5 6058
mp 14461 14743 14744
mp 14432 14457 14745
mp 2143 14746 6058
subst 14234 1218 14213 14428 14747
mp 14218 14405 14748
mp 14211 14214 14749
intro 14750
dne 14751
intro 14752
intro 14753
intro 14754
intro 14755
intro 14756
intro 14757
gen 14758
gen 14759
gen 14760
gen 14761
gen 14762
gen 14763
gen 14764
mp 5152 14204 14765
intro 14766
= 394 348
imp 14768 89
all 14769
imp 14770 89
imp 14771 89
imp 337 14772
imp 14773 89
* 870 865
= 7 14775
imp 14776 89
all 14777
imp 14778 89
imp 14774 14779
imp 713 14780
all 14781
all 14782
= 695 549
imp 14784 89
all 14785
imp 14786 89
= 542 647
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
imp 646 14792
imp 14793 89
= 542 673
imp 14795 89
all 14796
imp 14797 89
imp 14798 89
imp 671 14799
imp 14800 89
imp 14801 37
imp 14794 14802
imp 2867 14803
imp 14787 14804
all 14805
all 14806
all 14807
* 887 549
= 143 14809
imp 14810 89
all 14811
imp 14812 89
imp 14808 14813
imp 14783 14814
* 877 887
= 7 14816
imp 14817 89
all 14818
imp 14819 89
imp 355 14820
imp 2867 14821
all 14822
all 14823
= 695 720
imp 14825 89
all 14826
imp 14827 89
= 184 720
imp 14829 89
all 14830
imp 14831 89
imp 14832 3591
imp 14828 14833
all 14834
all 14835
all 14836
= 1735 4167
imp 14838 89
all 14839
imp 14840 89
imp 14837 14841
imp 14824 14842
all 14843
* 2063 894
= 7 14845
imp 14846 89
all 14847
imp 14848 89
imp 355 14849
imp 541 14850
all 14851
all 14852
= 128 14775
imp 14854 89
all 14855
imp 14856 89
imp 3596 14857
imp 14853 14858
all 14859
all 14860
* 720 394
spec 3642 14862 6058
spec 14861 17 14863
spec 14844 5 14864
spec 14815 1 14865
imp 4780 3226
all 14867
all 14868
* 1672 5
s 14870
= 7344 14871
imp 14872 89
all 14873
imp 14874 89
* 1 14871
+ 14876 870
= 17 14877
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
imp 14875 14882
imp 14883 89
imp 14884 89
imp 14869 14885
imp 14886 89
imp 14887 89
imp 2758 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
* 549 549
+ 14897 1
= 14898 720
imp 14899 89
all 14900
imp 14901 89
+ 1502 1
* 1940 1940
= 14903 14904
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
imp 14902 14909
imp 14910 89
= 8 887
imp 14912 89
all 14913
imp 14914 89
imp 298 5033
imp 1722 14916
all 14917
imp 14918 89
imp 207 14919
imp 14920 89
imp 14921 89
imp 14915 14922
imp 14923 89
imp 14924 89
imp 259 14925
imp 14926 89
imp 729 14927
imp 713 14928
all 14929
all 14930
* 6 549
s 14932
= 184 14933
imp 14934 89
all 14935
imp 14936 89
* 1 14933
+ 14938 17
= 720 14939
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
imp 14937 14944
imp 14945 89
imp 14946 89
imp 3633 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
imp 3932 14952
imp 3922 14953
imp 259 14954
all 14955
= 7 1961
imp 14957 89
all 14958
imp 14959 89
+ 1966 5
= 865 14961
imp 14962 89
all 14963
imp 14964 89
imp 14965 89
imp 14960 14966
imp 14967 89
imp 2990 37
imp 14968 14969
imp 2867 14970
imp 14787 14971
all 14972
all 14973
all 14974
imp 14975 89
imp 14956 14976
imp 14977 89
imp 14978 89
imp 14931 14979
imp 14980 89
* 5460 142
s 14982
= 7 14983
imp 14984 89
all 14985
imp 14986 89
* 1 14983
+ 14988 5
= 394 14989
imp 14990 89
all 14991
imp 14992 89
imp 14993 89
imp 14987 14994
imp 14995 89
= 864 4047
imp 14997 89
all 14998
imp 14999 89
* 593 4054
s 15001
= 592 15002
imp 15003 89
all 15004
imp 15005 89
* 1 15002
+ 15007 142
= 5286 15008
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
imp 15006 15013
imp 15014 89
imp 15015 4111
imp 15000 15016
all 15017
all 15018
all 15019
all 15020
all 15021
imp 15022 89
imp 14996 15023
imp 15024 89
imp 15025 89
imp 4026 15026
imp 15027 89
* 1 2377
+ 15029 394
= 549 15030
imp 15031 89
imp 15028 15032
imp 15033 89
imp 15034 89
imp 4011 15035
imp 15036 89
imp 15037 89
imp 4005 15038
imp 15039 89
imp 15040 89
imp 4002 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
all 15062
imp 15063 89
imp 14794 15064
imp 1974 15065
imp 14787 15066
all 15067
all 15068
all 15069
imp 15070 14783
imp 14981 15071
imp 14911 15072
imp 14896 15073
= 184 2377
imp 15075 89
all 15076
imp 15077 89
imp 15078 3226
all 15079
all 15080
* 2064 5
s 15082
= 7489 15083
imp 15084 89
all 15085
imp 15086 89
* 1 15083
+ 15088 877
= 17 15089
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
imp 15087 15094
imp 15095 89
imp 15096 89
imp 15081 15097
imp 15098 89
imp 15099 89
imp 2758 15100
imp 15101 89
imp 15102 89
all 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
* 720 720
+ 15109 1
= 15110 865
imp 15111 89
all 15112
imp 15113 89
* 1502 1502
= 8001 15115
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
imp 15114 15120
imp 15121 89
= 8 894
imp 15123 89
all 15124
imp 15125 89
= 7 877
imp 15127 89
all 15128
imp 15129 89
imp 298 15130
imp 1722 15131
all 15132
imp 15133 89
imp 207 15134
imp 15135 89
imp 15136 89
imp 15126 15137
imp 15138 89
imp 15139 89
imp 259 15140
imp 15141 89
imp 2990 15142
imp 2867 15143
all 15144
all 15145
* 6 720
s 15147
= 184 15148
imp 15149 89
all 15150
imp 15151 89
* 1 15148
+ 15153 17
= 865 15154
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
imp 15152 15159
imp 15160 89
imp 15161 89
imp 14531 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 14921 15167
imp 14915 15168
imp 259 15169
all 15170
imp 14832 3518
imp 14828 15172
all 15173
all 15174
all 15175
imp 15176 89
imp 15171 15177
imp 15178 89
imp 15179 89
imp 15146 15180
imp 15181 89
* 6299 142
s 15183
= 7 15184
imp 15185 89
all 15186
imp 15187 89
* 1 15184
+ 15189 5
= 394 15190
imp 15191 89
all 15192
imp 15193 89
imp 15194 89
imp 15188 15195
imp 15196 89
= 864 4054
imp 15198 89
all 15199
imp 15200 89
* 593 5286
s 15202
= 592 15203
imp 15204 89
all 15205
imp 15206 89
* 1 15203
+ 15208 142
= 5377 15209
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
imp 15207 15214
imp 15215 89
imp 15216 4111
imp 15201 15217
all 15218
all 15219
all 15220
all 15221
all 15222
imp 15223 89
imp 15197 15224
imp 15225 89
imp 15226 89
imp 4026 15227
imp 15228 89
* 1 2588
+ 15230 394
= 549 15231
imp 15232 89
imp 15229 15233
imp 15234 89
imp 15235 89
imp 4011 15236
imp 15237 89
imp 15238 89
imp 4005 15239
imp 15240 89
imp 15241 89
imp 4002 15242
imp 15243 89
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
all 15251
imp 15252 89
imp 15253 89
all 15254
imp 15255 89
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 15262 89
all 15263
imp 15264 89
imp 654 15265
imp 1536 15266
imp 14828 15267
all 15268
all 15269
all 15270
imp 15271 14824
imp 15182 15272
imp 15122 15273
imp 15108 15274
all 15275
= 184 2588
imp 15277 89
all 15278
imp 15279 89
imp 15280 3226
all 15281
all 15282
* 2318 5
s 15284
= 8966 15285
imp 15286 89
all 15287
imp 15288 89
* 1 15285
+ 15290 2063
= 17 15291
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
imp 15289 15296
imp 15297 89
imp 15298 89
imp 15283 15299
imp 15300 89
imp 15301 89
imp 2758 15302
imp 15303 89
imp 15304 89
all 15305
imp 15306 89
imp 15307 89
all 15308
imp 15309 89
* 865 865
+ 15311 1
= 15312 887
imp 15313 89
all 15314
imp 15315 89
* 1726 1726
= 2473 15317
imp 15318 89
all 15319
imp 15320 89
imp 15321 89
imp 15316 15322
imp 15323 89
= 8 870
imp 15325 89
all 15326
imp 15327 89
imp 298 13714
imp 1722 15329
all 15330
imp 15331 89
imp 207 15332
imp 15333 89
imp 15334 89
imp 15328 15335
imp 15336 89
imp 15337 89
imp 259 15338
imp 15339 89
imp 3516 15340
imp 541 15341
all 15342
all 15343
* 6 865
s 15345
= 184 15346
imp 15347 89
all 15348
imp 15349 89
* 1 15346
+ 15351 17
= 887 15352
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
imp 15350 15357
imp 15358 89
imp 15359 89
imp 1002 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
imp 15136 15365
imp 15126 15366
imp 259 15367
all 15368
imp 2587 37
imp 13172 15370
imp 713 15371
imp 3560 15372
all 15373
all 15374
all 15375
imp 15376 89
imp 15369 15377
imp 15378 89
imp 15379 89
imp 15344 15380
imp 15381 89
* 5424 142
s 15383
= 7 15384
imp 15385 89
all 15386
imp 15387 89
* 1 15384
+ 15389 5
= 394 15390
imp 15391 89
all 15392
imp 15393 89
imp 15394 89
imp 15388 15395
imp 15396 89
= 864 5286
imp 15398 89
all 15399
imp 15400 89
* 593 5377
s 15402
= 592 15403
imp 15404 89
all 15405
imp 15406 89
* 1 15403
+ 15408 142
= 5536 15409
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
imp 15407 15414
imp 15415 89
imp 15416 4111
imp 15401 15417
all 15418
all 15419
all 15420
all 15421
all 15422
imp 15423 89
imp 15397 15424
imp 15425 89
imp 15426 89
imp 4026 15427
imp 15428 89
* 1 2523
+ 15430 394
= 549 15431
imp 15432 89
imp 15429 15433
imp 15434 89
imp 15435 89
imp 4011 15436
imp 15437 89
imp 15438 89
imp 4005 15439
imp 15440 89
imp 15441 89
imp 4002 15442
imp 15443 89
imp 15444 89
all 15445
imp 15446 89
imp 15447 89
all 15448
imp 15449 89
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
imp 15456 89
all 15457
imp 15458 89
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
imp 654 15465
imp 9145 15466
imp 3560 15467
all 15468
all 15469
all 15470
imp 15471 14853
imp 15382 15472
imp 15324 15473
imp 15310 15474
all 15475
all 15476
= 184 2523
imp 15478 89
all 15479
imp 15480 89
imp 15481 3226
all 15482
all 15483
s 2377
* 15485 5
s 15486
= 9115 15487
imp 15488 89
all 15489
imp 15490 89
* 1 15487
+ 15492 2069
= 17 15493
imp 15494 89
all 15495
imp 15496 89
imp 15497 89
imp 15491 15498
imp 15499 89
imp 15500 89
imp 15484 15501
imp 15502 89
imp 15503 89
imp 2758 15504
imp 15505 89
imp 15506 89
all 15507
imp 15508 89
imp 15509 89
all 15510
imp 15511 89
* 887 887
+ 15513 1
= 15514 894
imp 15515 89
all 15516
imp 15517 89
* 2184 2184
= 3876 15519
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
imp 15518 15524
imp 15525 89
= 894 551
imp 15527 89
all 15528
imp 15529 89
imp 15530 89
imp 548 15531
imp 15532 89
= 8 877
imp 15534 89
all 15535
imp 15536 89
imp 15537 13965
imp 15538 89
imp 15539 89
imp 259 15540
imp 15541 89
imp 15533 15542
imp 541 15543
all 15544
all 15545
= 894 3964
imp 15547 89
all 15548
imp 15549 89
imp 15550 89
imp 3962 15551
imp 15552 89
imp 15553 89
imp 1002 15554
imp 15555 89
imp 15556 89
all 15557
imp 15558 89
imp 15334 15559
imp 15328 15560
imp 259 15561
all 15562
= 870 3351
imp 15564 89
all 15565
imp 15566 89
imp 15567 89
imp 3349 15568
imp 15569 89
= 870 722
imp 15571 89
all 15572
imp 15573 89
imp 15574 89
imp 719 15575
imp 15576 89
imp 15577 37
imp 15570 15578
imp 713 15579
imp 3560 15580
all 15581
all 15582
all 15583
imp 15584 89
imp 15563 15585
imp 15586 89
imp 15587 89
imp 15546 15588
imp 15589 89
= 870 3991
imp 15591 89
all 15592
imp 15593 89
imp 15594 89
imp 3990 15595
imp 15596 89
* 5385 142
s 15598
= 7 15599
imp 15600 89
all 15601
imp 15602 89
* 1 15599
+ 15604 5
= 394 15605
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
imp 15603 15610
imp 15611 89
= 864 5377
imp 15613 89
all 15614
imp 15615 89
* 593 5536
s 15617
= 592 15618
imp 15619 89
all 15620
imp 15621 89
* 1 15618
+ 15623 142
= 5980 15624
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
imp 15622 15629
imp 15630 89
imp 15631 4111
imp 15616 15632
all 15633
all 15634
all 15635
all 15636
all 15637
imp 15638 89
imp 15612 15639
imp 15640 89
imp 15641 89
imp 4026 15642
imp 15643 89
* 1 2687
+ 15645 394
= 549 15646
imp 15647 89
imp 15644 15648
imp 15649 89
imp 15650 89
imp 4011 15651
imp 15652 89
imp 15653 89
imp 4005 15654
imp 15655 89
imp 15656 89
imp 4002 15657
imp 15658 89
imp 15659 89
all 15660
imp 15661 89
imp 15662 89
all 15663
imp 15664 89
imp 15665 89
all 15666
imp 15667 89
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 654 15680
imp 15597 15681
imp 3560 15682
all 15683
all 15684
all 15685
* 2069 870
= 7 15687
imp 15688 89
all 15689
imp 15690 89
imp 355 15691
imp 541 15692
all 15693
all 15694
imp 15686 15695
imp 15590 15696
imp 15526 15697
imp 15512 15698
all 15699
all 15700
all 15701
imp 5613 3226
all 15703
all 15704
+ 15485 1
* 2589 5
s 15707
= 15706 15708
imp 15709 89
all 15710
imp 15711 89
* 1 15708
+ 15713 2377
= 17 15714
imp 15715 89
all 15716
imp 15717 89
imp 15718 89
imp 15712 15719
imp 15720 89
imp 15721 89
imp 15705 15722
imp 15723 89
imp 15724 89
imp 2758 15725
imp 15726 89
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
all 15731
imp 15732 89
* 894 894
+ 15734 1
= 15735 870
imp 15736 89
all 15737
imp 15738 89
* 2046 2046
= 7344 15740
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
imp 15739 15745
imp 15746 89
= 8 2063
imp 15748 89
all 15749
imp 15750 89
imp 298 13796
imp 1722 15752
all 15753
imp 15754 89
imp 207 15755
imp 15756 89
imp 15757 89
imp 15751 15758
imp 15759 89
imp 15760 89
imp 259 15761
imp 15762 89
imp 558 15763
imp 541 15764
all 15765
all 15766
imp 13888 3977
imp 15537 15768
imp 259 15769
all 15770
imp 15771 3568
imp 15772 89
imp 15773 89
imp 15767 15774
imp 15775 89
* 5883 142
s 15777
= 7 15778
imp 15779 89
all 15780
imp 15781 89
* 1 15778
+ 15783 5
= 394 15784
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
imp 15782 15789
imp 15790 89
= 864 5536
imp 15792 89
all 15793
imp 15794 89
* 593 5980
s 15796
= 592 15797
imp 15798 89
all 15799
imp 15800 89
* 1 15797
+ 15802 142
= 6534 15803
imp 15804 89
all 15805
imp 15806 89
imp 15807 89
imp 15801 15808
imp 15809 89
imp 15810 4111
imp 15795 15811
all 15812
all 15813
all 15814
all 15815
all 15816
imp 15817 89
imp 15791 15818
imp 15819 89
imp 15820 89
imp 4026 15821
imp 15822 89
* 1 2606
+ 15824 394
= 549 15825
imp 15826 89
imp 15823 15827
imp 15828 89
imp 15829 89
imp 4011 15830
imp 15831 89
imp 15832 89
imp 4005 15833
imp 15834 89
imp 15835 89
imp 4002 15836
imp 15837 89
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
all 15842
imp 15843 89
imp 15844 89
all 15845
imp 15846 89
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
all 15854
imp 15855 89
imp 15856 89
all 15857
imp 15858 89
imp 654 15859
imp 3998 15860
imp 3560 15861
all 15862
all 15863
all 15864
* 2377 877
= 7 15866
imp 15867 89
all 15868
imp 15869 89
imp 355 15870
imp 541 15871
all 15872
all 15873
imp 15865 15874
imp 15776 15875
imp 15747 15876
imp 15733 15877
all 15878
all 15879
all 15880
all 15881
imp 5699 3226
all 15883
all 15884
* 2682 5
s 15886
= 5485 15887
imp 15888 89
all 15889
imp 15890 89
* 1 15887
+ 15892 2588
= 17 15893
imp 15894 89
all 15895
imp 15896 89
imp 15897 89
imp 15891 15898
imp 15899 89
imp 15900 89
imp 15885 15901
imp 15902 89
imp 15903 89
imp 2758 15904
imp 15905 89
imp 15906 89
all 15907
imp 15908 89
imp 15909 89
all 15910
imp 15911 89
= 3906 877
imp 15913 89
all 15914
imp 15915 89
= 7489 3911
imp 15917 89
all 15918
imp 15919 89
imp 15920 89
imp 15916 15921
imp 15922 89
= 8 2069
imp 15924 89
all 15925
imp 15926 89
imp 298 13843
imp 1722 15928
all 15929
imp 15930 89
imp 207 15931
imp 15932 89
imp 15933 89
imp 15927 15934
imp 15935 89
imp 15936 89
imp 259 15937
imp 15938 89
imp 558 15939
imp 541 15940
all 15941
all 15942
imp 15757 3977
imp 15751 15944
imp 259 15945
all 15946
imp 15947 3568
imp 15948 89
imp 15949 89
imp 15943 15950
imp 15951 89
* 5975 142
s 15953
= 7 15954
imp 15955 89
all 15956
imp 15957 89
* 1 15954
+ 15959 5
= 394 15960
imp 15961 89
all 15962
imp 15963 89
imp 15964 89
imp 15958 15965
imp 15966 89
= 864 5980
imp 15968 89
all 15969
imp 15970 89
* 593 6534
s 15972
= 592 15973
imp 15974 89
all 15975
imp 15976 89
* 1 15973
+ 15978 142
= 5905 15979
imp 15980 89
all 15981
imp 15982 89
imp 15983 89
imp 15977 15984
imp 15985 89
imp 15986 4111
imp 15971 15987
all 15988
all 15989
all 15990
all 15991
all 15992
imp 15993 89
imp 15967 15994
imp 15995 89
imp 15996 89
imp 4026 15997
imp 15998 89
imp 15999 4128
imp 16000 89
imp 16001 89
imp 4011 16002
imp 16003 89
imp 16004 89
imp 4005 16005
imp 16006 89
imp 16007 89
imp 4002 16008
imp 16009 89
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
all 16014
imp 16015 89
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
all 16023
imp 16024 89
imp 16025 89
all 16026
imp 16027 89
imp 16028 89
all 16029
imp 16030 89
imp 654 16031
imp 3998 16032
imp 3560 16033
all 16034
all 16035
all 16036
* 2588 720
= 7 16038
imp 16039 89
all 16040
imp 16041 89
imp 355 16042
imp 541 16043
all 16044
all 16045
imp 16037 16046
imp 15952 16047
imp 15923 16048
imp 15912 16049
all 16050
all 16051
all 16052
all 16053
all 16054
imp 10318 3226
all 16056
all 16057
* 4924 5
s 16059
= 6298 16060
imp 16061 89
all 16062
imp 16063 89
* 1 16060
+ 16065 2523
= 17 16066
imp 16067 89
all 16068
imp 16069 89
imp 16070 89
imp 16064 16071
imp 16072 89
imp 16073 89
imp 16058 16074
imp 16075 89
imp 16076 89
imp 2758 16077
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
imp 16082 89
all 16083
imp 16084 89
= 7 2523
imp 16086 89
all 16087
imp 16088 89
imp 298 16089
imp 1722 16090
all 16091
imp 16092 89
imp 207 16093
imp 16094 89
imp 16095 89
imp 3922 16096
imp 16097 89
imp 16098 89
imp 259 16099
imp 16100 89
imp 558 16101
imp 541 16102
all 16103
all 16104
imp 15933 3977
imp 3946 16106
imp 259 16107
all 16108
imp 16109 3568
imp 16110 89
imp 16111 89
imp 16105 16112
imp 16113 89
* 5387 142
s 16115
= 7 16116
imp 16117 89
all 16118
imp 16119 89
* 1 16116
+ 16121 5
= 394 16122
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 16120 16127
imp 16128 89
= 864 6534
imp 16130 89
all 16131
imp 16132 89
* 593 5905
s 16134
= 592 16135
imp 16136 89
all 16137
imp 16138 89
* 1 16135
+ 16140 142
= 6835 16141
imp 16142 89
all 16143
imp 16144 89
imp 16145 89
imp 16139 16146
imp 16147 89
imp 16148 4111
imp 16133 16149
all 16150
all 16151
all 16152
all 16153
all 16154
imp 16155 89
imp 16129 16156
imp 16157 89
imp 16158 89
imp 4026 16159
imp 16160 89
imp 16161 4128
imp 16162 89
imp 16163 89
imp 4011 16164
imp 16165 89
imp 16166 89
imp 4005 16167
imp 16168 89
imp 16169 89
imp 4002 16170
imp 16171 89
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
imp 16184 89
all 16185
imp 16186 89
imp 16187 89
all 16188
imp 16189 89
imp 16190 89
all 16191
imp 16192 89
imp 654 16193
imp 3998 16194
imp 3560 16195
all 16196
all 16197
all 16198
* 2523 720
= 7 16200
imp 16201 89
all 16202
imp 16203 89
imp 355 16204
imp 541 16205
all 16206
all 16207
imp 16199 16208
imp 16114 16209
imp 3918 16210
imp 16085 16211
all 16212
all 16213
all 16214
all 16215
all 16216
all 16217
imp 10623 3226
all 16219
all 16220
* 2607 5
s 16222
= 6484 16223
imp 16224 89
all 16225
imp 16226 89
* 1 16223
+ 16228 2687
= 17 16229
imp 16230 89
all 16231
imp 16232 89
imp 16233 89
imp 16227 16234
imp 16235 89
imp 16236 89
imp 16221 16237
imp 16238 89
imp 16239 89
imp 2758 16240
imp 16241 89
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
all 16246
imp 16247 89
* 5900 142
s 16249
= 7 16250
imp 16251 89
all 16252
imp 16253 89
* 1 16250
+ 16255 5
= 394 16256
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
imp 16254 16261
imp 16262 89
= 864 5905
imp 16264 89
all 16265
imp 16266 89
* 593 6835
s 16268
= 592 16269
imp 16270 89
all 16271
imp 16272 89
* 1 16269
+ 16274 142
= 5770 16275
imp 16276 89
all 16277
imp 16278 89
imp 16279 89
imp 16273 16280
imp 16281 89
imp 16282 4111
imp 16267 16283
all 16284
all 16285
all 16286
all 16287
all 16288
imp 16289 89
imp 16263 16290
imp 16291 89
imp 16292 89
imp 4026 16293
imp 16294 89
imp 16295 4128
imp 16296 89
imp 16297 89
imp 4011 16298
imp 16299 89
imp 16300 89
imp 4005 16301
imp 16302 89
imp 16303 89
imp 4002 16304
imp 16305 89
imp 16306 89
all 16307
imp 16308 89
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
all 16313
imp 16314 89
imp 16315 89
all 16316
imp 16317 89
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
all 16325
imp 16326 89
imp 654 16327
imp 3998 16328
imp 3560 16329
all 16330
all 16331
all 16332
* 2687 720
= 7 16334
imp 16335 89
all 16336
imp 16337 89
imp 355 16338
imp 541 16339
all 16340
all 16341
imp 16333 16342
imp 3986 16343
imp 3918 16344
imp 16248 16345
all 16346
all 16347
all 16348
all 16349
all 16350
all 16351
all 16352
= 184 5423
imp 16354 89
all 16355
imp 16356 89
imp 16357 3226
all 16358
all 16359
* 5460 5
s 16361
= 3876 16362
imp 16363 89
all 16364
imp 16365 89
* 1 16362
+ 16367 894
= 17 16368
imp 16369 89
all 16370
imp 16371 89
imp 16372 89
imp 16366 16373
imp 16374 89
imp 16375 89
imp 16360 16376
imp 16377 89
imp 16378 89
imp 2758 16379
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
* 5415 142
s 16388
= 7 16389
imp 16390 89
all 16391
imp 16392 89
* 1 16389
+ 16394 5
= 394 16395
imp 16396 89
all 16397
imp 16398 89
imp 16399 89
imp 16393 16400
imp 16401 89
= 864 6835
imp 16403 89
all 16404
imp 16405 89
* 593 5770
s 16407
= 592 16408
imp 16409 89
all 16410
imp 16411 89
* 1 16408
+ 16413 142
= 7054 16414
imp 16415 89
all 16416
imp 16417 89
imp 16418 89
imp 16412 16419
imp 16420 89
imp 16421 4111
imp 16406 16422
all 16423
all 16424
all 16425
all 16426
all 16427
imp 16428 89
imp 16402 16429
imp 16430 89
imp 16431 89
imp 4026 16432
imp 16433 89
imp 16434 4128
imp 16435 89
imp 16436 89
imp 4011 16437
imp 16438 89
imp 16439 89
imp 4005 16440
imp 16441 89
imp 16442 89
imp 4002 16443
imp 16444 89
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
all 16449
imp 16450 89
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
all 16455
imp 16456 89
imp 16457 89
all 16458
imp 16459 89
imp 16460 89
all 16461
imp 16462 89
imp 16463 89
all 16464
imp 16465 89
imp 654 16466
imp 3998 16467
imp 3560 16468
all 16469
all 16470
all 16471
imp 16472 4175
imp 3986 16473
imp 3918 16474
imp 16387 16475
all 16476
all 16477
all 16478
all 16479
all 16480
all 16481
all 16482
all 16483
* 593 7054
s 16485
= 592 16486
imp 16487 89
all 16488
imp 16489 89
* 1 16486
+ 16491 142
= 7136 16492
imp 16493 89
all 16494
imp 16495 89
imp 16496 89
imp 16490 16497
imp 16498 89
imp 16499 4111
imp 4046 16500
all 16501
all 16502
all 16503
all 16504
all 16505
imp 16506 89
imp 4041 16507
imp 16508 89
imp 16509 89
imp 4026 16510
imp 16511 89
imp 16512 4128
imp 16513 89
imp 16514 89
imp 4011 16515
imp 16516 89
imp 16517 89
imp 4005 16518
imp 16519 89
imp 16520 89
imp 4002 16521
imp 16522 89
imp 16523 89
all 16524
imp 16525 89
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
all 16533
imp 16534 89
imp 16535 89
all 16536
imp 16537 89
imp 16538 89
all 16539
imp 16540 89
imp 16541 89
all 16542
imp 16543 89
imp 654 16544
imp 3998 16545
imp 3560 16546
all 16547
all 16548
all 16549
imp 16550 4175
imp 3986 16551
imp 3918 16552
imp 3904 16553
all 16554
all 16555
all 16556
all 16557
all 16558
all 16559
all 16560
all 16561
all 16562
= 5792 4056
imp 16564 89
all 16565
imp 16566 89
imp 16567 89
imp 4053 16568
imp 16569 89
imp 16570 4111
imp 4046 16571
all 16572
all 16573
all 16574
all 16575
all 16576
imp 16577 89
imp 4041 16578
imp 16579 89
imp 16580 89
imp 4026 16581
imp 16582 89
imp 16583 4128
imp 16584 89
imp 16585 89
imp 4011 16586
imp 16587 89
imp 16588 89
imp 4005 16589
imp 16590 89
imp 16591 89
imp 4002 16592
imp 16593 89
imp 16594 89
all 16595
imp 16596 89
imp 16597 89
all 16598
imp 16599 89
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
all 16604
imp 16605 89
imp 16606 89
all 16607
imp 16608 89
imp 16609 89
all 16610
imp 16611 89
imp 16612 89
all 16613
imp 16614 89
imp 654 16615
imp 3998 16616
imp 3560 16617
all 16618
all 16619
all 16620
imp 16621 4175
imp 3986 16622
imp 3918 16623
imp 3904 16624
all 16625
all 16626
all 16627
all 16628
all 16629
all 16630
all 16631
all 16632
all 16633
all 16634
spec 4190 894 6058
spec 16635 887 16636
spec 16563 865 16637
spec 16484 720 16638
spec 16353 549 16639
spec 16218 542 16640
spec 16055 394 16641
spec 15882 142 16642
spec 15702 127 16643
spec 15477 17 16644
spec 15276 5 16645
spec 15074 1 16646
mp 3904 16647 6058
mp 3918 16648 6058
mp 3986 16649 6058
mp 4166 16650 6058
mp 4175 14866 16651
imp 3926 89
imp 1722 16653
imp 16654 89
imp 5092 16655
imp 5065 16656
all 16657
all 16658
* 6 2063
s 16660
= 184 16661
imp 16662 89
all 16663
imp 16664 89
* 1 16661
+ 16666 17
= 2069 16667
imp 16668 89
all 16669
imp 16670 89
imp 16671 89
imp 16665 16672
imp 16673 89
imp 16674 89
imp 15130 16675
imp 16676 89
imp 16677 89
all 16678
imp 16679 89
imp 3950 16680
imp 1722 16681
all 16682
= 695 2063
imp 16684 89
all 16685
imp 16686 89
= 7 6408
imp 16688 89
all 16689
imp 16690 89
+ 6413 5
= 2377 16692
imp 16693 89
all 16694
imp 16695 89
imp 16696 89
imp 16691 16697
imp 16698 89
* 183 2069
s 16700
= 7 16701
imp 16702 89
all 16703
imp 16704 89
* 1 16701
+ 16706 5
= 2377 16707
imp 16708 89
all 16709
imp 16710 89
imp 16711 89
imp 16705 16712
imp 16713 89
imp 16714 37
imp 16699 16715
imp 3872 16716
imp 16687 16717
all 16718
all 16719
all 16720
imp 16721 89
imp 16683 16722
imp 16723 89
imp 16724 89
imp 16659 16725
imp 16726 89
imp 15070 14808
imp 14981 16728
imp 16727 16729
imp 14911 16730
imp 5033 89
imp 1722 16732
imp 16733 89
imp 16714 16734
imp 3872 16735
all 16736
all 16737
* 6 2069
s 16739
= 184 16740
imp 16741 89
all 16742
imp 16743 89
* 1 16740
+ 16745 17
= 2377 16746
imp 16747 89
all 16748
imp 16749 89
imp 16750 89
imp 16744 16751
imp 16752 89
imp 16753 89
imp 13714 16754
imp 16755 89
imp 16756 89
all 16757
imp 16758 89
imp 3926 16759
imp 1722 16760
all 16761
imp 4795 37
imp 5769 16763
imp 4780 16764
imp 13667 16765
all 16766
all 16767
all 16768
imp 16769 89
imp 16762 16770
imp 16771 89
imp 16772 89
imp 16738 16773
imp 16774 89
imp 15271 14837
imp 15182 16776
imp 16775 16777
imp 15122 16778
all 16779
imp 15130 89
imp 1722 16781
imp 16782 89
imp 4795 16783
imp 4780 16784
all 16785
all 16786
* 6 2377
s 16788
= 184 16789
imp 16790 89
all 16791
imp 16792 89
* 1 16789
+ 16794 17
= 2588 16795
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
imp 16793 16800
imp 16801 89
imp 16802 89
imp 13759 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
imp 5033 16808
imp 1722 16809
all 16810
= 7 7506
imp 16812 89
all 16813
imp 16814 89
+ 7511 5
= 2523 16816
imp 16817 89
all 16818
imp 16819 89
imp 16820 89
imp 16815 16821
imp 16822 89
imp 5628 37
imp 16823 16824
imp 15078 16825
imp 2492 16826
all 16827
all 16828
all 16829
imp 16830 89
imp 16811 16831
imp 16832 89
imp 16833 89
imp 16787 16834
imp 16835 89
imp 15471 3596
imp 15382 16837
imp 16836 16838
imp 15324 16839
all 16840
all 16841
imp 13714 89
imp 1722 16843
imp 16844 89
imp 5628 16845
imp 15078 16846
all 16847
all 16848
imp 13796 5682
imp 16850 89
imp 16851 89
all 16852
imp 16853 89
imp 15130 16854
imp 1722 16855
all 16856
= 695 2588
imp 16858 89
all 16859
imp 16860 89
imp 15280 5731
imp 16861 16862
all 16863
all 16864
all 16865
imp 16866 89
imp 16857 16867
imp 16868 89
imp 16869 89
imp 16849 16870
imp 16871 89
imp 15686 3596
imp 15590 16873
imp 16872 16874
imp 15526 16875
all 16876
all 16877
all 16878
imp 13759 89
imp 1722 16880
imp 16881 89
imp 5729 16882
imp 15280 16883
all 16884
all 16885
imp 13843 10301
imp 16887 89
imp 16888 89
all 16889
imp 16890 89
imp 13714 16891
imp 1722 16892
all 16893
= 695 2523
imp 16895 89
all 16896
imp 16897 89
imp 15481 10350
imp 16898 16899
all 16900
all 16901
all 16902
imp 16903 89
imp 16894 16904
imp 16905 89
imp 16906 89
imp 16886 16907
imp 16908 89
imp 15865 3596
imp 15776 16910
imp 16909 16911
imp 15747 16912
all 16913
all 16914
all 16915
all 16916
imp 13796 89
imp 1722 16918
imp 16919 89
imp 10348 16920
imp 15481 16921
all 16922
all 16923
imp 16089 10606
imp 16925 89
imp 16926 89
all 16927
imp 16928 89
imp 13759 16929
imp 1722 16930
all 16931
= 695 2687
imp 16933 89
all 16934
imp 16935 89
imp 5613 10655
imp 16936 16937
all 16938
all 16939
all 16940
imp 16941 89
imp 16932 16942
imp 16943 89
imp 16944 89
imp 16924 16945
imp 16946 89
imp 16037 3596
imp 15952 16948
imp 16947 16949
imp 15923 16950
all 16951
all 16952
all 16953
all 16954
all 16955
imp 13843 89
imp 1722 16957
imp 16958 89
imp 10653 16959
imp 5613 16960
all 16961
all 16962
imp 5666 10906
imp 16964 89
imp 16965 89
all 16966
imp 16967 89
imp 13796 16968
imp 1722 16969
all 16970
imp 5699 10944
imp 5695 16972
all 16973
all 16974
all 16975
imp 16976 89
imp 16971 16977
imp 16978 89
imp 16979 89
imp 16963 16980
imp 16981 89
imp 16199 3596
imp 16114 16983
imp 16982 16984
imp 3918 16985
all 16986
all 16987
all 16988
all 16989
all 16990
all 16991
imp 10942 4848
imp 5699 16993
all 16994
all 16995
* 6 2612
s 16997
= 184 16998
imp 16999 89
all 17000
imp 17001 89
* 1 16998
+ 17003 17
= 5511 17004
imp 17005 89
all 17006
imp 17007 89
imp 17008 89
imp 17002 17009
imp 17010 89
imp 17011 89
imp 10285 17012
imp 17013 89
imp 17014 89
all 17015
imp 17016 89
imp 3585 17017
imp 1722 17018
all 17019
= 7 6320
imp 17021 89
all 17022
imp 17023 89
+ 6325 5
= 5423 17025
imp 17026 89
all 17027
imp 17028 89
imp 17029 89
imp 17024 17030
imp 17031 89
* 183 5511
s 17033
= 7 17034
imp 17035 89
all 17036
imp 17037 89
* 1 17034
+ 17039 5
= 5423 17040
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
imp 17038 17045
imp 17046 89
imp 17047 37
imp 17032 17048
imp 10318 17049
imp 10314 17050
all 17051
all 17052
all 17053
imp 17054 89
imp 17020 17055
imp 17056 89
imp 17057 89
imp 16996 17058
imp 17059 89
imp 16333 3596
imp 3986 17061
imp 17060 17062
imp 3918 17063
all 17064
all 17065
all 17066
all 17067
all 17068
all 17069
all 17070
imp 17047 4848
imp 4830 17072
all 17073
all 17074
* 6 5511
s 17076
= 184 17077
imp 17078 89
all 17079
imp 17080 89
* 1 17077
+ 17082 17
= 5423 17083
imp 17084 89
all 17085
imp 17086 89
imp 17087 89
imp 17081 17088
imp 17089 89
imp 17090 89
imp 3926 17091
imp 17092 89
imp 17093 89
all 17094
imp 17095 89
imp 3585 17096
imp 1722 17097
all 17098
= 7 6505
imp 17100 89
all 17101
imp 17102 89
+ 6510 5
= 4940 17104
imp 17105 89
all 17106
imp 17107 89
imp 17108 89
imp 17103 17109
imp 17110 89
* 183 5423
s 17112
= 7 17113
imp 17114 89
all 17115
imp 17116 89
* 1 17113
+ 17118 5
= 4940 17119
imp 17120 89
all 17121
imp 17122 89
imp 17123 89
imp 17117 17124
imp 17125 89
imp 17126 37
imp 17111 17127
imp 3799 17128
imp 4880 17129
all 17130
all 17131
all 17132
imp 17133 89
imp 17099 17134
imp 17135 89
imp 17136 89
imp 17075 17137
imp 17138 89
imp 4944 16422
all 17140
all 17141
all 17142
all 17143
all 17144
imp 17145 89
imp 4939 17146
imp 17147 89
imp 17148 89
imp 4026 17149
imp 17150 89
imp 17151 4128
imp 17152 89
imp 17153 89
imp 4011 17154
imp 17155 89
imp 17156 89
imp 4005 17157
imp 17158 89
imp 17159 89
imp 4002 17160
imp 17161 89
imp 17162 89
all 17163
imp 17164 89
imp 17165 89
all 17166
imp 17167 89
imp 17168 89
all 17169
imp 17170 89
imp 17171 89
all 17172
imp 17173 89
imp 17174 89
all 17175
imp 17176 89
imp 17177 89
all 17178
imp 17179 89
imp 17180 89
all 17181
imp 17182 89
imp 654 17183
imp 3998 17184
imp 3560 17185
all 17186
all 17187
all 17188
imp 17189 3596
imp 3986 17190
imp 17139 17191
imp 3918 17192
all 17193
all 17194
all 17195
all 17196
all 17197
all 17198
all 17199
all 17200
= 4940 4838
imp 17202 89
all 17203
imp 17204 89
imp 17205 89
imp 4836 17206
imp 17207 89
imp 17208 4848
imp 4830 17209
all 17210
all 17211
= 4940 4860
imp 17213 89
all 17214
imp 17215 89
imp 17216 89
imp 4858 17217
imp 17218 89
imp 17219 89
imp 3926 17220
imp 17221 89
imp 17222 89
all 17223
imp 17224 89
imp 3585 17225
imp 1722 17226
all 17227
= 4042 4888
imp 17229 89
all 17230
imp 17231 89
imp 17232 89
imp 4886 17233
imp 17234 89
= 4042 4903
imp 17236 89
all 17237
imp 17238 89
imp 17239 89
imp 4901 17240
imp 17241 89
imp 17242 37
imp 17235 17243
imp 3799 17244
imp 4880 17245
all 17246
all 17247
all 17248
imp 17249 89
imp 17228 17250
imp 17251 89
imp 17252 89
imp 17212 17253
imp 17254 89
= 7136 4952
imp 17256 89
all 17257
imp 17258 89
imp 17259 89
imp 4950 17260
imp 17261 89
imp 17262 4111
imp 4944 17263
all 17264
all 17265
all 17266
all 17267
all 17268
imp 17269 89
imp 4939 17270
imp 17271 89
imp 17272 89
imp 4026 17273
imp 17274 89
imp 17275 4128
imp 17276 89
imp 17277 89
imp 4011 17278
imp 17279 89
imp 17280 89
imp 4005 17281
imp 17282 89
imp 17283 89
imp 4002 17284
imp 17285 89
imp 17286 89
all 17287
imp 17288 89
imp 17289 89
all 17290
imp 17291 89
imp 17292 89
all 17293
imp 17294 89
imp 17295 89
all 17296
imp 17297 89
imp 17298 89
all 17299
imp 17300 89
imp 17301 89
all 17302
imp 17303 89
imp 17304 89
all 17305
imp 17306 89
imp 654 17307
imp 3998 17308
imp 3560 17309
all 17310
all 17311
all 17312
imp 17313 3596
imp 3986 17314
imp 17255 17315
imp 3918 17316
all 17317
all 17318
all 17319
all 17320
all 17321
all 17322
all 17323
all 17324
all 17325
spec 5024 894 6058
spec 17326 887 17327
spec 17201 865 17328
spec 17071 549 17329
spec 16992 542 17330
spec 16956 394 17331
spec 16917 142 17332
spec 16879 127 17333
spec 16842 17 17334
spec 16780 5 17335
spec 16731 1 17336
mp 3918 17337 6058
mp 5105 17338 6058
mp 3986 17339 6058
mp 4166 17340 6058
mp 3596 16652 17341
intro 17342
intro 17343
intro 17344
intro 17345
intro 17346
gen 17347
gen 17348
gen 17349
gen 17350
gen 17351
gen 17352
gen 17353
gen 17354
gen 17355
gen 17356
gen 17357
gen 17358
mp 5127 14767 17359
intro 17360
* 591 720
s 17362
= 7 17363
imp 17364 89
all 17365
imp 17366 89
* 1 17363
+ 17368 5
= 865 17369
imp 17370 89
all 17371
imp 17372 89
imp 17373 89
imp 17367 17374
imp 17375 89
imp 17376 89
all 17377
imp 3516 89
all 17379
imp 17380 89
= 894 348
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
imp 337 17386
imp 17387 89
imp 17388 89
all 17389
imp 17390 89
all 17391
spec 365 549 6058
spec 17392 542 17393
spec 17381 17 17394
= 127 17
= 25 870
imp 17397 89
all 17398
imp 17399 89
imp 446 13714
imp 1722 17401
all 17402
imp 17403 89
imp 4223 17404
imp 17405 89
imp 17406 89
imp 17400 17407
imp 17408 89
imp 17409 89
imp 255 17410
imp 17411 89
= 865 15231
imp 17413 89
imp 15028 17414
imp 17415 89
imp 17416 89
imp 4011 17417
imp 17418 89
imp 17419 89
imp 4005 17420
imp 17421 89
imp 17422 89
imp 4002 17423
imp 17424 89
imp 17425 89
all 17426
imp 17427 89
imp 17428 89
all 17429
imp 17430 89
imp 17431 89
all 17432
imp 17433 89
imp 17434 89
all 17435
imp 17436 89
imp 17437 89
all 17438
imp 17439 89
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
all 17444
* 593 542
s 17446
= 695 17447
imp 17448 89
all 17449
imp 17450 89
* 1 17447
+ 17452 127
= 549 17453
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
imp 17451 17458
imp 17459 89
= 864 720
imp 17461 89
all 17462
imp 17463 89
= 3230 865
imp 17465 89
all 17466
imp 17467 89
* 1780 887
s 17469
= 695 17470
imp 17471 89
all 17472
imp 17473 89
* 1 17470
+ 17475 127
= 894 17476
imp 17477 89
all 17478
imp 17479 89
imp 17480 89
imp 17474 17481
imp 17482 89
* 1780 549
s 17484
= 7 17485
imp 17486 89
all 17487
imp 17488 89
* 1 17485
+ 17490 5
= 720 17491
imp 17492 89
all 17493
imp 17494 89
imp 17495 89
imp 17489 17496
imp 17497 89
= 4004 865
imp 15229 15433
imp 17500 89
imp 17501 89
imp 4011 17502
imp 17503 89
imp 17504 89
imp 17499 17505
imp 17506 89
imp 17507 89
imp 4002 17508
imp 17509 89
imp 17510 89
all 17511
imp 17512 89
imp 17513 89
all 17514
imp 17515 89
imp 17516 89
all 17517
imp 17518 89
imp 17519 89
all 17520
imp 17521 89
imp 17522 89
all 17523
imp 17524 89
imp 17525 89
all 17526
imp 17527 89
imp 17528 89
all 17529
imp 17530 89
imp 17498 17531
imp 17483 17532
imp 17468 17533
= 2183 887
imp 17535 89
all 17536
imp 17537 89
* 1940 894
s 17539
= 184 17540
imp 17541 89
all 17542
imp 17543 89
* 1 17540
+ 17545 17
= 870 17546
imp 17547 89
all 17548
imp 17549 89
imp 17550 89
imp 17544 17551
imp 17552 89
* 1940 720
s 17554
= 7 17555
imp 17556 89
all 17557
imp 17558 89
* 1 17555
+ 17560 5
= 865 17561
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
imp 17559 17566
imp 17567 89
imp 15429 15648
imp 17569 89
imp 17570 89
imp 4011 17571
imp 17572 89
imp 17573 89
imp 4005 17574
imp 17575 89
imp 17576 89
imp 4002 17577
imp 17578 89
imp 17579 89
all 17580
imp 17581 89
imp 17582 89
all 17583
imp 17584 89
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
all 17589
imp 17590 89
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
all 17595
imp 17596 89
imp 17597 89
all 17598
imp 17599 89
imp 17568 17600
imp 17553 17601
imp 17538 17602
all 17603
* 313 870
s 17605
= 184 17606
imp 17607 89
all 17608
imp 17609 89
* 1 17606
+ 17611 17
= 877 17612
imp 17613 89
all 17614
imp 17615 89
imp 17616 89
imp 17610 17617
imp 17618 89
imp 15644 15827
imp 17620 89
imp 17621 89
imp 4011 17622
imp 17623 89
imp 17624 89
imp 4005 17625
imp 17626 89
imp 17627 89
imp 4002 17628
imp 17629 89
imp 17630 89
all 17631
imp 17632 89
imp 17633 89
all 17634
imp 17635 89
imp 17636 89
all 17637
imp 17638 89
imp 17639 89
all 17640
imp 17641 89
imp 17642 89
all 17643
imp 17644 89
imp 17645 89
all 17646
imp 17647 89
imp 17648 89
all 17649
imp 17650 89
imp 3388 17651
imp 17619 17652
imp 1521 17653
all 17654
all 17655
spec 17656 142 6058
spec 17604 5 17657
spec 17534 17 17658
mp 17464 17659 6058
mp 4093 17660 6058
mp 17460 17661 6058
= 394 142
= 542 394
= 549 542
= 720 549
= 865 720
= 887 865
= 894 887
= 4004 2063
* 1 4940
+ 17671 394
= 2377 17672
imp 17673 89
imp 16295 17674
imp 17675 89
imp 17676 89
imp 4011 17677
imp 17678 89
imp 17679 89
imp 17670 17680
imp 17681 89
imp 17682 89
imp 4002 17683
imp 17684 89
imp 17685 89
all 17686
imp 17687 89
imp 17688 89
all 17689
imp 17690 89
imp 17691 89
all 17692
imp 17693 89
imp 17694 89
all 17695
imp 17696 89
imp 17697 89
all 17698
imp 17699 89
imp 17700 89
all 17701
imp 17702 89
imp 17703 89
all 17704
* 2046 877
s 17706
= 2473 17707
imp 17708 89
all 17709
imp 17710 89
* 1 17707
+ 17712 887
= 2063 17713
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
imp 17711 17718
imp 17719 89
* 2046 2377
s 17721
= 14903 17722
imp 17723 89
all 17724
imp 17725 89
* 1 17722
+ 17727 720
= 2588 17728
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
imp 17726 17733
imp 17734 89
= 3876 2069
imp 17736 89
all 17737
imp 17738 89
= 7344 2377
imp 17740 89
all 17741
imp 17742 89
* 3877 2588
s 17744
= 8001 17745
imp 17746 89
all 17747
imp 17748 89
* 1 17745
+ 17750 865
= 2523 17751
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
imp 17749 17756
imp 17757 89
* 3877 2063
s 17759
= 7 17760
imp 17761 89
all 17762
imp 17763 89
* 1 17760
+ 17765 5
= 2069 17766
imp 17767 89
all 17768
imp 17769 89
imp 17770 89
imp 17764 17771
imp 17772 89
= 4004 2069
* 1 4042
+ 17775 394
= 549 17776
imp 17777 89
imp 16434 17778
imp 17779 89
imp 17780 89
imp 4011 17781
imp 17782 89
imp 17783 89
imp 17774 17784
imp 17785 89
imp 17786 89
imp 4002 17787
imp 17788 89
imp 17789 89
all 17790
imp 17791 89
imp 17792 89
all 17793
imp 17794 89
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
all 17799
imp 17800 89
imp 17801 89
all 17802
imp 17803 89
imp 17804 89
all 17805
imp 17806 89
imp 17807 89
all 17808
imp 17809 89
imp 17773 17810
imp 17758 17811
imp 17743 17812
= 7489 2588
imp 17814 89
all 17815
imp 17816 89
* 1672 2523
s 17818
= 184 17819
imp 17820 89
all 17821
imp 17822 89
* 1 17819
+ 17824 17
= 2687 17825
imp 17826 89
all 17827
imp 17828 89
imp 17829 89
imp 17823 17830
imp 17831 89
* 1672 2069
s 17833
= 7 17834
imp 17835 89
all 17836
imp 17837 89
* 1 17834
+ 17839 5
= 2377 17840
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
imp 17838 17845
imp 17846 89
* 7429 142
s 17848
= 7 17849
imp 17850 89
all 17851
imp 17852 89
* 1 17849
+ 17854 5
= 394 17855
imp 17856 89
all 17857
imp 17858 89
imp 17859 89
imp 17853 17860
imp 17861 89
= 864 5770
imp 17863 89
all 17864
imp 17865 89
imp 17866 16500
all 17867
all 17868
all 17869
all 17870
all 17871
imp 17872 89
imp 17862 17873
imp 17874 89
imp 17875 89
imp 4026 17876
imp 17877 89
* 1 4047
+ 17879 394
= 549 17880
imp 17881 89
imp 17878 17882
imp 17883 89
imp 17884 89
imp 4011 17885
imp 17886 89
imp 17887 89
imp 4005 17888
imp 17889 89
imp 17890 89
imp 4002 17891
imp 17892 89
imp 17893 89
all 17894
imp 17895 89
imp 17896 89
all 17897
imp 17898 89
imp 17899 89
all 17900
imp 17901 89
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
all 17906
imp 17907 89
imp 17908 89
all 17909
imp 17910 89
imp 17911 89
all 17912
imp 17913 89
imp 17847 17914
imp 17832 17915
imp 17817 17916
all 17917
* 7567 142
s 17919
= 7 17920
imp 17921 89
all 17922
imp 17923 89
* 1 17920
+ 17925 5
= 394 17926
imp 17927 89
all 17928
imp 17929 89
imp 17930 89
imp 17924 17931
imp 17932 89
= 864 7054
imp 17934 89
all 17935
imp 17936 89
* 593 7136
s 17938
= 592 17939
imp 17940 89
all 17941
imp 17942 89
* 1 17939
+ 17944 142
= 5792 17945
imp 17946 89
all 17947
imp 17948 89
imp 17949 89
imp 17943 17950
imp 17951 89
imp 17952 4111
imp 17937 17953
all 17954
all 17955
all 17956
all 17957
all 17958
imp 17959 89
imp 17933 17960
imp 17961 89
imp 17962 89
imp 4026 17963
imp 17964 89
* 1 4054
+ 17966 394
= 549 17967
imp 17968 89
imp 17965 17969
imp 17970 89
imp 17971 89
imp 4011 17972
imp 17973 89
imp 17974 89
imp 4005 17975
imp 17976 89
imp 17977 89
imp 4002 17978
imp 17979 89
imp 17980 89
all 17981
imp 17982 89
imp 17983 89
all 17984
imp 17985 89
imp 17986 89
all 17987
imp 17988 89
imp 17989 89
all 17990
imp 17991 89
imp 17992 89
all 17993
imp 17994 89
imp 17995 89
all 17996
imp 17997 89
imp 17998 89
all 17999
imp 18000 89
imp 5769 18001
imp 10373 18002
imp 16898 18003
all 18004
all 18005
spec 18006 887 6058
spec 17918 549 18007
spec 17813 865 18008
mp 17739 18009 6058
mp 17735 18010 6058
mp 17720 18011 6058
= 870 894
= 877 870
= 2063 877
= 2069 2063
= 2377 2069
= 2588 2377
= 2523 2588
* 2682 5423
s 18020
= 15706 18021
imp 18022 89
all 18023
imp 18024 89
* 1 18021
+ 18026 2377
= 4940 18027
imp 18028 89
all 18029
imp 18030 89
imp 18031 89
imp 18025 18032
imp 18033 89
* 4924 5423
s 18035
= 15706 18036
imp 18037 89
all 18038
imp 18039 89
* 1 18036
+ 18041 2377
= 4940 18042
imp 18043 89
all 18044
imp 18045 89
imp 18046 89
imp 18040 18047
imp 18048 89
= 6298 5511
imp 18050 89
all 18051
imp 18052 89
= 6484 5511
imp 18054 89
all 18055
imp 18056 89
= 6648 5423
imp 18058 89
all 18059
imp 18060 89
= 6484 5423
imp 18062 89
all 18063
imp 18064 89
* 2607 4940
s 18066
= 7 18067
imp 18068 89
all 18069
imp 18070 89
* 1 18067
+ 18072 5
= 4042 18073
imp 18074 89
all 18075
imp 18076 89
imp 18077 89
imp 18071 18078
imp 18079 89
* 4924 4940
s 18081
= 7 18082
imp 18083 89
all 18084
imp 18085 89
* 1 18082
+ 18087 5
= 4042 18088
imp 18089 89
all 18090
imp 18091 89
imp 18092 89
imp 18086 18093
imp 18094 89
= 2687 2523
imp 18095 18096
imp 18080 18097
imp 18065 18098
imp 18061 18099
= 5461 4940
imp 18101 89
all 18102
imp 18103 89
= 184 4940
imp 18105 89
all 18106
imp 18107 89
* 5460 4042
s 18109
= 7 18110
imp 18111 89
all 18112
imp 18113 89
* 1 18110
+ 18115 5
= 4047 18116
imp 18117 89
all 18118
imp 18119 89
imp 18120 89
imp 18114 18121
imp 18122 89
= 2606 5
imp 5285 18124
imp 18123 18125
imp 18108 18126
imp 18104 18127
all 18128
= 184 4042
imp 18130 89
all 18131
imp 18132 89
imp 18133 5365
imp 6318 18134
all 18135
all 18136
spec 18137 2523 6058
spec 18129 2588 18138
spec 18100 2069 18139
mp 18057 18140 6058
mp 18053 18141 6058
mp 18049 18142 6058
= 1 2377
= 2377 1
* 3877 3877
* 18146 877
* 1672 1672
* 18148 2063
= 18149 1
* 4003 877
* 3911 2063
= 18152 1
* 3911 1
= 18152 18154
= 59 720
imp 18156 89
all 18157
imp 18158 89
= 59 2069
imp 18160 89
all 18161
imp 18162 89
imp 18159 18163
imp 1722 18164
all 18165
imp 18163 18159
imp 1722 18167
all 18168
= 767 2069
imp 18170 89
all 18171
imp 18172 89
imp 18173 772
all 18174
= 246 2063
imp 18176 89
all 18177
imp 18178 89
= 246 2069
imp 18180 89
all 18181
imp 18182 89
= 767 2377
imp 18184 89
all 18185
imp 18186 89
imp 18187 772
all 18188
= 59 2377
imp 18190 89
all 18191
imp 18192 89
imp 18193 298
imp 1722 18194
all 18195
imp 298 18193
imp 1722 18197
all 18198
= 2063 1
imp 18199 18200
imp 18196 18201
imp 4602 18202
imp 18189 18203
imp 259 18204
imp 18183 18205
spec 4611 877 6058
spec 18206 542 18207
mp 18179 18208 6058
mp 4002 18209 6058
mp 18175 18210 6058
mp 4011 18211 6058
imp 5540 11686
imp 18213 89
imp 18214 89
all 18215
imp 6352 11930
imp 18217 89
imp 18218 89
all 18219
imp 18220 89
imp 5636 18221
imp 1722 18222
spec 18223 1 6058
mp 1722 18224 6058
= 59 2588
imp 18226 89
all 18227
imp 18228 89
= 59 2523
imp 18230 89
all 18231
imp 18232 89
imp 18233 5636
imp 1722 18234
= 2377 0
imp 18236 89
all 18235
imp 18238 89
imp 18237 18239
mp 18238 6058 6058
intro 18241
intro 18242
mp 18240 6058 18243
intro 18244
dne 18245
spec 18235 1 18246
mp 1722 18247 6058
* 2069 1
= 18249 2588
imp 18250 89
all 18251
imp 18252 89
= 70 2377
imp 18254 89
all 18255
imp 18256 89
* 2377 1
= 18258 5
imp 18259 89
all 18260
imp 18261 89
imp 18262 1091
imp 18257 18263
spec 4243 1 6058
spec 4242 2063 18265
spec 18264 2377 18266
mp 18163 18267 6058
* 2063 18148
= 18269 2377
spec 18251 18148 6058
* 2064 2064
* 2069 18272
= 18273 1
* 877 2063
* 877 18275
+ 18275 2063
+ 18275 18277
+ 18276 18278
* 18272 2069
= 1 18280
= 18280 1
* 877 877
+ 877 18283
+ 877 18284
+ 51 18285
* 18286 2063
* 2063 2063
+ 2063 18288
+ 2063 18289
+ 51 18290
* 18291 2069
= 18292 1
+ 18275 18275
+ 18276 18294
+ 2063 18295
* 2063 2069
* 2063 18297
+ 18297 18297
+ 18298 18299
+ 2069 18300
= 18301 1
+ 2063 18294
+ 18276 18303
+ 2069 18299
+ 18298 18305
+ 18298 1
= 18306 18307
= 18305 1
+ 2063 18275
+ 18275 18310
+ 2069 18297
+ 18297 18312
+ 18297 1
= 18313 18314
+ 1 2069
= 2070 18316
spec 15 2063 6058
spec 18317 18275 18318
refl 18311
law 18320
subst 18315 18310 18277 18319 18321
+ 2069 18314
+ 18297 2070
= 18323 18324
+ 2377 8
+ 5 2378
= 18326 18327
all 18328
spec 34 2063 6058
spec 18329 18275 18330
spec 18325 18275 18331
subst 18309 18311 18278 18322 18332
refl 18304
law 18334
subst 18308 18303 18278 18333 18335
+ 2069 18307
+ 18298 2070
= 18337 18338
spec 18329 18276 18330
spec 18339 18294 18340
subst 18302 18304 18279 18336 18341
* 18285 2063
+ 7474 18343
* 18290 2069
+ 7617 18345
= 18346 1
+ 2063 18343
+ 2069 18345
= 18349 2070
= 18345 1
+ 18276 18275
+ 18275 18352
+ 18297 18307
+ 18298 18314
= 18354 18355
* 2069 2377
+ 18357 8
+ 18357 1
+ 5 18359
= 18358 18360
all 18361
spec 34 18275 6058
spec 18362 18276 18363
spec 18356 18275 18364
* 18284 2063
+ 18275 18366
* 18289 2069
+ 18297 18368
= 18369 18314
= 18368 1
+ 18275 18276
+ 1 18297
= 18314 18373
spec 15 18275 6058
spec 18374 18276 18375
* 18283 2063
+ 18275 18377
* 18288 2069
+ 18297 18379
= 18380 18314
* 18288 1
* 2063 1
* 2063 18383
= 18382 18384
* 2069 5
* 18386 1
* 2069 59
= 18387 18388
all 18389
spec 86 877 6058
spec 18390 877 18391
spec 18385 2063 18392
refl 18378
law 18394
subst 18381 18377 18276 18393 18395
* 18289 1
+ 18383 18382
= 18397 18398
+ 2069 5
* 18400 1
+ 18249 59
= 18401 18402
all 18403
spec 80 877 6058
spec 18404 18283 18405
spec 18399 2063 18406
subst 18371 18378 18372 18396 18407
subst 18371 18372 18352 18376 18408
refl 18367
law 18410
subst 18370 18366 18352 18409 18411
* 18290 1
+ 18383 18397
= 18413 18414
spec 18404 18284 18405
spec 18415 2063 18416
subst 18351 18367 18353 18412 18417
subst 18351 18353 18295 18365 18418
refl 18348
law 18420
subst 18350 18343 18295 18419 18421
+ 1 18345
= 18346 18423
spec 56 2063 6058
refl 18344
law 18426
subst 18424 7474 2063 18425 18427
subst 18347 18348 18296 18422 18428
* 18291 1
+ 55 18413
= 18430 18431
* 13436 1
+ 55 59
= 18433 18434
all 18435
spec 80 51 6058
spec 18436 18285 18437
spec 18432 2063 18438
subst 18293 18344 18296 18429 18439
subst 18293 18296 18279 18342 18440
= 18280 4125
= 18272 1
+ 51 877
* 18444 18444
+ 51 2063
* 18446 18446
= 18447 1
+ 18444 18284
+ 18446 1
+ 51 2235
= 18450 18451
spec 13498 877 13499
spec 18452 18284 18453
* 51 18444
* 877 18444
+ 18455 18456
* 51 18446
* 2063 18446
+ 18458 18459
= 18460 1
+ 18444 18456
+ 18446 18459
= 18463 18450
= 18459 1
* 877 51
+ 18466 18283
* 2063 51
+ 18468 18288
+ 1 18288
= 18469 18470
spec 53 877 6058
refl 18467
law 18473
subst 18471 18466 877 18472 18474
* 2063 246
+ 18468 18383
= 18476 18477
* 2069 8
+ 18386 18249
= 18479 18480
all 18481
spec 74 877 6058
spec 18482 51 18483
spec 18478 877 18484
subst 18465 18467 18284 18475 18485
refl 18462
law 18487
subst 18464 18456 18284 18486 18488
+ 1 18459
= 18460 18490
= 18458 1
+ 4251 7329
+ 4251 7474
= 18494 1
+ 51 7329
+ 51 7474
= 18497 246
spec 56 877 6058
refl 18496
law 18500
subst 18498 7329 877 18499 18501
+ 1 7474
= 18494 18503
spec 56 51 6058
refl 18493
law 18506
subst 18504 4251 51 18505 18507
subst 18495 18496 18444 18502 18508
* 51 246
+ 4251 55
= 18510 18511
* 51 8
+ 1765 55
= 18513 18514
all 18515
spec 74 51 6058
spec 18516 51 18517
spec 18512 877 18518
subst 18492 18493 18444 18509 18519
refl 18457
law 18521
subst 18491 18455 18444 18520 18522
subst 18461 18462 18449 18489 18523
* 18446 1
+ 55 18383
= 18525 18526
spec 18436 877 18437
spec 18527 18444 18528
subst 18448 18457 18449 18524 18529
subst 18448 18449 18286 18454 18530
* 18444 1672
* 18446 2064
= 18533 18525
= 2064 1
+ 877 51
+ 1 2063
= 2235 18537
spec 15 877 6058
spec 18538 51 18539
+ 2063 51
= 1 18541
= 18541 1
+ 877 0
s 18544
+ 2063 0
s 18546
= 18547 208
add0 877
law 18549
refl 18545
law 18551
subst 18548 18544 877 18550 18552
addS 877 0
law 18554
subst 18543 18545 1672 18553 18555
refl 18536
law 18557
subst 18542 18536 1672 18556 18558
subst 18535 18536 18444 18540 18559
refl 18532
law 18561
subst 18534 1672 18444 18560 18562
* 1 2064
= 18272 18564
refl 18148
law 18566
subst 18565 1672 18444 18560 18567
subst 18443 18532 18445 18563 18568
subst 18443 18445 18286 18531 18569
refl 18149
law 18571
subst 18442 18148 18286 18570 18572
subst 18282 18287 18279 18441 18573
subst 18281 18149 18279 18574 18572
* 2063 18286
* 2069 18291
= 18577 1
* 2063 18285
+ 18468 18579
* 2069 51
* 2069 18290
+ 18581 18582
= 18583 1
+ 2063 18579
+ 2069 18582
= 18586 2070
= 18582 1
* 2063 877
* 2063 18284
+ 18589 18590
* 2069 2063
* 2069 18289
+ 18592 18593
= 18594 1
+ 18275 18590
+ 18297 18593
= 18597 18314
= 18593 1
* 2063 18283
+ 18589 18600
* 2069 18288
+ 18592 18602
= 18603 1
+ 18275 18600
+ 18297 18602
= 18606 18314
= 18602 1
* 877 18589
* 2063 18592
= 18610 18383
= 18249 4125
spec 66 2063 6058
spec 18612 877 18613
refl 18609
law 18615
subst 18611 18589 18275 18614 18616
* 18275 877
* 18297 1
* 2063 18249
= 18619 18620
spec 18390 2063 18391
spec 18621 877 18622
* 18589 877
* 18592 2063
* 1 2063
= 18625 18626
refl 18624
law 18628
subst 18627 18589 18275 18614 18629
= 1 18625
* 18592 1
* 2069 18383
= 18632 18633
* 2377 5
* 18635 1
* 2377 59
= 18636 18637
all 18638
spec 86 2063 6058
spec 18639 877 18640
spec 18634 877 18641
subst 18631 18624 18600 18642 18629
subst 18608 18624 18618 18630 18643
subst 18608 18618 18609 18623 18644
subst 18608 18609 18276 18617 18645
refl 18605
law 18647
subst 18607 18600 18276 18646 18648
+ 1 18602
= 18603 18650
refl 18601
law 18652
subst 18651 18589 18275 18614 18653
subst 18604 18605 18372 18649 18654
* 2069 2235
+ 18592 18249
= 18656 18657
* 2377 8
+ 18635 18258
= 18659 18660
all 18661
spec 74 2063 6058
spec 18662 877 18663
spec 18658 18283 18664
subst 18599 18601 18372 18655 18665
subst 18599 18372 18352 18376 18666
refl 18596
law 18668
subst 18598 18590 18352 18667 18669
+ 1 18593
= 18594 18671
refl 18591
law 18673
subst 18672 18589 18275 18614 18674
subst 18595 18596 18353 18670 18675
spec 18658 18284 18664
subst 18588 18591 18353 18676 18677
subst 18588 18353 18295 18365 18678
refl 18585
law 18680
subst 18587 18579 18295 18679 18681
+ 1 18582
= 18583 18683
spec 53 2063 6058
refl 18580
law 18686
subst 18684 18468 2063 18685 18687
subst 18584 18585 18296 18682 18688
* 2069 246
+ 18581 18249
= 18690 18691
spec 18662 51 18663
spec 18692 18285 18693
subst 18578 18580 18296 18689 18694
subst 18578 18296 18279 18342 18695
= 18273 18249
refl 18269
law 18698
subst 18697 18148 18286 18570 18699
subst 18274 18576 18279 18696 18700
subst 18274 18279 18149 18575 18701
subst 18274 18149 2377 6058 18702
mp 18270 18271 18703
intro 18704
mp 18253 18268 18705
mp 18229 18248 18706
mp 5290 18225 18707
= 70 865
imp 18709 89
all 18710
imp 18711 89
= 59 887
imp 18713 89
all 18714
imp 18715 89
imp 18229 18716
imp 11728 18717
imp 9928 18718
= 59 894
imp 18720 89
all 18721
imp 18722 89
imp 18233 18723
imp 11972 18724
imp 10025 18725
all 18726
= 865 17
* 7429 542
s 18729
= 695 18730
imp 18731 89
all 18732
imp 18733 89
* 1 18730
+ 18735 127
= 549 18736
imp 18737 89
all 18738
imp 18739 89
imp 18740 89
imp 18734 18741
imp 18742 89
= 695 4080
imp 18744 89
all 18745
imp 18746 89
+ 4085 127
= 887 18748
imp 18749 89
all 18750
imp 18751 89
imp 18752 89
imp 18747 18753
imp 18754 89
= 184 8348
imp 18756 89
all 18757
imp 18758 89
+ 8353 17
= 870 18760
imp 18761 89
all 18762
imp 18763 89
imp 18764 89
imp 18759 18765
imp 18766 89
= 1096 2063
imp 18768 89
all 18769
imp 18770 89
imp 3762 18771
imp 18771 3762
imp 18773 89
imp 18772 18774
imp 18775 89
imp 18776 3774
imp 18777 89
imp 18778 89
imp 3761 18779
imp 18780 89
imp 8391 18781
imp 18767 18782
imp 18755 18783
imp 16499 18784
imp 17866 18785
all 18786
all 18787
all 18788
all 18789
all 18790
imp 18791 89
imp 18743 18792
imp 18793 89
imp 18794 89
imp 1501 18795
imp 18796 89
* 7429 877
s 18798
= 2473 18799
imp 18800 89
all 18801
imp 18802 89
* 1 18799
+ 18804 887
= 2063 18805
imp 18806 89
all 18807
imp 18808 89
imp 18809 89
imp 18803 18810
imp 18811 89
= 695 8891
imp 18813 89
all 18814
imp 18815 89
+ 8896 127
= 2588 18817
imp 18818 89
all 18819
imp 18820 89
imp 18821 89
imp 18816 18822
imp 18823 89
* 593 2523
s 18825
= 184 18826
imp 18827 89
all 18828
imp 18829 89
* 1 18826
+ 18831 17
= 2687 18832
imp 18833 89
all 18834
imp 18835 89
imp 18836 89
imp 18830 18837
imp 18838 89
* 904 2523
s 18840
= 7 18841
imp 18842 89
all 18843
imp 18844 89
* 1 18841
+ 18846 5
= 2687 18847
imp 18848 89
all 18849
imp 18850 89
imp 18851 89
imp 18845 18852
imp 18853 89
= 1096 2612
imp 18855 89
all 18856
imp 18857 89
imp 3762 18858
imp 18858 3762
imp 18860 89
imp 18859 18861
imp 18862 89
imp 18863 3774
imp 18864 89
imp 18865 89
imp 3761 18866
imp 18867 89
imp 18854 18868
imp 18839 18869
imp 18824 18870
imp 16499 18871
imp 17866 18872
all 18873
all 18874
all 18875
all 18876
all 18877
imp 18878 89
imp 18812 18879
imp 18880 89
imp 18881 89
imp 7343 18882
imp 18883 89
* 7567 2063
s 18885
= 3876 18886
imp 18887 89
all 18888
imp 18889 89
* 1 18886
+ 18891 894
= 2069 18892
imp 18893 89
all 18894
imp 18895 89
imp 18896 89
imp 18890 18897
imp 18898 89
* 593 2588
s 18900
= 695 18901
imp 18902 89
all 18903
imp 18904 89
* 1 18901
+ 18906 127
= 2523 18907
imp 18908 89
all 18909
imp 18910 89
imp 18911 89
imp 18905 18912
imp 18913 89
= 184 4648
imp 18915 89
all 18916
imp 18917 89
+ 4653 17
= 2606 18919
imp 18920 89
all 18921
imp 18922 89
imp 18923 89
imp 18918 18924
imp 18925 89
* 904 2687
s 18927
= 7 18928
imp 18929 89
all 18930
imp 18931 89
* 1 18928
+ 18933 5
= 2606 18934
imp 18935 89
all 18936
imp 18937 89
imp 18938 89
imp 18932 18939
imp 18940 89
= 1096 5511
imp 18942 89
all 18943
imp 18944 89
imp 3762 18945
imp 18945 3762
imp 18947 89
imp 18946 18948
imp 18949 89
imp 18950 3774
imp 18951 89
imp 18952 89
imp 3761 18953
imp 18954 89
imp 18941 18955
imp 18926 18956
imp 18914 18957
imp 17952 18958
imp 17937 18959
all 18960
all 18961
all 18962
all 18963
all 18964
imp 18965 89
imp 18899 18966
imp 18967 89
imp 18968 89
imp 7488 18969
imp 18970 89
* 7567 549
s 18972
= 7 18973
imp 18974 89
all 18975
imp 18976 89
* 1 18973
+ 18978 5
= 720 18979
imp 18980 89
all 18981
imp 18982 89
imp 18983 89
imp 18977 18984
imp 18985 89
= 184 872
imp 18987 89
all 18988
imp 18989 89
+ 878 17
= 877 18991
imp 18992 89
all 18993
imp 18994 89
imp 18995 89
imp 18990 18996
imp 18997 89
= 1096 2069
imp 18999 89
all 19000
imp 19001 89
imp 3762 19002
imp 19002 3762
imp 19004 89
imp 19003 19005
imp 19006 89
imp 19007 3774
imp 19008 89
imp 19009 89
imp 3761 19010
imp 19011 89
imp 8549 19012
imp 18998 19013
imp 903 19014
imp 17952 19015
imp 17937 19016
all 19017
all 19018
all 19019
all 19020
all 19021
imp 19022 89
imp 18986 19023
imp 19024 89
imp 19025 89
imp 818 19026
imp 19027 89
= 887 1
= 59 2687
imp 19030 89
all 19031
imp 19032 89
= 59 870
imp 19034 89
all 19035
imp 19036 89
imp 19033 19037
imp 12210 19038
imp 10113 19039
all 19040
all 19041
imp 19029 19042
imp 19028 19043
imp 18971 19044
* 7694 2069
s 19046
= 7344 19047
imp 19048 89
all 19049
imp 19050 89
* 1 19047
+ 19052 870
= 2377 19053
imp 19054 89
all 19055
imp 19056 89
imp 19057 89
imp 19051 19058
imp 19059 89
= 864 7136
imp 19061 89
all 19062
imp 19063 89
= 695 18826
imp 19065 89
all 19066
imp 19067 89
+ 18831 127
= 2687 19069
imp 19070 89
all 19071
imp 19072 89
imp 19073 89
imp 19068 19074
imp 19075 89
* 593 2606
s 19077
= 184 19078
imp 19079 89
all 19080
imp 19081 89
* 1 19078
+ 19083 17
= 2612 19084
imp 19085 89
all 19086
imp 19087 89
imp 19088 89
imp 19082 19089
imp 19090 89
* 904 2606
s 19092
= 7 19093
imp 19094 89
all 19095
imp 19096 89
* 1 19093
+ 19098 5
= 2612 19099
imp 19100 89
all 19101
imp 19102 89
imp 19103 89
imp 19097 19104
imp 19105 89
= 1096 5423
imp 19107 89
all 19108
imp 19109 89
imp 3762 19110
imp 19110 3762
imp 19112 89
imp 19111 19113
imp 19114 89
imp 19115 3774
imp 19116 89
imp 19117 89
imp 3761 19118
imp 19119 89
imp 19106 19120
imp 19091 19121
imp 19076 19122
imp 5808 19123
imp 19064 19124
all 19125
all 19126
all 19127
all 19128
all 19129
imp 19130 89
imp 19060 19131
imp 19132 89
imp 19133 89
imp 7631 19134
imp 19135 89
* 7694 720
s 19137
= 7 19138
imp 19139 89
all 19140
imp 19141 89
* 1 19138
+ 19143 5
= 865 19144
imp 19145 89
all 19146
imp 19147 89
imp 19148 89
imp 19142 19149
imp 19150 89
= 870 4071
imp 19152 89
all 19153
imp 19154 89
imp 19155 89
imp 4069 19156
imp 19157 89
= 184 8333
imp 19159 89
all 19160
imp 19161 89
+ 8338 17
= 2063 19163
imp 19164 89
all 19165
imp 19166 89
imp 19167 89
imp 19162 19168
imp 19169 89
= 7 8363
imp 19171 89
all 19172
imp 19173 89
+ 8368 5
= 2063 19175
imp 19176 89
all 19177
imp 19178 89
imp 19179 89
imp 19174 19180
imp 19181 89
imp 19182 4759
imp 19170 19183
imp 19158 19184
imp 5808 19185
imp 19064 19186
all 19187
all 19188
all 19189
all 19190
all 19191
imp 19192 89
imp 19151 19193
imp 19194 89
imp 19195 89
imp 2182 19196
imp 19197 89
= 894 1
= 59 2606
imp 19200 89
all 19201
imp 19202 89
imp 19203 4803
imp 12423 19204
imp 11360 19205
all 19206
all 19207
imp 19199 19208
imp 19198 19209
imp 19136 19210
all 19211
* 51 2377
s 19213
= 246 19214
imp 19215 89
all 19216
imp 19217 89
* 1 19214
+ 19219 0
= 2588 19220
imp 19221 89
all 19222
imp 19223 89
imp 19224 89
imp 19218 19225
imp 19226 89
* 7801 2377
s 19228
= 7489 19229
imp 19230 89
all 19231
imp 19232 89
* 1 19229
+ 19234 877
= 2588 19235
imp 19236 89
all 19237
imp 19238 89
imp 19239 89
imp 19233 19240
imp 19241 89
= 864 5792
imp 19243 89
all 19244
imp 19245 89
= 695 4648
imp 19247 89
all 19248
imp 19249 89
+ 4653 127
= 2606 19251
imp 19252 89
all 19253
imp 19254 89
imp 19255 89
imp 19250 19256
imp 19257 89
* 593 2612
s 19259
= 184 19260
imp 19261 89
all 19262
imp 19263 89
* 1 19260
+ 19265 17
= 5511 19266
imp 19267 89
all 19268
imp 19269 89
imp 19270 89
imp 19264 19271
imp 19272 89
* 904 2612
s 19274
= 7 19275
imp 19276 89
all 19277
imp 19278 89
* 1 19275
+ 19280 5
= 5511 19281
imp 19282 89
all 19283
imp 19284 89
imp 19285 89
imp 19279 19286
imp 19287 89
= 1096 4940
imp 19289 89
all 19290
imp 19291 89
imp 3762 19292
imp 19292 3762
imp 19294 89
imp 19293 19295
imp 19296 89
imp 19297 3774
imp 19298 89
imp 19299 89
imp 3761 19300
imp 19301 89
imp 19288 19302
imp 19273 19303
imp 19258 19304
imp 10414 19305
imp 19246 19306
all 19307
all 19308
all 19309
all 19310
all 19311
imp 19312 89
imp 19242 19313
imp 19314 89
imp 19315 89
imp 19227 19316
imp 19317 89
* 7801 865
s 19319
= 7 19320
imp 19321 89
all 19322
imp 19323 89
* 1 19320
+ 19325 5
= 887 19326
imp 19327 89
all 19328
imp 19329 89
imp 19330 89
imp 19324 19331
imp 19332 89
imp 4078 4716
imp 10414 19334
imp 19246 19335
all 19336
all 19337
all 19338
all 19339
all 19340
imp 19341 89
imp 19333 19342
imp 19343 89
imp 19344 89
imp 4627 19345
imp 19346 89
= 870 1
= 59 2612
imp 19349 89
all 19350
imp 19351 89
imp 19352 4799
imp 12594 19353
imp 11621 19354
all 19355
all 19356
imp 19348 19357
imp 19347 19358
imp 19318 19359
all 19360
all 19361
* 51 2588
s 19363
= 246 19364
imp 19365 89
all 19366
imp 19367 89
* 1 19364
+ 19369 0
= 2523 19370
imp 19371 89
all 19372
imp 19373 89
imp 19374 89
imp 19368 19375
imp 19376 89
* 7882 2588
s 19378
= 8966 19379
imp 19380 89
all 19381
imp 19382 89
* 1 19379
+ 19384 2063
= 2523 19385
imp 19386 89
all 19387
imp 19388 89
imp 19389 89
imp 19383 19390
imp 19391 89
= 864 5799
imp 19393 89
all 19394
imp 19395 89
= 695 19078
imp 19397 89
all 19398
imp 19399 89
+ 19083 127
= 2612 19401
imp 19402 89
all 19403
imp 19404 89
imp 19405 89
imp 19400 19406
imp 19407 89
* 593 5511
s 19409
= 184 19410
imp 19411 89
all 19412
imp 19413 89
* 1 19410
+ 19415 17
= 5423 19416
imp 19417 89
all 19418
imp 19419 89
imp 19420 89
imp 19414 19421
imp 19422 89
* 904 5511
s 19424
= 7 19425
imp 19426 89
all 19427
imp 19428 89
* 1 19425
+ 19430 5
= 5423 19431
imp 19432 89
all 19433
imp 19434 89
imp 19435 89
imp 19429 19436
imp 19437 89
= 1096 4042
imp 19439 89
all 19440
imp 19441 89
imp 3762 19442
imp 19442 3762
imp 19444 89
imp 19443 19445
imp 19446 89
imp 19447 3774
imp 19448 89
imp 19449 89
imp 3761 19450
imp 19451 89
imp 19438 19452
imp 19423 19453
imp 19408 19454
imp 10712 19455
imp 19396 19456
all 19457
all 19458
all 19459
all 19460
all 19461
imp 19462 89
imp 19392 19463
imp 19464 89
imp 19465 89
imp 19377 19466
imp 19467 89
= 894 4019
imp 19469 89
all 19470
imp 19471 89
imp 19472 89
imp 4017 19473
imp 19474 89
* 7882 142
s 19476
= 7 19477
imp 19478 89
all 19479
imp 19480 89
* 1 19477
+ 19482 5
= 894 19483
imp 19484 89
all 19485
imp 19486 89
imp 19487 89
imp 19481 19488
imp 19489 89
= 2377 4086
imp 19491 89
all 19492
imp 19493 89
imp 19494 89
imp 4084 19495
imp 19496 89
= 2377 4101
imp 19498 89
all 19499
imp 19500 89
imp 19501 89
imp 4099 19502
imp 19503 89
= 1096 2523
imp 19505 89
all 19506
imp 19507 89
imp 3762 19508
imp 19508 3762
imp 19510 89
imp 19509 19511
imp 19512 89
imp 19513 3774
imp 19514 89
imp 19515 89
imp 3761 19516
imp 19517 89
imp 19504 19518
imp 19497 19519
imp 4078 19520
imp 10712 19521
imp 19396 19522
all 19523
all 19524
all 19525
all 19526
all 19527
imp 19528 89
imp 19490 19529
imp 19530 89
imp 19531 89
imp 19475 19532
imp 19533 89
= 877 1
* 183 7136
s 19536
= 7 19537
imp 19538 89
all 19539
imp 19540 89
* 1 19537
+ 19542 5
= 5792 19543
imp 19544 89
all 19545
imp 19546 89
imp 19547 89
imp 19541 19548
imp 19549 89
= 59 5511
imp 19551 89
all 19552
imp 19553 89
imp 19554 18163
imp 19550 19555
imp 11876 19556
all 19557
all 19558
imp 19535 19559
imp 19534 19560
imp 19468 19561
all 19562
all 19563
all 19564
* 5771 2523
s 19566
= 9115 19567
imp 19568 89
all 19569
imp 19570 89
* 1 19567
+ 19572 2069
= 2687 19573
imp 19574 89
all 19575
imp 19576 89
imp 19577 89
imp 19571 19578
imp 19579 89
= 695 19260
imp 19581 89
all 19582
imp 19583 89
+ 19265 127
= 5511 19585
imp 19586 89
all 19587
imp 19588 89
imp 19589 89
imp 19584 19590
imp 19591 89
* 593 5423
s 19593
= 184 19594
imp 19595 89
all 19596
imp 19597 89
* 1 19594
+ 19599 17
= 4940 19600
imp 19601 89
all 19602
imp 19603 89
imp 19604 89
imp 19598 19605
imp 19606 89
* 904 5423
s 19608
= 7 19609
imp 19610 89
all 19611
imp 19612 89
* 1 19609
+ 19614 5
= 4940 19615
imp 19616 89
all 19617
imp 19618 89
imp 19619 89
imp 19613 19620
imp 19621 89
= 1096 4047
imp 19623 89
all 19624
imp 19625 89
imp 3762 19626
imp 19626 3762
imp 19628 89
imp 19627 19629
imp 19630 89
imp 19631 3774
imp 19632 89
imp 19633 89
imp 3761 19634
imp 19635 89
imp 19622 19636
imp 19607 19637
imp 19592 19638
imp 10990 19639
imp 5791 19640
all 19641
all 19642
all 19643
all 19644
all 19645
imp 19646 89
imp 19580 19647
imp 19648 89
imp 19649 89
imp 5484 19650
imp 19651 89
= 1096 2687
imp 19653 89
all 19654
imp 19655 89
imp 3762 19656
imp 19656 3762
imp 19658 89
imp 19657 19659
imp 19660 89
imp 19661 3774
imp 19662 89
imp 19663 89
imp 3761 19664
imp 19665 89
imp 4108 19666
imp 4093 19667
imp 4078 19668
imp 10990 19669
imp 5791 19670
all 19671
all 19672
all 19673
all 19674
all 19675
imp 19676 89
imp 5786 19677
imp 19678 89
imp 19679 89
imp 4026 19680
imp 19681 89
* 183 5792
s 19683
= 7 19684
imp 19685 89
all 19686
imp 19687 89
* 1 19684
+ 19689 5
= 5799 19690
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
imp 19688 19695
imp 19696 89
= 59 5423
imp 19698 89
all 19699
imp 19700 89
imp 19701 18193
imp 19697 19702
imp 12117 19703
all 19704
all 19705
imp 18200 19706
imp 19682 19707
imp 19652 19708
all 19709
all 19710
all 19711
all 19712
* 9498 2687
s 19714
= 3230 19715
imp 19716 89
all 19717
imp 19718 89
* 1 19715
+ 19720 542
= 2606 19721
imp 19722 89
all 19723
imp 19724 89
imp 19725 89
imp 19719 19726
imp 19727 89
= 695 19410
imp 19729 89
all 19730
imp 19731 89
+ 19415 127
= 5423 19733
imp 19734 89
all 19735
imp 19736 89
imp 19737 89
imp 19732 19738
imp 19739 89
* 593 4940
s 19741
= 184 19742
imp 19743 89
all 19744
imp 19745 89
* 1 19742
+ 19747 17
= 4042 19748
imp 19749 89
all 19750
imp 19751 89
imp 19752 89
imp 19746 19753
imp 19754 89
* 904 4940
s 19756
= 7 19757
imp 19758 89
all 19759
imp 19760 89
* 1 19757
+ 19762 5
= 4042 19763
imp 19764 89
all 19765
imp 19766 89
imp 19767 89
imp 19761 19768
imp 19769 89
= 1096 4054
imp 19771 89
all 19772
imp 19773 89
imp 3762 19774
imp 19774 3762
imp 19776 89
imp 19775 19777
imp 19778 89
imp 19779 3774
imp 19780 89
imp 19781 89
imp 3761 19782
imp 19783 89
imp 19770 19784
imp 19755 19785
imp 19740 19786
imp 11288 19787
imp 10399 19788
all 19789
all 19790
all 19791
all 19792
all 19793
imp 19794 89
imp 19728 19795
imp 19796 89
imp 19797 89
imp 6297 19798
imp 19799 89
= 1096 2606
imp 19801 89
all 19802
imp 19803 89
imp 3762 19804
imp 19804 3762
imp 19806 89
imp 19805 19807
imp 19808 89
imp 19809 3774
imp 19810 89
imp 19811 89
imp 3761 19812
imp 19813 89
imp 4108 19814
imp 4093 19815
imp 4078 19816
imp 11288 19817
imp 10399 19818
all 19819
all 19820
all 19821
all 19822
all 19823
imp 19824 89
imp 10395 19825
imp 19826 89
imp 19827 89
imp 4026 19828
imp 19829 89
* 183 5799
s 19831
= 7 19832
imp 19833 89
all 19834
imp 19835 89
* 1 19832
+ 19837 5
= 5787 19838
imp 19839 89
all 19840
imp 19841 89
imp 19842 89
imp 19836 19843
imp 19844 89
= 59 4940
imp 19846 89
all 19847
imp 19848 89
imp 19849 18229
imp 19845 19850
imp 12331 19851
all 19852
all 19853
imp 4776 19854
imp 19830 19855
imp 19800 19856
all 19857
all 19858
all 19859
all 19860
all 19861
* 9634 2606
s 19863
= 3230 19864
imp 19865 89
all 19866
imp 19867 89
* 1 19864
+ 19869 542
= 2612 19870
imp 19871 89
all 19872
imp 19873 89
imp 19874 89
imp 19868 19875
imp 19876 89
= 4940 4666
imp 19878 89
all 19879
imp 19880 89
imp 19881 89
imp 4665 19882
imp 19883 89
= 184 4946
imp 19885 89
all 19886
imp 19887 89
+ 4951 17
= 4047 19889
imp 19890 89
all 19891
imp 19892 89
imp 19893 89
imp 19888 19894
imp 19895 89
* 904 4042
s 19897
= 7 19898
imp 19899 89
all 19900
imp 19901 89
* 1 19898
+ 19903 5
= 4047 19904
imp 19905 89
all 19906
imp 19907 89
imp 19908 89
imp 19902 19909
imp 19910 89
= 1096 5286
imp 19912 89
all 19913
imp 19914 89
imp 3762 19915
imp 19915 3762
imp 19917 89
imp 19916 19918
imp 19919 89
imp 19920 3774
imp 19921 89
imp 19922 89
imp 3761 19923
imp 19924 89
imp 19911 19925
imp 19896 19926
imp 19884 19927
imp 11548 19928
imp 10697 19929
all 19930
all 19931
all 19932
all 19933
all 19934
imp 19935 89
imp 19877 19936
imp 19937 89
imp 19938 89
imp 6483 19939
imp 19940 89
imp 4108 18868
imp 4093 19942
imp 4078 19943
imp 11548 19944
imp 10697 19945
all 19946
all 19947
all 19948
all 19949
all 19950
imp 19951 89
imp 10693 19952
imp 19953 89
imp 19954 89
imp 4026 19955
imp 19956 89
= 184 5799
imp 19958 89
all 19959
imp 19960 89
* 183 5787
s 19962
= 7 19963
imp 19964 89
all 19965
imp 19966 89
* 1 19963
+ 19968 5
= 9503 19969
imp 19970 89
all 19971
imp 19972 89
imp 19973 89
imp 19967 19974
imp 19975 89
= 59 4042
imp 19977 89
all 19978
imp 19979 89
imp 19980 18233
imp 19976 19981
imp 19961 19982
all 19983
all 19984
imp 4776 19985
imp 19957 19986
imp 19941 19987
all 19988
all 19989
all 19990
all 19991
all 19992
all 19993
* 10956 2612
s 19995
= 3230 19996
imp 19997 89
all 19998
imp 19999 89
* 1 19996
+ 20001 542
= 5511 20002
imp 20003 89
all 20004
imp 20005 89
imp 20006 89
imp 20000 20007
imp 20008 89
= 184 4049
imp 20010 89
all 20011
imp 20012 89
+ 4055 17
= 4054 20014
imp 20015 89
all 20016
imp 20017 89
imp 20018 89
imp 20013 20019
imp 20020 89
* 904 4047
s 20022
= 7 20023
imp 20024 89
all 20025
imp 20026 89
* 1 20023
+ 20028 5
= 4054 20029
imp 20030 89
all 20031
imp 20032 89
imp 20033 89
imp 20027 20034
imp 20035 89
= 1096 5377
imp 20037 89
all 20038
imp 20039 89
imp 3762 20040
imp 20040 3762
imp 20042 89
imp 20041 20043
imp 20044 89
imp 20045 3774
imp 20046 89
imp 20047 89
imp 3761 20048
imp 20049 89
imp 20036 20050
imp 20021 20051
imp 4673 20052
imp 11806 20053
imp 10975 20054
all 20055
all 20056
all 20057
all 20058
all 20059
imp 20060 89
imp 20009 20061
imp 20062 89
imp 20063 89
imp 6647 20064
imp 20065 89
imp 4108 18955
imp 4093 20067
imp 4078 20068
imp 11806 20069
imp 10975 20070
all 20071
all 20072
all 20073
all 20074
all 20075
imp 20076 89
imp 10971 20077
imp 20078 89
imp 20079 89
imp 4026 20080
imp 20081 89
= 184 5787
imp 20083 89
all 20084
imp 20085 89
* 183 9503
s 20087
= 7 20088
imp 20089 89
all 20090
imp 20091 89
* 1 20088
+ 20093 5
= 9639 20094
imp 20095 89
all 20096
imp 20097 89
imp 20098 89
imp 20092 20099
imp 20100 89
= 59 4047
imp 20102 89
all 20103
imp 20104 89
imp 20105 19033
imp 20101 20106
imp 20086 20107
all 20108
all 20109
imp 4776 20110
imp 20082 20111
imp 20066 20112
all 20113
all 20114
all 20115
all 20116
all 20117
all 20118
all 20119
= 5423 4620
imp 20121 89
all 20122
imp 20123 89
imp 20124 89
imp 4618 20125
imp 20126 89
* 11253 865
s 20128
= 3230 20129
imp 20130 89
all 20131
imp 20132 89
* 1 20129
+ 20134 542
= 5423 20135
imp 20136 89
all 20137
imp 20138 89
imp 20139 89
imp 20133 20140
imp 20141 89
= 5286 4678
imp 20143 89
all 20144
imp 20145 89
imp 20146 89
imp 4677 20147
imp 20148 89
= 5286 4693
imp 20150 89
all 20151
imp 20152 89
imp 20153 89
imp 4691 20154
imp 20155 89
= 1096 5536
imp 20157 89
all 20158
imp 20159 89
imp 3762 20160
imp 20160 3762
imp 20162 89
imp 20161 20163
imp 20164 89
imp 20165 3774
imp 20166 89
imp 20167 89
imp 3761 20168
imp 20169 89
imp 20156 20170
imp 20149 20171
imp 4673 20172
imp 12046 20173
imp 11273 20174
all 20175
all 20176
all 20177
all 20178
all 20179
imp 20180 89
imp 20142 20181
imp 20182 89
imp 20183 89
imp 20127 20184
imp 20185 89
imp 4108 19120
imp 4093 20187
imp 4078 20188
imp 12046 20189
imp 11273 20190
all 20191
all 20192
all 20193
all 20194
all 20195
imp 20196 89
imp 11268 20197
imp 20198 89
imp 20199 89
imp 4026 20200
imp 20201 89
= 184 9503
imp 20203 89
all 20204
imp 20205 89
* 183 9639
s 20207
= 7 20208
imp 20209 89
all 20210
imp 20211 89
* 1 20208
+ 20213 5
= 9714 20214
imp 20215 89
all 20216
imp 20217 89
imp 20218 89
imp 20212 20219
imp 20220 89
= 59 4054
imp 20222 89
all 20223
imp 20224 89
imp 20225 19203
imp 20221 20226
imp 20206 20227
all 20228
all 20229
imp 4776 20230
imp 20202 20231
imp 20186 20232
all 20233
all 20234
all 20235
all 20236
all 20237
all 20238
all 20239
all 20240
* 11513 865
s 20242
= 3230 20243
imp 20244 89
all 20245
imp 20246 89
* 1 20243
+ 20248 542
= 887 20249
imp 20250 89
all 20251
imp 20252 89
imp 20253 89
imp 20247 20254
imp 20255 89
= 1096 5980
imp 20257 89
all 20258
imp 20259 89
imp 3762 20260
imp 20260 3762
imp 20262 89
imp 20261 20263
imp 20264 89
imp 20265 3774
imp 20266 89
imp 20267 89
imp 3761 20268
imp 20269 89
imp 4700 20270
imp 4685 20271
imp 4673 20272
imp 12259 20273
imp 11533 20274
all 20275
all 20276
all 20277
all 20278
all 20279
imp 20280 89
imp 20256 20281
imp 20282 89
imp 20283 89
imp 4627 20284
imp 20285 89
imp 4108 19302
imp 4093 20287
imp 4078 20288
imp 12259 20289
imp 11533 20290
all 20291
all 20292
all 20293
all 20294
all 20295
imp 20296 89
imp 11528 20297
imp 20298 89
imp 20299 89
imp 4026 20300
imp 20301 89
= 184 9639
imp 20303 89
all 20304
imp 20305 89
* 183 9714
s 20307
= 7 20308
imp 20309 89
all 20310
imp 20311 89
* 1 20308
+ 20313 5
= 11269 20314
imp 20315 89
all 20316
imp 20317 89
imp 20318 89
imp 20312 20319
imp 20320 89
= 59 5286
imp 20322 89
all 20323
imp 20324 89
imp 20325 19352
imp 20321 20326
imp 20306 20327
all 20328
all 20329
imp 4776 20330
imp 20302 20331
imp 20286 20332
all 20333
all 20334
all 20335
all 20336
all 20337
all 20338
all 20339
all 20340
all 20341
* 11771 865
s 20343
= 3230 20344
imp 20345 89
all 20346
imp 20347 89
* 1 20344
+ 20349 542
= 887 20350
imp 20351 89
all 20352
imp 20353 89
imp 20354 89
imp 20348 20355
imp 20356 89
= 1096 6534
imp 20358 89
all 20359
imp 20360 89
imp 3762 20361
imp 20361 3762
imp 20363 89
imp 20362 20364
imp 20365 89
imp 20366 3774
imp 20367 89
imp 20368 89
imp 3761 20369
imp 20370 89
imp 4700 20371
imp 4685 20372
imp 4673 20373
imp 12472 20374
imp 11791 20375
all 20376
all 20377
all 20378
all 20379
all 20380
imp 20381 89
imp 20357 20382
imp 20383 89
imp 20384 89
imp 4627 20385
imp 20386 89
imp 12472 4762
imp 11791 20388
all 20389
all 20390
all 20391
all 20392
all 20393
imp 20394 89
imp 11786 20395
imp 20396 89
imp 20397 89
imp 4026 20398
imp 20399 89
= 184 9714
imp 20401 89
all 20402
imp 20403 89
* 183 11269
s 20405
= 7 20406
imp 20407 89
all 20408
imp 20409 89
* 1 20406
+ 20411 5
= 11529 20412
imp 20413 89
all 20414
imp 20415 89
imp 20416 89
imp 20410 20417
imp 20418 89
= 59 5377
imp 20420 89
all 20421
imp 20422 89
imp 20423 4803
imp 20419 20424
imp 20404 20425
all 20426
all 20427
imp 4776 20428
imp 20400 20429
imp 20387 20430
all 20431
all 20432
all 20433
all 20434
all 20435
all 20436
all 20437
all 20438
all 20439
all 20440
* 12011 865
s 20442
= 3230 20443
imp 20444 89
all 20445
imp 20446 89
* 1 20443
+ 20448 542
= 887 20449
imp 20450 89
all 20451
imp 20452 89
imp 20453 89
imp 20447 20454
imp 20455 89
imp 12622 4717
imp 12031 20457
all 20458
all 20459
all 20460
all 20461
all 20462
imp 20463 89
imp 20456 20464
imp 20465 89
imp 20466 89
imp 4627 20467
imp 20468 89
imp 12622 4762
imp 12031 20470
all 20471
all 20472
all 20473
all 20474
all 20475
imp 20476 89
imp 12026 20477
imp 20478 89
imp 20479 89
imp 4026 20480
imp 20481 89
= 184 11269
imp 20483 89
all 20484
imp 20485 89
* 183 11529
s 20487
= 7 20488
imp 20489 89
all 20490
imp 20491 89
* 1 20488
+ 20493 5
= 11787 20494
imp 20495 89
all 20496
imp 20497 89
imp 20498 89
imp 20492 20499
imp 20500 89
imp 20501 4804
imp 20486 20502
all 20503
all 20504
imp 4776 20505
imp 20482 20506
imp 20469 20507
all 20508
all 20509
all 20510
all 20511
all 20512
all 20513
all 20514
all 20515
all 20516
all 20517
all 20518
* 593 12453
s 20520
= 592 20521
imp 20522 89
all 20523
imp 20524 89
* 1 20521
+ 20526 142
= 12742 20527
imp 20528 89
all 20529
imp 20530 89
imp 20531 89
imp 20525 20532
imp 20533 89
imp 20534 4717
imp 4646 20535
all 20536
all 20537
all 20538
all 20539
all 20540
imp 20541 89
imp 4642 20542
imp 20543 89
imp 20544 89
imp 4627 20545
imp 20546 89
imp 20534 4762
imp 4646 20548
all 20549
all 20550
all 20551
all 20552
all 20553
imp 20554 89
imp 4745 20555
imp 20556 89
imp 20557 89
imp 4026 20558
imp 20559 89
* 183 11787
s 20561
= 7 20562
imp 20563 89
all 20564
imp 20565 89
* 1 20562
+ 20567 5
= 12027 20568
imp 20569 89
all 20570
imp 20571 89
imp 20572 89
imp 20566 20573
imp 20574 89
imp 20575 4804
imp 4780 20576
all 20577
all 20578
imp 4776 20579
imp 20560 20580
imp 20547 20581
all 20582
all 20583
all 20584
all 20585
all 20586
all 20587
all 20588
all 20589
all 20590
all 20591
all 20592
all 20593
v n51
= 20595 4654
imp 20596 89
all 20597
imp 20598 89
imp 20599 89
imp 4652 20600
imp 20601 89
imp 20602 4717
imp 4646 20603
all 20604
all 20605
all 20606
all 20607
all 20608
imp 20609 89
imp 4642 20610
imp 20611 89
imp 20612 89
imp 4627 20613
imp 20614 89
imp 20602 4762
imp 4646 20616
all 20617
all 20618
all 20619
all 20620
all 20621
imp 20622 89
imp 4745 20623
imp 20624 89
imp 20625 89
imp 4026 20626
imp 20627 89
= 12240 4788
imp 20629 89
all 20630
imp 20631 89
imp 20632 89
imp 4786 20633
imp 20634 89
imp 20635 4804
imp 4780 20636
all 20637
all 20638
imp 4776 20639
imp 20628 20640
imp 20615 20641
all 20642
all 20643
all 20644
all 20645
all 20646
all 20647
all 20648
all 20649
all 20650
all 20651
all 20652
all 20653
all 20654
spec 4825 5980 6058
spec 20655 5536 20656
spec 20594 5377 20657
spec 20519 2069 20658
spec 20441 720 20659
spec 20342 877 20660
spec 20241 870 20661
spec 20120 894 20662
spec 19994 887 20663
spec 19862 865 20664
spec 19713 542 20665
spec 19565 394 20666
spec 19362 142 20667
spec 19212 127 20668
spec 19045 17 20669
mp 18884 20670 6058
mp 18797 20671 6058
= 2063 549
imp 20673 89
imp 18728 20674
* 865 4047
+ 20676 2063
* 17 4047
+ 20678 549
= 20677 20679
= 14903 4054
imp 20681 89
all 20682
imp 20683 89
= 9115 4054
imp 20685 89
all 20686
imp 20687 89
= 15706 5
imp 20689 89
all 20690
imp 20691 89
= 8001 5
imp 20693 89
all 20694
imp 20695 89
* 887 1
+ 20697 2069
+ 268 720
= 20698 20699
= 887 127
= 2069 720
imp 20702 89
imp 20701 20703
imp 20704 89
imp 20700 20705
imp 20696 20706
imp 20692 20707
= 5485 5
imp 20709 89
all 20710
imp 20711 89
* 894 1
+ 20713 2377
+ 1096 5
= 20714 20715
= 894 142
= 2377 5
imp 20718 89
imp 20717 20719
imp 20720 89
imp 20716 20721
imp 201 20722
imp 20712 20723
all 20724
= 6298 5
imp 20726 89
all 20727
imp 20728 89
* 870 1
+ 20730 2588
= 20731 1176
= 870 17
= 2588 5
imp 20734 89
imp 20733 20735
imp 20736 89
imp 20732 20737
imp 201 20738
imp 20729 20739
all 20740
all 20741
* 877 1
+ 20743 127
= 20744 1176
= 877 17
imp 20746 4199
imp 20747 89
imp 20745 20748
imp 201 20749
imp 4195 20750
all 20751
all 20752
all 20753
spec 4208 865 6058
spec 20754 2063 20755
spec 20742 17 20756
spec 20725 549 20757
spec 20708 4047 20758
* 4054 4054
+ 20760 1
= 20761 5286
imp 20762 89
all 20763
imp 20764 89
* 5387 5387
= 11058 20766
imp 20767 89
all 20768
imp 20769 89
imp 20770 89
imp 20765 20771
imp 20772 89
= 2524 5286
imp 20774 89
all 20775
imp 20776 89
= 18280 2588
= 246 2377
imp 20779 89
all 20780
imp 20781 89
= 246 2588
imp 20783 89
all 20784
imp 20785 89
* 2318 2318
* 20787 2377
= 20788 2523
= 2688 5377
imp 20790 89
all 20791
imp 20792 89
= 3161 5377
imp 20794 89
all 20795
imp 20796 89
= 11364 3166
imp 20798 89
all 20799
imp 20800 89
imp 20801 89
imp 20797 20802
imp 20803 89
imp 20804 20692
imp 20793 20805
imp 20789 20806
imp 20786 20807
= 246 2523
imp 20809 89
all 20810
imp 20811 89
* 15485 15485
* 20813 2588
= 20814 2687
= 6179 17
imp 20816 89
all 20817
imp 20818 89
imp 3855 20712
imp 20819 20820
imp 20815 20821
imp 20812 20822
all 20823
= 246 2687
imp 20825 89
all 20826
imp 20827 89
* 2589 2589
* 20829 2523
= 20830 17
imp 3855 20729
imp 132 20832
imp 20831 20833
imp 20828 20834
all 20835
all 20836
* 2682 2682
* 20838 127
= 20839 17
= 6484 5
imp 20841 89
all 20842
imp 20843 89
imp 3855 20844
imp 132 20845
imp 20840 20846
imp 389 20847
all 20848
all 20849
all 20850
spec 3867 2064 6058
spec 20851 2069 20852
spec 20837 2588 20853
spec 20824 4054 20854
spec 20808 4047 20855
mp 20782 20856 6058
mp 20778 20857 6058
mp 20777 20858 6058
mp 20773 20859 6058
mp 20688 20759 20860
= 6079 5286
imp 20862 89
all 20863
imp 20864 89
* 14904 720
= 20866 2377
= 246 865
imp 20868 89
all 20869
imp 20870 89
= 246 887
imp 20872 89
all 20873
imp 20874 89
* 15115 865
= 20876 2588
= 2524 5377
imp 20878 89
all 20879
imp 20880 89
imp 20804 20696
imp 20881 20882
imp 20877 20883
imp 20875 20884
= 246 894
imp 20886 89
all 20887
imp 20888 89
* 15317 887
= 20890 2523
= 2688 17
imp 20892 89
all 20893
imp 20894 89
= 2473 5
imp 20896 89
all 20897
imp 20898 89
imp 3855 20899
imp 20895 20900
imp 20891 20901
imp 20889 20902
all 20903
= 246 870
imp 20905 89
all 20906
imp 20907 89
* 15519 894
= 20909 17
= 3876 5
imp 20911 89
all 20912
imp 20913 89
imp 3855 20914
imp 132 20915
imp 20910 20916
imp 20908 20917
all 20918
all 20919
* 15740 127
= 20921 17
= 7344 5
imp 20923 89
all 20924
imp 20925 89
imp 3855 20926
imp 132 20927
imp 20922 20928
imp 389 20929
all 20930
all 20931
all 20932
spec 3867 1940 6058
spec 20933 720 20934
spec 20920 2377 20935
spec 20904 4054 20936
spec 20885 4047 20937
mp 20871 20938 6058
mp 20867 20939 6058
mp 20865 20940 6058
mp 20773 20941 6058
mp 20684 20861 20942
* 887 4054
+ 20944 2069
= 20945 1
= 1 2687
refl 2523
law 20948
subst 20947 2523 20677 6058 20949
subst 20946 2523 20679 6058 20950
mp 20680 20943 20951
mp 18728 6058 6058
intro 20953
intro 20954
mp 20675 20952 20955
intro 20956
dne 20957
mp 18728 20672 20958
spec 18727 1 20959
spec 18719 5 20960
mp 5540 20961 6058
mp 11685 20962 6058
mp 18257 20963 6058
intro 20964
mp 11685 6058 6058
intro 20966
intro 20967
mp 18213 6058 20968
intro 20969
dne 20970
mp 11685 20965 20971
intro 20972
mp 5540 6058 6058
intro 20974
intro 20975
mp 18213 6058 20976
intro 20977
dne 20978
mp 5540 20973 20979
intro 20980
mp 18214 20981 6058
mp 18712 6058 20982
intro 20983
gen 20984
mp 18216 18708 20985
intro 20986
dne 20987
intro 20988
intro 20989
gen 20990
mp 18169 18212 20991
imp 18229 5636
imp 1722 20993
= 2069 0
imp 20995 89
all 20994
imp 20997 89
imp 20996 20998
mp 20997 6058 6058
intro 21000
intro 21001
mp 20999 6058 21002
intro 21003
dne 21004
spec 20994 1 21005
mp 1722 21006 6058
= 14298 2377
imp 21008 89
all 21009
imp 21010 89
* 865 1
= 21012 5
imp 21013 89
all 21014
imp 21015 89
imp 21016 1091
imp 18712 21017
spec 4242 549 18265
spec 21018 2069 21019
mp 18159 21020 6058
* 549 3911
= 21022 2069
spec 21009 3911 6058
* 720 14904
= 21025 1
* 3911 549
* 542 549
* 542 21028
+ 21028 549
+ 21028 21030
+ 21029 21031
= 1 20866
= 20866 1
+ 542 3905
+ 542 21035
+ 51 21036
* 21037 549
+ 549 14897
+ 549 21039
+ 51 21040
* 21041 720
= 21042 1
+ 21028 21028
+ 21029 21044
+ 549 21045
* 549 720
* 549 21047
+ 21047 21047
+ 21048 21049
+ 720 21050
= 21051 1
+ 549 21044
+ 21029 21053
+ 720 21049
+ 21048 21055
+ 21048 1
= 21056 21057
= 21055 1
+ 549 21028
+ 21028 21060
+ 720 21047
+ 21047 21062
+ 21047 1
= 21063 21064
+ 1 720
= 12878 21066
spec 15 549 6058
spec 21067 21028 21068
refl 21061
law 21070
subst 21065 21060 21030 21069 21071
+ 720 21064
+ 21047 12878
= 21073 21074
+ 865 8
+ 5 12899
= 21076 21077
all 21078
spec 34 549 6058
spec 21079 21028 21080
spec 21075 21028 21081
subst 21059 21061 21031 21072 21082
refl 21054
law 21084
subst 21058 21053 21031 21083 21085
+ 720 21057
+ 21048 12878
= 21087 21088
spec 21079 21029 21080
spec 21089 21044 21090
subst 21052 21054 21032 21086 21091
* 21036 549
+ 804 21093
* 21040 720
+ 2168 21095
= 21096 1
+ 549 21093
+ 720 21095
= 21099 12878
= 21095 1
+ 21029 21028
+ 21028 21102
+ 21047 21057
+ 21048 21064
= 21104 21105
* 720 865
+ 21107 8
+ 21107 1
+ 5 21109
= 21108 21110
all 21111
spec 34 21028 6058
spec 21112 21029 21113
spec 21106 21028 21114
* 21035 549
+ 21028 21116
* 21039 720
+ 21047 21118
= 21119 21064
= 21118 1
+ 21028 21029
+ 1 21047
= 21064 21123
spec 15 21028 6058
spec 21124 21029 21125
* 3905 549
+ 21028 21127
* 14897 720
+ 21047 21129
= 21130 21064
* 14897 1
* 549 14279
= 21132 21133
* 14297 1
* 720 59
= 21135 21136
all 21137
spec 86 542 6058
spec 21138 542 21139
spec 21134 549 21140
refl 21128
law 21142
subst 21131 21127 21029 21141 21143
* 21039 1
+ 14279 21132
= 21145 21146
spec 14418 3905 14419
spec 21147 549 21148
subst 21121 21128 21122 21144 21149
subst 21121 21122 21102 21126 21150
refl 21117
law 21152
subst 21120 21116 21102 21151 21153
* 21040 1
+ 14279 21145
= 21155 21156
spec 14418 21035 14419
spec 21157 549 21158
subst 21101 21117 21103 21154 21159
subst 21101 21103 21045 21115 21160
refl 21098
law 21162
subst 21100 21093 21045 21161 21163
+ 1 21095
= 21096 21165
spec 56 549 6058
refl 21094
law 21168
subst 21166 804 549 21167 21169
subst 21097 21098 21046 21164 21170
* 21041 1
+ 55 21155
= 21172 21173
spec 18436 21036 18437
spec 21174 549 21175
subst 21043 21094 21046 21171 21176
subst 21043 21046 21032 21092 21177
* 1 720
= 20866 21179
= 14904 1
+ 51 542
* 21182 21182
+ 51 549
* 21184 21184
= 21185 1
+ 21182 21035
+ 21184 1
+ 51 12873
= 21188 21189
spec 13498 542 13499
spec 21190 21035 21191
* 51 21182
* 542 21182
+ 21193 21194
* 51 21184
* 549 21184
+ 21196 21197
= 21198 1
+ 21182 21194
+ 21184 21197
= 21201 21188
= 21197 1
* 542 51
+ 21204 3905
* 549 51
+ 21206 14897
+ 1 14897
= 21207 21208
spec 53 542 6058
refl 21205
law 21211
subst 21209 21204 542 21210 21212
* 549 246
+ 21206 14279
= 21214 21215
spec 14301 51 14302
spec 21216 542 21217
subst 21203 21205 21035 21213 21218
refl 21200
law 21220
subst 21202 21194 21035 21219 21221
+ 1 21197
= 21198 21223
= 21196 1
+ 4251 1487
+ 4251 804
= 21227 1
+ 51 1487
+ 51 804
= 21230 246
spec 56 542 6058
refl 21229
law 21233
subst 21231 1487 542 21232 21234
+ 1 804
= 21227 21236
refl 21226
law 21238
subst 21237 4251 51 18505 21239
subst 21228 21229 21182 21235 21240
spec 18512 542 18518
subst 21225 21226 21182 21241 21242
refl 21195
law 21244
subst 21224 21193 21182 21243 21245
subst 21199 21200 21187 21222 21246
* 21184 1
+ 55 14279
= 21248 21249
spec 18436 542 18437
spec 21250 21182 21251
subst 21186 21195 21187 21247 21252
subst 21186 21187 21037 21192 21253
* 21182 1780
* 21184 1940
= 21256 21248
= 1940 1
+ 542 51
+ 1 549
= 12873 21260
spec 15 542 6058
spec 21261 51 21262
+ 549 51
= 1 21264
= 21264 1
+ 542 0
s 21267
+ 549 0
s 21269
= 21270 208
add0 542
law 21272
refl 21268
law 21274
subst 21271 21267 542 21273 21275
addS 542 0
law 21277
subst 21266 21268 1780 21276 21278
refl 21259
law 21280
subst 21265 21259 1780 21279 21281
subst 21258 21259 21182 21263 21282
refl 21255
law 21284
subst 21257 1780 21182 21283 21285
* 1 1940
= 14904 21287
refl 3911
law 21289
subst 21288 1780 21182 21283 21290
subst 21181 21255 21183 21286 21291
subst 21181 21183 21037 21254 21292
refl 21027
law 21294
subst 21180 3911 21037 21293 21295
subst 21034 21038 21032 21178 21296
subst 21033 21027 21032 21297 21295
* 549 21037
* 720 21041
= 21300 1
* 549 21036
+ 21206 21302
* 720 51
* 720 21040
+ 21304 21305
= 21306 1
+ 549 21302
+ 720 21305
= 21309 12878
= 21305 1
* 549 542
* 549 21035
+ 21312 21313
* 720 549
* 720 21039
+ 21315 21316
= 21317 1
+ 21028 21313
+ 21047 21316
= 21320 21064
= 21316 1
* 549 3905
+ 21312 21323
* 720 14897
+ 21315 21325
= 21326 1
+ 21028 21323
+ 21047 21325
= 21329 21064
= 21325 1
* 542 21312
* 549 21315
= 21333 14279
= 14298 21179
spec 66 549 6058
spec 21335 542 21336
refl 21332
law 21338
subst 21334 21312 21028 21337 21339
* 21028 542
* 21047 1
* 549 14298
= 21342 21343
spec 21138 549 21139
spec 21344 542 21345
* 21312 542
* 21315 549
= 21348 14280
refl 21347
law 21350
subst 21349 21312 21028 21337 21351
= 1 21348
* 21315 1
* 720 14279
= 21354 21355
* 865 5
* 21357 1
* 865 59
= 21358 21359
all 21360
spec 86 549 6058
spec 21361 542 21362
spec 21356 542 21363
subst 21353 21347 21323 21364 21351
subst 21331 21347 21341 21352 21365
subst 21331 21341 21332 21346 21366
subst 21331 21332 21029 21340 21367
refl 21328
law 21369
subst 21330 21323 21029 21368 21370
+ 1 21325
= 21326 21372
refl 21324
law 21374
subst 21373 21312 21028 21337 21375
subst 21327 21328 21122 21371 21376
* 720 12873
+ 21315 14298
= 21378 21379
* 865 8
+ 21357 21012
= 21381 21382
all 21383
spec 74 549 6058
spec 21384 542 21385
spec 21380 3905 21386
subst 21322 21324 21122 21377 21387
subst 21322 21122 21102 21126 21388
refl 21319
law 21390
subst 21321 21313 21102 21389 21391
+ 1 21316
= 21317 21393
refl 21314
law 21395
subst 21394 21312 21028 21337 21396
subst 21318 21319 21103 21392 21397
spec 21380 21035 21386
subst 21311 21314 21103 21398 21399
subst 21311 21103 21045 21115 21400
refl 21308
law 21402
subst 21310 21302 21045 21401 21403
+ 1 21305
= 21306 21405
spec 53 549 6058
refl 21303
law 21408
subst 21406 21206 549 21407 21409
subst 21307 21308 21046 21404 21410
* 720 246
+ 21304 14298
= 21412 21413
spec 21384 51 21385
spec 21414 21036 21415
subst 21301 21303 21046 21411 21416
subst 21301 21046 21032 21092 21417
= 21025 14298
refl 21022
law 21420
subst 21419 3911 21037 21293 21421
subst 21026 21299 21032 21418 21422
subst 21026 21032 21027 21298 21423
subst 21026 21027 2069 6058 21424
mp 21023 21024 21425
intro 21426
mp 21011 21021 21427
mp 18193 21007 21428
mp 5290 18225 21429
imp 18716 18229
imp 11728 21431
imp 9928 21432
imp 18723 18233
imp 11972 21434
imp 10025 21435
all 21436
= 17 865
= 592 18973
imp 21439 89
all 21440
imp 21441 89
+ 18978 142
= 720 21443
imp 21444 89
all 21445
imp 21446 89
imp 21447 89
imp 21442 21448
imp 21449 89
imp 21450 19023
imp 21451 89
imp 21452 89
imp 818 21453
imp 21454 89
= 7 18886
imp 21456 89
all 21457
imp 21458 89
+ 18891 5
= 2069 21460
imp 21461 89
all 21462
imp 21463 89
imp 21464 89
imp 21459 21465
imp 21466 89
imp 21467 18966
imp 21468 89
imp 21469 89
imp 7488 21470
imp 21471 89
= 127 1
imp 19037 19033
imp 12210 21474
imp 10113 21475
all 21476
all 21477
imp 21473 21478
imp 21472 21479
imp 21455 21480
= 864 19138
imp 21482 89
all 21483
imp 21484 89
+ 19143 394
= 865 21486
imp 21487 89
all 21488
imp 21489 89
imp 21490 89
imp 21485 21491
imp 21492 89
imp 8361 19184
imp 5808 21494
imp 19064 21495
all 21496
all 21497
all 21498
all 21499
all 21500
imp 21501 89
imp 21493 21502
imp 21503 89
imp 21504 89
imp 2182 21505
imp 21506 89
= 7 19047
imp 21508 89
all 21509
imp 21510 89
+ 19052 5
= 2377 21512
imp 21513 89
all 21514
imp 21515 89
imp 21516 89
imp 21511 21517
imp 21518 89
= 2687 4071
imp 21520 89
all 21521
imp 21522 89
imp 21523 89
imp 4069 21524
imp 21525 89
imp 21526 19122
imp 5808 21527
imp 19064 21528
all 21529
all 21530
all 21531
all 21532
all 21533
imp 21534 89
imp 21519 21535
imp 21536 89
imp 21537 89
imp 7631 21538
imp 21539 89
= 142 1
imp 4803 19203
imp 12423 21542
imp 11360 21543
all 21544
all 21545
imp 21541 21546
imp 21540 21547
imp 21507 21548
all 21549
= 3230 19320
imp 21551 89
all 21552
imp 21553 89
+ 19325 542
= 887 21555
imp 21556 89
all 21557
imp 21558 89
imp 21559 89
imp 21554 21560
imp 21561 89
imp 10414 4717
imp 19246 21563
all 21564
all 21565
all 21566
all 21567
all 21568
imp 21569 89
imp 21562 21570
imp 21571 89
imp 21572 89
imp 4627 21573
imp 21574 89
= 7 19229
imp 21576 89
all 21577
imp 21578 89
+ 19234 5
= 2588 21580
imp 21581 89
all 21582
imp 21583 89
imp 21584 89
imp 21579 21585
imp 21586 89
imp 4078 19304
imp 10414 21588
imp 19246 21589
all 21590
all 21591
all 21592
all 21593
all 21594
imp 21595 89
imp 21587 21596
imp 21597 89
imp 21598 89
imp 19227 21599
imp 21600 89
imp 4799 19352
imp 12594 21602
imp 11621 21603
all 21604
all 21605
imp 4776 21606
imp 21601 21607
imp 21575 21608
all 21609
all 21610
= 246 8655
imp 21612 89
all 21613
imp 21614 89
+ 8660 0
= 894 21616
imp 21617 89
all 21618
imp 21619 89
imp 21620 89
imp 21615 21621
imp 21622 89
* 7882 887
s 21624
= 2183 21625
imp 21626 89
all 21627
imp 21628 89
* 1 21625
+ 21630 549
= 894 21631
imp 21632 89
all 21633
imp 21634 89
imp 21635 89
imp 21629 21636
imp 21637 89
= 695 8333
imp 21639 89
all 21640
imp 21641 89
+ 8338 127
= 2063 21643
imp 21644 89
all 21645
imp 21646 89
imp 21647 89
imp 21642 21648
imp 21649 89
= 184 8711
imp 21651 89
all 21652
imp 21653 89
+ 8716 17
= 2377 21655
imp 21656 89
all 21657
imp 21658 89
imp 21659 89
imp 21654 21660
imp 21661 89
= 7 8733
imp 21663 89
all 21664
imp 21665 89
+ 8738 5
= 2377 21667
imp 21668 89
all 21669
imp 21670 89
imp 21671 89
imp 21666 21672
imp 21673 89
imp 21674 19518
imp 21662 21675
imp 21650 21676
imp 10712 21677
imp 19396 21678
all 21679
all 21680
all 21681
all 21682
all 21683
imp 21684 89
imp 21638 21685
imp 21686 89
imp 21687 89
imp 21623 21688
imp 21689 89
= 2523 4019
imp 21691 89
all 21692
imp 21693 89
imp 21694 89
imp 4017 21695
imp 21696 89
= 2523 19483
imp 21698 89
all 21699
imp 21700 89
imp 21701 89
imp 19481 21702
imp 21703 89
= 5423 4086
imp 21705 89
all 21706
imp 21707 89
imp 21708 89
imp 4084 21709
imp 21710 89
= 5423 4101
imp 21712 89
all 21713
imp 21714 89
imp 21715 89
imp 4099 21716
imp 21717 89
imp 21718 19452
imp 21711 21719
imp 4078 21720
imp 10712 21721
imp 19396 21722
all 21723
all 21724
all 21725
all 21726
all 21727
imp 21728 89
imp 21704 21729
imp 21730 89
imp 21731 89
imp 21697 21732
imp 21733 89
= 542 1
imp 18163 19554
imp 19550 21736
imp 11876 21737
all 21738
all 21739
imp 21735 21740
imp 21734 21741
imp 21690 21742
all 21743
all 21744
all 21745
* 5771 894
s 21747
= 14903 21748
imp 21749 89
all 21750
imp 21751 89
* 1 21748
+ 21753 720
= 870 21754
imp 21755 89
all 21756
imp 21757 89
imp 21758 89
imp 21752 21759
imp 21760 89
= 695 3732
imp 21762 89
all 21763
imp 21764 89
+ 3737 127
= 2069 21766
imp 21767 89
all 21768
imp 21769 89
imp 21770 89
imp 21765 21771
imp 21772 89
= 184 8891
imp 21774 89
all 21775
imp 21776 89
+ 8896 17
= 2588 21778
imp 21779 89
all 21780
imp 21781 89
imp 21782 89
imp 21777 21783
imp 21784 89
= 7 8906
imp 21786 89
all 21787
imp 21788 89
+ 8911 5
= 2588 21790
imp 21791 89
all 21792
imp 21793 89
imp 21794 89
imp 21789 21795
imp 21796 89
imp 21797 19666
imp 21785 21798
imp 21773 21799
imp 10990 21800
imp 5791 21801
all 21802
all 21803
all 21804
all 21805
all 21806
imp 21807 89
imp 21761 21808
imp 21809 89
imp 21810 89
imp 2472 21811
imp 21812 89
imp 4108 19636
imp 4093 21814
imp 4078 21815
imp 10990 21816
imp 5791 21817
all 21818
all 21819
all 21820
all 21821
all 21822
imp 21823 89
imp 5786 21824
imp 21825 89
imp 21826 89
imp 4026 21827
imp 21828 89
= 549 1
imp 18193 19701
imp 19697 21831
imp 12117 21832
all 21833
all 21834
imp 21830 21835
imp 21829 21836
imp 21813 21837
all 21838
all 21839
all 21840
all 21841
* 9498 870
s 21843
= 3230 21844
imp 21845 89
all 21846
imp 21847 89
* 1 21844
+ 21849 542
= 877 21850
imp 21851 89
all 21852
imp 21853 89
imp 21854 89
imp 21848 21855
imp 21856 89
= 695 8711
imp 21858 89
all 21859
imp 21860 89
+ 8716 127
= 2377 21862
imp 21863 89
all 21864
imp 21865 89
imp 21866 89
imp 21861 21867
imp 21868 89
= 184 18901
imp 21870 89
all 21871
imp 21872 89
+ 18906 17
= 2523 21874
imp 21875 89
all 21876
imp 21877 89
imp 21878 89
imp 21873 21879
imp 21880 89
* 904 2588
s 21882
= 7 21883
imp 21884 89
all 21885
imp 21886 89
* 1 21883
+ 21888 5
= 2523 21889
imp 21890 89
all 21891
imp 21892 89
imp 21893 89
imp 21887 21894
imp 21895 89
imp 21896 19814
imp 21881 21897
imp 21869 21898
imp 11288 21899
imp 10399 21900
all 21901
all 21902
all 21903
all 21904
all 21905
imp 21906 89
imp 21857 21907
imp 21908 89
imp 21909 89
imp 6391 21910
imp 21911 89
imp 4108 19784
imp 4093 21913
imp 4078 21914
imp 11288 21915
imp 10399 21916
all 21917
all 21918
all 21919
all 21920
all 21921
imp 21922 89
imp 10395 21923
imp 21924 89
imp 21925 89
imp 4026 21926
imp 21927 89
imp 18229 19849
imp 19845 21929
imp 12331 21930
all 21931
all 21932
imp 4776 21933
imp 21928 21934
imp 21912 21935
all 21936
all 21937
all 21938
all 21939
all 21940
* 9634 877
s 21942
= 3230 21943
imp 21944 89
all 21945
imp 21946 89
* 1 21943
+ 21948 542
= 2063 21949
imp 21950 89
all 21951
imp 21952 89
imp 21953 89
imp 21947 21954
imp 21955 89
= 2588 4666
imp 21957 89
all 21958
imp 21959 89
imp 21960 89
imp 4665 21961
imp 21962 89
imp 21963 18870
imp 11548 21964
imp 10697 21965
all 21966
all 21967
all 21968
all 21969
all 21970
imp 21971 89
imp 21956 21972
imp 21973 89
imp 21974 89
imp 7343 21975
imp 21976 89
imp 4108 19925
imp 4093 21978
imp 4078 21979
imp 11548 21980
imp 10697 21981
all 21982
all 21983
all 21984
all 21985
all 21986
imp 21987 89
imp 10693 21988
imp 21989 89
imp 21990 89
imp 4026 21991
imp 21992 89
imp 18233 19980
imp 19976 21994
imp 19961 21995
all 21996
all 21997
imp 4776 21998
imp 21993 21999
imp 21977 22000
all 22001
all 22002
all 22003
all 22004
all 22005
all 22006
* 10956 2063
s 22008
= 3230 22009
imp 22010 89
all 22011
imp 22012 89
* 1 22009
+ 22014 542
= 2069 22015
imp 22016 89
all 22017
imp 22018 89
imp 22019 89
imp 22013 22020
imp 22021 89
imp 4673 18957
imp 11806 22023
imp 10975 22024
all 22025
all 22026
all 22027
all 22028
all 22029
imp 22030 89
imp 22022 22031
imp 22032 89
imp 22033 89
imp 7488 22034
imp 22035 89
imp 4108 20050
imp 4093 22037
imp 4078 22038
imp 11806 22039
imp 10975 22040
all 22041
all 22042
all 22043
all 22044
all 22045
imp 22046 89
imp 10971 22047
imp 22048 89
imp 22049 89
imp 4026 22050
imp 22051 89
imp 19033 20105
imp 20101 22053
imp 20086 22054
all 22055
all 22056
imp 4776 22057
imp 22052 22058
imp 22036 22059
all 22060
all 22061
all 22062
all 22063
all 22064
all 22065
all 22066
= 2377 4620
imp 22068 89
all 22069
imp 22070 89
imp 22071 89
imp 4618 22072
imp 22073 89
= 2377 20135
imp 22075 89
all 22076
imp 22077 89
imp 22078 89
imp 20133 22079
imp 22080 89
= 2612 4678
imp 22082 89
all 22083
imp 22084 89
imp 22085 89
imp 4677 22086
imp 22087 89
= 2612 4693
imp 22089 89
all 22090
imp 22091 89
imp 22092 89
imp 4691 22093
imp 22094 89
imp 22095 19120
imp 22088 22096
imp 4673 22097
imp 12046 22098
imp 11273 22099
all 22100
all 22101
all 22102
all 22103
all 22104
imp 22105 89
imp 22081 22106
imp 22107 89
imp 22108 89
imp 22074 22109
imp 22110 89
imp 4108 20170
imp 4093 22112
imp 4078 22113
imp 12046 22114
imp 11273 22115
all 22116
all 22117
all 22118
all 22119
all 22120
imp 22121 89
imp 11268 22122
imp 22123 89
imp 22124 89
imp 4026 22125
imp 22126 89
imp 19203 20225
imp 20221 22128
imp 20206 22129
all 22130
all 22131
imp 4776 22132
imp 22127 22133
imp 22111 22134
all 22135
all 22136
all 22137
all 22138
all 22139
all 22140
all 22141
all 22142
imp 4700 19302
imp 4685 22144
imp 4673 22145
imp 12259 22146
imp 11533 22147
all 22148
all 22149
all 22150
all 22151
all 22152
imp 22153 89
imp 20256 22154
imp 22155 89
imp 22156 89
imp 4627 22157
imp 22158 89
imp 4108 20270
imp 4093 22160
imp 4078 22161
imp 12259 22162
imp 11533 22163
all 22164
all 22165
all 22166
all 22167
all 22168
imp 22169 89
imp 11528 22170
imp 22171 89
imp 22172 89
imp 4026 22173
imp 22174 89
imp 19352 20325
imp 20321 22176
imp 20306 22177
all 22178
all 22179
imp 4776 22180
imp 22175 22181
imp 22159 22182
all 22183
all 22184
all 22185
all 22186
all 22187
all 22188
all 22189
all 22190
all 22191
imp 4700 19452
imp 4685 22193
imp 4673 22194
imp 12472 22195
imp 11791 22196
all 22197
all 22198
all 22199
all 22200
all 22201
imp 22202 89
imp 20357 22203
imp 22204 89
imp 22205 89
imp 4627 22206
imp 22207 89
imp 19554 4803
imp 20419 22209
imp 20404 22210
all 22211
all 22212
imp 4776 22213
imp 20400 22214
imp 22208 22215
all 22216
all 22217
all 22218
all 22219
all 22220
all 22221
all 22222
all 22223
all 22224
all 22225
spec 20519 720 20658
spec 22226 2069 22227
spec 22192 542 22228
spec 22143 394 22229
spec 22067 142 22230
spec 22007 127 22231
spec 21941 17 22232
spec 21842 877 22233
spec 21746 870 22234
spec 21611 894 22235
spec 21550 887 22236
spec 21481 865 22237
mp 18797 22238 6058
mp 18884 22239 6058
= 1 887
refl 865
law 22242
subst 22241 865 17 20958 22243
mp 21438 22240 22244
spec 21437 1 22245
spec 21433 5 22246
mp 5540 22247 6058
mp 11685 22248 6058
mp 18712 22249 6058
intro 22250
mp 11685 22251 20971
intro 22252
mp 5540 22253 20979
intro 22254
mp 18214 22255 6058
mp 18257 6058 22256
intro 22257
gen 22258
mp 18216 21430 22259
intro 22260
dne 22261
intro 22262
intro 22263
gen 22264
mp 18166 20992 22265
refl 18151
law 22267
subst 18155 877 542 22266 22268
subst 18153 4004 2063 6058 22269
* 208 208
* 22271 2063
= 18149 22272
= 870 394
imp 22274 89
imp 21830 22275
* 549 4940
+ 22277 870
= 22278 17672
= 3230 4042
imp 22280 89
all 22281
imp 22282 89
= 7489 4042
imp 22284 89
all 22285
imp 22286 89
= 8966 5
imp 22288 89
all 22289
imp 22290 89
= 2183 5
imp 22292 89
all 22293
imp 22294 89
+ 14298 877
+ 59 542
= 22296 22297
= 720 5
= 877 542
imp 22300 89
imp 22299 22301
imp 22302 89
imp 22298 22303
imp 22295 22304
imp 22291 22305
= 9115 5
imp 22307 89
all 22308
imp 22309 89
+ 21012 2063
= 22311 1176
= 2063 5
imp 22313 89
imp 18728 22314
imp 22315 89
imp 22312 22316
imp 201 22317
imp 22310 22318
all 22319
= 20698 1176
= 887 17
= 2069 5
imp 22323 89
imp 22322 22324
imp 22325 89
imp 22321 22326
imp 201 22327
imp 20692 22328
all 22329
all 22330
+ 20713 127
= 22332 1176
= 894 17
imp 22334 4199
imp 22335 89
imp 22333 22336
imp 201 22337
imp 4195 22338
all 22339
all 22340
all 22341
spec 4208 549 6058
spec 22342 870 22343
spec 22331 1 22344
spec 22320 394 22345
spec 22306 4940 22346
= 2378 4047
imp 22348 89
all 22349
imp 22350 89
= 18147 2069
= 18149 2377
= 6079 4054
imp 22354 89
all 22355
imp 22356 89
= 3161 4054
imp 22358 89
all 22359
imp 22360 89
= 10029 3166
imp 22362 89
all 22363
imp 22364 89
imp 22365 89
imp 22361 22366
imp 22367 89
imp 22368 22291
imp 22357 22369
imp 22353 22370
imp 18183 22371
= 2524 17
imp 22373 89
all 22374
imp 22375 89
imp 3855 22310
imp 22376 22377
imp 20778 22378
imp 20782 22379
all 22380
= 20788 17
imp 3855 20692
imp 132 22383
imp 22382 22384
imp 20786 22385
all 22386
all 22387
* 20813 127
= 22389 17
imp 132 20820
imp 22390 22391
imp 389 22392
all 22393
all 22394
all 22395
spec 3867 3877 6058
spec 22396 877 22397
spec 22388 2069 22398
spec 22381 4042 22399
spec 22372 4940 22400
mp 18179 22401 6058
mp 22352 22402 6058
mp 22351 22403 6058
mp 11405 22404 6058
mp 22287 22347 22405
= 2070 4047
imp 22407 89
all 22408
imp 22409 89
= 21027 2069
= 2378 4054
imp 22412 89
all 22413
imp 22414 89
imp 22368 22295
imp 22415 22416
imp 22411 22417
imp 14343 22418
= 6079 17
imp 22420 89
all 22421
imp 22422 89
= 14903 5
imp 22424 89
all 22425
imp 22426 89
imp 3855 22427
imp 22423 22428
imp 20867 22429
imp 20871 22430
all 22431
= 20876 17
imp 3855 20696
imp 132 22434
imp 22433 22435
imp 20875 22436
all 22437
all 22438
* 15317 127
= 22440 17
imp 132 20900
imp 22441 22442
imp 389 22443
all 22444
all 22445
all 22446
spec 3867 593 6058
spec 22447 542 22448
spec 22439 2063 22449
spec 22432 4042 22450
spec 22419 4940 22451
mp 4002 22452 6058
mp 17670 22453 6058
mp 22410 22454 6058
mp 11405 22455 6058
mp 22283 22406 22456
* 720 4042
+ 22458 877
= 22459 1
= 1 2588
refl 2377
law 22462
subst 22461 2377 22278 6058 22463
subst 22460 2377 17672 6058 22464
mp 22279 22457 22465
mp 22274 6058 6058
intro 22467
intro 22468
mp 22276 22466 22469
intro 22470
dne 22471
refl 18147
law 22473
subst 22273 870 394 22472 22474
subst 18150 18151 2063 22270 22475
= 1 18149
subst 22477 18147 2069 6058 22474
subst 18145 18147 2063 22476 22478
refl 2069
law 22480
subst 18144 2069 2063 22479 22481
subst 18095 2063 2069 22482 6058
mp 18034 18143 22483
intro 22484
mp 17673 6058 6058
intro 22486
intro 22487
mp 17675 6058 22488
intro 22489
dne 22490
mp 17673 22485 22491
intro 22492
mp 16295 6058 6058
intro 22494
intro 22495
mp 17675 6058 22496
intro 22497
dne 22498
mp 16295 22493 22499
intro 22500
mp 17676 6058 6058
intro 22502
intro 22503
mp 17678 6058 22504
intro 22505
dne 22506
mp 17676 22501 22507
intro 22508
mp 4011 6058 6058
intro 22510
intro 22511
mp 17678 6058 22512
intro 22513
dne 22514
mp 4011 22509 22515
intro 22516
mp 17679 6058 6058
intro 22518
intro 22519
mp 17681 6058 22520
intro 22521
dne 22522
mp 17679 22517 22523
intro 22524
mp 17670 6058 6058
intro 22526
intro 22527
mp 17681 6058 22528
intro 22529
dne 22530
mp 17670 22525 22531
intro 22532
mp 17682 6058 6058
intro 22534
intro 22535
mp 17684 6058 22536
intro 22537
dne 22538
mp 17682 22533 22539
intro 22540
mp 4002 6058 6058
intro 22542
intro 22543
mp 17684 6058 22544
intro 22545
dne 22546
mp 4002 22541 22547
intro 22548
mp 17685 22549 6058
mp 18019 6058 22550
intro 22551
gen 22552
mp 17687 6058 22553
intro 22554
dne 22555
mp 18018 6058 22556
intro 22557
gen 22558
mp 17690 6058 22559
intro 22560
dne 22561
mp 18017 6058 22562
intro 22563
gen 22564
mp 17693 6058 22565
intro 22566
dne 22567
mp 18016 6058 22568
intro 22569
gen 22570
mp 17696 6058 22571
intro 22572
dne 22573
mp 18015 6058 22574
intro 22575
gen 22576
mp 17699 6058 22577
intro 22578
dne 22579
mp 18014 6058 22580
intro 22581
gen 22582
mp 17702 6058 22583
intro 22584
dne 22585
mp 18013 6058 22586
intro 22587
gen 22588
mp 17705 18012 22589
intro 22590
dne 22591
intro 22592
mp 17413 6058 6058
intro 22594
intro 22595
mp 17415 6058 22596
intro 22597
dne 22598
mp 17413 22593 22599
intro 22600
mp 15028 6058 6058
intro 22602
intro 22603
mp 17415 6058 22604
intro 22605
dne 22606
mp 15028 22601 22607
intro 22608
mp 17416 6058 6058
intro 22610
intro 22611
mp 17418 6058 22612
intro 22613
dne 22614
mp 17416 22609 22615
intro 22616
mp 17418 6058 22512
intro 22618
dne 22619
mp 4011 22617 22620
intro 22621
mp 17419 6058 6058
intro 22623
intro 22624
mp 17421 6058 22625
intro 22626
dne 22627
mp 17419 22622 22628
intro 22629
mp 4005 6058 6058
intro 22631
intro 22632
mp 17421 6058 22633
intro 22634
dne 22635
mp 4005 22630 22636
intro 22637
mp 17422 6058 6058
intro 22639
intro 22640
mp 17424 6058 22641
intro 22642
dne 22643
mp 17422 22638 22644
intro 22645
mp 17424 6058 22544
intro 22647
dne 22648
mp 4002 22646 22649
intro 22650
mp 17425 22651 6058
mp 17669 6058 22652
intro 22653
gen 22654
mp 17427 6058 22655
intro 22656
dne 22657
mp 17668 6058 22658
intro 22659
gen 22660
mp 17430 6058 22661
intro 22662
dne 22663
mp 17667 6058 22664
intro 22665
gen 22666
mp 17433 6058 22667
intro 22668
dne 22669
mp 17666 6058 22670
intro 22671
gen 22672
mp 17436 6058 22673
intro 22674
dne 22675
mp 17665 6058 22676
intro 22677
gen 22678
mp 17439 6058 22679
intro 22680
dne 22681
mp 17664 6058 22682
intro 22683
gen 22684
mp 17442 6058 22685
intro 22686
dne 22687
mp 17663 6058 22688
intro 22689
gen 22690
mp 17445 17662 22691
intro 22692
dne 22693
intro 22694
mp 15334 6058 6058
intro 22696
intro 22697
mp 15336 6058 22698
intro 22699
dne 22700
mp 15334 22695 22701
intro 22702
mp 15328 6058 6058
intro 22704
intro 22705
mp 15336 6058 22706
intro 22707
dne 22708
mp 15328 22703 22709
intro 22710
mp 15337 6058 6058
intro 22712
intro 22713
mp 15339 6058 22714
intro 22715
dne 22716
mp 15337 22711 22717
intro 22718
mp 259 6058 6058
intro 22720
intro 22721
mp 15339 6058 22722
intro 22723
dne 22724
mp 259 22719 22725
intro 22726
= 592 720
imp 22728 89
all 22729
imp 22730 89
= 7 889
imp 22732 89
all 22733
imp 22734 89
+ 895 5
= 894 22736
imp 22737 89
all 22738
imp 22739 89
imp 22740 89
imp 22735 22741
imp 22742 89
imp 22743 15542
imp 869 22744
= 184 887
imp 22746 89
all 22747
imp 22748 89
imp 7265 15763
imp 22749 22750
all 22751
spec 22752 127 6058
spec 22745 1 22753
mp 22731 22754 6058
mp 13227 22755 6058
mp 15340 22727 22756
intro 22757
mp 17406 6058 6058
intro 22759
intro 22760
mp 17408 6058 22761
intro 22762
dne 22763
mp 17406 22758 22764
intro 22765
mp 17400 6058 6058
intro 22767
intro 22768
mp 17408 6058 22769
intro 22770
dne 22771
mp 17400 22766 22772
intro 22773
mp 17409 6058 6058
intro 22775
intro 22776
mp 17411 6058 22777
intro 22778
dne 22779
mp 17409 22774 22780
intro 22781
mp 255 6058 6058
intro 22783
intro 22784
mp 17411 6058 22785
intro 22786
dne 22787
mp 255 22782 22788
intro 22789
= 7 17470
imp 22791 89
all 22792
imp 22793 89
+ 17475 5
= 894 22795
imp 22796 89
all 22797
imp 22798 89
imp 22799 89
imp 22794 22800
imp 22801 89
imp 22802 15542
imp 17468 22803
spec 22752 142 6058
spec 22804 5 22805
mp 17464 22806 6058
mp 4093 22807 6058
mp 17412 22790 22808
mp 3419 6058 22809
intro 22810
gen 22811
mp 13229 13246 22812
intro 22813
dne 22814
mp 17396 6058 22815
intro 22816
gen 22817
mp 17378 17395 22818
intro 22819
dne 22820
intro 22821
intro 22822
intro 22823
intro 22824
gen 22825
gen 22826
gen 22827
intro 22828
mp 3567 6058 6058
intro 22830
intro 22831
mp 3982 6058 22832
intro 22833
dne 22834
mp 3567 22829 22835
intro 22836
mp 3981 6058 6058
intro 22838
intro 22839
mp 3982 6058 22840
intro 22841
dne 22842
mp 3981 22837 22843
intro 22844
mp 3983 6058 6058
intro 22846
intro 22847
mp 3985 6058 22848
intro 22849
dne 22850
mp 3983 22845 22851
intro 22852
mp 3942 6058 6058
intro 22854
intro 22855
mp 3985 6058 22856
intro 22857
dne 22858
mp 3942 22853 22859
intro 22860
mp 3986 22861 6058
intro 22862
mp 4917 6058 6058
intro 22864
intro 22865
mp 4919 6058 22866
intro 22867
dne 22868
mp 4917 22863 22869
intro 22870
mp 4876 6058 6058
intro 22872
intro 22873
mp 4919 6058 22874
intro 22875
dne 22876
mp 4876 22871 22877
intro 22878
mp 4920 6058 6058
intro 22880
intro 22881
mp 4922 6058 22882
intro 22883
dne 22884
mp 4920 22879 22885
intro 22886
mp 4852 6058 6058
intro 22888
intro 22889
mp 4922 6058 22890
intro 22891
dne 22892
mp 4852 22887 22893
intro 22894
mp 4923 22895 6058
intro 22896
intro 22897
intro 22898
intro 22899
gen 22900
gen 22901
gen 22902
gen 22903
gen 22904
gen 22905
gen 22906
gen 22907
gen 22908
gen 22909
gen 22910
mp 5025 17361 22911
intro 22912
= 1553 877
imp 22914 89
all 22915
imp 22916 89
= 2235 2063
imp 22918 89
all 22919
imp 22920 89
* 2064 887
s 22922
= 2183 22923
imp 22924 89
all 22925
imp 22926 89
* 1 22923
+ 22928 549
= 894 22929
imp 22930 89
all 22931
imp 22932 89
imp 22933 89
imp 22927 22934
imp 22935 89
* 2064 394
s 22937
= 7 22938
imp 22939 89
all 22940
imp 22941 89
* 1 22938
+ 22943 5
= 542 22944
imp 22945 89
all 22946
imp 22947 89
imp 22948 89
imp 22942 22949
imp 22950 89
imp 18163 4799
imp 5628 22952
imp 15078 22953
all 22954
all 22955
imp 21735 22956
imp 22951 22957
imp 22936 22958
imp 22921 22959
= 2070 2069
imp 22961 89
all 22962
imp 22963 89
* 2318 894
s 22965
= 184 22966
imp 22967 89
all 22968
imp 22969 89
* 1 22966
+ 22971 17
= 870 22972
imp 22973 89
all 22974
imp 22975 89
imp 22976 89
imp 22970 22977
imp 22978 89
* 2318 542
s 22980
= 7 22981
imp 22982 89
all 22983
imp 22984 89
* 1 22981
+ 22986 5
= 549 22987
imp 22988 89
all 22989
imp 22990 89
imp 22991 89
imp 22985 22992
imp 22993 89
imp 18193 18163
imp 5729 22995
imp 15280 22996
all 22997
all 22998
imp 119 22999
imp 22994 23000
imp 22979 23001
imp 22964 23002
all 23003
= 128 2377
imp 23005 89
all 23006
imp 23007 89
imp 18229 18193
imp 10348 23009
imp 541 23010
all 23011
all 23012
imp 119 23013
imp 3358 23014
imp 17619 23015
imp 23008 23016
all 23017
all 23018
* 1537 870
s 23020
= 184 23021
imp 23022 89
all 23023
imp 23024 89
* 1 23021
+ 23026 17
= 877 23027
imp 23028 89
all 23029
imp 23030 89
imp 23031 89
imp 23025 23032
imp 23033 89
imp 3489 23010
all 23035
all 23036
imp 119 23037
imp 8622 23038
imp 23034 23039
imp 2492 23040
all 23041
all 23042
imp 23019 23043
all 23044
= 2 2069
imp 23046 89
all 23047
imp 23048 89
= 184 2459
imp 23050 89
all 23051
imp 23052 89
+ 2464 17
= 870 23054
imp 23055 89
all 23056
imp 23057 89
imp 23058 89
imp 23053 23059
imp 23060 89
imp 2762 22996
all 23062
all 23063
imp 119 23064
imp 13069 23065
imp 23061 23066
imp 23049 23067
all 23068
all 23069
ind 23019
= 184 17
imp 23072 89
all 23073
imp 23074 89
spec 196 5 6058
= 2 17
imp 23077 89
all 23078
imp 23079 89
= 695 0
imp 23081 89
all 23082
imp 23083 89
imp 112 3651
imp 23084 23085
imp 123 4195
imp 3647 23087
all 23088
spec 140 6 6058
spec 23089 0 23090
spec 23086 5 23091
mp 2762 23092 6058
spec 112 5 6058
mp 23080 23093 23094
mp 23075 23076 23095
intro 23096
dne 23097
intro 23098
intro 23099
intro 23100
gen 23101
gen 23102
intro 23103
intro 23104
intro 23105
intro 23106
gen 23107
gen 23108
mp 23070 23071 23109
* 591 877
s 23111
= 7 23112
imp 23113 89
all 23114
imp 23115 89
* 1 23112
+ 23117 5
= 2063 23118
imp 23119 89
all 23120
imp 23121 89
imp 23122 89
imp 23116 23123
imp 23124 89
imp 23125 89
all 23126
imp 5092 89
all 23128
imp 23129 89
= 2377 348
imp 23131 89
all 23132
imp 23133 89
imp 23134 89
imp 337 23135
imp 23136 89
imp 23137 89
all 23138
imp 23139 89
all 23140
spec 365 870 6058
spec 23141 894 23142
spec 23130 17 23143
imp 18233 18229
imp 10653 23145
imp 2816 23146
all 23147
all 23148
= 7 4080
imp 23150 89
all 23151
imp 23152 89
+ 4085 5
= 887 23154
imp 23155 89
all 23156
imp 23157 89
imp 23158 89
imp 23153 23159
imp 23160 89
imp 23161 89
all 23162
spec 13232 127 13245
imp 19033 18233
imp 10942 23165
imp 3673 23166
all 23167
all 23168
* 1780 2606
s 23170
= 7 23171
imp 23172 89
all 23173
imp 23174 89
* 1 23171
+ 23176 5
= 2612 23177
imp 23178 89
all 23179
imp 23180 89
imp 23181 89
imp 23175 23182
imp 23183 89
imp 23184 89
all 23185
imp 10942 89
all 23187
imp 23188 89
= 5423 348
imp 23190 89
all 23191
imp 23192 89
imp 23193 89
imp 337 23194
imp 23195 89
imp 23196 89
all 23197
imp 23198 89
all 23199
spec 365 2687 6058
spec 23200 2523 23201
spec 23189 142 23202
= 184 1502
imp 23204 89
all 23205
imp 23206 89
imp 19203 19033
imp 17047 23208
imp 23207 23209
all 23210
all 23211
* 1940 2063
s 23213
= 7 23214
imp 23215 89
all 23216
imp 23217 89
* 1 23214
+ 23219 5
= 2069 23220
imp 23221 89
all 23222
imp 23223 89
imp 23224 89
imp 23218 23225
imp 23226 89
imp 23227 89
all 23228
imp 16714 89
all 23230
imp 23231 89
= 2588 348
imp 23233 89
all 23234
imp 23235 89
imp 23236 89
imp 337 23237
imp 23238 89
imp 23239 89
all 23240
imp 23241 89
all 23242
spec 365 877 6058
spec 23243 870 23244
spec 23232 394 23245
imp 19352 19203
imp 17126 23247
imp 3261 23248
all 23249
all 23250
* 1502 887
s 23252
= 7 23253
imp 23254 89
all 23255
imp 23256 89
* 1 23253
+ 23258 5
= 894 23259
imp 23260 89
all 23261
imp 23262 89
imp 23263 89
imp 23257 23264
imp 23265 89
imp 23266 89
all 23267
imp 7265 89
all 23269
imp 23270 89
= 877 348
imp 23272 89
all 23273
imp 23274 89
imp 23275 89
imp 337 23276
imp 23277 89
imp 23278 89
all 23279
imp 23280 89
all 23281
spec 365 865 6058
spec 23282 720 23283
spec 23271 542 23284
= 184 2184
imp 23286 89
all 23287
imp 23288 89
* 183 4940
s 23290
= 7 23291
imp 23292 89
all 23293
imp 23294 89
* 1 23291
+ 23296 5
= 4042 23297
imp 23298 89
all 23299
imp 23300 89
imp 23301 89
imp 23295 23302
imp 23303 89
imp 19554 19352
imp 23304 23305
imp 23289 23306
all 23307
all 23308
= 184 1558
imp 23310 89
all 23311
imp 23312 89
= 268 2606
imp 23314 89
all 23315
imp 23316 89
imp 4281 23317
imp 23317 4281
imp 23319 89
imp 23318 23320
imp 23321 89
* 142 1558
+ 23323 5
= 542 23324
imp 23325 89
imp 23322 23326
imp 23327 89
imp 23328 89
imp 23313 23329
imp 23330 89
= 7 1558
imp 23332 89
all 23333
imp 23334 89
= 268 2687
imp 23336 89
all 23337
imp 23338 89
imp 772 23339
imp 23339 772
imp 23341 89
imp 23340 23342
imp 23343 89
* 127 1558
+ 23345 1
= 394 23346
imp 23347 89
imp 23344 23348
imp 23349 89
imp 23350 89
imp 23335 23351
imp 23352 89
= 5 865
imp 23354 89
= 7 6806
imp 23356 89
all 23357
imp 23358 89
+ 6811 5
= 4047 23360
imp 23361 89
all 23362
imp 23363 89
imp 23364 89
imp 23359 23365
imp 23366 89
imp 19701 19554
imp 23367 23368
imp 1521 23369
imp 19849 19701
imp 5363 23371
imp 3799 23372
all 23373
* 2184 2063
s 23375
= 3230 23376
imp 23377 89
all 23378
imp 23379 89
* 1 23376
+ 23381 542
= 2069 23382
imp 23383 89
all 23384
imp 23385 89
imp 23386 89
imp 23380 23387
imp 23388 89
* 2184 2687
s 23390
= 2183 23391
imp 23392 89
all 23393
imp 23394 89
* 1 23391
+ 23396 549
= 2606 23397
imp 23398 89
all 23399
imp 23400 89
imp 23401 89
imp 23395 23402
imp 23403 89
= 1708 5423
imp 23405 89
all 23406
imp 23407 89
= 6115 4940
imp 23409 89
all 23410
imp 23411 89
* 2046 2606
s 23413
= 14903 23414
imp 23415 89
all 23416
imp 23417 89
* 1 23414
+ 23419 720
= 2612 23420
imp 23421 89
all 23422
imp 23423 89
imp 23424 89
imp 23418 23425
imp 23426 89
* 2046 2069
s 23428
= 7 23429
imp 23430 89
all 23431
imp 23432 89
* 1 23429
+ 23434 5
= 2377 23435
imp 23436 89
all 23437
imp 23438 89
imp 23439 89
imp 23433 23440
imp 23441 89
imp 19980 19849
imp 10248 23443
imp 5065 23444
all 23445
all 23446
imp 21830 23447
imp 23442 23448
imp 23427 23449
imp 23412 23450
= 1990 4042
imp 23452 89
all 23453
imp 23454 89
* 3877 2612
s 23456
= 184 23457
imp 23458 89
all 23459
imp 23460 89
* 1 23457
+ 23462 17
= 5511 23463
imp 23464 89
all 23465
imp 23466 89
imp 23467 89
imp 23461 23468
imp 23469 89
* 3877 2377
s 23471
= 7 23472
imp 23473 89
all 23474
imp 23475 89
* 1 23472
+ 23477 5
= 2588 23478
imp 23479 89
all 23480
imp 23481 89
imp 23482 89
imp 23476 23483
imp 23484 89
imp 20105 19980
imp 10553 23486
imp 3872 23487
all 23488
all 23489
imp 119 23490
imp 23485 23491
imp 23470 23492
imp 23455 23493
all 23494
spec 23495 542 6058
spec 23451 394 23496
= 2473 5423
imp 23498 89
all 23499
imp 23500 89
= 1708 2184
imp 23502 89
all 23503
imp 23504 89
= 6115 2046
imp 23506 89
all 23507
imp 23508 89
imp 20914 7326
imp 23509 23510
= 1990 17
imp 23512 89
all 23513
imp 23514 89
imp 123 1994
imp 23515 23516
all 23517
spec 140 865 6058
spec 23518 1726 23519
spec 23511 5511 23520
spec 117 865 6058
mp 23505 23521 23522
mp 23501 23523 6058
mp 23408 23497 23524
mp 23404 23525 6058
mp 23389 23526 6058
imp 17396 89
imp 17664 23528
* 542 1558
+ 23530 127
* 394 1558
+ 23532 17
= 23531 23533
= 592 1558
imp 23535 89
all 23536
imp 23537 89
+ 14279 142
+ 1379 127
= 23539 23540
imp 17665 3421
imp 23542 89
imp 23541 23543
imp 4195 23544
imp 14686 23545
+ 14298 394
+ 14279 5
= 23547 23548
= 394 5
imp 23550 89
imp 17666 23551
imp 23552 89
imp 23549 23553
imp 201 23554
imp 13403 23555
all 23556
+ 21012 542
= 23558 1176
= 542 5
imp 23560 89
imp 18728 23561
imp 23562 89
imp 23559 23563
imp 201 23564
imp 22295 23565
all 23566
all 23567
+ 20697 127
= 23569 1176
imp 22322 4199
imp 23571 89
imp 23570 23572
imp 201 23573
imp 4195 23574
all 23575
all 23576
all 23577
spec 4208 542 6058
spec 23578 127 23579
spec 23568 394 23580
spec 23557 17 23581
spec 23546 1558 23582
mp 23538 23583 6058
mp 3761 23584 6058
* 549 1558
+ 23586 142
= 23587 1
= 865 1
subst 23589 549 23533 6058 6058
= 1 865
refl 720
law 23592
subst 23591 720 23531 6058 23593
subst 23588 720 23533 23590 23594
mp 23534 23585 23595
mp 17664 6058 6058
intro 23597
intro 23598
mp 23529 23596 23599
intro 23600
dne 23601
mp 17664 23527 23602
spec 23374 5 23603
spec 23370 1 23604
= 25 887
imp 23606 89
all 23607
imp 23608 89
imp 1011 3651
imp 136 23610
spec 225 5 6058
spec 23611 865 23612
= 695 6
imp 23614 89
all 23615
imp 23616 89
imp 23617 136
spec 282 5 6058
spec 23618 865 23619
mp 23289 23620 6058
mp 23609 23613 23621
mp 23355 23622 6058
mp 22749 23605 23623
mp 23304 23624 6058
mp 19554 23625 6058
mp 19352 6058 23626
intro 23627
* 2184 4940
s 23629
= 864 23630
imp 23631 89
all 23632
imp 23633 89
* 1 23630
+ 23635 394
= 4042 23636
imp 23637 89
all 23638
imp 23639 89
imp 23640 89
imp 23634 23641
imp 23642 89
= 7 23630
imp 23644 89
all 23645
imp 23646 89
+ 23635 5
= 4042 23648
imp 23649 89
all 23650
imp 23651 89
imp 23652 89
imp 23647 23653
imp 23654 89
* 2046 4042
s 23656
= 184 23657
imp 23658 89
all 23659
imp 23660 89
* 1 23657
+ 23662 17
= 4047 23663
imp 23664 89
all 23665
imp 23666 89
imp 23667 89
imp 23661 23668
imp 23669 89
= 7 23657
imp 23671 89
all 23672
imp 23673 89
+ 23662 5
= 4047 23675
imp 23676 89
all 23677
imp 23678 89
imp 23679 89
imp 23674 23680
imp 23681 89
imp 23682 119
imp 23670 23683
* 3877 4047
s 23685
= 184 23686
imp 23687 89
all 23688
imp 23689 89
* 1 23686
+ 23691 17
= 4054 23692
imp 23693 89
all 23694
imp 23695 89
imp 23696 89
imp 23690 23697
imp 23698 89
= 7 23686
imp 23700 89
all 23701
imp 23702 89
+ 23691 5
= 4054 23704
imp 23705 89
all 23706
imp 23707 89
imp 23708 89
imp 23703 23709
imp 23710 89
imp 23711 119
imp 23699 23712
all 23713
= 184 10220
imp 23715 89
all 23716
imp 23717 89
+ 10225 17
= 5286 23719
imp 23720 89
all 23721
imp 23722 89
imp 23723 89
imp 23718 23724
imp 23725 89
imp 10233 119
imp 23726 23727
all 23728
all 23729
= 5377 492
imp 23731 89
all 23732
imp 23733 89
imp 23734 89
imp 490 23735
imp 23736 89
= 5377 647
imp 23738 89
all 23739
imp 23740 89
imp 23741 89
imp 646 23742
imp 23743 89
imp 23744 119
imp 23737 23745
all 23746
all 23747
all 23748
spec 660 4940 6058
spec 23749 5423 23750
spec 23730 865 23751
spec 23714 1 23752
spec 23684 142 23753
subst 5316 5 865 6058 6058
mp 23655 23754 23755
mp 23643 23756 6058
subst 1459 1 142 23757 14166
= 1218 2612
imp 23759 89
all 23760
imp 23761 89
imp 3762 23762
imp 23762 3762
imp 23764 89
imp 23763 23765
mp 23763 6058 6058
intro 23767
intro 23768
mp 23766 6058 23769
intro 23770
dne 23771
= 1218 5511
imp 23773 89
all 23774
imp 23775 89
= 127 51
imp 23777 23776
imp 23776 23777
imp 23779 89
imp 23778 23780
mp 23779 6058 6058
intro 23782
intro 23783
mp 23781 6058 23784
intro 23785
dne 23786
subst 19701 1 142 23757 6058
mp 23776 23787 23788
mp 17396 6058 6058
intro 23790
intro 23791
mp 23529 23596 23792
intro 23793
dne 23794
refl 127
law 23796
subst 3536 127 17 23795 23797
subst 21473 127 51 23789 23798
mp 3762 23772 23799
subst 19554 142 1 23758 23800
mp 19352 6058 23801
intro 23802
mp 23355 23628 23803
intro 23804
dne 23805
intro 23806
intro 23807
intro 23808
gen 23809
gen 23810
intro 23811
mp 23347 6058 6058
intro 23813
intro 23814
mp 23349 6058 23815
intro 23816
dne 23817
mp 23347 23812 23818
intro 23819
mp 23344 6058 6058
intro 23821
intro 23822
mp 23349 6058 23823
intro 23824
dne 23825
mp 23344 23820 23826
intro 23827
mp 23350 6058 6058
intro 23829
intro 23830
mp 23352 6058 23831
intro 23832
dne 23833
mp 23350 23828 23834
intro 23835
mp 23335 6058 6058
intro 23837
intro 23838
mp 23352 6058 23839
intro 23840
dne 23841
mp 23335 23836 23842
intro 23843
s 1502
* 23845 870
s 23846
= 3230 23847
imp 23848 89
all 23849
imp 23850 89
* 1 23847
+ 23852 542
= 877 23853
imp 23854 89
all 23855
imp 23856 89
imp 23857 89
imp 23851 23858
imp 23859 89
* 1502 870
s 23861
= 592 23862
imp 23863 89
all 23864
imp 23865 89
* 1 23862
+ 23867 142
= 877 23868
imp 23869 89
all 23870
imp 23871 89
imp 23872 89
imp 23866 23873
imp 23874 89
* 1502 5511
s 23876
= 695 23877
imp 23878 89
all 23879
imp 23880 89
* 1 23877
+ 23882 127
= 5423 23883
imp 23884 89
all 23885
imp 23886 89
imp 23887 89
imp 23881 23888
imp 23889 89
= 14903 2612
imp 23891 89
all 23892
imp 23893 89
= 8001 5511
imp 23895 89
all 23896
imp 23897 89
* 1726 5423
s 23899
= 592 23900
imp 23901 89
all 23902
imp 23903 89
* 1 23900
+ 23905 142
= 4940 23906
imp 23907 89
all 23908
imp 23909 89
imp 23910 89
imp 23904 23911
imp 23912 89
* 1726 894
s 23914
= 184 23915
imp 23916 89
all 23917
imp 23918 89
* 1 23915
+ 23920 17
= 870 23921
imp 23922 89
all 23923
imp 23924 89
imp 23925 89
imp 23919 23926
imp 23927 89
* 1726 877
s 23929
= 864 23930
imp 23931 89
all 23932
imp 23933 89
* 1 23930
+ 23935 394
= 2063 23936
imp 23937 89
all 23938
imp 23939 89
imp 23940 89
imp 23934 23941
imp 23942 89
s 1726
* 23944 877
s 23945
= 7 23946
imp 23947 89
all 23948
imp 23949 89
* 1 23946
+ 23951 5
= 2063 23952
imp 23953 89
all 23954
imp 23955 89
imp 23956 89
imp 23950 23957
imp 23958 89
imp 4281 19804
imp 19804 4281
imp 23961 89
imp 23960 23962
imp 23963 89
= 1 23324
imp 23965 89
imp 23964 23966
imp 23967 89
imp 23968 89
imp 23313 23969
imp 23970 89
imp 23959 23971
imp 23943 23972
imp 23928 23973
imp 23913 23974
imp 23898 23975
* 2184 870
s 23977
= 695 23978
imp 23979 89
all 23980
imp 23981 89
* 1 23978
+ 23983 127
= 877 23984
imp 23985 89
all 23986
imp 23987 89
imp 23988 89
imp 23982 23989
imp 23990 89
= 184 23376
imp 23992 89
all 23993
imp 23994 89
+ 23381 17
= 2069 23996
imp 23997 89
all 23998
imp 23999 89
imp 24000 89
imp 23995 24001
imp 24002 89
* 2185 2063
s 24004
= 7 24005
imp 24006 89
all 24007
imp 24008 89
* 1 24005
+ 24010 5
= 2069 24011
imp 24012 89
all 24013
imp 24014 89
imp 24015 89
imp 24009 24016
imp 24017 89
imp 23766 89
imp 24019 3774
imp 24020 89
imp 24021 89
imp 3761 24022
imp 24023 89
imp 24018 24024
imp 24003 24025
imp 23991 24026
imp 23643 24027
imp 23501 24028
all 24029
= 3876 4940
imp 24031 89
all 24032
imp 24033 89
= 3230 23657
imp 24035 89
all 24036
imp 24037 89
+ 23662 542
= 4047 24039
imp 24040 89
all 24041
imp 24042 89
imp 24043 89
imp 24038 24044
imp 24045 89
= 695 17707
imp 24047 89
all 24048
imp 24049 89
+ 17712 127
= 2063 24051
imp 24052 89
all 24053
imp 24054 89
imp 24055 89
imp 24050 24056
imp 24057 89
= 184 23429
imp 24059 89
all 24060
imp 24061 89
+ 23434 17
= 2377 24063
imp 24064 89
all 24065
imp 24066 89
imp 24067 89
imp 24062 24068
imp 24069 89
* 2047 2069
s 24071
= 7 24072
imp 24073 89
all 24074
imp 24075 89
* 1 24072
+ 24077 5
= 2377 24078
imp 24079 89
all 24080
imp 24081 89
imp 24082 89
imp 24076 24083
imp 24084 89
= 1379 5511
imp 24086 89
all 24087
imp 24088 89
imp 3762 24089
imp 24089 3762
imp 24091 89
imp 24090 24092
imp 24093 89
imp 24094 3774
imp 24095 89
imp 24096 89
imp 3761 24097
imp 24098 89
imp 24085 24099
imp 24070 24100
imp 24058 24101
imp 24046 24102
imp 24034 24103
all 24104
all 24105
= 7344 4042
imp 24107 89
all 24108
imp 24109 89
= 592 23686
imp 24111 89
all 24112
imp 24113 89
+ 23691 142
= 4054 24115
imp 24116 89
all 24117
imp 24118 89
imp 24119 89
imp 24114 24120
imp 24121 89
= 695 17760
imp 24123 89
all 24124
imp 24125 89
+ 17765 127
= 2069 24127
imp 24128 89
all 24129
imp 24130 89
imp 24131 89
imp 24126 24132
imp 24133 89
= 184 23472
imp 24135 89
all 24136
imp 24137 89
+ 23477 17
= 2588 24139
imp 24140 89
all 24141
imp 24142 89
imp 24143 89
imp 24138 24144
imp 24145 89
s 3877
* 24147 2377
s 24148
= 7 24149
imp 24150 89
all 24151
imp 24152 89
* 1 24149
+ 24154 5
= 2588 24155
imp 24156 89
all 24157
imp 24158 89
imp 24159 89
imp 24153 24160
imp 24161 89
imp 24162 19120
imp 24146 24163
imp 24134 24164
imp 24122 24165
imp 24110 24166
all 24167
all 24168
all 24169
imp 21896 19302
imp 21881 24171
imp 21869 24172
imp 15015 24173
imp 15000 24174
all 24175
all 24176
all 24177
all 24178
spec 24179 549 6058
spec 24170 17 24180
spec 24106 1 24181
spec 24030 127 24182
spec 23976 394 24183
mp 23894 24184 6058
mp 23890 24185 6058
mp 23266 24186 6058
mp 23875 24187 6058
mp 23860 24188 6058
mp 23353 23844 24189
intro 24190
mp 23325 6058 6058
intro 24192
intro 24193
mp 23327 6058 24194
intro 24195
dne 24196
mp 23325 24191 24197
intro 24198
mp 23322 6058 6058
intro 24200
intro 24201
mp 23327 6058 24202
intro 24203
dne 24204
mp 23322 24199 24205
intro 24206
mp 23328 6058 6058
intro 24208
intro 24209
mp 23330 6058 24210
intro 24211
dne 24212
mp 23328 24207 24213
intro 24214
mp 23313 6058 6058
intro 24216
intro 24217
mp 23330 6058 24218
intro 24219
dne 24220
mp 23313 24215 24221
intro 24222
* 23845 2588
s 24224
= 2183 24225
imp 24226 89
all 24227
imp 24228 89
* 1 24225
+ 24230 549
= 2523 24231
imp 24232 89
all 24233
imp 24234 89
imp 24235 89
imp 24229 24236
imp 24237 89
* 1502 2588
s 24239
= 864 24240
imp 24241 89
all 24242
imp 24243 89
* 1 24240
+ 24245 394
= 2523 24246
imp 24247 89
all 24248
imp 24249 89
imp 24250 89
imp 24244 24251
imp 24252 89
* 1502 2069
s 24254
= 184 24255
imp 24256 89
all 24257
imp 24258 89
* 1 24255
+ 24260 17
= 2377 24261
imp 24262 89
all 24263
imp 24264 89
imp 24265 89
imp 24259 24266
imp 24267 89
* 1726 2377
s 24269
= 695 24270
imp 24271 89
all 24272
imp 24273 89
* 1 24270
+ 24275 127
= 2588 24276
imp 24277 89
all 24278
imp 24279 89
imp 24280 89
imp 24274 24281
imp 24282 89
* 1726 2523
s 24284
= 3230 24285
imp 24286 89
all 24287
imp 24288 89
* 1 24285
+ 24290 542
= 2687 24291
imp 24292 89
all 24293
imp 24294 89
imp 24295 89
imp 24289 24296
imp 24297 89
* 23944 2523
s 24299
= 7 24300
imp 24301 89
all 24302
imp 24303 89
* 1 24300
+ 24305 5
= 2687 24306
imp 24307 89
all 24308
imp 24309 89
imp 24310 89
imp 24304 24311
imp 24312 89
= 1 23533
imp 24314 89
imp 18863 24315
imp 24316 89
imp 24317 89
imp 3761 24318
imp 24319 89
imp 24313 24320
imp 24298 24321
imp 24283 24322
imp 23913 24323
imp 23898 24324
* 2184 2588
s 24326
= 592 24327
imp 24328 89
all 24329
imp 24330 89
* 1 24327
+ 24332 142
= 2523 24333
imp 24334 89
all 24335
imp 24336 89
imp 24337 89
imp 24331 24338
imp 24339 89
= 184 23391
imp 24341 89
all 24342
imp 24343 89
+ 23396 17
= 2606 24345
imp 24346 89
all 24347
imp 24348 89
imp 24349 89
imp 24344 24350
imp 24351 89
* 2185 2687
s 24353
= 7 24354
imp 24355 89
all 24356
imp 24357 89
* 1 24354
+ 24359 5
= 2606 24360
imp 24361 89
all 24362
imp 24363 89
imp 24364 89
imp 24358 24365
imp 24366 89
imp 23781 89
+ 3211 127
= 1 24369
imp 24370 89
imp 24368 24371
imp 24372 89
imp 24373 89
imp 23538 24374
imp 24375 89
imp 24367 24376
imp 24352 24377
imp 24340 24378
imp 23643 24379
imp 23501 24380
all 24381
* 2046 2523
s 24383
= 695 24384
imp 24385 89
all 24386
imp 24387 89
* 1 24384
+ 24389 127
= 2687 24390
imp 24391 89
all 24392
imp 24393 89
imp 24394 89
imp 24388 24395
imp 24396 89
= 184 23414
imp 24398 89
all 24399
imp 24400 89
+ 23419 17
= 2612 24402
imp 24403 89
all 24404
imp 24405 89
imp 24406 89
imp 24401 24407
imp 24408 89
* 2047 2606
s 24410
= 7 24411
imp 24412 89
all 24413
imp 24414 89
* 1 24411
+ 24416 5
= 2612 24417
imp 24418 89
all 24419
imp 24420 89
imp 24421 89
imp 24415 24422
imp 24423 89
= 1379 5423
imp 24425 89
all 24426
imp 24427 89
imp 3762 24428
imp 24428 3762
imp 24430 89
imp 24429 24431
imp 24432 89
imp 24433 3774
imp 24434 89
imp 24435 89
imp 3761 24436
imp 24437 89
imp 24424 24438
imp 24409 24439
imp 24397 24440
imp 24046 24441
imp 24034 24442
all 24443
all 24444
* 3877 2687
s 24446
= 695 24447
imp 24448 89
all 24449
imp 24450 89
* 1 24447
+ 24452 127
= 2606 24453
imp 24454 89
all 24455
imp 24456 89
imp 24457 89
imp 24451 24458
imp 24459 89
* 24147 2612
s 24461
= 7 24462
imp 24463 89
all 24464
imp 24465 89
* 1 24462
+ 24467 5
= 5511 24468
imp 24469 89
all 24470
imp 24471 89
imp 24472 89
imp 24466 24473
imp 24474 89
imp 24475 19302
imp 23470 24476
imp 24460 24477
imp 24122 24478
imp 24110 24479
all 24480
all 24481
all 24482
imp 15015 19455
imp 15000 24484
all 24485
all 24486
all 24487
all 24488
spec 24489 549 6058
spec 24483 17 24490
spec 24445 5 24491
spec 24382 142 24492
spec 24325 542 24493
mp 23894 24494 6058
mp 23890 24495 6058
mp 24268 24496 6058
mp 24253 24497 6058
mp 24238 24498 6058
mp 23331 24223 24499
mp 23309 6058 24500
intro 24501
gen 24502
mp 23268 23285 24503
intro 24504
dne 24505
mp 23251 6058 24506
intro 24507
gen 24508
mp 23229 23246 24509
intro 24510
dne 24511
mp 23212 6058 24512
intro 24513
gen 24514
mp 23186 23203 24515
intro 24516
dne 24517
mp 23169 6058 24518
intro 24519
gen 24520
mp 23163 23164 24521
intro 24522
dne 24523
mp 23149 6058 24524
intro 24525
gen 24526
mp 23127 23144 24527
intro 24528
dne 24529
intro 24530
intro 24531
intro 24532
intro 24533
gen 24534
gen 24535
intro 24536
gen 24537
mp 23045 23110 24538
spec 23019 870 24539
spec 23004 394 24540
spec 22960 1 24541
spec 107 870 6058
mp 22917 24542 24543
mp 4642 24544 6058
mp 4745 24545 6058
mp 4776 24546 6058
intro 24547
mp 4769 6058 6058
intro 24549
intro 24550
mp 4771 6058 24551
intro 24552
dne 24553
mp 4769 24548 24554
intro 24555
mp 4745 6058 6058
intro 24557
intro 24558
mp 4771 6058 24559
intro 24560
dne 24561
mp 4745 24556 24562
intro 24563
mp 4772 6058 6058
intro 24565
intro 24566
mp 4774 6058 24567
intro 24568
dne 24569
mp 4772 24564 24570
intro 24571
mp 4026 6058 6058
intro 24573
intro 24574
mp 4774 6058 24575
intro 24576
dne 24577
mp 4026 24572 24578
intro 24579
mp 4775 24580 6058
intro 24581
mp 4724 6058 6058
intro 24583
intro 24584
mp 4726 6058 24585
intro 24586
dne 24587
mp 4724 24582 24588
intro 24589
mp 4642 6058 6058
intro 24591
intro 24592
mp 4726 6058 24593
intro 24594
dne 24595
mp 4642 24590 24596
intro 24597
mp 4727 6058 6058
intro 24599
intro 24600
mp 4729 6058 24601
intro 24602
dne 24603
mp 4727 24598 24604
intro 24605
mp 4627 6058 6058
intro 24607
intro 24608
mp 4729 6058 24609
intro 24610
dne 24611
mp 4627 24606 24612
intro 24613
mp 4730 24614 6058
intro 24615
intro 24616
intro 24617
gen 24618
gen 24619
gen 24620
gen 24621
gen 24622
gen 24623
gen 24624
gen 24625
gen 24626
gen 24627
gen 24628
gen 24629
gen 24630
gen 24631
gen 24632
mp 4826 22913 24633
intro 24634
imp 294 1010
imp 136 24636
spec 229 5 6058
spec 24637 1 24638
imp 207 136
imp 1068 24640
spec 1212 5 6058
spec 24641 1 24642
imp 771 89
imp 1722 24644
all 24645
spec 4599 1 6058
spec 4598 5 24647
mp 255 24648 6058
= 51 1
imp 24650 89
imp 1716 24651
spec 204 51 6058
spec 24652 1 24653
mp 1716 6058 6058
intro 24655
intro 24656
mp 1721 6058 24657
intro 24658
dne 24659
mp 1716 24654 24660
subst 1459 1 51 6058 14166
mp 24650 24661 24662
intro 24663
= 767 142
imp 24665 89
all 24666
imp 24667 89
imp 24668 772
spec 24669 1 6058
mp 771 24670 6058
mp 772 24664 24671
intro 24672
intro 24673
gen 24674
mp 24646 24649 24675
mp 4604 24676 6058
mp 1091 24643 24677
mp 207 24678 14169
mp 123 24639 24679
spec 1212 1 6058
spec 1211 5 24681
imp 298 527
imp 1722 24683
all 24684
imp 24685 446
imp 4592 24686
imp 259 24687
spec 4599 5 6058
spec 24688 1 24689
mp 259 24690 6058
spec 773 1 6058
mp 4589 24692 6058
mp 772 24664 24693
intro 24694
intro 24695
gen 24696
mp 4592 24691 24697
mp 4595 24698 6058
mp 298 24682 24699
= 0 5
spec 14161 5 14162
mp 255 24702 6058
refl 5
law 24704
subst 1174 5 0 6058 24705
mp 24701 24703 24706
intro 24707
mp 4223 24700 24708
mp 219 24680 24709
intro 24710
intro 24711
intro 24712
intro 24713
intro 24714
intro 24715
gen 24716
gen 24717
mp 4612 24635 24718
intro 24719
imp 409 24688
all 24721
all 24722
= 7 6
imp 24724 89
all 24725
imp 24726 89
= 7 183
imp 24728 89
all 24729
imp 24730 89
imp 24731 24688
imp 298 398
imp 1722 24733
all 24734
imp 24735 527
imp 4592 24736
imp 259 24737
imp 409 24738
all 24739
spec 24740 208 6058
spec 24732 1 24741
spec 107 208 6058
mp 24727 24742 24743
gen 24744
intro 24745
all 24732
imp 24722 24747
all 24748
= 7 0
imp 24750 89
all 24751
imp 24752 89
imp 24753 4598
all 24754
ind 24722
imp 112 201
imp 2762 24757
spec 14090 0 14091
spec 24758 1 24759
mp 24753 24760 6058
spec 112 1 6058
mp 112 24761 24762
mp 195 14085 24763
intro 24764
dne 24765
intro 24766
gen 24767
mp 24755 24756 24768
spec 4359 1 6058
mp 1564 24770 6058
= 70 142
imp 24772 89
all 24773
imp 24774 89
imp 298 2390
imp 1722 24776
all 24777
= 59 549
imp 24779 89
all 24780
imp 24781 89
imp 298 24782
imp 1722 24783
all 24784
imp 24785 2390
imp 4592 24786
imp 259 24787
imp 967 24788
spec 24789 1 6058
= 7 378
imp 24791 89
all 24792
imp 24793 89
spec 56 1 6058
+ 5202 1
= 24796 163
imp 24797 89
all 24798
imp 24799 89
imp 123 24800
imp 255 24801
imp 1563 24802
= 1559 142
imp 24804 89
all 24805
imp 24806 89
= 24796 1003
imp 24808 89
all 24809
imp 24810 89
imp 123 24811
imp 255 24812
imp 24807 24813
all 24814
all 24803
all 24816
spec 762 51 6058
spec 24817 5 24818
spec 24815 1 24819
spec 24803 1 24820
mp 4291 6058 6058
intro 24822
intro 24823
mp 4332 6058 24824
intro 24825
dne 24826
mp 4291 24821 24827
imp 14160 259
imp 112 24829
spec 225 0 6058
spec 24830 1 24831
mp 112 24832 24762
= 0 17
spec 14161 17 14162
mp 523 24835 6058
refl 17
law 24837
subst 1147 17 0 6058 24838
mp 24834 24836 24839
intro 24840
= 69 1
* 5 0
mul0 5
law 24844
= 69 70
refl 59
law 24847
subst 24846 1 0 6058 24848
subst 24842 24843 0 24845 24849
= 1 69
subst 24851 59 17 6058 24848
subst 21473 59 0 24850 24852
mp 1022 24841 24853
intro 24854
refl 0
law 24856
subst 206 0 1 6058 24857
mp 206 24855 24858
intro 24859
mp 14160 24833 24860
mp 259 24828 24861
spec 107 1 6058
mp 107 24862 24863
subst 24794 55 1 24795 24864
subst 201 59 17 6058 24865
mp 453 24790 24866
mp 259 24867 24861
= 767 394
imp 24869 89
all 24870
imp 24871 89
imp 24872 89
imp 1722 24873
spec 24874 1 6058
mp 1722 24875 6058
* 3155 1
= 24877 127
imp 24878 89
all 24879
imp 24880 89
= 24877 5
imp 24882 89
all 24883
imp 24884 89
imp 1068 24885
imp 24881 24886
* 127 127
* 24888 1
= 24889 17
imp 24890 89
all 24891
imp 24892 89
= 24889 5
imp 24894 89
all 24895
imp 24896 89
imp 1091 24897
imp 24893 24898
all 24899
spec 4243 764 6058
spec 24900 5 24901
spec 24887 127 24902
mp 4589 24903 6058
* 5 17
= 24905 69
= 70 378
imp 24907 89
spec 24908 17 6058
= 1 378
= 268 2914
spec 66 17 6058
spec 24911 5 24912
refl 69
law 24914
subst 24910 69 24905 24913 24915
mp 24906 24909 24916
intro 24917
subst 1068 69 127 6058 24918
mp 24775 24904 24919
mp 24668 24876 24920
intro 24921
intro 24922
gen 24923
mp 4592 24868 24924
imp 398 24782
imp 1722 24926
spec 24927 1 6058
mp 1722 24928 6058
imp 1068 1091
imp 1436 24930
spec 4242 5 18265
spec 24931 127 24932
mp 298 24933 6058
mp 24775 24934 24919
mp 527 24929 24935
intro 24936
intro 24937
gen 24938
mp 24778 24925 24939
= 1096 542
imp 24941 89
all 24942
imp 24943 89
imp 1068 89
= 24889 142
imp 24946 89
all 24947
imp 24948 89
spec 24874 17 6058
mp 1570 24950 6058
* 3842 1
= 24952 394
imp 24953 89
all 24954
imp 24955 89
spec 24954 1 6058
* 3842 5
= 24958 1
* 127 268
* 142 1003
= 24961 1
= 24961 1096
refl 24960
law 24964
subst 24963 268 17 6058 24965
subst 24962 378 142 6058 24966
* 1 24888
= 1 24961
* 127 2914
* 5 142
* 142 24971
= 24972 1
* 2914 127
* 24971 1
* 5 1096
= 24975 24976
spec 86 1 6058
spec 85 127 24978
spec 24977 127 24979
* 268 127
* 1003 142
* 1 142
= 24982 24983
= 1096 24983
spec 66 127 6058
spec 24985 1 24986
refl 24981
law 24988
subst 24984 268 2914 24987 24989
= 1 24982
* 1003 1
* 142 59
= 24992 24993
* 1215 1
* 394 59
= 24995 24996
all 24997
spec 86 127 6058
spec 24998 1 24999
spec 24994 127 25000
subst 24991 24981 24970 25001 24989
subst 24973 24981 24974 24990 25002
subst 24973 24974 24968 24980 25003
subst 24963 268 2914 24987 24965
subst 24962 24970 24968 25004 25005
subst 24969 24960 24968 25006 24965
* 142 1096
= 24952 25008
spec 24998 127 24999
spec 25009 1 25010
subst 24959 24960 24970 25005 25011
subst 24959 24970 24968 25004 25012
subst 24959 24968 24960 25007 25013
subst 24959 24960 142 24967 25014
mp 24946 24957 25015
intro 25016
mp 24956 6058 25017
intro 25018
gen 25019
mp 271 6058 25020
intro 25021
dne 25022
mp 24949 24951 25023
intro 25024
= 268 24905
imp 25026 89
all 25027
imp 25028 89
imp 24945 272
imp 25029 25030
imp 25030 25029
imp 25032 89
imp 25031 25033
imp 1564 3536
imp 398 25035
all 25036
imp 25037 89
imp 24807 25038
imp 25039 89
= 1096 69
imp 25041 89
all 25042
imp 25043 89
= 1096 17
imp 25045 89
all 25046
imp 25047 89
imp 25048 89
= 1096 5
imp 25050 89
all 25051
imp 25052 89
imp 25049 25053
imp 25044 25054
imp 25054 25044
imp 25056 89
imp 25055 25057
imp 25058 89
imp 25040 25059
= 1218 69
imp 25061 89
all 25062
imp 25063 89
= 1218 17
imp 25065 89
all 25066
imp 25067 89
imp 25068 89
= 1218 5
imp 25070 89
all 25071
imp 25072 89
imp 25069 25073
imp 25064 25074
imp 25074 25064
imp 25076 89
imp 25075 25077
imp 25078 89
imp 2397 25079
all 25080
spec 4584 17 6058
spec 25081 1 25082
spec 25060 5 25083
mp 1570 25084 6058
mp 25031 6058 6058
intro 25086
intro 25087
mp 25034 25085 25088
intro 25089
dne 25090
* 1 17
= 70 25092
spec 66 5 6058
spec 25093 1 25094
subst 24851 59 394 6058 24848
subst 21735 59 64 25095 25096
spec 24927 17 6058
mp 1570 25098 6058
mp 4488 25099 6058
subst 25053 394 64 25097 25100
mp 25029 25091 25101
mp 24945 25102 6058
mp 272 25025 25103
intro 25104
dne 25105
mp 1068 6058 25106
intro 25107
mp 1068 6058 6058
intro 25109
mp 24945 25108 25110
intro 25111
dne 25112
= 1218 549
imp 25114 89
all 25115
imp 25116 89
spec 25115 1 6058
= 1215 1
* 993 5
= 25120 1
* 17 268
* 127 1003
= 25123 1
= 25123 268
refl 25122
law 25126
subst 25125 268 5 6058 25127
subst 25124 69 542 6058 25128
* 1 4508
= 1 25123
* 17 2914
* 127 24971
= 25133 1
* 25092 127
* 3704 1
* 5 268
= 25136 25137
spec 85 17 24978
spec 25138 127 25139
* 70 127
* 163 142
= 25142 24983
spec 24911 1 24912
refl 25141
law 25145
subst 25143 70 25092 25144 25146
= 1 25142
* 163 1
* 127 59
= 25149 25150
all 24994
spec 86 17 6058
spec 25152 1 25153
spec 25151 127 25154
subst 25148 25141 25132 25155 25146
subst 25134 25141 25135 25147 25156
subst 25134 25135 25130 25140 25157
subst 25125 268 2914 24987 25127
subst 25124 25132 25130 25158 25159
subst 25131 25122 25130 25160 25127
* 4508 1
* 127 142
* 25163 5
= 25164 1
* 25163 1
* 127 1096
= 25166 25167
spec 25152 127 25153
spec 25168 1 25169
subst 25165 25122 25132 25159 25170
subst 25165 25132 25130 25158 25171
= 25120 64
spec 24985 17 24986
refl 4466
law 25175
subst 25173 378 4508 25174 25176
subst 25121 25162 25130 25172 25177
subst 25121 25130 25122 25161 25178
subst 25121 25122 542 25129 25179
= 1215 64
= 1 993
refl 378
law 25183
subst 25182 378 142 6058 25184
refl 1096
law 25186
subst 25181 142 378 25185 25187
subst 25119 4466 542 25180 25188
mp 24941 25118 25189
intro 25190
mp 25117 6058 25191
intro 25192
gen 25193
mp 1067 25113 25194
intro 25195
dne 25196
mp 24944 6058 25197
intro 25198
gen 25199
mp 397 24940 25200
intro 25201
dne 25202
mp 4484 6058 25203
intro 25204
gen 25205
mp 297 6058 25206
intro 25207
dne 25208
intro 25209
mp 4354 6058 14132
intro 25211
dne 25212
mp 298 25210 25213
intro 25214
mp 4354 6058 14114
intro 25216
dne 25217
mp 1722 25215 25218
intro 25219
mp 4355 25220 6058
mp 24775 6058 25221
intro 25222
gen 25223
mp 4357 24771 25224
intro 25225
dne 25226
mp 446 6058 25227
intro 25228
spec 97 17 6058
subst 527 51 1 24662 25230
mp 446 6058 25231
intro 25232
mp 1564 25229 25233
intro 25234
dne 25235
intro 25236
intro 25237
intro 25238
intro 25239
imp 24778 398
imp 4592 25241
imp 259 25242
imp 967 25243
spec 25244 1 6058
imp 136 201
imp 1289 25246
spec 14090 5 14091
spec 25247 17 25248
mp 409 25249 6058
spec 23618 17 23619
mp 616 25251 6058
mp 405 25250 25252
mp 453 25245 25253
intro 25254
gen 25255
mp 24740 25240 25256
intro 25257
gen 25258
intro 25259
gen 25260
mp 24749 24769 25261
mp 24723 24746 25262
gen 25263
mp 4600 24720 25264
intro 25265
imp 276 1068
imp 1068 276
imp 25268 89
imp 25267 25269
imp 527 4547
all 25271
imp 398 772
imp 298 25273
all 25274
= 59 161
imp 25276 89
all 25277
imp 25278 89
imp 25279 298
imp 298 25279
imp 25281 89
imp 25280 25282
imp 25283 89
imp 25275 25284
all 25285
spec 4573 5 6058
spec 25286 1 25287
spec 4571 17 25288
mp 25037 6058 6058
intro 25290
intro 25291
mp 25039 6058 25292
intro 25293
dne 25294
spec 25036 1 25295
mp 527 25296 6058
mp 1564 25297 6058
subst 527 1 127 25298 6058
mp 4396 6058 25299
intro 25300
dne 25301
intro 25302
intro 25303
gen 25304
mp 25272 25289 25305
mp 25267 6058 6058
intro 25307
intro 25308
mp 25270 25306 25309
intro 25310
dne 25311
mp 276 25312 6058
intro 25313
intro 25314
mp 4577 6058 25315
subst 24851 59 64 25095 24848
imp 25048 25044
imp 25068 25064
all 25319
spec 279 17 6058
spec 25320 1 25321
spec 25318 5 25322
mp 4575 6058 6058
mp 1068 25323 25324
subst 25053 64 59 25317 25325
mp 276 6058 25326
intro 25327
= 1096 163
imp 25329 89
all 25330
imp 25331 89
imp 4396 25332
spec 25320 5 25321
spec 25333 1 25334
mp 272 25335 6058
mp 276 6058 25336
intro 25337
mp 4575 25328 25338
intro 25339
dne 25340
intro 25341
mp 4578 25316 25342
intro 25343
intro 25344
gen 25345
gen 25346
gen 25347
mp 4585 25266 25348
intro 25349
imp 4512 298
imp 298 4512
imp 25352 89
imp 25351 25353
= 59 25163
imp 25355 89
all 25356
imp 25357 89
imp 25358 446
imp 446 25358
imp 25360 89
imp 25359 25361
imp 25362 89
imp 25275 25363
imp 25279 527
imp 527 25279
imp 25366 89
imp 25365 25367
imp 25368 89
imp 4549 25369
all 25370
spec 4561 5 6058
spec 25371 17 25372
spec 25364 1 25373
mp 4565 25374 6058
mp 25351 6058 6058
intro 25376
intro 25377
mp 25354 25375 25378
intro 25379
dne 25380
subst 1091 69 24905 24913 6058
mp 4512 25381 25382
intro 25383
mp 4566 6058 25384
= 70 163
imp 25386 89
all 25387
imp 25388 89
imp 1436 25389
spec 279 1 6058
spec 278 5 25391
spec 25390 17 25392
mp 298 25393 6058
subst 1091 24905 69 24916 25394
intro 25395
mp 4567 25385 25396
intro 25397
intro 25398
gen 25399
gen 25400
gen 25401
mp 4574 25350 25402
intro 25403
* 17 51
spec 53 17 6058
= 59 163
imp 25407 89
all 25408
imp 25409 89
imp 446 4534
imp 298 25411
all 25412
imp 25413 89
imp 4530 25414
imp 25415 89
imp 25416 89
imp 97 25417
imp 25418 89
= 55 127
imp 25420 89
all 25421
imp 25422 89
imp 527 4534
imp 446 25424
all 25425
imp 25426 89
imp 25423 25427
imp 25428 89
imp 25429 89
imp 4530 25430
imp 25431 89
= 59 993
imp 25433 89
all 25434
imp 25435 89
* 142 51
= 59 25437
imp 25438 89
all 25439
imp 25440 89
imp 25436 25441
imp 25279 25442
imp 25432 25443
= 55 142
imp 25445 89
all 25446
imp 25447 89
imp 398 4534
imp 527 25449
all 25450
imp 25451 89
imp 25448 25452
imp 25453 89
imp 25454 89
imp 25423 25455
imp 25456 89
= 59 25405
imp 25458 89
all 25459
imp 25460 89
imp 4507 25461
imp 4512 25462
imp 25457 25463
all 25464
imp 2390 527
imp 398 25466
all 25467
imp 25468 89
imp 4484 25469
imp 25470 89
imp 25471 89
imp 4488 25472
imp 25473 89
imp 4502 4512
imp 4507 25475
imp 25474 25476
all 25477
all 25478
spec 4519 1 6058
spec 4518 5 25480
spec 25479 51 25481
spec 25465 17 25482
spec 25444 1 25483
spec 4545 1 6058
spec 4544 5 25485
mp 4549 25486 6058
mp 25419 25484 25487
= 25092 70
spec 25408 17 6058
= 1 163
refl 70
law 25492
subst 25491 70 25092 25144 25493
mp 25489 25490 25494
intro 25495
mp 25410 25488 25496
mp 4553 25497 6058
subst 1091 25405 17 25406 25498
intro 25499
mp 4554 6058 25500
= 70 1003
imp 25502 89
all 25503
imp 25504 89
imp 24775 25505
spec 278 17 25391
spec 25506 5 25507
mp 446 25508 6058
intro 25509
mp 4555 25501 25510
intro 25511
intro 25512
gen 25513
gen 25514
gen 25515
mp 4562 25404 25516
intro 25517
spec 97 5 6058
mp 4530 6058 25519
spec 97 1 6058
mp 97 6058 25521
spec 4522 1 6058
spec 4521 51 25523
spec 25271 1 6058
mp 446 25525 6058
mp 298 25526 6058
mp 772 25524 25527
intro 25528
intro 25529
gen 25530
mp 4537 25522 25531
intro 25532
mp 4540 25520 25533
intro 25534
intro 25535
gen 25536
gen 25537
mp 4546 25518 25538
intro 25539
spec 92 5 6058
subst 1068 5 1 6058 25541
intro 25542
gen 25543
gen 25544
mp 4523 25540 25545
intro 25546
* 127 542
= 59 25548
imp 25549 89
all 25550
imp 25551 89
= 59 3005
imp 25553 89
all 25554
imp 25555 89
* 142 549
= 59 25557
imp 25558 89
all 25559
imp 25560 89
* 142 542
= 59 25562
imp 25563 89
all 25564
imp 25565 89
imp 25566 298
imp 25561 25567
all 25568
imp 25569 89
imp 25556 25570
imp 25571 89
imp 25572 89
imp 25552 25573
imp 25574 89
imp 25575 89
all 25576
* 394 720
= 59 25578
imp 25579 89
all 25580
imp 25581 89
imp 25582 4371
all 25583
imp 25584 89
imp 298 25585
imp 25586 89
imp 25587 89
imp 25561 25588
imp 25589 89
imp 25590 89
all 25591
imp 25592 89
spec 4464 24971 6058
spec 25593 3704 25594
= 70 25163
imp 25596 89
all 25597
imp 25598 89
= 268 3005
imp 25600 89
all 25601
imp 25602 89
= 268 25548
imp 25604 89
all 25605
imp 25606 89
mp 25572 6058 6058
intro 25608
intro 25609
mp 25574 6058 25610
intro 25611
dne 25612
mp 25569 6058 6058
intro 25614
intro 25615
mp 25571 25613 25616
intro 25617
dne 25618
spec 25568 17 25619
= 4498 4498
spec 25605 394 6058
refl 4498
law 25623
mp 25621 25622 25624
intro 25625
mp 25607 25620 25626
= 4503 4503
spec 25601 142 6058
refl 4503
law 25630
mp 25628 25629 25631
intro 25632
mp 25603 25627 25633
* 142 394
= 268 25635
imp 25636 89
all 25637
imp 25638 89
= 70 25635
imp 25640 89
all 25641
imp 25642 89
imp 1068 25053
imp 4396 25644
imp 1091 25073
imp 25068 25646
all 25647
spec 4243 17 6058
spec 25648 5 25649
spec 25645 25163 25650
= 268 25562
imp 25652 89
all 25653
imp 25654 89
= 268 25557
imp 25656 89
all 25657
imp 25658 89
* 394 549
= 59 25660
imp 25661 89
all 25662
imp 25663 89
imp 25664 446
imp 25582 25665
= 70 25562
imp 25667 89
all 25668
imp 25669 89
all 25666
imp 25671 89
imp 25670 25672
= 70 25557
imp 25674 89
all 25675
imp 25676 89
imp 25673 89
imp 25678 89
imp 25677 25679
mp 25678 6058 6058
intro 25681
intro 25682
mp 25680 6058 25683
intro 25684
dne 25685
mp 25671 6058 6058
intro 25687
intro 25688
mp 25673 25686 25689
intro 25690
dne 25691
spec 25666 17 25692
mp 25659 25693 6058
mp 25655 25694 6058
mp 272 25651 25695
* 394 542
= 59 25697
imp 25698 89
all 25699
imp 25700 89
* 2145 1
= 25702 1215
imp 25703 89
all 25704
imp 25705 89
imp 1091 25706
* 542 17
* 25708 1
= 25709 1377
imp 25710 89
all 25711
imp 25712 89
imp 1091 25713
all 25714
spec 4473 127 6058
spec 25715 1 25716
spec 25707 142 25717
imp 24782 2390
imp 18159 25719
= 1218 542
imp 25721 89
all 25722
imp 25723 89
all 25720
imp 25725 89
imp 25724 25726
imp 25727 89
imp 25728 89
imp 25117 25729
mp 25728 6058 6058
intro 25731
intro 25732
mp 25730 6058 25733
intro 25734
dne 25735
mp 25725 6058 6058
intro 25737
intro 25738
mp 25727 25736 25739
intro 25740
dne 25741
spec 25720 1 25742
= 24992 25557
imp 25744 89
all 25745
imp 25746 89
imp 1574 89
imp 1345 89
imp 25706 1091
imp 25749 25750
= 394 0
imp 25752 89
imp 25713 1091
imp 25753 25754
all 25755
spec 4479 127 6058
spec 25756 1 25757
spec 25751 542 25758
mp 25748 25759 6058
= 1 1003
refl 268
law 25762
subst 25761 268 5 6058 25763
mp 25677 6058 6058
intro 25765
intro 25766
mp 25680 6058 25767
intro 25768
dne 25769
subst 25582 5 268 25764 25770
mp 25747 25760 25771
mp 24782 25743 25772
= 24992 25562
imp 25774 89
all 25775
imp 25776 89
spec 25751 394 25758
mp 25748 25778 6058
mp 25670 6058 6058
intro 25780
intro 25781
mp 25673 25686 25782
intro 25783
dne 25784
subst 25664 5 268 25764 25785
mp 25777 25779 25786
mp 2390 25773 25787
mp 398 25718 25788
subst 25701 268 5 6058 25789
mp 25643 25696 25790
mp 25639 6058 25791
intro 25792
gen 25793
mp 1067 25634 25794
intro 25795
dne 25796
mp 25599 6058 25797
intro 25798
gen 25799
mp 25577 25595 25800
intro 25801
dne 25802
mp 4512 6058 25803
intro 25804
= 1 4508
= 2914 0
spec 49 17 6058
subst 25807 0 5 24706 25808
refl 24905
law 25810
subst 25806 24905 0 25809 25811
spec 102 1 6058
subst 1091 0 24905 25812 25813
mp 4512 6058 25814
intro 25815
mp 4223 25805 25816
intro 25817
dne 25818
intro 25819
intro 25820
intro 25821
gen 25822
gen 25823
gen 25824
gen 25825
gen 25826
mp 4520 25547 25827
intro 25828
spec 270 1 6058
= 142 208
imp 25831 89
all 25832
spec 213 127 6058
mp 25748 25834 6058
= 163 17
* 163 208
= 25837 235
* 161 208
* 127 208
= 25839 25840
= 161 127
imp 25841 25842
* 394 127
* 25844 208
= 25845 236
= 25844 5
imp 25846 25847
all 25848
spec 244 163 6058
spec 25849 17 25850
spec 25843 1 25851
* 161 1
= 25853 268
* 161 394
= 25855 1
* 2134 17
= 25857 1
* 1 394
= 1218 25859
spec 66 142 6058
spec 25860 17 25861
subst 25858 161 4503 25862 6058
* 5 25163
= 1 25857
* 25635 17
= 25866 1
* 142 4498
= 25868 1
* 3704 142
* 4503 1
* 17 1096
= 25871 25872
all 25151
spec 86 5 6058
spec 25874 127 25875
spec 25873 142 25876
= 25855 25859
spec 24985 5 24986
refl 25142
law 25880
subst 25878 163 3704 25879 25881
= 1 25855
* 142 70
= 25853 25884
spec 24998 5 24999
spec 25885 142 25886
subst 25883 25142 25133 25887 25881
subst 25869 25142 25870 25882 25888
subst 25869 25870 25864 25877 25889
* 142 2145
= 25891 1096
spec 25860 5 25861
refl 25123
law 25894
subst 25892 1003 24971 25893 25895
* 25635 1
* 142 1218
= 25897 25898
spec 24998 142 24999
spec 25899 5 25900
subst 25867 25123 25133 25896 25901
subst 25867 25133 25864 25890 25902
= 25857 25092
spec 25860 127 25861
refl 25120
law 25906
subst 25904 993 25163 25905 25907
subst 25858 25164 25864 25903 25908
subst 25865 25120 25864 25909 25907
subst 25856 25870 25864 25877 25882
subst 25856 25864 25120 25910 25911
subst 25856 25120 4503 25863 25912
subst 25854 142 208 6058 25913
mp 25838 25852 25914
mp 25836 6058 25915
intro 25916
gen 25917
mp 25833 25835 25918
intro 25919
dne 25920
mp 1088 25830 25921
intro 25922
mp 272 6058 25923
intro 25924
gen 25925
mp 4469 6058 25926
intro 25927
dne 25928
intro 25929
intro 25930
gen 25931
gen 25932
gen 25933
mp 4480 25829 25934
intro 25935
* 993 1
= 25937 161
imp 25938 89
all 25939
imp 25940 89
spec 25939 1 6058
* 127 70
* 142 163
= 25944 1096
refl 25943
law 25946
subst 25945 70 5 6058 25947
= 1 25944
= 25944 1
* 127 25092
* 142 3704
= 25952 1
* 1 378
* 5 993
= 25955 59
refl 25954
law 25957
subst 25956 378 4508 25174 25958
* 2914 17
spec 24977 17 24979
* 268 17
* 1003 127
= 25963 2914
refl 25962
law 25965
subst 25964 268 2914 24987 25966
= 1 25963
spec 24994 17 25000
subst 25968 25962 25951 25969 25966
subst 25953 25962 25960 25967 25970
subst 25953 25960 25954 25961 25971
subst 25953 25954 25130 25959 25972
subst 25945 70 25092 25144 25947
subst 25950 25951 25130 25973 25974
subst 25949 25943 25130 25975 25947
subst 25121 25130 25943 25976 25178
subst 25121 25943 163 25948 25977
mp 4467 25942 25978
intro 25979
mp 25941 6058 25980
intro 25981
gen 25982
mp 1090 6058 25983
intro 25984
dne 25985
intro 25986
gen 25987
gen 25988
gen 25989
mp 4474 25936 25990
intro 25991
= 128 127
imp 25993 89
all 25994
imp 25995 89
imp 398 4371
all 25997
imp 25998 89
imp 298 25999
imp 26000 89
imp 26001 89
imp 527 26002
imp 26003 89
imp 26004 89
all 26005
imp 26006 89
imp 25996 26007
imp 3445 4459
all 26009
spec 4462 5 6058
spec 26010 5 26011
spec 26008 1 26012
mp 14461 26013 14744
gen 26014
gen 26015
mp 4465 25992 26016
intro 26017
= 25 313
imp 26019 89
all 26020
imp 26021 89
imp 26022 4459
all 26023
all 26024
imp 4462 26025
all 26026
= 25 0
imp 26028 89
all 26029
imp 26030 89
imp 26031 4459
all 26032
all 26033
ind 4462
imp 446 4361
all 26036
imp 26037 89
imp 92 26038
imp 26039 89
imp 26040 89
imp 298 26041
imp 26042 89
spec 4457 1 6058
= 70 17
imp 26045 89
all 26046
imp 26047 89
imp 446 446
imp 298 26049
all 26050
imp 26051 89
imp 26048 26052
imp 26053 89
imp 26054 89
imp 1091 26055
imp 26056 89
spec 1059 5 6058
mp 26031 26058 6058
subst 1174 5 0 26059 24705
spec 4369 1 6058
subst 26057 0 5 26060 26061
mp 26043 26044 26062
intro 26063
intro 26064
gen 26065
gen 26066
mp 26034 26035 26067
imp 1022 1459
= 1149 17
imp 26070 89
all 26071
imp 26072 89
imp 26073 89
imp 453 26074
imp 26075 89
imp 523 26076
imp 26077 89
imp 26069 26078
imp 26079 89
imp 26080 89
all 26081
spec 1208 1 6058
spec 1207 5 26083
imp 4450 89
all 26085
imp 26086 89
imp 4419 89
all 26088
imp 13343 89
all 26090
imp 26091 89
imp 26092 4459
= 25 542
imp 26094 89
all 26095
imp 26096 89
imp 26097 4459
all 26098
spec 26099 1 6058
spec 26093 17 26100
spec 282 1 6058
spec 281 127 26102
= 128 591
imp 26104 89
all 26105
imp 26106 89
spec 14087 313 14092
mp 26077 6058 6058
intro 26109
intro 26110
mp 26079 6058 26111
intro 26112
dne 26113
imp 24834 89
= 2 127
imp 26116 89
all 26117
imp 26118 89
spec 24830 17 24831
spec 112 17 6058
mp 26119 26120 26121
subst 206 0 17 6058 24857
mp 1022 6058 26123
intro 26124
mp 26115 26122 26125
mp 523 26114 26126
mp 453 6058 6058
intro 26128
intro 26129
mp 26075 26127 26130
intro 26131
dne 26132
mp 453 26108 26133
mp 26107 26134 6058
mp 3493 26103 26135
mp 393 26101 26136
imp 2390 4403
all 26138
imp 26139 89
imp 527 26140
imp 26141 89
imp 26142 89
imp 398 26143
imp 26144 89
imp 26145 89
all 26146
imp 26147 89
spec 26146 1 6058
imp 1345 3462
+ 1218 127
= 26151 142
imp 26152 89
all 26153
imp 26154 89
imp 26155 89
imp 992 26156
imp 26157 89
imp 1351 26158
imp 26159 89
imp 26150 26160
imp 26161 89
imp 2390 298
imp 527 26163
all 26164
imp 26165 89
imp 398 26166
imp 26167 89
imp 26168 89
imp 446 26169
imp 26170 89
imp 26171 26145
imp 26162 26172
imp 25752 3359
= 246 542
imp 26175 89
all 26176
imp 26177 89
+ 1379 17
= 26179 394
imp 26180 89
all 26181
imp 26182 89
imp 26183 89
imp 713 26184
imp 26185 89
imp 26178 26186
imp 26187 89
imp 26174 26188
imp 26189 89
imp 24782 298
imp 446 26191
all 26192
imp 26193 89
imp 2390 26194
imp 26195 89
imp 26196 89
imp 298 26197
imp 26198 89
imp 24782 26163
all 26200
imp 26201 89
imp 398 26202
imp 26203 89
imp 26204 89
imp 2390 26205
imp 26206 89
imp 26199 26207
imp 26190 26208
all 26209
= 542 0
imp 26211 3446
+ 14279 17
= 26213 127
imp 26214 89
all 26215
imp 26216 89
imp 26217 89
imp 2867 26218
imp 26219 89
imp 4002 26220
imp 26221 89
imp 26212 26222
imp 26223 89
imp 18159 298
imp 446 26225
all 26226
imp 26227 89
imp 24782 26228
imp 26229 89
imp 26230 89
imp 298 26231
imp 26232 89
imp 18159 4380
all 26234
imp 26235 89
imp 446 26236
imp 26237 89
imp 26238 89
imp 24782 26239
imp 26240 89
imp 26233 26241
imp 26224 26242
all 26243
all 26244
spec 4455 127 6058
spec 26245 17 26246
spec 26210 5 26247
spec 26173 1 26248
mp 4442 26249 6058
mp 4419 26250 6058
mp 4450 26149 26251
intro 26252
mp 26148 6058 26253
intro 26254
gen 26255
mp 26089 26137 26256
intro 26257
dne 26258
mp 26087 6058 26259
intro 26260
gen 26261
mp 26082 26084 26262
intro 26263
dne 26264
mp 4459 6058 26265
intro 26266
subst 26057 0 5 24706 26061
mp 26043 26044 26268
intro 26269
mp 4459 6058 26270
intro 26271
mp 4223 26267 26272
intro 26273
dne 26274
intro 26275
gen 26276
gen 26277
intro 26278
gen 26279
mp 26027 26068 26280
mp 4463 26018 26281
intro 26282
imp 398 26163
all 26284
imp 26285 89
imp 398 26286
imp 26287 89
imp 26288 89
imp 527 26289
imp 26290 89
imp 26291 26145
imp 2390 4371
all 26293
imp 26294 89
imp 298 26295
imp 26296 89
imp 26297 89
imp 398 26298
imp 26299 89
imp 446 26163
all 26301
imp 26302 89
imp 398 26303
imp 26304 89
imp 26305 89
imp 298 26306
imp 26307 89
imp 26300 26308
all 26309
spec 4391 17 6058
spec 26310 127 26311
spec 26292 1 26312
+ 142 1218
= 1296 26314
imp 26315 89
all 26316
imp 26317 89
imp 26318 89
all 26319
imp 26320 89
+ 142 1377
+ 394 1379
= 26322 26323
imp 26324 89
all 26325
imp 26326 89
imp 26327 89
all 26328
imp 26329 89
imp 26171 26291
imp 26330 26331
+ 394 14272
+ 127 14279
= 26333 26334
imp 26335 89
all 26336
imp 26337 89
imp 26338 89
all 26339
imp 26340 89
imp 398 26191
all 26342
imp 26343 89
imp 2390 26344
imp 26345 89
imp 26346 89
imp 527 26347
imp 26348 89
imp 26349 26199
imp 26341 26350
all 26351
+ 142 14297
+ 127 14298
= 26353 26354
imp 26355 89
all 26356
imp 26357 89
imp 26358 89
all 26359
imp 26360 89
imp 527 26225
all 26362
imp 26363 89
imp 24782 26364
imp 26365 89
imp 26366 89
imp 446 26367
imp 26368 89
imp 26369 26233
imp 26361 26370
all 26371
all 26372
spec 4424 127 6058
spec 26373 5 26374
spec 26352 17 26375
spec 26332 1 26376
imp 1345 1147
= 1365 142
imp 26379 89
all 26380
imp 26381 89
imp 26382 89
imp 1002 26383
imp 26384 89
imp 1351 26385
imp 26386 89
imp 26378 26387
imp 26388 89
+ 17 1377
= 26390 26323
imp 26391 89
all 26392
imp 26393 89
imp 26394 89
all 26395
imp 26396 89
imp 26389 26397
imp 1023 3536
= 1176 394
imp 26400 89
all 26401
imp 26402 89
imp 26403 89
imp 409 26404
imp 26405 89
imp 255 26406
imp 26407 89
imp 26399 26408
imp 26409 89
+ 542 268
= 1079 26411
imp 26412 89
all 26413
imp 26414 89
imp 26415 89
all 26416
imp 26417 89
imp 26410 26418
all 26419
spec 1198 17 6058
spec 26420 127 26421
spec 26398 5 26422
mp 4442 26423 6058
mp 26321 26377 26424
mp 4419 26425 6058
mp 4411 26313 26426
intro 26427
intro 26428
gen 26429
gen 26430
gen 26431
gen 26432
mp 4456 26283 26433
intro 26434
+ 127 69
+ 0 70
= 26436 26437
imp 26438 89
all 26439
imp 26440 89
imp 26441 89
all 26442
imp 26443 89
spec 1093 1 6058
spec 1092 5 26445
+ 142 69
= 26447 26437
imp 26448 89
all 26449
imp 26450 89
imp 26451 89
all 26452
imp 26453 89
+ 142 70
= 26436 26455
imp 26456 89
all 26457
imp 26458 89
imp 26459 89
all 26460
imp 26461 89
+ 142 163
+ 394 268
= 26463 26464
imp 26465 89
all 26466
imp 26467 89
imp 26468 89
all 26469
imp 26470 89
+ 394 163
= 26472 1318
imp 26473 89
all 26474
imp 26475 89
imp 26476 89
all 26477
imp 26478 89
= 26463 1318
imp 26480 89
all 26481
imp 26482 89
imp 26483 89
all 26484
imp 26485 89
imp 26479 26486
imp 26471 26487
+ 394 1003
= 26489 1106
imp 26490 89
all 26491
imp 26492 89
imp 26493 89
all 26494
imp 26495 89
= 26489 1097
imp 26497 89
all 26498
imp 26499 89
imp 26500 89
all 26501
imp 26502 89
imp 1104 26503
imp 26496 26504
all 26505
spec 1316 1 6058
spec 1315 5 26507
spec 26506 17 26508
spec 26488 0 26509
+ 127 70
= 26447 26511
imp 26512 89
all 26513
imp 26514 89
imp 26515 89
all 26516
imp 26517 89
= 1079 26464
imp 26519 89
all 26520
imp 26521 89
imp 26522 89
all 26523
imp 26524 89
imp 26479 26525
spec 1116 1 6058
spec 1115 17 26527
spec 26526 5 26528
= 70 394
imp 26530 89
all 26531
imp 26532 89
+ 17 1379
= 1378 26534
imp 26535 89
all 26536
imp 26537 89
imp 26538 89
all 26539
imp 26540 89
imp 26541 26479
imp 26533 26542
= 268 542
imp 26544 89
all 26545
imp 26546 89
+ 127 14272
+ 17 14279
= 26548 26549
imp 26550 89
all 26551
imp 26552 89
imp 26553 89
all 26554
imp 26555 89
imp 26556 1104
imp 26547 26557
all 26558
spec 4401 1 6058
spec 4400 127 26560
spec 26559 17 26561
spec 26543 5 26562
mp 4408 6058 6058
intro 26564
intro 26565
mp 4410 6058 26566
intro 26567
dne 26568
mp 527 6058 6058
intro 26570
intro 26571
mp 4407 26569 26572
intro 26573
dne 26574
mp 527 26563 26575
mp 1235 26576 6058
mp 26518 26529 26577
mp 26462 26510 26578
spec 1247 1 6058
spec 1246 17 26580
mp 446 6058 6058
intro 26582
intro 26583
mp 4410 6058 26584
intro 26585
dne 26586
mp 446 26581 26587
mp 26454 26579 26588
mp 26444 26446 26589
mp 298 6058 26590
mp 527 6058 26575
imp 2390 446
imp 398 26593
all 26594
imp 26595 89
imp 26533 26596
imp 26597 89
imp 26598 89
imp 24775 26599
mp 26598 6058 6058
intro 26601
intro 26602
mp 26600 6058 26603
intro 26604
dne 26605
mp 26595 6058 6058
intro 26607
intro 26608
mp 26597 26606 26609
intro 26610
dne 26611
spec 26594 1 26612
+ 394 69
= 26614 26437
imp 26615 89
all 26616
imp 26617 89
imp 26618 89
all 26619
imp 26620 89
spec 1092 127 26445
= 26614 26455
imp 26623 89
all 26624
imp 26625 89
imp 26626 89
all 26627
imp 26628 89
+ 542 163
= 26630 26464
imp 26631 89
all 26632
imp 26633 89
imp 26634 89
all 26635
imp 26636 89
= 26630 1318
imp 26638 89
all 26639
imp 26640 89
imp 26641 89
all 26642
imp 26643 89
imp 26479 26644
imp 26637 26645
+ 549 1003
= 26647 1106
imp 26648 89
all 26649
imp 26650 89
imp 26651 89
all 26652
imp 26653 89
= 26647 1097
imp 26655 89
all 26656
imp 26657 89
imp 26658 89
all 26659
imp 26660 89
imp 1104 26661
imp 26654 26662
all 26663
spec 1315 127 26507
spec 26664 17 26665
spec 26646 0 26666
+ 394 70
= 26447 26668
imp 26669 89
all 26670
imp 26671 89
imp 26672 89
all 26673
imp 26674 89
spec 26526 127 26528
= 70 542
imp 26677 89
all 26678
imp 26679 89
= 26333 26549
imp 26681 89
all 26682
imp 26683 89
imp 26684 89
all 26685
imp 26686 89
imp 26687 26479
imp 26680 26688
= 268 549
imp 26690 89
all 26691
imp 26692 89
+ 127 14297
+ 17 14298
= 26694 26695
imp 26696 89
all 26697
imp 26698 89
imp 26699 89
all 26700
imp 26701 89
imp 26702 1104
imp 26693 26703
all 26704
spec 4400 142 26560
spec 26705 17 26706
spec 26689 127 26707
mp 398 26708 6058
+ 542 14272
= 26710 26549
imp 26711 89
all 26712
imp 26713 89
imp 26714 89
all 26715
imp 26716 89
+ 17 14272
+ 542 14279
= 26718 26719
imp 26720 89
all 26721
imp 26722 89
imp 26723 89
all 26724
imp 26725 89
imp 26717 26726
+ 17 14297
= 26728 26354
imp 26729 89
all 26730
imp 26731 89
imp 26732 89
all 26733
imp 26734 89
imp 26702 26735
all 26736
spec 1116 142 6058
spec 26737 127 26738
spec 26727 17 26739
mp 1387 26740 6058
mp 26330 26709 26741
mp 26675 26676 26742
mp 26629 26667 26743
mp 446 26581 6058
mp 26454 26744 26745
mp 26621 26622 26746
mp 527 26613 26747
mp 398 26748 6058
intro 26749
intro 26750
gen 26751
mp 4413 26592 26752
intro 26753
mp 4416 26591 26754
intro 26755
intro 26756
intro 26757
gen 26758
gen 26759
gen 26760
gen 26761
mp 4425 26435 26762
intro 26763
+ 127 1379
= 26322 26765
imp 26766 89
all 26767
imp 26768 89
imp 26769 89
all 26770
imp 26771 89
+ 142 14279
= 26333 26773
imp 26774 89
all 26775
imp 26776 89
imp 26777 89
all 26778
imp 26779 89
+ 542 14297
+ 394 14298
= 26781 26782
imp 26783 89
all 26784
imp 26785 89
imp 26786 89
all 26787
imp 26788 89
* 549 378
+ 394 26790
= 26791 26773
imp 26792 89
all 26793
imp 26794 89
spec 26787 69 6058
* 542 69
+ 142 26797
* 542 70
+ 127 26799
= 26798 26800
spec 26793 70 6058
= 26791 1
* 25708 5
+ 142 26804
* 549 127
* 26806 17
+ 394 26807
= 26808 1
+ 394 25708
= 26810 1
= 26322 1
+ 127 25709
* 26806 5
+ 142 26814
= 26815 1
* 17 542
* 1 26817
+ 26818 127
* 549 163
+ 142 26820
= 1 26821
= 26821 1
+ 127 26818
spec 14648 26818 14649
= 26821 143
= 26820 1
* 542 25092
* 549 3704
= 26829 1
* 1 25708
* 5 26806
= 26832 59
spec 14281 17 14282
refl 26831
law 26835
subst 26833 25708 26817 26834 26836
* 14267 17
* 2817 1
* 5 14279
= 26839 26840
spec 85 542 24978
spec 26841 17 26842
* 1379 17
* 14272 127
= 26845 2914
refl 26844
law 26847
subst 26846 1379 14267 14283 26848
= 1 26845
* 14272 1
* 549 59
= 26851 26852
spec 21138 1 21139
spec 26853 17 26854
subst 26850 26844 26828 26855 26848
subst 26830 26844 26838 26849 26856
subst 26830 26838 26831 26843 26857
subst 26830 26831 26818 26837 26858
= 26820 14279
refl 26799
law 26861
subst 26860 70 25092 25144 26862
subst 26827 26828 26818 26859 26863
refl 26800
law 26865
subst 26826 26799 26818 26864 26866
subst 26823 26824 26819 26825 26867
subst 26822 26800 26819 26868 26866
= 26815 143
= 26814 1
* 26817 1
* 127 549
* 26873 5
= 26874 1
* 17 14267
* 127 2817
= 26877 1
* 25092 542
spec 25138 542 25139
* 70 542
* 163 549
= 26882 14280
refl 26881
law 26884
subst 26883 70 25092 25144 26885
= 1 26882
spec 25151 542 25154
subst 26887 26881 26876 26888 26885
subst 26878 26881 26879 26886 26889
subst 26878 26879 26818 26880 26890
* 17 1379
* 127 14272
= 26893 268
refl 26892
law 26895
subst 26894 1379 14267 14283 26896
* 26873 1
* 127 14279
= 26898 26899
spec 25152 542 25153
spec 26900 1 26901
subst 26875 26892 26876 26897 26902
subst 26875 26876 26818 26891 26903
= 26814 64
refl 25709
law 26906
subst 26905 25708 26817 26834 26907
subst 26871 26872 26818 26904 26908
refl 26813
law 26910
subst 26870 25709 26818 26909 26911
subst 26816 26824 26819 26825 26912
subst 26816 26819 26800 26869 26913
+ 142 64
= 26322 26915
= 1 26806
refl 25708
law 26918
subst 26917 25708 394 6058 26919
refl 1228
law 26921
subst 26916 394 25708 26920 26922
subst 26812 26813 26800 26914 26923
subst 26811 1228 26800 26924 6058
+ 394 25092
= 26808 26926
refl 26805
law 26928
subst 26927 25708 394 6058 26929
subst 26809 1227 26800 26925 26930
* 5 26817
+ 26932 142
= 1 26808
+ 142 26932
spec 14580 26932 14581
= 26808 1735
= 26807 1
* 26817 5
* 26873 17
= 26940 1
* 17 2763
* 17 549
* 127 26943
= 26944 1
* 24905 542
= 25162 25122
spec 25874 17 25875
spec 26947 542 26948
* 69 542
* 378 549
= 26951 14280
refl 26950
law 26953
subst 26952 69 24905 24913 26954
= 1 26951
= 4466 25943
spec 25152 5 25153
spec 26957 542 26958
subst 26956 26950 26942 26959 26954
subst 26945 26950 26946 26955 26960
subst 26945 26946 26932 26949 26961
* 17 1377
* 127 2438
= 26964 268
refl 26963
law 26966
subst 26965 1377 2763 14324 26967
spec 26900 5 26901
subst 26941 26963 26942 26968 26969
subst 26941 26942 26932 26962 26970
= 26807 25092
refl 26804
law 26973
subst 26972 25708 26817 26834 26974
subst 26938 26939 26932 26971 26975
subst 26937 26804 26932 26976 26929
subst 26809 26935 26933 26936 26977
subst 26934 26805 26933 26978 26929
= 26791 1735
= 26790 1
* 542 24905
* 549 4508
= 26983 1
* 5 25708
* 17 26806
= 26986 70
refl 26985
law 26988
subst 26987 25708 26817 26834 26989
* 2763 17
* 26943 1
* 17 14279
= 26992 26993
spec 25874 542 25875
spec 26994 17 26995
* 1377 17
* 2438 127
= 26998 2914
refl 26997
law 27000
subst 26999 1377 2763 14324 27001
= 1 26998
* 2438 1
* 549 70
= 27004 27005
spec 21138 5 21139
spec 27006 17 27007
subst 27003 26997 26982 27008 27001
subst 26984 26997 26991 27002 27009
subst 26984 26991 26985 26996 27010
subst 26984 26985 26932 26990 27011
= 26790 14279
refl 26797
law 27014
subst 27013 69 24905 24913 27015
subst 26981 26982 26932 27012 27016
refl 26798
law 27018
subst 26980 26797 26932 27017 27019
subst 26803 26935 26933 26936 27020
subst 26803 26933 26805 26979 27021
subst 26803 26805 26800 26931 27022
mp 26801 26802 27023
intro 27024
mp 26795 26796 27025
intro 27026
mp 26789 6058 27027
intro 27028
gen 27029
mp 1231 6058 27030
intro 27031
dne 27032
mp 26780 6058 27033
intro 27034
gen 27035
mp 1234 6058 27036
intro 27037
dne 27038
mp 26772 6058 27039
intro 27040
gen 27041
mp 4395 6058 27042
intro 27043
dne 27044
intro 27045
intro 27046
gen 27047
gen 27048
gen 27049
gen 27050
mp 4402 26764 27051
intro 27052
mp 4376 6058 6058
intro 27054
intro 27055
mp 4378 6058 27056
intro 27057
dne 27058
mp 4375 27059 14132
intro 27060
dne 27061
mp 298 6058 27062
mp 4378 6058 26584
intro 27064
dne 27065
mp 446 6058 27066
imp 527 446
imp 398 27068
all 27069
imp 27070 89
imp 1436 27071
imp 27072 89
imp 27073 89
imp 24775 27074
mp 27073 6058 6058
intro 27076
intro 27077
mp 27075 6058 27078
intro 27079
dne 27080
mp 27070 6058 6058
intro 27082
intro 27083
mp 27072 27081 27084
intro 27085
dne 27086
spec 27069 1 27087
mp 527 27088 6058
mp 446 27089 6058
intro 27090
intro 27091
gen 27092
mp 4382 27067 27093
intro 27094
mp 4385 27063 27095
intro 27096
intro 27097
gen 27098
gen 27099
gen 27100
mp 4392 27053 27101
intro 27102
mp 102 6058 25813
spec 92 1 6058
mp 92 6058 27105
intro 6058
intro 27107
gen 27108
mp 4363 27106 27109
intro 27110
mp 4366 27104 27111
intro 27112
gen 27113
mp 4370 27103 27114
intro 27115
imp 409 4359
all 27117
all 27118
imp 24731 4359
spec 27118 208 6058
spec 27120 1 27121
mp 24727 27122 24743
gen 27123
intro 27124
all 27120
imp 27118 27126
all 27127
imp 24753 4359
all 27129
ind 27118
mp 27130 27131 24768
spec 4238 1 6058
imp 24651 1716
imp 259 27134
spec 225 51 6058
spec 27135 1 27136
mp 206 6058 24858
intro 27138
mp 14160 24833 27139
mp 259 27137 27140
refl 51
law 27142
subst 772 51 1 6058 27143
mp 772 6058 27144
intro 27145
mp 24651 27141 27146
mp 1716 27133 27147
mp 1723 27148 6058
imp 1722 4324
imp 27150 89
imp 27151 89
all 27152
imp 27153 89
imp 453 4359
spec 27155 1 6058
mp 409 27156 6058
mp 1716 24654 6058
mp 24650 27158 24662
intro 27159
mp 1564 27157 27160
imp 527 89
imp 1722 27162
imp 27163 89
imp 27164 89
all 27165
imp 27166 89
spec 27165 1 6058
spec 24931 17 24932
mp 298 27169 6058
mp 1436 27170 6058
mp 446 14112 27171
intro 27172
mp 27151 27168 27173
intro 27174
intro 27175
mp 298 27176 25213
intro 27177
mp 1722 27178 25218
intro 27179
mp 4355 27180 6058
mp 27167 6058 27181
intro 27182
gen 27183
mp 4357 27161 27184
intro 27185
dne 27186
intro 27187
mp 409 6058 6058
intro 27189
intro 27190
mp 4229 6058 27191
intro 27192
dne 27193
mp 409 27188 27194
intro 27195
mp 4229 6058 24657
intro 27197
dne 27198
mp 1716 27196 27199
intro 27200
mp 4230 6058 6058
intro 27202
intro 27203
mp 4232 6058 27204
intro 27205
dne 27206
mp 4230 27201 27207
intro 27208
mp 4232 6058 14132
intro 27210
dne 27211
mp 298 27209 27212
intro 27213
mp 4233 27214 6058
mp 27154 6058 27215
intro 27216
gen 27217
mp 4235 27149 27218
intro 27219
dne 27220
mp 4358 6058 27221
intro 27222
imp 92 89
imp 1722 27224
imp 27225 89
spec 4356 1 6058
mp 92 14112 27105
intro 27228
mp 27226 27227 27229
intro 27230
mp 4358 6058 27231
intro 27232
mp 1723 27223 27233
intro 27234
dne 27235
mp 4358 6058 27236
intro 27237
* 1558 1
= 27239 5
imp 27240 89
all 27241
imp 27242 89
imp 27243 89
imp 4353 27244
imp 27245 89
spec 4356 1558 6058
mp 4353 6058 6058
spec 102 1558 6058
subst 27243 0 1 14167 27249
mp 27243 27248 27250
intro 27251
mp 27246 27247 27252
intro 27253
mp 4358 6058 27254
intro 27255
mp 207 27238 27256
intro 27257
dne 27258
intro 27259
intro 27260
imp 967 4359
spec 27262 1 6058
mp 453 27263 25253
intro 27264
gen 27265
mp 27118 27261 27266
intro 27267
gen 27268
intro 27269
gen 27270
mp 27128 27132 27271
mp 27119 27125 27272
mp 4360 27116 27273
intro 27274
= 8 51
imp 27276 89
all 27277
imp 27278 89
imp 4346 89
imp 27279 27280
imp 1716 27281
all 27282
+ 3262 1
* 1558 1558
= 27284 27285
imp 27286 89
all 27287
imp 27288 89
= 27284 3166
imp 27290 89
all 27291
imp 27292 89
imp 219 27280
imp 1716 27294
all 27295
imp 27296 4353
imp 27293 27297
imp 4342 27298
spec 4337 1558 6058
spec 27299 51 27300
+ 1558 0
= 27302 1558
spec 4340 0 6058
= 27302 1
+ 51 51
= 1 27306
= 27306 1
+ 51 0
s 27309
= 27310 208
add0 51
law 27312
refl 27310
law 27314
subst 27311 27309 51 27313 27315
addS 51 0
law 27317
subst 27308 27310 1558 27316 27318
refl 27306
law 27320
subst 27307 27306 1558 27319 27321
refl 1558
law 27323
subst 4347 1558 27306 27322 27324
+ 27306 0
add0 27306
law 27327
= 27302 13926
refl 27302
law 27330
subst 27329 1558 27306 27322 27331
subst 27305 27326 27306 27328 27332
subst 27305 27306 1558 27325 27333
mp 27303 27304 27334
intro 27335
mp 4342 27301 27336
+ 3262 51
= 27338 27285
spec 27287 51 6058
= 27338 1
+ 51 27306
+ 51 27342
= 1 27285
= 27285 1
* 27306 27306
= 27346 1
+ 27306 27306
+ 27306 1
+ 51 246
= 27349 27350
spec 13498 51 13499
spec 27351 27306 27352
* 51 27306
+ 27354 27354
= 27355 1
+ 27306 27354
= 27357 27349
= 27354 1
+ 4251 4251
= 27360 1
+ 51 4251
= 27362 246
refl 27362
law 27364
subst 27363 4251 51 18505 27365
+ 1 4251
= 27360 27367
refl 27360
law 27369
subst 27368 4251 51 18505 27370
subst 27361 27362 27306 27366 27371
spec 18512 51 18518
subst 27359 27360 27306 27372 27373
refl 27357
law 27375
subst 27358 27354 27306 27374 27376
+ 1 27354
= 27355 27378
refl 27355
law 27380
subst 27379 27354 27306 27374 27381
subst 27356 27357 27348 27377 27382
* 27306 1
+ 55 55
= 27384 27385
spec 18436 51 18437
spec 27386 27306 27387
subst 27347 27355 27348 27383 27388
subst 27347 27348 27343 27353 27389
* 27306 1558
= 27391 27384
refl 27391
law 27393
subst 27392 1558 27306 27322 27394
* 1 1558
= 27285 27396
refl 27285
law 27398
subst 27397 1558 27306 27322 27399
subst 27345 27391 27346 27395 27400
subst 27345 27346 27343 27390 27401
subst 27344 27285 27343 27402 27399
+ 27342 51
= 27404 1
+ 27306 51
+ 51 27406
= 27407 246
spec 27351 51 27352
refl 27407
law 27410
subst 27408 27406 27342 27409 27411
+ 27342 1
+ 51 27349
= 27413 27414
spec 13498 27306 13499
spec 27415 51 27416
subst 27405 27407 27343 27412 27417
= 27338 13921
= 3262 1
s 27306
= 1 27406
= 27406 1
s 27326
= 27424 208
refl 27424
law 27426
subst 27425 27326 27306 27328 27427
addS 27306 0
law 27429
subst 27423 27424 27421 27428 27430
refl 27406
law 27432
subst 27422 27406 27421 27431 27433
= 3262 208
refl 3262
law 27436
subst 27435 1558 27306 27322 27437
subst 27420 27421 27406 27434 27438
subst 27420 27406 27342 27409 27439
refl 27338
law 27441
subst 27419 3262 27342 27440 27442
subst 27341 27404 27343 27418 27443
subst 27341 27343 27285 27403 27444
mp 27339 27340 27445
intro 27446
mp 27289 27337 27447
= 1559 51
imp 27449 89
all 27450
imp 27451 89
spec 196 51 6058
imp 123 1716
imp 4291 27454
all 27455
spec 140 1558 6058
spec 27456 1 27457
spec 27455 51 27458
mp 1716 27459 6058
mp 27279 27460 6058
mp 27452 27453 27461
intro 27462
intro 27463
intro 27464
gen 27465
mp 27283 27448 27466
mp 4353 27275 27467
intro 27468
= 3161 142
imp 27470 89
all 27471
imp 27472 89
= 592 3166
imp 27474 89
all 27475
imp 27476 89
imp 27477 89
imp 27473 27478
imp 27479 89
imp 27480 123
all 27481
imp 27482 4324
imp 1716 27483
all 27484
imp 27485 89
imp 4291 27486
imp 27487 89
imp 4333 27488
imp 27488 4333
imp 27490 89
imp 27489 27491
spec 4322 5 6058
mp 27490 6058 6058
intro 27494
intro 27495
mp 27492 27493 27496
intro 27497
dne 27498
imp 294 27162
imp 1716 27500
spec 27501 1 6058
mp 1716 27502 6058
imp 3651 89
imp 27504 294
spec 3153 5 6058
spec 27505 1 27506
imp 27480 89
all 27508
spec 4279 17 6058
= 592 142
imp 27511 89
all 27512
imp 27513 89
spec 196 127 6058
* 313 313
+ 27516 1
= 27517 142
imp 27518 89
all 27519
imp 27520 89
= 592 27516
imp 27522 89
all 27523
imp 27524 89
* 591 591
= 864 27526
imp 27527 89
all 27528
imp 27529 89
+ 27526 1
= 27531 5
imp 27532 89
all 27533
imp 27534 89
imp 27535 14686
imp 27530 27536
= 3230 17
imp 27538 89
all 27539
imp 27540 89
imp 123 13403
imp 27541 27542
all 27543
spec 140 313 6058
spec 27544 3179 27545
spec 27537 127 27546
mp 27525 27547 6058
= 27517 369
imp 27549 89
all 27550
imp 27551 89
= 27531 3155
imp 27553 89
all 27554
imp 27555 89
= 3156 5
imp 27557 89
all 27558
imp 27559 89
imp 27560 27535
imp 27556 27561
+ 4003 1
= 27563 17
imp 27564 89
all 27565
imp 27566 89
= 27563 5
imp 27568 89
all 27569
imp 27570 89
imp 123 27571
imp 27567 27572
all 27573
spec 140 3179 6058
spec 27574 764 27575
spec 27562 127 27576
= 27531 69
imp 27578 89
all 27579
imp 27580 89
imp 4195 27581
imp 3647 27582
= 864 127
imp 27584 89
all 27585
imp 27586 89
* 593 17
+ 27588 1
= 27589 163
imp 27590 89
all 27591
imp 27592 89
imp 123 27593
imp 27587 27594
all 27595
= 3230 127
imp 27597 89
all 27598
imp 27599 89
* 1780 17
+ 27601 1
= 27602 163
imp 27603 89
all 27604
imp 27605 89
imp 123 27606
imp 27600 27607
all 27608
all 27609
spec 172 183 6058
spec 27610 1 27611
spec 27596 183 27612
spec 27583 1 27613
imp 136 4195
imp 750 27615
imp 123 14686
imp 1743 27617
all 27618
spec 140 183 6058
spec 27619 5 27620
spec 27616 1 27621
mp 971 27622 6058
= 3161 394
imp 27624 89
all 27625
imp 27626 89
= 864 3166
imp 27628 89
all 27629
imp 27630 89
imp 27631 89
imp 27627 27632
imp 27633 89
imp 27634 136
spec 27635 1 6058
mp 27480 27636 6058
mp 123 27623 27637
mp 3651 27614 27638
mp 3651 27639 27638
mp 27552 27577 27640
mp 27473 6058 6058
intro 27642
intro 27643
mp 27479 6058 27644
intro 27645
dne 27646
mp 27473 27641 27647
mp 27521 27548 27648
mp 27514 27515 27649
mp 89 6058 27650
intro 27651
gen 27652
mp 27509 27510 27653
intro 27654
dne 27655
intro 27656
mp 3151 27507 27657
mp 219 27503 27658
mp 446 27659 6058
intro 27660
intro 27661
intro 27662
gen 27663
mp 27485 24822 27664
intro 27665
mp 27488 27499 27666
intro 27667
intro 27668
intro 27669
gen 27670
gen 27671
mp 4338 27469 27672
intro 27673
mp 1716 6058 24660
imp 3173 89
all 27676
spec 4279 5 6058
imp 3651 1723
imp 1563 27679
imp 1068 27680
spec 4295 5 6058
spec 27681 17 27682
mp 1436 27683 6058
mp 4291 27684 6058
= 695 183
imp 27686 89
all 27687
imp 27688 89
imp 201 3651
imp 27689 27690
spec 23089 208 23090
spec 27691 17 27692
imp 136 23617
spec 190 5 6058
spec 27694 1 27695
imp 27480 136
spec 27697 1 6058
mp 3173 27698 6058
mp 123 27696 27699
mp 188 27693 27700
imp 27480 967
spec 4308 17 6058
mp 1563 6058 6058
intro 27704
intro 27705
mp 1569 6058 27706
intro 27707
dne 27708
mp 1563 27703 27709
spec 27702 1 27710
mp 3173 27711 6058
mp 453 27701 27712
mp 1289 27685 27713
mp 1570 27714 6058
mp 89 6058 27715
intro 27716
gen 27717
mp 27677 27678 27718
intro 27719
dne 27720
intro 27721
intro 27722
intro 27723
gen 27724
mp 4314 27675 27725
intro 27726
intro 27727
mp 4318 6058 27728
mp 1716 27133 6058
mp 1723 27730 6058
imp 27634 123
all 27732
imp 27733 27162
imp 1716 27734
spec 27735 1 6058
spec 4226 1 6058
spec 4225 17 27737
= 64 17
spec 444 5 6058
= 24905 1
subst 27741 59 17 6058 25317
mp 27739 27740 27742
intro 27743
mp 446 27738 27744
= 246 1558
imp 27746 89
all 27747
imp 27748 89
imp 1716 259
imp 27749 27750
imp 123 259
imp 255 27752
all 27753
spec 140 51 6058
spec 27754 1558 27755
spec 27751 17 27756
spec 117 51 6058
mp 27749 27757 27758
mp 1563 27759 6058
mp 523 24835 27760
mp 24834 27761 24839
intro 27762
mp 4475 27745 27763
mp 206 27764 24858
intro 27765
mp 14160 24833 27766
mp 259 27137 27767
imp 3651 1011
spec 204 5 6058
spec 27769 17 27770
mp 1289 27771 6058
spec 53 5 6058
subst 26045 51 1 24662 27773
subst 24851 59 5 27774 24848
subst 1010 59 17 6058 27775
mp 3446 27772 27776
intro 27777
mp 772 27778 27144
intro 27779
mp 24651 27768 27780
mp 1716 27736 27781
= 3156 142
imp 27783 89
all 27784
imp 27785 89
+ 24888 1
= 27787 394
imp 27788 89
all 27789
imp 27790 89
imp 27791 27635
= 3156 542
imp 27793 89
all 27794
imp 27795 89
= 3161 542
imp 27797 89
all 27798
imp 27799 89
= 3230 3166
imp 27801 89
all 27802
imp 27803 89
imp 27804 89
imp 27800 27805
imp 27806 89
imp 27807 123
imp 27796 27808
all 27809
spec 3177 127 6058
spec 27810 5 27811
spec 27792 1 27812
all 1027
imp 27814 89
= 3156 378
imp 27816 89
all 27817
imp 27818 89
= 27787 993
imp 27820 89
all 27821
imp 27822 89
= 27787 5
imp 27824 89
all 27825
imp 27826 89
imp 14441 27827
imp 27823 27828
+ 3842 1
= 27830 17
imp 27831 89
all 27832
imp 27833 89
= 27830 5
imp 27835 89
all 27836
imp 27837 89
imp 123 27838
imp 27834 27839
all 27840
spec 140 369 6058
spec 27841 69 27842
spec 27829 127 27843
= 27787 1003
imp 27845 89
all 27846
imp 27847 89
imp 136 27848
imp 3441 27849
= 143 394
imp 27851 89
all 27852
imp 27853 89
= 162 1215
imp 27855 89
all 27856
imp 27857 89
imp 123 27858
imp 27854 27859
all 27860
= 1735 127
imp 27862 89
all 27863
imp 27864 89
+ 2145 1
= 27866 163
imp 27867 89
all 27868
imp 27869 89
imp 123 27870
imp 27865 27871
all 27872
all 27873
spec 172 5 6058
spec 27874 17 27875
spec 27861 5 27876
spec 27850 5 27877
imp 132 89
imp 665 89
imp 27880 393
spec 221 17 6058
spec 27881 5 27882
mp 27879 27883 6058
mp 405 27878 27884
mp 14461 27885 14744
mp 27819 27844 27886
= 69 127
= 378 1
imp 27889 14441
spec 125 69 6058
spec 27890 127 27891
mp 27888 27892 6058
mp 27815 27887 27893
mp 27786 27813 27894
mp 27480 27895 6058
intro 27896
gen 27897
mp 27482 27782 27898
mp 446 27899 27744
mp 89 6058 27900
intro 27901
all 27697
spec 27735 5 6058
mp 4291 27904 6058
= 27787 142
imp 27906 89
all 27907
imp 27908 89
= 27830 394
imp 27910 89
all 27911
imp 27912 89
imp 27634 665
imp 27913 27914
spec 27810 17 27811
spec 27915 1 27916
= 27787 378
imp 27918 89
all 27919
imp 27920 89
= 27830 993
imp 27922 89
all 27923
imp 27924 89
imp 14441 27838
imp 27925 27926
* 394 394
+ 27928 1
= 27929 17
imp 27930 89
all 27931
imp 27932 89
= 27929 5
imp 27934 89
all 27935
imp 27936 89
imp 123 27937
imp 27933 27938
all 27939
spec 140 3155 6058
spec 27940 69 27941
spec 27927 127 27942
= 143 142
imp 27944 89
all 27945
imp 27946 89
= 27830 1003
imp 27948 89
all 27949
imp 27950 89
imp 665 27951
imp 27947 27952
= 1735 394
imp 27954 89
all 27955
imp 27956 89
= 27866 1215
imp 27958 89
all 27959
imp 27960 89
imp 123 27961
imp 27957 27962
all 27963
= 1911 127
imp 27965 89
all 27966
imp 27967 89
+ 25708 1
= 27969 163
imp 27970 89
all 27971
imp 27972 89
imp 123 27973
imp 27968 27974
all 27975
all 27976
spec 172 17 6058
spec 27977 17 27978
spec 27964 17 27979
spec 27953 5 27980
spec 107 17 6058
mp 25996 27981 27982
mp 132 27983 6058
mp 27921 27943 27984
mp 27815 27985 27893
mp 27909 27917 27986
mp 27480 27987 6058
intro 27988
gen 27989
mp 27903 27905 27990
mp 1436 27991 6058
mp 89 6058 27992
intro 27993
mp 215 27902 27994
intro 27995
dne 27996
mp 89 6058 27997
intro 27998
gen 27999
mp 297 6058 28000
intro 28001
dne 28002
intro 28003
mp 409 28004 27194
intro 28005
mp 1716 28006 27199
intro 28007
mp 4230 28008 27207
intro 28009
mp 298 28010 27212
intro 28011
mp 4233 28012 6058
mp 89 6058 28013
intro 28014
gen 28015
mp 4235 27731 28016
intro 28017
dne 28018
intro 28019
dne 28020
intro 28021
mp 4314 6058 6058
intro 28023
intro 28024
mp 4316 6058 28025
intro 28026
dne 28027
mp 4314 28022 28028
intro 28029
mp 4316 6058 24657
intro 28031
dne 28032
mp 1716 28030 28033
intro 28034
mp 4317 28035 6058
intro 28036
mp 4319 27729 28037
intro 28038
gen 28039
mp 4323 27674 28040
intro 28041
imp 3173 453
imp 1563 28043
spec 4305 5 6058
spec 28044 1 28045
mp 4291 28046 6058
mp 3855 28047 6058
intro 28048
gen 28049
intro 28050
gen 28051
mp 4309 28042 28052
intro 28053
spec 14396 1 14397
= 3156 17
imp 28056 89
all 28057
imp 28058 89
= 184 3155
imp 28060 89
all 28061
imp 28062 89
= 695 24888
imp 28064 89
all 28065
imp 28066 89
imp 27827 3651
imp 28067 28068
spec 23089 369 23090
spec 28069 5 28070
spec 4301 5 6058
mp 4291 28072 6058
mp 28063 28071 28073
= 3156 369
imp 28075 89
all 28076
imp 28077 89
= 27787 3155
imp 28079 89
all 28080
imp 28081 89
imp 27560 27827
imp 28082 28083
spec 27841 764 27842
spec 28084 5 28085
= 27787 69
imp 28087 89
all 28088
imp 28089 89
imp 136 28090
imp 132 28091
spec 27874 1 27875
spec 170 5 28093
spec 28092 1 28094
mp 123 28095 6058
mp 123 28096 6058
mp 28078 28086 28097
mp 3848 6058 6058
intro 28099
intro 28100
mp 3854 6058 28101
intro 28102
dne 28103
mp 3848 28098 28104
mp 28059 28074 28105
mp 23075 23076 28106
intro 28107
mp 215 28055 28108
intro 28109
intro 28110
gen 28111
gen 28112
mp 4306 28054 28113
intro 28114
+ 1766 1
= 28116 369
imp 28117 89
all 28118
imp 28119 89
= 7 1766
imp 28121 89
all 28122
imp 28123 89
= 184 5202
imp 28125 89
all 28126
imp 28127 89
= 24796 5
imp 28129 89
all 28130
imp 28131 89
imp 28132 201
imp 28128 28133
s 55
spec 14090 28135 14091
spec 28134 764 28136
= 208 28135
imp 13920 201
spec 125 208 6058
spec 28139 28135 28140
= 1 1766
= 1766 1
= 1766 208
refl 28135
law 28145
subst 28144 55 1 24795 28146
subst 28143 208 13921 13939 28147
subst 28143 13921 246 13923 28148
subst 28142 28135 246 28149 28146
subst 13920 246 28135 28150 13940
mp 28138 28141 28151
mp 28124 28137 28152
= 24796 3155
imp 28154 89
all 28155
imp 28156 89
imp 27560 28132
imp 28157 28158
+ 1613 1
= 28160 17
imp 28161 89
all 28162
imp 28163 89
= 28160 5
imp 28165 89
all 28166
imp 28167 89
imp 123 28168
imp 28164 28169
all 28170
spec 140 28135 6058
spec 28171 764 28172
spec 28159 764 28173
= 24796 69
imp 28175 89
all 28176
imp 28177 89
imp 123 28178
imp 255 28179
imp 4291 28180
spec 24817 1 24818
spec 24816 1 28182
spec 28181 1 28183
mp 1716 28184 6058
spec 27751 1 27756
mp 27749 28186 27758
mp 1716 28187 6058
mp 259 28185 28188
mp 107 28189 24863
mp 28120 28174 28190
= 764 764
= 369 1
imp 28193 27560
spec 125 764 6058
spec 28194 764 28195
refl 764
law 28197
mp 28192 28196 28198
mp 3202 28191 28199
mp 28120 28153 28200
intro 28201
gen 28202
mp 4302 28115 28203
intro 28204
imp 3762 89
imp 1011 1723
imp 28206 28207
imp 1068 28208
spec 4286 5 6058
spec 28209 1 28210
mp 1091 28211 6058
= 51 5
spec 24652 5 24653
mp 4291 28214 6058
subst 1174 5 51 6058 24705
mp 28213 28215 28216
intro 28217
mp 4282 28212 28218
spec 27769 1 27770
mp 201 28220 6058
mp 202 28219 28221
intro 28222
intro 28223
intro 28224
gen 28225
gen 28226
mp 4296 28205 28227
intro 28228
mp 1719 6058 6058
intro 28230
intro 28231
mp 1721 6058 28232
intro 28233
dne 28234
spec 1718 5 28235
mp 1091 28236 6058
mp 4282 28237 6058
mp 119 6058 28238
intro 28239
intro 28240
intro 28241
intro 28242
gen 28243
gen 28244
mp 4287 28229 28245
intro 28246
= 3161 183
imp 28248 89
all 28249
imp 28250 89
+ 2766 1
= 28252 3166
imp 28253 89
all 28254
imp 28255 89
imp 28256 89
imp 28251 28257
imp 28258 89
imp 28259 89
all 28260
imp 28261 89
imp 4279 28262
all 28263
= 3161 0
imp 28265 89
all 28266
imp 28267 89
= 246 3166
imp 28269 89
all 28270
imp 28271 89
imp 28272 89
imp 28268 28273
imp 28274 89
imp 28275 89
all 28276
imp 28277 89
ind 4279
spec 28276 0 6058
mp 4258 28280 6058
intro 28281
mp 28278 28279 28282
= 3161 591
imp 28284 89
all 28285
imp 28286 89
+ 2836 1
= 28288 3166
imp 28289 89
all 28290
imp 28291 89
imp 28292 89
imp 28287 28293
imp 28294 89
imp 28295 89
all 28296
imp 28297 89
imp 3173 28298
spec 4275 5 6058
spec 28299 1 28300
mp 3855 28301 6058
mp 4273 6058 28302
intro 28303
gen 28304
mp 4278 6058 28305
intro 28306
dne 28307
intro 28308
gen 28309
mp 28264 28283 28310
mp 4280 28247 28311
intro 28312
+ 3166 1
= 28314 183
imp 28315 89
all 28316
imp 28317 89
s 6
* 28319 28319
= 28252 28320
imp 28321 89
all 28322
imp 28323 89
imp 28324 89
imp 28318 28325
imp 28326 89
spec 4271 208 6058
+ 3179 1
= 28329 5
imp 28330 89
all 28331
imp 28332 89
* 2766 2766
= 7 28334
imp 28335 89
all 28336
imp 28337 89
imp 28338 89
imp 28333 28339
imp 28340 89
= 8 3179
imp 28342 89
all 28343
imp 28344 89
= 3166 1
imp 28345 28346
imp 28333 28347
spec 229 22271 6058
spec 28348 6 28349
= 4263 5
imp 28351 89
all 28352
imp 28353 89
imp 28354 89
= 8 313
imp 28356 89
all 28357
imp 28358 89
imp 28355 28359
spec 3153 6 6058
spec 28360 22271 28361
mp 28257 28362 6058
mp 28318 28350 28363
mp 3852 6058 6058
intro 28365
intro 28366
mp 3854 6058 28367
intro 28368
dne 28369
mp 3852 28364 28370
spec 3205 208 6058
subst 28341 22271 6 28371 28372
mp 28327 28328 28373
intro 28374
mp 4273 6058 28375
intro 28376
spec 4271 1 6058
= 25 183
imp 28379 89
all 28380
imp 28381 89
imp 136 27560
imp 3160 28383
= 27787 17
imp 28385 89
all 28386
imp 28387 89
imp 123 27827
imp 28388 28389
all 28390
spec 140 764 6058
spec 28391 5 28392
spec 28384 6 28393
mp 3848 28394 28104
spec 117 5 6058
mp 28382 28395 28396
mp 28251 6058 28397
mp 28256 28398 6058
intro 28399
mp 28259 28378 28400
intro 28401
mp 4273 6058 28402
intro 28403
mp 28257 28377 28404
intro 28405
dne 28406
intro 28407
gen 28408
gen 28409
mp 4276 28313 28410
intro 28411
+ 4245 0
= 28413 0
spec 4248 0 6058
= 28413 1
= 28413 13926
mul0 0
law 28418
refl 28413
law 28420
subst 28417 4245 0 28419 28421
subst 28416 13016 0 13018 28422
mp 28414 28415 28423
intro 28424
mp 4250 6058 28425
= 27309 4251
spec 4253 0 6058
= 27309 1
= 1 4251
refl 4251
law 28431
subst 28430 4251 51 18505 28432
subst 28429 51 4251 28433 27313
mp 28427 28428 28434
intro 28435
mp 4255 28426 28436
intro 28437
mp 4258 28412 28438
intro 28439
= 1218 127
imp 28441 89
all 28442
imp 28443 89
= 24993 17
spec 28442 59 6058
* 394 69
= 28447 1
* 2145 5
= 28449 1
= 28449 64
refl 24992
law 28452
subst 28451 1003 127 6058 28453
subst 28450 268 17 6058 28454
= 1 28449
* 394 70
= 25702 28457
* 1377 1
* 542 59
= 28459 28460
all 28461
spec 86 142 6058
spec 28462 5 28463
spec 28458 1 28464
subst 28456 24992 24993 28465 28453
subst 28448 24992 17 28455 28466
mp 28445 28446 28467
intro 28468
mp 28444 6058 28469
intro 28470
gen 28471
mp 271 6058 28472
intro 28473
dne 28474
mp 25048 6058 28475
intro 28476
gen 28477
mp 271 6058 28478
intro 28479
dne 28480
intro 28481
intro 28482
gen 28483
gen 28484
gen 28485
mp 4244 28440 28486
intro 28487
spec 4221 1 6058
mp 1716 28489 6058
mp 1723 28490 6058
imp 1716 14179
imp 28492 89
imp 28493 89
imp 446 28494
imp 28495 89
imp 28496 89
all 28497
imp 28498 89
spec 28497 1 6058
spec 4225 5 27737
mp 298 28501 6058
spec 27751 5 27756
mp 27749 28503 27758
mp 4291 28504 6058
mp 255 24702 28505
mp 24701 28506 24706
intro 28507
mp 4223 28502 28508
mp 206 28509 24858
intro 28510
mp 14160 24833 28511
mp 259 27137 28512
mp 24651 28513 27146
mp 1716 6058 28514
spec 225 1 6058
spec 224 5 28516
mp 298 24682 6058
mp 4223 28518 28508
mp 219 28517 28519
mp 4210 28520 6058
mp 409 28515 28521
intro 28522
mp 4230 14130 28523
intro 28524
mp 4233 28500 28525
intro 28526
intro 28527
mp 4210 6058 6058
intro 28529
intro 28530
mp 4212 6058 28531
intro 28532
dne 28533
mp 4210 28528 28534
intro 28535
mp 1564 6058 6058
intro 28537
intro 28538
mp 4212 6058 28539
intro 28540
dne 28541
mp 1564 28536 28542
intro 28543
mp 4213 6058 6058
intro 28545
intro 28546
mp 4215 6058 28547
intro 28548
dne 28549
mp 4213 28544 28550
intro 28551
mp 4215 6058 14132
intro 28553
dne 28554
mp 298 28552 28555
intro 28556
mp 4216 28557 6058
mp 28499 6058 28558
intro 28559
gen 28560
mp 4218 28491 28561
intro 28562
dne 28563
intro 28564
intro 28565
gen 28566
mp 4239 28488 28567
intro 28568
spec 1450 1 6058
subst 298 5 0 6058 6058
mp 1449 28570 28571
mp 206 6058 28572
intro 28573
intro 28574
intro 28575
gen 28576
gen 28577
mp 4227 28569 28578
intro 28579
imp 2409 89
imp 1564 28581
imp 28582 89
imp 28583 89
imp 446 28584
imp 28585 89
imp 28586 89
all 28587
imp 28588 89
spec 28587 1 6058
mp 4210 28537 6058
intro 28591
mp 4213 14130 28592
intro 28593
mp 4216 28590 28594
intro 28595
mp 28589 6058 28596
intro 28597
dne 28598
intro 28599
intro 28600
gen 28601
mp 1719 24655 28602
intro 28603
mp 1722 6058 28604
intro 28605
dne 28606
intro 28607
intro 28608
gen 28609
mp 4222 28580 28610
intro 28611
+ 25092 5
= 28613 1176
imp 28614 89
imp 201 28615
imp 28616 89
+ 24983 127
= 28618 1176
imp 28619 89
imp 4195 28620
imp 28621 89
+ 3036 142
+ 163 17
= 28623 28624
imp 28625 89
imp 1743 28626
imp 28627 89
+ 3704 1
= 28629 28624
imp 28630 89
imp 409 28631
imp 28632 89
= 394 127
imp 21541 89
imp 28634 28635
imp 28636 89
imp 28633 28637
imp 28628 28638
+ 26817 394
+ 161 127
= 28640 28641
imp 28642 89
imp 27600 28643
imp 28644 89
= 1118 28641
imp 28646 89
imp 453 28647
imp 28648 89
imp 4776 89
imp 23560 28650
imp 28651 89
imp 28649 28652
imp 28645 28653
all 28654
+ 26873 17
+ 25844 142
= 28656 28657
imp 28658 89
imp 1764 28659
imp 28660 89
= 1038 28657
imp 28662 89
imp 967 28663
imp 28664 89
= 549 5
imp 28666 1011
imp 28667 89
imp 28665 28668
imp 28661 28669
all 28670
all 28671
* 542 142
+ 28673 394
= 994 28674
imp 28675 89
imp 992 28676
imp 28677 89
= 1004 28674
imp 28679 89
imp 1002 28680
imp 28681 89
imp 28682 1013
imp 28678 28683
all 28684
all 28685
all 28686
* 549 394
+ 28688 542
= 994 28689
imp 28690 89
imp 992 28691
imp 28692 89
= 1004 28689
imp 28694 89
imp 1002 28695
imp 28696 89
imp 28697 1013
imp 28693 28698
all 28699
all 28700
all 28701
all 28702
spec 1020 1176 6058
spec 28703 1 28704
spec 28687 142 28705
spec 28672 127 28706
spec 28655 17 28707
spec 28639 5 28708
mp 4195 6058 6058
= 28623 1
+ 1215 142
= 1 28712
= 28712 14647
spec 25860 1 25861
refl 4196
law 28716
subst 28714 1096 24983 28715 28717
subst 28713 4196 28618 28718 28717
subst 28711 4196 1176 6058 28719
mp 28619 28710 28720
intro 28721
mp 28622 28709 28722
mp 201 6058 6058
= 1 28624
= 28624 42
refl 1176
law 28727
subst 28726 70 25092 25144 28728
subst 28725 1176 28613 28729 28728
mp 28614 28724 28730
intro 28731
mp 28617 28723 28732
intro 28733
intro 28734
intro 28735
gen 28736
gen 28737
gen 28738
gen 28739
gen 28740
mp 4209 28612 28741
intro 28742
imp 3358 89
all 28744
spec 13264 5 13277
= 184 14775
imp 28747 89
all 28748
imp 28749 89
= 4004 549
= 720 4126
imp 28752 89
imp 4124 28753
imp 28754 89
imp 28755 89
imp 4011 28756
imp 28757 89
imp 28758 89
imp 28751 28759
imp 28760 89
imp 28761 89
imp 4002 28762
imp 28763 89
imp 28764 89
all 28765
imp 28766 89
imp 28767 89
all 28768
imp 28769 89
imp 28770 89
all 28771
imp 28772 89
imp 28773 89
all 28774
imp 28775 89
imp 28776 89
all 28777
imp 28778 89
imp 28779 89
all 28780
imp 28781 89
imp 28782 89
all 28783
= 184 17363
imp 28785 89
all 28786
imp 28787 89
+ 17368 17
= 865 28789
imp 28790 89
all 28791
imp 28792 89
imp 28793 89
imp 28788 28794
imp 28795 89
= 7 850
imp 28797 89
all 28798
imp 28799 89
+ 855 5
= 542 28801
imp 28802 89
all 28803
imp 28804 89
imp 28805 89
imp 28800 28806
imp 28807 89
imp 28808 15064
imp 28796 28809
imp 14678 28810
= 7 17447
imp 28812 89
all 28813
imp 28814 89
+ 17452 5
= 549 28816
imp 28817 89
all 28818
imp 28819 89
imp 28820 89
imp 28815 28821
imp 28822 89
imp 28823 15265
imp 4093 28824
imp 17464 28825
all 28826
= 695 865
imp 28828 89
all 28829
imp 28830 89
imp 3358 15465
imp 9145 28832
imp 28831 28833
all 28834
all 28835
spec 28836 17 6058
spec 28827 1 28837
spec 28811 5 28838
mp 3560 28839 6058
mp 3358 28840 6058
mp 499 28841 6058
= 695 14816
imp 28843 89
all 28844
imp 28845 89
= 592 14845
imp 28847 89
all 28848
imp 28849 89
= 864 15687
imp 28851 89
all 28852
imp 28853 89
= 3230 15866
imp 28855 89
all 28856
imp 28857 89
* 2588 2063
= 2183 28859
imp 28860 89
all 28861
imp 28862 89
* 2523 2069
= 14903 28864
imp 28865 89
all 28866
imp 28867 89
* 2687 2377
= 8001 28869
imp 28870 89
all 28871
imp 28872 89
* 2606 2588
= 7 28874
imp 28875 89
all 28876
imp 28877 89
subst 23591 720 4126 6058 23593
= 3230 2377
imp 28880 89
all 28881
imp 28882 89
+ 69 549
s 28884
+ 28885 1
* 2606 5
= 28886 28887
imp 28888 89
all 28889
imp 28890 89
imp 22295 28891
imp 5699 28892
+ 163 720
s 28894
+ 28895 1
= 28896 69
imp 28897 89
all 28898
imp 28899 89
imp 22427 28900
imp 971 28901
all 28902
spec 3663 1 6058
spec 3662 394 28904
spec 28903 2523 28905
spec 28893 2069 28906
imp 18108 3226
all 28908
all 28909
* 6299 5
s 28911
= 5461 28912
imp 28913 89
all 28914
imp 28915 89
* 1 28912
+ 28917 2612
= 17 28918
imp 28919 89
all 28920
imp 28921 89
imp 28922 89
imp 28916 28923
imp 28924 89
imp 28925 89
imp 28910 28926
imp 28927 89
imp 28928 89
imp 2758 28929
imp 28930 89
imp 28931 89
all 28932
imp 28933 89
imp 28934 89
all 28935
imp 28936 89
* 5460 394
s 28938
= 184 28939
imp 28940 89
all 28941
imp 28942 89
* 1 28939
+ 28944 17
= 542 28945
imp 28946 89
all 28947
imp 28948 89
imp 28949 89
imp 28943 28950
imp 28951 89
= 1096 877
imp 28953 89
all 28954
imp 28955 89
imp 3762 28956
imp 28956 3762
imp 28958 89
imp 28957 28959
imp 28960 89
imp 28961 3774
imp 28962 89
imp 28963 89
imp 3761 28964
imp 28965 89
imp 934 28966
imp 3757 28967
imp 2349 28968
imp 15015 28969
imp 15000 28970
all 28971
all 28972
all 28973
all 28974
all 28975
imp 28976 89
imp 28952 28977
imp 28978 89
imp 28979 89
imp 833 28980
imp 28981 89
imp 18133 3226
all 28983
all 28984
* 5424 5
s 28986
= 695 28987
imp 28988 89
all 28989
imp 28990 89
* 1 28987
+ 28992 127
= 17 28993
imp 28994 89
all 28995
imp 28996 89
imp 28997 89
imp 28991 28998
imp 28999 89
imp 29000 89
imp 28985 29001
imp 29002 89
imp 29003 89
imp 2758 29004
imp 29005 89
imp 29006 89
all 29007
imp 29008 89
imp 29009 89
all 29010
imp 29011 89
imp 29012 201
imp 28982 29013
* 6299 542
s 29015
= 184 29016
imp 29017 89
all 29018
imp 29019 89
* 1 29016
+ 29021 17
= 549 29022
imp 29023 89
all 29024
imp 29025 89
imp 29026 89
imp 29020 29027
imp 29028 89
imp 15216 18784
imp 15201 29030
all 29031
all 29032
all 29033
all 29034
all 29035
imp 29036 89
imp 29029 29037
imp 29038 89
imp 29039 89
imp 1501 29040
imp 29041 89
= 184 4047
imp 29043 89
all 29044
imp 29045 89
imp 29046 3226
all 29047
all 29048
* 5385 5
s 29050
= 695 29051
imp 29052 89
all 29053
imp 29054 89
* 1 29051
+ 29056 127
= 17 29057
imp 29058 89
all 29059
imp 29060 89
imp 29061 89
imp 29055 29062
imp 29063 89
imp 29064 89
imp 29049 29065
imp 29066 89
imp 29067 89
imp 2758 29068
imp 29069 89
imp 29070 89
all 29071
imp 29072 89
imp 29073 89
all 29074
imp 29075 89
imp 29076 201
imp 29042 29077
all 29078
* 5424 549
s 29080
= 184 29081
imp 29082 89
all 29083
imp 29084 89
* 1 29081
+ 29086 17
= 720 29087
imp 29088 89
all 29089
imp 29090 89
imp 29091 89
imp 29085 29092
imp 29093 89
= 894 2342
imp 29095 89
all 29096
imp 29097 89
imp 29098 89
imp 2340 29099
imp 29100 89
imp 29101 19014
imp 15416 29102
imp 15401 29103
all 29104
all 29105
all 29106
all 29107
all 29108
imp 29109 89
imp 29094 29110
imp 29111 89
imp 29112 89
imp 818 29113
imp 29114 89
imp 5270 3226
all 29116
all 29117
* 5883 5
s 29119
= 695 29120
imp 29121 89
all 29122
imp 29123 89
* 1 29120
+ 29125 127
= 17 29126
imp 29127 89
all 29128
imp 29129 89
imp 29130 89
imp 29124 29131
imp 29132 89
imp 29133 89
imp 29118 29134
imp 29135 89
imp 29136 89
imp 2758 29137
imp 29138 89
imp 29139 89
all 29140
imp 29141 89
imp 29142 89
all 29143
imp 29144 89
imp 29145 201
imp 29115 29146
all 29147
all 29148
* 5385 720
s 29150
= 184 29151
imp 29152 89
all 29153
imp 29154 89
* 1 29151
+ 29156 17
= 865 29157
imp 29158 89
all 29159
imp 29160 89
imp 29161 89
imp 29155 29162
imp 29163 89
imp 2349 19184
imp 15631 29165
imp 15616 29166
all 29167
all 29168
all 29169
all 29170
all 29171
imp 29172 89
imp 29164 29173
imp 29174 89
imp 29175 89
imp 2182 29176
imp 29177 89
imp 5333 3226
all 29179
all 29180
* 5975 5
s 29182
= 695 29183
imp 29184 89
all 29185
imp 29186 89
* 1 29183
+ 29188 127
= 17 29189
imp 29190 89
all 29191
imp 29192 89
imp 29193 89
imp 29187 29194
imp 29195 89
imp 29196 89
imp 29181 29197
imp 29198 89
imp 29199 89
imp 2758 29200
imp 29201 89
imp 29202 89
all 29203
imp 29204 89
imp 29205 89
all 29206
imp 29207 89
imp 29208 201
imp 29178 29209
all 29210
all 29211
all 29212
= 887 826
imp 29214 89
all 29215
imp 29216 89
imp 29217 89
imp 824 29218
imp 29219 89
* 5883 394
s 29221
= 184 29222
imp 29223 89
all 29224
imp 29225 89
* 1 29222
+ 29227 17
= 887 29228
imp 29229 89
all 29230
imp 29231 89
imp 29232 89
imp 29226 29233
imp 29234 89
= 2069 3750
imp 29236 89
all 29237
imp 29238 89
imp 29239 89
imp 3749 29240
imp 29241 89
= 2069 927
imp 29243 89
all 29244
imp 29245 89
imp 29246 89
imp 925 29247
imp 29248 89
imp 29249 4714
imp 29242 29250
imp 2349 29251
imp 15810 29252
imp 15795 29253
all 29254
all 29255
all 29256
all 29257
all 29258
imp 29259 89
imp 29235 29260
imp 29261 89
imp 29262 89
imp 29220 29263
imp 29264 89
= 695 5389
imp 29266 89
all 29267
imp 29268 89
+ 5394 127
= 17 29270
imp 29271 89
all 29272
imp 29273 89
imp 29274 89
imp 29269 29275
imp 29276 89
imp 29277 89
imp 5384 29278
imp 29279 89
imp 29280 89
imp 2758 29281
imp 29282 89
imp 29283 89
all 29284
imp 29285 89
imp 29286 89
all 29287
imp 29288 89
imp 29289 201
imp 29265 29290
all 29291
all 29292
all 29293
all 29294
= 184 6923
imp 29296 89
all 29297
imp 29298 89
+ 6928 17
= 542 29300
imp 29301 89
all 29302
imp 29303 89
imp 29304 89
imp 29299 29305
imp 29306 89
imp 934 19518
imp 3757 29308
imp 2349 29309
imp 15986 29310
imp 15971 29311
all 29312
all 29313
all 29314
all 29315
all 29316
imp 29317 89
imp 29307 29318
imp 29319 89
imp 29320 89
imp 833 29321
imp 29322 89
= 695 9834
imp 29324 89
all 29325
imp 29326 89
+ 9839 127
= 17 29328
imp 29329 89
all 29330
imp 29331 89
imp 29332 89
imp 29327 29333
imp 29334 89
imp 29335 89
imp 9831 29336
imp 29337 89
imp 29338 89
imp 2758 29339
imp 29340 89
imp 29341 89
all 29342
imp 29343 89
imp 29344 89
all 29345
imp 29346 89
imp 29347 201
imp 29323 29348
all 29349
all 29350
all 29351
all 29352
all 29353
= 184 7036
imp 29355 89
all 29356
imp 29357 89
+ 7041 17
= 542 29359
imp 29360 89
all 29361
imp 29362 89
imp 29363 89
imp 29358 29364
imp 29365 89
imp 16148 3782
imp 16133 29367
all 29368
all 29369
all 29370
all 29371
all 29372
imp 29373 89
imp 29366 29374
imp 29375 89
imp 29376 89
imp 833 29377
imp 29378 89
= 695 9934
imp 29380 89
all 29381
imp 29382 89
+ 9939 127
= 17 29384
imp 29385 89
all 29386
imp 29387 89
imp 29388 89
imp 29383 29389
imp 29390 89
imp 29391 89
imp 9931 29392
imp 29393 89
imp 29394 89
imp 2758 29395
imp 29396 89
imp 29397 89
all 29398
imp 29399 89
imp 29400 89
all 29401
imp 29402 89
imp 29403 201
imp 29379 29404
all 29405
all 29406
all 29407
all 29408
all 29409
all 29410
imp 16282 3782
imp 3730 29412
all 29413
all 29414
all 29415
all 29416
all 29417
imp 29418 89
imp 3726 29419
imp 29420 89
imp 29421 89
imp 833 29422
imp 29423 89
imp 29424 3830
all 29425
all 29426
all 29427
all 29428
all 29429
all 29430
all 29431
= 7054 3738
imp 29433 89
all 29434
imp 29435 89
imp 29436 89
imp 3736 29437
imp 29438 89
imp 29439 3782
imp 3730 29440
all 29441
all 29442
all 29443
all 29444
all 29445
imp 29446 89
imp 3726 29447
imp 29448 89
imp 29449 89
imp 833 29450
imp 29451 89
imp 29452 3830
all 29453
all 29454
all 29455
all 29456
all 29457
all 29458
all 29459
all 29460
spec 3840 2612 6058
spec 29461 2606 29462
spec 29432 2687 29463
spec 29411 542 29464
spec 29354 142 29465
spec 29295 127 29466
spec 29213 17 29467
spec 29149 5 29468
spec 29079 1 29469
spec 29014 2523 29470
mp 4124 29471 6058
mp 28937 29472 6058
mp 5666 28907 29473
* 2377 2377
+ 29475 1
= 29476 2588
imp 29477 89
all 29478
imp 29479 89
= 5485 20813
imp 29481 89
all 29482
imp 29483 89
imp 29484 89
imp 29480 29485
imp 29486 89
= 12878 2588
imp 29488 89
all 29489
imp 29490 89
= 21027 720
= 12899 2523
imp 29493 89
all 29494
imp 29495 89
= 3161 2523
imp 29497 89
all 29498
imp 29499 89
= 6298 3166
imp 29501 89
all 29502
imp 29503 89
imp 29504 89
imp 29500 29505
imp 29506 89
imp 29507 22295
imp 29496 29508
imp 29492 29509
imp 14343 29510
= 20866 865
= 1708 17
imp 29513 89
all 29514
imp 29515 89
imp 29516 22428
imp 29512 29517
imp 20871 29518
all 29519
spec 22439 549 22449
spec 29520 2377 29521
spec 29511 2069 29522
mp 4002 29523 6058
mp 28751 29524 6058
mp 29491 29525 6058
mp 29487 29526 6058
mp 28883 29474 29527
subst 28878 4126 720 28879 29528
intro 29529
mp 28752 6058 6058
intro 29531
intro 29532
mp 28754 6058 29533
intro 29534
dne 29535
mp 28752 29530 29536
intro 29537
mp 4124 6058 6058
intro 29539
intro 29540
mp 28754 6058 29541
intro 29542
dne 29543
mp 4124 29538 29544
intro 29545
mp 28755 6058 6058
intro 29547
intro 29548
mp 28757 6058 29549
intro 29550
dne 29551
mp 28755 29546 29552
intro 29553
mp 28757 6058 22512
intro 29555
dne 29556
mp 4011 29554 29557
intro 29558
mp 28758 6058 6058
intro 29560
intro 29561
mp 28760 6058 29562
intro 29563
dne 29564
mp 28758 29559 29565
intro 29566
mp 28751 6058 6058
intro 29568
intro 29569
mp 28760 6058 29570
intro 29571
dne 29572
mp 28751 29567 29573
intro 29574
mp 28761 6058 6058
intro 29576
intro 29577
mp 28763 6058 29578
intro 29579
dne 29580
mp 28761 29575 29581
intro 29582
mp 28763 6058 22544
intro 29584
dne 29585
mp 4002 29583 29586
intro 29587
mp 28764 29588 6058
mp 28873 6058 29589
intro 29590
gen 29591
mp 28766 6058 29592
intro 29593
dne 29594
mp 28868 6058 29595
intro 29596
gen 29597
mp 28769 6058 29598
intro 29599
dne 29600
mp 28863 6058 29601
intro 29602
gen 29603
mp 28772 6058 29604
intro 29605
dne 29606
mp 28858 6058 29607
intro 29608
gen 29609
mp 28775 6058 29610
intro 29611
dne 29612
mp 28854 6058 29613
intro 29614
gen 29615
mp 28778 6058 29616
intro 29617
dne 29618
mp 28850 6058 29619
intro 29620
gen 29621
mp 28781 6058 29622
intro 29623
dne 29624
mp 28846 6058 29625
intro 29626
gen 29627
mp 28784 28842 29628
intro 29629
dne 29630
intro 29631
mp 14921 6058 6058
intro 29633
intro 29634
mp 14923 6058 29635
intro 29636
dne 29637
mp 14921 29632 29638
intro 29639
mp 14915 6058 6058
intro 29641
intro 29642
mp 14923 6058 29643
intro 29644
dne 29645
mp 14915 29640 29646
intro 29647
mp 14924 6058 6058
intro 29649
intro 29650
mp 14926 6058 29651
intro 29652
dne 29653
mp 14924 29648 29654
intro 29655
mp 14926 6058 22722
intro 29657
dne 29658
mp 259 29656 29659
intro 29660
imp 17376 15142
imp 14678 29662
imp 14832 15341
all 29664
spec 29665 17 6058
spec 29663 1 29666
mp 3560 29667 6058
mp 3358 29668 6058
mp 14927 29661 29669
mp 28750 6058 29670
intro 29671
gen 29672
mp 28745 28746 29673
intro 29674
dne 29675
intro 29676
intro 29677
gen 29678
gen 29679
intro 29680
mp 3567 29681 22835
intro 29682
mp 3981 29683 22843
intro 29684
mp 3983 29685 22851
intro 29686
mp 3942 29687 22859
intro 29688
mp 3986 29689 6058
intro 29690
intro 29691
intro 29692
intro 29693
gen 29694
gen 29695
gen 29696
gen 29697
gen 29698
gen 29699
gen 29700
gen 29701
gen 29702
gen 29703
gen 29704
gen 29705
mp 4191 28743 29706
intro 29707
= 3906 127
imp 29709 89
all 29710
imp 29711 89
imp 3173 1915
imp 29712 29713
imp 27786 27481
all 29715
spec 3177 5 6058
spec 29716 142 29717
spec 29714 1 29718
= 27929 127
imp 29720 89
all 29721
imp 29722 89
= 3906 142
imp 29724 89
all 29725
imp 29726 89
= 3906 5
imp 29728 89
all 29729
imp 29730 89
imp 665 29731
imp 29727 29732
= 14898 17
imp 29734 89
all 29735
imp 29736 89
= 14898 5
imp 29738 89
all 29739
imp 29740 89
imp 123 29741
imp 29737 29742
all 29743
spec 140 3842 6058
spec 29744 17 29745
spec 29733 5 29746
* 27928 142
+ 29748 1
= 29749 127
imp 29750 89
all 29751
imp 29752 89
= 27929 29748
imp 29754 89
all 29755
imp 29756 89
* 3905 394
= 3906 29758
imp 29759 89
all 29760
imp 29761 89
+ 29758 1
= 29763 5
imp 29764 89
all 29765
imp 29766 89
imp 29767 29731
imp 29762 29768
spec 29744 3843 29745
spec 29769 17 29770
= 8 29758
imp 29772 89
all 29773
imp 29774 89
* 3842 51
spec 53 3842 6058
= 27929 27928
imp 29778 89
all 29779
imp 29780 89
= 3906 3905
imp 29782 89
all 29783
imp 29784 89
* 3905 51
+ 29786 1
* 3905 5
= 29787 29788
imp 29789 89
all 29790
imp 29791 89
imp 259 29792
imp 29785 29793
= 14898 14897
imp 29795 89
all 29796
imp 29797 89
* 14897 17
+ 29799 1
* 14897 5
= 29800 29801
imp 29802 89
all 29803
imp 29804 89
imp 123 29805
imp 29798 29806
all 29807
= 15110 127
imp 29809 89
all 29810
imp 29811 89
* 15109 17
+ 29813 1
= 29814 163
imp 29815 89
all 29816
imp 29817 89
imp 123 29818
imp 29812 29819
all 29820
all 29821
spec 172 3842 6058
spec 29822 3842 29823
spec 29808 51 29824
spec 29794 127 29825
spec 107 3842 6058
mp 29781 29826 29827
mp 389 29828 6058
subst 29775 29776 3842 29777 29829
mp 29757 29771 29830
= 29748 1
imp 29832 29767
spec 125 3843 6058
spec 29833 17 29834
mp 3844 29835 6058
mp 29753 29831 29836
mp 29723 29747 29837
mp 132 29838 6058
mp 27933 29719 29839
mp 3855 29840 6058
intro 29841
intro 29842
intro 29843
intro 29844
gen 29845
gen 29846
gen 29847
gen 29848
gen 29849
mp 3868 29708 29850
intro 29851
* 1726 542
s 29853
= 695 29854
imp 29855 89
all 29856
imp 29857 89
* 1 29854
+ 29859 127
= 549 29860
imp 29861 89
all 29862
imp 29863 89
imp 29864 89
imp 29858 29865
imp 29866 89
imp 5065 3226
all 29868
all 29869
* 2046 5
s 29871
= 695 29872
imp 29873 89
all 29874
imp 29875 89
* 1 29872
+ 29877 127
= 17 29878
imp 29879 89
all 29880
imp 29881 89
imp 29882 89
imp 29876 29883
imp 29884 89
imp 29885 89
imp 29870 29886
imp 29887 89
imp 29888 89
imp 2758 29889
imp 29890 89
imp 29891 89
all 29892
imp 29893 89
imp 29894 89
all 29895
imp 29896 89
imp 29897 3651
imp 29867 29898
imp 12903 29899
= 1708 887
imp 29901 89
all 29902
imp 29903 89
* 2184 549
s 29905
= 184 29906
imp 29907 89
all 29908
imp 29909 89
* 1 29906
+ 29911 17
= 720 29912
imp 29913 89
all 29914
imp 29915 89
imp 29916 89
imp 29910 29917
imp 29918 89
= 695 3879
imp 29920 89
all 29921
imp 29922 89
+ 3884 127
= 17 29924
imp 29925 89
all 29926
imp 29927 89
imp 29928 89
imp 29923 29929
imp 29930 89
imp 29931 89
imp 3875 29932
imp 29933 89
imp 29934 89
imp 2758 29935
imp 29936 89
imp 29937 89
all 29938
imp 29939 89
imp 29940 89
all 29941
imp 29942 89
imp 29943 201
imp 29919 29944
imp 29904 29945
all 29946
= 128 894
imp 29948 89
all 29949
imp 29950 89
imp 2867 3226
all 29952
all 29953
imp 29954 2902
imp 29955 89
imp 29956 89
imp 2758 29957
imp 29958 89
imp 29959 89
all 29960
imp 29961 89
imp 29962 89
all 29963
imp 29964 89
imp 29965 201
imp 1974 29966
imp 29951 29967
all 29968
all 29969
imp 3673 3226
all 29971
all 29972
imp 29973 3692
imp 29974 89
imp 29975 89
imp 2758 29976
imp 29977 89
imp 29978 89
all 29979
imp 29980 89
imp 29981 89
all 29982
imp 29983 89
imp 29984 201
imp 12970 29985
imp 1521 29986
all 29987
all 29988
imp 29970 29989
all 29990
= 2 887
imp 29992 89
all 29993
imp 29994 89
imp 2762 3226
all 29996
all 29997
imp 29998 2798
imp 29999 89
imp 30000 89
imp 2758 30001
imp 30002 89
imp 30003 89
all 30004
imp 30005 89
imp 30006 89
all 30007
imp 30008 89
imp 30009 201
imp 12994 30010
imp 29995 30011
all 30012
all 30013
ind 29970
subst 1174 5 0 13202 24705
imp 30009 772
spec 2811 1558 6058
spec 30017 1 30018
mp 30009 30019 6058
subst 1459 1 51 30020 14166
spec 250 0 6058
subst 259 51 1 30021 30022
subst 409 0 5 30016 30023
intro 30024
intro 30025
intro 30026
gen 30027
gen 30028
mp 30014 30015 30029
= 695 3232
imp 30031 89
all 30032
imp 30033 89
+ 3237 127
= 17 30035
imp 30036 89
all 30037
imp 30038 89
imp 30039 89
imp 30034 30040
imp 30041 89
imp 30042 89
imp 3229 30043
imp 30044 89
imp 30045 89
imp 2758 30046
imp 30047 89
imp 30048 89
all 30049
imp 30050 89
imp 30051 89
all 30052
imp 30053 89
imp 30054 89
all 30055
imp 713 3226
all 30057
all 30058
imp 30059 2929
imp 30060 89
imp 30061 89
imp 2758 30062
imp 30063 89
imp 30064 89
all 30065
imp 30066 89
imp 30067 89
all 30068
imp 30069 89
imp 30070 89
all 30071
imp 30072 89
spec 3668 1558 6058
spec 30073 127 30074
* 1780 2069
s 30076
= 7 30077
imp 30078 89
all 30079
imp 30080 89
* 1 30077
+ 30082 5
= 2377 30083
imp 30084 89
all 30085
imp 30086 89
imp 30087 89
imp 30081 30088
imp 30089 89
imp 30090 89
all 30091
imp 4795 89
all 30093
imp 30094 89
= 2523 348
imp 30096 89
all 30097
imp 30098 89
imp 30099 89
imp 337 30100
imp 30101 89
imp 30102 89
all 30103
imp 30104 89
all 30105
spec 365 2063 6058
spec 30106 877 30107
spec 30095 142 30108
= 864 142
imp 30110 89
all 30111
imp 30112 89
* 1940 887
s 30114
= 7 30115
imp 30116 89
all 30117
imp 30118 89
* 1 30115
+ 30120 5
= 894 30121
imp 30122 89
all 30123
imp 30124 89
imp 30125 89
imp 30119 30126
imp 30127 89
imp 30128 89
all 30129
spec 23271 394 23284
= 3230 394
imp 30132 89
all 30133
imp 30134 89
= 70 2063
imp 30136 89
all 30137
imp 30138 89
imp 772 30139
imp 30139 772
imp 30141 89
imp 30140 30142
imp 30143 89
imp 30144 23348
imp 30145 89
imp 30146 89
imp 23335 30147
imp 30148 89
subst 14539 394 23346 6058 14541
s 23533
+ 30151 1
= 30152 5
imp 30153 89
all 30154
imp 30155 89
* 17 1558
= 184 2046
imp 30158 89
all 30159
imp 30160 89
imp 30161 3226
all 30162
all 30163
* 23944 5
s 30165
= 2183 30166
imp 30167 89
all 30168
imp 30169 89
* 1 30166
+ 30171 549
= 17 30172
imp 30173 89
all 30174
imp 30175 89
imp 30176 89
imp 30170 30177
imp 30178 89
imp 30179 89
imp 30164 30180
imp 30181 89
imp 30182 89
imp 2758 30183
imp 30184 89
imp 30185 89
all 30186
imp 30187 89
imp 30188 89
all 30189
imp 30190 89
imp 4830 3226
all 30192
all 30193
* 1726 5
s 30195
= 864 30196
imp 30197 89
all 30198
imp 30199 89
* 1 30196
+ 30201 394
= 17 30202
imp 30203 89
all 30204
imp 30205 89
imp 30206 89
imp 30200 30207
imp 30208 89
imp 30209 89
imp 30194 30210
imp 30211 89
imp 30212 89
imp 2758 30213
imp 30214 89
imp 30215 89
all 30216
imp 30217 89
imp 30218 89
all 30219
imp 30220 89
= 3230 3804
imp 30222 89
all 30223
imp 30224 89
+ 3809 542
= 17 30226
imp 30227 89
all 30228
imp 30229 89
imp 30230 89
imp 30225 30231
imp 30232 89
imp 30233 89
imp 3802 30234
imp 30235 89
imp 30236 89
imp 2758 30237
imp 30238 89
imp 30239 89
all 30240
imp 30241 89
imp 30242 89
all 30243
imp 30244 89
= 184 3877
imp 30246 89
all 30247
imp 30248 89
imp 30249 3226
all 30250
all 30251
* 2185 5
s 30253
= 695 30254
imp 30255 89
all 30256
imp 30257 89
* 1 30254
+ 30259 127
= 17 30260
imp 30261 89
all 30262
imp 30263 89
imp 30264 89
imp 30258 30265
imp 30266 89
imp 30267 89
imp 30252 30268
imp 30269 89
imp 30270 89
imp 2758 30271
imp 30272 89
imp 30273 89
all 30274
imp 30275 89
imp 30276 89
all 30277
imp 30278 89
= 1 23345
imp 30279 30280
imp 30245 30281
= 592 29872
imp 30283 89
all 30284
imp 30285 89
+ 29877 142
= 17 30287
imp 30288 89
all 30289
imp 30290 89
imp 30291 89
imp 30286 30292
imp 30293 89
imp 30294 89
imp 29870 30295
imp 30296 89
imp 30297 89
imp 2758 30298
imp 30299 89
imp 30300 89
all 30301
imp 30302 89
imp 30303 89
all 30304
imp 30305 89
= 184 1672
imp 30307 89
all 30308
imp 30309 89
imp 30310 3226
all 30311
all 30312
imp 2062 89
imp 30313 30314
imp 30315 89
imp 30316 89
imp 2758 30317
imp 30318 89
imp 30319 89
all 30320
imp 30321 89
imp 30322 89
all 30323
imp 30324 89
= 1 3211
imp 30325 30326
imp 30306 30327
all 30328
imp 29954 2958
imp 30330 89
imp 30331 89
imp 2758 30332
imp 30333 89
imp 30334 89
all 30335
imp 30336 89
imp 30337 89
all 30338
imp 30339 89
imp 29984 30326
imp 30340 30341
all 30342
all 30343
spec 3710 1558 6058
spec 30344 542 30345
spec 30329 17 30346
spec 30282 142 30347
mp 30221 30348 6058
mp 30191 30349 6058
refl 142
law 30351
subst 2391 142 30157 30350 30352
+ 1215 17
s 30354
+ 30355 1
= 30356 1003
imp 30357 89
all 30358
imp 30359 89
imp 201 30360
imp 30113 30361
+ 1377 127
s 30363
+ 30364 1
= 30365 69
imp 30366 89
all 30367
imp 30368 89
imp 3651 30369
imp 27541 30370
all 30371
= 2183 17
imp 30373 89
all 30374
imp 30375 89
+ 14272 127
s 30377
+ 30378 1
= 30379 69
imp 30380 89
all 30381
imp 30382 89
imp 3651 30383
imp 30376 30384
all 30385
all 30386
spec 3663 127 6058
spec 30387 1 30388
spec 30372 17 30389
spec 30362 1558 30390
= 592 13352
imp 30392 89
all 30393
imp 30394 89
+ 13357 142
= 877 30396
imp 30397 89
all 30398
imp 30399 89
imp 30400 89
imp 30395 30401
imp 30402 89
= 12873 2069
imp 30404 89
all 30405
imp 30406 89
= 12878 2377
imp 30408 89
all 30409
imp 30410 89
* 1502 877
s 30412
= 864 30413
imp 30414 89
all 30415
imp 30416 89
* 1 30413
+ 30418 394
= 2063 30419
imp 30420 89
all 30421
imp 30422 89
imp 30423 89
imp 30417 30424
imp 30425 89
imp 3829 14686
imp 30426 30427
imp 30411 30428
= 12899 2588
imp 30430 89
all 30431
imp 30432 89
* 1726 2063
s 30434
= 184 30435
imp 30436 89
all 30437
imp 30438 89
* 1 30435
+ 30440 17
= 2069 30441
imp 30442 89
all 30443
imp 30444 89
imp 30445 89
imp 30439 30446
imp 30447 89
imp 29897 201
imp 30448 30449
imp 30433 30450
all 30451
spec 30452 127 6058
spec 30429 17 30453
= 2183 2069
imp 30455 89
all 30456
imp 30457 89
= 12873 1940
imp 30459 89
all 30460
imp 30461 89
= 12878 1502
imp 30463 89
all 30464
imp 30465 89
imp 22427 14347
imp 30466 30467
spec 14519 1780 14520
spec 30468 2063 30469
spec 117 542 6058
mp 30462 30470 30471
mp 30458 30472 6058
mp 30407 30454 30473
mp 30403 30474 6058
mp 30221 30475 6058
mp 750 30391 30476
mp 23335 30477 6058
subst 30156 30157 142 30353 30478
subst 3633 23346 394 30150 30479
intro 30480
mp 30145 6058 23815
intro 30482
dne 30483
mp 23347 30481 30484
intro 30485
mp 30144 6058 6058
intro 30487
intro 30488
mp 30145 6058 30489
intro 30490
dne 30491
mp 30144 30486 30492
intro 30493
mp 30146 6058 6058
intro 30495
intro 30496
mp 30148 6058 30497
intro 30498
dne 30499
mp 30146 30494 30500
intro 30501
mp 30148 6058 23839
intro 30503
dne 30504
mp 23335 30502 30505
intro 30506
= 3230 13777
imp 30508 89
all 30509
imp 30510 89
+ 13782 542
= 877 30512
imp 30513 89
all 30514
imp 30515 89
imp 30516 89
imp 30511 30517
imp 30518 89
* 1940 2377
s 30520
= 184 30521
imp 30522 89
all 30523
imp 30524 89
* 1 30521
+ 30526 17
= 2588 30527
imp 30528 89
all 30529
imp 30530 89
imp 30531 89
imp 30525 30532
imp 30533 89
= 14903 2377
imp 30535 89
all 30536
imp 30537 89
= 695 24240
imp 30539 89
all 30540
imp 30541 89
+ 24245 127
= 2523 30543
imp 30544 89
all 30545
imp 30546 89
imp 30547 89
imp 30542 30548
imp 30549 89
* 1502 894
s 30551
= 184 30552
imp 30553 89
all 30554
imp 30555 89
* 1 30552
+ 30557 17
= 870 30558
imp 30559 89
all 30560
imp 30561 89
imp 30562 89
imp 30556 30563
imp 30564 89
* 23845 877
s 30566
= 7 30567
imp 30568 89
all 30569
imp 30570 89
* 1 30567
+ 30572 5
= 2063 30573
imp 30574 89
all 30575
imp 30576 89
imp 30577 89
imp 30571 30578
imp 30579 89
= 268 2069
imp 30581 89
all 30582
imp 30583 89
imp 4281 30584
imp 30584 4281
imp 30586 89
imp 30585 30587
imp 30588 89
imp 30589 23966
imp 30590 89
imp 30591 89
imp 23313 30592
imp 30593 89
imp 30580 30594
imp 30426 30595
imp 30565 30596
imp 30550 30597
imp 30538 30598
= 8001 2588
imp 30600 89
all 30601
imp 30602 89
= 592 24285
imp 30604 89
all 30605
imp 30606 89
+ 24290 142
= 2687 30608
imp 30609 89
all 30610
imp 30611 89
imp 30612 89
imp 30607 30613
imp 30614 89
* 1726 870
s 30616
= 695 30617
imp 30618 89
all 30619
imp 30620 89
* 1 30617
+ 30622 127
= 877 30623
imp 30624 89
all 30625
imp 30626 89
imp 30627 89
imp 30621 30628
imp 30629 89
* 23944 2063
s 30631
= 7 30632
imp 30633 89
all 30634
imp 30635 89
* 1 30632
+ 30637 5
= 2069 30638
imp 30639 89
all 30640
imp 30641 89
imp 30642 89
imp 30636 30643
imp 30644 89
imp 30645 4759
imp 30448 30646
imp 30630 30647
imp 30615 30648
imp 30603 30649
all 30650
= 2473 2523
imp 30652 89
all 30653
imp 30654 89
= 864 23391
imp 30656 89
all 30657
imp 30658 89
+ 23396 394
= 2606 30660
imp 30661 89
all 30662
imp 30663 89
imp 30664 89
imp 30659 30665
imp 30666 89
* 2184 877
s 30668
= 695 30669
imp 30670 89
all 30671
imp 30672 89
* 1 30669
+ 30674 127
= 2063 30675
imp 30676 89
all 30677
imp 30678 89
imp 30679 89
imp 30673 30680
imp 30681 89
* 2184 2069
s 30683
= 184 30684
imp 30685 89
all 30686
imp 30687 89
* 1 30684
+ 30689 17
= 2377 30690
imp 30691 89
all 30692
imp 30693 89
imp 30694 89
imp 30688 30695
imp 30696 89
* 2185 2069
s 30698
= 7 30699
imp 30700 89
all 30701
imp 30702 89
* 1 30699
+ 30704 5
= 2377 30705
imp 30706 89
all 30707
imp 30708 89
imp 30709 89
imp 30703 30710
imp 30711 89
= 1218 2588
imp 30713 89
all 30714
imp 30715 89
imp 3762 30716
imp 30716 3762
imp 30718 89
imp 30717 30719
imp 30720 89
imp 30721 3774
imp 30722 89
imp 30723 89
imp 3761 30724
imp 30725 89
imp 30712 30726
imp 30697 30727
imp 30682 30728
imp 30667 30729
imp 30655 30730
all 30731
all 30732
= 3876 2687
imp 30734 89
all 30735
imp 30736 89
= 592 23414
imp 30738 89
all 30739
imp 30740 89
+ 23419 142
= 2612 30742
imp 30743 89
all 30744
imp 30745 89
imp 30746 89
imp 30741 30747
imp 30748 89
* 2046 2063
s 30750
= 695 30751
imp 30752 89
all 30753
imp 30754 89
* 1 30751
+ 30756 127
= 2069 30757
imp 30758 89
all 30759
imp 30760 89
imp 30761 89
imp 30755 30762
imp 30763 89
= 184 17722
imp 30765 89
all 30766
imp 30767 89
+ 17727 17
= 2588 30769
imp 30770 89
all 30771
imp 30772 89
imp 30773 89
imp 30768 30774
imp 30775 89
* 2047 2377
s 30777
= 7 30778
imp 30779 89
all 30780
imp 30781 89
* 1 30778
+ 30783 5
= 2588 30784
imp 30785 89
all 30786
imp 30787 89
imp 30788 89
imp 30782 30789
imp 30790 89
imp 30791 19518
imp 30776 30792
imp 30764 30793
imp 30749 30794
imp 30737 30795
all 30796
all 30797
all 30798
= 864 2606
imp 30800 89
all 30801
imp 30802 89
= 592 19260
imp 30804 89
all 30805
imp 30806 89
+ 19265 142
= 5511 30808
imp 30809 89
all 30810
imp 30811 89
imp 30812 89
imp 30807 30813
imp 30814 89
imp 21896 19666
imp 21881 30816
imp 21869 30817
imp 30815 30818
imp 30803 30819
all 30820
all 30821
all 30822
all 30823
spec 30824 542 6058
spec 30799 5 30825
spec 30733 1 30826
spec 30651 127 30827
spec 30599 394 30828
mp 30458 30829 6058
mp 30534 30830 6058
mp 30128 30831 6058
mp 30403 30832 6058
mp 30519 30833 6058
mp 30149 30507 30834
mp 30135 6058 30835
intro 30836
gen 30837
mp 30130 30131 30838
intro 30839
dne 30840
mp 30113 6058 30841
intro 30842
gen 30843
mp 30092 30109 30844
intro 30845
dne 30846
mp 750 6058 30847
intro 30848
gen 30849
mp 30056 30075 30850
intro 30851
dne 30852
mp 971 6058 30853
intro 30854
gen 30855
mp 13229 13246 30856
intro 30857
dne 30858
intro 30859
intro 30860
intro 30861
gen 30862
gen 30863
intro 30864
gen 30865
mp 29991 30030 30866
spec 29970 549 30867
spec 29947 5 30868
spec 29900 1 30869
spec 107 549 6058
mp 12882 30870 30871
mp 3726 30872 6058
mp 3829 30873 6058
intro 30874
mp 3789 6058 6058
intro 30876
intro 30877
mp 3791 6058 30878
intro 30879
dne 30880
mp 3789 30875 30881
intro 30882
mp 3726 6058 6058
intro 30884
intro 30885
mp 3791 6058 30886
intro 30887
dne 30888
mp 3726 30883 30889
intro 30890
mp 3792 6058 6058
intro 30892
intro 30893
mp 3794 6058 30894
intro 30895
dne 30896
mp 3792 30891 30897
intro 30898
mp 3794 6058 14066
intro 30900
dne 30901
mp 833 30899 30902
intro 30903
mp 3795 30904 6058
intro 30905
intro 30906
gen 30907
gen 30908
gen 30909
gen 30910
gen 30911
gen 30912
gen 30913
gen 30914
gen 30915
gen 30916
mp 3841 29852 30917
intro 30918
s 25562
+ 30920 1
= 30921 3678
imp 30922 89
all 30923
imp 30924 89
+ 3683 25562
= 17 30926
imp 30927 89
all 30928
imp 30929 89
imp 30930 89
imp 30925 30931
imp 30932 89
imp 30933 89
imp 3676 30934
imp 30935 89
imp 30936 89
imp 2758 30937
imp 30938 89
imp 30939 89
all 30940
imp 30941 89
imp 30942 89
all 30943
imp 30944 89
imp 23207 3083
all 30946
all 30947
imp 1796 89
imp 30948 30949
imp 30950 89
imp 30951 89
imp 2758 30952
imp 30953 89
imp 30954 89
all 30955
imp 30956 89
imp 30957 89
all 30958
imp 30959 89
imp 1873 89
imp 30948 30961
imp 30962 89
imp 30963 89
imp 2758 30964
imp 30965 89
imp 30966 89
all 30967
imp 30968 89
imp 30969 89
all 30970
imp 30971 89
imp 30972 119
imp 30960 30973
* 5 887
s 30975
+ 30976 1
= 30977 2768
imp 30978 89
all 30979
imp 30980 89
+ 2773 30975
= 142 30982
imp 30983 89
all 30984
imp 30985 89
imp 30986 89
imp 30981 30987
imp 30988 89
imp 355 30989
imp 3261 30990
all 30991
all 30992
= 592 3285
imp 30994 89
all 30995
imp 30996 89
+ 3290 142
= 17 30998
imp 30999 89
all 31000
imp 31001 89
imp 31002 89
imp 30997 31003
imp 31004 89
imp 31005 89
imp 30993 31006
imp 31007 89
imp 31008 89
imp 2758 31009
imp 31010 89
imp 31011 89
all 31012
imp 31013 89
imp 31014 89
all 31015
imp 31016 89
= 695 3285
imp 31018 89
all 31019
imp 31020 89
+ 3290 127
= 17 31022
imp 31023 89
all 31024
imp 31025 89
imp 31026 89
imp 31021 31027
imp 31028 89
imp 31029 89
imp 30993 31030
imp 31031 89
imp 31032 89
imp 2758 31033
imp 31034 89
imp 31035 89
all 31036
imp 31037 89
imp 31038 89
all 31039
imp 31040 89
imp 31041 119
imp 31017 31042
all 31043
* 5 894
s 31045
+ 31046 1
= 31047 2768
imp 31048 89
all 31049
imp 31050 89
+ 2773 31045
= 142 31052
imp 31053 89
all 31054
imp 31055 89
imp 31056 89
imp 31051 31057
imp 31058 89
imp 355 31059
imp 2867 31060
all 31061
all 31062
imp 31063 2958
imp 31064 89
imp 31065 89
imp 2758 31066
imp 31067 89
imp 31068 89
all 31069
imp 31070 89
imp 31071 89
all 31072
imp 31073 89
imp 31063 2902
imp 31075 89
imp 31076 89
imp 2758 31077
imp 31078 89
imp 31079 89
all 31080
imp 31081 89
imp 31082 89
all 31083
imp 31084 89
imp 31085 119
imp 31074 31086
all 31087
all 31088
spec 2974 127 6058
spec 31089 183 31090
spec 31044 1 31091
spec 30974 3704 31092
mp 3703 31093 6058
imp 14832 3083
all 31095
all 31096
* 1780 5
s 31098
= 695 31099
imp 31100 89
all 31101
imp 31102 89
* 1 31099
+ 31104 127
= 17 31105
imp 31106 89
all 31107
imp 31108 89
imp 31109 89
imp 31103 31110
imp 31111 89
imp 31112 89
imp 31097 31113
imp 31114 89
imp 31115 89
imp 2758 31116
imp 31117 89
imp 31118 89
all 31119
imp 31120 89
imp 31121 89
all 31122
imp 31123 89
s 26873
+ 31125 1
= 31126 1783
imp 31127 89
all 31128
imp 31129 89
+ 1788 26873
= 17 31131
imp 31132 89
all 31133
imp 31134 89
imp 31135 89
imp 31130 31136
imp 31137 89
imp 31138 89
imp 30948 31139
imp 31140 89
imp 31141 89
imp 2758 31142
imp 31143 89
imp 31144 89
all 31145
imp 31146 89
imp 31147 89
all 31148
imp 31149 89
imp 31124 31150
imp 713 30990
all 31152
all 31153
imp 31154 2929
imp 31155 89
imp 31156 89
imp 2758 31157
imp 31158 89
imp 31159 89
all 31160
imp 31161 89
imp 31162 89
all 31163
imp 31164 89
imp 2816 30990
all 31166
all 31167
* 127 720
s 31169
+ 31170 1
= 31171 2838
imp 31172 89
all 31173
imp 31174 89
+ 2843 31169
= 17 31176
imp 31177 89
all 31178
imp 31179 89
imp 31180 89
imp 31175 31181
imp 31182 89
imp 31183 89
imp 31168 31184
imp 31185 89
imp 31186 89
imp 2758 31187
imp 31188 89
imp 31189 89
all 31190
imp 31191 89
imp 31192 89
all 31193
imp 31194 89
imp 31165 31195
all 31196
spec 3034 127 6058
spec 31197 17 31198
spec 31151 5 31199
mp 2969 31200 6058
mp 30945 31094 31201
intro 31202
intro 31203
gen 31204
gen 31205
gen 31206
gen 31207
mp 3711 30919 31208
intro 31209
imp 2863 89
all 31211
imp 31212 89
imp 3667 31213
all 31214
imp 2809 89
all 31216
imp 31217 89
ind 3667
spec 31216 51 6058
spec 3066 1 6058
mp 3066 31220 31221
intro 31222
mp 31218 31219 31223
imp 3703 89
all 31225
imp 31226 89
spec 31225 25092 6058
s 25548
+ 31229 1
= 31230 3678
imp 31231 89
all 31232
imp 31233 89
+ 3683 25548
= 17 31235
imp 31236 89
all 31237
imp 31238 89
imp 31239 89
imp 31234 31240
imp 31241 89
imp 31242 89
imp 3676 31243
imp 31244 89
imp 31245 89
imp 2758 31246
imp 31247 89
imp 31248 89
all 31249
imp 31250 89
imp 31251 89
all 31252
imp 31253 89
imp 2913 31254
imp 713 3083
all 31256
all 31257
imp 31258 2929
imp 31259 89
imp 31260 89
imp 2758 31261
imp 31262 89
imp 31263 89
all 31264
imp 31265 89
imp 31266 89
all 31267
imp 31268 89
imp 2816 3083
all 31270
all 31271
= 31126 2838
imp 31273 89
all 31274
imp 31275 89
+ 2843 26873
= 17 31277
imp 31278 89
all 31279
imp 31280 89
imp 31281 89
imp 31276 31282
imp 31283 89
imp 31284 89
imp 31272 31285
imp 31286 89
imp 31287 89
imp 2758 31288
imp 31289 89
imp 31290 89
all 31291
imp 31292 89
imp 31293 89
all 31294
imp 31295 89
imp 31269 31296
all 31297
spec 3034 17 6058
spec 31298 5 31299
spec 31255 1 31300
mp 2940 31301 6058
mp 3031 31228 31302
intro 31303
mp 31227 6058 31304
intro 31305
gen 31306
mp 3666 6058 31307
intro 31308
dne 31309
intro 31310
gen 31311
mp 31215 31224 31312
gen 31313
mp 3669 31210 31314
intro 31315
= 8 378
imp 31317 89
all 31318
imp 31319 89
+ 268 183
s 1401
+ 1003 313
= 31323 1
+ 2914 17
+ 51 31325
= 1 3653
= 3653 1
+ 31325 51
+ 24971 127
+ 31330 51
= 31331 1
+ 2914 13486
+ 24971 246
+ 24971 1
+ 51 31335
= 31334 31336
+ 4498 8
+ 4498 1
+ 5 31339
= 31338 31340
all 31341
spec 34 2914 6058
spec 31342 51 31343
spec 31337 17 31344
+ 2914 13446
+ 24971 14646
= 31347 31335
= 128 13707
spec 15 17 6058
spec 31349 51 31350
refl 31346
law 31352
subst 31348 13446 13486 31351 31353
+ 31330 1
+ 24971 128
= 31355 31356
+ 4498 5
+ 31358 1
= 31359 31338
all 31360
spec 23 2914 6058
spec 31361 17 31362
spec 31357 51 31363
subst 31332 31346 31333 31354 31364
subst 31332 31333 31326 31345 31365
s 31325
= 1 31331
+ 31325 0
s 31369
+ 31330 0
s 31371
= 31372 208
add0 31325
law 31374
refl 31370
law 31376
subst 31373 31369 31325 31375 31377
addS 31325 0
law 31379
subst 31332 31370 31367 31378 31380
refl 31329
law 31382
subst 31368 31329 31367 31381 31383
= 3653 208
= 3652 13707
refl 1401
law 31387
subst 31386 268 2914 24987 31388
refl 31322
law 31390
subst 31385 1401 31325 31389 31391
subst 31328 31367 31329 31384 31392
subst 31328 31329 31326 31366 31393
subst 31327 31322 31326 31394 31391
+ 2914 183
+ 24971 313
= 31397 31335
= 313 1
= 1 14646
= 14646 1
= 14654 208
add0 17
law 31403
refl 13510
law 31405
subst 31402 13509 17 31404 31406
addS 17 0
law 31408
subst 31401 13510 183 31407 31409
refl 13446
law 31411
subst 31400 13446 183 31410 31412
subst 31399 13446 13486 31351 31413
refl 31396
law 31415
subst 31398 183 13486 31414 31416
+ 1 313
= 31323 31418
refl 31321
law 31420
subst 31419 268 2914 24987 31421
subst 31324 31396 31333 31417 31422
subst 31324 31333 31326 31345 31423
subst 31324 31326 31322 31395 31424
+ 598 1
= 31426 69
imp 31427 89
all 31428
imp 31429 89
+ 31323 1
= 31431 598
imp 31432 89
all 31433
imp 31434 89
+ 2145 591
+ 31436 1
= 31437 27588
imp 31438 89
all 31439
imp 31440 89
= 27589 5
imp 31442 89
all 31443
imp 31444 89
= 31437 5
imp 31446 89
all 31447
imp 31448 89
imp 31445 31449
imp 31441 31450
* 542 127
+ 31452 593
+ 31453 1
= 31454 17
imp 31455 89
all 31456
imp 31457 89
= 31454 5
imp 31459 89
all 31460
imp 31461 89
imp 123 31462
imp 31458 31463
all 31464
spec 140 31321 6058
spec 31465 318 31466
spec 31451 59 31467
+ 268 1
+ 1003 5
= 31470 1
+ 1 2914
= 1 598
= 598 1
* 14623 1
* 14562 5
= 31476 1
+ 55 268
+ 1765 1003
= 31479 1
+ 1 268
+ 5 1003
= 31482 8
refl 31481
law 31484
subst 31483 268 2914 24987 31485
+ 1 1003
= 31479 31487
refl 31478
law 31489
subst 31488 55 1 24795 31490
subst 31480 31481 31472 31486 31491
* 14562 1
+ 55 1096
= 31493 31494
spec 18436 127 18437
spec 31495 1 31496
subst 31477 31478 31472 31492 31497
= 598 64
refl 318
law 31500
subst 31499 313 14623 14669 31501
subst 31474 31475 31472 31498 31502
subst 31473 318 31472 31503 31501
+ 2914 1
+ 1 24971
= 31335 31506
spec 15 2914 6058
spec 31507 1 31508
= 31470 13
refl 31469
law 31511
subst 31510 268 2914 24987 31512
subst 31471 31505 31472 31509 31513
subst 31471 31472 318 31504 31514
= 1004 1003
imp 31516 89
all 31517
imp 31518 89
= 27866 2145
imp 31520 89
all 31521
imp 31522 89
+ 2145 5
= 31437 31524
imp 31525 89
all 31526
imp 31527 89
imp 4195 31528
imp 31523 31529
+ 31452 1
= 31531 31452
imp 31532 89
all 31533
imp 31534 89
+ 31452 17
+ 31536 1
+ 31452 5
= 31537 31538
imp 31539 89
all 31540
imp 31541 89
imp 123 31542
imp 31535 31543
all 31544
* 549 142
+ 31546 1
= 31547 127
imp 31548 89
all 31549
imp 31550 89
+ 31546 17
+ 31552 1
= 31553 150
imp 31554 89
all 31555
imp 31556 89
imp 123 31557
imp 31551 31558
all 31559
all 31560
spec 159 268 6058
spec 31561 268 31562
spec 31545 183 31563
spec 31530 1 31564
spec 107 268 6058
mp 31519 31565 31566
mp 3651 31567 6058
subst 31449 31469 318 31515 31568
mp 31435 31468 31569
= 3230 142
imp 31571 89
all 31572
imp 31573 89
= 27602 1003
imp 31575 89
all 31576
imp 31577 89
imp 123 31578
imp 31574 31579
all 31580
= 2183 127
imp 31582 89
all 31583
imp 31584 89
+ 2020 1
= 31586 163
imp 31587 89
all 31588
imp 31589 89
imp 123 31590
imp 31585 31591
all 31592
all 31593
spec 172 313 6058
spec 31594 5 31595
spec 31581 1 31596
spec 27595 1 31597
mp 3647 31598 6058
mp 107 31599 24863
mp 31430 31570 31600
subst 31320 31321 31322 31425 31601
intro 31602
intro 31603
gen 31604
gen 31605
gen 31606
gen 31607
mp 3664 31316 31608
intro 31609
imp 541 3610
all 31611
all 31612
imp 3596 26107
imp 31613 31614
all 31615
all 31616
all 31617
imp 3642 31618
all 31619
imp 355 24753
imp 541 31621
all 31622
all 31623
= 128 0
imp 31625 89
all 31626
imp 31627 89
imp 3596 31628
imp 31624 31629
all 31630
all 31631
all 31632
ind 3642
= 7 5202
imp 31635 89
all 31636
imp 31637 89
+ 5207 5
= 127 31639
imp 31640 89
all 31641
imp 31642 89
imp 31643 89
imp 31638 31644
imp 31645 89
imp 31646 89
all 31647
imp 14774 89
all 31649
imp 31650 89
all 31651
spec 365 5 6058
spec 31652 1 31653
spec 363 0 31654
= 143 0
imp 31656 89
all 31657
imp 31658 89
= 7 1613
imp 31660 89
all 31661
imp 31662 89
+ 1618 5
= 142 31664
imp 31665 89
all 31666
imp 31667 89
imp 31668 89
imp 31663 31669
imp 31670 89
imp 31671 24753
imp 1351 31672
imp 2045 24753
imp 713 31674
all 31675
spec 31676 0 6058
spec 31673 1 31677
= 0 127
imp 31679 89
= 2 142
imp 31681 89
all 31682
imp 31683 89
spec 24830 127 24831
spec 112 127 6058
mp 31684 31685 31686
subst 206 0 127 6058 24857
mp 1574 6058 31688
intro 31689
mp 31680 31687 31690
mp 389 31678 31691
mp 31646 31692 6058
mp 24753 24760 31693
mp 112 31694 24762
mp 195 14085 31695
intro 31696
dne 31697
mp 31659 6058 31698
intro 31699
gen 31700
mp 31648 31655 31701
intro 31702
dne 31703
mp 31628 6058 31704
intro 31705
spec 112 0 6058
subst 1058 0 17 24839 31707
mp 31628 6058 31708
intro 31709
mp 4475 31706 31710
intro 31711
dne 31712
intro 31713
intro 31714
gen 31715
gen 31716
gen 31717
mp 31633 31634 31718
= 127 208
imp 31720 89
all 31721
spec 213 17 6058
mp 4475 31723 6058
= 143 593
imp 31725 89
all 31726
imp 31727 89
= 8 1780
imp 31729 89
all 31730
imp 31731 89
subst 3536 127 208 6058 23797
= 184 591
imp 31734 89
all 31735
imp 31736 89
= 7 411
imp 31738 89
all 31739
imp 31740 89
* 1 411
+ 31742 5
= 542 31743
imp 31744 89
all 31745
imp 31746 89
imp 31747 89
imp 31741 31748
imp 31749 89
imp 31750 37
imp 12953 31751
imp 31737 31752
imp 3622 31753
all 31754
all 31755
all 31756
= 7 1940
imp 31758 89
all 31759
imp 31760 89
imp 2045 31761
imp 616 31762
all 31763
all 31764
imp 355 3950
imp 541 31766
all 31767
all 31768
= 128 720
imp 31770 89
all 31771
imp 31772 89
imp 3596 31773
imp 31769 31774
all 31775
all 31776
all 31777
imp 355 3926
imp 541 31779
all 31780
all 31781
= 128 865
imp 31783 89
all 31784
imp 31785 89
imp 3596 31786
imp 31782 31787
all 31788
all 31789
all 31790
= 542 348
imp 31792 89
all 31793
imp 31794 89
imp 31795 89
imp 337 31796
imp 31797 89
= 7 1502
imp 31799 89
all 31800
imp 31801 89
imp 31798 31802
imp 31737 31803
all 31804
all 31805
= 695 593
imp 31807 89
all 31808
imp 31809 89
= 549 647
imp 31811 89
all 31812
imp 31813 89
imp 31814 89
imp 646 31815
imp 31816 89
= 549 673
imp 31818 89
all 31819
imp 31820 89
imp 31821 89
imp 671 31822
imp 31823 89
imp 31824 37
imp 31817 31825
imp 3489 31826
imp 31810 31827
all 31828
all 31829
all 31830
imp 31831 2816
imp 31806 31832
imp 31791 31833
imp 355 5033
imp 541 31835
all 31836
all 31837
imp 3596 12941
imp 31838 31839
all 31840
all 31841
all 31842
= 7 1726
imp 31844 89
all 31845
imp 31846 89
imp 355 31847
imp 3489 31848
all 31849
all 31850
= 695 1940
imp 31852 89
all 31853
imp 31854 89
imp 3618 31855
imp 31851 31856
imp 31843 31857
all 31858
imp 355 15130
imp 541 31860
all 31861
all 31862
imp 3596 29951
imp 31863 31864
all 31865
all 31866
all 31867
= 7 2184
imp 31869 89
all 31870
imp 31871 89
imp 355 31872
imp 3489 31873
all 31874
all 31875
= 695 1502
imp 31877 89
all 31878
imp 31879 89
imp 3618 31880
imp 31876 31881
imp 31868 31882
all 31883
all 31884
spec 3628 142 6058
spec 31885 1 31886
spec 31859 17 31887
spec 31834 5 31888
mp 31778 31889 6058
imp 31750 31802
imp 1289 31891
all 31892
all 31893
subst 31894 127 208 6058 6058
mp 31765 31890 31895
imp 558 37
imp 3535 31897
imp 4430 31898
imp 1764 31899
all 31900
all 31901
all 31902
subst 31903 127 208 6058 6058
mp 31757 31896 31904
subst 31732 208 127 31733 31905
mp 31728 6058 31906
intro 31907
gen 31908
mp 31722 31724 31909
intro 31910
dne 31911
mp 26107 6058 31912
intro 31913
= 8 593
imp 31915 89
all 31916
imp 31917 89
spec 112 313 6058
subst 31918 0 17 24839 31919
mp 26107 6058 31920
intro 31921
mp 4475 31914 31922
intro 31923
dne 31924
intro 31925
intro 31926
gen 31927
gen 31928
gen 31929
intro 31930
gen 31931
mp 31620 31719 31932
mp 3643 31610 31933
intro 31934
* 591 17
s 31936
= 7 31937
imp 31938 89
all 31939
imp 31940 89
* 1 31937
+ 31942 5
= 127 31943
imp 31944 89
all 31945
imp 31946 89
imp 31947 89
imp 31941 31948
imp 31949 89
imp 31950 89
all 31951
spec 363 17 31654
= 5 394
imp 23591 31954
imp 23591 89
imp 31956 119
imp 31957 89
imp 31955 31958
imp 31959 89
imp 31960 89
imp 3358 31961
imp 31962 89
imp 31963 89
all 31964
imp 31965 89
imp 355 31966
imp 14832 31967
all 31968
all 31969
imp 31970 89
all 31971
imp 31972 89
imp 31973 89
all 31974
imp 22241 3390
imp 22241 89
imp 31977 119
imp 31978 89
imp 31976 31979
imp 31980 89
imp 31981 89
imp 14968 31982
imp 31983 89
imp 31984 89
all 31985
imp 31986 89
imp 355 31987
imp 541 31988
all 31989
all 31990
imp 31991 89
all 31992
imp 31993 89
imp 31994 89
all 31995
imp 31996 89
= 1 894
imp 31998 3390
imp 31998 89
imp 32000 119
imp 32001 89
imp 31999 32002
imp 32003 89
imp 32004 89
imp 3388 32005
imp 32006 89
imp 32007 89
all 32008
imp 32009 89
imp 355 32010
imp 541 32011
all 32012
all 32013
imp 32014 89
all 32015
imp 32016 89
imp 32017 89
all 32018
imp 32019 89
all 32020
imp 13172 3397
imp 32022 89
imp 32023 89
all 32024
imp 32025 89
imp 355 32026
imp 541 32027
all 32028
all 32029
imp 32030 89
all 32031
imp 32032 89
imp 32033 89
all 32034
imp 32035 89
all 32036
all 32037
= 870 3381
imp 32039 89
all 32040
imp 32041 89
imp 32042 89
imp 3380 32043
imp 32044 89
imp 32045 3397
imp 32046 89
imp 32047 89
all 32048
imp 32049 89
imp 355 32050
imp 541 32051
all 32052
all 32053
imp 32054 89
all 32055
imp 32056 89
imp 32057 89
all 32058
imp 32059 89
all 32060
all 32061
all 32062
spec 3436 17 6058
spec 32063 5 32064
spec 32038 142 32065
spec 32021 1 32066
spec 31997 127 32067
= 864 1780
imp 32069 89
all 32070
imp 32071 89
= 3230 1940
imp 32073 89
all 32074
imp 32075 89
imp 14832 3586
all 32077
all 32078
imp 3210 3591
imp 28831 32080
all 32081
all 32082
all 32083
imp 32084 89
imp 32079 32085
imp 32086 89
= 1911 549
imp 32088 89
all 32089
imp 32090 89
= 2183 6
imp 32092 89
all 32093
imp 32094 89
imp 13413 32095
spec 190 394 6058
spec 32096 542 32097
imp 14774 3950
imp 3210 32099
all 32100
all 32101
imp 22749 14803
imp 1959 32103
all 32104
all 32105
all 32106
= 12873 720
imp 32108 89
all 32109
imp 32110 89
imp 32107 32111
imp 32102 32112
imp 22749 31779
all 32114
all 32115
imp 4830 3591
imp 1521 32117
all 32118
all 32119
all 32120
= 12878 865
imp 32122 89
all 32123
imp 32124 89
imp 32121 32125
imp 32116 32126
all 32127
spec 31842 394 6058
spec 32128 5 32129
spec 32113 1 32130
mp 32079 32131 6058
mp 32084 32132 6058
mp 32091 32098 32133
intro 32134
mp 32084 6058 6058
intro 32136
intro 32137
mp 32086 6058 32138
intro 32139
dne 32140
mp 32084 32135 32141
intro 32142
mp 32079 6058 6058
intro 32144
intro 32145
mp 32086 6058 32146
intro 32147
dne 32148
mp 32079 32143 32149
intro 32150
* 1780 142
s 32152
= 695 32153
imp 32154 89
all 32155
imp 32156 89
* 1 32153
+ 32158 127
= 394 32159
imp 32160 89
all 32161
imp 32162 89
imp 32163 89
imp 32157 32164
imp 32165 89
imp 3261 3562
imp 1800 32167
all 32168
all 32169
all 32170
imp 558 31847
imp 23207 32172
all 32173
all 32174
imp 729 31872
imp 3261 32176
all 32177
all 32178
= 695 2184
imp 32180 89
all 32181
imp 32182 89
imp 23289 14970
imp 32183 32184
all 32185
all 32186
all 32187
= 7 1942
imp 32189 89
all 32190
imp 32191 89
+ 1947 5
= 542 32193
imp 32194 89
all 32195
imp 32196 89
imp 32197 89
imp 32192 32198
imp 32199 89
imp 22241 1346
imp 32201 31979
imp 32202 89
imp 32203 89
imp 14968 32204
imp 32205 89
imp 32206 89
all 32207
imp 32208 89
imp 2045 32209
imp 3210 32210
all 32211
all 32212
imp 2045 3950
imp 3210 32214
all 32215
all 32216
imp 22749 31752
imp 1959 32218
all 32219
all 32220
all 32221
imp 32222 89
imp 32217 32223
imp 32224 89
imp 32213 32225
imp 32200 32226
imp 32188 32227
imp 32179 32228
imp 23289 3494
all 32230
all 32231
= 695 2046
imp 32233 89
all 32234
imp 32235 89
imp 30161 3518
imp 32236 32237
all 32238
all 32239
all 32240
= 7 1504
imp 32242 89
all 32243
imp 32244 89
+ 1509 5
= 549 32246
imp 32247 89
all 32248
imp 32249 89
imp 32250 89
imp 32245 32251
imp 32252 89
imp 31750 3548
imp 22749 32254
all 32255
all 32256
imp 31750 967
imp 22749 32258
all 32259
all 32260
imp 4830 31898
imp 1521 32262
all 32263
all 32264
all 32265
imp 32266 89
imp 32261 32267
imp 32268 89
imp 32257 32269
imp 32253 32270
imp 32241 32271
imp 32232 32272
all 32273
imp 3516 3493
imp 3489 32275
all 32276
all 32277
imp 2816 15371
imp 3501 32279
all 32280
all 32281
all 32282
imp 13172 3543
imp 32284 89
imp 32285 89
all 32286
imp 32287 89
imp 558 32288
imp 541 32289
all 32290
all 32291
imp 32292 3570
imp 3358 32293
imp 32283 32294
imp 32278 32295
all 32296
all 32297
imp 2587 3493
imp 3489 32299
all 32300
all 32301
= 7 2206
imp 32303 89
all 32304
imp 32305 89
+ 2211 5
= 870 32307
imp 32308 89
all 32309
imp 32310 89
imp 32311 89
imp 32306 32312
imp 32313 89
imp 7265 37
imp 32314 32315
imp 2816 32316
imp 3501 32317
all 32318
all 32319
all 32320
= 720 551
imp 32322 89
all 32323
imp 32324 89
imp 32325 89
imp 548 32326
imp 32327 89
imp 32314 3543
imp 32329 89
imp 32330 89
all 32331
imp 32332 89
imp 32328 32333
imp 541 32334
all 32335
all 32336
imp 32328 967
imp 541 32338
all 32339
all 32340
= 865 3351
imp 32342 89
all 32343
imp 32344 89
imp 32345 89
imp 3349 32346
imp 32347 89
= 865 722
imp 32349 89
all 32350
imp 32351 89
imp 32352 89
imp 719 32353
imp 32354 89
imp 32355 37
imp 32348 32356
imp 713 32357
imp 3560 32358
all 32359
all 32360
all 32361
imp 32362 89
imp 32341 32363
imp 32364 89
imp 32337 32365
imp 14968 32366
imp 32321 32367
imp 32302 32368
all 32369
all 32370
all 32371
imp 7265 3493
imp 3489 32373
all 32374
all 32375
= 7 17606
imp 32377 89
all 32378
imp 32379 89
+ 17611 5
= 877 32381
imp 32382 89
all 32383
imp 32384 89
imp 32385 89
imp 32380 32386
imp 32387 89
imp 4845 37
imp 32388 32389
imp 2816 32390
imp 3501 32391
all 32392
all 32393
all 32394
imp 32388 3543
imp 32396 89
imp 32397 89
all 32398
imp 32399 89
imp 558 32400
imp 541 32401
all 32402
all 32403
imp 32404 3570
imp 3388 32405
imp 32395 32406
imp 32376 32407
all 32408
all 32409
all 32410
all 32411
= 877 2983
imp 32413 89
all 32414
imp 32415 89
imp 32416 89
imp 2981 32417
imp 32418 89
imp 32419 3493
imp 3489 32420
all 32421
all 32422
= 2063 3381
imp 32424 89
all 32425
imp 32426 89
imp 32427 89
imp 3380 32428
imp 32429 89
= 2063 3509
imp 32431 89
all 32432
imp 32433 89
imp 32434 89
imp 3507 32435
imp 32436 89
imp 32437 37
imp 32430 32438
imp 2816 32439
imp 3501 32440
all 32441
all 32442
all 32443
= 894 3528
imp 32445 89
all 32446
imp 32447 89
imp 32448 89
imp 3527 32449
imp 32450 89
imp 32430 3543
imp 32452 89
imp 32453 89
all 32454
imp 32455 89
imp 558 32456
imp 541 32457
all 32458
all 32459
imp 32460 3570
imp 32451 32461
imp 32444 32462
imp 32423 32463
all 32464
all 32465
all 32466
all 32467
all 32468
spec 3580 142 6058
spec 32469 127 32470
spec 32412 5 32471
spec 32372 1 32472
spec 32298 394 32473
spec 32274 542 32474
spec 32229 17 32475
mp 32175 32476 6058
mp 32171 32477 6058
mp 32166 32478 6058
mp 31970 32479 6058
mp 32087 32151 32480
mp 32076 6058 32481
intro 32482
gen 32483
mp 31972 6058 32484
intro 32485
dne 32486
mp 32072 6058 32487
intro 32488
gen 32489
mp 31975 32068 32490
intro 32491
dne 32492
mp 597 6058 32493
intro 32494
gen 32495
mp 31952 31953 32496
intro 32497
dne 32498
intro 32499
intro 32500
intro 32501
gen 32502
gen 32503
gen 32504
gen 32505
mp 3629 31935 32506
intro 32507
* 591 887
s 32509
= 7 32510
imp 32511 89
all 32512
imp 32513 89
* 1 32510
+ 32515 5
= 894 32516
imp 32517 89
all 32518
imp 32519 89
imp 32520 89
imp 32514 32521
imp 32522 89
imp 32523 3366
imp 32524 89
imp 32525 89
all 32526
imp 32527 89
imp 3358 32528
imp 3560 32529
imp 14539 31954
imp 14539 89
imp 32532 119
imp 32533 89
imp 32531 32534
imp 32535 89
imp 32536 89
imp 32314 32537
imp 32538 89
imp 32539 89
all 32540
imp 32541 89
imp 2990 32542
imp 2867 32543
all 32544
spec 32545 5 6058
spec 32530 1 32546
mp 541 32547 6058
mp 558 32548 6058
imp 1147 89
= 8 394
imp 32551 89
all 32552
imp 32553 89
= 1735 542
imp 32555 89
all 32556
imp 32557 89
imp 31954 3536
imp 31954 89
imp 32560 1459
imp 32561 89
imp 32559 32562
imp 32563 89
imp 32564 3633
imp 3472 32565
imp 26097 32566
imp 32558 32567
= 25 549
imp 32569 89
all 32570
imp 32571 89
imp 3390 2391
imp 3390 89
imp 32574 1459
imp 32575 89
imp 32573 32576
imp 32577 89
imp 32578 14531
imp 32560 32579
imp 32572 32580
imp 32091 32581
all 32582
= 25 720
imp 32584 89
all 32585
imp 32586 89
= 5 549
imp 32588 1174
imp 32588 89
imp 32590 1459
imp 32591 89
imp 32589 32592
imp 32593 89
imp 32594 1707
imp 3447 32595
imp 32587 32596
imp 31773 32597
all 32598
all 32599
spec 3460 142 6058
spec 32600 127 32601
spec 32583 1 32602
spec 32568 5 32603
= 864 6
imp 32605 89
all 32606
imp 32607 89
imp 32608 3859
spec 282 127 6058
spec 32609 142 32610
* 1780 865
s 32612
= 592 32613
imp 32614 89
all 32615
imp 32616 89
* 1 32613
+ 32618 142
= 887 32619
imp 32620 89
all 32621
imp 32622 89
imp 32623 89
imp 32617 32624
imp 32625 89
= 3230 1780
imp 32627 89
all 32628
imp 32629 89
= 2183 1940
imp 32631 89
all 32632
imp 32633 89
imp 30128 3609
imp 32634 32635
imp 7265 31761
imp 23207 32637
all 32638
spec 32639 394 6058
spec 32636 127 32640
spec 107 593 6058
mp 32630 32641 32642
mp 32626 32643 6058
mp 597 32611 32644
mp 27854 32604 32645
= 7 593
imp 32647 89
all 32648
imp 32649 89
spec 281 142 26102
= 592 1940
imp 32652 89
all 32653
imp 32654 89
imp 32523 3609
imp 32655 32656
spec 32639 17 6058
spec 32657 1 32658
imp 13413 4195
imp 14678 32660
spec 27619 394 27620
spec 32661 593 32662
mp 3560 32663 6058
spec 117 394 6058
mp 13399 32664 32665
mp 3501 32659 32666
mp 3388 32667 6058
mp 32650 32651 32668
mp 32554 32646 32669
= 17 394
imp 21473 89
imp 4195 32672
spec 204 17 6058
spec 32673 394 32674
mp 3560 32675 6058
= 592 1523
imp 32677 89
all 32678
imp 32679 89
+ 1528 142
= 887 32681
imp 32682 89
all 32683
imp 32684 89
imp 32685 89
imp 32680 32686
imp 32687 89
= 127 542
imp 30128 32689
imp 32523 32690
imp 32634 32691
imp 32655 32692
= 864 1502
imp 32694 89
all 32695
imp 32696 89
= 7 8348
imp 32698 89
all 32699
imp 32700 89
+ 8353 5
= 870 32702
imp 32703 89
all 32704
imp 32705 89
imp 32706 89
imp 32701 32707
imp 32708 89
= 142 5
imp 7265 32710
imp 32709 32711
imp 23207 32712
imp 32697 32713
all 32714
imp 3261 32390
imp 1800 32716
all 32717
all 32718
spec 32719 17 6058
spec 32715 394 32720
spec 32693 127 32721
mp 3501 32722 32666
mp 32630 32723 32642
subst 32523 1 127 6058 6058
mp 32688 32724 32725
mp 32626 32726 6058
mp 32671 32676 32727
intro 32728
mp 32550 32670 32729
mp 3542 32730 6058
intro 32731
mp 3542 6058 6058
intro 32733
intro 32734
mp 3544 6058 32735
intro 32736
dne 32737
mp 3542 32732 32738
intro 32739
mp 3388 6058 6058
intro 32741
intro 32742
mp 3544 6058 32743
intro 32744
dne 32745
mp 3388 32740 32746
intro 32747
mp 3545 32748 6058
mp 541 6058 32749
intro 32750
gen 32751
mp 3547 32549 32752
intro 32753
dne 32754
intro 32755
intro 32756
gen 32757
gen 32758
mp 3556 6058 32759
imp 32709 32537
imp 32761 89
imp 32762 89
all 32763
imp 32764 89
imp 17376 32765
imp 14678 32766
imp 32388 3397
imp 32768 89
imp 32769 89
all 32770
imp 32771 89
imp 3516 32772
imp 14832 32773
all 32774
spec 32775 17 6058
spec 32767 1 32776
mp 3560 32777 6058
mp 3358 32778 6058
* 591 894
s 32780
= 7 32781
imp 32782 89
all 32783
imp 32784 89
* 1 32781
+ 32786 5
= 870 32787
imp 32788 89
all 32789
imp 32790 89
imp 32791 89
imp 32785 32792
imp 32793 89
imp 14539 32671
imp 32532 1010
imp 32796 89
imp 32795 32797
imp 32798 89
imp 32799 89
imp 32794 32800
imp 32801 89
imp 32802 89
all 32803
= 7 872
imp 32805 89
all 32806
imp 32807 89
+ 878 5
= 877 32809
imp 32810 89
all 32811
imp 32812 89
imp 32813 89
imp 32808 32814
imp 32815 89
imp 32816 3397
imp 32817 89
imp 32818 89
all 32819
imp 32820 89
imp 13227 32821
imp 22731 32822
= 1 720
imp 32824 32588
imp 32824 89
imp 32826 119
imp 32827 89
imp 32825 32828
imp 32829 89
imp 32830 89
imp 4895 32831
imp 32832 89
imp 32833 89
all 32834
imp 32835 89
imp 2587 32836
imp 3210 32837
all 32838
spec 32839 17 6058
spec 32823 5 32840
mp 14787 32841 6058
mp 1974 32842 6058
= 592 1502
imp 32844 89
all 32845
imp 32846 89
= 3230 1726
imp 32848 89
all 32849
imp 32850 89
= 864 1726
imp 32852 89
all 32853
imp 32854 89
* 1780 870
s 32856
= 7 32857
imp 32858 89
all 32859
imp 32860 89
* 1 32857
+ 32862 5
= 877 32863
imp 32864 89
all 32865
imp 32866 89
imp 32867 89
imp 32861 32868
imp 32869 89
imp 32816 17663
imp 32870 32871
imp 32855 32872
imp 32851 32873
= 2183 2184
imp 32875 89
all 32876
imp 32877 89
* 1940 877
s 32879
= 7 32880
imp 32881 89
all 32882
imp 32883 89
* 1 32880
+ 32885 5
= 2063 32886
imp 32887 89
all 32888
imp 32889 89
imp 32890 89
imp 32884 32891
imp 32892 89
imp 4910 23560
imp 32893 32894
imp 23289 32895
imp 32878 32896
all 32897
imp 30161 5094
imp 32236 32899
all 32900
all 32901
spec 32902 142 6058
spec 32898 127 32903
spec 32874 1 32904
imp 14516 13403
imp 17468 32906
imp 123 22295
imp 30376 32908
all 32909
spec 140 591 6058
spec 32910 549 32911
spec 32907 1940 32912
mp 17464 32913 6058
spec 117 549 6058
mp 30466 32914 32915
mp 32697 32905 32916
imp 14516 14686
imp 869 32918
spec 27544 549 27545
spec 32919 1940 32920
mp 22731 32921 6058
mp 30466 32922 32915
mp 32847 32917 32923
imp 3390 32671
imp 32574 37
imp 32926 89
imp 32925 32927
imp 32928 89
= 17 542
imp 32930 89
= 17 549
imp 32932 14539
imp 32932 89
imp 32934 1174
imp 32935 89
imp 32933 32936
imp 32937 89
imp 32588 14539
imp 32939 32592
imp 32940 89
imp 32941 37
imp 32938 32942
imp 32574 32943
imp 32931 32944
= 127 549
imp 32946 89
= 127 720
imp 32948 3389
imp 32948 89
imp 32950 1147
imp 32951 89
imp 32949 32952
imp 32953 89
= 5 720
imp 32955 3389
imp 32955 89
imp 32957 1459
imp 32958 89
imp 32956 32959
imp 32960 89
imp 32961 1009
imp 32954 32962
imp 32590 32963
imp 32947 32964
all 32965
= 17 720
imp 32967 89
imp 21438 32824
imp 21438 89
imp 32970 1174
imp 32971 89
imp 32969 32972
imp 32973 89
imp 23354 32824
imp 23355 1459
imp 32976 89
imp 32975 32977
imp 32978 89
imp 32979 37
imp 32974 32980
imp 32957 32981
imp 32968 32982
all 32983
all 32984
= 17 887
imp 32986 1147
imp 32986 89
imp 32988 1174
imp 32989 89
imp 32987 32990
imp 32991 89
= 5 887
imp 32993 1147
imp 32993 89
imp 32995 1459
imp 32996 89
imp 32994 32997
imp 32998 89
imp 32999 37
imp 32992 33000
imp 3449 33001
imp 3463 33002
all 33003
all 33004
all 33005
spec 3484 542 6058
spec 33006 394 33007
spec 32985 5 33008
spec 32966 1 33009
spec 32945 17 33010
= 142 549
imp 13403 28650
spec 204 142 6058
spec 33013 549 33014
mp 17464 33015 6058
= 3230 30552
imp 33017 89
all 33018
imp 33019 89
+ 30557 542
= 870 33021
imp 33022 89
all 33023
imp 33024 89
imp 33025 89
imp 33020 33026
imp 33027 89
= 3230 8348
imp 33029 89
all 33030
imp 33031 89
+ 8353 542
= 870 33033
imp 33034 89
all 33035
imp 33036 89
imp 33037 89
imp 33032 33038
imp 33039 89
= 14903 1502
imp 33041 89
all 33042
imp 33043 89
= 8001 1726
imp 33045 89
all 33046
imp 33047 89
= 7 30617
imp 33049 89
all 33050
imp 33051 89
+ 30622 5
= 877 33053
imp 33054 89
all 33055
imp 33056 89
imp 33057 89
imp 33052 33058
imp 33059 89
= 394 720
imp 33060 33061
imp 32870 33062
imp 33048 33063
imp 32851 33064
spec 32898 549 32903
spec 33065 394 33066
mp 32697 33067 32916
spec 107 1940 6058
mp 33044 33068 33069
subst 32870 5 394 6058 6058
mp 33040 33070 33071
mp 33028 33072 6058
mp 33012 33016 33073
intro 33074
mp 32560 33011 33075
imp 14686 28635
spec 204 127 6058
spec 33077 549 33078
mp 22731 33079 6058
= 3230 32781
imp 33081 89
all 33082
imp 33083 89
+ 32786 542
= 870 33085
imp 33086 89
all 33087
imp 33088 89
imp 33089 89
imp 33084 33090
imp 33091 89
= 142 720
imp 33060 33093
imp 32816 33094
imp 33048 33095
imp 32855 33096
= 3230 2184
imp 33098 89
all 33099
imp 33100 89
* 1780 877
s 33102
= 7 33103
imp 33104 89
all 33105
imp 33106 89
* 1 33103
+ 33108 5
= 2063 33109
imp 33110 89
all 33111
imp 33112 89
imp 33113 89
imp 33107 33114
imp 33115 89
imp 4910 23550
imp 33116 33117
imp 23289 33118
imp 33101 33119
all 33120
spec 32902 127 6058
spec 33121 549 33122
spec 33097 394 33123
mp 32847 33124 32923
mp 33044 33125 33069
subst 32816 1 394 6058 6058
mp 33092 33126 33127
mp 33028 33128 6058
mp 32946 33080 33129
intro 33130
mp 3361 33076 33131
mp 32929 33132 6058
mp 32799 33133 6058
subst 32870 5 1 33134 6058
mp 32709 32924 33135
mp 32794 33136 6058
intro 33137
mp 32799 6058 6058
intro 33139
intro 33140
mp 32801 6058 33141
intro 33142
dne 33143
mp 32799 33138 33144
intro 33145
mp 32794 6058 6058
intro 33147
intro 33148
mp 32801 6058 33149
intro 33150
dne 33151
mp 32794 33146 33152
intro 33153
mp 32802 33154 6058
mp 3419 6058 33155
intro 33156
gen 33157
mp 32804 32843 33158
intro 33159
dne 33160
intro 33161
mp 3365 6058 6058
intro 33163
intro 33164
mp 32524 6058 33165
intro 33166
dne 33167
mp 3365 33162 33168
intro 33169
mp 32523 6058 6058
intro 33171
intro 33172
mp 32524 6058 33173
intro 33174
dne 33175
mp 32523 33170 33176
intro 33177
mp 32525 33178 6058
mp 17396 6058 33179
intro 33180
gen 33181
mp 32527 32779 33182
intro 33183
dne 33184
intro 33185
intro 33186
intro 33187
intro 33188
gen 33189
gen 33190
gen 33191
mp 3567 32760 33192
intro 33193
intro 33194
intro 33195
intro 33196
intro 33197
gen 33198
gen 33199
gen 33200
gen 33201
gen 33202
gen 33203
gen 33204
mp 3581 32508 33205
intro 33206
mp 3473 6058 6058
intro 33208
intro 33209
mp 3475 6058 33210
intro 33211
dne 33212
mp 3472 33213 6058
mp 3467 6058 6058
intro 33215
intro 33216
mp 3469 6058 33217
intro 33218
dne 33219
mp 3466 33220 6058
subst 1459 1 17 33221 14166
subst 21473 1 5 33214 33222
mp 37 6058 33223
intro 33224
mp 3471 6058 6058
intro 33226
intro 33227
mp 3475 6058 33228
intro 33229
dne 33230
mp 3359 33231 6058
subst 21473 1 127 33232 33222
mp 3462 6058 33233
intro 33234
dne 33235
mp 37 6058 33236
intro 33237
mp 3472 33225 33238
intro 33239
dne 33240
mp 37 6058 33241
intro 33242
mp 3465 6058 6058
intro 33244
intro 33245
mp 3469 6058 33246
intro 33247
dne 33248
mp 3464 33249 6058
subst 1459 1 5 33214 14166
subst 1010 1 127 33250 33251
mp 1346 6058 33252
intro 33253
dne 33254
mp 37 6058 33255
intro 33256
subst 1174 5 142 6058 24705
subst 21473 142 5 33258 6058
mp 37 6058 33259
intro 33260
mp 3472 33257 33261
intro 33262
dne 33263
mp 37 6058 33264
intro 33265
mp 3466 33243 33266
intro 33267
dne 33268
intro 33269
intro 33270
intro 33271
intro 33272
gen 33273
gen 33274
gen 33275
gen 33276
gen 33277
mp 3485 33207 33278
intro 33279
mp 3450 6058 6058
intro 33281
intro 33282
mp 3452 6058 33283
intro 33284
dne 33285
mp 3449 33286 6058
subst 1459 1 5 33287 14166
spec 23611 127 23612
mp 3445 33289 6058
mp 3449 33290 6058
subst 1002 5 1 33288 33291
mp 967 6058 33292
intro 33293
mp 3448 6058 6058
intro 33295
intro 33296
mp 3452 6058 33297
intro 33298
dne 33299
mp 1346 33300 6058
subst 1459 1 17 33301 14166
imp 32672 4195
imp 665 33303
spec 225 17 6058
spec 33304 127 33305
mp 3441 33306 6058
subst 1147 17 127 6058 24838
subst 1010 127 17 33308 6058
mp 3446 6058 33309
intro 33310
mp 3463 33307 33311
subst 1002 17 1 33302 33312
mp 967 6058 33313
intro 33314
mp 3449 33294 33315
intro 33316
dne 33317
intro 33318
intro 33319
intro 33320
intro 33321
gen 33322
gen 33323
gen 33324
gen 33325
mp 3461 33280 33326
intro 33327
imp 14968 32537
imp 33329 89
imp 33330 89
all 33331
imp 33332 89
imp 33333 89
all 33334
imp 33335 89
imp 409 33336
all 33337
imp 13172 32831
imp 33339 89
imp 33340 89
all 33341
imp 33342 89
imp 355 33343
imp 541 33344
all 33345
all 33346
imp 33347 89
all 33348
imp 33349 89
imp 33350 89
all 33351
imp 33352 89
imp 33338 33353
imp 3389 3359
imp 33355 3394
imp 33356 89
imp 33357 89
imp 3388 33358
imp 33359 89
imp 33360 89
all 33361
imp 33362 89
imp 33363 89
all 33364
imp 33365 89
imp 409 33366
all 33367
imp 23591 3390
imp 33369 31958
imp 33370 89
imp 33371 89
imp 32314 33372
imp 33373 89
imp 33374 89
all 33375
imp 33376 89
imp 355 33377
imp 541 33378
all 33379
all 33380
imp 33381 89
all 33382
imp 33383 89
imp 33384 89
all 33385
imp 33386 89
imp 33368 33387
all 33388
imp 13172 3366
imp 33390 89
imp 33391 89
all 33392
imp 33393 89
imp 33394 89
all 33395
imp 33396 89
imp 409 33397
all 33398
imp 355 32772
imp 541 33400
all 33401
all 33402
imp 33403 89
all 33404
imp 33405 89
imp 33406 89
all 33407
imp 33408 89
imp 33399 33409
all 33410
all 33411
imp 15570 3366
imp 33413 89
imp 33414 89
all 33415
imp 33416 89
imp 33417 89
all 33418
imp 33419 89
imp 409 33420
all 33421
imp 32430 3397
imp 33423 89
imp 33424 89
all 33425
imp 33426 89
imp 355 33427
imp 541 33428
all 33429
all 33430
imp 33431 89
all 33432
imp 33433 89
imp 33434 89
all 33435
imp 33436 89
imp 33422 33437
all 33438
all 33439
all 33440
spec 3417 142 6058
spec 33441 127 33442
spec 33412 17 33443
spec 33389 5 33444
spec 33354 1 33445
imp 558 89
all 33447
imp 729 89
all 33449
imp 33450 89
= 865 348
imp 33452 89
all 33453
imp 33454 89
imp 33455 89
imp 337 33456
imp 33457 89
imp 33458 89
all 33459
imp 33460 89
all 33461
spec 365 394 6058
spec 33462 142 33463
spec 33451 1 33464
imp 17376 32537
imp 33466 89
imp 33467 89
all 33468
imp 33469 89
imp 33470 89
all 33471
imp 33472 89
imp 32564 89
all 33474
imp 32930 2391
imp 32931 1459
imp 33477 89
imp 33476 33478
imp 33479 89
imp 33480 89
all 33481
imp 33482 89
imp 32946 1174
imp 32947 1459
imp 33485 89
imp 33484 33486
imp 33487 89
imp 33488 89
all 33489
imp 33490 89
all 33491
spec 3431 1 6058
spec 3430 142 33493
spec 33492 127 33494
spec 33483 1 33495
imp 23161 3397
imp 33497 89
imp 33498 89
all 33499
imp 33500 89
imp 33501 89
all 33502
imp 33503 89
spec 33502 1 6058
imp 3998 33474
imp 33506 89
spec 33468 5 6058
mp 3998 6058 6058
mp 32564 33509 6058
intro 33510
mp 33507 33508 33511
intro 33512
mp 33470 33505 33513
intro 33514
mp 33504 6058 33515
intro 33516
gen 33517
mp 33475 33496 33518
intro 33519
dne 33520
mp 33473 6058 33521
intro 33522
gen 33523
mp 33448 33465 33524
intro 33525
dne 33526
intro 33527
gen 33528
mp 3376 33446 33529
gen 33530
gen 33531
gen 33532
gen 33533
gen 33534
mp 3437 33328 33535
intro 33536
imp 17396 1459
= 1 1
imp 23528 33539
imp 33540 89
imp 33538 33541
imp 33542 89
spec 3426 1 6058
dne 23791
intro 33545
mp 33538 6058 33546
intro 14166
mp 33540 33547 33548
intro 33549
mp 33543 33544 33550
intro 33551
mp 3428 6058 33552
intro 33553
= 5 5
imp 17396 33555
imp 23528 119
imp 33557 89
imp 33556 33558
imp 33559 89
spec 3426 5 6058
intro 24705
mp 33556 6058 33562
mp 33557 33563 33546
intro 33564
mp 33560 33561 33565
intro 33566
mp 3428 6058 33567
intro 33568
mp 23528 33554 33569
intro 33570
dne 33571
gen 33572
gen 33573
gen 33574
gen 33575
mp 3432 33537 33576
intro 33577
imp 24731 3374
all 33579
imp 3489 3403
all 33581
all 33582
imp 33583 89
all 33584
imp 33585 89
imp 33586 89
all 33587
imp 33588 89
imp 33580 33589
imp 3413 33590
all 33591
imp 3535 3543
imp 33593 89
imp 33594 89
all 33595
imp 33596 89
imp 33597 89
all 33598
imp 33599 89
imp 24753 33600
all 33601
imp 355 33333
imp 2762 33603
all 33604
all 33605
imp 33606 89
all 33607
imp 33608 89
imp 33609 89
all 33610
imp 33611 89
imp 33602 33612
ind 3413
= 0 348
imp 33615 89
all 33616
imp 33617 89
imp 33618 89
imp 337 33619
imp 33620 89
imp 33621 3371
imp 2762 33622
all 33623
all 33624
imp 33625 89
all 33626
imp 33627 89
spec 33610 0 6058
* 183 0
s 33630
= 7 33631
imp 33632 89
all 33633
imp 33634 89
* 1 33631
+ 33636 5
= 0 33637
imp 33638 89
all 33639
imp 33640 89
imp 33641 89
imp 33635 33642
imp 33643 89
imp 33644 33597
imp 2762 33645
all 33646
all 33647
spec 33626 0 6058
gen 23100
gen 33650
mp 33648 33649 33651
intro 33652
mp 33628 33629 33653
intro 33654
intro 33655
mp 33613 33614 33656
imp 317 33336
spec 33658 1 6058
spec 25247 6 25248
mp 409 33660 6058
mp 28382 33661 28396
mp 24731 33659 33662
intro 33663
gen 33664
mp 3376 6058 33665
imp 2816 33344
all 33667
all 33668
imp 33669 89
all 33670
imp 33671 89
imp 33672 89
all 33673
imp 33674 89
imp 23591 32955
imp 33676 31958
imp 33677 89
imp 33678 89
imp 32314 33679
imp 33680 89
imp 33681 89
all 33682
imp 33683 89
imp 355 33684
imp 3673 33685
all 33686
all 33687
imp 33688 89
all 33689
imp 33690 89
imp 33691 89
all 33692
imp 33693 89
= 7 2336
imp 33695 89
all 33696
imp 33697 89
+ 2341 5
= 865 33699
imp 33700 89
all 33701
imp 33702 89
imp 33703 89
imp 33698 33704
imp 33705 89
imp 33706 32537
imp 33707 89
imp 33708 89
all 33709
imp 33710 89
imp 33711 89
all 33712
= 695 313
imp 33714 89
all 33715
imp 33716 89
imp 3402 89
all 33718
imp 33719 89
imp 3493 33720
spec 33721 17 6058
spec 107 183 6058
mp 33717 33722 33723
imp 22241 23354
imp 33725 31979
imp 33726 89
imp 33727 89
imp 32388 33728
imp 33729 89
imp 33730 89
all 33731
imp 33732 89
imp 355 33733
imp 23207 33734
all 33735
all 33736
imp 33737 89
all 33738
imp 33739 89
imp 33740 89
all 33741
imp 33742 89
imp 558 355
imp 14832 33744
all 33745
all 33746
imp 33747 89
imp 31112 33748
imp 33749 89
imp 33750 89
all 33751
imp 33752 89
imp 33753 89
all 33754
imp 3210 730
all 33756
all 33757
imp 33758 89
imp 30042 33759
imp 33760 89
imp 33761 89
all 33762
imp 33763 89
imp 33764 89
all 33765
imp 33766 89
imp 2990 355
imp 713 33768
all 33769
all 33770
imp 33771 89
imp 709 33772
imp 33773 89
imp 33774 89
all 33775
imp 33776 89
imp 33777 89
all 33778
imp 33779 89
all 33780
= 887 722
imp 33782 89
all 33783
imp 33784 89
imp 33785 89
imp 719 33786
imp 33787 89
imp 33788 355
imp 713 33789
all 33790
all 33791
imp 33792 89
imp 709 33793
imp 33794 89
imp 33795 89
all 33796
imp 33797 89
imp 33798 89
all 33799
imp 33800 89
all 33801
all 33802
spec 745 17 6058
spec 33803 5 33804
spec 33781 127 33805
spec 33767 1 33806
imp 31998 32993
imp 33808 32002
imp 33809 89
imp 33810 89
imp 4895 33811
imp 33812 89
imp 33813 89
all 33814
imp 33815 89
imp 355 33816
imp 3261 33817
all 33818
all 33819
imp 33820 89
all 33821
imp 33822 89
imp 33823 89
all 33824
imp 33825 89
= 1 870
= 5 894
imp 33827 33828
imp 33827 89
imp 33830 119
imp 33831 89
imp 33829 33832
imp 33833 89
imp 33834 89
imp 5077 33835
imp 33836 89
imp 33837 89
all 33838
imp 33839 89
imp 355 33840
imp 23289 33841
all 33842
all 33843
imp 33844 89
all 33845
imp 33846 89
imp 33847 89
all 33848
imp 33849 89
imp 14774 33816
imp 3261 33851
all 33852
all 33853
imp 33854 89
all 33855
imp 33856 89
spec 33848 5 6058
spec 33855 1 6058
imp 23125 33811
imp 33860 89
imp 33861 89
all 33862
imp 33863 89
imp 3358 33864
imp 28831 33865
imp 2990 33840
imp 22749 33867
all 33868
spec 33869 5 6058
spec 33866 1 33870
mp 14832 33871 6058
imp 2990 31750
imp 22749 33873
all 33874
all 33875
imp 3516 558
imp 4830 33877
all 33878
all 33879
imp 654 3358
imp 28831 33881
imp 33880 33882
imp 2587 729
imp 3799 33884
all 33885
all 33886
imp 31750 2990
imp 22749 33888
imp 33887 33889
all 33890
imp 7265 2990
imp 541 33892
all 33893
all 33894
imp 558 3516
imp 1289 33896
imp 33895 33897
all 33898
all 33899
= 887 551
imp 33901 89
all 33902
imp 33903 89
imp 33904 89
imp 548 33905
imp 33906 89
imp 4845 33907
imp 541 33908
all 33909
all 33910
= 720 673
imp 33912 89
all 33913
imp 33914 89
imp 33915 89
imp 671 33916
imp 33917 89
imp 33918 2587
imp 1289 33919
imp 33911 33920
all 33921
all 33922
all 33923
imp 4910 558
imp 541 33925
all 33926
all 33927
imp 2045 7265
imp 1289 33929
imp 33928 33930
all 33931
all 33932
all 33933
all 33934
= 2069 2983
imp 33936 89
all 33937
imp 33938 89
imp 33939 89
imp 2981 33940
imp 33941 89
imp 33942 558
imp 541 33943
all 33944
all 33945
= 877 551
imp 33947 89
all 33948
imp 33949 89
imp 33950 89
imp 548 33951
imp 33952 89
imp 2045 33953
imp 1289 33954
imp 33946 33955
all 33956
all 33957
all 33958
all 33959
all 33960
spec 3003 542 6058
spec 33961 394 33962
spec 33935 127 33963
spec 33924 17 33964
spec 33900 549 33965
spec 33891 5 33966
spec 33883 1 33967
mp 33876 33968 6058
mp 14832 33969 6058
mp 355 33970 6058
mp 558 33872 33971
intro 33972
spec 23611 549 23612
spec 23618 549 23619
mp 23207 33975 6058
mp 32587 33974 33976
mp 32590 33977 6058
mp 14832 33973 33978
mp 33733 6058 33979
intro 33980
imp 31998 32986
imp 32000 1010
imp 33983 89
imp 33982 33984
imp 33985 89
imp 33986 89
imp 4910 33987
imp 33988 89
imp 33989 89
all 33990
imp 33991 89
subst 1174 5 549 6058 24705
= 7 30669
imp 33994 89
all 33995
imp 33996 89
+ 30674 5
= 2063 33998
imp 33999 89
all 34000
imp 34001 89
imp 34002 89
imp 33997 34003
imp 34004 89
imp 34005 33811
imp 34006 89
imp 34007 89
all 34008
imp 34009 89
= 864 1628
imp 34011 89
all 34012
imp 34013 89
+ 1633 394
= 142 34015
imp 34016 89
all 34017
imp 34018 89
imp 34019 89
imp 34014 34020
imp 34021 89
= 3230 12920
imp 34023 89
all 34024
imp 34025 89
+ 12925 542
= 394 34027
imp 34028 89
all 34029
imp 34030 89
imp 34031 89
imp 34026 34032
imp 34033 89
imp 12933 4776
imp 34034 34035
* 2184 394
s 34037
= 184 34038
imp 34039 89
all 34040
imp 34041 89
* 1 34038
+ 34043 17
= 542 34044
imp 34045 89
all 34046
imp 34047 89
imp 34048 89
imp 34042 34049
imp 34050 89
= 7 34038
imp 34052 89
all 34053
imp 34054 89
+ 34043 5
= 542 34056
imp 34057 89
all 34058
imp 34059 89
imp 34060 89
imp 34055 34061
imp 34062 89
imp 34063 119
imp 34051 34064
all 34065
imp 3535 119
imp 1656 34067
all 34068
all 34069
= 720 492
imp 34071 89
all 34072
imp 34073 89
imp 34074 89
imp 490 34075
imp 34076 89
= 720 647
imp 34078 89
all 34079
imp 34080 89
imp 34081 89
imp 646 34082
imp 34083 89
imp 34084 119
imp 34077 34085
all 34086
all 34087
all 34088
spec 660 127 6058
spec 34089 17 34090
spec 34070 549 34091
spec 34066 142 34092
spec 34036 1 34093
mp 34022 34094 6058
= 184 455
imp 34096 89
all 34097
imp 34098 89
* 1 455
+ 34100 17
= 394 34101
imp 34102 89
all 34103
imp 34104 89
imp 34105 89
imp 34099 34106
imp 34107 89
subst 34108 5 549 6058 6058
mp 12894 34095 34109
subst 34010 142 1 34110 6058
subst 33992 549 5 33993 34111
mp 33733 6058 34112
intro 34113
mp 32590 33981 34114
intro 34115
dne 34116
intro 34117
intro 34118
gen 34119
gen 34120
mp 33737 33859 34121
intro 34122
mp 33857 33858 34123
intro 34124
intro 34125
mp 33747 6058 6058
intro 34127
intro 34128
mp 33749 6058 34129
intro 34130
dne 34131
mp 33747 34126 34132
intro 34133
mp 31112 6058 6058
intro 34135
intro 34136
mp 33749 6058 34137
intro 34138
dne 34139
mp 31112 34134 34140
intro 34141
mp 33750 34142 6058
mp 33850 6058 34143
intro 34144
gen 34145
mp 33752 6058 34146
intro 34147
dne 34148
mp 33826 6058 34149
intro 34150
gen 34151
mp 33755 33807 34152
intro 34153
dne 34154
mp 33743 6058 34155
intro 34156
gen 34157
mp 33713 33724 34158
intro 34159
dne 34160
mp 33694 6058 34161
intro 34162
gen 34163
mp 3408 6058 34164
intro 34165
dne 34166
mp 33675 6058 34167
intro 34168
gen 34169
mp 3411 33666 34170
intro 34171
dne 34172
intro 34173
intro 34174
gen 34175
mp 33592 33657 34176
gen 34177
gen 34178
gen 34179
gen 34180
mp 3418 33578 34181
intro 34182
= 246 3315
imp 34184 89
all 34185
imp 34186 89
* 1558 394
= 246 34188
imp 34189 89
all 34190
imp 34191 89
* 34188 5
= 246 34193
imp 34194 89
all 34195
imp 34196 89
imp 259 34197
imp 34192 34198
spec 266 3321 6058
spec 34199 127 34200
* 1558 5
= 246 34202
imp 34203 89
all 34204
imp 34205 89
imp 259 34206
imp 27749 34207
spec 266 1558 6058
spec 34208 127 34209
spec 250 51 6058
mp 27749 34210 34211
imp 22749 3226
all 34213
all 34214
* 1502 5
s 34216
= 695 34217
imp 34218 89
all 34219
imp 34220 89
* 1 34217
+ 34222 127
= 17 34223
imp 34224 89
all 34225
imp 34226 89
imp 34227 89
imp 34221 34228
imp 34229 89
imp 34230 89
imp 34215 34231
imp 34232 89
imp 34233 89
imp 2758 34234
imp 34235 89
imp 34236 89
all 34237
imp 34238 89
imp 34239 89
all 34240
imp 34241 89
imp 34242 259
imp 30070 259
all 34244
spec 2944 1558 6058
mp 27749 34246 34211
spec 34245 142 34247
spec 34243 127 34248
mp 3257 34249 6058
mp 389 34212 34250
mp 34187 34201 34251
mp 389 34252 34250
mp 3320 6058 34253
* 24888 3263
* 3842 3263
= 34256 1
+ 24888 24888
+ 24888 34258
+ 24888 34259
+ 3316 3316
= 1 34261
= 34261 1
+ 34258 34258
+ 3842 3842
+ 34265 1
+ 3842 27830
= 34266 34267
+ 27928 5
+ 34269 1
+ 27928 8
= 34270 34271
all 34272
spec 23 24888 6058
spec 34273 24888 34274
spec 34268 34258 34275
+ 34258 3322
+ 34265 3316
= 34278 34266
= 3316 1
* 14241 127
* 14372 1
+ 1096 1096
= 34282 34283
* 505 1
+ 1218 59
= 34285 34286
all 34287
spec 80 127 6058
spec 34288 127 34289
spec 34284 127 34290
= 3316 24983
= 3315 1
* 27306 127
* 27306 142
= 34295 1
+ 1612 1612
+ 4012 4012
= 34298 1
+ 127 1612
+ 142 4012
= 34301 143
spec 56 127 6058
refl 34300
law 34304
subst 34302 1612 127 34303 34305
+ 1 4012
= 34298 34307
refl 34297
law 34309
subst 34308 1612 127 34303 34310
subst 34299 34300 14241 34306 34311
spec 27386 127 27387
subst 34296 34297 14241 34312 34313
= 3315 24983
refl 3321
law 34316
subst 34315 1558 27306 27322 34317
subst 34293 34294 14241 34314 34318
refl 3322
law 34320
subst 34292 3321 14241 34319 34321
subst 34280 34281 34258 34291 34322
refl 34277
law 34324
subst 34279 3322 34258 34323 34325
+ 1 3316
= 34261 34327
refl 3323
law 34329
subst 34328 3322 34258 34323 34330
subst 34263 34277 34264 34326 34331
subst 34263 34264 34260 34276 34332
subst 34262 3323 34260 34333 34330
* 24888 27343
* 3842 27343
= 34336 1
* 24888 51
* 24888 27342
+ 34338 34339
* 3842 27342
+ 29776 34341
= 34342 1
+ 24888 34339
+ 3842 34341
= 34345 27830
= 34341 1
* 24888 27306
+ 34338 34348
* 3842 27306
+ 29776 34350
= 34351 1
+ 24888 34348
+ 3842 34350
= 34354 27830
= 34350 1
+ 34338 34338
+ 29776 29776
= 34358 1
+ 24888 34338
+ 3842 29776
= 34361 27830
spec 53 24888 6058
refl 34360
law 34364
subst 34362 34338 24888 34363 34365
+ 1 29776
= 34358 34367
refl 34357
law 34369
subst 34368 34338 24888 34363 34370
subst 34359 34360 34258 34366 34371
* 3842 246
+ 29776 24952
= 34373 34374
* 27928 8
* 27928 5
* 27928 1
+ 34377 34378
= 34376 34379
all 34380
spec 74 24888 6058
spec 34381 51 34382
spec 34375 51 34383
subst 34356 34357 34258 34372 34384
refl 34353
law 34386
subst 34355 34348 34258 34385 34387
+ 1 34350
= 34351 34389
refl 34349
law 34391
subst 34390 34338 24888 34363 34392
subst 34352 34353 34259 34388 34393
spec 34375 27306 34383
subst 34347 34349 34259 34394 34395
refl 34344
law 34397
subst 34346 34339 34259 34396 34398
+ 1 34341
= 34342 34400
refl 34340
law 34402
subst 34401 34338 24888 34363 34403
subst 34343 34344 34260 34399 34404
spec 34375 27342 34383
subst 34337 34340 34260 34405 34406
= 34256 24952
= 3263 1
s 27342
= 1 27404
+ 27342 0
s 34412
= 34413 208
add0 27342
law 34415
refl 34413
law 34417
subst 34414 34412 27342 34416 34418
addS 27342 0
law 34420
subst 27405 34413 34410 34419 34421
refl 27404
law 34423
subst 34411 27404 34410 34422 34424
= 3263 208
refl 3263
law 34427
subst 34426 3262 27342 27440 34428
subst 34409 34410 27404 34425 34429
subst 34409 27404 27343 27418 34430
refl 34255
law 34432
subst 34408 3263 27343 34431 34433
subst 34257 34335 34260 34407 34434
subst 34257 34260 3323 34334 34435
* 3905 3263
s 34437
+ 34438 1
= 34439 3285
imp 34440 89
all 34441
imp 34442 89
+ 3290 34437
= 17 34444
imp 34445 89
all 34446
imp 34447 89
imp 34448 89
imp 34443 34449
imp 34450 89
imp 34451 89
imp 3282 34452
imp 34453 89
imp 34454 89
imp 2758 34455
imp 34456 89
imp 34457 89
all 34458
imp 34459 89
imp 34460 89
all 34461
imp 34462 89
imp 23289 3279
all 34464
all 34465
* 23845 5
s 34467
= 3230 34468
imp 34469 89
all 34470
imp 34471 89
* 1 34468
+ 34473 542
= 17 34474
imp 34475 89
all 34476
imp 34477 89
imp 34478 89
imp 34472 34479
imp 34480 89
imp 34481 89
imp 34466 34482
imp 34483 89
imp 34484 89
imp 2758 34485
imp 34486 89
imp 34487 89
all 34488
imp 34489 89
imp 34490 89
all 34491
imp 34492 89
= 695 34468
imp 34494 89
all 34495
imp 34496 89
+ 34473 127
= 17 34498
imp 34499 89
all 34500
imp 34501 89
imp 34502 89
imp 34497 34503
imp 34504 89
imp 34505 89
imp 34466 34506
imp 34507 89
imp 34508 89
imp 2758 34509
imp 34510 89
imp 34511 89
all 34512
imp 34513 89
imp 34514 89
all 34515
imp 34516 89
imp 34517 21473
imp 34493 34518
imp 30161 3279
all 34520
all 34521
= 592 30166
imp 34523 89
all 34524
imp 34525 89
+ 30171 142
= 17 34527
imp 34528 89
all 34529
imp 34530 89
imp 34531 89
imp 34526 34532
imp 34533 89
imp 34534 89
imp 34522 34535
imp 34536 89
imp 34537 89
imp 2758 34538
imp 34539 89
imp 34540 89
all 34541
imp 34542 89
imp 34543 89
all 34544
imp 34545 89
= 695 30166
imp 34547 89
all 34548
imp 34549 89
+ 30171 127
= 17 34551
imp 34552 89
all 34553
imp 34554 89
imp 34555 89
imp 34550 34556
imp 34557 89
imp 34558 89
imp 34522 34559
imp 34560 89
imp 34561 89
imp 2758 34562
imp 34563 89
imp 34564 89
all 34565
imp 34566 89
imp 34567 89
all 34568
imp 34569 89
imp 34570 119
imp 34546 34571
all 34572
imp 2867 3279
all 34574
all 34575
imp 34576 2958
imp 34577 89
imp 34578 89
imp 2758 34579
imp 34580 89
imp 34581 89
all 34582
imp 34583 89
imp 34584 89
all 34585
imp 34586 89
imp 34576 2902
imp 34588 89
imp 34589 89
imp 2758 34590
imp 34591 89
imp 34592 89
all 34593
imp 34594 89
imp 34595 89
all 34596
imp 34597 89
imp 34598 119
imp 34587 34599
all 34600
all 34601
spec 2974 3263 6058
spec 34602 591 34603
spec 34573 17 34604
spec 34519 34255 34605
mp 3310 34606 6058
imp 3210 3279
all 34608
all 34609
s 3905
+ 34611 1
= 34612 3232
imp 34613 89
all 34614
imp 34615 89
+ 3237 3905
= 17 34617
imp 34618 89
all 34619
imp 34620 89
imp 34621 89
imp 34616 34622
imp 34623 89
imp 34624 89
imp 34610 34625
imp 34626 89
imp 34627 89
imp 2758 34628
imp 34629 89
imp 34630 89
all 34631
imp 34632 89
imp 34633 89
all 34634
imp 34635 89
imp 22749 3279
all 34637
all 34638
imp 34639 34231
imp 34640 89
imp 34641 89
imp 2758 34642
imp 34643 89
imp 34644 89
all 34645
imp 34646 89
imp 34647 89
all 34648
imp 34649 89
* 127 3263
s 34651
+ 34652 1
= 34653 34468
imp 34654 89
all 34655
imp 34656 89
+ 34473 34651
= 17 34658
imp 34659 89
all 34660
imp 34661 89
imp 34662 89
imp 34657 34663
imp 34664 89
imp 34665 89
imp 34466 34666
imp 34667 89
imp 34668 89
imp 2758 34669
imp 34670 89
imp 34671 89
all 34672
imp 34673 89
imp 34674 89
all 34675
imp 34676 89
imp 34650 34677
imp 713 3279
all 34679
all 34680
imp 34681 2929
imp 34682 89
imp 34683 89
imp 2758 34684
imp 34685 89
imp 34686 89
all 34687
imp 34688 89
imp 34689 89
all 34690
imp 34691 89
imp 2816 3279
all 34693
all 34694
= 34653 2838
imp 34696 89
all 34697
imp 34698 89
+ 2843 34651
= 17 34700
imp 34701 89
all 34702
imp 34703 89
imp 34704 89
imp 34699 34705
imp 34706 89
imp 34707 89
imp 34695 34708
imp 34709 89
imp 34710 89
imp 2758 34711
imp 34712 89
imp 34713 89
all 34714
imp 34715 89
imp 34716 89
all 34717
imp 34718 89
imp 34692 34719
all 34720
spec 3034 3263 6058
spec 34721 142 34722
spec 34678 24888 34723
imp 22749 3051
all 34725
all 34726
s 14897
+ 34728 1
= 34729 34217
imp 34730 89
all 34731
imp 34732 89
+ 34222 14897
= 17 34734
imp 34735 89
all 34736
imp 34737 89
imp 34738 89
imp 34733 34739
imp 34740 89
imp 34741 89
imp 34727 34742
imp 34743 89
imp 34744 89
imp 2758 34745
imp 34746 89
imp 34747 89
all 34748
imp 34749 89
imp 34750 89
all 34751
imp 34752 89
= 1 3263
subst 34754 3263 27343 34431 34428
subst 27345 27343 3263 34755 27402
= 2183 34217
imp 34757 89
all 34758
imp 34759 89
+ 34222 549
= 17 34761
imp 34762 89
all 34763
imp 34764 89
imp 34765 89
imp 34760 34766
imp 34767 89
imp 34768 89
imp 34215 34769
imp 34770 89
imp 34771 89
imp 2758 34772
imp 34773 89
imp 34774 89
all 34775
imp 34776 89
imp 34777 89
all 34778
imp 34779 89
* 5 27285
s 34781
+ 34782 1
= 34783 2768
imp 34784 89
all 34785
imp 34786 89
+ 2773 34781
= 142 34788
imp 34789 89
all 34790
imp 34791 89
imp 34792 89
imp 34787 34793
imp 34794 89
imp 355 34795
imp 22749 34796
all 34797
all 34798
s 26806
+ 34800 1
= 34801 34217
imp 34802 89
all 34803
imp 34804 89
+ 34222 26806
= 17 34806
imp 34807 89
all 34808
imp 34809 89
imp 34810 89
imp 34805 34811
imp 34812 89
imp 34813 89
imp 34799 34814
imp 34815 89
imp 34816 89
imp 2758 34817
imp 34818 89
imp 34819 89
all 34820
imp 34821 89
imp 34822 89
all 34823
imp 34824 89
imp 34242 34825
imp 34780 34826
= 592 30196
imp 34828 89
all 34829
imp 34830 89
+ 30201 142
= 17 34832
imp 34833 89
all 34834
imp 34835 89
imp 34836 89
imp 34831 34837
imp 34838 89
imp 34839 89
imp 30194 34840
imp 34841 89
imp 34842 89
imp 2758 34843
imp 34844 89
imp 34845 89
all 34846
imp 34847 89
imp 34848 89
all 34849
imp 34850 89
= 695 30196
imp 34852 89
all 34853
imp 34854 89
+ 30201 127
= 17 34856
imp 34857 89
all 34858
imp 34859 89
imp 34860 89
imp 34855 34861
imp 34862 89
imp 34863 89
imp 30194 34864
imp 34865 89
imp 34866 89
imp 2758 34867
imp 34868 89
imp 34869 89
all 34870
imp 34871 89
imp 34872 89
all 34873
imp 34874 89
imp 4830 34796
all 34876
all 34877
= 3119 30196
imp 34879 89
all 34880
imp 34881 89
+ 30201 993
= 17 34883
imp 34884 89
all 34885
imp 34886 89
imp 34887 89
imp 34882 34888
imp 34889 89
imp 34890 89
imp 34878 34891
imp 34892 89
imp 34893 89
imp 2758 34894
imp 34895 89
imp 34896 89
all 34897
imp 34898 89
imp 34899 89
all 34900
imp 34901 89
imp 34875 34902
imp 34851 34903
all 34904
imp 2867 34796
all 34906
all 34907
imp 34908 3132
imp 34909 89
imp 34910 89
imp 2758 34911
imp 34912 89
imp 34913 89
all 34914
imp 34915 89
imp 34916 89
all 34917
imp 34918 89
imp 29965 34919
imp 30340 34920
all 34921
all 34922
* 1558 720
* 5 34924
s 34925
+ 34926 1
= 34927 2768
imp 34928 89
all 34929
imp 34930 89
+ 2773 34925
= 142 34932
imp 34933 89
all 34934
imp 34935 89
imp 34936 89
imp 34931 34937
imp 34938 89
imp 355 34939
imp 2867 34940
all 34941
all 34942
imp 34943 3132
imp 34944 89
imp 34945 89
imp 2758 34946
imp 34947 89
imp 34948 89
all 34949
imp 34950 89
imp 34951 89
all 34952
imp 34953 89
imp 2913 34954
imp 30340 34955
all 34956
all 34957
all 34958
spec 3149 1558 6058
spec 34959 1558 34960
spec 34923 142 34961
spec 34905 127 34962
spec 34827 127 34963
mp 3257 34964 6058
mp 3257 34965 6058
subst 34753 27285 3263 34756 34966
mp 34636 34724 34967
mp 34463 34607 34968
subst 21473 34255 3323 34436 34969
mp 3324 6058 34970
= 161 1
* 127 3321
* 142 3315
= 34974 1
= 1 3316
subst 34976 3322 34258 34323 34321
* 127 14241
* 142 143
+ 3842 1096
= 34979 34980
* 394 8
+ 1215 1218
= 34982 34983
all 34984
spec 74 127 6058
spec 34985 127 34986
spec 34981 127 34987
= 34974 1096
refl 34973
law 34990
subst 34989 3321 14241 34319 34991
subst 34975 34978 34258 34988 34992
subst 34975 34258 3322 34977 34993
= 161 1096
* 3315 3315
+ 34996 1
= 34997 127
imp 34998 89
all 34999
imp 35000 89
s 3315
* 35002 35002
= 695 35003
imp 35004 89
all 35005
imp 35006 89
imp 35007 89
imp 35001 35008
imp 35009 89
imp 27525 89
imp 27909 35011
imp 35012 89
imp 27480 1010
imp 35013 35014
= 3156 394
imp 35016 89
all 35017
imp 35018 89
= 864 3179
imp 35020 89
all 35021
imp 35022 89
imp 35023 89
imp 35019 35024
imp 35025 89
imp 27634 119
imp 35026 35027
all 35028
spec 3190 17 6058
spec 35029 5 35030
spec 35015 3321 35031
mp 3186 35032 6058
* 34188 34188
+ 35034 1
= 35035 5
imp 35036 89
all 35037
imp 35038 89
s 34188
* 35040 35040
= 7 35041
imp 35042 89
all 35043
imp 35044 89
imp 35045 89
imp 35039 35046
imp 35047 89
* 3321 3321
= 34996 1
subst 1147 17 34255 34969 24838
= 1 34256
subst 35052 34255 34260 34435 34433
* 14241 14241
* 14372 14372
= 35055 1
+ 34978 34978
* 142 14372
+ 35058 35058
= 35059 1
+ 34258 34978
+ 34265 35058
= 35062 34266
refl 35061
law 35064
subst 35063 34978 34258 34988 35065
+ 1 35058
= 35059 35067
refl 35057
law 35069
subst 35068 34978 34258 34988 35070
subst 35060 35061 34264 35066 35071
spec 34284 14241 34290
subst 35056 35057 34264 35072 35073
subst 35056 34264 34260 34276 35074
* 14241 3321
* 14372 3315
= 35077 34282
refl 35076
law 35079
subst 35078 3321 14241 34319 35080
* 1 3315
= 34996 35082
refl 35049
law 35084
subst 35083 3321 14241 34319 35085
subst 35050 35076 35054 35081 35086
subst 35050 35054 34260 35075 35087
subst 35050 34260 34255 35053 35088
subst 35050 34255 17 35051 35089
spec 3205 3321 6058
subst 35048 35049 17 35090 35091
mp 35010 35033 35092
refl 163
law 35094
subst 34995 5 3321 35093 35095
subst 34972 34973 3322 34994 35096
subst 123 163 3322 35097 6058
mp 3328 34971 35098
intro 35099
mp 3331 34254 35100
intro 35101
intro 35102
intro 35103
intro 35104
intro 35105
gen 35106
gen 35107
gen 35108
gen 35109
gen 35110
mp 3343 34183 35111
intro 35112
spec 107 764 6058
mp 3202 6058 35114
spec 3197 1 6058
mp 3197 35115 35116
intro 35117
gen 35118
mp 3206 35113 35119
intro 35120
s 764
+ 35122 14212
= 35123 22271
spec 3195 14212 6058
+ 3192 5135
= 35126 1
+ 1 764
+ 1 35128
+ 51 35129
= 1 3166
* 246 246
* 13436 13436
= 35133 1
+ 246 35128
spec 13498 1 13499
spec 13497 35128 35136
* 1 246
+ 18510 35138
* 51 13436
* 5 13436
+ 35140 35141
= 35142 1
+ 246 35138
+ 13436 35141
= 35145 13485
= 35141 1
+ 52 764
* 5 51
+ 35149 369
+ 1 369
= 35150 35151
spec 53 1 6058
refl 35148
law 35154
subst 35152 52 1 35153 35155
* 5 246
+ 35149 59
= 35157 35158
spec 74 1 6058
spec 73 51 35160
spec 35159 1 35161
subst 35147 35148 35128 35156 35162
refl 35144
law 35164
subst 35146 35138 35128 35163 35165
+ 1 35141
= 35142 35167
= 35140 1
+ 4251 1765
= 35170 1
+ 51 55
+ 51 1765
= 35173 246
refl 35172
law 35175
subst 35174 55 1 24795 35176
+ 1 1765
= 35170 35178
refl 18511
law 35180
subst 35179 4251 51 18505 35181
subst 35171 35172 246 35177 35182
spec 18512 1 18518
subst 35169 18511 246 35183 35184
refl 35139
law 35186
subst 35168 18510 246 35185 35187
subst 35143 35144 35135 35166 35188
spec 18436 1 18437
spec 18435 246 35190
subst 35134 35139 35135 35189 35191
subst 35134 35135 35130 35137 35192
* 246 208
* 13436 6
= 35195 18433
refl 35194
law 35197
subst 35196 208 246 13940 35198
* 1 6
= 3166 35200
refl 22271
law 35202
subst 35201 208 246 13940 35203
subst 28346 35194 35132 35199 35204
subst 28346 35132 35130 35193 35205
subst 35131 22271 35130 35206 35203
+ 51 764
+ 35208 14212
+ 51 369
+ 35210 5135
= 35211 1
+ 764 14212
+ 51 35213
+ 369 5135
+ 51 35215
= 35216 246
= 35215 1
+ 764 1
+ 1 35219
+ 369 5
+ 5 35221
= 35222 8
= 3161 35151
spec 15 764 6058
spec 35224 1 35225
refl 35220
law 35227
subst 35223 35219 35128 35226 35228
+ 369 8
+ 5 3161
= 35230 35231
+ 3155 8
+ 5 3156
= 35233 35234
all 35235
spec 34 764 6058
spec 35236 1 35237
spec 35232 1 35238
subst 35218 35220 35129 35229 35239
refl 35214
law 35241
subst 35217 35213 35129 35240 35242
+ 35210 1
+ 51 3161
= 35244 35245
spec 13498 764 13499
spec 35246 14212 35247
subst 35212 35214 35130 35243 35248
+ 1 5135
= 35126 35250
= 3192 1
+ 764 51
spec 35224 51 35225
+ 369 51
= 1 35255
= 35255 1
+ 764 0
s 35258
+ 369 0
s 35260
= 35261 208
add0 764
law 35263
refl 35259
law 35265
subst 35262 35258 764 35264 35266
addS 764 0
law 35268
subst 35257 35259 35122 35267 35269
refl 35253
law 35271
subst 35256 35253 35122 35270 35272
subst 35252 35253 35208 35254 35273
refl 35123
law 35275
subst 35251 35122 35208 35274 35276
subst 35127 35209 35130 35249 35277
subst 35127 35130 22271 35207 35278
mp 35124 35125 35279
intro 35280
gen 35281
mp 3198 35121 35282
intro 35283
imp 27909 27697
imp 35019 27732
all 35286
spec 3177 17 6058
spec 35287 5 35288
spec 35285 1 35289
mp 3160 6058 6058
intro 35291
intro 35292
mp 3185 6058 35293
intro 35294
dne 35295
mp 3160 35290 35296
mp 3173 35297 6058
mp 123 24639 35298
spec 35287 1 35288
spec 29715 5 35300
mp 3165 6058 6058
intro 35302
intro 35303
mp 3172 6058 35304
intro 35305
dne 35306
mp 3165 35301 35307
mp 3186 35308 6058
mp 219 35299 35309
intro 35310
intro 35311
gen 35312
gen 35313
gen 35314
mp 3191 35284 35315
intro 35316
spec 3152 5 14180
= 695 127
imp 35319 89
all 35320
imp 35321 89
spec 196 17 6058
= 28314 127
imp 35324 89
all 35325
imp 35326 89
= 592 3179
imp 35328 89
all 35329
imp 35330 89
imp 28333 4195
imp 35331 35332
spec 27619 22271 27620
spec 35333 17 35334
mp 3170 6058 6058
intro 35336
intro 35337
mp 3172 6058 35338
intro 35339
dne 35340
mp 3170 35335 35341
= 28314 3155
imp 35343 89
all 35344
imp 35345 89
= 28329 24888
imp 35347 89
all 35348
imp 35349 89
imp 27827 28333
imp 35350 35351
= 27517 17
imp 35353 89
all 35354
imp 35355 89
= 27517 5
imp 35357 89
all 35358
imp 35359 89
imp 123 35360
imp 35356 35361
all 35362
spec 140 22271 6058
spec 35363 369 35364
spec 35352 17 35365
= 28329 163
imp 35367 89
all 35368
imp 35369 89
imp 201 35370
imp 1289 35371
* 313 17
+ 35373 1
= 35374 1003
imp 35375 89
all 35376
imp 35377 89
imp 123 35378
imp 1764 35379
all 35380
+ 31936 1
= 35382 163
imp 35383 89
all 35384
imp 35385 89
imp 123 35386
imp 750 35387
all 35388
all 35389
spec 172 208 6058
spec 35390 5 35391
spec 35381 208 35392
spec 35372 5 35393
mp 409 35394 6058
mp 409 35395 6058
mp 35346 35366 35396
mp 3160 35397 6058
mp 35327 35342 35398
mp 35322 35323 35399
intro 35400
mp 4228 35318 35401
intro 35402
intro 35403
gen 35404
gen 35405
gen 35406
mp 3178 35317 35407
intro 35408
imp 219 89
spec 589 1 6058
spec 588 5 35411
mp 35410 35412 6058
mp 201 6058 35413
intro 35414
dne 35415
intro 35416
gen 35417
gen 35418
mp 3154 35409 35419
intro 35420
imp 3673 3083
all 35422
all 35423
= 592 3678
imp 35425 89
all 35426
imp 35427 89
+ 3683 142
= 17 35429
imp 35430 89
all 35431
imp 35432 89
imp 35433 89
imp 35428 35434
imp 35435 89
imp 35436 89
imp 35424 35437
imp 35438 89
imp 35439 89
imp 2758 35440
imp 35441 89
imp 35442 89
all 35443
imp 35444 89
imp 35445 89
all 35446
imp 35447 89
imp 3673 3114
all 35449
all 35450
= 3119 3678
imp 35452 89
all 35453
imp 35454 89
+ 3683 993
= 17 35456
imp 35457 89
all 35458
imp 35459 89
imp 35460 89
imp 35455 35461
imp 35462 89
imp 35463 89
imp 35451 35464
imp 35465 89
imp 35466 89
imp 2758 35467
imp 35468 89
imp 35469 89
all 35470
imp 35471 89
imp 35472 89
all 35473
imp 35474 89
imp 3703 35475
imp 35448 35476
all 35477
all 35478
imp 3147 35479
all 35480
imp 2762 2883
all 35482
all 35483
= 592 1766
imp 35485 89
all 35486
imp 35487 89
+ 1771 142
= 17 35489
imp 35490 89
all 35491
imp 35492 89
imp 35493 89
imp 35488 35494
imp 35495 89
imp 35496 89
imp 35484 35497
imp 35498 89
imp 35499 89
imp 2758 35500
imp 35501 89
imp 35502 89
all 35503
imp 35504 89
imp 35505 89
all 35506
imp 35507 89
imp 2762 2832
all 35509
all 35510
imp 35511 2798
imp 35512 89
imp 35513 89
imp 2758 35514
imp 35515 89
imp 35516 89
all 35517
imp 35518 89
imp 35519 89
all 35520
imp 35521 89
* 5 21315
s 35523
+ 35524 1
= 35525 2768
imp 35526 89
all 35527
imp 35528 89
+ 2773 35523
= 142 35530
imp 35531 89
all 35532
imp 35533 89
imp 35534 89
imp 35529 35535
imp 35536 89
imp 355 35537
imp 2762 35538
all 35539
all 35540
= 3119 1766
imp 35542 89
all 35543
imp 35544 89
+ 1771 993
= 17 35546
imp 35547 89
all 35548
imp 35549 89
imp 35550 89
imp 35545 35551
imp 35552 89
imp 35553 89
imp 35541 35554
imp 35555 89
imp 35556 89
imp 2758 35557
imp 35558 89
imp 35559 89
all 35560
imp 35561 89
imp 35562 89
all 35563
imp 35564 89
imp 35522 35565
imp 35508 35566
all 35567
all 35568
ind 3147
imp 2762 3114
all 35571
all 35572
imp 35573 2798
imp 35574 89
imp 35575 89
imp 2758 35576
imp 35577 89
imp 35578 89
all 35579
imp 35580 89
imp 35581 89
all 35582
imp 35583 89
= 64 51
imp 2762 3083
all 35586
all 35587
imp 35588 2798
imp 35589 89
imp 35590 89
imp 2758 35591
imp 35592 89
imp 35593 89
all 35594
imp 35595 89
imp 35596 89
all 35597
imp 35598 89
imp 35599 772
spec 2811 127 6058
spec 35600 5 35601
mp 35508 35602 6058
subst 1174 5 51 35603 24705
= 55 51
imp 35484 2798
imp 35606 89
imp 35607 89
imp 2758 35608
imp 35609 89
imp 35610 89
all 35611
imp 35612 89
imp 35613 89
all 35614
imp 35615 89
imp 35616 772
spec 2811 17 6058
spec 35617 1 35618
mp 35522 35619 6058
subst 1459 1 51 35620 14166
subst 35605 51 1 35621 18505
subst 35585 51 5 35604 35622
subst 24851 59 51 35623 24848
spec 3066 378 6058
subst 35584 51 59 35624 35625
intro 35626
intro 35627
gen 35628
gen 35629
mp 35569 35570 35630
imp 14832 30990
all 35632
all 35633
imp 35634 31113
imp 35635 89
imp 35636 89
imp 2758 35637
imp 35638 89
imp 35639 89
all 35640
imp 35641 89
imp 35642 89
all 35643
imp 35644 89
= 17 25859
imp 35646 89
imp 35645 35647
imp 35648 89
imp 35649 89
all 35650
imp 23207 30990
all 35652
all 35653
imp 35654 30961
imp 35655 89
imp 35656 89
imp 2758 35657
imp 35658 89
imp 35659 89
all 35660
imp 35661 89
imp 35662 89
all 35663
imp 35664 89
imp 3210 31060
all 35666
all 35667
imp 35668 30043
imp 35669 89
imp 35670 89
imp 2758 35671
imp 35672 89
imp 35673 89
all 35674
imp 35675 89
imp 35676 89
all 35677
imp 35678 89
= 5 14267
imp 35680 89
imp 35679 35681
imp 35682 89
imp 35683 89
all 35684
imp 35685 89
imp 35665 35686
imp 2816 31060
all 35688
all 35689
imp 35690 2852
imp 35691 89
imp 35692 89
imp 2758 35693
imp 35694 89
imp 35695 89
all 35696
imp 35697 89
imp 35698 89
all 35699
imp 35700 89
* 5 870
s 35702
+ 35703 1
= 35704 2768
imp 35705 89
all 35706
imp 35707 89
+ 2773 35702
= 142 35709
imp 35710 89
all 35711
imp 35712 89
imp 35713 89
imp 35708 35714
imp 35715 89
imp 355 35716
imp 2867 35717
all 35718
all 35719
imp 35720 2902
imp 35721 89
imp 35722 89
imp 2758 35723
imp 35724 89
imp 35725 89
all 35726
imp 35727 89
imp 35728 89
all 35729
imp 35730 89
= 5 14280
imp 35732 89
imp 35731 35733
imp 35734 89
imp 35735 89
all 35736
imp 35737 89
imp 35701 35738
all 35739
spec 2924 142 6058
spec 35740 17 35741
spec 35687 5 35742
mp 35448 35743 6058
* 887 865
* 5 35745
s 35746
+ 35747 1
= 35748 2768
imp 35749 89
all 35750
imp 35751 89
+ 2773 35746
= 142 35753
imp 35754 89
all 35755
imp 35756 89
imp 35757 89
imp 35752 35758
imp 35759 89
imp 355 35760
imp 23207 35761
all 35762
all 35763
s 2134
+ 35765 1
= 35766 1783
imp 35767 89
all 35768
imp 35769 89
+ 1788 2134
= 17 35771
imp 35772 89
all 35773
imp 35774 89
imp 35775 89
imp 35770 35776
imp 35777 89
imp 35778 89
imp 35764 35779
imp 35780 89
imp 35781 89
imp 2758 35782
imp 35783 89
imp 35784 89
all 35785
imp 35786 89
imp 35787 89
all 35788
imp 35789 89
imp 3210 30990
all 35791
all 35792
imp 35793 30043
imp 35794 89
imp 35795 89
imp 2758 35796
imp 35797 89
imp 35798 89
all 35799
imp 35800 89
imp 35801 89
all 35802
imp 35803 89
imp 35804 35647
imp 35805 89
imp 35806 89
all 35807
imp 22749 31060
all 35809
all 35810
imp 35811 34231
imp 35812 89
imp 35813 89
imp 2758 35814
imp 35815 89
imp 35816 89
all 35817
imp 35818 89
imp 35819 89
all 35820
imp 35821 89
imp 35822 35681
imp 35823 89
imp 35824 89
all 35825
imp 35826 89
imp 31041 35827
spec 35740 127 35741
spec 35828 5 35829
mp 30960 35830 6058
* 894 887
* 5 35832
s 35833
+ 35834 1
= 35835 2768
imp 35836 89
all 35837
imp 35838 89
+ 2773 35833
= 142 35840
imp 35841 89
all 35842
imp 35843 89
imp 35844 89
imp 35839 35845
imp 35846 89
imp 355 35847
imp 3261 35848
all 35849
all 35850
* 542 394
s 35852
+ 35853 1
= 35854 3285
imp 35855 89
all 35856
imp 35857 89
+ 3290 35852
= 17 35859
imp 35860 89
all 35861
imp 35862 89
imp 35863 89
imp 35858 35864
imp 35865 89
imp 35866 89
imp 35851 35867
imp 35868 89
imp 35869 89
imp 2758 35870
imp 35871 89
imp 35872 89
all 35873
imp 35874 89
imp 35875 89
all 35876
imp 35877 89
* 870 894
* 5 35879
s 35880
+ 35881 1
= 35882 2768
imp 35883 89
all 35884
imp 35885 89
+ 2773 35880
= 142 35887
imp 35888 89
all 35889
imp 35890 89
imp 35891 89
imp 35886 35892
imp 35893 89
imp 355 35894
imp 23289 35895
all 35896
all 35897
imp 35898 34506
imp 35899 89
imp 35900 89
imp 2758 35901
imp 35902 89
imp 35903 89
all 35904
imp 35905 89
imp 35906 89
all 35907
imp 35908 89
* 59 35852
* 69 21312
= 2914 35911
subst 3536 127 2763 6058 23797
= 26992 35911
subst 1147 17 25859 6058 24838
* 26943 2763
= 35916 1
* 5 25697
* 1 35918
= 1 35911
= 35911 1
* 64 25697
* 24905 1
* 5 70
= 35923 35924
spec 85 5 24978
spec 35925 25697 35926
* 64 35852
* 24905 21312
= 35929 35923
spec 14281 394 14282
refl 35928
law 35932
subst 35930 35852 25697 35931 35933
* 1 21312
= 35911 35935
refl 35910
law 35937
subst 35936 59 64 25095 35938
subst 35921 35928 35922 35934 35939
subst 35921 35922 35919 35927 35940
subst 35920 35910 35919 35941 35938
* 1 25697
* 5 35943
* 5 21028
* 17 35945
= 35946 1
* 59 25697
* 69 21028
* 1 21028
= 35949 35950
refl 35948
law 35952
subst 35951 59 64 25095 35953
= 1 35949
spec 25874 1 25875
spec 84 25697 35956
subst 35955 35948 35944 35957 35953
subst 35947 35948 35922 35954 35958
subst 35947 35922 35919 35927 35959
* 542 25859
* 5 35961
* 549 2763
* 17 35963
= 35964 70
= 35963 1
* 1 35852
* 5 21312
= 35968 59
refl 35967
law 35970
subst 35969 35852 25697 35931 35971
* 14267 394
spec 26841 394 26842
* 1379 394
* 14272 542
= 35976 14267
refl 35975
law 35978
subst 35977 1379 14267 14283 35979
= 1 35976
spec 26853 394 26854
subst 35981 35975 35961 35982 35979
subst 35966 35975 35973 35980 35983
subst 35966 35973 35967 35974 35984
subst 35966 35967 35943 35972 35985
refl 35962
law 35987
subst 35965 35961 35943 35986 35988
spec 26994 25859 26995
subst 35917 35962 35944 35989 35990
subst 35917 35944 35919 35960 35991
subst 35917 35919 35910 35942 35992
subst 35914 25859 17 35915 35993
subst 35912 2763 127 35913 35994
subst 25182 378 35910 35995 25184
imp 3210 35848
all 35997
all 35998
= 3119 3232
imp 36000 89
all 36001
imp 36002 89
+ 3237 993
= 17 36004
imp 36005 89
all 36006
imp 36007 89
imp 36008 89
imp 36003 36009
imp 36010 89
imp 36011 89
imp 35999 36012
imp 36013 89
imp 36014 89
imp 2758 36015
imp 36016 89
imp 36017 89
all 36018
imp 36019 89
imp 36020 89
all 36021
imp 36022 89
imp 22749 35895
all 36024
all 36025
imp 36026 34231
imp 36027 89
imp 36028 89
imp 2758 36029
imp 36030 89
imp 36031 89
all 36032
imp 36033 89
imp 36034 89
all 36035
imp 36036 89
* 127 35745
s 36038
+ 36039 1
= 36040 34468
imp 36041 89
all 36042
imp 36043 89
+ 34473 36038
= 17 36045
imp 36046 89
all 36047
imp 36048 89
imp 36049 89
imp 36044 36050
imp 36051 89
imp 36052 89
imp 35898 36053
imp 36054 89
imp 36055 89
imp 2758 36056
imp 36057 89
imp 36058 89
all 36059
imp 36060 89
imp 36061 89
all 36062
imp 36063 89
imp 36037 36064
* 877 870
* 5 36066
s 36067
+ 36068 1
= 36069 2768
imp 36070 89
all 36071
imp 36072 89
+ 2773 36067
= 142 36074
imp 36075 89
all 36076
imp 36077 89
imp 36078 89
imp 36073 36079
imp 36080 89
imp 355 36081
imp 713 36082
all 36083
all 36084
imp 36085 2929
imp 36086 89
imp 36087 89
imp 2758 36088
imp 36089 89
imp 36090 89
all 36091
imp 36092 89
imp 36093 89
all 36094
imp 36095 89
imp 2816 36082
all 36097
all 36098
* 127 35832
s 36100
+ 36101 1
= 36102 2838
imp 36103 89
all 36104
imp 36105 89
+ 2843 36100
= 17 36107
imp 36108 89
all 36109
imp 36110 89
imp 36111 89
imp 36106 36112
imp 36113 89
imp 36114 89
imp 36099 36115
imp 36116 89
imp 36117 89
imp 2758 36118
imp 36119 89
imp 36120 89
all 36121
imp 36122 89
imp 36123 89
all 36124
imp 36125 89
imp 36096 36126
all 36127
spec 3034 35852 6058
spec 36128 142 36129
spec 36065 59 36130
= 592 3232
imp 36132 89
all 36133
imp 36134 89
+ 3237 142
= 17 36136
imp 36137 89
all 36138
imp 36139 89
imp 36140 89
imp 36135 36141
imp 36142 89
imp 36143 89
imp 35668 36144
imp 36145 89
imp 36146 89
imp 2758 36147
imp 36148 89
imp 36149 89
all 36150
imp 36151 89
imp 36152 89
all 36153
imp 36154 89
imp 22749 35717
all 36156
all 36157
= 864 34217
imp 36159 89
all 36160
imp 36161 89
+ 34222 394
= 17 36163
imp 36164 89
all 36165
imp 36166 89
imp 36167 89
imp 36162 36168
imp 36169 89
imp 36170 89
imp 36158 36171
imp 36172 89
imp 36173 89
imp 2758 36174
imp 36175 89
imp 36176 89
all 36177
imp 36178 89
imp 36179 89
all 36180
imp 36181 89
s 25844
+ 36183 1
= 36184 34217
imp 36185 89
all 36186
imp 36187 89
+ 34222 25844
= 17 36189
imp 36190 89
all 36191
imp 36192 89
imp 36193 89
imp 36188 36194
imp 36195 89
imp 36196 89
imp 36026 36197
imp 36198 89
imp 36199 89
imp 2758 36200
imp 36201 89
imp 36202 89
all 36203
imp 36204 89
imp 36205 89
all 36206
imp 36207 89
imp 35822 36208
imp 36182 36209
* 5 877
s 36211
+ 36212 1
= 36213 2768
imp 36214 89
all 36215
imp 36216 89
+ 2773 36211
= 142 36218
imp 36219 89
all 36220
imp 36221 89
imp 36222 89
imp 36217 36223
imp 36224 89
imp 355 36225
imp 4830 36226
all 36227
all 36228
imp 36229 34840
imp 36230 89
imp 36231 89
imp 2758 36232
imp 36233 89
imp 36234 89
all 36235
imp 36236 89
imp 36237 89
all 36238
imp 36239 89
imp 4830 35717
all 36241
all 36242
imp 36243 34864
imp 36244 89
imp 36245 89
imp 2758 36246
imp 36247 89
imp 36248 89
all 36249
imp 36250 89
imp 36251 89
all 36252
imp 36253 89
imp 4830 36082
all 36255
all 36256
imp 36257 34891
imp 36258 89
imp 36259 89
imp 2758 36260
imp 36261 89
imp 36262 89
all 36263
imp 36264 89
imp 36265 89
all 36266
imp 36267 89
imp 36254 36268
imp 36240 36269
all 36270
spec 36271 5 6058
spec 36210 1 36272
mp 36155 36273 6058
mp 35804 36274 6058
mp 36023 36131 36275
subst 35909 35910 378 35996 36276
intro 36277
mp 35646 6058 6058
intro 36279
intro 36280
mp 35805 6058 36281
intro 36282
dne 36283
mp 35646 36278 36284
intro 36285
mp 35804 6058 6058
intro 36287
intro 36288
mp 35805 6058 36289
intro 36290
dne 36291
mp 35804 36286 36292
intro 36293
mp 35806 36294 6058
mp 35878 6058 36295
intro 36296
gen 36297
mp 35808 35831 36298
intro 36299
dne 36300
intro 36301
mp 35648 6058 36281
intro 36303
dne 36304
mp 35646 36302 36305
intro 36306
mp 35645 6058 6058
intro 36308
intro 36309
mp 35648 6058 36310
intro 36311
dne 36312
mp 35645 36307 36313
intro 36314
mp 35649 36315 6058
mp 35790 6058 36316
intro 36317
gen 36318
mp 35651 35744 36319
intro 36320
dne 36321
intro 36322
intro 36323
gen 36324
gen 36325
intro 36326
gen 36327
mp 35481 35631 36328
gen 36329
gen 36330
mp 3150 35421 36331
intro 36332
= 51 2751
imp 36334 89
all 36335
imp 36336 89
imp 36337 89
imp 2750 36338
imp 36339 89
= 51 348
imp 36341 89
all 36342
imp 36343 89
imp 36344 89
imp 337 36345
imp 36346 89
s 24971
+ 36348 1
= 36349 2768
imp 36350 89
all 36351
imp 36352 89
+ 2773 24971
= 51 36354
imp 36355 89
all 36356
imp 36357 89
imp 36358 89
imp 36353 36359
imp 36360 89
imp 36347 36361
imp 2762 36362
all 36363
all 36364
imp 36340 89
imp 36365 36366
imp 36367 89
imp 36368 89
imp 36340 36369
imp 36370 89
imp 36371 89
all 36372
imp 36373 89
spec 3064 51 6058
s 4251
= 1559 36376
imp 36377 89
all 36378
imp 36379 89
* 1 36376
+ 36381 51
= 51 36382
imp 36383 89
all 36384
imp 36385 89
imp 36386 89
imp 36380 36387
imp 36388 89
* 183 51
s 36390
= 7 36391
imp 36392 89
all 36393
imp 36394 89
* 1 36391
+ 36396 5
= 51 36397
imp 36398 89
all 36399
imp 36400 89
imp 36401 89
imp 36395 36402
imp 36403 89
s 3704
+ 36405 1
* 2766 51
s 36407
= 36406 36408
imp 36409 89
all 36410
imp 36411 89
* 1 36408
+ 36413 3704
= 51 36414
imp 36415 89
all 36416
imp 36417 89
imp 36418 89
imp 36412 36419
imp 36420 89
imp 36404 36421
imp 2762 36422
all 36423
all 36424
imp 36389 89
imp 36425 36426
imp 36427 89
imp 36428 89
imp 36389 36429
imp 36430 89
spec 36372 51 6058
= 27302 36376
spec 36378 0 6058
= 1 36376
= 36376 1
= 36376 208
refl 36376
law 36438
subst 36437 4251 51 18505 36439
subst 36436 1558 27306 27322 36440
subst 36435 36376 27306 36441 36439
subst 27305 27306 36376 36442 27333
mp 36433 36434 36443
intro 36444
mp 36380 6058 36445
* 0 36376
+ 36447 51
= 51 36448
spec 36384 0 6058
= 1 36448
= 36448 1
+ 0 51
spec 3 51 6058
= 36448 13921
= 36447 1
* 0 27306
spec 49 27306 6058
= 36447 48
refl 36447
law 36460
subst 36459 36376 27306 36441 36461
subst 36456 36457 0 36458 36462
refl 36448
law 36464
subst 36455 36447 0 36463 36465
subst 36452 36453 51 36454 36466
subst 36451 36448 51 36467 36465
mp 36449 36450 36468
intro 36469
mp 36386 36446 36470
intro 36471
mp 36389 6058 36472
mp 36425 6058 33651
mp 36389 36474 36472
intro 36475
mp 36428 36473 36476
intro 36477
mp 36431 36432 36478
intro 36479
mp 36374 36375 36480
intro 36481
gen 36482
mp 3067 36333 36483
intro 36484
s 25660
+ 36486 1
= 36487 1783
imp 36488 89
all 36489
imp 36490 89
+ 1788 25660
= 17 36492
imp 36493 89
all 36494
imp 36495 89
imp 36496 89
imp 36491 36497
imp 36498 89
imp 36499 89
imp 30948 36500
imp 36501 89
imp 36502 89
imp 2758 36503
imp 36504 89
imp 36505 89
all 36506
imp 36507 89
imp 36508 89
all 36509
imp 36510 89
imp 31750 355
imp 23207 36512
all 36513
all 36514
imp 36515 89
imp 36499 36516
imp 36517 89
imp 36518 89
all 36519
imp 36520 89
imp 36521 89
all 36522
imp 3261 33744
all 36524
all 36525
imp 36526 89
imp 31029 36527
imp 36528 89
imp 36529 89
all 36530
imp 36531 89
imp 36532 89
all 36533
imp 36534 89
imp 32355 355
imp 713 36536
all 36537
all 36538
imp 36539 89
imp 709 36540
imp 36541 89
imp 36542 89
all 36543
imp 36544 89
imp 36545 89
all 36546
imp 36547 89
all 36548
all 36549
spec 745 5 6058
spec 36550 1 36551
spec 743 313 36552
spec 36535 4503 36553
* 542 720
s 36555
+ 36556 1
= 36557 3285
imp 36558 89
all 36559
imp 36560 89
+ 3290 36555
= 17 36562
imp 36563 89
all 36564
imp 36565 89
imp 36566 89
imp 36561 36567
imp 36568 89
imp 36569 89
imp 30993 36570
imp 36571 89
imp 36572 89
imp 2758 36573
imp 36574 89
imp 36575 89
all 36576
imp 36577 89
imp 36578 89
all 36579
imp 36580 89
imp 23289 31060
all 36582
all 36583
* 549 865
s 36585
+ 36586 1
= 36587 34468
imp 36588 89
all 36589
imp 36590 89
+ 34473 36585
= 17 36592
imp 36593 89
all 36594
imp 36595 89
imp 36596 89
imp 36591 36597
imp 36598 89
imp 36599 89
imp 36584 36600
imp 36601 89
imp 36602 89
imp 2758 36603
imp 36604 89
imp 36605 89
all 36606
imp 36607 89
imp 36608 89
all 36609
imp 36610 89
= 127 2751
imp 36612 89
all 36613
imp 36614 89
imp 36615 89
imp 2750 36616
imp 36617 89
= 394 30982
imp 36619 89
all 36620
imp 36621 89
imp 36622 89
imp 30981 36623
imp 36624 89
imp 14774 36625
imp 3261 36626
all 36627
all 36628
= 127 36562
imp 36630 89
all 36631
imp 36632 89
imp 36633 89
imp 36561 36634
imp 36635 89
imp 36636 89
imp 36629 36637
imp 36638 89
imp 36639 89
imp 36618 36640
imp 36641 89
imp 36642 89
all 36643
imp 36644 89
spec 36609 5 6058
spec 36643 1 6058
= 1559 1613
imp 36648 89
all 36649
imp 36650 89
+ 1618 51
= 142 36652
imp 36653 89
all 36654
imp 36655 89
imp 36656 89
imp 36651 36657
imp 36658 89
= 246 1780
imp 36660 89
all 36661
imp 36662 89
= 246 1940
imp 36664 89
all 36665
imp 36666 89
imp 13006 31646
imp 36667 36668
spec 36514 0 6058
spec 36669 51 36670
spec 250 394 6058
mp 36663 36671 36672
mp 36659 36673 6058
mp 2758 6058 36674
* 2766 394
s 36676
= 3070 36677
imp 36678 89
all 36679
imp 36680 89
* 1 36677
+ 36682 3068
= 542 36683
imp 36684 89
all 36685
imp 36686 89
imp 36687 89
imp 36681 36688
imp 36689 89
= 28252 1502
imp 36691 89
all 36692
imp 36693 89
= 4263 1726
imp 36695 89
all 36696
imp 36697 89
imp 1671 1815
imp 36698 36699
imp 729 31750
imp 23289 36701
all 36702
spec 36703 6 6058
spec 36700 21179 36704
= 4263 6
imp 36706 89
all 36707
imp 36708 89
imp 3651 36709
spec 190 6 6058
spec 36710 549 36711
mp 14832 36712 6058
mp 36694 36705 36713
= 30977 1658
imp 36715 89
all 36716
imp 36717 89
+ 1663 30975
= 549 36719
imp 36720 89
all 36721
imp 36722 89
imp 36723 89
imp 36718 36724
imp 36725 89
imp 3535 36726
imp 28831 36727
* 2766 549
s 36729
= 31047 36730
imp 36731 89
all 36732
imp 36733 89
* 1 36730
+ 36735 31045
= 720 36736
imp 36737 89
all 36738
imp 36739 89
imp 36740 89
imp 36734 36741
imp 36742 89
imp 729 36743
imp 22749 36744
all 36745
spec 36746 5 6058
spec 36728 1 36747
mp 14832 36748 6058
all 36703
imp 30161 2991
all 36751
all 36752
imp 654 3535
imp 1800 36754
imp 36753 36755
imp 3516 729
imp 30249 36757
all 36758
all 36759
imp 31750 729
imp 23289 36761
imp 36760 36762
all 36763
imp 2587 2990
imp 541 36765
all 36766
all 36767
imp 558 2990
imp 1289 36769
imp 36768 36770
all 36771
all 36772
imp 7265 33907
imp 541 36774
all 36775
all 36776
imp 33918 3516
imp 1289 36778
imp 36777 36779
all 36780
all 36781
all 36782
imp 4845 558
imp 541 36784
all 36785
all 36786
imp 2045 2587
imp 1289 36788
imp 36787 36789
all 36790
all 36791
all 36792
all 36793
= 2063 2983
imp 36795 89
all 36796
imp 36797 89
imp 36798 89
imp 2981 36799
imp 36800 89
imp 36801 558
imp 541 36802
all 36803
all 36804
= 870 551
imp 36806 89
all 36807
imp 36808 89
imp 36809 89
imp 548 36810
imp 36811 89
imp 2045 36812
imp 1289 36813
imp 36805 36814
all 36815
all 36816
all 36817
all 36818
all 36819
spec 3003 394 6058
spec 36820 142 36821
spec 36794 127 36822
spec 36783 17 36823
spec 36773 1940 36824
spec 36764 5 36825
spec 36756 1 36826
mp 36750 36827 6058
mp 23207 36828 6058
mp 355 36829 6058
mp 31750 36749 36830
mp 36690 36714 36831
intro 36832
mp 14832 36833 33978
mp 3082 6058 36834
intro 36835
* 17 887
s 36837
+ 36838 1
* 28319 142
s 36840
= 36839 36841
imp 36842 89
all 36843
imp 36844 89
* 1 36841
+ 36846 36837
= 394 36847
imp 36848 89
all 36849
imp 36850 89
imp 36851 89
imp 36845 36852
imp 36853 89
* 23944 142
s 36855
= 30977 36856
imp 36857 89
all 36858
imp 36859 89
* 1 36856
+ 36861 30975
= 394 36862
imp 36863 89
all 36864
imp 36865 89
imp 36866 89
imp 36860 36867
imp 36868 89
= 2183 1628
imp 36870 89
all 36871
imp 36872 89
+ 1633 549
= 142 36874
imp 36875 89
all 36876
imp 36877 89
imp 36878 89
imp 36873 36879
imp 36880 89
= 14903 12920
imp 36882 89
all 36883
imp 36884 89
+ 12925 720
= 394 36886
imp 36887 89
all 36888
imp 36889 89
imp 36890 89
imp 36885 36891
imp 36892 89
imp 12933 21830
imp 36893 36894
spec 34066 542 34092
spec 36895 1 36896
= 2183 3713
imp 36898 89
all 36899
imp 36900 89
+ 3718 549
= 542 36902
imp 36903 89
all 36904
imp 36905 89
imp 36906 89
imp 36901 36907
imp 36908 89
= 7 29854
imp 36910 89
all 36911
imp 36912 89
+ 29859 5
= 549 36914
imp 36915 89
all 36916
imp 36917 89
imp 36918 89
imp 36913 36919
imp 36920 89
imp 36921 12933
imp 33048 36922
spec 36703 549 6058
spec 36923 542 36924
mp 33044 36925 33069
mp 36909 36926 6058
mp 36881 36897 36927
mp 12894 36928 34109
subst 36869 542 1 36929 6058
subst 36854 549 5 33993 36930
mp 3082 6058 36931
intro 36932
mp 32590 36836 36933
intro 36934
dne 36935
intro 36936
intro 36937
gen 36938
gen 36939
mp 30948 6058 36940
mp 36499 36941 6058
intro 36942
mp 36502 36675 36943
intro 36944
mp 36505 36647 36945
intro 36946
mp 36645 36646 36947
intro 36948
intro 36949
mp 36515 6058 6058
intro 36951
intro 36952
mp 36517 6058 36953
intro 36954
dne 36955
mp 36515 36950 36956
intro 36957
mp 36499 6058 6058
intro 36959
intro 36960
mp 36517 6058 36961
intro 36962
dne 36963
mp 36499 36958 36964
intro 36965
mp 36518 36966 6058
mp 36611 6058 36967
intro 36968
gen 36969
mp 36520 6058 36970
intro 36971
dne 36972
mp 36581 6058 36973
intro 36974
gen 36975
mp 36523 36554 36976
intro 36977
dne 36978
intro 36979
mp 709 6058 6058
intro 36981
intro 36982
mp 2930 6058 36983
intro 36984
dne 36985
mp 709 36980 36986
intro 36987
mp 2928 6058 6058
intro 36989
intro 36990
mp 2930 6058 36991
intro 36992
dne 36993
mp 2928 36988 36994
intro 36995
mp 2931 6058 6058
intro 36997
intro 36998
mp 2933 6058 36999
intro 37000
dne 37001
mp 2931 36996 37002
intro 37003
mp 2758 6058 6058
intro 37005
intro 37006
mp 2933 6058 37007
intro 37008
dne 37009
mp 2758 37004 37010
intro 37011
mp 2934 37012 6058
mp 36511 6058 37013
intro 37014
gen 37015
mp 2936 6058 37016
intro 37017
dne 37018
mp 30945 6058 37019
intro 37020
gen 37021
mp 2939 6058 37022
intro 37023
dne 37024
intro 37025
gen 37026
gen 37027
gen 37028
mp 3035 36485 37029
intro 37030
* 591 542
s 37032
= 184 37033
imp 37034 89
all 37035
imp 37036 89
* 1 37033
+ 37038 17
= 549 37039
imp 37040 89
all 37041
imp 37042 89
imp 37043 89
imp 37037 37044
imp 37045 89
= 7 37033
imp 37047 89
all 37048
imp 37049 89
+ 37038 5
= 549 37051
imp 37052 89
all 37053
imp 37054 89
imp 37055 89
imp 37050 37056
imp 37057 89
imp 37058 119
imp 37046 37059
= 184 4065
imp 37061 89
all 37062
imp 37063 89
+ 4070 17
= 720 37065
imp 37066 89
all 37067
imp 37068 89
imp 37069 89
imp 37064 37070
imp 37071 89
imp 13259 119
imp 37072 37073
all 37074
imp 14968 119
imp 1974 37076
all 37077
all 37078
= 887 492
imp 37080 89
all 37081
imp 37082 89
imp 37083 89
imp 490 37084
imp 37085 89
= 887 647
imp 37087 89
all 37088
imp 37089 89
imp 37090 89
imp 646 37091
imp 37092 89
imp 37093 119
imp 37086 37094
all 37095
all 37096
all 37097
spec 660 394 6058
spec 37098 142 37099
spec 37079 17 37100
spec 37075 1 37101
spec 37060 5 37102
= 592 394
imp 37104 89
all 37105
imp 37106 89
imp 17376 37058
imp 37107 37108
imp 713 36757
all 37110
spec 37111 17 6058
spec 37109 1 37112
mp 1764 37113 6058
mp 3358 37114 6058
mp 12953 37103 37115
mp 5228 37116 6058
subst 17376 1 5 37117 6058
mp 3998 6058 37118
intro 37119
gen 37120
mp 28745 28746 37121
intro 37122
dne 37123
intro 37124
intro 37125
intro 37126
gen 37127
gen 37128
gen 37129
gen 37130
gen 37131
gen 37132
gen 37133
mp 3004 37031 37134
intro 37135
imp 3676 35437
imp 37137 89
imp 37138 89
imp 2758 37139
imp 37140 89
imp 37141 89
all 37142
imp 37143 89
imp 37144 89
all 37145
imp 37146 89
imp 3703 119
imp 37147 37148
all 37149
all 37150
imp 2973 37151
all 37152
imp 35511 35497
imp 37154 89
imp 37155 89
imp 2758 37156
imp 37157 89
imp 37158 89
all 37159
imp 37160 89
imp 37161 89
all 37162
imp 37163 89
imp 35522 119
imp 37164 37165
all 37166
all 37167
ind 2973
spec 35617 5 35618
mp 37164 37170 6058
subst 1010 51 1 35621 37171
intro 37172
intro 37173
gen 37174
gen 37175
mp 37168 37169 37176
= 17 24983
imp 37178 89
imp 31124 37179
imp 37180 89
imp 37181 89
all 37182
= 5 25859
imp 37184 89
imp 35804 37185
imp 37186 89
imp 37187 89
all 37188
imp 37189 89
imp 30972 37190
imp 31168 2852
imp 37192 89
imp 37193 89
imp 2758 37194
imp 37195 89
imp 37196 89
all 37197
imp 37198 89
imp 37199 89
all 37200
imp 37201 89
imp 31085 35681
imp 37203 89
imp 37204 89
all 37205
imp 37206 89
imp 37202 37207
all 37208
spec 2924 127 6058
spec 37209 17 37210
spec 37191 5 37211
mp 37147 37212 6058
= 26817 1
subst 1147 17 25859 36284 24838
= 26817 14267
imp 35793 36144
imp 37217 89
imp 37218 89
imp 2758 37219
imp 37220 89
imp 37221 89
all 37222
imp 37223 89
imp 37224 89
all 37225
imp 37226 89
imp 35811 36171
imp 37228 89
imp 37229 89
imp 2758 37230
imp 37231 89
imp 37232 89
all 37233
imp 37234 89
imp 37235 89
all 37236
imp 37237 89
imp 35822 1010
imp 37238 37239
imp 36243 34840
imp 37241 89
imp 37242 89
imp 2758 37243
imp 37244 89
imp 37245 89
all 37246
imp 37247 89
imp 37248 89
all 37249
imp 37250 89
imp 36254 119
imp 37251 37252
all 37253
spec 37254 5 6058
spec 37240 1 37255
= 127 3036
imp 37257 89
imp 37227 37258
mp 37227 6058 6058
intro 37260
intro 37261
mp 37259 6058 37262
intro 37263
dne 37264
mp 37227 37256 37265
mp 35804 37266 36292
refl 3036
law 37268
subst 37216 5 1 37267 37269
subst 37214 25859 17 37215 37270
mp 37257 6058 6058
intro 37272
intro 37273
mp 37259 6058 37274
intro 37275
dne 37276
subst 21541 3036 17 37271 37277
mp 17396 6058 37278
intro 37279
gen 37280
mp 35808 35831 37281
intro 37282
dne 37283
mp 37 6058 37284
intro 37285
gen 37286
mp 37183 37213 37287
intro 37288
dne 37289
intro 37290
intro 37291
gen 37292
gen 37293
intro 37294
gen 37295
mp 37153 37177 37296
gen 37297
mp 2975 37136 37298
intro 37299
imp 2863 259
all 37301
imp 2942 37302
all 37303
imp 2809 259
all 37305
ind 2942
imp 35522 772
spec 2811 5 6058
spec 37308 1 37309
mp 2809 37310 6058
subst 1459 1 51 37311 14166
spec 107 51 6058
subst 259 51 1 37312 37313
intro 37314
gen 37315
mp 37306 37307 37316
= 5 24983
imp 37318 89
imp 31124 37319
imp 37320 89
imp 37321 89
all 37322
imp 37323 89
imp 3703 37324
imp 31272 2852
imp 37326 89
imp 37327 89
imp 2758 37328
imp 37329 89
imp 37330 89
all 37331
imp 37332 89
imp 37333 89
all 37334
imp 37335 89
imp 2867 30990
all 37337
all 37338
imp 37339 2902
imp 37340 89
imp 37341 89
imp 2758 37342
imp 37343 89
imp 37344 89
all 37345
imp 37346 89
imp 37347 89
all 37348
imp 37349 89
imp 37350 37185
imp 37351 89
imp 37352 89
all 37353
imp 37354 89
imp 37336 37355
all 37356
spec 2924 17 6058
spec 37357 5 37358
spec 37325 1 37359
mp 2863 37360 6058
mp 2915 6058 6058
intro 37362
intro 37363
mp 2917 6058 37364
intro 37365
dne 37366
subst 1174 5 2914 37367 24705
spec 266 1 6058
spec 265 127 37369
imp 31124 259
spec 37371 1 6058
mp 2913 6058 6058
intro 37373
intro 37374
mp 2917 6058 37375
intro 37376
dne 37377
mp 2913 37372 37378
mp 259 37370 37379
mp 389 37380 6058
subst 259 2914 5 37368 37381
mp 255 6058 37382
intro 37383
gen 37384
mp 2920 37361 37385
intro 37386
dne 37387
intro 37388
gen 37389
intro 37390
gen 37391
mp 37304 37317 37392
intro 37393
gen 37394
mp 2945 37300 37395
intro 37396
imp 37183 89
= 127 25859
imp 37399 89
imp 35804 37400
imp 37401 89
imp 37402 89
all 37403
imp 37404 89
s 27588
= 7 37406
imp 37407 89
all 37408
imp 37409 89
* 1 37406
+ 37411 5
= 127 37412
imp 37413 89
all 37414
imp 37415 89
imp 37416 89
imp 37410 37417
imp 37418 89
imp 37419 89
all 37420
spec 363 127 31654
= 142 14267
imp 37423 89
imp 35822 37424
imp 37425 89
imp 37426 89
all 37427
imp 37428 89
spec 37427 1 6058
= 142 2751
imp 37431 89
all 37432
imp 37433 89
imp 37434 89
imp 2750 37435
imp 37436 89
= 542 3075
imp 37438 89
all 37439
imp 37440 89
imp 37441 89
imp 3074 37442
imp 37443 89
imp 31798 37444
imp 14832 37445
all 37446
all 37447
= 184 31099
imp 37449 89
all 37450
imp 37451 89
+ 31104 17
= 142 37453
imp 37454 89
all 37455
imp 37456 89
imp 37457 89
imp 37452 37458
imp 37459 89
imp 37460 89
imp 37448 37461
imp 37462 89
imp 37463 89
imp 37437 37464
imp 37465 89
imp 37466 89
all 37467
imp 37468 89
spec 35802 17 6058
= 1559 5202
imp 37471 89
all 37472
imp 37473 89
+ 5207 51
= 127 37475
imp 37476 89
all 37477
imp 37478 89
imp 37479 89
imp 37474 37480
imp 37481 89
* 2766 142
s 37483
= 2870 37484
imp 37485 89
all 37486
imp 37487 89
* 1 37484
+ 37489 2868
= 394 37490
imp 37491 89
all 37492
imp 37493 89
imp 37494 89
imp 37488 37495
imp 37496 89
imp 2045 37497
imp 2867 37498
all 37499
all 37500
imp 37501 37420
imp 37502 89
imp 37503 89
imp 37482 37504
imp 37505 89
spec 37467 5 6058
mp 37482 6058 6058
= 3070 5230
imp 37509 89
all 37510
imp 37511 89
+ 5235 3068
= 542 37513
imp 37514 89
all 37515
imp 37516 89
imp 37517 89
imp 37512 37518
imp 37519 89
imp 12953 37520
imp 31880 37521
* 2766 542
s 37523
= 30977 37524
imp 37525 89
all 37526
imp 37527 89
* 1 37524
+ 37529 30975
= 549 37530
imp 37531 89
all 37532
imp 37533 89
imp 37534 89
imp 37528 37535
imp 37536 89
imp 558 37537
imp 3261 37538
all 37539
spec 37540 5 6058
spec 37522 1 37541
imp 14347 3651
imp 14828 37543
spec 23089 542 23090
spec 37544 1780 37545
mp 2867 37546 6058
mp 30462 37547 30471
mp 3673 37542 37548
mp 2045 37549 6058
intro 37550
intro 37551
gen 37552
gen 37553
mp 37501 6058 37554
mp 37419 37555 6058
intro 37556
mp 37503 37508 37557
intro 37558
mp 37506 37507 37559
intro 37560
mp 37469 37470 37561
intro 37562
mp 35804 6058 37563
* 904 17
s 37565
= 2765 37566
imp 37567 89
all 37568
imp 37569 89
* 1 37566
+ 37571 2763
= 127 37572
imp 37573 89
all 37574
imp 37575 89
imp 37576 89
imp 37570 37577
imp 37578 89
= 592 37566
imp 37580 89
all 37581
imp 37582 89
+ 37571 142
= 127 37584
imp 37585 89
all 37586
imp 37587 89
imp 37588 89
imp 37583 37589
imp 37590 89
* 1781 127
s 37592
= 864 37593
imp 37594 89
all 37595
imp 37596 89
* 1 37593
+ 37598 394
= 142 37599
imp 37600 89
all 37601
imp 37602 89
imp 37603 89
imp 37597 37604
imp 37605 89
= 7 37593
imp 37607 89
all 37608
imp 37609 89
+ 37598 5
= 142 37611
imp 37612 89
all 37613
imp 37614 89
imp 37615 89
imp 37610 37616
imp 37617 89
imp 37618 21541
imp 37606 37619
* 3283 142
s 37621
= 184 37622
imp 37623 89
all 37624
imp 37625 89
* 1 37622
+ 37627 17
= 394 37628
imp 37629 89
all 37630
imp 37631 89
imp 37632 89
imp 37626 37633
imp 37634 89
= 7 37622
imp 37636 89
all 37637
imp 37638 89
+ 37627 5
= 394 37640
imp 37641 89
all 37642
imp 37643 89
imp 37644 89
imp 37639 37645
imp 37646 89
imp 37647 119
imp 37635 37648
all 37649
imp 12953 119
imp 5228 37651
all 37652
all 37653
= 549 492
imp 37655 89
all 37656
imp 37657 89
imp 37658 89
imp 490 37659
imp 37660 89
imp 31817 119
imp 37661 37662
all 37663
all 37664
all 37665
spec 660 17 6058
spec 37666 5 37667
spec 37654 591 37668
spec 37650 127 37669
spec 37620 25859 37670
mp 37591 37671 6058
= 864 593
imp 37673 89
all 37674
imp 37675 89
* 1780 127
s 37677
= 7 37678
imp 37679 89
all 37680
imp 37681 89
* 1 37678
+ 37683 5
= 142 37684
imp 37685 89
all 37686
imp 37687 89
imp 37688 89
imp 37682 37689
imp 37690 89
= 2819 37593
imp 37692 89
all 37693
imp 37694 89
+ 37598 2817
= 142 37696
imp 37697 89
all 37698
imp 37699 89
imp 37700 89
imp 37695 37701
imp 37702 89
imp 37691 37703
imp 32630 37704
imp 3673 37498
all 37706
spec 37707 142 6058
spec 37705 1 37708
spec 107 591 6058
mp 37676 37709 37710
mp 37419 37711 6058
mp 37579 37672 37712
mp 37399 37564 37713
intro 37714
mp 37402 37430 37715
intro 37716
mp 37429 6058 37717
intro 37718
gen 37719
mp 37421 37422 37720
intro 37721
dne 37722
intro 37723
mp 2851 6058 6058
intro 37725
intro 37726
mp 2853 6058 37727
intro 37728
dne 37729
mp 2851 37724 37730
intro 37731
mp 2835 6058 6058
intro 37733
intro 37734
mp 2853 6058 37735
intro 37736
dne 37737
mp 2835 37732 37738
intro 37739
mp 2854 6058 6058
intro 37741
intro 37742
mp 2856 6058 37743
intro 37744
dne 37745
mp 2854 37740 37746
intro 37747
mp 2856 6058 37007
intro 37749
dne 37750
mp 2758 37748 37751
intro 37752
mp 2857 37753 6058
mp 37405 6058 37754
intro 37755
gen 37756
mp 2859 6058 37757
intro 37758
dne 37759
mp 37398 6058 37760
intro 37761
gen 37762
mp 2862 6058 37763
intro 37764
dne 37765
intro 37766
gen 37767
gen 37768
gen 37769
mp 2925 37397 37770
intro 37771
= 592 5202
imp 37773 89
all 37774
imp 37775 89
+ 5207 142
= 127 37777
imp 37778 89
all 37779
imp 37780 89
imp 37781 89
imp 37776 37782
imp 37783 89
imp 31646 21473
imp 37784 37785
= 184 1613
imp 37787 89
all 37788
imp 37789 89
+ 1618 17
= 142 37791
imp 37792 89
all 37793
imp 37794 89
imp 37795 89
imp 37790 37796
imp 37797 89
imp 31671 119
imp 37798 37799
all 37800
= 542 492
imp 37802 89
all 37803
imp 37804 89
imp 37805 89
imp 490 37806
imp 37807 89
imp 14794 119
imp 37808 37809
all 37810
all 37811
all 37812
spec 660 5 6058
spec 37813 1 37814
spec 658 0 37815
spec 37801 17 37816
spec 37786 51 37817
mp 2797 37818 6058
mp 2758 37819 6058
intro 37820
mp 2797 6058 6058
intro 37822
intro 37823
mp 2799 6058 37824
intro 37825
dne 37826
mp 2797 37821 37827
intro 37828
mp 2785 6058 6058
intro 37830
intro 37831
mp 2799 6058 37832
intro 37833
dne 37834
mp 2785 37829 37835
intro 37836
mp 2800 6058 6058
intro 37838
intro 37839
mp 2802 6058 37840
intro 37841
dne 37842
mp 2800 37837 37843
intro 37844
mp 2802 6058 37007
intro 37846
dne 37847
mp 2758 37845 37848
intro 37849
mp 2803 37850 6058
mp 3762 6058 37851
intro 37852
gen 37853
mp 2805 6058 37854
intro 37855
dne 37856
mp 4281 6058 37857
intro 37858
gen 37859
mp 2808 6058 37860
intro 37861
dne 37862
intro 37863
gen 37864
gen 37865
mp 2812 37772 37866
intro 37867
= 2439 2725
imp 37869 89
all 37870
imp 37871 89
= 2724 2438
imp 37873 89
all 37874
imp 37875 89
* 894 127
+ 37877 1
= 37878 6120
imp 37879 89
all 37880
imp 37881 89
= 37878 5
imp 37883 89
all 37884
imp 37885 89
imp 14234 37886
imp 37882 37887
* 870 142
+ 37889 1
= 37890 17
imp 37891 89
all 37892
imp 37893 89
= 37890 5
imp 37895 89
all 37896
imp 37897 89
imp 123 37898
imp 37894 37899
all 37900
spec 140 21357 6058
spec 37901 1377 37902
spec 37888 20730 37903
= 37878 14297
imp 37905 89
all 37906
imp 37907 89
imp 136 37908
imp 6119 37909
= 8789 21357
imp 37911 89
all 37912
imp 37913 89
imp 123 37914
imp 6154 37915
all 37916
= 8955 163
imp 37918 89
all 37919
imp 37920 89
imp 123 37921
imp 1557 37922
all 37923
all 37924
spec 172 865 6058
spec 37925 542 37926
spec 37917 5 37927
spec 37910 5 37928
* 2064 870
s 37930
= 3876 37931
imp 37932 89
all 37933
imp 37934 89
* 1 37931
+ 37936 894
= 877 37937
imp 37938 89
all 37939
imp 37940 89
imp 37941 89
imp 37935 37942
imp 37943 89
= 2688 5
imp 37945 89
all 37946
imp 37947 89
imp 37948 1723
imp 37949 89
imp 37950 1922
imp 37951 89
imp 37952 89
all 37953
imp 37954 89
imp 37955 1456
imp 37955 89
imp 37957 1459
imp 37958 89
imp 37956 37959
imp 37960 89
imp 6436 37961
imp 6421 37962
imp 16861 37963
all 37964
all 37965
all 37966
imp 37967 89
imp 37944 37968
imp 37969 89
imp 37970 89
imp 6391 37971
imp 37972 89
* 2064 865
s 37974
= 7 37975
imp 37976 89
all 37977
imp 37978 89
* 1 37975
+ 37980 5
= 887 37981
imp 37982 89
all 37983
imp 37984 89
imp 37985 89
imp 37979 37986
imp 37987 89
= 25 2377
imp 37989 89
all 37990
imp 37991 89
s 2682
* 37993 5
s 37994
= 695 37995
imp 37996 89
all 37997
imp 37998 89
* 1 37995
+ 38000 127
= 17 38001
imp 38002 89
all 38003
imp 38004 89
imp 38005 89
imp 37999 38006
imp 38007 89
= 695 5460
imp 38009 89
all 38010
imp 38011 89
= 8071 127
imp 38013 89
all 38014
imp 38015 89
imp 38016 1571
imp 38017 89
imp 38018 2092
imp 38018 89
imp 38020 1459
imp 38021 89
imp 38019 38022
imp 38023 89
imp 1815 38024
imp 499 38025
imp 38012 38026
all 38027
all 38028
all 38029
imp 38030 89
imp 38008 38031
imp 38032 89
imp 38033 89
imp 1779 38034
imp 38035 89
imp 38036 89
all 38037
imp 38038 89
imp 38039 89
all 38040
imp 38041 89
imp 7265 38042
imp 37992 38043
all 38044
all 38045
imp 38046 89
imp 37988 38047
imp 38048 89
imp 38049 7326
imp 37973 38050
* 2318 877
s 38052
= 7344 38053
imp 38054 89
all 38055
imp 38056 89
* 1 38053
+ 38058 870
= 2063 38059
imp 38060 89
all 38061
imp 38062 89
imp 38063 89
imp 38057 38064
imp 38065 89
= 6179 5
imp 38067 89
all 38068
imp 38069 89
imp 38070 1723
imp 38071 89
imp 38072 1922
imp 38073 89
imp 38074 89
all 38075
imp 38076 89
imp 38077 1456
imp 38077 89
imp 38079 1459
imp 38080 89
imp 38078 38081
imp 38082 89
imp 7386 38083
imp 7371 38084
imp 16898 38085
all 38086
all 38087
all 38088
imp 38089 89
imp 38066 38090
imp 38091 89
imp 38092 89
imp 7343 38093
imp 38094 89
* 2318 17
s 38096
= 7 38097
imp 38098 89
all 38099
imp 38100 89
* 1 38097
+ 38102 5
= 894 38103
imp 38104 89
all 38105
imp 38106 89
imp 38107 89
imp 38101 38108
imp 38109 89
= 25 2588
imp 38111 89
all 38112
imp 38113 89
s 4924
* 38115 5
s 38116
= 695 38117
imp 38118 89
all 38119
imp 38120 89
* 1 38117
+ 38122 127
= 17 38123
imp 38124 89
all 38125
imp 38126 89
imp 38127 89
imp 38121 38128
imp 38129 89
= 695 6299
imp 38131 89
all 38132
imp 38133 89
+ 5423 1
= 38135 127
imp 38136 89
all 38137
imp 38138 89
imp 38139 1571
imp 38140 89
imp 38141 2092
imp 38141 89
imp 38143 1459
imp 38144 89
imp 38142 38145
imp 38146 89
imp 1815 38147
imp 499 38148
imp 38134 38149
all 38150
all 38151
all 38152
imp 38153 89
imp 38130 38154
imp 38155 89
imp 38156 89
imp 1779 38157
imp 38158 89
imp 38159 89
all 38160
imp 38161 89
imp 38162 89
all 38163
imp 38164 89
imp 7416 38165
imp 38114 38166
all 38167
all 38168
imp 38169 89
imp 38110 38170
imp 38171 89
imp 38172 1994
imp 38095 38173
all 38174
* 15485 2063
s 38176
= 7489 38177
imp 38178 89
all 38179
imp 38180 89
* 1 38177
+ 38182 877
= 2069 38183
imp 38184 89
all 38185
imp 38186 89
imp 38187 89
imp 38181 38188
imp 38189 89
= 2613 5
imp 38191 89
all 38192
imp 38193 89
imp 38194 1723
imp 38195 89
imp 38196 1922
imp 38197 89
imp 38198 89
all 38199
imp 38200 89
imp 38201 1456
imp 38201 89
imp 38203 1459
imp 38204 89
imp 38202 38205
imp 38206 89
imp 7534 38207
imp 7519 38208
imp 16936 38209
all 38210
all 38211
all 38212
imp 38213 89
imp 38190 38214
imp 38215 89
imp 38216 89
imp 7488 38217
imp 38218 89
* 15485 17
s 38220
= 7 38221
imp 38222 89
all 38223
imp 38224 89
* 1 38221
+ 38226 5
= 127 38227
imp 38228 89
all 38229
imp 38230 89
imp 38231 89
imp 38225 38232
imp 38233 89
= 25 2523
imp 38235 89
all 38236
imp 38237 89
s 2607
* 38239 5
s 38240
= 695 38241
imp 38242 89
all 38243
imp 38244 89
* 1 38241
+ 38246 127
= 17 38247
imp 38248 89
all 38249
imp 38250 89
imp 38251 89
imp 38245 38252
imp 38253 89
= 695 5424
imp 38255 89
all 38256
imp 38257 89
+ 4940 1
= 38259 127
imp 38260 89
all 38261
imp 38262 89
imp 38263 1571
imp 38264 89
imp 38265 2092
imp 38265 89
imp 38267 1459
imp 38268 89
imp 38266 38269
imp 38270 89
imp 1815 38271
imp 499 38272
imp 38258 38273
all 38274
all 38275
all 38276
imp 38277 89
imp 38254 38278
imp 38279 89
imp 38280 89
imp 1779 38281
imp 38282 89
imp 38283 89
all 38284
imp 38285 89
imp 38286 89
all 38287
imp 38288 89
imp 2045 38289
imp 38238 38290
all 38291
all 38292
imp 38293 89
imp 38234 38294
imp 38295 89
imp 38296 7612
imp 38219 38297
all 38298
all 38299
* 2589 2069
s 38301
= 592 38302
imp 38303 89
all 38304
imp 38305 89
* 1 38302
+ 38307 142
= 2377 38308
imp 38309 89
all 38310
imp 38311 89
imp 38312 89
imp 38306 38313
imp 38314 89
= 8071 5
imp 38316 89
all 38317
imp 38318 89
imp 38319 1723
imp 38320 89
imp 38321 1922
imp 38322 89
imp 38323 89
all 38324
imp 38325 89
imp 38326 1456
imp 38326 89
imp 38328 1459
imp 38329 89
imp 38327 38330
imp 38331 89
imp 7661 38332
imp 5754 38333
imp 5695 38334
all 38335
all 38336
all 38337
imp 38338 89
imp 38315 38339
imp 38340 89
imp 38341 89
imp 7631 38342
imp 38343 89
* 2589 17
s 38345
= 7 38346
imp 38347 89
all 38348
imp 38349 89
* 1 38346
+ 38351 5
= 127 38352
imp 38353 89
all 38354
imp 38355 89
imp 38356 89
imp 38350 38357
imp 38358 89
= 25 2687
imp 38360 89
all 38361
imp 38362 89
* 5944 5
s 38364
= 695 38365
imp 38366 89
all 38367
imp 38368 89
* 1 38365
+ 38370 127
= 17 38371
imp 38372 89
all 38373
imp 38374 89
imp 38375 89
imp 38369 38376
imp 38377 89
= 695 5385
imp 38379 89
all 38380
imp 38381 89
+ 4042 1
= 38383 127
imp 38384 89
all 38385
imp 38386 89
imp 38387 1571
imp 38388 89
imp 38389 2092
imp 38389 89
imp 38391 1459
imp 38392 89
imp 38390 38393
imp 38394 89
imp 1815 38395
imp 499 38396
imp 38382 38397
all 38398
all 38399
all 38400
imp 38401 89
imp 38378 38402
imp 38403 89
imp 38404 89
imp 1779 38405
imp 38406 89
imp 38407 89
all 38408
imp 38409 89
imp 38410 89
all 38411
imp 38412 89
imp 2045 38413
imp 38363 38414
all 38415
all 38416
imp 38417 89
imp 38359 38418
imp 38419 89
imp 38420 665
imp 38344 38421
all 38422
all 38423
all 38424
* 2682 394
s 38426
= 592 38427
imp 38428 89
all 38429
imp 38430 89
* 1 38427
+ 38432 142
= 2588 38433
imp 38434 89
all 38435
imp 38436 89
imp 38437 89
imp 38431 38438
imp 38439 89
= 38135 5
imp 38441 89
all 38442
imp 38443 89
imp 38444 1723
imp 38445 89
imp 38446 1922
imp 38447 89
imp 38448 89
all 38449
imp 38450 89
imp 38451 1456
imp 38451 89
imp 38453 1459
imp 38454 89
imp 38452 38455
imp 38456 89
imp 7768 38457
imp 7761 38458
imp 10314 38459
all 38460
all 38461
all 38462
imp 38463 89
imp 38440 38464
imp 38465 89
imp 38466 89
imp 7747 38467
imp 38468 89
* 2682 17
s 38470
= 7 38471
imp 38472 89
all 38473
imp 38474 89
* 1 38471
+ 38476 5
= 127 38477
imp 38478 89
all 38479
imp 38480 89
imp 38481 89
imp 38475 38482
imp 38483 89
= 25 2606
imp 38485 89
all 38486
imp 38487 89
s 6299
* 38489 5
s 38490
= 695 38491
imp 38492 89
all 38493
imp 38494 89
* 1 38491
+ 38496 127
= 17 38497
imp 38498 89
all 38499
imp 38500 89
imp 38501 89
imp 38495 38502
imp 38503 89
= 695 5883
imp 38505 89
all 38506
imp 38507 89
+ 4047 1
= 38509 127
imp 38510 89
all 38511
imp 38512 89
imp 38513 1571
imp 38514 89
imp 38515 2092
imp 38515 89
imp 38517 1459
imp 38518 89
imp 38516 38519
imp 38520 89
imp 1815 38521
imp 499 38522
imp 38508 38523
all 38524
all 38525
all 38526
imp 38527 89
imp 38504 38528
imp 38529 89
imp 38530 89
imp 1779 38531
imp 38532 89
imp 38533 89
all 38534
imp 38535 89
imp 38536 89
all 38537
imp 38538 89
imp 2045 38539
imp 38488 38540
all 38541
all 38542
imp 38543 89
imp 38484 38544
imp 38545 89
imp 38546 665
imp 38469 38547
all 38548
all 38549
all 38550
all 38551
* 4924 394
s 38553
= 592 38554
imp 38555 89
all 38556
imp 38557 89
* 1 38554
+ 38559 142
= 542 38560
imp 38561 89
all 38562
imp 38563 89
imp 38564 89
imp 38558 38565
imp 38566 89
= 38259 5
imp 38568 89
all 38569
imp 38570 89
imp 38571 1723
imp 38572 89
imp 38573 1922
imp 38574 89
imp 38575 89
all 38576
imp 38577 89
imp 38578 1456
imp 38578 89
imp 38580 1459
imp 38581 89
imp 38579 38582
imp 38583 89
imp 1989 38584
imp 1974 38585
imp 10619 38586
all 38587
all 38588
all 38589
imp 38590 89
imp 38567 38591
imp 38592 89
imp 38593 89
imp 833 38594
imp 38595 89
* 4924 17
s 38597
= 7 38598
imp 38599 89
all 38600
imp 38601 89
* 1 38598
+ 38603 5
= 127 38604
imp 38605 89
all 38606
imp 38607 89
imp 38608 89
imp 38602 38609
imp 38610 89
= 25 2612
imp 38612 89
all 38613
imp 38614 89
= 695 8004
imp 38616 89
all 38617
imp 38618 89
+ 8009 127
= 17 38620
imp 38621 89
all 38622
imp 38623 89
imp 38624 89
imp 38619 38625
imp 38626 89
+ 4054 1
= 38628 127
imp 38629 89
all 38630
imp 38631 89
imp 38632 1571
imp 38633 89
imp 38634 2092
imp 38634 89
imp 38636 1459
imp 38637 89
imp 38635 38638
imp 38639 89
imp 1815 38640
imp 499 38641
imp 8021 38642
all 38643
all 38644
all 38645
imp 38646 89
imp 38627 38647
imp 38648 89
imp 38649 89
imp 1779 38650
imp 38651 89
imp 38652 89
all 38653
imp 38654 89
imp 38655 89
all 38656
imp 38657 89
imp 2045 38658
imp 38615 38659
all 38660
all 38661
imp 38662 89
imp 38611 38663
imp 38664 89
imp 38665 665
imp 38596 38666
all 38667
all 38668
all 38669
all 38670
all 38671
= 38383 5
imp 38673 89
all 38674
imp 38675 89
imp 38676 1723
imp 38677 89
imp 38678 1922
imp 38679 89
imp 38680 89
all 38681
imp 38682 89
imp 38683 1456
imp 38683 89
imp 38685 1459
imp 38686 89
imp 38684 38687
imp 38688 89
imp 1989 38689
imp 1974 38690
imp 1959 38691
all 38692
all 38693
all 38694
imp 38695 89
imp 1955 38696
imp 38697 89
imp 38698 89
imp 833 38699
imp 38700 89
+ 5286 1
= 38702 127
imp 38703 89
all 38704
imp 38705 89
imp 38706 1571
imp 38707 89
imp 38708 2092
imp 38708 89
imp 38710 1459
imp 38711 89
imp 38709 38712
imp 38713 89
imp 1815 38714
imp 499 38715
imp 2068 38716
all 38717
all 38718
all 38719
imp 38720 89
imp 2062 38721
imp 38722 89
imp 38723 89
imp 1779 38724
imp 38725 89
imp 38726 89
all 38727
imp 38728 89
imp 38729 89
all 38730
imp 38731 89
imp 2045 38732
imp 2038 38733
all 38734
all 38735
imp 38736 89
imp 2034 38737
imp 38738 89
imp 38739 665
imp 38701 38740
all 38741
all 38742
all 38743
all 38744
all 38745
all 38746
spec 2132 877 6058
spec 38747 870 38748
spec 38672 894 38749
spec 38552 887 38750
spec 38425 865 38751
spec 38300 720 38752
spec 38175 549 38753
spec 38051 542 38754
mp 2553 38755 6058
mp 2650 38756 6058
mp 6098 37929 38757
mp 14461 38758 14744
mp 37876 37904 38759
s 2318
* 38761 5
s 38762
= 8001 38763
imp 38764 89
all 38765
imp 38766 89
* 1 38763
+ 38768 865
= 17 38769
imp 38770 89
all 38771
imp 38772 89
imp 38773 89
imp 38767 38774
imp 38775 89
= 695 2682
imp 38777 89
all 38778
imp 38779 89
= 2688 127
imp 38781 89
all 38782
imp 38783 89
imp 38784 1571
imp 38785 89
= 1004 2687
imp 38787 89
imp 1002 38788
imp 38789 89
imp 38790 89
all 38791
imp 38792 89
imp 389 38793
imp 38794 89
imp 1575 38795
imp 38796 89
imp 38797 1588
imp 38798 89
imp 38799 89
all 38800
imp 38801 89
imp 38786 38802
imp 38786 89
imp 38804 1459
imp 38805 89
imp 38803 38806
imp 38807 89
imp 1815 38808
imp 499 38809
imp 38780 38810
all 38811
all 38812
all 38813
imp 38814 89
imp 38776 38815
imp 38816 89
imp 38817 89
imp 1779 38818
imp 38819 89
imp 38820 89
all 38821
imp 38822 89
imp 38823 89
all 38824
s 15485
* 38826 5
s 38827
= 695 38828
imp 38829 89
all 38830
imp 38831 89
* 1 38828
+ 38833 127
= 17 38834
imp 38835 89
all 38836
imp 38837 89
imp 38838 89
imp 38832 38839
imp 38840 89
= 695 4924
imp 38842 89
all 38843
imp 38844 89
= 6179 127
imp 38846 89
all 38847
imp 38848 89
imp 38849 1571
imp 38850 89
= 1004 2606
imp 38852 89
imp 1002 38853
imp 38854 89
imp 38855 89
all 38856
imp 38857 89
imp 389 38858
imp 38859 89
imp 1575 38860
imp 38861 89
imp 38862 1588
imp 38863 89
imp 38864 89
all 38865
imp 38866 89
imp 38851 38867
imp 38851 89
imp 38869 1459
imp 38870 89
imp 38868 38871
imp 38872 89
imp 1815 38873
imp 499 38874
imp 38845 38875
all 38876
all 38877
all 38878
imp 38879 89
imp 38841 38880
imp 38881 89
imp 38882 89
imp 1779 38883
imp 38884 89
imp 38885 89
all 38886
imp 38887 89
imp 38888 89
all 38889
imp 38890 89
imp 37988 38891
imp 22921 38892
spec 2646 870 6058
spec 38893 542 38894
mp 22917 38895 6058
mp 2568 38896 6058
intro 38897
mp 2647 6058 6058
intro 38899
intro 38900
mp 2649 6058 38901
intro 38902
dne 38903
mp 2647 38898 38904
intro 38905
mp 2568 6058 6058
intro 38907
intro 38908
mp 2649 6058 38909
intro 38910
dne 38911
mp 2568 38906 38912
intro 38913
mp 2650 38914 6058
intro 38915
mp 22917 38916 24543
= 6121 9102
imp 38918 89
all 38919
imp 38920 89
* 2069 127
= 8173 38922
imp 38923 89
all 38924
imp 38925 89
* 38761 549
s 38927
= 592 38928
imp 38929 89
all 38930
imp 38931 89
* 1 38928
+ 38933 142
= 720 38934
imp 38935 89
all 38936
imp 38937 89
imp 38938 89
imp 38932 38939
imp 38940 89
* 38761 394
s 38942
= 695 38943
imp 38944 89
all 38945
imp 38946 89
* 1 38943
+ 38948 127
= 542 38949
imp 38950 89
all 38951
imp 38952 89
imp 38953 89
imp 38947 38954
imp 38955 89
= 864 2607
imp 38957 89
all 38958
imp 38959 89
= 2613 394
imp 38961 89
all 38962
imp 38963 89
imp 38964 2398
imp 38965 89
imp 38966 2406
imp 38966 89
imp 38968 2411
imp 38969 89
imp 38967 38970
imp 38971 89
imp 934 38972
imp 919 38973
imp 903 38974
imp 886 38975
imp 38960 38976
all 38977
all 38978
all 38979
all 38980
all 38981
imp 38982 89
imp 38956 38983
imp 38984 89
imp 38985 89
imp 38941 38986
imp 38987 89
imp 38988 89
imp 833 38989
imp 38990 89
imp 38991 89
imp 8190 38992
imp 38993 89
* 38826 17
s 38995
= 2473 38996
imp 38997 89
all 38998
imp 38999 89
* 1 38996
+ 39001 887
= 127 39002
imp 39003 89
all 39004
imp 39005 89
imp 39006 89
imp 39000 39007
imp 39008 89
imp 5243 38873
imp 5228 39010
imp 38845 39011
all 39012
all 39013
all 39014
imp 39015 89
imp 39009 39016
imp 39017 89
imp 39018 89
imp 5215 39019
imp 39020 89
* 38826 720
s 39022
= 864 39023
imp 39024 89
all 39025
imp 39026 89
* 1 39023
+ 39028 394
= 865 39029
imp 39030 89
all 39031
imp 39032 89
imp 39033 89
imp 39027 39034
imp 39035 89
* 38826 542
s 39037
= 7 39038
imp 39039 89
all 39040
imp 39041 89
* 1 39038
+ 39043 5
= 549 39044
imp 39045 89
all 39046
imp 39047 89
imp 39048 89
imp 39042 39049
imp 39050 89
= 864 5460
imp 39052 89
all 39053
imp 39054 89
= 8071 394
imp 39056 89
all 39057
imp 39058 89
imp 39059 2398
imp 39060 89
imp 39061 2406
imp 39061 89
imp 39063 2411
imp 39064 89
imp 39062 39065
imp 39066 89
imp 8391 39067
imp 8376 39068
imp 8361 39069
imp 8346 39070
imp 39055 39071
all 39072
all 39073
all 39074
all 39075
all 39076
imp 39077 89
imp 39051 39078
imp 39079 89
imp 39080 89
imp 39036 39081
imp 39082 89
imp 39083 89
imp 1501 39084
imp 39085 89
imp 39086 89
imp 8297 39087
imp 39088 89
= 8427 18635
imp 39090 89
all 39091
imp 39092 89
imp 39089 39093
imp 39021 39094
* 2590 127
s 39096
= 3876 39097
imp 39098 89
all 39099
imp 39100 89
* 1 39097
+ 39102 894
= 142 39103
imp 39104 89
all 39105
imp 39106 89
imp 39107 89
imp 39101 39108
imp 39109 89
= 1004 2612
imp 39111 89
imp 1002 39112
imp 39113 89
imp 39114 89
all 39115
imp 39116 89
imp 389 39117
imp 39118 89
imp 1575 39119
imp 39120 89
imp 39121 1588
imp 39122 89
imp 39123 89
all 39124
imp 39125 89
imp 2619 39126
imp 39127 2623
imp 39128 89
imp 1671 39129
imp 1656 39130
imp 2611 39131
all 39132
all 39133
all 39134
imp 39135 89
imp 39110 39136
imp 39137 89
imp 39138 89
imp 1626 39139
imp 39140 89
* 2590 865
s 39142
= 184 39143
imp 39144 89
all 39145
imp 39146 89
* 1 39143
+ 39148 17
= 887 39149
imp 39150 89
all 39151
imp 39152 89
imp 39153 89
imp 39147 39154
imp 39155 89
* 2590 549
s 39157
= 7 39158
imp 39159 89
all 39160
imp 39161 89
* 1 39158
+ 39163 5
= 720 39164
imp 39165 89
all 39166
imp 39167 89
imp 39168 89
imp 39162 39169
imp 39170 89
= 864 6299
imp 39172 89
all 39173
imp 39174 89
= 38135 394
imp 39176 89
all 39177
imp 39178 89
imp 39179 2398
imp 39180 89
imp 39181 2406
imp 39181 89
imp 39183 2411
imp 39184 89
imp 39182 39185
imp 39186 89
imp 8549 39187
imp 8537 39188
imp 4673 39189
imp 3745 39190
imp 39175 39191
all 39192
all 39193
all 39194
all 39195
all 39196
imp 39197 89
imp 39171 39198
imp 39199 89
imp 39200 89
imp 39156 39201
imp 39202 89
imp 39203 89
imp 818 39204
imp 39205 89
imp 39206 89
imp 8491 39207
imp 39208 89
* 2588 5
= 8585 39210
imp 39211 89
all 39212
imp 39213 89
imp 39209 39214
imp 39141 39215
all 39216
* 37993 142
s 39218
= 7344 39219
imp 39220 89
all 39221
imp 39222 89
* 1 39219
+ 39224 870
= 394 39225
imp 39226 89
all 39227
imp 39228 89
imp 39229 89
imp 39223 39230
imp 39231 89
= 1004 5511
imp 39233 89
imp 1002 39234
imp 39235 89
imp 39236 89
all 39237
imp 39238 89
imp 389 39239
imp 39240 89
imp 1575 39241
imp 39242 89
imp 39243 1588
imp 39244 89
imp 39245 89
all 39246
imp 39247 89
imp 38018 39248
imp 39249 38022
imp 39250 89
imp 8622 39251
imp 3998 39252
imp 38012 39253
all 39254
all 39255
all 39256
imp 39257 89
imp 39232 39258
imp 39259 89
imp 39260 89
imp 4026 39261
imp 39262 89
* 37993 887
s 39264
= 184 39265
imp 39266 89
all 39267
imp 39268 89
* 1 39265
+ 39270 17
= 894 39271
imp 39272 89
all 39273
imp 39274 89
imp 39275 89
imp 39269 39276
imp 39277 89
* 37993 127
s 39279
= 7 39280
imp 39281 89
all 39282
imp 39283 89
* 1 39280
+ 39285 5
= 865 39286
imp 39287 89
all 39288
imp 39289 89
imp 39290 89
imp 39284 39291
imp 39292 89
= 864 5424
imp 39294 89
all 39295
imp 39296 89
= 38259 394
imp 39298 89
all 39299
imp 39300 89
imp 39301 2398
imp 39302 89
imp 39303 2406
imp 39303 89
imp 39305 2411
imp 39306 89
imp 39304 39307
imp 39308 89
imp 8753 39309
imp 8746 39310
imp 8731 39311
imp 8724 39312
imp 39297 39313
all 39314
all 39315
all 39316
all 39317
all 39318
imp 39319 89
imp 39293 39320
imp 39321 89
imp 39322 89
imp 39278 39323
imp 39324 89
imp 39325 89
imp 8675 39326
imp 39327 89
imp 39328 89
imp 8668 39329
imp 39330 89
* 2523 5
= 8789 39332
imp 39333 89
all 39334
imp 39335 89
imp 39331 39336
imp 39263 39337
all 39338
all 39339
* 38115 394
s 39341
= 7489 39342
imp 39343 89
all 39344
imp 39345 89
* 1 39342
+ 39347 877
= 542 39348
imp 39349 89
all 39350
imp 39351 89
imp 39352 89
imp 39346 39353
imp 39354 89
= 1004 5423
imp 39356 89
imp 1002 39357
imp 39358 89
imp 39359 89
all 39360
imp 39361 89
imp 389 39362
imp 39363 89
imp 1575 39364
imp 39365 89
imp 39366 1588
imp 39367 89
imp 39368 89
all 39369
imp 39370 89
imp 38141 39371
imp 39372 38145
imp 39373 89
imp 1989 39374
imp 1974 39375
imp 38134 39376
all 39377
all 39378
all 39379
imp 39380 89
imp 39355 39381
imp 39382 89
imp 39383 89
imp 833 39384
imp 39385 89
* 38115 894
s 39387
= 184 39388
imp 39389 89
all 39390
imp 39391 89
* 1 39388
+ 39393 17
= 870 39394
imp 39395 89
all 39396
imp 39397 89
imp 39398 89
imp 39392 39399
imp 39400 89
* 38115 127
s 39402
= 7 39403
imp 39404 89
all 39405
imp 39406 89
* 1 39403
+ 39408 5
= 142 39409
imp 39410 89
all 39411
imp 39412 89
imp 39413 89
imp 39407 39414
imp 39415 89
= 864 5385
imp 39417 89
all 39418
imp 39419 89
= 38383 394
imp 39421 89
all 39422
imp 39423 89
imp 39424 2398
imp 39425 89
imp 39426 2406
imp 39426 89
imp 39428 2411
imp 39429 89
imp 39427 39430
imp 39431 89
imp 2376 39432
imp 8919 39433
imp 2349 39434
imp 8904 39435
imp 39420 39436
all 39437
all 39438
all 39439
all 39440
all 39441
imp 39442 89
imp 39416 39443
imp 39444 89
imp 39445 89
imp 39401 39446
imp 39447 89
imp 39448 89
imp 1626 39449
imp 39450 89
imp 39451 89
imp 8855 39452
imp 39453 89
* 2687 5
= 8955 39455
imp 39456 89
all 39457
imp 39458 89
imp 39454 39459
imp 39386 39460
all 39461
all 39462
all 39463
* 38239 542
s 39465
= 8966 39466
imp 39467 89
all 39468
imp 39469 89
* 1 39466
+ 39471 2063
= 549 39472
imp 39473 89
all 39474
imp 39475 89
imp 39476 89
imp 39470 39477
imp 39478 89
= 1004 4940
imp 39480 89
imp 1002 39481
imp 39482 89
imp 39483 89
all 39484
imp 39485 89
imp 389 39486
imp 39487 89
imp 1575 39488
imp 39489 89
imp 39490 1588
imp 39491 89
imp 39492 89
all 39493
imp 39494 89
imp 38265 39495
imp 39496 38269
imp 39497 89
imp 1552 39498
imp 1536 39499
imp 38258 39500
all 39501
all 39502
all 39503
imp 39504 89
imp 39479 39505
imp 39506 89
imp 39507 89
imp 1501 39508
imp 39509 89
* 38239 394
s 39511
= 184 39512
imp 39513 89
all 39514
imp 39515 89
* 1 39512
+ 39517 17
= 877 39518
imp 39519 89
all 39520
imp 39521 89
imp 39522 89
imp 39516 39523
imp 39524 89
* 38239 127
s 39526
= 7 39527
imp 39528 89
all 39529
imp 39530 89
* 1 39527
+ 39532 5
= 142 39533
imp 39534 89
all 39535
imp 39536 89
imp 39537 89
imp 39531 39538
imp 39539 89
= 864 5883
imp 39541 89
all 39542
imp 39543 89
= 38509 394
imp 39545 89
all 39546
imp 39547 89
imp 39548 2398
imp 39549 89
imp 39550 2406
imp 39550 89
imp 39552 2411
imp 39553 89
imp 39551 39554
imp 39555 89
imp 2376 39556
imp 9067 39557
imp 2349 39558
imp 9060 39559
imp 39544 39560
all 39561
all 39562
all 39563
all 39564
all 39565
imp 39566 89
imp 39540 39567
imp 39568 89
imp 39569 89
imp 39525 39570
imp 39571 89
imp 39572 89
imp 1626 39573
imp 39574 89
imp 39575 89
imp 9019 39576
imp 39577 89
= 9103 28887
imp 39579 89
all 39580
imp 39581 89
imp 39578 39582
imp 39510 39583
all 39584
all 39585
all 39586
all 39587
* 5944 549
s 39589
= 9115 39590
imp 39591 89
all 39592
imp 39593 89
* 1 39590
+ 39595 2069
= 720 39596
imp 39597 89
all 39598
imp 39599 89
imp 39600 89
imp 39594 39601
imp 39602 89
= 1004 4042
imp 39604 89
imp 1002 39605
imp 39606 89
imp 39607 89
all 39608
imp 39609 89
imp 389 39610
imp 39611 89
imp 1575 39612
imp 39613 89
imp 39614 1588
imp 39615 89
imp 39616 89
all 39617
imp 39618 89
imp 38389 39619
imp 39620 38393
imp 39621 89
imp 9160 39622
imp 9145 39623
imp 38382 39624
all 39625
all 39626
all 39627
imp 39628 89
imp 39603 39629
imp 39630 89
imp 39631 89
imp 818 39632
imp 39633 89
= 38628 394
imp 39635 89
all 39636
imp 39637 89
imp 39638 2398
imp 39639 89
imp 39640 2406
imp 39640 89
imp 39642 2411
imp 39643 89
imp 39641 39644
imp 39645 89
imp 2376 39646
imp 2361 39647
imp 2349 39648
imp 2334 39649
imp 5979 39650
all 39651
all 39652
all 39653
all 39654
all 39655
imp 39656 89
imp 5974 39657
imp 39658 89
imp 39659 89
imp 5959 39660
imp 39661 89
imp 39662 89
imp 1626 39663
imp 39664 89
imp 39665 89
imp 2287 39666
imp 39667 89
= 9261 6090
imp 39669 89
all 39670
imp 39671 89
imp 39668 39672
imp 39634 39673
all 39674
all 39675
all 39676
all 39677
all 39678
* 38489 720
s 39680
= 2183 39681
imp 39682 89
all 39683
imp 39684 89
* 1 39681
+ 39686 549
= 865 39687
imp 39688 89
all 39689
imp 39690 89
imp 39691 89
imp 39685 39692
imp 39693 89
= 1004 4047
imp 39695 89
imp 1002 39696
imp 39697 89
imp 39698 89
all 39699
imp 39700 89
imp 389 39701
imp 39702 89
imp 1575 39703
imp 39704 89
imp 39705 1588
imp 39706 89
imp 39707 89
all 39708
imp 39709 89
imp 38515 39710
imp 39711 38519
imp 39712 89
imp 2234 39713
imp 2219 39714
imp 38508 39715
all 39716
all 39717
all 39718
imp 39719 89
imp 39694 39720
imp 39721 89
imp 39722 89
imp 2182 39723
imp 39724 89
* 38489 394
s 39726
= 184 39727
imp 39728 89
all 39729
imp 39730 89
* 1 39727
+ 39732 17
= 542 39733
imp 39734 89
all 39735
imp 39736 89
imp 39737 89
imp 39731 39738
imp 39739 89
* 38489 127
s 39741
= 7 39742
imp 39743 89
all 39744
imp 39745 89
* 1 39742
+ 39747 5
= 142 39748
imp 39749 89
all 39750
imp 39751 89
imp 39752 89
imp 39746 39753
imp 39754 89
= 864 5387
imp 39756 89
all 39757
imp 39758 89
= 38702 394
imp 39760 89
all 39761
imp 39762 89
imp 39763 2398
imp 39764 89
imp 39765 2406
imp 39765 89
imp 39767 2411
imp 39768 89
imp 39766 39769
imp 39770 89
imp 2376 39771
imp 2361 39772
imp 2349 39773
imp 2334 39774
imp 39759 39775
all 39776
all 39777
all 39778
all 39779
all 39780
imp 39781 89
imp 39755 39782
imp 39783 89
imp 39784 89
imp 39740 39785
imp 39786 89
imp 39787 89
imp 1626 39788
imp 39789 89
imp 39790 89
imp 2287 39791
imp 39792 89
= 2439 6122
imp 39794 89
all 39795
imp 39796 89
imp 39793 39797
imp 39725 39798
all 39799
all 39800
all 39801
all 39802
all 39803
all 39804
* 8002 720
s 39806
= 2183 39807
imp 39808 89
all 39809
imp 39810 89
* 1 39807
+ 39812 549
= 887 39813
imp 39814 89
all 39815
imp 39816 89
imp 39817 89
imp 39811 39818
imp 39819 89
imp 38634 8043
imp 39821 38638
imp 39822 89
imp 9436 39823
imp 9429 39824
imp 8021 39825
all 39826
all 39827
all 39828
imp 39829 89
imp 39820 39830
imp 39831 89
imp 39832 89
imp 9407 39833
imp 39834 89
= 184 8207
imp 39836 89
all 39837
imp 39838 89
+ 8212 17
= 542 39840
imp 39841 89
all 39842
imp 39843 89
imp 39844 89
imp 39839 39845
imp 39846 89
* 8002 127
s 39848
= 7 39849
imp 39850 89
all 39851
imp 39852 89
* 1 39849
+ 39854 5
= 142 39855
imp 39856 89
all 39857
imp 39858 89
imp 39859 89
imp 39853 39860
imp 39861 89
+ 5377 1
= 39863 394
imp 39864 89
all 39865
imp 39866 89
imp 39867 2398
imp 39868 89
imp 39869 2406
imp 39869 89
imp 39871 2411
imp 39872 89
imp 39870 39873
imp 39874 89
imp 2376 39875
imp 2361 39876
imp 2349 39877
imp 2334 39878
imp 8224 39879
all 39880
all 39881
all 39882
all 39883
all 39884
imp 39885 89
imp 39862 39886
imp 39887 89
imp 39888 89
imp 39847 39889
imp 39890 89
imp 39891 89
imp 1626 39892
imp 39893 89
imp 39894 89
imp 2287 39895
imp 39896 89
= 2439 6157
imp 39898 89
all 39899
imp 39900 89
imp 39897 39901
imp 39835 39902
all 39903
all 39904
all 39905
all 39906
all 39907
all 39908
all 39909
= 2183 8299
imp 39911 89
all 39912
imp 39913 89
+ 8304 549
= 865 39915
imp 39916 89
all 39917
imp 39918 89
imp 39919 89
imp 39914 39920
imp 39921 89
imp 38708 8117
imp 39923 38712
imp 39924 89
imp 2234 39925
imp 2219 39926
imp 8095 39927
all 39928
all 39929
all 39930
imp 39931 89
imp 39922 39932
imp 39933 89
imp 39934 89
imp 2182 39935
imp 39936 89
* 8076 394
s 39938
= 184 39939
imp 39940 89
all 39941
imp 39942 89
* 1 39939
+ 39944 17
= 542 39945
imp 39946 89
all 39947
imp 39948 89
imp 39949 89
imp 39943 39950
imp 39951 89
* 8076 127
s 39953
= 7 39954
imp 39955 89
all 39956
imp 39957 89
* 1 39954
+ 39959 5
= 142 39960
imp 39961 89
all 39962
imp 39963 89
imp 39964 89
imp 39958 39965
imp 39966 89
= 5580 394
imp 39968 89
all 39969
imp 39970 89
imp 39971 2398
imp 39972 89
imp 39973 2406
imp 39973 89
imp 39975 2411
imp 39976 89
imp 39974 39977
imp 39978 89
imp 2376 39979
imp 2361 39980
imp 2349 39981
imp 2334 39982
imp 8331 39983
all 39984
all 39985
all 39986
all 39987
all 39988
imp 39989 89
imp 39967 39990
imp 39991 89
imp 39992 89
imp 39952 39993
imp 39994 89
imp 39995 89
imp 1626 39996
imp 39997 89
imp 39998 89
imp 2287 39999
imp 40000 89
= 2439 6184
imp 40002 89
all 40003
imp 40004 89
imp 40001 40005
imp 39937 40006
all 40007
all 40008
all 40009
all 40010
all 40011
all 40012
all 40013
all 40014
= 39863 127
imp 40016 89
all 40017
imp 40018 89
imp 40019 1571
imp 40020 89
imp 40021 2257
imp 40021 89
imp 40023 1459
imp 40024 89
imp 40022 40025
imp 40026 89
imp 2234 40027
imp 2219 40028
imp 2204 40029
all 40030
all 40031
all 40032
imp 40033 89
imp 2200 40034
imp 40035 89
imp 40036 89
imp 2182 40037
imp 40038 89
imp 2322 5997
all 40040
all 40041
all 40042
all 40043
all 40044
imp 40045 89
imp 2317 40046
imp 40047 89
imp 40048 89
imp 2302 40049
imp 40050 89
imp 40051 89
imp 1626 40052
imp 40053 89
imp 40054 89
imp 2287 40055
imp 40056 89
imp 40057 2444
imp 40039 40058
all 40059
all 40060
all 40061
all 40062
all 40063
all 40064
all 40065
all 40066
all 40067
spec 2456 2069 6058
spec 40068 2063 40069
spec 40015 5 40070
spec 39910 1 40071
spec 39805 720 40072
spec 39679 549 40073
spec 39588 542 40074
spec 39464 394 40075
spec 39340 142 40076
spec 39217 127 40077
spec 39095 17 40078
mp 38820 40079 6058
mp 38994 40080 6058
mp 38926 6058 40081
intro 40082
gen 40083
mp 38822 6058 40084
intro 40085
dne 40086
mp 38921 6058 40087
intro 40088
gen 40089
mp 38825 38917 40090
intro 40091
dne 40092
mp 37872 38760 40093
intro 40094
intro 40095
intro 40096
gen 40097
gen 40098
gen 40099
gen 40100
gen 40101
gen 40102
gen 40103
gen 40104
gen 40105
gen 40106
gen 40107
gen 40108
gen 40109
gen 40110
mp 2746 37868 40111
intro 40112
= 2473 2184
imp 40114 89
all 40115
imp 40116 89
= 3876 2046
imp 40118 89
all 40119
imp 40120 89
* 2047 865
s 40122
= 14903 40123
imp 40124 89
all 40125
imp 40126 89
* 1 40123
+ 40128 720
= 887 40129
imp 40130 89
all 40131
imp 40132 89
imp 40133 89
imp 40127 40134
imp 40135 89
* 2047 542
s 40137
= 695 40138
imp 40139 89
all 40140
imp 40141 89
* 1 40138
+ 40143 127
= 549 40144
imp 40145 89
all 40146
imp 40147 89
imp 40148 89
imp 40142 40149
imp 40150 89
* 2047 142
s 40152
= 7 40153
imp 40154 89
all 40155
imp 40156 89
* 1 40153
+ 40158 5
= 394 40159
imp 40160 89
all 40161
imp 40162 89
imp 40163 89
imp 40157 40164
imp 40165 89
* 894 5
= 6121 40167
imp 40168 89
all 40169
imp 40170 89
imp 40166 40171
imp 40151 40172
imp 40136 40173
imp 40121 40174
= 7344 3877
imp 40176 89
all 40177
imp 40178 89
* 24147 887
s 40180
= 8001 40181
imp 40182 89
all 40183
imp 40184 89
* 1 40181
+ 40186 865
= 894 40187
imp 40188 89
all 40189
imp 40190 89
imp 40191 89
imp 40185 40192
imp 40193 89
* 24147 549
s 40195
= 184 40196
imp 40197 89
all 40198
imp 40199 89
* 1 40196
+ 40201 17
= 720 40202
imp 40203 89
all 40204
imp 40205 89
imp 40206 89
imp 40200 40207
imp 40208 89
* 24147 394
s 40210
= 7 40211
imp 40212 89
all 40213
imp 40214 89
* 1 40211
+ 40216 5
= 542 40217
imp 40218 89
all 40219
imp 40220 89
imp 40221 89
imp 40215 40222
imp 40223 89
* 870 5
= 6156 40225
imp 40226 89
all 40227
imp 40228 89
imp 40224 40229
imp 40209 40230
imp 40194 40231
imp 40179 40232
all 40233
= 7489 1672
imp 40235 89
all 40236
imp 40237 89
* 2651 894
s 40239
= 695 40240
imp 40241 89
all 40242
imp 40243 89
* 1 40240
+ 40245 127
= 870 40246
imp 40247 89
all 40248
imp 40249 89
imp 40250 89
imp 40244 40251
imp 40252 89
* 2651 720
s 40254
= 184 40255
imp 40256 89
all 40257
imp 40258 89
* 1 40255
+ 40260 17
= 865 40261
imp 40262 89
all 40263
imp 40264 89
imp 40265 89
imp 40259 40266
imp 40267 89
* 2651 542
s 40269
= 7 40270
imp 40271 89
all 40272
imp 40273 89
* 1 40270
+ 40275 5
= 549 40276
imp 40277 89
all 40278
imp 40279 89
imp 40280 89
imp 40274 40281
imp 40282 89
= 1025 2725
imp 40284 89
all 40285
imp 40286 89
imp 40283 40287
imp 40268 40288
imp 40253 40289
imp 40238 40290
all 40291
all 40292
= 143 2064
imp 40294 89
all 40295
imp 40296 89
* 591 870
s 40298
= 695 40299
imp 40300 89
all 40301
imp 40302 89
* 1 40299
+ 40304 127
= 877 40305
imp 40306 89
all 40307
imp 40308 89
imp 40309 89
imp 40303 40310
imp 40311 89
= 184 13214
imp 40313 89
all 40314
imp 40315 89
+ 13219 17
= 887 40317
imp 40318 89
all 40319
imp 40320 89
imp 40321 89
imp 40316 40322
imp 40323 89
= 7 835
imp 40325 89
all 40326
imp 40327 89
+ 840 5
= 720 40329
imp 40330 89
all 40331
imp 40332 89
imp 40333 89
imp 40328 40334
imp 40335 89
* 2063 5
= 1025 40337
imp 40338 89
all 40339
imp 40340 89
imp 40336 40341
imp 40324 40342
imp 40312 40343
imp 40297 40344
all 40345
all 40346
all 40347
= 592 2064
imp 40349 89
all 40350
imp 40351 89
* 2836 870
s 40353
= 695 40354
imp 40355 89
all 40356
imp 40357 89
* 1 40354
+ 40359 127
= 877 40360
imp 40361 89
all 40362
imp 40363 89
imp 40364 89
imp 40358 40365
imp 40366 89
* 2836 865
s 40368
= 184 40369
imp 40370 89
all 40371
imp 40372 89
* 1 40369
+ 40374 17
= 887 40375
imp 40376 89
all 40377
imp 40378 89
imp 40379 89
imp 40373 40380
imp 40381 89
* 2836 549
s 40383
= 7 40384
imp 40385 89
all 40386
imp 40387 89
* 1 40384
+ 40389 5
= 720 40390
imp 40391 89
all 40392
imp 40393 89
imp 40394 89
imp 40388 40395
imp 40396 89
imp 40397 40341
imp 40382 40398
imp 40367 40399
imp 40352 40400
all 40401
all 40402
all 40403
imp 40348 40404
all 40405
= 2 1672
imp 40407 89
all 40408
imp 40409 89
= 695 2459
imp 40411 89
all 40412
imp 40413 89
+ 2464 127
= 870 40415
imp 40416 89
all 40417
imp 40418 89
imp 40419 89
imp 40414 40420
imp 40421 89
= 184 2169
imp 40423 89
all 40424
imp 40425 89
+ 2174 17
= 865 40427
imp 40428 89
all 40429
imp 40430 89
imp 40431 89
imp 40426 40432
imp 40433 89
imp 13069 40287
imp 40434 40435
imp 40422 40436
imp 40410 40437
all 40438
all 40439
all 40440
ind 40348
= 69 20730
spec 27890 20730 27891
* 0 17
= 40445 1
* 870 0
* 877 0
= 40448 20743
= 7 805
imp 40450 89
all 40451
imp 40452 89
+ 810 5
= 720 40454
imp 40455 89
all 40456
imp 40457 89
imp 40458 89
imp 40453 40459
imp 40460 89
imp 40461 119
imp 12994 40462
imp 13131 119
imp 40434 40464
all 40465
imp 3388 119
imp 1536 40467
all 40468
all 40469
= 894 492
imp 40471 89
all 40472
imp 40473 89
imp 40474 89
imp 490 40475
imp 40476 89
= 894 647
imp 40478 89
all 40479
imp 40480 89
imp 40481 89
imp 646 40482
imp 40483 89
imp 40484 119
imp 40477 40485
all 40486
all 40487
all 40488
spec 660 542 6058
spec 40489 394 40490
spec 40470 0 40491
spec 40466 1 40492
spec 40463 0 40493
mp 13069 40494 6058
mp 1501 40495 6058
subst 1459 1 0 40496 14166
refl 40447
law 40498
subst 40449 0 1 40497 40499
= 1 40448
mul0 870
law 40502
subst 40501 40447 0 40503 40499
spec 49 5 6058
subst 40446 0 40447 40504 40505
subst 40446 40447 20730 40500 40506
= 378 25092
= 592 6378
imp 40509 89
all 40510
imp 40511 89
+ 6383 142
= 877 40513
imp 40514 89
all 40515
imp 40516 89
imp 40517 89
imp 40512 40518
imp 40519 89
= 7 6378
imp 40521 89
all 40522
imp 40523 89
+ 6383 5
= 877 40525
imp 40526 89
all 40527
imp 40528 89
imp 40529 89
imp 40524 40530
imp 40531 89
imp 40532 21473
imp 40520 40533
= 184 7330
imp 40535 89
all 40536
imp 40537 89
+ 7335 17
= 2063 40539
imp 40540 89
all 40541
imp 40542 89
imp 40543 89
imp 40538 40544
imp 40545 89
= 7 7330
imp 40547 89
all 40548
imp 40549 89
+ 7335 5
= 2063 40551
imp 40552 89
all 40553
imp 40554 89
imp 40555 89
imp 40550 40556
imp 40557 89
imp 40558 119
imp 40546 40559
all 40560
imp 5077 119
imp 2507 40562
all 40563
all 40564
= 2377 492
imp 40566 89
all 40567
imp 40568 89
imp 40569 89
imp 490 40570
imp 40571 89
= 2377 647
imp 40573 89
all 40574
imp 40575 89
imp 40576 89
imp 646 40577
imp 40578 89
imp 40579 119
imp 40572 40580
all 40581
all 40582
all 40583
spec 660 894 6058
spec 40584 887 40585
spec 40565 0 40586
spec 40561 17 40587
spec 40534 0 40588
mp 40422 40589 6058
mp 2472 40590 6058
subst 40508 17 0 40591 24915
subst 27889 1328 20730 40507 40592
mp 40443 40444 40593
intro 40594
intro 40595
intro 40596
intro 40597
gen 40598
gen 40599
gen 40600
mp 40441 40442 40601
= 7 8333
imp 40603 89
all 40604
imp 40605 89
+ 8338 5
= 2063 40607
imp 40608 89
all 40609
imp 40610 89
imp 40611 89
imp 40606 40612
imp 40613 89
imp 40614 89
all 40615
spec 23130 127 23143
= 14437 9260
imp 40618 89
all 40619
imp 40620 89
= 7 13314
imp 40622 89
all 40623
imp 40624 89
+ 13319 5
= 870 40626
imp 40627 89
all 40628
imp 40629 89
imp 40630 89
imp 40625 40631
imp 40632 89
imp 40633 89
all 40634
imp 4845 89
all 40636
imp 40637 89
= 2063 348
imp 40639 89
all 40640
imp 40641 89
imp 40642 89
imp 337 40643
imp 40644 89
imp 40645 89
all 40646
imp 40647 89
all 40648
spec 365 887 6058
spec 40649 865 40650
spec 40638 142 40651
* 2377 127
= 2135 40653
imp 40654 89
all 40655
imp 40656 89
+ 35852 1
* 2588 142
= 40658 40659
imp 40660 89
all 40661
imp 40662 89
= 2524 549
imp 40664 89
all 40665
imp 40666 89
= 1559 549
imp 40668 89
all 40669
imp 40670 89
imp 1564 3389
imp 18159 40672
all 40673
imp 40674 89
imp 40671 40675
imp 40676 89
imp 40677 89
imp 40667 40678
imp 40679 89
imp 40680 89
= 394 17
imp 32710 32672
imp 40683 89
+ 21312 1
= 40685 39332
imp 40686 89
all 40687
imp 40688 89
subst 3536 127 1 6058 23797
+ 14272 1
* 2523 17
= 40691 40692
imp 40693 89
all 40694
imp 40695 89
subst 2391 142 5 6058 30352
= 28629 40692
imp 40698 89
all 40699
imp 40700 89
subst 14539 394 17 6058 14541
* 1940 2069
s 40703
= 695 40704
imp 40705 89
all 40706
imp 40707 89
* 1 40704
+ 40709 127
= 2377 40710
imp 40711 89
all 40712
imp 40713 89
imp 40714 89
imp 40708 40715
imp 40716 89
= 12873 2589
imp 40718 89
all 40719
imp 40720 89
= 12878 2682
imp 40722 89
all 40723
imp 40724 89
* 1502 2377
s 40726
= 592 40727
imp 40728 89
all 40729
imp 40730 89
* 1 40727
+ 40732 142
= 2588 40733
imp 40734 89
all 40735
imp 40736 89
imp 40737 89
imp 40731 40738
imp 40739 89
= 695 30413
imp 40741 89
all 40742
imp 40743 89
+ 30418 127
= 2063 40745
imp 40746 89
all 40747
imp 40748 89
imp 40749 89
imp 40744 40750
imp 40751 89
= 7 30552
imp 40753 89
all 40754
imp 40755 89
+ 30557 5
= 870 40757
imp 40758 89
all 40759
imp 40760 89
imp 40761 89
imp 40756 40762
imp 40763 89
= 14437 39332
imp 40765 89
all 40766
imp 40767 89
imp 40764 40768
imp 40752 40769
imp 40740 40770
imp 40725 40771
= 12899 4924
imp 40773 89
all 40774
imp 40775 89
* 1726 2588
s 40777
= 864 40778
imp 40779 89
all 40780
imp 40781 89
* 1 40778
+ 40783 394
= 2523 40784
imp 40785 89
all 40786
imp 40787 89
imp 40788 89
imp 40782 40789
imp 40790 89
= 27866 39455
imp 40792 89
all 40793
imp 40794 89
imp 33060 40795
imp 30448 40796
imp 40791 40797
imp 40776 40798
all 40799
= 1708 2607
imp 40801 89
all 40802
imp 40803 89
* 2184 2523
s 40805
= 695 40806
imp 40807 89
all 40808
imp 40809 89
* 1 40806
+ 40811 127
= 2687 40812
imp 40813 89
all 40814
imp 40815 89
imp 40816 89
imp 40810 40817
imp 40818 89
= 1025 28887
imp 40820 89
all 40821
imp 40822 89
imp 34005 40823
imp 30697 40824
imp 40819 40825
imp 40804 40826
all 40827
all 40828
spec 40829 17 6058
spec 40800 5 40830
spec 40772 1 40831
= 2183 2589
imp 40833 89
all 40834
imp 40835 89
spec 30468 15485 30469
mp 30462 40837 30471
mp 40836 40838 6058
mp 40721 40832 40839
mp 40717 40840 6058
mp 13365 40841 6058
mp 30128 40842 6058
subst 40701 17 394 40702 40843
subst 40696 5 142 40697 40844
subst 40689 1 127 40690 40845
intro 40846
mp 21473 6058 6058
intro 40848
intro 40849
mp 40683 6058 40850
intro 40851
dne 40852
mp 21473 40847 40853
intro 40854
mp 32710 6058 6058
intro 40856
intro 40857
mp 40683 6058 40858
intro 40859
dne 40860
mp 32710 40855 40861
intro 40862
= 142 1377
+ 5 1379
= 127 40865
imp 40866 89
imp 40864 40867
imp 40868 89
imp 40680 40869
imp 40681 40684
imp 40871 89
imp 40870 40872
* 3283 887
s 40874
= 592 40875
imp 40876 89
all 40877
imp 40878 89
* 1 40875
+ 40880 142
= 894 40881
imp 40882 89
all 40883
imp 40884 89
imp 40885 89
imp 40879 40886
imp 40887 89
= 864 13777
imp 40889 89
all 40890
imp 40891 89
+ 13782 394
= 877 40893
imp 40894 89
all 40895
imp 40896 89
imp 40897 89
imp 40892 40898
imp 40899 89
= 14903 2682
imp 40901 89
all 40902
imp 40903 89
= 3230 30567
imp 40905 89
all 40906
imp 40907 89
+ 30572 542
= 2063 40909
imp 40910 89
all 40911
imp 40912 89
imp 40913 89
imp 40908 40914
imp 40915 89
* 23845 894
s 40917
= 7 40918
imp 40919 89
all 40920
imp 40921 89
* 1 40918
+ 40923 5
= 870 40924
imp 40925 89
all 40926
imp 40927 89
imp 40928 89
imp 40922 40929
imp 40930 89
= 2688 720
imp 40932 89
all 40933
imp 40934 89
= 1559 720
imp 40936 89
all 40937
imp 40938 89
= 59 865
imp 40940 89
all 40941
imp 40942 89
imp 1564 32824
imp 40943 40944
all 40945
imp 40946 89
imp 40939 40947
imp 40948 89
imp 40949 89
imp 40935 40950
imp 40951 89
= 394 2438
= 1 26718
imp 40954 89
imp 40953 40955
imp 40956 89
imp 40952 40957
imp 40952 89
imp 40682 4210
imp 40960 89
imp 40959 40961
imp 40962 89
imp 40958 40963
imp 40964 89
imp 40931 40965
imp 40916 40966
imp 30565 40967
imp 40752 40968
imp 40904 40969
= 8001 4924
imp 40971 89
all 40972
imp 40973 89
= 592 30435
imp 40975 89
all 40976
imp 40977 89
+ 30440 142
= 2069 40979
imp 40980 89
all 40981
imp 40982 89
imp 40983 89
imp 40978 40984
imp 40985 89
= 184 30632
imp 40987 89
all 40988
imp 40989 89
+ 30637 17
= 2069 40991
imp 40992 89
all 40993
imp 40994 89
imp 40995 89
imp 40990 40996
imp 40997 89
* 23944 870
s 40999
= 7 41000
imp 41001 89
all 41002
imp 41003 89
* 1 41000
+ 41005 5
= 877 41006
imp 41007 89
all 41008
imp 41009 89
imp 41010 89
imp 41004 41011
imp 41012 89
= 6179 865
imp 41014 89
all 41015
imp 41016 89
= 1559 865
imp 41018 89
all 41019
imp 41020 89
imp 1564 23591
imp 18716 41022
all 41023
imp 41024 89
imp 41021 41025
imp 41026 89
imp 41027 89
imp 41017 41028
imp 41029 89
= 5 6120
* 720 17
+ 127 41032
= 1 41033
imp 41034 89
imp 41031 41035
imp 41036 89
imp 41030 41037
imp 41030 89
imp 41039 2411
imp 41040 89
imp 41038 41041
imp 41042 89
imp 41013 41043
imp 40998 41044
imp 30630 41045
imp 40986 41046
imp 40974 41047
all 41048
= 2473 2607
imp 41050 89
all 41051
imp 41052 89
= 864 30684
imp 41054 89
all 41055
imp 41056 89
+ 30689 394
= 2377 41058
imp 41059 89
all 41060
imp 41061 89
imp 41062 89
imp 41057 41063
imp 41064 89
= 184 30699
imp 41066 89
all 41067
imp 41068 89
+ 30704 17
= 2377 41070
imp 41071 89
all 41072
imp 41073 89
imp 41074 89
imp 41069 41075
imp 41076 89
* 2185 877
s 41078
= 7 41079
imp 41080 89
all 41081
imp 41082 89
* 1 41079
+ 41084 5
= 2063 41085
imp 41086 89
all 41087
imp 41088 89
imp 41089 89
imp 41083 41090
imp 41091 89
= 2613 887
imp 41093 89
all 41094
imp 41095 89
= 1559 887
imp 41097 89
all 41098
imp 41099 89
imp 1564 22241
imp 18723 41101
all 41102
imp 41103 89
imp 41100 41104
imp 41105 89
imp 41106 89
imp 41096 41107
imp 41108 89
= 5 8172
+ 142 6155
= 1 41111
imp 41112 89
imp 41110 41113
imp 41114 89
imp 41109 41115
imp 41109 89
imp 3359 2409
imp 41118 89
imp 41117 41119
imp 41120 89
imp 41116 41121
imp 41122 89
imp 41092 41123
imp 41077 41124
imp 30682 41125
imp 41065 41126
imp 41053 41127
all 41128
all 41129
= 3876 5460
imp 41131 89
all 41132
imp 41133 89
= 592 17722
imp 41135 89
all 41136
imp 41137 89
+ 17727 142
= 2588 41139
imp 41140 89
all 41141
imp 41142 89
imp 41143 89
imp 41138 41144
imp 41145 89
= 184 30778
imp 41147 89
all 41148
imp 41149 89
+ 30783 17
= 2588 41151
imp 41152 89
all 41153
imp 41154 89
imp 41155 89
imp 41150 41156
imp 41157 89
* 2047 2063
s 41159
= 7 41160
imp 41161 89
all 41162
imp 41163 89
* 1 41160
+ 41165 5
= 2069 41166
imp 41167 89
all 41168
imp 41169 89
imp 41170 89
imp 41164 41171
imp 41172 89
= 8071 894
imp 41174 89
all 41175
imp 41176 89
= 1559 894
imp 41178 89
all 41179
imp 41180 89
imp 1564 31998
imp 19037 41182
all 41183
imp 41184 89
imp 41181 41185
imp 41186 89
imp 41187 89
imp 41177 41188
imp 41189 89
* 887 127
= 5 41191
+ 127 2723
= 1 41193
imp 41194 89
imp 41192 41195
imp 41196 89
imp 41190 41197
imp 41190 89
imp 41199 2411
imp 41200 89
imp 41198 41201
imp 41202 89
imp 41173 41203
imp 41158 41204
imp 30764 41205
imp 41146 41206
imp 41134 41207
all 41208
all 41209
all 41210
= 592 18901
imp 41212 89
all 41213
imp 41214 89
+ 18906 142
= 2523 41216
imp 41217 89
all 41218
imp 41219 89
imp 41220 89
imp 41215 41221
imp 41222 89
= 184 21883
imp 41224 89
all 41225
imp 41226 89
+ 21888 17
= 2523 41228
imp 41229 89
all 41230
imp 41231 89
imp 41232 89
imp 41227 41233
imp 41234 89
imp 21674 39187
imp 41235 41236
imp 21869 41237
imp 41223 41238
imp 39175 41239
all 41240
all 41241
all 41242
all 41243
spec 41244 542 6058
spec 41211 5 41245
spec 41130 1 41246
spec 41049 142 41247
spec 40970 127 41248
mp 40836 41249 6058
mp 13365 41250 6058
mp 30128 41251 6058
mp 40900 41252 6058
mp 40888 41253 6058
mp 40871 6058 6058
intro 41255
intro 41256
mp 40873 41254 41257
intro 41258
dne 41259
mp 40681 41260 6058
mp 40684 40863 41261
intro 41262
= 549 0
imp 41264 206
+ 14297 1
= 41266 2523
imp 41267 89
imp 3585 41268
imp 41269 89
imp 41270 89
all 41271
imp 41272 89
imp 14343 41273
imp 41274 89
imp 41265 41275
imp 41276 89
= 542 128
imp 41278 89
imp 41277 41279
imp 41280 89
imp 41281 89
all 41282
imp 41283 89
imp 40680 41284
imp 40681 40682
imp 41286 89
imp 41285 41287
* 3283 2069
s 41289
= 3230 41290
imp 41291 89
all 41292
imp 41293 89
* 1 41290
+ 41295 542
= 2377 41296
imp 41297 89
all 41298
imp 41299 89
imp 41300 89
imp 41294 41301
imp 41302 89
* 23845 2377
s 41304
= 7 41305
imp 41306 89
all 41307
imp 41308 89
* 1 41305
+ 41310 5
= 2588 41311
imp 41312 89
all 41313
imp 41314 89
imp 41315 89
imp 41309 41316
imp 41317 89
= 720 0
imp 41319 206
+ 21357 1
= 41321 2687
imp 41322 89
imp 3950 41323
imp 41324 89
imp 41325 89
all 41326
imp 41327 89
imp 20871 41328
imp 41329 89
imp 41320 41330
imp 41331 89
= 5 143
imp 41333 89
imp 41332 41334
imp 41335 89
imp 41336 89
all 41337
imp 41338 89
imp 40952 41339
imp 40959 1147
imp 41341 89
imp 41340 41342
imp 41343 89
imp 41318 41344
imp 40740 41345
imp 40904 41346
= 184 40778
imp 41348 89
all 41349
imp 41350 89
+ 40783 17
= 2523 41352
imp 41353 89
all 41354
imp 41355 89
imp 41356 89
imp 41351 41357
imp 41358 89
* 23944 2588
s 41360
= 7 41361
imp 41362 89
all 41363
imp 41364 89
* 1 41361
+ 41366 5
= 2523 41367
imp 41368 89
all 41369
imp 41370 89
imp 41371 89
imp 41365 41372
imp 41373 89
= 865 0
imp 41375 206
+ 2440 1
= 41377 2606
imp 41378 89
imp 3926 41379
imp 41380 89
imp 41381 89
all 41382
imp 41383 89
imp 20875 41384
imp 41385 89
imp 41376 41386
imp 41387 89
imp 41388 1588
imp 41389 89
imp 41390 89
all 41391
imp 41392 89
imp 41030 41393
imp 41039 1459
imp 41395 89
imp 41394 41396
imp 41397 89
imp 41374 41398
imp 41359 41399
imp 40974 41400
all 41401
imp 7661 39129
imp 5754 41403
imp 2611 41404
all 41405
all 41406
spec 41407 542 6058
spec 41402 17 41408
spec 41347 394 41409
mp 40836 41410 6058
mp 40717 41411 6058
mp 41303 41412 6058
mp 41286 6058 6058
intro 41414
intro 41415
mp 41288 41413 41416
intro 41417
dne 41418
mp 40681 41419 6058
mp 40682 41263 41420
mp 40663 6058 41421
intro 41422
mp 41285 6058 6058
intro 41424
intro 41425
mp 41288 41413 41426
intro 41427
dne 41428
mp 40680 41429 6058
* 2523 394
= 40685 41431
imp 41432 89
all 41433
imp 41434 89
= 142 26718
imp 41436 89
imp 40953 41437
imp 41438 89
+ 21315 1
= 41440 39455
imp 41441 89
all 41442
imp 41443 89
subst 2391 142 26718 6058 30352
* 865 127
+ 142 41446
* 2687 41447
= 41266 41448
imp 41449 89
all 41450
imp 41451 89
subst 14539 394 2438 6058 14541
* 5 8172
+ 41454 1
= 41455 41448
imp 41456 89
all 41457
imp 41458 89
+ 5 142
= 41460 1
refl 542
law 41462
subst 3389 542 128 6058 41463
+ 142 5
= 1 41465
spec 14648 1 14649
refl 128
law 41468
subst 41466 128 13707 41467 41469
subst 41461 128 542 41464 41470
= 14437 40692
imp 41472 89
all 41473
imp 41474 89
all 41268
imp 41476 89
= 6156 2687
imp 41478 89
all 41479
imp 41480 89
= 2135 39455
imp 41482 89
all 41483
imp 41484 89
+ 17 394
* 41486 8172
+ 41487 1
+ 142 21357
* 2687 41489
= 41488 41490
imp 41491 89
all 41492
imp 41493 89
imp 41485 41494
imp 41481 41495
+ 41191 1
= 41497 2606
imp 41498 89
all 41499
imp 41500 89
= 27969 28887
imp 41502 89
all 41503
imp 41504 89
+ 127 542
* 41506 2723
+ 41507 1
+ 17 2440
* 2606 41509
= 41508 41510
imp 41511 89
all 41512
imp 41513 89
imp 41505 41514
imp 41501 41515
all 41516
* 894 142
+ 41518 1
= 41519 2612
imp 41520 89
all 41521
imp 41522 89
= 1025 6090
imp 41524 89
all 41525
imp 41526 89
* 2144 8584
+ 41528 1
+ 17 40167
* 2612 41530
= 41529 41531
imp 41532 89
all 41533
imp 41534 89
imp 41527 41535
imp 41523 41536
all 41537
all 41538
= 37890 5511
imp 41540 89
all 41541
imp 41542 89
= 1025 6122
imp 41544 89
all 41545
imp 41546 89
* 2144 8788
+ 41548 1
+ 17 40225
* 5511 41550
= 41549 41551
imp 41552 89
all 41553
imp 41554 89
imp 41547 41555
imp 41543 41556
all 41557
all 41558
all 41559
= 2135 5423
imp 41561 89
all 41562
imp 41563 89
= 1025 6157
imp 41565 89
all 41566
imp 41567 89
* 5423 2148
= 2147 41569
imp 41570 89
all 41571
imp 41572 89
imp 41568 41573
imp 41564 41574
all 41575
all 41576
all 41577
all 41578
spec 2160 2588 6058
spec 41579 549 41580
spec 41560 1 41581
spec 41539 127 41582
spec 41517 17 41583
spec 41496 5 41584
all 41323
imp 41586 89
imp 41332 41587
= 1118 2606
imp 41589 89
imp 453 41590
imp 41591 89
imp 41592 89
all 41593
imp 41594 89
imp 255 41595
imp 41596 89
imp 1137 41597
imp 41598 89
all 41590
imp 41600 89
imp 41599 41601
all 41602
spec 2166 2588 6058
spec 41603 549 41604
spec 41588 1 41605
mp 41277 41606 6058
mp 41477 41585 41607
imp 33060 41485
imp 40986 41609
imp 40791 41610
imp 40776 41611
= 3230 40806
imp 41613 89
all 41614
imp 41615 89
+ 40811 542
= 2687 41617
imp 41618 89
all 41619
imp 41620 89
imp 41621 89
imp 41616 41622
imp 41623 89
imp 34005 41505
imp 30697 41625
imp 41624 41626
imp 40804 41627
all 41628
= 6115 5460
imp 41630 89
all 41631
imp 41632 89
* 2046 2687
s 41634
= 695 41635
imp 41636 89
all 41637
imp 41638 89
* 1 41635
+ 41640 127
= 2606 41641
imp 41642 89
all 41643
imp 41644 89
imp 41645 89
imp 41639 41646
imp 41647 89
= 7 30751
imp 41649 89
all 41650
imp 41651 89
+ 30756 5
= 2069 41653
imp 41654 89
all 41655
imp 41656 89
imp 41657 89
imp 41652 41658
imp 41659 89
imp 41660 41527
imp 30776 41661
imp 41648 41662
imp 41633 41663
all 41664
all 41665
spec 41666 127 6058
spec 41629 17 41667
spec 41612 5 41668
= 12899 1726
imp 41670 89
all 41671
imp 41672 89
imp 20696 14516
imp 41673 41674
imp 123 1712
imp 29516 41676
all 41677
spec 140 549 6058
spec 41678 1940 41679
spec 41675 2589 41680
mp 30466 41681 32915
mp 40904 41682 6058
mp 40725 41669 41683
mp 40740 41684 6058
mp 40752 41685 6058
mp 30565 41686 6058
mp 41475 41608 41687
subst 41459 13707 542 41471 41688
subst 41452 2438 394 41453 41689
subst 41444 26718 142 41445 41690
intro 41691
mp 41436 6058 6058
intro 41693
intro 41694
mp 41438 6058 41695
intro 41696
dne 41697
mp 41436 41692 41698
intro 41699
mp 40953 6058 6058
intro 41701
intro 41702
mp 41438 6058 41703
intro 41704
dne 41705
mp 40953 41700 41706
intro 41707
imp 40952 41439
imp 32710 89
imp 40682 41710
imp 41711 89
imp 40959 41712
imp 41713 89
imp 41709 41714
= 864 40918
imp 41716 89
all 41717
imp 41718 89
+ 40923 394
= 870 41720
imp 41721 89
all 41722
imp 41723 89
imp 41724 89
imp 41719 41725
imp 41726 89
= 2183 30632
imp 41728 89
all 41729
imp 41730 89
+ 30637 549
= 2069 41732
imp 41733 89
all 41734
imp 41735 89
imp 41736 89
imp 41731 41737
imp 41738 89
= 542 6120
imp 41740 41035
imp 41741 89
imp 41030 41742
= 542 127
imp 41744 2409
imp 41745 89
imp 41039 41746
imp 41747 89
imp 41743 41748
imp 41749 89
imp 41013 41750
imp 41739 41751
imp 30630 41752
imp 40986 41753
imp 40974 41754
= 592 30669
imp 41756 89
all 41757
imp 41758 89
+ 30674 142
= 2063 41760
imp 41761 89
all 41762
imp 41763 89
imp 41764 89
imp 41759 41765
imp 41766 89
= 1 41447
imp 41768 89
imp 41110 41769
imp 41770 89
imp 41109 41771
imp 3359 32550
imp 41773 89
imp 41117 41774
imp 41775 89
imp 41772 41776
imp 41777 89
imp 41092 41778
imp 41077 41779
imp 41767 41780
imp 41065 41781
imp 41053 41782
all 41783
= 3230 17722
imp 41785 89
all 41786
imp 41787 89
+ 17727 542
= 2588 41789
imp 41790 89
all 41791
imp 41792 89
imp 41793 89
imp 41788 41794
imp 41795 89
= 5 8426
+ 394 2723
= 1 41798
imp 41799 89
imp 41797 41800
imp 41801 89
imp 41190 41802
imp 31954 2409
imp 41804 89
imp 41199 41805
imp 41806 89
imp 41803 41807
imp 41808 89
imp 41173 41809
imp 41158 41810
imp 30764 41811
imp 41796 41812
imp 41134 41813
all 41814
all 41815
= 7344 6299
imp 41817 89
all 41818
imp 41819 89
= 592 17745
imp 41821 89
all 41822
imp 41823 89
+ 17750 142
= 2523 41825
imp 41826 89
all 41827
imp 41828 89
imp 41829 89
imp 41824 41830
imp 41831 89
* 3877 2069
s 41833
= 695 41834
imp 41835 89
all 41836
imp 41837 89
* 1 41834
+ 41839 127
= 2377 41840
imp 41841 89
all 41842
imp 41843 89
imp 41844 89
imp 41838 41845
imp 41846 89
* 24147 2588
s 41848
= 184 41849
imp 41850 89
all 41851
imp 41852 89
* 1 41849
+ 41854 17
= 2523 41855
imp 41856 89
all 41857
imp 41858 89
imp 41859 89
imp 41853 41860
imp 41861 89
* 24147 2069
s 41863
= 7 41864
imp 41865 89
all 41866
imp 41867 89
* 1 41864
+ 41869 5
= 2377 41870
imp 41871 89
all 41872
imp 41873 89
imp 41874 89
imp 41868 41875
imp 41876 89
= 38135 870
imp 41878 89
all 41879
imp 41880 89
= 1559 870
imp 41882 89
all 41883
imp 41884 89
imp 1564 33827
imp 4803 41886
all 41887
imp 41888 89
imp 41885 41889
imp 41890 89
imp 41891 89
imp 41881 41892
imp 41893 89
= 5 37877
+ 127 8584
= 1 41896
imp 41897 89
imp 41895 41898
imp 41899 89
imp 41894 41900
imp 41894 89
imp 41902 2411
imp 41903 89
imp 41901 41904
imp 41905 89
imp 41877 41906
imp 41862 41907
imp 41847 41908
imp 41832 41909
imp 41820 41910
all 41911
all 41912
all 41913
= 592 18826
imp 41915 89
all 41916
imp 41917 89
+ 18831 142
= 2687 41919
imp 41920 89
all 41921
imp 41922 89
imp 41923 89
imp 41918 41924
imp 41925 89
= 184 18841
imp 41927 89
all 41928
imp 41929 89
+ 18846 17
= 2687 41931
imp 41932 89
all 41933
imp 41934 89
imp 41935 89
imp 41930 41936
imp 41937 89
imp 21797 39309
imp 41938 41939
imp 18824 41940
imp 41926 41941
imp 39297 41942
all 41943
all 41944
all 41945
all 41946
spec 41947 549 6058
spec 41914 17 41948
spec 41816 5 41949
spec 41784 394 41950
spec 41755 142 41951
mp 40904 41952 6058
mp 40752 41953 6058
mp 30565 41954 6058
mp 40916 41955 6058
mp 41727 41956 6058
mp 41709 6058 6058
intro 41958
intro 41959
mp 41715 41957 41960
intro 41961
dne 41962
mp 40952 41963 6058
mp 41439 41708 41964
intro 41965
mp 41278 6058 6058
intro 41967
intro 41968
mp 41280 6058 41969
intro 41970
dne 41971
mp 41278 41966 41972
intro 41973
mp 41277 6058 6058
intro 41975
intro 41976
mp 41280 6058 41977
intro 41978
dne 41979
mp 41277 41974 41980
intro 41981
mp 41281 41982 6058
mp 41435 6058 41983
intro 41984
gen 41985
mp 41283 41430 41986
intro 41987
dne 41988
mp 40663 6058 41989
intro 41990
mp 40681 41423 41991
intro 41992
dne 41993
mp 40663 6058 41994
intro 41995
gen 41996
mp 30130 30131 41997
intro 41998
dne 41999
mp 40657 6058 42000
intro 42001
gen 42002
mp 40635 40652 42003
intro 42004
dne 42005
mp 40621 6058 42006
intro 42007
gen 42008
mp 40616 40617 42009
intro 42010
dne 42011
intro 42012
intro 42013
intro 42014
intro 42015
gen 42016
gen 42017
gen 42018
intro 42019
gen 42020
mp 40406 40602 42021
spec 40348 1726 42022
spec 40293 542 42023
spec 40234 5 42024
spec 40175 1 42025
spec 107 1726 6058
mp 40117 42026 42027
mp 2200 42028 6058
mp 2302 42029 6058
mp 2317 42030 6058
intro 42031
mp 2425 6058 6058
intro 42033
intro 42034
mp 2427 6058 42035
intro 42036
dne 42037
mp 2425 42032 42038
intro 42039
mp 2317 6058 6058
intro 42041
intro 42042
mp 2427 6058 42043
intro 42044
dne 42045
mp 2317 42040 42046
intro 42047
mp 2428 6058 6058
intro 42049
intro 42050
mp 2430 6058 42051
intro 42052
dne 42053
mp 2428 42048 42054
intro 42055
mp 2302 6058 6058
intro 42057
intro 42058
mp 2430 6058 42059
intro 42060
dne 42061
mp 2302 42056 42062
intro 42063
mp 2431 6058 6058
intro 42065
intro 42066
mp 2433 6058 42067
intro 42068
dne 42069
mp 2431 42064 42070
intro 42071
mp 1626 6058 6058
intro 42073
intro 42074
mp 2433 6058 42075
intro 42076
dne 42077
mp 1626 42072 42078
intro 42079
mp 2434 6058 6058
intro 42081
intro 42082
mp 2436 6058 42083
intro 42084
dne 42085
mp 2434 42080 42086
intro 42087
mp 2287 6058 6058
intro 42089
intro 42090
mp 2436 6058 42091
intro 42092
dne 42093
mp 2287 42088 42094
intro 42095
mp 2437 42096 6058
intro 42097
mp 2269 6058 6058
intro 42099
intro 42100
mp 2271 6058 42101
intro 42102
dne 42103
mp 2269 42098 42104
intro 42105
mp 2200 6058 6058
intro 42107
intro 42108
mp 2271 6058 42109
intro 42110
dne 42111
mp 2200 42106 42112
intro 42113
mp 2272 6058 6058
intro 42115
intro 42116
mp 2274 6058 42117
intro 42118
dne 42119
mp 2272 42114 42120
intro 42121
mp 2182 6058 6058
intro 42123
intro 42124
mp 2274 6058 42125
intro 42126
dne 42127
mp 2182 42122 42128
intro 42129
mp 2275 42130 6058
intro 42131
intro 42132
gen 42133
gen 42134
gen 42135
gen 42136
gen 42137
gen 42138
gen 42139
gen 42140
gen 42141
gen 42142
gen 42143
mp 2457 40113 42144
intro 42145
imp 1160 89
all 42147
imp 26410 89
all 42149
imp 42150 89
spec 1208 17 6058
spec 42151 5 42152
spec 1027 1 6058
imp 1574 1022
= 14437 394
imp 42156 89
imp 1002 42157
imp 42158 89
imp 42159 89
all 42160
imp 42161 89
imp 389 42162
imp 42163 89
imp 42155 42164
imp 42165 89
imp 1574 3536
= 20715 394
imp 42168 89
all 42169
imp 42170 89
imp 42171 89
imp 967 42172
imp 42173 89
imp 389 42174
imp 42175 89
imp 42167 42176
imp 42177 89
imp 42178 1026
imp 42166 42179
imp 1345 1023
= 27866 542
imp 42182 89
imp 3633 42183
imp 42184 89
imp 42185 89
all 42186
imp 42187 89
imp 1351 42188
imp 42189 89
imp 42181 42190
imp 42191 89
imp 1345 2391
= 1365 542
imp 42194 89
all 42195
imp 42196 89
imp 42197 89
imp 1002 42198
imp 42199 89
imp 1351 42200
imp 42201 89
imp 42193 42202
imp 42203 89
imp 42204 1005
imp 42192 42205
all 42206
= 1025 549
imp 42208 89
imp 967 42209
imp 42210 89
imp 42211 89
all 42212
imp 42213 89
imp 523 42214
imp 42215 89
imp 1024 42216
imp 42217 89
imp 1022 14539
= 1149 549
imp 42220 89
all 42221
imp 42222 89
imp 42223 89
imp 453 42224
imp 42225 89
imp 523 42226
imp 42227 89
imp 42219 42228
imp 42229 89
= 1118 542
imp 42230 42231
imp 42218 42232
all 42233
all 42234
spec 1172 127 6058
spec 42235 17 42236
spec 42207 5 42237
spec 42180 1 42238
mp 1036 42239 6058
mp 1160 42240 6058
mp 1119 42154 42241
intro 42242
mp 27815 6058 42243
intro 42244
gen 42245
mp 42148 42153 42246
intro 42247
dne 42248
intro 42249
gen 42250
gen 42251
gen 42252
mp 2167 42146 42253
intro 42254
+ 127 25708
* 549 42256
= 8 42257
imp 42258 89
all 42259
imp 42260 89
* 69 142
+ 25120 42262
* 1249 1003
* 378 394
+ 25857 42265
= 42266 1
* 5 4503
+ 42268 25864
= 1 2146
= 2146 1
* 1217 24971
* 14552 4498
= 42273 1
* 17 24971
+ 42275 25133
* 127 4498
+ 42277 25868
= 42278 1
+ 42268 25133
* 17 3005
+ 42281 25868
+ 42281 1
= 42282 42283
refl 42280
law 42285
subst 42284 25133 25864 25890 42286
+ 1 25868
= 42278 42288
= 42277 1
* 24905 142
spec 26947 142 26948
= 42265 25859
refl 42262
law 42294
subst 42293 69 24905 24913 42295
= 1 42265
spec 26957 142 26958
subst 42297 42262 42275 42298 42295
subst 42290 42262 42291 42296 42299
subst 42290 42291 42268 42292 42300
refl 42276
law 42302
subst 42289 42275 42268 42301 42303
subst 42279 42280 42269 42287 42304
* 14552 1
+ 268 1096
= 42306 42307
* 41465 1
+ 1096 59
= 42309 42310
all 42311
spec 80 17 6058
spec 42312 127 42313
spec 42308 24971 42314
subst 42274 42276 42269 42305 42315
* 1217 1003
* 14552 2145
= 42318 42306
refl 42317
law 42320
subst 42319 1003 24971 25893 42321
* 1 2145
= 2146 42323
spec 14648 17 14649
refl 42264
law 42326
subst 42324 1249 1217 42325 42327
subst 42271 42317 42272 42322 42328
subst 42271 42272 42269 42316 42329
subst 42270 42264 42269 42330 42327
+ 25864 42268
* 17 25635
+ 42333 1
+ 1 42333
= 42334 42335
spec 15 25864 6058
spec 42336 42268 42337
+ 25864 42262
+ 42333 42265
= 42340 42334
= 42265 1
subst 42342 42291 42268 42292 42296
refl 42339
law 42344
subst 42341 42262 42268 42343 42345
+ 1 42265
= 42266 42347
refl 42263
law 42349
subst 42348 25120 25864 25909 42350
subst 42267 42339 42332 42346 42351
subst 42267 42332 42269 42338 42352
subst 42267 42269 42264 42331 42353
* 35852 127
* 993 542
+ 42355 42356
+ 42357 1
= 42358 5
imp 42359 89
all 42360
imp 42361 89
* 1218 142
+ 1215 42363
+ 5 1096
* 394 42365
* 1377 394
+ 25708 42367
= 42368 1
* 1 25635
+ 42370 3036
= 1 2149
= 2149 1
+ 24983 5
* 394 42374
+ 3036 17
* 542 42376
= 42377 1
* 394 24983
+ 42379 1215
* 542 3036
+ 42381 25708
= 42382 1
+ 42370 1215
+ 35918 25708
+ 35918 1
= 42385 42386
= 1379 14267
spec 66 394 6058
spec 42388 5 42389
refl 42384
law 42391
subst 42387 1215 3036 42390 42392
+ 1 25708
= 42382 42394
= 42381 1
* 1 2134
* 5 35852
= 42398 59
spec 42388 142 42389
refl 42397
law 42401
subst 42399 2134 25635 42400 42402
* 25859 142
* 2763 1
* 5 1379
= 42405 42406
spec 85 394 24978
spec 42407 142 42408
= 42367 25859
spec 42388 1 42389
refl 42363
law 42412
subst 42410 1218 25859 42411 42413
= 1 42367
all 26853
spec 86 394 6058
spec 42416 1 42417
spec 28461 142 42418
subst 42415 42363 42379 42419 42413
subst 42396 42363 42404 42414 42420
subst 42396 42404 42397 42409 42421
subst 42396 42397 42370 42403 42422
refl 42380
law 42424
subst 42395 42379 42370 42423 42425
subst 42383 42384 42371 42393 42426
+ 3036 1
* 542 42428
+ 42381 1379
= 42429 42430
all 14295
spec 74 394 6058
spec 42432 24983 42433
spec 42431 5 42434
subst 42378 42380 42371 42427 42435
= 2149 1379
= 2148 1
+ 5 24983
spec 13449 24983 13450
= 2148 25
refl 42365
law 42442
subst 42441 1096 24983 28715 42443
subst 42438 42439 42374 42440 42444
refl 42366
law 42446
subst 42437 42365 42374 42445 42447
subst 42373 42375 42371 42436 42448
subst 42372 42366 42371 42449 42447
+ 3036 42370
+ 26817 1
+ 1 26817
= 42452 42453
spec 15 3036 6058
spec 42454 42370 42455
+ 3036 42363
+ 26817 42367
= 42458 42452
= 42367 1
* 2763 394
= 42461 1
subst 42462 42397 42370 42403 42409
subst 42460 42404 42370 42463 42414
refl 42457
law 42465
subst 42459 42363 42370 42464 42466
+ 1 42367
= 42368 42468
refl 42364
law 42470
subst 42469 1215 3036 42390 42471
subst 42369 42457 42451 42467 42472
subst 42369 42451 42371 42456 42473
subst 42369 42371 42366 42450 42474
+ 42265 1
= 42476 42367
imp 42477 89
all 42478
imp 42479 89
+ 25857 1
= 42481 25708
imp 42482 89
all 42483
imp 42484 89
+ 42355 1
= 42486 26806
imp 42487 89
all 42488
imp 42489 89
+ 42356 1
= 42491 5
imp 42492 89
all 42493
imp 42494 89
+ 26806 5
= 42358 42496
imp 42497 89
all 42498
imp 42499 89
imp 42495 42500
imp 42490 42501
* 21312 142
+ 42503 1
* 720 142
= 42504 42505
imp 42506 89
all 42507
imp 42508 89
+ 42503 17
+ 42510 1
+ 42505 5
= 42511 42512
imp 42513 89
all 42514
imp 42515 89
imp 123 42516
imp 42509 42517
all 42518
* 21315 394
+ 42520 1
= 42521 127
imp 42522 89
all 42523
imp 42524 89
+ 42520 17
+ 42526 1
= 42527 150
imp 42528 89
all 42529
imp 42530 89
imp 123 42531
imp 42525 42532
all 42533
all 42534
spec 159 25120 6058
spec 42535 1215 42536
spec 42519 42262 42537
spec 42502 42363 42538
= 40658 549
imp 42540 89
all 42541
imp 42542 89
= 42486 14272
imp 42544 89
all 42545
imp 42546 89
imp 136 42547
imp 42543 42548
= 40685 720
imp 42550 89
all 42551
imp 42552 89
* 21312 17
+ 42554 1
= 42555 14297
imp 42556 89
all 42557
imp 42558 89
imp 123 42559
imp 42553 42560
all 42561
= 41440 127
imp 42563 89
all 42564
imp 42565 89
* 21315 17
+ 42567 1
= 42568 163
imp 42569 89
all 42570
imp 42571 89
imp 123 42572
imp 42566 42573
all 42574
all 42575
spec 172 993 6058
spec 42576 394 42577
spec 42562 5 42578
spec 42549 5 42579
mp 2139 42580 6058
mp 14461 42581 14744
mp 42485 42539 42582
= 14437 2438
imp 42584 89
all 42585
imp 42586 89
* 2438 5
= 42491 42588
imp 42589 89
all 42590
imp 42591 89
imp 1915 42592
imp 42587 42593
= 2135 6120
imp 42595 89
all 42596
imp 42597 89
* 6120 5
= 42481 42599
imp 42600 89
all 42601
imp 42602 89
imp 123 42603
imp 42598 42604
all 42605
= 40658 127
imp 42607 89
all 42608
imp 42609 89
* 35852 17
+ 42611 1
= 42612 163
imp 42613 89
all 42614
imp 42615 89
imp 123 42616
imp 42610 42617
all 42618
all 42619
spec 172 69 6058
spec 42620 1218 42621
spec 42606 142 42622
spec 42594 142 42623
mp 2143 42624 6058
spec 107 142 6058
mp 27957 42625 42626
mp 42480 42583 42627
subst 42362 42364 42366 42475 42628
subst 42261 42263 42264 42354 42629
intro 42630
intro 42631
gen 42632
gen 42633
gen 42634
gen 42635
gen 42636
gen 42637
mp 2161 42255 42638
intro 42639
imp 12894 3859
imp 1517 42641
imp 12882 42642
imp 12933 123
imp 12918 42644
imp 12903 42645
all 42646
imp 12953 123
imp 1974 42648
imp 12941 42649
all 42650
all 42651
imp 5243 123
imp 12970 42653
imp 1959 42654
all 42655
all 42656
imp 42652 42657
all 42658
imp 13006 123
imp 12994 42660
imp 12982 42661
all 42662
all 42663
ind 42652
subst 219 0 5 30016 24762
intro 42666
intro 42667
intro 42668
gen 42669
gen 42670
mp 42664 42665 42671
imp 13295 13721
imp 13296 1009
imp 42674 89
imp 42673 42675
imp 13597 13766
imp 13599 1174
imp 42678 89
imp 42677 42679
imp 42680 89
imp 13753 42681
imp 13327 42682
imp 13554 42683
imp 13790 13659
imp 13365 42685
imp 13610 42686
all 42687
imp 13839 13684
imp 13824 42689
imp 13667 42690
all 42691
all 42692
spec 42693 142 6058
spec 42688 5 42694
spec 42684 127 42695
mp 13391 42696 6058
mp 3757 42697 6058
mp 13738 42698 6058
mp 42674 6058 6058
intro 42700
intro 42701
mp 42676 42699 42702
intro 42703
dne 42704
mp 13296 42705 6058
subst 3536 127 5 42706 23797
= 143 17
imp 42708 89
all 42709
imp 42710 89
imp 123 665
imp 42711 42712
all 42713
spec 140 5 6058
spec 42714 1 42715
spec 138 17 42716
imp 13342 136
imp 13327 42718
imp 13312 42719
imp 13380 123
imp 13365 42721
imp 13350 42722
all 42723
spec 42724 5 6058
spec 42720 1 42725
mp 13308 42726 13422
mp 3757 42727 6058
mp 13259 42728 6058
mp 123 42717 42729
imp 13295 453
imp 42731 89
imp 294 42732
s 2064
* 42734 5
s 42735
= 864 42736
imp 42737 89
all 42738
imp 42739 89
* 1 42736
+ 42741 394
= 17 42742
imp 42743 89
all 42744
imp 42745 89
imp 42746 89
imp 42740 42747
imp 42748 89
= 695 2589
imp 42750 89
all 42751
imp 42752 89
= 2524 127
imp 42754 89
all 42755
imp 42756 89
imp 42757 1571
imp 42758 89
= 1004 2046
imp 42760 89
imp 1002 42761
imp 42762 89
imp 42763 89
all 42764
imp 42765 89
imp 389 42766
imp 42767 89
imp 1575 42768
imp 42769 89
imp 42770 1588
imp 42771 89
imp 42772 89
all 42773
imp 42774 89
imp 42759 42775
imp 42759 89
imp 42777 1459
imp 42778 89
imp 42776 42779
imp 42780 89
imp 1815 42781
imp 499 42782
imp 42753 42783
all 42784
all 42785
all 42786
imp 42787 89
imp 42749 42788
imp 42789 89
imp 42790 89
imp 1779 42791
imp 42792 89
imp 42793 89
all 42794
imp 42795 89
imp 42796 89
all 42797
imp 42798 89
= 695 42736
imp 42800 89
all 42801
imp 42802 89
+ 42741 127
= 17 42804
imp 42805 89
all 42806
imp 42807 89
imp 42808 89
imp 42803 42809
imp 42810 89
= 1004 894
imp 42812 89
imp 1002 42813
imp 42814 89
imp 42815 89
all 42816
imp 42817 89
imp 389 42818
imp 42819 89
imp 1575 42820
imp 42821 89
imp 42822 1588
imp 42823 89
imp 42824 89
all 42825
imp 42826 89
imp 42759 42827
imp 42828 42779
imp 42829 89
imp 1815 42830
imp 499 42831
imp 42753 42832
all 42833
all 42834
all 42835
imp 42836 89
imp 42811 42837
imp 42838 89
imp 42839 89
imp 1779 42840
imp 42841 89
imp 42842 89
all 42843
imp 42844 89
imp 42845 89
all 42846
imp 42847 89
= 592 38763
imp 42849 89
all 42850
imp 42851 89
+ 38768 142
= 17 42853
imp 42854 89
all 42855
imp 42856 89
imp 42857 89
imp 42852 42858
imp 42859 89
= 1004 870
imp 42861 89
imp 1002 42862
imp 42863 89
imp 42864 89
all 42865
imp 42866 89
imp 389 42867
imp 42868 89
imp 1575 42869
imp 42870 89
imp 42871 1588
imp 42872 89
imp 42873 89
all 42874
imp 42875 89
imp 38786 42876
imp 42877 38806
imp 42878 89
imp 1815 42879
imp 499 42880
imp 38780 42881
all 42882
all 42883
all 42884
imp 42885 89
imp 42860 42886
imp 42887 89
imp 42888 89
imp 1779 42889
imp 42890 89
imp 42891 89
all 42892
imp 42893 89
imp 42894 89
all 42895
imp 42896 89
= 695 38763
imp 42898 89
all 42899
imp 42900 89
+ 38768 127
= 17 42902
imp 42903 89
all 42904
imp 42905 89
imp 42906 89
imp 42901 42907
imp 42908 89
= 1004 3877
imp 42910 89
imp 1002 42911
imp 42912 89
imp 42913 89
all 42914
imp 42915 89
imp 389 42916
imp 42917 89
imp 1575 42918
imp 42919 89
imp 42920 1588
imp 42921 89
imp 42922 89
all 42923
imp 42924 89
imp 38786 42925
imp 42926 38806
imp 42927 89
imp 1815 42928
imp 499 42929
imp 38780 42930
all 42931
all 42932
all 42933
imp 42934 89
imp 42909 42935
imp 42936 89
imp 42937 89
imp 1779 42938
imp 42939 89
imp 42940 89
all 42941
imp 42942 89
imp 42943 89
all 42944
imp 42945 89
imp 13597 201
imp 42947 89
imp 123 42948
imp 42949 89
imp 42946 42950
imp 42897 42951
imp 13554 42952
= 592 38828
imp 42954 89
all 42955
imp 42956 89
+ 38833 142
= 17 42958
imp 42959 89
all 42960
imp 42961 89
imp 42962 89
imp 42957 42963
imp 42964 89
imp 38851 1593
imp 42966 38871
imp 42967 89
imp 1815 42968
imp 499 42969
imp 38845 42970
all 42971
all 42972
all 42973
imp 42974 89
imp 42965 42975
imp 42976 89
imp 42977 89
imp 1779 42978
imp 42979 89
imp 42980 89
all 42981
imp 42982 89
imp 42983 89
all 42984
imp 42985 89
imp 38851 1688
imp 42987 38871
imp 42988 89
imp 1815 42989
imp 499 42990
imp 38845 42991
all 42992
all 42993
all 42994
imp 42995 89
imp 38841 42996
imp 42997 89
imp 42998 89
imp 1779 42999
imp 43000 89
imp 43001 89
all 43002
imp 43003 89
imp 43004 89
all 43005
imp 43006 89
imp 13653 201
imp 43008 89
imp 123 43009
imp 43010 89
imp 43007 43011
imp 42986 43012
imp 13610 43013
all 43014
= 592 2592
imp 43016 89
all 43017
imp 43018 89
+ 2597 142
= 17 43020
imp 43021 89
all 43022
imp 43023 89
imp 43024 89
imp 43019 43025
imp 43026 89
imp 2619 1837
imp 43028 2623
imp 43029 89
imp 1815 43030
imp 499 43031
imp 2611 43032
all 43033
all 43034
all 43035
imp 43036 89
imp 43027 43037
imp 43038 89
imp 43039 89
imp 1779 43040
imp 43041 89
imp 43042 89
all 43043
imp 43044 89
imp 43045 89
all 43046
imp 43047 89
imp 2619 1889
imp 43049 2623
imp 43050 89
imp 1815 43051
imp 499 43052
imp 2611 43053
all 43054
all 43055
all 43056
imp 43057 89
imp 2605 43058
imp 43059 89
imp 43060 89
imp 1779 43061
imp 43062 89
imp 43063 89
all 43064
imp 43065 89
imp 43066 89
all 43067
imp 43068 89
imp 13678 201
imp 43070 89
imp 123 43071
imp 43072 89
imp 43069 43073
imp 43048 43074
imp 13667 43075
all 43076
all 43077
imp 38018 1837
imp 43079 38022
imp 43080 89
imp 1815 43081
imp 499 43082
imp 1800 43083
all 43084
all 43085
all 43086
imp 43087 89
imp 1796 43088
imp 43089 89
imp 43090 89
imp 1779 43091
imp 43092 89
imp 43093 89
all 43094
imp 43095 89
imp 43096 89
all 43097
imp 43098 89
imp 38018 1889
imp 43100 38022
imp 43101 89
imp 1815 43102
imp 499 43103
imp 1800 43104
all 43105
all 43106
all 43107
imp 43108 89
imp 1873 43109
imp 43110 89
imp 43111 89
imp 1779 43112
imp 43113 89
imp 43114 89
all 43115
imp 43116 89
imp 43117 89
all 43118
imp 43119 89
imp 2535 201
imp 43121 89
imp 123 43122
imp 43123 89
imp 43120 43124
imp 43099 43125
imp 1764 43126
all 43127
all 43128
all 43129
spec 1938 870 6058
spec 43130 894 43131
spec 43078 142 43132
spec 43015 1 43133
spec 42953 17 43134
mp 13391 43135 6058
imp 42909 42886
imp 43137 89
imp 43138 89
imp 1779 43139
imp 43140 89
imp 43141 89
all 43142
imp 43143 89
imp 43144 89
all 43145
imp 43146 89
imp 13342 43147
imp 13312 43148
= 25 2063
imp 43150 89
all 43151
imp 43152 89
imp 38851 2092
imp 43154 38871
imp 43155 89
imp 1815 43156
imp 499 43157
imp 38845 43158
all 43159
all 43160
all 43161
imp 43162 89
imp 38841 43163
imp 43164 89
imp 43165 89
imp 1779 43166
imp 43167 89
imp 43168 89
all 43169
imp 43170 89
imp 43171 89
all 43172
imp 43173 89
imp 3516 43174
imp 43153 43175
all 43176
spec 43177 142 6058
spec 43149 1 43178
mp 13308 43179 6058
mp 13259 43180 6058
intro 43181
mp 13308 43182 13422
mp 42848 43136 43183
imp 13581 42946
imp 13554 43185
spec 43177 591 6058
spec 43186 17 43187
mp 13391 43188 6058
mp 13550 43189 6058
mp 42799 43184 43190
mp 294 6058 6058
intro 43192
intro 43193
mp 42733 43191 43194
intro 43195
dne 43196
mp 294 42730 43197
subst 393 5 127 42707 43198
mp 147 6058 43199
intro 43200
mp 42673 6058 6058
intro 43202
intro 43203
mp 42676 42699 43204
intro 43205
dne 43206
mp 13295 43207 6058
subst 3536 127 6 43208 23797
mp 123 27696 42729
mp 188 27693 43210
mp 42731 6058 6058
intro 43212
intro 43213
mp 42733 43191 43214
intro 43215
dne 43216
mp 13295 43217 6058
mp 453 43211 43218
subst 393 6 127 43209 43219
mp 147 6058 43220
intro 43221
mp 13296 43201 43222
intro 43223
dne 43224
mp 147 6058 43225
intro 43226
gen 43227
mp 13261 13278 43228
intro 43229
dne 43230
mp 132 6058 43231
intro 43232
gen 43233
mp 13229 13246 43234
intro 43235
dne 43236
intro 43237
intro 43238
intro 43239
gen 43240
gen 43241
intro 43242
gen 43243
mp 42659 42672 43244
spec 42652 542 43245
spec 42647 127 43246
spec 42643 1 43247
mp 12877 43248 14001
mp 1955 43249 6058
mp 2034 43250 6058
intro 43251
mp 2120 6058 6058
intro 43253
intro 43254
mp 2122 6058 43255
intro 43256
dne 43257
mp 2120 43252 43258
intro 43259
mp 2122 6058 14016
intro 43261
dne 43262
mp 2034 43260 43263
intro 43264
mp 2123 43265 6058
intro 43266
mp 2013 6058 6058
intro 43268
intro 43269
mp 2015 6058 43270
intro 43271
dne 43272
mp 2013 43267 43273
intro 43274
mp 2015 6058 14050
intro 43276
dne 43277
mp 1955 43275 43278
intro 43279
mp 2016 6058 6058
intro 43281
intro 43282
mp 2018 6058 43283
intro 43284
dne 43285
mp 2016 43280 43286
intro 43287
mp 2018 6058 14066
intro 43289
dne 43290
mp 833 43288 43291
intro 43292
mp 2019 43293 6058
intro 43294
intro 43295
gen 43296
gen 43297
gen 43298
gen 43299
gen 43300
gen 43301
gen 43302
gen 43303
mp 2133 42640 43304
intro 43305
imp 13413 1723
imp 43307 89
= 59 593
imp 43309 89
all 43310
imp 43311 89
imp 43312 89
imp 43308 43313
imp 43314 89
imp 43315 89
all 43316
imp 43317 89
imp 43318 971
imp 43319 89
imp 132 43320
imp 43321 89
imp 14347 1723
imp 43323 89
imp 43324 13290
imp 43325 89
imp 43326 89
all 43327
imp 43328 89
imp 43329 750
imp 43330 89
imp 147 43331
imp 43332 89
= 864 34468
imp 43334 89
all 43335
imp 43336 89
+ 34473 394
= 17 43338
imp 43339 89
all 43340
imp 43341 89
imp 43342 89
imp 43337 43343
imp 43344 89
= 1990 127
imp 43346 89
all 43347
imp 43348 89
imp 43349 1571
imp 43350 89
imp 43351 42775
imp 43351 89
imp 43353 1459
imp 43354 89
imp 43352 43355
imp 43356 89
imp 1815 43357
imp 499 43358
imp 32236 43359
all 43360
all 43361
all 43362
imp 43363 89
imp 43345 43364
imp 43365 89
imp 43366 89
imp 1779 43367
imp 43368 89
imp 43369 89
all 43370
imp 43371 89
imp 43372 89
all 43373
= 1735 142
imp 43375 89
all 43376
imp 43377 89
imp 14516 1723
imp 43379 89
imp 43380 13592
imp 43381 89
imp 43382 89
all 43383
imp 43384 89
imp 43385 30113
imp 43386 89
imp 43378 43387
imp 43388 89
= 1911 394
imp 43390 89
all 43391
imp 43392 89
imp 1725 13648
imp 43394 89
imp 43395 89
all 43396
imp 43397 89
imp 43398 30135
imp 43399 89
imp 43393 43400
imp 43401 89
+ 23845 1
= 43403 1502
imp 43404 89
all 43405
imp 43406 89
imp 43407 30135
imp 43408 89
imp 43393 43409
= 12899 1502
imp 43411 89
all 43412
imp 43413 89
= 1559 1502
imp 43415 89
all 43416
imp 43417 89
= 1 1502
imp 1564 43419
imp 1730 43420
all 43421
imp 43422 89
imp 43418 43423
imp 43424 89
imp 43425 89
imp 43414 43426
imp 43427 89
* 1502 1
= 43429 1940
imp 43430 89
all 43431
imp 43432 89
imp 43433 89
imp 43428 43434
imp 43435 89
imp 43407 43436
* 23845 127
s 43438
= 3230 43439
imp 43440 89
all 43441
imp 43442 89
* 1 43439
+ 43444 542
= 142 43445
imp 43446 89
all 43447
imp 43448 89
imp 43449 89
imp 43443 43450
imp 43451 89
imp 43351 42827
imp 43453 43355
imp 43454 89
imp 1671 43455
imp 1656 43456
imp 32236 43457
all 43458
all 43459
all 43460
imp 43461 89
imp 43452 43462
imp 43463 89
imp 43464 89
imp 1626 43465
imp 43466 89
= 2183 36856
imp 43468 89
all 43469
imp 43470 89
+ 36861 549
= 394 43472
imp 43473 89
all 43474
imp 43475 89
imp 43476 89
imp 43471 43477
imp 43478 89
= 695 3877
imp 43480 89
all 43481
imp 43482 89
imp 1573 42876
imp 43484 1597
imp 43485 89
imp 8622 43486
imp 3998 43487
imp 43483 43488
all 43489
all 43490
all 43491
imp 43492 89
imp 43479 43493
imp 43494 89
imp 43495 89
imp 4026 43496
imp 43497 89
* 23944 17
s 43499
= 3230 43500
imp 43501 89
all 43502
imp 43503 89
* 1 43500
+ 43505 542
= 127 43506
imp 43507 89
all 43508
imp 43509 89
imp 43510 89
imp 43504 43511
imp 43512 89
imp 1573 42925
imp 43514 1597
imp 43515 89
imp 5243 43516
imp 5228 43517
imp 43483 43518
all 43519
all 43520
all 43521
imp 43522 89
imp 43513 43523
imp 43524 89
imp 43525 89
imp 5215 43526
imp 43527 89
imp 31847 43395
= 12873 542
imp 43530 89
all 43531
imp 43532 89
= 2183 542
imp 43534 89
all 43535
imp 43536 89
imp 31847 43537
imp 43538 89
imp 43533 43539
imp 43540 89
imp 43529 43541
imp 43528 43542
imp 43498 43543
= 14903 2289
imp 43545 89
all 43546
imp 43547 89
+ 2294 720
= 542 43549
imp 43550 89
all 43551
imp 43552 89
imp 43553 89
imp 43548 43554
imp 43555 89
imp 2241 1593
imp 43557 2261
imp 43558 89
imp 1989 43559
imp 1974 43560
imp 2204 43561
all 43562
all 43563
all 43564
imp 43565 89
imp 43556 43566
imp 43567 89
imp 43568 89
imp 833 43569
imp 43570 89
= 184 2304
imp 43572 89
all 43573
imp 43574 89
+ 2309 17
= 142 43576
imp 43577 89
all 43578
imp 43579 89
imp 43580 89
imp 43575 43581
imp 43582 89
imp 2241 1688
imp 43584 2261
imp 43585 89
imp 1671 43586
imp 1656 43587
imp 2204 43588
all 43589
all 43590
all 43591
imp 43592 89
imp 43583 43593
imp 43594 89
imp 43595 89
imp 1626 43596
imp 43597 89
imp 7326 1723
imp 43599 89
imp 43600 1731
imp 43601 89
imp 31872 43602
= 12878 17
imp 43604 89
all 43605
imp 43606 89
= 14903 17
imp 43608 89
all 43609
imp 43610 89
imp 31872 43611
imp 43612 89
imp 43607 43613
imp 43614 89
imp 43603 43615
imp 43598 43616
imp 43571 43617
all 43618
= 8001 40138
imp 43620 89
all 43621
imp 43622 89
+ 40143 865
= 549 43624
imp 43625 89
all 43626
imp 43627 89
imp 43628 89
imp 43623 43629
imp 43630 89
imp 2076 2257
imp 43632 2096
imp 43633 89
imp 1552 43634
imp 1536 43635
imp 2068 43636
all 43637
all 43638
all 43639
imp 43640 89
imp 43631 43641
imp 43642 89
imp 43643 89
imp 1501 43644
imp 43645 89
= 394 1619
imp 43647 89
all 43648
imp 43649 89
imp 43650 89
imp 1617 43651
imp 43652 89
* 2047 127
s 43654
= 184 43655
imp 43656 89
all 43657
imp 43658 89
* 1 43655
+ 43660 17
= 394 43661
imp 43662 89
all 43663
imp 43664 89
imp 43665 89
imp 43659 43666
imp 43667 89
= 720 1649
imp 43669 89
all 43670
imp 43671 89
imp 43672 89
imp 1647 43673
imp 43674 89
= 720 1664
imp 43676 89
all 43677
imp 43678 89
imp 43679 89
imp 1662 43680
imp 43681 89
= 1004 2064
imp 43683 89
imp 1002 43684
imp 43685 89
imp 43686 89
all 43687
imp 43688 89
imp 389 43689
imp 43690 89
imp 1575 43691
imp 43692 89
imp 43693 1588
imp 43694 89
imp 43695 89
all 43696
imp 43697 89
imp 2076 43698
imp 43699 2096
imp 43700 89
imp 43682 43701
imp 43675 43702
imp 2068 43703
all 43704
all 43705
all 43706
imp 43707 89
imp 43668 43708
imp 43709 89
imp 43710 89
imp 43653 43711
imp 43712 89
= 7 2046
imp 43714 89
all 43715
imp 43716 89
= 59 2184
imp 43718 89
all 43719
imp 43720 89
imp 43721 89
imp 1996 43722
imp 43723 89
imp 43717 43724
= 8001 17
imp 43726 89
all 43727
imp 43728 89
imp 43717 43729
imp 43730 89
imp 14512 43731
imp 43732 89
imp 43725 43733
imp 43713 43734
imp 43646 43735
all 43736
all 43737
= 2473 40196
imp 43739 89
all 43740
imp 43741 89
+ 40201 887
= 720 43743
imp 43744 89
all 43745
imp 43746 89
imp 43747 89
imp 43742 43748
imp 43749 89
= 695 2318
imp 43751 89
all 43752
imp 43753 89
= 2378 127
imp 43755 89
all 43756
imp 43757 89
imp 43758 1571
imp 43759 89
= 1004 2069
imp 43761 89
imp 1002 43762
imp 43763 89
imp 43764 89
all 43765
imp 43766 89
imp 389 43767
imp 43768 89
imp 1575 43769
imp 43770 89
imp 43771 1588
imp 43772 89
imp 43773 89
all 43774
imp 43775 89
imp 43760 43776
imp 43760 89
imp 43778 1459
imp 43779 89
imp 43777 43780
imp 43781 89
imp 9160 43782
imp 9145 43783
imp 43754 43784
all 43785
all 43786
all 43787
imp 43788 89
imp 43750 43789
imp 43790 89
imp 43791 89
imp 818 43792
imp 43793 89
* 24147 127
s 43795
= 184 43796
imp 43797 89
all 43798
imp 43799 89
* 1 43796
+ 43801 17
= 142 43802
imp 43803 89
all 43804
imp 43805 89
imp 43806 89
imp 43800 43807
imp 43808 89
= 1004 2318
imp 43810 89
imp 1002 43811
imp 43812 89
imp 43813 89
all 43814
imp 43815 89
imp 389 43816
imp 43817 89
imp 1575 43818
imp 43819 89
imp 43820 1588
imp 43821 89
imp 43822 89
all 43823
imp 43824 89
imp 43760 43825
imp 43826 43780
imp 43827 89
imp 1671 43828
imp 1656 43829
imp 43754 43830
all 43831
all 43832
all 43833
imp 43834 89
imp 43809 43835
imp 43836 89
imp 43837 89
imp 1626 43838
imp 43839 89
= 7 3877
imp 43841 89
all 43842
imp 43843 89
imp 7612 1723
imp 43845 89
= 59 2046
imp 43847 89
all 43848
imp 43849 89
imp 43850 89
imp 43846 43851
imp 43852 89
imp 43844 43853
= 2473 17
imp 43855 89
all 43856
imp 43857 89
imp 43844 43858
imp 43859 89
imp 29516 43860
imp 43861 89
imp 43854 43862
imp 43840 43863
imp 43794 43864
all 43865
all 43866
all 43867
= 864 40255
imp 43869 89
all 43870
imp 43871 89
+ 40260 394
= 865 43873
imp 43874 89
all 43875
imp 43876 89
imp 43877 89
imp 43872 43878
imp 43879 89
= 695 15485
imp 43881 89
all 43882
imp 43883 89
= 6079 127
imp 43885 89
all 43886
imp 43887 89
imp 43888 1571
imp 43889 89
= 1004 2377
imp 43891 89
imp 1002 43892
imp 43893 89
imp 43894 89
all 43895
imp 43896 89
imp 389 43897
imp 43898 89
imp 1575 43899
imp 43900 89
imp 43901 1588
imp 43902 89
imp 43903 89
all 43904
imp 43905 89
imp 43890 43906
imp 43890 89
imp 43908 1459
imp 43909 89
imp 43907 43910
imp 43911 89
imp 2234 43912
imp 2219 43913
imp 43884 43914
all 43915
all 43916
all 43917
imp 43918 89
imp 43880 43919
imp 43920 89
imp 43921 89
imp 2182 43922
imp 43923 89
= 184 2668
imp 43925 89
all 43926
imp 43927 89
+ 2673 17
= 142 43929
imp 43930 89
all 43931
imp 43932 89
imp 43933 89
imp 43928 43934
imp 43935 89
= 1004 15485
imp 43937 89
imp 1002 43938
imp 43939 89
imp 43940 89
all 43941
imp 43942 89
imp 389 43943
imp 43944 89
imp 1575 43945
imp 43946 89
imp 43947 1588
imp 43948 89
imp 43949 89
all 43950
imp 43951 89
imp 43890 43952
imp 43953 43910
imp 43954 89
imp 1671 43955
imp 1656 43956
imp 43884 43957
all 43958
all 43959
all 43960
imp 43961 89
imp 43936 43962
imp 43963 89
imp 43964 89
imp 1626 43965
imp 43966 89
= 7 1672
imp 43968 89
all 43969
imp 43970 89
= 59 3877
imp 43972 89
all 43973
imp 43974 89
imp 43975 89
imp 13285 43976
imp 43977 89
imp 43971 43978
imp 43971 1743
imp 43980 89
imp 1739 43981
imp 43982 89
imp 43979 43983
imp 43967 43984
imp 43924 43985
all 43986
all 43987
all 43988
all 43989
= 887 1494
imp 43991 89
all 43992
imp 43993 89
imp 43994 89
imp 1492 43995
imp 43996 89
* 42734 542
s 43998
= 864 43999
imp 44000 89
all 44001
imp 44002 89
* 1 43999
+ 44004 394
= 887 44005
imp 44006 89
all 44007
imp 44008 89
imp 44009 89
imp 44003 44010
imp 44011 89
= 877 1529
imp 44013 89
all 44014
imp 44015 89
imp 44016 89
imp 1527 44017
imp 44018 89
= 877 1545
imp 44020 89
all 44021
imp 44022 89
imp 44023 89
imp 1543 44024
imp 44025 89
= 1004 2588
imp 44027 89
imp 1002 44028
imp 44029 89
imp 44030 89
all 44031
imp 44032 89
imp 389 44033
imp 44034 89
imp 1575 44035
imp 44036 89
imp 44037 1588
imp 44038 89
imp 44039 89
all 44040
imp 44041 89
imp 42759 44042
imp 44043 42779
imp 44044 89
imp 44026 44045
imp 44019 44046
imp 42753 44047
all 44048
all 44049
all 44050
imp 44051 89
imp 44012 44052
imp 44053 89
imp 44054 89
imp 43997 44055
imp 44056 89
* 42734 127
s 44058
= 184 44059
imp 44060 89
all 44061
imp 44062 89
* 1 44059
+ 44064 17
= 142 44065
imp 44066 89
all 44067
imp 44068 89
imp 44069 89
imp 44063 44070
imp 44071 89
= 1004 2589
imp 44073 89
imp 1002 44074
imp 44075 89
imp 44076 89
all 44077
imp 44078 89
imp 389 44079
imp 44080 89
imp 1575 44081
imp 44082 89
imp 44083 1588
imp 44084 89
imp 44085 89
all 44086
imp 44087 89
imp 42759 44088
imp 44089 42779
imp 44090 89
imp 1671 44091
imp 1656 44092
imp 42753 44093
all 44094
all 44095
all 44096
imp 44097 89
imp 44072 44098
imp 44099 89
imp 44100 89
imp 1626 44101
imp 44102 89
= 7 2064
imp 44104 89
all 44105
imp 44106 89
= 59 1672
imp 44108 89
all 44109
imp 44110 89
imp 44111 89
imp 13587 44112
imp 44113 89
imp 44107 44114
imp 44107 1743
imp 44116 89
imp 1739 44117
imp 44118 89
imp 44115 44119
imp 44103 44120
imp 44057 44121
all 44122
all 44123
all 44124
all 44125
all 44126
* 38761 542
s 44128
= 864 44129
imp 44130 89
all 44131
imp 44132 89
* 1 44129
+ 44134 394
= 549 44135
imp 44136 89
all 44137
imp 44138 89
imp 44139 89
imp 44133 44140
imp 44141 89
= 1004 2523
imp 44143 89
imp 1002 44144
imp 44145 89
imp 44146 89
all 44147
imp 44148 89
imp 389 44149
imp 44150 89
imp 1575 44151
imp 44152 89
imp 44153 1588
imp 44154 89
imp 44155 89
all 44156
imp 44157 89
imp 38786 44158
imp 44159 38806
imp 44160 89
imp 1552 44161
imp 1536 44162
imp 38780 44163
all 44164
all 44165
all 44166
imp 44167 89
imp 44142 44168
imp 44169 89
imp 44170 89
imp 1501 44171
imp 44172 89
* 38761 127
s 44174
= 184 44175
imp 44176 89
all 44177
imp 44178 89
* 1 44175
+ 44180 17
= 142 44181
imp 44182 89
all 44183
imp 44184 89
imp 44185 89
imp 44179 44186
imp 44187 89
= 1004 2682
imp 44189 89
imp 1002 44190
imp 44191 89
imp 44192 89
all 44193
imp 44194 89
imp 389 44195
imp 44196 89
imp 1575 44197
imp 44198 89
imp 44199 1588
imp 44200 89
imp 44201 89
all 44202
imp 44203 89
imp 38786 44204
imp 44205 38806
imp 44206 89
imp 1671 44207
imp 1656 44208
imp 38780 44209
all 44210
all 44211
all 44212
imp 44213 89
imp 44188 44214
imp 44215 89
imp 44216 89
imp 1626 44217
imp 44218 89
= 7 2318
imp 44220 89
all 44221
imp 44222 89
= 59 2064
imp 44224 89
all 44225
imp 44226 89
imp 44227 89
imp 13643 44228
imp 44229 89
imp 44223 44230
imp 44223 1743
imp 44232 89
imp 1739 44233
imp 44234 89
imp 44231 44235
imp 44219 44236
imp 44173 44237
all 44238
all 44239
all 44240
all 44241
all 44242
all 44243
imp 38851 38802
imp 44245 38871
imp 44246 89
imp 1552 44247
imp 1536 44248
imp 1521 44249
all 44250
all 44251
all 44252
imp 44253 89
imp 1517 44254
imp 44255 89
imp 44256 89
imp 1501 44257
imp 44258 89
= 1004 4924
imp 44260 89
imp 1002 44261
imp 44262 89
imp 44263 89
all 44264
imp 44265 89
imp 389 44266
imp 44267 89
imp 1575 44268
imp 44269 89
imp 44270 1588
imp 44271 89
imp 44272 89
all 44273
imp 44274 89
imp 38851 44275
imp 44276 38871
imp 44277 89
imp 1671 44278
imp 1656 44279
imp 1521 44280
all 44281
all 44282
all 44283
imp 44284 89
imp 1641 44285
imp 44286 89
imp 44287 89
imp 1626 44288
imp 44289 89
= 59 2318
imp 44291 89
all 44292
imp 44293 89
imp 44294 89
imp 13673 44295
imp 44296 89
imp 1707 44297
imp 44298 1747
imp 44290 44299
imp 44259 44300
all 44301
all 44302
all 44303
all 44304
all 44305
all 44306
all 44307
imp 2619 1593
imp 44309 2623
imp 44310 89
imp 1552 44311
imp 1536 44312
imp 1521 44313
all 44314
all 44315
all 44316
imp 44317 89
imp 1517 44318
imp 44319 89
imp 44320 89
imp 1501 44321
imp 44322 89
imp 2619 1688
imp 44324 2623
imp 44325 89
imp 1671 44326
imp 1656 44327
imp 1521 44328
all 44329
all 44330
all 44331
imp 44332 89
imp 1641 44333
imp 44334 89
imp 44335 89
imp 1626 44336
imp 44337 89
imp 2530 1731
imp 44339 89
imp 1707 44340
imp 44341 1747
imp 44338 44342
imp 44323 44343
all 44344
all 44345
all 44346
all 44347
all 44348
all 44349
all 44350
all 44351
spec 1759 720 6058
spec 44352 542 44353
spec 44308 1940 44354
spec 44244 127 44355
spec 44127 17 44356
spec 43990 394 44357
spec 43868 5 44358
spec 43738 1 44359
spec 43619 142 44360
spec 43544 1940 44361
mp 43467 44362 6058
mp 43369 44363 6058
spec 196 1940 6058
mp 43407 44365 6058
intro 44366
dne 44367
intro 44368
mp 43437 44364 44369
mp 43393 6058 6058
intro 44371
intro 44372
mp 43410 44370 44373
intro 44374
dne 44375
mp 43393 6058 44376
= 2183 2304
imp 44378 89
all 44379
imp 44380 89
+ 2309 549
= 142 44382
imp 44383 89
all 44384
imp 44385 89
imp 44386 89
imp 44381 44387
imp 44388 89
imp 44389 43593
imp 44390 89
imp 44391 89
imp 1626 44392
imp 44393 89
= 12878 549
imp 44395 89
all 44396
imp 44397 89
= 14903 549
imp 44399 89
all 44400
imp 44401 89
imp 31872 44402
imp 44403 89
imp 44398 44404
imp 44405 89
imp 43603 44406
imp 44394 44407
imp 43571 44408
= 184 40153
imp 44410 89
all 44411
imp 44412 89
+ 40158 17
= 394 44414
imp 44415 89
all 44416
imp 44417 89
imp 44418 89
imp 44413 44419
imp 44420 89
imp 8622 43701
imp 3998 44422
imp 2068 44423
all 44424
all 44425
all 44426
imp 44427 89
imp 44421 44428
imp 44429 89
imp 44430 89
imp 4026 44431
imp 44432 89
imp 44433 43734
imp 43646 44434
all 44435
= 542 1619
imp 44437 89
all 44438
imp 44439 89
imp 44440 89
imp 1617 44441
imp 44442 89
= 542 43802
imp 44444 89
all 44445
imp 44446 89
imp 44447 89
imp 43800 44448
imp 44449 89
= 865 1649
imp 44451 89
all 44452
imp 44453 89
imp 44454 89
imp 1647 44455
imp 44456 89
= 865 1664
imp 44458 89
all 44459
imp 44460 89
imp 44461 89
imp 1662 44462
imp 44463 89
imp 44464 43828
imp 44457 44465
imp 43754 44466
all 44467
all 44468
all 44469
imp 44470 89
imp 44450 44471
imp 44472 89
imp 44473 89
imp 44443 44474
imp 44475 89
imp 44476 43863
imp 43794 44477
all 44478
all 44479
= 3876 40255
imp 44481 89
all 44482
imp 44483 89
+ 40260 894
= 865 44485
imp 44486 89
all 44487
imp 44488 89
imp 44489 89
imp 44484 44490
imp 44491 89
imp 44492 43919
imp 44493 89
imp 44494 89
imp 2182 44495
imp 44496 89
= 6115 17
imp 44498 89
all 44499
imp 44500 89
= 3876 17
imp 44502 89
all 44503
imp 44504 89
imp 43971 44505
imp 44506 89
imp 44501 44507
imp 44508 89
imp 43979 44509
imp 43967 44510
imp 44497 44511
all 44512
all 44513
all 44514
* 42734 865
s 44516
= 864 44517
imp 44518 89
all 44519
imp 44520 89
* 1 44517
+ 44522 394
= 887 44523
imp 44524 89
all 44525
imp 44526 89
imp 44527 89
imp 44521 44528
imp 44529 89
= 7 23021
imp 44531 89
all 44532
imp 44533 89
+ 23026 5
= 877 44535
imp 44536 89
all 44537
imp 44538 89
imp 44539 89
imp 44534 44540
imp 44541 89
imp 44542 44045
imp 17619 44543
imp 42753 44544
all 44545
all 44546
all 44547
imp 44548 89
imp 44530 44549
imp 44550 89
imp 44551 89
imp 4627 44552
imp 44553 89
imp 44554 44121
all 44555
all 44556
all 44557
all 44558
= 894 1494
imp 44560 89
all 44561
imp 44562 89
imp 44563 89
imp 1492 44564
imp 44565 89
= 894 44135
imp 44567 89
all 44568
imp 44569 89
imp 44570 89
imp 44133 44571
imp 44572 89
= 2063 1529
imp 44574 89
all 44575
imp 44576 89
imp 44577 89
imp 1527 44578
imp 44579 89
= 2063 1545
imp 44581 89
all 44582
imp 44583 89
imp 44584 89
imp 1543 44585
imp 44586 89
imp 44587 44161
imp 44580 44588
imp 38780 44589
all 44590
all 44591
all 44592
imp 44593 89
imp 44573 44594
imp 44595 89
imp 44596 89
imp 44566 44597
imp 44598 89
imp 44599 44237
all 44600
all 44601
all 44602
all 44603
all 44604
= 864 39038
imp 44606 89
all 44607
imp 44608 89
+ 39043 394
= 549 44610
imp 44611 89
all 44612
imp 44613 89
imp 44614 89
imp 44609 44615
imp 44616 89
imp 38845 44249
all 44618
all 44619
all 44620
imp 44621 89
imp 44617 44622
imp 44623 89
imp 44624 89
imp 1501 44625
imp 44626 89
* 38826 127
s 44628
= 184 44629
imp 44630 89
all 44631
imp 44632 89
* 1 44629
+ 44634 17
= 142 44635
imp 44636 89
all 44637
imp 44638 89
imp 44639 89
imp 44633 44640
imp 44641 89
imp 38845 44280
all 44643
all 44644
all 44645
imp 44646 89
imp 44642 44647
imp 44648 89
imp 44649 89
imp 1626 44650
imp 44651 89
= 7 15485
imp 44653 89
all 44654
imp 44655 89
imp 44656 44297
imp 44656 1743
imp 44658 89
imp 1739 44659
imp 44660 89
imp 44657 44661
imp 44652 44662
imp 44627 44663
all 44664
all 44665
all 44666
all 44667
all 44668
all 44669
imp 2619 38867
imp 44671 2623
imp 44672 89
imp 1552 44673
imp 1536 44674
imp 1521 44675
all 44676
all 44677
all 44678
imp 44679 89
imp 1517 44680
imp 44681 89
imp 44682 89
imp 1501 44683
imp 44684 89
= 1004 2607
imp 44686 89
imp 1002 44687
imp 44688 89
imp 44689 89
all 44690
imp 44691 89
imp 389 44692
imp 44693 89
imp 1575 44694
imp 44695 89
imp 44696 1588
imp 44697 89
imp 44698 89
all 44699
imp 44700 89
imp 2619 44701
imp 44702 2623
imp 44703 89
imp 1671 44704
imp 1656 44705
imp 1521 44706
all 44707
all 44708
all 44709
imp 44710 89
imp 1641 44711
imp 44712 89
imp 44713 89
imp 1626 44714
imp 44715 89
= 59 15485
imp 44717 89
all 44718
imp 44719 89
imp 44720 89
imp 2530 44721
imp 44722 89
imp 1707 44723
imp 44724 1747
imp 44716 44725
imp 44685 44726
all 44727
all 44728
all 44729
all 44730
all 44731
all 44732
all 44733
imp 38018 1593
imp 44735 38022
imp 44736 89
imp 1552 44737
imp 1536 44738
imp 1521 44739
all 44740
all 44741
all 44742
imp 44743 89
imp 1517 44744
imp 44745 89
imp 44746 89
imp 1501 44747
imp 44748 89
imp 38018 1688
imp 44750 38022
imp 44751 89
imp 1671 44752
imp 1656 44753
imp 1521 44754
all 44755
all 44756
all 44757
imp 44758 89
imp 1641 44759
imp 44760 89
imp 44761 89
imp 1626 44762
imp 44763 89
imp 37950 1731
imp 44765 89
imp 1707 44766
imp 44767 1747
imp 44764 44768
imp 44749 44769
all 44770
all 44771
all 44772
all 44773
all 44774
all 44775
all 44776
all 44777
spec 1759 865 6058
spec 44778 549 44779
spec 44734 1502 44780
spec 44670 142 44781
spec 44605 127 44782
spec 44559 542 44783
spec 44515 17 44784
spec 44480 5 44785
spec 44436 394 44786
spec 44409 1 44787
mp 43498 44788 6058
mp 43528 44789 6058
mp 1725 6058 6058
mp 13647 44791 6058
intro 44792
intro 44793
mp 43529 44790 44794
mp 43538 6058 6058
intro 44796
intro 44797
mp 43540 44795 44798
intro 44799
dne 44800
imp 20899 201
imp 23289 44802
spec 14090 1502 14091
spec 44803 1502 44804
spec 190 1 6058
spec 189 720 44806
= 14903 865
imp 44808 89
all 44809
imp 44810 89
= 8 1502
imp 44812 89
all 44813
imp 44814 89
= 25 1726
imp 44816 89
all 44817
imp 44818 89
imp 20696 123
imp 44819 44820
spec 140 1 6058
spec 139 1940 44822
spec 44821 720 44823
= 1940 0
imp 44825 89
spec 1211 1940 24681
mp 13647 44827 6058
= 0 1940
= 246 1502
imp 44830 89
all 44831
imp 44832 89
spec 14161 1940 14162
spec 250 549 6058
mp 44833 44834 44835
refl 1940
law 44837
subst 43419 1940 0 6058 44838
mp 44829 44836 44839
intro 44840
mp 44826 44828 44841
mp 44815 44824 44842
mp 44811 44843 6058
mp 3922 44807 44844
mp 31847 44805 44845
spec 107 1502 6058
mp 33048 44846 44847
mp 31847 44801 44848
intro 44849
mp 13647 6058 6058
intro 44851
intro 44852
mp 43394 6058 44853
intro 44854
dne 44855
mp 13647 44850 44856
intro 44857
intro 44791
intro 44859
mp 43394 6058 44860
intro 44861
dne 44862
mp 1725 44858 44863
intro 44864
mp 43395 44865 6058
mp 43537 6058 44866
intro 44867
gen 44868
mp 43397 6058 44869
intro 44870
dne 44871
intro 44872
mp 43399 44377 44873
intro 44874
mp 43402 6058 44875
intro 44876
gen 44877
mp 43371 6058 44878
intro 44879
dne 44880
mp 43389 6058 44881
intro 44882
gen 44883
mp 43374 6058 44884
intro 44885
dne 44886
mp 43333 6058 44887
intro 44888
gen 44889
mp 1857 6058 44890
intro 44891
dne 44892
mp 43322 6058 44893
intro 44894
gen 44895
mp 1860 6058 44896
intro 44897
dne 44898
intro 44899
intro 44900
intro 44901
gen 44902
gen 44903
gen 44904
gen 44905
gen 44906
mp 1939 43306 44907
intro 44908
= 592 8348
imp 44910 89
all 44911
imp 44912 89
+ 8353 142
= 870 44914
imp 44915 89
all 44916
imp 44917 89
imp 44918 89
imp 44913 44919
imp 44920 89
= 184 8378
imp 44922 89
all 44923
imp 44924 89
+ 8383 17
= 870 44926
imp 44927 89
all 44928
imp 44929 89
imp 44930 89
imp 44925 44931
imp 44932 89
imp 2376 953
imp 44933 44934
imp 2349 44935
imp 44921 44936
imp 3730 44937
all 44938
all 44939
all 44940
all 44941
all 44942
= 3230 12905
imp 44944 89
all 44945
imp 44946 89
+ 12910 542
= 720 44948
imp 44949 89
all 44950
imp 44951 89
imp 44952 89
imp 44947 44953
imp 44954 89
= 695 12920
imp 44956 89
all 44957
imp 44958 89
+ 12925 127
= 394 44960
imp 44961 89
all 44962
imp 44963 89
imp 44964 89
imp 44959 44965
imp 44966 89
= 864 2063
imp 44968 89
all 44969
imp 44970 89
imp 4108 953
imp 919 44972
imp 18755 44973
imp 886 44974
imp 44971 44975
all 44976
all 44977
all 44978
all 44979
all 44980
imp 3585 27600
imp 44982 89
imp 27968 44983
imp 44984 89
imp 44981 44985
imp 44967 44986
imp 44955 44987
imp 4026 44988
imp 818 44989
* 2184 720
s 44991
= 2183 44992
imp 44993 89
all 44994
imp 44995 89
* 1 44992
+ 44997 549
= 865 44998
imp 44999 89
all 45000
imp 45001 89
imp 45002 89
imp 44996 45003
imp 45004 89
= 864 2069
imp 45006 89
all 45007
imp 45008 89
imp 8376 954
imp 903 45010
imp 8346 45011
imp 45009 45012
all 45013
all 45014
all 45015
all 45016
all 45017
imp 3950 30376
imp 45019 89
imp 13409 45020
imp 45021 89
imp 45018 45022
imp 34051 45023
imp 45005 45024
imp 833 45025
imp 2182 45026
all 45027
* 2046 865
s 45029
= 695 45030
imp 45031 89
all 45032
imp 45033 89
* 1 45030
+ 45035 127
= 887 45036
imp 45037 89
all 45038
imp 45039 89
imp 45040 89
imp 45034 45041
imp 45042 89
* 2046 542
s 45044
= 184 45045
imp 45046 89
all 45047
imp 45048 89
* 1 45045
+ 45050 17
= 549 45051
imp 45052 89
all 45053
imp 45054 89
imp 45055 89
imp 45049 45056
imp 45057 89
= 864 2377
imp 45059 89
all 45060
imp 45061 89
imp 8391 953
imp 8537 45063
imp 8361 45064
imp 3745 45065
imp 45062 45066
all 45067
all 45068
all 45069
all 45070
all 45071
imp 3926 971
imp 45073 89
imp 132 45074
imp 45075 89
imp 45072 45076
imp 45058 45077
imp 45043 45078
imp 1501 45079
imp 4627 45080
all 45081
all 45082
= 695 32510
imp 45084 89
all 45085
imp 45086 89
+ 32515 127
= 894 45088
imp 45089 89
all 45090
imp 45091 89
imp 45092 89
imp 45087 45093
imp 45094 89
= 184 835
imp 45096 89
all 45097
imp 45098 89
+ 840 17
= 720 45100
imp 45101 89
all 45102
imp 45103 89
imp 45104 89
imp 45099 45105
imp 45106 89
imp 8549 953
imp 8746 45108
imp 4673 45109
imp 8724 45110
imp 869 45111
all 45112
all 45113
all 45114
all 45115
all 45116
imp 45117 975
imp 45107 45118
imp 45095 45119
imp 818 45120
imp 21623 45121
all 45122
all 45123
all 45124
= 865 826
imp 45126 89
all 45127
imp 45128 89
imp 45129 89
imp 824 45130
imp 45131 89
= 695 32781
imp 45133 89
all 45134
imp 45135 89
+ 32786 127
= 870 45137
imp 45138 89
all 45139
imp 45140 89
imp 45141 89
imp 45136 45142
imp 45143 89
= 865 856
imp 45145 89
all 45146
imp 45147 89
imp 45148 89
imp 854 45149
imp 45150 89
= 2063 896
imp 45152 89
all 45153
imp 45154 89
imp 45155 89
imp 893 45156
imp 45157 89
= 2063 927
imp 45159 89
all 45160
imp 45161 89
imp 45162 89
imp 925 45163
imp 45164 89
imp 45165 953
imp 8919 45166
imp 45158 45167
imp 8904 45168
imp 869 45169
all 45170
all 45171
all 45172
all 45173
all 45174
imp 45175 975
imp 45151 45176
imp 45144 45177
imp 45132 45178
imp 2472 45179
all 45180
all 45181
all 45182
all 45183
imp 41235 954
imp 903 45185
imp 41223 45186
imp 869 45187
all 45188
all 45189
all 45190
all 45191
all 45192
imp 45193 975
imp 863 45194
imp 40312 45195
imp 833 45196
imp 6391 45197
all 45198
all 45199
all 45200
all 45201
all 45202
= 2063 811
imp 45204 89
all 45205
imp 45206 89
imp 45207 89
imp 809 45208
imp 45209 89
= 2063 841
imp 45211 89
all 45212
imp 45213 89
imp 45214 89
imp 839 45215
imp 45216 89
= 2687 879
imp 45218 89
all 45219
imp 45220 89
imp 45221 89
imp 876 45222
imp 45223 89
= 2687 912
imp 45225 89
all 45226
imp 45227 89
imp 45228 89
imp 910 45229
imp 45230 89
imp 45231 954
imp 903 45232
imp 45224 45233
imp 869 45234
all 45235
all 45236
all 45237
all 45238
all 45239
imp 45240 975
imp 863 45241
imp 45217 45242
imp 833 45243
imp 45210 45244
all 45245
all 45246
all 45247
all 45248
all 45249
all 45250
spec 987 542 6058
spec 45251 394 45252
spec 45203 127 45253
spec 45184 17 45254
spec 45125 549 45255
spec 45083 142 45256
spec 45028 5 45257
spec 44990 1 45258
mp 1501 45259 6058
mp 1626 45260 6058
mp 1517 45261 6058
mp 1641 45262 6058
= 2070 394
imp 45264 89
all 45265
imp 45266 89
imp 45267 2398
imp 45268 89
imp 45269 89
= 17 14655
= 5 128
= 394 542
imp 45273 259
imp 45274 89
imp 112 45275
imp 45276 89
imp 45277 89
imp 45272 45278
imp 45279 89
imp 45280 89
imp 45271 45281
imp 45282 89
imp 45283 89
all 45284
imp 45285 89
spec 951 0 6058
= 5 14653
= 1 13509
= 2 0
imp 45290 89
all 45291
imp 45292 89
= 142 394
= 246 0
imp 45295 89
all 45296
imp 45297 89
imp 45294 45298
imp 45299 89
imp 45293 45300
imp 45301 89
imp 45302 89
imp 45289 45303
imp 45304 89
imp 45305 89
imp 45288 45306
imp 45307 89
spec 45284 0 6058
= 1 14655
refl 14653
law 45311
subst 45310 14653 127 14659 45312
imp 25752 206
+ 1377 1
= 45315 2069
imp 45316 89
imp 14531 45317
imp 45318 89
imp 45319 89
all 45320
imp 45321 89
imp 26178 45322
imp 45323 89
imp 45314 45324
imp 45325 89
imp 936 89
imp 45326 45327
imp 45328 89
imp 45329 89
all 45330
imp 45331 89
imp 45269 45332
imp 45270 1346
imp 45334 89
imp 45333 45335
= 3230 2063
imp 45337 89
all 45338
imp 45339 89
= 864 32857
imp 45341 89
all 45342
imp 45343 89
+ 32862 394
= 877 45345
imp 45346 89
all 45347
imp 45348 89
imp 45349 89
imp 45344 45350
imp 45351 89
* 1781 870
s 45353
= 7 45354
imp 45355 89
all 45356
imp 45357 89
* 1 45354
+ 45359 5
= 877 45360
imp 45361 89
all 45362
imp 45363 89
imp 45364 89
imp 45358 45365
imp 45366 89
= 2378 542
imp 45368 89
all 45369
imp 45370 89
= 1559 542
imp 45372 89
all 45373
imp 45374 89
imp 1564 14539
imp 24782 45376
all 45377
imp 45378 89
imp 45375 45379
imp 45380 89
imp 45381 89
imp 45371 45382
imp 45383 89
imp 26211 206
= 40691 2377
imp 45386 89
imp 1707 45387
imp 45388 89
imp 45389 89
all 45390
imp 45391 89
imp 4002 45392
imp 45393 89
imp 45385 45394
imp 45395 89
= 5 1735
imp 45397 89
imp 45396 45398
imp 45399 89
imp 45400 89
all 45401
imp 45402 89
imp 45384 45403
imp 45384 89
imp 45405 3536
imp 45406 89
imp 45404 45407
imp 45408 89
imp 45367 45409
imp 45352 45410
imp 45340 45411
= 184 32880
imp 45413 89
all 45414
imp 45415 89
+ 32885 17
= 2063 45417
imp 45418 89
all 45419
imp 45420 89
imp 45421 89
imp 45416 45422
imp 45423 89
* 3283 877
s 45425
= 7 45426
imp 45427 89
all 45428
imp 45429 89
* 1 45426
+ 45431 5
= 2063 45432
imp 45433 89
all 45434
imp 45435 89
imp 45436 89
imp 45430 45437
imp 45438 89
= 6079 549
imp 45440 89
all 45441
imp 45442 89
imp 45443 40678
imp 45444 89
= 41266 2588
imp 45446 89
imp 3585 45447
imp 45448 89
imp 45449 89
all 45450
imp 45451 89
imp 14343 45452
imp 45453 89
imp 41265 45454
imp 45455 89
imp 45456 1588
imp 45457 89
imp 45458 89
all 45459
imp 45460 89
imp 45445 45461
imp 45445 89
imp 45463 1459
imp 45464 89
imp 45462 45465
imp 45466 89
imp 45439 45467
imp 45424 45468
imp 30458 45469
all 45470
imp 42759 44158
imp 45472 42779
imp 45473 89
imp 2522 45474
imp 2507 45475
imp 2492 45476
all 45477
all 45478
spec 45479 142 6058
spec 45471 127 45480
spec 45412 5 45481
mp 3730 45482 6058
mp 44921 45483 6058
mp 44933 45484 6058
mp 45334 6058 6058
intro 45486
intro 45487
mp 45336 45485 45488
intro 45489
dne 45490
mp 45270 45491 6058
subst 1010 127 14653 45313 45492
mp 45288 6058 45493
= 1 14653
refl 13509
law 45496
subst 45495 13509 17 31404 45497
= 45315 2318
imp 45499 89
imp 14531 45500
imp 45501 89
imp 45502 89
all 45503
imp 45504 89
imp 26178 45505
imp 45506 89
imp 45314 45507
imp 45508 89
imp 45272 89
imp 45509 45510
imp 45511 89
imp 45512 89
all 45513
imp 45514 89
imp 45269 45515
imp 45270 1174
imp 45517 89
imp 45516 45518
* 1781 865
s 45520
= 7 45521
imp 45522 89
all 45523
imp 45524 89
* 1 45521
+ 45526 5
= 887 45527
imp 45528 89
all 45529
imp 45530 89
imp 45531 89
imp 45525 45532
imp 45533 89
= 40691 15485
imp 45535 89
imp 1707 45536
imp 45537 89
imp 45538 89
all 45539
imp 45540 89
imp 4002 45541
imp 45542 89
imp 45385 45543
imp 45544 89
imp 45545 41334
imp 45546 89
imp 45547 89
all 45548
imp 45549 89
imp 45384 45550
imp 45405 1147
imp 45552 89
imp 45551 45553
imp 45554 89
imp 45534 45555
imp 32626 45556
imp 45340 45557
= 184 30115
imp 45559 89
all 45560
imp 45561 89
+ 30120 17
= 894 45563
imp 45564 89
all 45565
imp 45566 89
imp 45567 89
imp 45562 45568
imp 45569 89
= 7 40875
imp 45571 89
all 45572
imp 45573 89
+ 40880 5
= 894 45575
imp 45576 89
all 45577
imp 45578 89
imp 45579 89
imp 45574 45580
imp 45581 89
= 41266 2589
imp 45583 89
imp 3585 45584
imp 45585 89
imp 45586 89
all 45587
imp 45588 89
imp 14343 45589
imp 45590 89
imp 41265 45591
imp 45592 89
imp 45593 1588
imp 45594 89
imp 45595 89
all 45596
imp 45597 89
imp 45445 45598
imp 45599 45465
imp 45600 89
imp 45582 45601
imp 45570 45602
imp 30458 45603
all 45604
imp 42759 44204
imp 45606 42779
imp 45607 89
imp 2234 45608
imp 2219 45609
imp 2492 45610
all 45611
all 45612
spec 45613 142 6058
spec 45605 17 45614
spec 45558 1 45615
mp 3730 45616 6058
mp 2349 45617 6058
mp 2376 45618 6058
mp 45517 6058 6058
intro 45620
intro 45621
mp 45519 45619 45622
intro 45623
dne 45624
mp 45270 45625 6058
subst 119 17 13509 45498 45626
mp 45289 6058 45627
spec 107 0 6058
mp 45293 6058 45629
subst 2391 142 394 6058 30352
= 2070 542
imp 45632 89
all 45633
imp 45634 89
imp 45635 45382
imp 45636 89
= 1379 2064
imp 45638 89
all 45639
imp 45640 89
imp 45641 89
imp 45637 45642
subst 13714 142 394 6058 6058
mp 13554 6058 45644
mp 45637 6058 6058
intro 45646
intro 45647
mp 45643 45645 45648
intro 45649
dne 45650
subst 13643 394 142 45631 45651
mp 45269 6058 45652
intro 45653
dne 45654
intro 45655
mp 45299 45630 45656
intro 45657
mp 45302 45628 45658
intro 45659
mp 45305 45494 45660
intro 45661
mp 45308 45309 45662
intro 45663
mp 45286 45287 45664
intro 45665
mp 953 6058 45666
intro 45667
mp 45333 6058 6058
intro 45669
intro 45670
mp 45336 45485 45671
intro 45672
dne 45673
mp 45269 45674 6058
+ 542 5
= 142 45676
= 127 1735
= 549 720
imp 45679 201
imp 45680 89
imp 123 45681
imp 45682 89
imp 45683 89
imp 45678 45684
imp 45685 89
imp 45686 89
imp 45677 45687
imp 45688 89
imp 45689 89
all 45690
imp 45691 89
imp 45692 89
all 45693
imp 45694 89
imp 45545 45327
imp 45696 89
imp 45697 89
all 45698
imp 45699 89
imp 45384 45700
imp 45405 1346
imp 45702 89
imp 45701 45703
= 184 45521
imp 45705 89
all 45706
imp 45707 89
+ 45526 17
= 887 45709
imp 45710 89
all 45711
imp 45712 89
imp 45713 89
imp 45708 45714
imp 45715 89
= 864 30115
imp 45717 89
all 45718
imp 45719 89
+ 30120 394
= 894 45721
imp 45722 89
all 45723
imp 45724 89
imp 45725 89
imp 45720 45726
imp 45727 89
imp 45593 45398
imp 45729 89
imp 45730 89
all 45731
imp 45732 89
imp 45445 45733
imp 45463 3536
imp 45735 89
imp 45734 45736
imp 45737 89
imp 45582 45738
imp 45728 45739
imp 30458 45740
= 2524 720
imp 45742 89
all 45743
imp 45744 89
imp 45745 40950
imp 45746 89
= 41321 2682
imp 45748 89
imp 3950 45749
imp 45750 89
imp 45751 89
all 45752
imp 45753 89
imp 20871 45754
imp 45755 89
imp 41320 45756
imp 45757 89
imp 45758 1588
imp 45759 89
imp 45760 89
all 45761
imp 45762 89
imp 45747 45763
imp 45747 89
imp 45765 1459
imp 45766 89
imp 45764 45767
imp 45768 89
imp 40931 45769
imp 30565 45770
imp 30538 45771
all 45772
imp 38786 44275
imp 45774 38806
imp 45775 89
imp 44542 45776
imp 17619 45777
imp 16861 45778
all 45779
all 45780
spec 45781 394 6058
spec 45773 127 45782
spec 45741 5 45783
mp 45340 45784 6058
mp 32626 45785 6058
mp 45716 45786 6058
mp 45701 6058 6058
intro 45788
intro 45789
mp 45704 45787 45790
intro 45791
dne 45792
mp 45384 45793 6058
+ 549 5
= 394 45795
= 142 1911
= 720 865
imp 45798 201
imp 45799 89
imp 123 45800
imp 45801 89
imp 45802 89
imp 45797 45803
imp 45804 89
imp 45805 89
imp 45796 45806
imp 45807 89
imp 45808 89
all 45809
imp 45810 89
imp 45811 89
all 45812
imp 45813 89
+ 542 17
= 142 45815
imp 45679 3651
imp 45817 89
imp 136 45818
imp 45819 89
imp 45820 89
imp 45678 45821
imp 45822 89
imp 45823 89
imp 45816 45824
imp 45825 89
imp 45826 89
all 45827
imp 45828 89
spec 45812 5 6058
spec 45827 1 6058
mp 935 6058 6058
mp 936 6058 6058
= 14279 15485
imp 45834 89
all 45835
imp 45836 89
imp 45837 89
imp 1010 136
spec 125 5 6058
spec 45839 1 45840
imp 45837 1456
imp 45838 1459
imp 45843 89
imp 45842 45844
imp 26211 1023
= 2439 2377
imp 45847 89
imp 1707 45848
imp 45849 89
imp 45850 89
all 45851
imp 45852 89
imp 4002 45853
imp 45854 89
imp 45846 45855
imp 45856 89
imp 41264 1022
= 6121 2588
imp 45859 89
imp 3585 45860
imp 45861 89
imp 45862 89
all 45863
imp 45864 89
imp 14343 45865
imp 45866 89
imp 45858 45867
imp 45868 89
= 14298 2589
imp 45870 89
all 45871
imp 45872 89
imp 45873 13766
imp 45873 89
imp 45875 1174
imp 45876 89
imp 45874 45877
imp 45878 89
imp 45593 45879
imp 45869 45880
imp 41319 1023
= 6156 2523
imp 45883 89
imp 3950 45884
imp 45885 89
imp 45886 89
all 45887
imp 45888 89
imp 20871 45889
imp 45890 89
imp 45882 45891
imp 45892 89
= 21012 2682
imp 45894 89
all 45895
imp 45896 89
imp 45897 1456
imp 45897 89
imp 45899 1459
imp 45900 89
imp 45898 45901
imp 45902 89
imp 45758 45903
imp 45893 45904
all 45905
= 1025 2687
imp 45907 89
imp 967 45908
imp 45909 89
imp 45910 89
all 45911
imp 45912 89
imp 523 45913
imp 45914 89
imp 1024 45915
imp 45916 89
= 1038 4924
imp 45918 89
imp 967 45919
imp 45920 89
imp 45921 89
all 45922
imp 45923 89
imp 523 45924
imp 45925 89
imp 1037 45926
imp 45927 89
= 268 4924
imp 45929 89
all 45930
imp 45931 89
imp 45932 1456
imp 45932 89
imp 45934 1459
imp 45935 89
imp 45933 45936
imp 45937 89
imp 45928 45938
imp 45917 45939
all 45940
all 45941
spec 1485 2069 6058
spec 45942 542 45943
spec 45906 5 45944
spec 45881 1 45945
mp 45857 45946 6058
mp 45545 45947 6058
mp 45843 6058 6058
intro 45949
intro 45950
mp 45845 45948 45951
intro 45952
dne 45953
mp 45838 45954 6058
subst 1459 1 5 45955 14166
mp 119 45841 45956
mp 123 6058 45957
intro 45958
mp 45842 6058 6058
intro 45960
intro 45961
mp 45845 45948 45962
intro 45963
dne 45964
mp 45837 45965 6058
subst 1459 1 6 45966 14166
subst 136 6 1 45967 28396
mp 123 6058 45968
intro 45969
mp 45838 45959 45970
intro 45971
dne 45972
mp 123 6058 45973
= 59 2589
imp 45975 89
all 45976
imp 45977 89
subst 3389 542 549 6058 41463
= 6079 720
imp 45980 89
all 45981
imp 45982 89
imp 45983 40950
imp 45984 89
= 14298 15485
imp 45986 89
all 45987
imp 45988 89
imp 45989 89
imp 45985 45990
= 14903 2069
imp 45992 89
all 45993
imp 45994 89
subst 13796 542 549 6058 6058
mp 45995 6058 45996
mp 45989 6058 6058
intro 45998
intro 45999
mp 45991 45997 46000
intro 46001
dne 46002
subst 45978 549 542 45979 46003
mp 45837 45965 46004
subst 1459 1 6 46005 14166
spec 107 6 6058
subst 3651 6 1 46006 46007
intro 46008
mp 938 45974 46009
intro 46010
mp 941 45833 46011
intro 46012
mp 944 45832 46013
intro 46014
mp 947 45831 46015
intro 46016
mp 45829 45830 46017
intro 46018
intro 46019
intro 45833
intro 46021
mp 45696 6058 46022
intro 46023
dne 46024
mp 936 46020 46025
intro 46026
mp 45545 6058 6058
intro 46028
intro 46029
mp 45696 6058 46030
intro 46031
dne 46032
mp 45545 46027 46033
intro 46034
mp 45697 46035 6058
mp 45814 6058 46036
intro 46037
gen 46038
mp 45699 45794 46039
intro 46040
dne 46041
intro 46042
mp 45328 6058 46022
intro 46044
dne 46045
mp 936 46043 46046
intro 46047
mp 45326 6058 6058
intro 46049
intro 46050
mp 45328 6058 46051
intro 46052
dne 46053
mp 45326 46048 46054
intro 46055
mp 45329 46056 6058
mp 45695 6058 46057
intro 46058
gen 46059
mp 45331 45675 46060
intro 46061
dne 46062
mp 953 6058 46063
intro 46064
mp 45270 45668 46065
intro 46066
dne 46067
intro 46068
intro 46069
intro 46070
intro 46071
intro 46072
gen 46073
gen 46074
gen 46075
gen 46076
gen 46077
mp 44943 45263 46078
intro 46079
mp 1697 6058 6058
intro 46081
intro 46082
mp 1699 6058 46083
intro 46084
dne 46085
mp 1697 46080 46086
intro 46087
mp 1641 6058 6058
intro 46089
intro 46090
mp 1699 6058 46091
intro 46092
dne 46093
mp 1641 46088 46094
intro 46095
mp 1700 6058 6058
intro 46097
intro 46098
mp 1702 6058 46099
intro 46100
dne 46101
mp 1700 46096 46102
intro 46103
mp 1702 6058 42075
intro 46105
dne 46106
mp 1626 46104 46107
intro 46108
mp 1703 46109 6058
intro 46110
mp 1605 6058 6058
intro 46112
intro 46113
mp 1607 6058 46114
intro 46115
dne 46116
mp 1605 46111 46117
intro 46118
mp 1517 6058 6058
intro 46120
intro 46121
mp 1607 6058 46122
intro 46123
dne 46124
mp 1517 46119 46125
intro 46126
mp 1608 6058 6058
intro 46128
intro 46129
mp 1610 6058 46130
intro 46131
dne 46132
mp 1608 46127 46133
intro 46134
mp 1501 6058 6058
intro 46136
intro 46137
mp 1610 6058 46138
intro 46139
dne 46140
mp 1501 46135 46141
intro 46142
mp 1611 46143 6058
intro 46144
intro 46145
intro 46146
gen 46147
gen 46148
gen 46149
gen 46150
gen 46151
gen 46152
gen 46153
gen 46154
gen 46155
gen 46156
mp 1760 44909 46157
intro 46158
= 6 0
imp 1022 46160
* 127 183
+ 46162 1
= 46163 591
imp 46164 89
imp 967 46165
imp 46166 89
imp 46167 89
all 46168
imp 46169 89
imp 523 46170
imp 46171 89
imp 46161 46172
imp 46173 89
imp 1574 1023
= 162 593
imp 46176 89
imp 1002 46177
imp 46178 89
imp 46179 89
all 46180
imp 46181 89
imp 389 46182
imp 46183 89
imp 46175 46184
imp 46185 89
= 1004 593
imp 46187 89
imp 1002 46188
imp 46189 89
imp 46190 89
all 46191
imp 46192 89
imp 389 46193
imp 46194 89
imp 1575 46195
imp 46196 89
imp 46197 119
imp 46186 46198
= 27866 1780
imp 46200 89
imp 3633 46201
imp 46202 89
imp 46203 89
all 46204
imp 46205 89
imp 1351 46206
imp 46207 89
imp 42181 46208
imp 46209 89
imp 1345 206
+ 1215 1
= 46212 1780
imp 46213 89
imp 3633 46214
imp 46215 89
imp 46216 89
all 46217
imp 46218 89
imp 1351 46219
imp 46220 89
imp 46211 46221
imp 46222 89
imp 46223 119
imp 46210 46224
all 46225
= 1025 1940
imp 46227 89
imp 967 46228
imp 46229 89
imp 46230 89
all 46231
imp 46232 89
imp 523 46233
imp 46234 89
imp 1024 46235
imp 46236 89
= 1038 1940
imp 46238 89
imp 967 46239
imp 46240 89
imp 46241 89
all 46242
imp 46243 89
imp 523 46244
imp 46245 89
imp 1037 46246
imp 46247 89
imp 46248 119
imp 46237 46249
all 46250
all 46251
spec 1054 313 6058
spec 46252 17 46253
spec 46226 1 46254
spec 46199 6 46255
mp 1474 46256 6058
= 6 6
imp 1455 46258
= 6 5
imp 1458 46260
imp 46261 89
imp 46259 46262
imp 46263 89
= 1096 593
imp 46265 89
all 46266
imp 46267 89
imp 46268 13766
imp 46268 89
imp 46270 1174
imp 46271 89
imp 46269 46272
imp 46273 89
imp 46274 46197
imp 42166 46275
= 1218 1780
imp 46277 89
all 46278
imp 46279 89
imp 46280 1456
imp 46280 89
imp 46282 1459
imp 46283 89
imp 46281 46284
imp 46285 89
imp 46286 46223
imp 42192 46287
all 46288
= 268 1940
imp 46290 89
all 46291
imp 46292 89
imp 46293 1456
imp 46293 89
imp 46295 1459
imp 46296 89
imp 46294 46297
imp 46298 89
imp 46299 46248
imp 42218 46300
all 46301
all 46302
spec 1479 127 6058
spec 46303 17 46304
spec 46289 5 46305
spec 46276 6 46306
mp 1036 46307 6058
refl 6
law 46309
intro 46310
mp 46259 6058 46311
mp 1455 6058 6058
intro 46313
dne 46314
intro 46315
mp 46261 46312 46316
intro 46317
mp 46264 46308 46318
mp 46174 46257 46319
intro 46320
mp 1457 6058 46321
= 1025 591
imp 46323 89
imp 967 46324
imp 46325 89
imp 46326 89
all 46327
imp 46328 89
imp 523 46329
imp 46330 89
imp 1024 46331
imp 46332 89
spec 46199 5 46255
mp 1474 46334 6058
= 5 6
imp 1455 46336
imp 1458 33555
imp 46338 89
imp 46337 46339
imp 46340 89
spec 46276 5 46306
mp 1036 46342 6058
mp 46337 6058 46316
mp 46338 46344 33562
intro 46345
mp 46341 46343 46346
mp 46333 46335 46347
intro 46348
mp 1460 46322 46349
intro 46350
intro 46351
intro 46352
gen 46353
gen 46354
gen 46355
gen 46356
mp 1486 46159 46357
intro 46358
mp 1033 6058 6058
intro 46360
intro 46361
mp 1035 6058 46362
intro 46363
dne 46364
mp 523 46365 26126
= 208 127
imp 46367 89
= 5 183
imp 46268 46369
imp 46270 3446
imp 46371 89
imp 46370 46372
mp 46371 6058 6058
intro 46374
intro 46375
mp 46373 6058 46376
intro 46377
dne 46378
= 0 208
spec 14161 208 14162
spec 250 1 6058
mp 250 46381 46382
= 208 0
imp 46384 46268
imp 46268 46384
imp 46386 89
imp 46385 46387
= 208 591
imp 1574 46389
+ 28319 1
= 46391 142
imp 46392 89
all 46393
imp 46394 89
+ 1096 6
= 46396 593
imp 46397 89
all 46398
imp 46399 89
imp 46400 89
imp 46395 46401
imp 46402 89
imp 389 46403
imp 46404 89
imp 46390 46405
imp 46406 89
= 1 593
imp 1345 46408
= 1365 1780
imp 46410 89
all 46411
imp 46412 89
imp 46413 89
imp 1002 46414
imp 46415 89
imp 1351 46416
imp 46417 89
imp 46409 46418
imp 46419 89
imp 206 46280
imp 46280 206
imp 46422 89
imp 46421 46423
imp 46424 89
imp 46420 46425
= 1 1780
imp 1023 46427
= 1176 1940
imp 46429 89
all 46430
imp 46431 89
imp 46432 89
imp 409 46433
imp 46434 89
imp 255 46435
imp 46436 89
imp 46428 46437
imp 46438 89
= 70 1940
imp 46440 89
all 46441
imp 46442 89
imp 206 46443
imp 46443 206
imp 46445 89
imp 46444 46446
imp 46447 89
imp 46439 46448
all 46449
spec 1444 591 6058
spec 46450 127 46451
spec 46426 208 46452
+ 378 208
= 46454 591
imp 46455 89
imp 46395 46456
imp 46457 89
= 14437 593
imp 46459 89
imp 1002 46460
imp 46461 89
imp 46462 46420
imp 25752 46427
+ 1379 5
= 46465 1940
imp 46466 89
all 46467
imp 46468 89
imp 46469 89
imp 3633 46470
imp 46471 89
imp 26178 46472
imp 46473 89
imp 46464 46474
imp 46475 89
imp 46216 46476
all 46477
= 1118 1940
imp 46479 89
imp 453 46480
imp 46481 89
= 1 1940
imp 1022 46483
= 1149 1502
imp 46485 89
all 46486
imp 46487 89
imp 46488 89
imp 453 46489
imp 46490 89
imp 523 46491
imp 46492 89
imp 46484 46493
imp 46494 89
imp 46482 46495
all 46496
all 46497
spec 1203 591 6058
spec 46498 127 46499
spec 46478 17 46500
spec 46463 208 46501
imp 13920 89
= 28252 5
imp 46504 89
all 46505
imp 46506 89
imp 46503 46507
imp 201 46508
spec 225 208 6058
spec 46509 127 46510
mp 967 46511 6058
mp 46368 46512 6058
mp 46395 6058 46513
+ 993 6
= 46515 1
s 1025
+ 993 5
s 46518
= 46519 208
refl 46517
law 46521
subst 46520 1025 142 6058 46522
+ 1 4508
+ 51 46524
= 1 46519
= 46519 1
+ 46524 51
+ 5 25163
+ 46529 51
= 46530 1
+ 51 4508
+ 1 46532
spec 13440 4508 13442
+ 4508 51
+ 1 46535
+ 25163 51
+ 5 46537
= 46538 8
+ 25163 1
+ 1 25163
= 46540 46541
spec 15 4508 6058
spec 46542 51 46543
refl 46536
law 46545
subst 46539 46535 46532 46544 46546
+ 46529 1
+ 5 46540
= 46548 46549
spec 22 4508 13457
spec 46550 51 46551
subst 46531 46536 46533 46547 46552
subst 46531 46533 46525 46534 46553
s 46524
= 1 46530
+ 46524 0
s 46557
+ 46529 0
s 46559
= 46560 208
add0 46524
law 46562
refl 46558
law 46564
subst 46561 46557 46524 46563 46565
addS 46524 0
law 46567
subst 46531 46558 46555 46566 46568
refl 46528
law 46570
subst 46556 46528 46555 46569 46571
= 46518 1
+ 4508 1
spec 46542 1 46543
= 46518 13
refl 1025
law 46577
subst 46576 378 4508 25174 46578
subst 46573 46574 46524 46575 46579
subst 46520 1025 46524 46580 46522
subst 46527 46555 46528 46572 46581
subst 46527 46528 46525 46554 46582
subst 46526 46517 46525 46583 46522
+ 4508 246
+ 25163 13436
= 46586 1
+ 51 46574
+ 25163 5
+ 51 46589
= 46590 246
refl 46588
law 46592
subst 46591 46574 46524 46575 46593
+ 25163 246
+ 51 46540
= 46595 46596
+ 25635 8
+ 25635 1
+ 5 46599
= 46598 46600
all 46601
spec 34 4508 6058
spec 46602 51 46603
spec 46597 1 46604
subst 46587 46588 46525 46594 46605
+ 4508 208
+ 25163 6
= 46608 46540
refl 46607
law 46610
subst 46609 208 246 13940 46611
+ 1 6
= 46515 46613
refl 46454
law 46615
subst 46614 378 4508 25174 46616
subst 46516 46607 46585 46612 46617
subst 46516 46585 46525 46606 46618
subst 46516 46525 46517 46584 46619
subst 46516 46517 591 46523 46620
mp 46455 46514 46621
intro 46622
mp 46458 46502 46623
mp 46407 46453 46624
mp 46386 6058 6058
intro 46626
intro 46627
mp 46388 46625 46628
intro 46629
dne 46630
mp 46268 46631 6058
refl 208
law 46633
subst 1456 208 0 46632 46634
mp 46380 46383 46635
intro 46636
dne 46637
intro 46638
mp 46270 46379 46639
subst 1174 5 17 46640 24705
imp 1345 1574
= 2135 1780
imp 46643 89
imp 3633 46644
imp 46645 89
imp 46646 89
all 46647
imp 46648 89
imp 1351 46649
imp 46650 89
imp 46642 46651
imp 46652 89
imp 46462 46653
imp 25752 1023
= 27969 1940
imp 46656 89
imp 14531 46657
imp 46658 89
imp 46659 89
all 46660
imp 46661 89
imp 26178 46662
imp 46663 89
imp 46655 46664
imp 46665 89
imp 46216 46666
all 46667
= 1025 1502
imp 46669 89
imp 967 46670
imp 46671 89
imp 46672 89
all 46673
imp 46674 89
imp 523 46675
imp 46676 89
imp 1024 46677
imp 46678 89
imp 46482 46679
all 46680
all 46681
spec 1135 591 6058
spec 46682 127 46683
spec 46668 17 46684
spec 46654 208 46685
mp 46458 46686 46623
subst 46223 17 5 46641 46687
mp 46186 6058 46688
intro 46689
mp 46370 6058 6058
intro 46691
intro 46692
mp 46373 6058 46693
intro 46694
dne 46695
= 46162 591
spec 46266 183 6058
* 142 313
= 46699 1
+ 46162 0
= 46701 591
imp 46702 89
imp 389 46703
mp 389 6058 31691
+ 46699 0
= 46706 1
+ 378 127
+ 993 142
= 46709 1
= 46709 14437
subst 1456 208 127 6058 46634
refl 46708
law 46713
subst 46711 127 208 46712 46714
subst 46710 46454 591 46621 46715
+ 4508 127
= 1 46709
= 46709 14647
subst 46719 378 4508 25174 46714
subst 46718 46708 46717 46720 46714
* 127 13486
* 142 14623
= 46723 1
+ 127 4508
spec 14648 4508 14649
* 127 51
+ 46727 378
+ 25437 993
= 46729 1
+ 127 378
+ 142 993
= 46732 143
refl 46731
law 46734
subst 46733 378 4508 25174 46735
+ 1 993
= 46729 46737
spec 53 127 6058
refl 46728
law 46740
subst 46738 46727 127 46739 46741
subst 46730 46731 46725 46736 46742
* 142 246
+ 25437 1096
= 46744 46745
spec 34985 51 34986
spec 46746 17 46747
subst 46724 46728 46725 46743 46748
subst 46724 46725 46717 46726 46749
= 46699 1096
refl 46162
law 46752
subst 46751 183 13486 31414 46753
subst 46700 46722 46717 46750 46754
subst 46700 46717 46708 46721 46755
subst 46700 46708 591 46716 46756
= 1 46699
subst 46758 46162 46717 46755 46753
+ 46717 0
add0 46717
law 46761
= 46706 13926
refl 46701
law 46764
subst 46763 46162 46717 46755 46765
subst 46707 46760 46717 46762 46766
subst 46707 46717 46162 46759 46767
subst 46707 46162 591 46757 46768
mp 46702 46705 46769
intro 46770
mp 46702 6058 6058
intro 46772
intro 46773
mp 46704 46771 46774
intro 46775
dne 46776
= 1 46706
subst 46778 46701 46717 46767 46765
subst 46700 46717 46701 46779 46755
subst 46700 46701 591 46777 46780
mp 46697 46698 46781
intro 46782
mp 46268 46696 46783
subst 1174 5 183 46784 24705
imp 46704 89
+ 46699 1
= 46787 593
imp 46788 89
imp 1002 46789
imp 46790 89
= 313 0
imp 1345 46792
* 394 591
+ 46794 1
= 46795 1780
imp 46796 89
imp 3633 46797
imp 46798 89
imp 46799 89
all 46800
imp 46801 89
imp 1351 46802
imp 46803 89
imp 46793 46804
imp 46805 89
imp 46791 46806
spec 46668 183 46684
spec 46807 0 46808
mp 46786 46809 46771
subst 46223 183 5 46785 46810
mp 46186 6058 46811
intro 46812
mp 46368 46690 46813
intro 46814
dne 46815
intro 46816
mp 1026 6058 6058
intro 46818
intro 46819
mp 1028 6058 46820
intro 46821
dne 46822
mp 1026 46817 46823
intro 46824
mp 967 6058 6058
intro 46826
intro 46827
mp 1028 6058 46828
intro 46829
dne 46830
mp 967 46825 46831
intro 46832
mp 1029 46833 6058
mp 46186 6058 46834
intro 46835
gen 46836
mp 1031 46366 46837
intro 46838
dne 46839
mp 1474 6058 46840
intro 46841
mp 1024 6058 6058
intro 46843
intro 46844
mp 1035 6058 46845
intro 46846
dne 46847
mp 1022 46848 6058
mp 1460 6058 6058
intro 46850
intro 46851
mp 1462 6058 46852
intro 46853
dne 46854
= 0 313
= 246 591
imp 46857 89
all 46858
imp 46859 89
spec 14161 313 14162
spec 250 127 6058
mp 46860 46861 46862
= 1 591
= 48 591
imp 46865 89
all 46866
imp 46867 89
spec 1450 313 6058
subst 43312 17 0 6058 6058
mp 46868 46869 46870
refl 313
law 46872
subst 46864 313 0 46871 46873
mp 46856 46863 46874
intro 46875
dne 46876
intro 46877
mp 1458 46855 46878
subst 119 5 0 46849 46879
intro 46880
mp 1037 6058 46881
dne 24841
intro 46883
mp 1471 46882 46884
intro 46885
mp 1474 6058 46886
intro 46887
mp 4475 46842 46888
intro 46889
dne 46890
intro 46891
intro 46892
gen 46893
gen 46894
gen 46895
gen 46896
mp 1480 46359 46897
intro 46898
spec 49 1 6058
= 1 1328
refl 48
law 46902
subst 46901 48 5 6058 46903
subst 1010 48 0 46900 46904
mp 1023 6058 46905
intro 46906
gen 46907
mp 1448 6058 46908
intro 46909
dne 46910
intro 46911
gen 46912
mp 1451 46899 46913
intro 46914
= 26463 1080
imp 46916 89
all 46917
imp 46918 89
imp 46919 89
all 46920
imp 46921 89
+ 0 1096
= 1105 46923
imp 46924 89
all 46925
imp 46926 89
imp 46927 89
all 46928
imp 46929 89
imp 46930 1068
spec 1093 5 6058
spec 46931 17 46932
= 2148 1228
imp 46934 89
all 46935
imp 46936 89
imp 46937 89
all 46938
imp 46939 89
imp 1304 46940
all 46941
spec 1116 5 6058
spec 46942 1 46943
spec 1114 17 46944
+ 394 1096
= 1105 46946
imp 46947 89
all 46948
imp 46949 89
imp 46950 89
all 46951
imp 46952 89
imp 1160 46953
spec 26420 5 26421
spec 46954 1 46955
mp 1187 46956 6058
mp 1195 46945 46957
subst 26503 1 0 6058 46958
mp 46922 46933 46959
intro 46960
mp 1437 6058 46961
= 1149 0
imp 46963 89
all 46964
imp 46965 89
imp 46966 89
imp 453 46967
imp 46968 89
imp 523 46969
imp 46970 89
imp 1037 46971
imp 46972 89
imp 46973 89
all 46974
imp 1429 89
all 46976
imp 46977 89
spec 1208 0 6058
spec 46978 5 46979
= 20715 0
imp 46981 89
all 46982
imp 46983 89
imp 46984 89
imp 967 46985
imp 46986 89
imp 389 46987
imp 46988 89
imp 1575 46989
imp 46990 89
imp 46991 206
spec 1431 17 6058
spec 46992 1 46993
mp 46973 46994 6058
= 26489 46923
imp 46996 89
all 46997
imp 46998 89
imp 46999 89
all 47000
imp 47001 89
imp 47002 119
imp 119 47002
imp 47004 89
imp 47003 47005
imp 1574 3464
= 4196 394
imp 47008 89
all 47009
imp 47010 89
imp 47011 89
imp 1764 47012
imp 47013 89
imp 389 47014
imp 47015 89
imp 47007 47016
imp 47017 89
+ 542 1215
+ 0 1218
= 47019 47020
imp 47021 89
all 47022
imp 47023 89
imp 47024 89
all 47025
imp 47026 89
imp 47027 1010
imp 1010 47027
imp 47029 89
imp 47028 47030
imp 47031 89
imp 46991 47032
imp 47018 47033
imp 1345 31954
= 1352 542
imp 47036 89
all 47037
imp 47038 89
imp 47039 89
imp 541 47040
imp 47041 89
imp 1351 47042
imp 47043 89
imp 47035 47044
imp 47045 89
= 1365 0
imp 47047 89
all 47048
imp 47049 89
imp 47050 89
imp 1002 47051
imp 47052 89
imp 1351 47053
imp 47054 89
imp 46211 47055
imp 47056 89
+ 549 1377
+ 0 1379
= 47058 47059
imp 47060 89
all 47061
imp 47062 89
imp 47063 89
all 47064
imp 47065 89
imp 47066 119
imp 119 47066
imp 47068 89
imp 47067 47069
imp 47070 89
imp 47057 47071
imp 47046 47072
all 47073
imp 25752 3390
= 26179 549
imp 47076 89
all 47077
imp 47078 89
imp 47079 89
imp 713 47080
imp 47081 89
imp 26178 47082
imp 47083 89
imp 47075 47084
imp 47085 89
imp 25752 1174
= 46465 127
imp 47088 89
all 47089
imp 47090 89
imp 47091 89
imp 3633 47092
imp 47093 89
imp 26178 47094
imp 47095 89
imp 47087 47096
imp 47097 89
+ 720 14272
= 47099 26773
imp 47100 89
all 47101
imp 47102 89
imp 47103 89
all 47104
imp 47105 89
imp 47106 119
imp 119 47106
imp 47108 89
imp 47107 47109
imp 47110 89
imp 47098 47111
imp 47086 47112
all 47113
all 47114
imp 26211 1346
= 26213 142
imp 47117 89
all 47118
imp 47119 89
imp 47120 89
imp 2867 47121
imp 47122 89
imp 4002 47123
imp 47124 89
imp 47116 47125
imp 47126 89
imp 26211 1174
= 23548 127
imp 47129 89
all 47130
imp 47131 89
imp 47132 89
imp 14531 47133
imp 47134 89
imp 4002 47135
imp 47136 89
imp 47128 47137
imp 47138 89
+ 394 14297
+ 142 14298
= 47140 47141
imp 47142 89
all 47143
imp 47144 89
imp 47145 89
all 47146
imp 47147 89
imp 47148 119
imp 119 47148
imp 47150 89
imp 47149 47151
imp 47152 89
imp 47139 47153
imp 47127 47154
all 47155
all 47156
all 47157
spec 1398 17 6058
spec 47158 127 47159
spec 47115 0 47160
spec 47074 5 47161
spec 47034 1 47162
mp 1412 47163 6058
mp 46973 47164 6058
mp 47003 6058 6058
intro 47166
intro 47167
mp 47006 47165 47168
intro 47169
dne 47170
= 2148 47020
imp 47172 89
all 47173
imp 47174 89
imp 47175 89
all 47176
imp 47177 89
imp 25053 47178
spec 1247 17 6058
spec 47179 127 47180
mp 4488 47181 6058
mp 47002 47171 47182
subst 1010 1 0 46995 47183
mp 1023 6058 47184
intro 47185
gen 47186
mp 46975 46980 47187
intro 47188
dne 47189
intro 47190
mp 1438 46962 47191
intro 47192
intro 47193
gen 47194
gen 47195
gen 47196
mp 1445 46915 47197
intro 47198
= 0 0
imp 1023 47200
+ 70 0
= 47202 0
imp 47203 89
all 47204
imp 47205 89
imp 47206 89
imp 255 47207
imp 47208 89
imp 255 47209
imp 47210 89
imp 47201 47211
imp 47212 89
= 1401 0
imp 47214 89
all 47215
imp 47216 89
imp 47217 89
imp 1289 47218
imp 47219 89
imp 523 47220
imp 47221 89
imp 1024 47222
imp 47223 89
imp 46973 119
imp 47224 47225
= 4431 0
imp 47227 89
all 47228
imp 47229 89
imp 47230 89
imp 4430 47231
imp 47232 89
imp 389 47233
imp 47234 89
imp 46175 47235
imp 47236 89
imp 46991 119
imp 47237 47238
all 47239
all 47226
all 47241
spec 1417 0 6058
spec 47242 5 47243
spec 47240 1 47244
spec 47226 0 47245
mp 1429 47246 6058
intro 24857
mp 47201 6058 47248
+ 24843 0
= 47250 0
spec 47204 0 6058
* 17 0
+ 47253 0
= 47254 1
= 47254 13926
refl 47250
law 47257
subst 47256 24843 0 24845 47258
subst 47255 13016 0 13018 47259
mp 47251 47252 47260
intro 47261
mp 47206 22783 47262
intro 47263
intro 47264
mp 47210 47249 47265
intro 47266
mp 47213 47247 47267
intro 47268
gen 47269
gen 47270
mp 1432 47199 47271
intro 47272
imp 1764 1403
imp 47274 89
= 4431 394
imp 47276 89
all 47277
imp 47278 89
imp 47279 89
imp 4430 47280
imp 47281 89
imp 992 47277
imp 47283 89
imp 119 23528
= 3652 394
imp 47286 89
imp 37107 47287
imp 47288 89
= 864 542
imp 47290 89
all 47291
imp 47292 89
+ 2145 142
= 47294 542
imp 47295 89
imp 47293 47296
imp 47297 89
= 46212 542
imp 47299 89
imp 3633 47300
imp 47301 89
imp 37 28635
imp 47303 89
imp 47302 47304
imp 47298 47305
= 3230 549
imp 47307 89
all 47308
imp 47309 89
+ 31452 394
= 47311 549
imp 47312 89
imp 47310 47313
imp 47314 89
= 45315 549
imp 47316 89
imp 14531 47317
imp 47318 89
imp 1009 28650
imp 47320 89
imp 47319 47321
imp 47315 47322
all 47323
= 31552 720
imp 47325 89
imp 14828 47326
imp 47327 89
= 40691 720
imp 47329 89
imp 1707 47330
imp 47331 89
imp 32710 1011
imp 47333 89
imp 47332 47334
imp 47328 47335
all 47336
all 47337
+ 6120 17
= 47339 865
imp 47340 89
imp 28831 47341
imp 47342 89
= 41266 865
imp 47344 89
imp 3585 47345
imp 47346 89
imp 47347 1013
imp 47343 47348
all 47349
all 47350
all 47351
= 994 887
imp 47353 89
imp 992 47354
imp 47355 89
= 1004 887
imp 47357 89
imp 1002 47358
imp 47359 89
imp 47360 1013
imp 47356 47361
all 47362
all 47363
all 47364
all 47365
spec 1020 394 6058
spec 47366 142 47367
spec 47352 5 47368
spec 47338 127 47369
spec 47324 1 47370
spec 47306 17 47371
mp 47289 47372 6058
mp 47284 47373 6058
mp 47285 47374 23792
intro 47375
dne 47376
intro 47377
mp 992 6058 6058
mp 47276 47379 6058
intro 47380
mp 47284 47378 47381
mp 17396 6058 47382
intro 47383
gen 47384
mp 47278 6058 47385
intro 47386
dne 47387
intro 47388
mp 47279 6058 6058
intro 47390
intro 47391
mp 47281 6058 47392
intro 47393
dne 47394
mp 47279 47389 47395
intro 47396
mp 4430 6058 6058
intro 47398
intro 47399
mp 47281 6058 47400
intro 47401
dne 47402
mp 4430 47397 47403
intro 47404
imp 1574 3359
imp 389 47282
imp 47407 89
imp 47406 47408
mp 47407 6058 6058
intro 47410
intro 47411
mp 47409 6058 47412
intro 47413
dne 47414
mp 389 47415 31691
mp 47282 47405 47416
intro 47417
mp 1764 6058 6058
mp 1402 47419 6058
intro 47420
mp 47275 47418 47421
mp 37 6058 47422
intro 47423
gen 47424
mp 1404 6058 47425
intro 47426
dne 47427
intro 47428
mp 1405 6058 6058
intro 47430
intro 47431
mp 1407 6058 47432
intro 47433
dne 47434
mp 1405 47429 47435
intro 47436
mp 1289 6058 6058
intro 47438
intro 47439
mp 1407 6058 47440
intro 47441
dne 47442
mp 1289 47437 47443
intro 47444
mp 1409 6058 6058
intro 47446
intro 47447
mp 1411 6058 47448
intro 47449
dne 47450
mp 523 47451 26126
mp 1408 47445 47452
mp 119 6058 47453
intro 47454
mp 1148 6058 6058
intro 47456
intro 47457
mp 1159 6058 47458
intro 47459
dne 47460
mp 1022 47461 6058
subst 1459 1 127 47462 14166
mp 1400 6058 6058
intro 47464
intro 47465
mp 1411 6058 47466
intro 47467
dne 47468
mp 1022 47469 6058
subst 1010 127 1 47463 47470
mp 119 6058 47471
intro 47472
mp 4475 47455 47473
intro 47474
dne 47475
intro 47476
intro 47477
gen 47478
gen 47479
gen 47480
gen 47481
mp 1418 47273 47482
intro 47483
+ 127 1377
= 47485 26534
imp 47486 89
all 47487
imp 47488 89
imp 47489 89
all 47490
imp 47491 89
+ 142 14272
= 47493 26549
imp 47494 89
all 47495
imp 47496 89
imp 47497 89
all 47498
imp 47499 89
imp 3633 1010
imp 3560 47501
imp 47500 47502
imp 14531 119
imp 2867 47504
imp 26702 47505
all 47506
spec 1294 142 6058
spec 47507 5 47508
spec 47503 1 47509
= 47485 26323
imp 47511 89
all 47512
imp 47513 89
imp 47514 89
all 47515
imp 47516 89
= 47493 26719
imp 47518 89
all 47519
imp 47520 89
imp 47521 89
all 47522
imp 47523 89
imp 26717 47500
imp 47524 47525
= 47140 26354
imp 47527 89
all 47528
imp 47529 89
imp 47530 89
all 47531
imp 47532 89
= 47140 26695
imp 47534 89
all 47535
imp 47536 89
imp 47537 89
all 47538
imp 47539 89
imp 26702 47540
imp 47533 47541
all 47542
+ 127 21012
= 41489 47544
imp 47545 89
all 47546
imp 47547 89
imp 47548 89
all 47549
imp 47550 89
+ 127 21357
+ 17 21012
= 47552 47553
imp 47554 89
all 47555
imp 47556 89
imp 47557 89
all 47558
imp 47559 89
= 41489 47553
imp 47561 89
all 47562
imp 47563 89
imp 47564 89
all 47565
imp 47566 89
imp 47560 47567
imp 47551 47568
all 47569
all 47570
spec 1316 142 6058
spec 47571 5 47572
spec 47543 127 47573
spec 47526 1 47574
imp 25752 3536
= 46465 394
imp 47577 89
all 47578
imp 47579 89
imp 47580 89
imp 3633 47581
imp 47582 89
imp 26178 47583
imp 47584 89
imp 47576 47585
imp 47586 89
imp 47587 26726
imp 1023 2391
= 1176 542
imp 47590 89
all 47591
imp 47592 89
imp 47593 89
imp 409 47594
imp 47595 89
imp 255 47596
imp 47597 89
imp 47589 47598
imp 47599 89
+ 549 268
= 1079 47601
imp 47602 89
all 47603
imp 47604 89
imp 47605 89
all 47606
imp 47607 89
imp 47600 47608
all 47609
spec 1198 127 6058
spec 47610 142 47611
spec 47588 5 47612
mp 1363 47613 6058
mp 47517 47575 47614
= 26322 26534
imp 47616 89
all 47617
imp 47618 89
imp 47619 89
all 47620
imp 47621 89
+ 394 14279
= 26710 47623
imp 47624 89
all 47625
imp 47626 89
imp 47627 89
all 47628
imp 47629 89
imp 26687 26717
imp 47630 47631
+ 549 14297
= 47633 26354
imp 47634 89
all 47635
imp 47636 89
imp 47637 89
all 47638
imp 47639 89
= 47633 26695
imp 47641 89
all 47642
imp 47643 89
imp 47644 89
all 47645
imp 47646 89
imp 26702 47647
imp 47640 47648
all 47649
spec 47571 127 47572
spec 47650 17 47651
spec 47632 1 47652
mp 1387 47653 6058
= 26390 1380
imp 47655 89
all 47656
imp 47657 89
imp 47658 89
all 47659
imp 47660 89
= 26718 26334
imp 47662 89
all 47663
imp 47664 89
imp 47665 89
all 47666
imp 47667 89
imp 26556 47668
spec 26737 1 26738
spec 47669 17 47670
imp 25752 1147
= 46465 142
imp 47673 89
all 47674
imp 47675 89
imp 47676 89
imp 3633 47677
imp 47678 89
imp 26178 47679
imp 47680 89
imp 47672 47681
imp 47682 89
= 26718 47623
imp 47684 89
all 47685
imp 47686 89
imp 47687 89
all 47688
imp 47689 89
imp 47683 47690
spec 26420 142 26421
spec 47691 1 47692
mp 1376 47693 6058
mp 47661 47671 47694
mp 47622 47654 47695
mp 26541 47615 47696
mp 47492 47510 47697
mp 1360 6058 6058
intro 47699
intro 47700
mp 1362 6058 47701
intro 47702
dne 47703
= 0 142
imp 47705 89
= 2 394
imp 47707 89
all 47708
imp 47709 89
spec 24830 142 24831
spec 112 142 6058
mp 47710 47711 47712
subst 206 0 142 6058 24857
mp 1345 6058 47714
intro 47715
mp 47706 47713 47716
mp 1351 47704 47717
mp 541 6058 6058
intro 47719
intro 47720
mp 1358 47718 47721
intro 47722
dne 47723
mp 541 47698 47724
mp 1373 6058 6058
intro 47726
intro 47727
mp 1375 6058 47728
intro 47729
dne 47730
mp 1351 47731 47717
mp 1002 6058 6058
intro 47733
intro 47734
mp 1371 47732 47735
intro 47736
dne 47737
mp 1002 47725 47738
mp 119 6058 47739
intro 47740
mp 1364 6058 6058
intro 47742
intro 47743
mp 1375 6058 47744
intro 47745
dne 47746
mp 1345 47747 6058
subst 1459 1 17 47748 14166
+ 394 1328
+ 142 48
= 47750 47751
imp 47752 89
all 47753
imp 47754 89
imp 47755 89
all 47756
imp 47757 89
imp 47758 17396
imp 17396 47758
imp 47760 89
imp 47759 47761
+ 542 1328
= 47763 1330
imp 47764 89
all 47765
imp 47766 89
imp 47767 89
all 47768
imp 47769 89
imp 47770 21541
imp 21541 47770
imp 47772 89
imp 47771 47773
imp 47774 89
spec 1343 127 6058
spec 47775 17 47776
mp 47759 6058 6058
intro 47778
intro 47779
mp 47762 47777 47780
intro 47781
dne 47782
+ 542 69
= 47784 26668
imp 47785 89
all 47786
imp 47787 89
imp 47788 89
all 47789
imp 47790 89
subst 47791 142 0 6058 6058
mp 47758 47783 47792
subst 21541 17 1 47749 47793
mp 1347 6058 6058
intro 47795
intro 47796
mp 1362 6058 47797
intro 47798
dne 47799
mp 1345 47800 6058
subst 1010 127 1 47794 47801
mp 119 6058 47802
intro 47803
mp 25749 47741 47804
intro 47805
dne 47806
intro 47807
mp 1388 6058 47808
= 47485 1380
imp 47810 89
all 47811
imp 47812 89
imp 47813 89
all 47814
imp 47815 89
= 1378 26765
imp 47817 89
all 47818
imp 47819 89
imp 47820 89
all 47821
imp 47822 89
= 26710 26773
imp 47824 89
all 47825
imp 47826 89
imp 47827 89
all 47828
imp 47829 89
imp 47500 26717
imp 47830 47831
spec 47650 5 47651
spec 47832 17 47833
= 26718 26773
imp 47835 89
all 47836
imp 47837 89
imp 47838 89
all 47839
imp 47840 89
imp 47500 47841
spec 26737 5 26738
spec 47842 127 47843
mp 47517 47844 47614
mp 47823 47834 47845
subst 1174 5 1 6058 24705
subst 47690 1 5 47847 47694
mp 47816 47846 47848
intro 47849
mp 1389 47809 47850
intro 47851
intro 47852
intro 47853
gen 47854
gen 47855
gen 47856
gen 47857
gen 47858
mp 1399 47484 47859
intro 47860
+ 142 40445
= 47862 1
= 1329 1
= 1329 128
refl 1330
law 47866
subst 47865 48 0 46900 47867
subst 47864 13509 17 31404 47868
subst 47863 1330 17 47869 6058
= 1 47862
= 47862 143
refl 1329
law 47873
subst 47872 1328 0 40505 47874
subst 47863 14653 127 14659 47875
subst 47871 1329 127 47876 47874
subst 21541 1329 17 47870 47877
mp 17396 6058 47878
intro 47879
gen 47880
mp 1333 6058 47881
intro 47882
dne 47883
mp 37 6058 47884
intro 47885
gen 47886
mp 1336 6058 47887
intro 47888
dne 47889
intro 47890
mp 1338 6058 47891
+ 142 1328
= 47893 1330
imp 47894 89
all 47895
imp 47896 89
imp 47897 89
all 47898
imp 47899 89
+ 17 1328
= 47901 1330
imp 47902 89
all 47903
imp 47904 89
imp 47905 89
all 47906
imp 47907 89
spec 1326 0 6058
spec 47908 5 47909
subst 47900 5 1 6058 47910
intro 47911
mp 1339 47892 47912
intro 47913
gen 47914
gen 47915
mp 1344 47861 47916
intro 47917
+ 5 47253
+ 5 70
= 47919 47920
imp 47921 89
all 47922
imp 47923 89
spec 1323 0 6058
+ 1 24843
= 47926 47926
spec 47922 0 6058
refl 47926
law 47929
mp 47927 47928 47930
intro 47931
mp 47924 47925 47932
intro 47933
gen 47934
gen 47935
mp 1327 47918 47936
intro 47937
= 47633 26782
imp 47939 89
all 47940
imp 47941 89
imp 47942 89
all 47943
imp 47944 89
+ 720 21357
+ 542 21012
= 47946 47947
imp 47948 89
all 47949
imp 47950 89
imp 47951 89
all 47952
imp 47953 89
* 720 148
+ 549 47955
= 47956 26782
imp 47957 89
all 47958
imp 47959 89
spec 47952 150 6058
* 549 150
+ 542 47962
* 549 25
+ 142 47964
= 47963 47965
spec 47958 25 6058
= 47956 1
+ 542 26806
+ 47969 14272
+ 549 42505
+ 47971 41032
= 47972 1
+ 394 2438
+ 47974 14272
+ 542 6120
+ 47976 41032
= 47977 1
+ 26333 2438
+ 542 41032
+ 47980 6120
= 47981 1
+ 26773 2438
+ 47140 6120
= 47984 1
+ 26943 142
+ 14280 47986
* 720 150
+ 394 47988
= 1 47989
= 47989 1
+ 14280 26943
+ 142 47992
+ 2868 31169
+ 394 47994
= 47995 1
+ 142 26943
+ 14280 47997
+ 394 31169
+ 2868 47999
+ 2868 1
= 48000 48001
spec 14580 26943 14581
refl 47998
law 48004
subst 48002 47997 47986 48003 48005
+ 394 48001
+ 2868 1735
= 48007 48008
spec 14639 14280 14640
spec 48009 26943 48010
subst 47996 47998 47987 48006 48011
= 47989 1735
= 47988 1
* 549 42
* 720 1276
= 48016 1
+ 14279 2438
+ 14297 6120
= 48019 1
+ 14280 2438
+ 2868 6120
= 48022 48001
spec 21335 17 21336
refl 48021
law 48025
subst 48023 2438 26943 48024 48026
+ 1 6120
= 48019 48028
spec 21335 1 21336
refl 48018
law 48031
subst 48029 14279 14280 48030 48032
subst 48020 48021 47992 48027 48033
spec 21384 1 21385
spec 14300 17 48035
subst 48017 48018 47992 48034 48036
= 47988 14298
spec 31349 1 31350
refl 47964
law 48040
subst 48038 25 42 48039 48041
subst 48014 48015 47992 48037 48042
refl 47965
law 48044
subst 48013 47964 47992 48043 48045
subst 47991 47993 47987 48012 48046
subst 47990 47965 47987 48047 48045
+ 14280 142
+ 48049 26943
+ 2868 394
+ 48051 31169
= 48052 1
+ 48051 1
= 48054 48008
* 17 865
+ 48056 5
+ 48057 1
+ 48056 8
= 48058 48059
all 48060
spec 23 14280 6058
spec 48061 142 48062
spec 48055 26943 48063
subst 48053 47998 47987 48006 48064
+ 48049 2438
+ 48051 6120
= 48067 48054
refl 48066
law 48069
subst 48068 2438 26943 48024 48070
= 47984 48028
= 47140 1
+ 142 14280
spec 14580 14280 14581
= 47140 1735
refl 26773
law 48077
subst 48076 14279 14280 48030 48078
subst 48073 48074 48049 48075 48079
refl 47983
law 48081
subst 48072 26773 48049 48080 48082
subst 47985 48066 48050 48071 48083
subst 47985 48050 47987 48065 48084
subst 47985 47987 47965 48048 48085
= 47981 48028
refl 47979
law 48088
subst 48087 26333 26773 6058 48089
subst 47982 47983 47965 48086 48090
+ 26943 394
+ 2817 48092
= 1 47981
+ 2817 394
+ 48095 26943
* 17 720
+ 48097 542
+ 48098 31169
= 48099 1
+ 394 26943
+ 2817 48101
+ 542 31169
+ 48097 48103
+ 48097 1
= 48104 48105
+ 1 542
= 1911 48107
spec 15 394 6058
spec 48108 26943 48109
refl 48102
law 48111
subst 48106 48101 48092 48110 48112
+ 48098 1
+ 48097 1911
= 48114 48115
* 127 865
+ 48117 5
+ 48118 1
+ 48117 8
= 48119 48120
all 48121
spec 23 2817 6058
spec 48122 394 48123
spec 48116 26943 48124
subst 48100 48102 48093 48113 48125
+ 48095 2438
+ 48098 6120
= 48128 48114
refl 48127
law 48130
subst 48129 2438 26943 48024 48131
= 47980 1
+ 394 2817
spec 48108 2817 48109
= 47980 1911
spec 21335 5 21336
refl 26333
law 48138
subst 48136 14272 2817 48137 48139
subst 48133 48134 48095 48135 48140
subst 48087 26333 48095 48141 48089
subst 47982 48127 48096 48132 48142
subst 47982 48096 48093 48126 48143
subst 48094 47979 48093 48144 48089
+ 48092 2817
+ 31169 542
+ 48147 48097
= 48148 1
+ 26943 48095
+ 31169 48105
+ 31169 1
+ 48097 48152
= 48151 48153
* 142 865
+ 48155 8
+ 48155 1
+ 5 48157
= 48156 48158
all 48159
spec 34 26943 6058
spec 48160 2817 48161
spec 48154 394 48162
+ 26943 48134
+ 542 48097
+ 31169 48165
= 48166 48152
refl 48164
law 48168
subst 48167 48134 48095 48135 48169
+ 48147 1
+ 31169 1911
= 48171 48172
+ 48155 5
+ 48174 1
= 48175 48156
all 48176
spec 23 26943 6058
spec 48177 394 48178
spec 48173 2817 48179
subst 48149 48164 48150 48170 48180
subst 48149 48150 48093 48163 48181
+ 48092 14272
+ 48147 41032
= 48184 48171
refl 48183
law 48186
subst 48185 14272 2817 48137 48187
+ 1 41032
= 47977 48189
= 47976 1
= 47976 1911
refl 47974
law 48193
subst 48192 2438 26943 48024 48194
subst 48191 48101 48092 48110 48195
refl 47975
law 48197
subst 48190 47974 48092 48196 48198
subst 47978 48183 48146 48188 48199
subst 47978 48146 48093 48182 48200
subst 47978 48093 47979 48145 48201
subst 47978 47979 47965 48091 48202
= 47972 48189
refl 47970
law 48205
subst 48204 47969 47974 6058 48206
subst 47973 47975 47965 48203 48207
+ 26873 542
+ 2817 48209
= 1 47972
+ 48209 2817
* 142 720
+ 48213 549
+ 48214 48097
= 48215 1
+ 2817 542
+ 26873 48217
+ 48213 48105
+ 48213 1
+ 48097 48220
= 48219 48221
* 394 865
+ 48223 8
+ 48223 1
+ 5 48225
= 48224 48226
all 48227
spec 34 26873 6058
spec 48228 2817 48229
spec 48222 542 48230
+ 542 2817
+ 26873 48232
+ 549 48097
+ 48213 48234
= 48235 48220
spec 21261 2817 21262
refl 48233
law 48238
subst 48236 48232 48217 48237 48239
+ 48214 1
+ 48213 12873
= 48241 48242
+ 48223 5
+ 48244 1
= 48245 48224
all 48246
spec 23 26873 6058
spec 48247 542 48248
spec 48243 2817 48249
subst 48216 48233 48218 48240 48250
subst 48216 48218 48210 48231 48251
+ 48209 14272
+ 48214 41032
= 48254 48241
refl 48253
law 48256
subst 48255 14272 2817 48137 48257
= 47971 1
+ 542 26873
spec 21261 26873 21262
= 47971 12873
spec 21335 127 21336
refl 47969
law 48264
subst 48262 26806 26873 48263 48265
subst 48259 48260 48209 48261 48266
subst 48204 47969 48209 48267 48206
subst 47973 48253 48212 48258 48268
subst 47973 48212 48210 48252 48269
subst 48211 47970 48210 48270 48206
+ 2817 26873
+ 542 48272
+ 48097 48213
+ 549 48274
= 48275 1
+ 2817 48260
+ 549 48213
+ 48097 48278
= 48279 48105
refl 48277
law 48281
subst 48280 48260 48209 48261 48282
+ 549 48105
+ 48097 12873
= 48284 48285
+ 720 8
+ 5 12878
= 48287 48288
all 48289
spec 34 542 6058
spec 48290 2817 48291
spec 48286 26873 48292
subst 48276 48277 48210 48283 48293
= 47956 12873
= 47955 1
* 549 1276
* 720 1214
= 48298 1
+ 14272 26806
+ 41032 42505
= 48301 1
+ 2817 26806
+ 48097 42505
= 48304 48105
refl 48303
law 48306
subst 48305 26806 26873 48263 48307
+ 1 42505
= 48301 48309
refl 48300
law 48311
subst 48310 14272 2817 48137 48312
subst 48302 48303 48272 48308 48313
* 720 25
+ 41032 14298
= 48315 48316
spec 21384 5 21385
spec 48317 127 48318
subst 48299 48300 48272 48314 48319
= 47955 14298
spec 14648 5 14649
refl 47962
law 48323
subst 48321 150 1276 48322 48324
subst 48296 48297 48272 48320 48325
refl 47963
law 48327
subst 48295 47962 48272 48326 48328
subst 47968 48273 48210 48294 48329
subst 47968 48210 47970 48271 48330
subst 47968 47970 47965 48208 48331
mp 47966 47967 48332
intro 48333
mp 47960 47961 48334
intro 48335
mp 47954 6058 48336
intro 48337
gen 48338
mp 26776 6058 48339
intro 48340
dne 48341
mp 47945 6058 48342
intro 48343
gen 48344
mp 26779 6058 48345
intro 48346
dne 48347
mp 47830 6058 48348
intro 48349
gen 48350
mp 1231 6058 48351
intro 48352
dne 48353
mp 47823 6058 48354
intro 48355
gen 48356
mp 1234 6058 48357
intro 48358
dne 48359
intro 48360
intro 48361
gen 48362
gen 48363
gen 48364
gen 48365
mp 1317 47938 48366
intro 48367
= 695 41460
imp 48369 89
all 48370
imp 48371 89
imp 48372 136
imp 1311 48373
+ 5 394
= 184 48375
imp 48376 89
all 48377
imp 48378 89
imp 48379 123
imp 47492 48380
all 48381
spec 1284 17 6058
spec 48382 5 48383
spec 48374 1 48384
mp 1104 48385 6058
= 128 1276
imp 48387 89
all 48388
imp 48389 89
imp 665 3651
imp 1764 48391
spec 23089 17 23090
spec 48392 42 48393
mp 1289 48394 6058
spec 48388 1 6058
mp 13449 48396 48039
intro 48397
mp 48390 48395 48398
mp 1280 48386 48399
mp 123 24639 48400
= 7 1217
imp 48402 89
all 48403
imp 48404 89
= 184 41460
imp 48406 89
all 48407
imp 48408 89
imp 48409 123
imp 1304 48410
spec 48382 1 48383
spec 48411 5 48412
= 2148 26314
imp 48414 89
all 48415
imp 48416 89
imp 48417 89
all 48418
imp 48419 89
imp 1311 48420
= 26390 26765
imp 48422 89
all 48423
imp 48424 89
imp 48425 89
all 48426
imp 48427 89
imp 47492 48428
all 48429
spec 1116 17 6058
spec 48430 5 48431
spec 48421 1 48432
mp 1104 48433 6058
mp 1113 48413 48434
= 128 1217
imp 48436 89
all 48437
imp 48438 89
spec 14087 13433 14092
mp 453 48440 6058
= 18 13433
spec 48437 5 6058
spec 31349 5 31350
mp 48442 48443 48444
intro 48445
mp 48439 48441 48446
mp 48405 48435 48447
mp 219 48401 48448
intro 48449
intro 48450
intro 48451
gen 48452
gen 48453
gen 48454
mp 1295 48368 48455
intro 48456
+ 1276 1
= 48458 17
imp 48459 89
all 48460
imp 48461 89
= 695 1214
imp 48463 89
all 48464
imp 48465 89
+ 1214 1
= 48467 5
imp 48468 89
all 48469
imp 48470 89
imp 48471 3651
imp 48466 48472
spec 23089 42 23090
spec 48473 5 48474
mp 1280 48475 6058
imp 201 48471
imp 1304 48477
+ 41486 1
= 48479 5
imp 48480 89
all 48481
imp 48482 89
imp 201 48483
imp 47492 48484
all 48485
spec 1274 17 6058
spec 48486 1 48487
spec 48478 5 48488
mp 1113 48489 48434
mp 215 28055 6058
mp 409 48490 48491
mp 48462 48476 48492
mp 23075 23076 48493
intro 48494
dne 48495
intro 48496
intro 48497
gen 48498
gen 48499
gen 48500
mp 1285 48457 48501
intro 48502
= 128 313
imp 48504 89
all 48505
imp 48506 89
imp 3651 136
imp 48507 48508
spec 42714 6 42715
spec 48509 1 48510
mp 28382 48511 28396
mp 201 48512 6058
+ 14552 1
= 48514 17
imp 48515 89
all 48516
imp 48517 89
= 174 17
imp 48519 89
all 48520
imp 48521 89
= 48514 150
imp 48523 89
all 48524
imp 48525 89
= 14586 148
imp 48527 89
all 48528
imp 48529 89
= 149 5
imp 48531 89
all 48532
imp 48533 89
= 14586 5
imp 48535 89
all 48536
imp 48537 89
imp 48534 48538
imp 48530 48539
+ 394 542
+ 48541 1
= 48542 17
imp 48543 89
all 48544
imp 48545 89
= 48542 5
imp 48547 89
all 48548
imp 48549 89
imp 123 48550
imp 48546 48551
all 48552
spec 140 1217 6058
spec 48553 25 48554
spec 48540 5 48555
= 14586 41465
imp 48557 89
all 48558
imp 48559 89
imp 3859 48560
imp 27947 48561
+ 394 17
+ 48563 1
= 48564 505
imp 48565 89
all 48566
imp 48567 89
imp 123 48568
imp 27957 48569
all 48570
+ 45815 1
= 48572 150
imp 48573 89
all 48574
imp 48575 89
imp 123 48576
imp 27968 48577
all 48578
all 48579
spec 159 17 6058
spec 48580 17 48581
spec 48571 127 48582
spec 48562 1 48583
mp 25996 48584 27982
imp 207 3859
imp 25073 48586
spec 1212 127 6058
spec 48587 1 48588
+ 148 1218
= 1227 48590
imp 48591 89
all 48592
imp 48593 89
imp 48594 89
all 48595
imp 48596 89
imp 48597 25053
imp 25053 48597
imp 48599 89
imp 48598 48600
+ 48563 1379
= 1378 48602
imp 48603 89
all 48604
imp 48605 89
imp 48606 89
all 48607
imp 48608 89
imp 48609 25073
imp 25073 48609
imp 48611 89
imp 48610 48612
imp 48613 89
+ 1249 14279
= 26548 48615
imp 48616 89
all 48617
imp 48618 89
imp 48619 89
all 48620
imp 48621 89
= 1379 5
imp 48623 89
all 48624
imp 48625 89
imp 48622 48626
imp 48626 48622
imp 48628 89
imp 48627 48629
imp 48630 89
all 48631
spec 1264 127 6058
spec 48632 17 48633
spec 48614 1 48634
mp 48598 6058 6058
intro 48636
intro 48637
mp 48601 48635 48638
intro 48639
dne 48640
= 1 150
refl 25
law 48643
subst 48642 25 5 6058 48644
subst 26541 5 25 48645 6058
mp 48597 48641 48646
mp 25053 48589 48647
mp 207 48648 6058
mp 665 48585 48649
mp 48526 48556 48650
= 150 1
imp 48652 48534
spec 125 25 6058
spec 48653 5 48654
mp 120 48655 6058
mp 48522 48651 48656
intro 48657
spec 32673 5 32674
mp 971 48659 6058
= 14653 1
= 14653 128
subst 48662 0 1 14167 45497
subst 48661 25 5 6058 48663
subst 21473 13509 5 48664 45498
mp 37 48660 48665
intro 48666
mp 207 48658 48667
mp 48518 6058 48668
intro 48669
gen 48670
mp 122 48513 48671
intro 48672
dne 48673
intro 48674
intro 48675
gen 48676
gen 48677
gen 48678
mp 1275 48503 48679
intro 48680
imp 47178 25053
spec 1093 17 6058
spec 48682 1 48683
+ 1249 1003
+ 14653 1096
= 48685 48686
imp 48687 89
all 48688
imp 48689 89
imp 48690 89
all 48691
imp 48692 89
+ 1217 1215
+ 13509 1218
= 48694 48695
imp 48696 89
all 48697
imp 48698 89
imp 48699 89
all 48700
imp 48701 89
= 1296 47020
imp 48703 89
all 48704
imp 48705 89
imp 48706 89
all 48707
imp 48708 89
imp 48702 48709
+ 1214 1377
+ 1217 1379
= 48711 48712
imp 48713 89
all 48714
imp 48715 89
imp 48716 89
all 48717
imp 48718 89
imp 48719 26772
all 48720
+ 1214 14272
+ 1217 14279
= 48722 48723
imp 48724 89
all 48725
imp 48726 89
imp 48727 89
all 48728
imp 48729 89
= 47493 26334
imp 48731 89
all 48732
imp 48733 89
imp 48734 89
all 48735
imp 48736 89
imp 48730 48737
all 48738
all 48739
spec 1239 17 6058
spec 48740 1 48741
spec 48721 0 48742
spec 48710 5 48743
+ 2144 1215
= 48745 1297
imp 48746 89
all 48747
imp 48748 89
imp 48749 89
all 48750
imp 48751 89
refl 13507
law 48753
subst 45289 13507 5 13513 48754
spec 48421 8 48432
mp 1257 48756 6058
subst 48420 8 8 13204 48757
subst 48752 5 13507 48755 48758
mp 48693 48744 48759
mp 46930 48684 48760
intro 48761
mp 1258 6058 48762
= 48685 1106
imp 48764 89
all 48765
imp 48766 89
imp 48767 89
all 48768
imp 48769 89
+ 2144 1218
= 2148 48771
imp 48772 89
all 48773
imp 48774 89
imp 48775 89
all 48776
imp 48777 89
imp 48752 48778
spec 48430 8 48431
spec 48779 5 48780
+ 14655 1218
= 2148 48782
imp 48783 89
all 48784
imp 48785 89
imp 48786 89
all 48787
imp 48788 89
imp 48709 48702
imp 26772 48719
all 48791
imp 48737 48730
all 48793
all 48794
spec 1244 17 6058
spec 48795 1 48796
spec 48792 0 48797
spec 48790 5 48798
spec 47179 1 47180
mp 1068 48800 6058
mp 46930 48799 48801
subst 48789 8 8 13204 48802
subst 48752 13507 5 13513 48803
mp 48770 48781 48804
intro 48805
mp 1259 48763 48806
intro 48807
gen 48808
gen 48809
gen 48810
mp 1265 48681 48811
intro 48812
= 1095 46923
imp 48814 89
all 48815
imp 48816 89
imp 48817 89
all 48818
imp 48819 89
* 127 0
+ 17 48821
= 48822 1080
imp 48823 89
all 48824
imp 48825 89
spec 48818 0 6058
= 47919 26437
spec 48824 1 6058
= 48822 1
= 163 1
+ 0 163
= 1 48832
= 48832 1
+ 0 25092
spec 3 25092 6058
= 48832 2
refl 26437
law 48838
subst 48837 70 25092 25144 48839
subst 48834 48835 25092 48836 48840
subst 48833 26437 25092 48841 48839
subst 48831 25092 26437 48842 25144
subst 25491 70 5 6058 25493
subst 1010 70 26437 48843 48844
= 48822 25
mul0 17
law 48847
refl 47919
law 48849
subst 48846 47253 0 48848 48850
subst 48830 13507 5 13513 48851
subst 48830 5 26437 48845 48852
mp 48828 48829 48853
intro 48854
mp 48826 48827 48855
intro 48856
mp 48820 6058 48857
intro 48858
gen 48859
mp 1090 6058 48860
intro 48861
dne 48862
intro 48863
gen 48864
gen 48865
mp 1248 48813 48866
intro 48867
+ 127 394
+ 48869 1377
+ 14552 1379
= 48870 48871
imp 48872 89
all 48873
imp 48874 89
imp 48875 89
all 48876
imp 48877 89
+ 142 542
+ 48879 14272
+ 14559 14279
= 48880 48881
imp 48882 89
all 48883
imp 48884 89
imp 48885 89
all 48886
imp 48887 89
+ 48869 25708
= 48889 48871
imp 48890 89
all 48891
imp 48892 89
spec 48886 5 6058
spec 48891 1 6058
= 48889 1
+ 17 1227
+ 127 26810
= 48898 1
+ 17 1228
+ 127 26322
= 48901 1
+ 25859 1217
+ 14552 1377
= 1 48904
= 48904 1
+ 1217 25859
+ 14552 2763
= 48908 1
+ 25859 127
+ 17 48910
+ 2763 1
+ 127 48912
+ 2763 128
= 48913 48914
+ 142 8
+ 5 143
= 48916 48917
all 48918
spec 34 17 6058
spec 48919 25859 48920
spec 48915 127 48921
+ 127 25859
+ 17 48923
+ 142 2763
+ 127 48925
= 48926 128
spec 14648 25859 14649
refl 48924
law 48929
subst 48927 48923 48910 48928 48930
+ 127 143
= 48514 48932
+ 41465 1
= 48934 48916
all 48935
spec 23 17 6058
spec 48936 127 48937
spec 48933 25859 48938
subst 48909 48924 48911 48931 48939
subst 48909 48911 48903 48922 48940
= 48904 48514
refl 1219
law 48943
subst 48942 1218 25859 42411 48944
subst 48906 48907 48903 48941 48945
subst 48905 1219 48903 48946 48944
= 48901 128
= 26322 143
subst 48949 1218 25859 42411 26922
subst 26812 48923 48910 48928 48950
refl 48900
law 48952
subst 48948 1228 48910 48951 48953
subst 48902 48911 48903 48922 48954
subst 48902 48903 1219 48947 48955
= 48898 128
refl 48897
law 48958
subst 48957 1227 1228 6058 48959
subst 48899 48900 1219 48956 48960
+ 3036 1214
= 1 48898
+ 17 28623
+ 127 42452
+ 26817 128
= 48965 48966
spec 48919 3036 48920
spec 48967 142 48968
+ 142 3036
spec 14580 3036 14581
= 26810 1735
refl 1227
law 48973
subst 48972 1215 3036 42390 48974
subst 26811 48970 28623 48971 48975
subst 48957 1227 28623 48976 48959
subst 48899 48964 48962 48969 48977
subst 48963 48897 48962 48978 48959
+ 1214 3036
+ 48869 26817
= 48981 1
+ 17 48970
+ 394 26817
+ 127 48984
= 48985 128
refl 48983
law 48987
subst 48986 48970 28623 48971 48988
+ 48869 1
+ 127 1735
= 48990 48991
spec 48936 142 48937
spec 48992 3036 48993
subst 48982 48983 48964 48989 48994
subst 48982 48964 48962 48969 48995
= 48889 48990
refl 1216
law 48998
subst 48997 1215 3036 42390 48999
subst 48896 48980 48962 48996 49000
subst 48896 48962 48897 48979 49001
subst 48896 48897 1219 48961 49002
mp 1220 48895 49003
intro 49004
mp 48893 48894 49005
intro 49006
mp 48888 6058 49007
intro 49008
gen 49009
mp 1231 6058 49010
intro 49011
dne 49012
mp 48878 6058 49013
intro 49014
gen 49015
mp 1234 6058 49016
intro 49017
dne 49018
intro 49019
gen 49020
gen 49021
gen 49022
gen 49023
mp 1245 48868 49024
intro 49025
= 26810 1380
imp 49027 89
all 49028
imp 49029 89
spec 47628 5 6058
spec 49028 1 6058
= 48897 48900
+ 1 26810
+ 1 26322
= 49034 49035
= 26810 26322
imp 49036 49037
+ 1 47969
= 49039 13
= 47969 5
imp 49040 49041
all 49042
spec 46 1227 6058
spec 49043 1228 49044
spec 49038 17 49045
= 1 48901
subst 49047 48900 48903 48955 48953
subst 48906 48903 48900 49048 48946
subst 48896 1219 48900 49049 6058
= 1 48889
subst 49051 1216 48962 49001 48999
subst 48899 48962 1216 49052 48978
subst 48899 1216 48900 49050 49053
mp 49033 49046 49054
mp 1229 49032 49055
intro 49056
mp 49030 49031 49057
intro 49058
mp 47630 6058 49059
intro 49060
gen 49061
mp 1222 6058 49062
intro 49063
dne 49064
mp 1387 6058 49065
intro 49066
gen 49067
mp 1225 6058 49068
intro 49069
dne 49070
intro 49071
gen 49072
gen 49073
gen 49074
gen 49075
mp 1240 49026 49076
intro 49077
= 1038 17
imp 49079 89
all 49080
imp 49081 89
= 128 163
imp 49083 89
all 49084
imp 49085 89
= 143 161
imp 49087 89
all 49088
imp 49089 89
= 162 5
imp 49091 89
all 49092
imp 49093 89
imp 49094 665
imp 49090 49095
imp 123 3859
imp 1739 49097
all 49098
spec 140 17 6058
spec 49099 70 49100
spec 49096 5 49101
= 143 1003
imp 49103 89
all 49104
imp 49105 89
imp 259 49106
spec 289 17 6058
spec 49107 1 49108
mp 259 49109 27140
mp 49086 49102 49110
imp 48831 49094
spec 125 70 6058
spec 49112 5 49113
mp 1088 49114 6058
mp 49082 49111 49115
intro 49116
= 163 268
subst 49118 1 0 6058 25493
subst 48831 47253 0 48848 49119
subst 1010 70 0 49120 48844
mp 1023 6058 49121
intro 49122
mp 207 49117 49123
mp 132 6058 49124
intro 49125
gen 49126
mp 1090 6058 49127
intro 49128
dne 49129
intro 49130
intro 49131
gen 49132
gen 49133
mp 1213 49078 49134
intro 49135
= 1118 142
imp 49137 89
imp 453 49138
imp 49139 89
imp 49140 89
all 49141
imp 49142 89
imp 49143 89
all 49144
imp 49145 89
imp 259 49146
spec 1130 5 6058
spec 49147 1 49148
mp 259 49149 27140
imp 42148 89
imp 42178 89
all 49152
imp 49153 89
spec 49152 1 6058
imp 1029 42178
imp 1008 42204
all 49157
imp 42231 89
imp 453 49159
imp 49160 89
imp 49161 42230
all 49162
all 49163
spec 1203 127 6058
spec 49164 17 49165
spec 49158 5 49166
spec 49156 1 49167
mp 1122 49168 6058
mp 1160 49155 49169
intro 49170
mp 49154 6058 49171
intro 49172
gen 49173
mp 1124 6058 49174
intro 49175
dne 49176
mp 49151 6058 49177
intro 49178
gen 49179
mp 1127 49150 49180
intro 49181
dne 49182
mp 1207 6058 49183
intro 49184
imp 206 33555
+ 59 17
= 49187 17
imp 49188 89
all 49189
imp 49190 89
imp 49191 89
imp 201 49192
imp 49193 89
imp 259 49194
imp 49195 89
imp 49186 49196
imp 49197 89
spec 1205 5 6058
mp 49186 6058 33562
dne 14169
intro 49201
mp 49195 49200 49202
intro 49203
mp 49198 49199 49204
intro 49205
mp 1207 6058 49206
intro 49207
mp 207 49185 49208
intro 49209
dne 49210
gen 49211
gen 49212
mp 1209 49136 49213
intro 49214
= 246 183
imp 49216 89
all 49217
imp 49218 89
imp 201 259
imp 49219 49220
spec 27754 208 27755
spec 49221 17 49222
imp 112 250
spec 190 0 6058
spec 49224 1 49225
mp 112 49226 24762
mp 250 49223 49227
mp 1121 6058 26130
intro 49229
dne 49230
mp 453 49228 49231
mp 523 24835 49232
mp 24834 49233 24839
intro 49234
dne 49235
intro 49236
mp 1148 6058 49237
mp 453 6058 49231
spec 1151 5 6058
mp 1119 6058 6058
intro 49241
intro 49242
mp 1121 6058 49243
intro 49244
dne 49245
mp 1119 49240 49246
intro 49247
mp 1153 49239 49248
intro 49249
intro 49250
mp 1157 49238 49251
intro 49252
intro 49253
gen 49254
gen 49255
gen 49256
gen 49257
mp 1204 49215 49258
intro 49259
imp 1049 89
all 49261
= 1118 394
imp 49263 89
imp 453 49264
imp 49265 89
imp 49266 89
all 49267
imp 49268 89
imp 255 49269
imp 49270 89
imp 1137 49271
imp 49272 89
imp 49273 89
all 49274
imp 49275 89
spec 1145 17 6058
spec 49276 5 49277
= 1095 46946
imp 49279 89
all 49280
imp 49281 89
imp 49282 89
all 49283
imp 49284 89
spec 49283 1 6058
+ 127 47253
= 47920 49287
spec 1190 0 6058
= 1079 1
= 28624 1
+ 142 48821
= 1 49292
= 49292 1
= 49292 143
refl 49287
law 49296
subst 49295 47253 0 48848 49297
subst 49294 14653 127 14659 49298
subst 49293 49287 127 49299 49297
= 162 394
imp 49301 89
imp 1002 49302
imp 49303 89
imp 49304 89
all 49305
imp 49306 89
imp 389 49307
imp 49308 89
imp 46175 49309
imp 49310 89
imp 42178 1039
imp 49311 49312
spec 42207 1 42237
spec 49313 5 49314
mp 1049 49315 6058
mp 1412 49316 6058
subst 49291 127 49287 49300 49317
+ 5 25092
spec 13449 25092 13450
= 1079 25
refl 47920
law 49322
subst 49321 70 25092 25144 49323
subst 49290 49319 28613 49320 49324
subst 49290 28613 1176 28730 49325
subst 49290 1176 49287 49318 49326
mp 49288 49289 49327
intro 49328
mp 1192 49286 49329
intro 49330
mp 49285 6058 49331
intro 49332
gen 49333
mp 49262 49278 49334
intro 49335
dne 49336
intro 49337
gen 49338
gen 49339
gen 49340
mp 1199 49260 49341
intro 49342
imp 42178 1029
imp 42166 49344
imp 389 49345
imp 42204 1008
imp 42192 49347
imp 1351 49348
all 49349
imp 42230 49161
imp 42218 49351
imp 523 49352
all 49353
all 49354
spec 1166 127 6058
spec 49355 17 49356
spec 49350 5 49357
spec 49346 1 49358
mp 523 49359 26126
mp 1036 49360 6058
mp 1160 49361 6058
mp 1121 49362 49243
intro 49363
dne 49364
mp 1119 6058 49365
intro 49366
= 475 1
spec 3 1 6058
= 475 13
subst 40508 17 0 6058 24915
subst 27889 1328 0 40505 49371
refl 1118
law 49373
subst 49370 69 0 49372 49374
subst 49368 2 1 49369 49375
subst 49368 1 127 47462 49376
mp 1119 6058 49377
intro 49378
mp 4475 49367 49379
intro 49380
dne 49381
intro 49382
intro 49383
gen 49384
gen 49385
gen 49386
gen 49387
mp 1173 49343 49388
intro 49389
mp 523 46365 6058
= 475 142
imp 49392 89
imp 4430 49393
imp 49394 89
imp 3633 2137
imp 49396 89
imp 21473 3447
= 46518 394
imp 49399 89
imp 541 49400
imp 49401 89
+ 2134 17
= 49403 542
imp 49404 89
imp 3560 49405
imp 49406 89
imp 47302 47334
imp 49407 49408
+ 35852 127
= 49410 549
imp 49411 89
imp 14678 49412
imp 49413 89
imp 23550 32672
imp 49415 89
imp 47319 49416
imp 49414 49417
all 49418
+ 21312 17
= 49420 720
imp 49421 89
imp 14828 49422
imp 49423 89
imp 23560 1011
imp 49425 89
imp 47332 49426
imp 49424 49427
all 49428
all 49429
spec 47352 127 47368
spec 49430 5 49431
spec 49419 1 49432
spec 49409 17 49433
mp 49402 49434 6058
mp 47284 49435 6058
mp 3446 6058 6058
intro 49437
intro 49438
mp 49398 49436 49439
intro 49440
dne 49441
subst 49397 5 17 49442 6058
intro 49443
mp 47284 49444 47381
mp 998 6058 49445
intro 49446
gen 49447
mp 47278 6058 49448
intro 49449
dne 49450
intro 49451
mp 47279 49452 47395
intro 49453
mp 4430 49454 47403
intro 49455
mp 389 47415 6058
mp 47282 49456 49457
intro 49458
mp 1026 49459 46823
intro 49460
mp 967 49461 46831
intro 49462
mp 1029 49463 6058
mp 49395 6058 49464
intro 49465
gen 49466
mp 1031 49391 49467
intro 49468
dne 49469
intro 49470
intro 49471
intro 49472
gen 49473
gen 49474
gen 49475
gen 49476
mp 1167 49390 49477
intro 49478
imp 49262 89
imp 1008 89
all 49481
imp 49482 89
imp 389 49483
imp 49484 89
imp 1575 49485
imp 49486 89
imp 49487 89
all 49488
imp 49489 89
spec 49488 5 6058
imp 1029 42166
imp 1008 42192
all 49493
imp 49161 42218
all 49495
all 49496
spec 1135 127 6058
spec 49497 17 49498
spec 49494 5 49499
spec 49492 1 49500
mp 1122 49501 6058
mp 1036 49491 49502
intro 49503
mp 49490 6058 49504
intro 49505
gen 49506
mp 1124 6058 49507
intro 49508
dne 49509
mp 49480 6058 49510
intro 49511
gen 49512
mp 1127 49150 49513
intro 49514
dne 49515
mp 1144 6058 49516
intro 49517
imp 206 47200
+ 24843 1
= 49520 17
imp 49521 89
imp 409 49522
imp 49523 89
imp 49524 89
all 49525
imp 49526 89
imp 259 49527
imp 49528 89
imp 49519 49529
imp 49530 89
spec 1142 0 6058
mp 49519 6058 47248
mp 49528 49533 49202
intro 49534
mp 49531 49532 49535
intro 49536
mp 1144 6058 49537
intro 49538
mp 207 49518 49539
intro 49540
dne 49541
gen 49542
gen 49543
mp 1146 49479 49544
intro 49545
mp 1024 6058 49237
spec 1030 1 6058
mp 1122 49548 6058
intro 49549
intro 49550
mp 1033 49547 49551
intro 49552
intro 49553
gen 49554
gen 49555
gen 49556
gen 49557
mp 1136 49546 49558
intro 49559
spec 367 1 6058
mp 259 49561 6058
imp 1045 89
all 49563
imp 49564 89
imp 49269 89
all 49566
imp 49567 89
subst 1174 5 208 6058 24705
* 183 1
+ 49570 5
= 49571 142
imp 49572 89
all 49573
imp 49574 89
imp 49575 89
imp 24731 49576
imp 49577 89
imp 49578 89
all 49579
spec 330 1 6058
spec 329 17 49581
* 313 5
+ 49583 1
= 49584 394
imp 49585 89
imp 3493 49586
imp 49587 89
imp 49588 89
all 49589
imp 49590 89
imp 49591 89
all 49592
imp 49593 89
= 31426 542
imp 49595 89
imp 32650 49596
imp 49597 89
imp 49598 89
all 49599
imp 49600 89
imp 49601 89
all 49602
imp 49603 89
spec 49602 1 6058
imp 616 49573
imp 49606 89
spec 49589 5 6058
mp 616 6058 6058
mp 49572 49609 6058
intro 49610
mp 49607 49608 49611
intro 49612
mp 49591 49605 49613
intro 49614
mp 49604 6058 49615
intro 49616
gen 49617
mp 49574 6058 49618
intro 49619
dne 49620
intro 49621
mp 49575 6058 6058
intro 49623
intro 49624
mp 49577 6058 49625
intro 49626
dne 49627
mp 49575 49622 49628
intro 49629
mp 24731 6058 6058
intro 49631
intro 49632
mp 49577 6058 49633
intro 49634
dne 49635
mp 24731 49630 49636
intro 49637
mp 49578 49638 6058
mp 49594 6058 49639
intro 49640
gen 49641
mp 49580 49582 49642
intro 49643
dne 49644
subst 49568 208 5 49569 49645
mp 49565 6058 49646
intro 49647
gen 49648
mp 211 49562 49649
intro 49650
dne 49651
intro 49652
gen 49653
gen 49654
mp 1131 49560 49655
intro 49656
spec 26328 1 6058
= 1097 1095
spec 26316 5 6058
+ 142 2145
= 1 49661
refl 1095
law 49663
subst 49662 1095 1097 6058 49664
mp 49659 49660 49665
intro 49666
mp 26318 49658 49667
intro 49668
mp 26330 6058 49669
intro 49670
gen 49671
mp 1100 6058 49672
intro 49673
dne 49674
mp 26321 6058 49675
intro 49676
gen 49677
mp 1103 6058 49678
intro 49679
dne 49680
intro 49681
gen 49682
gen 49683
gen 49684
mp 1117 49657 49685
intro 49686
= 1096 2402
imp 49688 89
all 49689
imp 49690 89
= 1096 161
imp 49692 89
all 49693
imp 49694 89
= 1218 41465
imp 49696 89
all 49697
imp 49698 89
= 1218 142
imp 49700 89
all 49701
imp 49702 89
imp 49699 49703
imp 25073 49704
= 1379 18
imp 49706 89
all 49707
imp 49708 89
= 1379 17
imp 49710 89
all 49711
imp 49712 89
imp 49709 49713
imp 48626 49714
all 49715
spec 1077 127 6058
spec 49716 17 49717
spec 49705 163 49718
= 163 163
spec 49693 5 6058
mp 49720 49721 35095
intro 49722
mp 49695 49719 49723
= 268 1079
spec 49689 1 6058
= 1003 1
refl 1079
law 49728
subst 2403 1079 1080 6058 49729
+ 0 1003
= 1 49731
= 49731 1
+ 0 2914
spec 3 2914 6058
= 49731 2
refl 1080
law 49737
subst 49736 268 2914 24987 49738
subst 49733 49734 2914 49735 49739
subst 49732 1080 2914 49740 49738
subst 49727 2914 1080 49741 24987
subst 49727 1080 1079 49730 49742
mp 49725 49726 49743
intro 49744
mp 49691 49724 49745
mp 4396 6058 49746
intro 49747
gen 49748
mp 1083 6058 49749
intro 49750
dne 49751
mp 272 6058 49752
intro 49753
gen 49754
mp 1086 6058 49755
intro 49756
dne 49757
intro 49758
gen 49759
gen 49760
mp 1094 49687 49761
intro 49762
= 268 13433
imp 49764 89
all 49765
imp 49766 89
= 1096 18
imp 49768 89
all 49769
imp 49770 89
imp 49771 25053
imp 25048 49772
= 1218 18
imp 49774 89
all 49775
imp 49776 89
imp 49777 25073
imp 25068 49778
all 49779
spec 1072 17 6058
spec 49780 1 49781
spec 49773 5 49782
mp 1068 49783 6058
subst 25053 8 13 13480 6058
mp 49767 49784 49785
intro 49786
intro 49787
gen 49788
gen 49789
gen 49790
mp 1078 49763 49791
intro 49792
= 1096 1249
imp 49794 89
all 49795
+ 2144 1
= 49797 142
imp 49798 89
all 49799
imp 49800 89
spec 102 142 6058
subst 48626 0 17 24839 49802
intro 49803
spec 1059 17 6058
+ 0 142
= 48514 49806
imp 49807 89
all 49808
imp 49809 89
= 48934 13014
imp 49811 89
all 49812
imp 49813 89
imp 49814 31659
= 14589 18
imp 49816 89
all 49817
imp 49818 89
imp 49819 1739
all 49820
spec 181 17 6058
spec 49821 0 49822
spec 49815 127 49823
= 49797 49806
imp 49825 89
all 49826
imp 49827 89
= 48514 2144
imp 49829 89
all 49830
imp 49831 89
= 14586 14554
imp 49833 89
all 49834
imp 49835 89
+ 14554 1
= 49837 5
imp 49838 89
all 49839
imp 49840 89
imp 49841 48538
imp 49836 49842
+ 0 127
spec 48553 1249 48554
spec 49843 49844 49845
= 1217 1249
= 14552 1
imp 49848 48538
spec 125 1217 6058
spec 49849 1249 49850
= 1 2144
subst 49852 1249 1217 42325 13898
mp 49847 49851 49853
mp 49832 49846 49854
= 143 49806
imp 49856 89
all 49857
imp 49858 89
= 49837 394
imp 49860 89
all 49861
imp 49862 89
imp 3859 49841
imp 49863 49864
+ 14532 1
= 49866 17
imp 49867 89
all 49868
imp 49869 89
= 49866 5
imp 49871 89
all 49872
imp 49873 89
imp 123 49874
imp 49870 49875
all 49876
spec 140 1249 6058
spec 49877 127 49878
spec 49865 49844 49879
mp 49801 49880 6058
= 127 49844
imp 21541 3859
spec 125 127 6058
spec 49883 49844 49884
= 1 49806
spec 3 127 6058
refl 49844
law 49888
subst 49886 49844 127 49887 49889
mp 49882 49885 49890
mp 49859 49881 49891
mp 49828 49855 49892
mp 49810 49824 49893
mp 31628 49805 49894
mp 1022 49804 49895
intro 49896
= 46212 142
imp 49898 89
all 49899
imp 49900 89
= 49797 1215
imp 49902 89
all 49903
imp 49904 89
= 49837 25708
imp 49906 89
all 49907
imp 49908 89
= 27969 5
imp 49910 89
all 49911
imp 49912 89
imp 49913 49841
imp 49909 49914
spec 49877 1096 49878
spec 49915 127 49916
= 1249 1096
imp 13297 49841
spec 125 1249 6058
spec 49919 1096 49920
= 1 1215
subst 49922 1096 1249 6058 25187
mp 49918 49921 49923
mp 49905 49917 49924
= 27866 142
imp 49926 89
all 49927
imp 49928 89
= 46212 2145
imp 49930 89
all 49931
imp 49932 89
= 27969 31452
imp 49934 89
all 49935
imp 49936 89
= 31531 5
imp 49938 89
all 49939
imp 49940 89
imp 49941 49913
imp 49937 49942
+ 26806 1
= 49944 17
imp 49945 89
all 49946
imp 49947 89
= 49944 5
imp 49949 89
all 49950
imp 49951 89
imp 123 49952
imp 49948 49953
all 49954
spec 140 1096 6058
spec 49955 1003 49956
spec 49943 127 49957
= 1911 542
imp 49959 89
all 49960
imp 49961 89
= 27969 1377
imp 49963 89
all 49964
imp 49965 89
imp 123 49966
imp 49962 49967
= 2439 14272
imp 49969 89
all 49970
imp 49971 89
imp 123 49972
imp 12877 49973
all 49974
+ 41032 1
= 49976 163
imp 49977 89
all 49978
imp 49979 89
imp 123 49980
imp 14712 49981
all 49982
all 49983
spec 172 142 6058
spec 49984 142 49985
spec 49975 1 49986
spec 49968 5 49987
mp 27957 49988 42626
imp 302 294
spec 221 5 6058
spec 49990 1 49991
mp 215 49992 6058
mp 219 49989 49993
mp 49933 49958 49994
= 1003 127
= 2145 1
imp 49997 49941
spec 125 1003 6058
spec 49998 127 49999
mp 49996 50000 6058
mp 49929 49995 50001
mp 49901 49925 50002
mp 49801 49897 50003
mp 28444 6058 50004
intro 50005
= 1379 142
imp 50007 89
all 50008
imp 50009 89
spec 50008 1 6058
= 26314 2144
+ 1 1377
= 50013 14647
= 1377 142
imp 50014 50015
+ 1 2438
= 50017 13
= 2438 5
imp 50018 50019
all 50020
spec 46 1218 6058
spec 50021 127 50022
spec 50016 142 50023
= 1378 1
+ 2145 1218
+ 31452 1377
= 50027 1
* 394 25
* 542 150
= 50030 1
= 50030 1379
refl 50029
law 50033
subst 50032 25 5 6058 50034
subst 50031 1215 2144 6058 50035
= 1 50030
* 542 128
+ 31452 1379
= 50038 50039
spec 42432 17 42433
spec 50040 1 50041
subst 50037 50029 50026 50042 50034
subst 50028 50029 2144 50036 50043
= 1378 50013
= 1 31452
refl 2145
law 50047
subst 50046 2145 142 6058 50048
refl 26314
law 50050
subst 50045 142 2145 50049 50051
subst 50025 50026 2144 50044 50052
mp 50012 50024 50053
mp 28441 50011 50054
intro 50055
mp 50010 6058 50056
intro 50057
gen 50058
mp 122 6058 50059
intro 50060
dne 50061
mp 28444 6058 50062
intro 50063
mp 215 50006 50064
intro 50065
dne 50066
mp 28444 6058 50067
intro 50068
gen 50069
mp 49796 6058 50070
intro 50071
dne 50072
mp 25048 6058 50073
intro 50074
gen 50075
mp 271 6058 50076
intro 50077
dne 50078
intro 50079
intro 50080
gen 50081
gen 50082
gen 50083
mp 1073 49793 50084
intro 50085
spec 229 1 6058
spec 228 0 50087
mp 1058 50088 6058
mp 112 50089 24762
intro 50090
gen 50091
mp 1060 50086 50092
intro 50093
mp 49308 6058 6058
intro 50095
intro 50096
mp 49310 6058 50097
intro 50098
dne 50099
mp 389 50100 31691
imp 17396 202
+ 25844 1
= 50103 542
imp 50104 89
imp 3633 50105
imp 50106 89
imp 3419 1011
imp 50108 89
imp 50107 50109
imp 49407 50110
spec 49419 17 49432
spec 50111 1 50112
mp 49402 50113 6058
mp 49304 50114 6058
mp 50102 50115 23792
intro 50116
dne 50117
intro 50118
mp 49301 6058 6058
intro 50120
intro 50121
mp 49303 6058 50122
intro 50123
dne 50124
mp 49301 50119 50125
intro 50126
mp 49303 6058 47735
intro 50128
dne 50129
mp 1002 50127 50130
intro 50131
mp 49304 50132 6058
mp 17396 6058 50133
intro 50134
gen 50135
mp 49306 50101 50136
intro 50137
dne 50138
intro 50139
mp 1026 50140 46823
intro 50141
mp 967 50142 46831
intro 50143
mp 1029 50144 6058
mp 37 6058 50145
intro 50146
gen 50147
mp 1031 46366 50148
intro 50149
dne 50150
mp 119 6058 50151
intro 50152
mp 1037 6058 6058
intro 50154
intro 50155
mp 1048 6058 50156
intro 50157
dne 50158
mp 1022 50159 6058
subst 1459 1 0 50160 14166
subst 1010 0 1 50161 46849
mp 119 6058 50162
intro 50163
mp 4475 50153 50164
intro 50165
dne 50166
intro 50167
intro 50168
gen 50169
gen 50170
gen 50171
gen 50172
mp 1055 50094 50173
intro 50174
= 394 208
imp 50176 89
all 50177
spec 367 142 6058
= 246 313
imp 50180 89
all 50181
imp 50182 89
imp 4195 259
imp 46860 50184
spec 27754 183 27755
spec 50185 142 50186
spec 49224 17 49225
mp 26119 50188 26121
mp 50183 50187 50189
intro 47379
intro 50191
mp 997 6058 50192
intro 50193
dne 50194
mp 992 50190 50195
mp 1351 50179 50196
= 592 6
imp 50198 89
all 50199
imp 50200 89
* 208 142
+ 50202 127
= 50203 542
imp 50204 89
imp 50201 50205
imp 50206 89
* 208 17
+ 50208 5
= 50209 542
imp 50210 89
imp 188 50211
imp 50212 89
= 128 394
imp 50214 89
all 50215
imp 50216 89
imp 13381 89
all 50218
imp 50219 89
imp 50220 4776
imp 1915 50221
spec 229 142 6058
spec 50222 17 50223
* 6 127
+ 50225 17
= 50226 549
+ 58 142
= 50228 549
imp 50229 393
imp 50227 50230
imp 27689 50231
= 592 313
imp 50233 89
all 50234
imp 50235 89
* 183 5
+ 50237 127
= 50238 720
+ 49570 394
= 50240 720
imp 50241 219
imp 50239 50242
imp 50236 50243
all 50244
= 864 591
imp 50246 89
all 50247
imp 50248 89
+ 49583 142
= 50250 865
= 617 865
imp 50252 219
imp 50251 50253
imp 50249 50254
all 50255
all 50256
= 599 887
= 602 887
imp 50259 219
imp 50258 50260
imp 597 50261
all 50262
all 50263
all 50264
= 599 894
= 602 894
imp 50267 219
imp 50266 50268
imp 597 50269
all 50270
all 50271
all 50272
all 50273
spec 611 542 6058
spec 50274 1 50275
spec 50265 5 50276
spec 50257 127 50277
spec 50245 17 50278
spec 50232 142 50279
mp 188 50280 6058
mp 50210 50281 6058
mp 50204 50282 6058
mp 27865 50224 50283
= 864 183
imp 50285 89
all 50286
imp 50287 89
* 6 394
+ 50289 142
= 50290 549
+ 58 17
= 50292 549
imp 50293 50220
imp 50291 50294
imp 50288 50295
= 3230 313
imp 50297 89
all 50298
imp 50299 89
+ 50237 394
= 50301 720
+ 49570 127
= 50303 720
imp 50304 219
imp 50302 50305
imp 50300 50306
all 50307
= 2183 591
imp 50309 89
all 50310
imp 50311 89
+ 49583 542
= 50313 865
imp 50314 50253
imp 50312 50315
all 50316
all 50317
spec 50265 127 50276
spec 50318 5 50319
spec 50308 142 50320
spec 50296 17 50321
mp 50201 50322 6058
mp 50204 50323 6058
mp 50210 50324 6058
mp 50217 50284 50325
mp 4198 6058 50326
+ 50202 5
= 50203 50328
= 14647 42
imp 50330 4198
= 14579 13
imp 50332 23550
all 50333
spec 46 127 6058
spec 50334 5 50335
spec 50331 50202 50336
= 50290 1
= 50226 50292
subst 2391 142 17 50326 30352
refl 50209
law 50341
subst 50339 17 142 50340 50342
= 1 50226
subst 50344 50209 542 6058 50342
subst 21830 50209 50328 50343 50345
subst 50338 542 50328 50346 6058
mp 50329 50337 50347
mp 1009 50327 50348
intro 50349
intro 50350
mp 50210 6058 6058
intro 50352
intro 50353
mp 50212 6058 50354
intro 50355
dne 50356
mp 50210 50351 50357
intro 50358
mp 188 6058 6058
intro 50360
intro 50361
mp 50212 6058 50362
intro 50363
dne 50364
mp 188 50359 50365
intro 50366
= 31325 549
imp 50368 89
imp 3651 50369
imp 50370 89
subst 50371 394 208 6058 6058
mp 50213 50367 50372
intro 50373
mp 50204 6058 6058
intro 50375
intro 50376
mp 50206 6058 50377
intro 50378
dne 50379
mp 50204 50374 50380
intro 50381
mp 50201 6058 6058
intro 50383
intro 50384
mp 50206 6058 50385
intro 50386
dne 50387
mp 50201 50382 50388
intro 50389
+ 25859 142
= 50391 549
imp 50392 89
imp 14686 50393
imp 50394 89
subst 50395 394 208 6058 6058
mp 50207 50390 50396
mp 4201 6058 50397
intro 50398
gen 50399
mp 50178 50197 50400
intro 50401
dne 50402
intro 50403
intro 50404
gen 50405
gen 50406
gen 50407
gen 50408
gen 50409
gen 50410
mp 1021 50175 50411
intro 50412
= 592 2336
imp 50414 89
all 50415
imp 50416 89
+ 2341 142
= 865 50418
imp 50419 89
all 50420
imp 50421 89
imp 50422 89
imp 50417 50423
imp 50424 89
imp 541 4195
imp 50426 89
imp 665 50427
imp 50428 89
imp 28823 50429
imp 50425 50430
imp 27957 50431
= 184 32613
imp 50433 89
all 50434
imp 50435 89
+ 32618 17
= 887 50437
imp 50438 89
all 50439
imp 50440 89
imp 50441 89
imp 50436 50442
imp 50443 89
imp 3560 201
imp 50445 89
imp 123 50446
imp 50447 89
imp 17498 50448
imp 50444 50449
imp 49962 50450
all 50451
imp 750 201
imp 50453 89
imp 123 50454
imp 50455 89
imp 14968 50456
imp 9145 50457
imp 3600 50458
all 50459
all 50460
= 184 9147
imp 50462 89
all 50463
imp 50464 89
+ 9152 17
= 894 50466
imp 50467 89
all 50468
imp 50469 89
imp 50470 89
imp 50465 50471
imp 50472 89
imp 50236 201
imp 50474 89
imp 123 50475
imp 50476 89
imp 1989 50477
imp 50473 50478
imp 14787 50479
all 50480
all 50481
imp 50461 50482
all 50483
= 2 542
imp 50485 89
all 50486
imp 50487 89
imp 23084 201
imp 50489 89
imp 123 50490
imp 50491 89
imp 40461 50492
imp 13145 50493
imp 50488 50494
all 50495
all 50496
ind 50461
spec 13160 1 13198
spec 40465 0 50499
mp 40461 50500 6058
mp 818 50501 6058
subst 1459 1 0 50502 14166
= 695 8655
imp 50504 89
all 50505
imp 50506 89
+ 8660 127
= 894 50508
imp 50509 89
all 50510
imp 50511 89
imp 50512 89
imp 50507 50513
imp 50514 89
= 7 8655
imp 50516 89
all 50517
imp 50518 89
+ 8660 5
= 894 50520
imp 50521 89
all 50522
imp 50523 89
imp 50524 89
imp 50519 50525
imp 50526 89
imp 50527 1010
imp 50515 50528
= 7 2459
imp 50530 89
all 50531
imp 50532 89
+ 2464 5
= 870 50534
imp 50535 89
all 50536
imp 50537 89
imp 50538 89
imp 50533 50539
imp 50540 89
imp 50541 119
imp 23061 50542
all 50543
imp 32388 119
imp 17619 50545
all 50546
all 50547
= 2063 492
imp 50549 89
all 50550
imp 50551 89
imp 50552 89
imp 490 50553
imp 50554 89
= 2063 647
imp 50556 89
all 50557
imp 50558 89
imp 50559 89
imp 646 50560
imp 50561 89
imp 50562 119
imp 50555 50563
all 50564
all 50565
all 50566
spec 660 865 6058
spec 50567 720 50568
spec 50548 0 50569
spec 50544 5 50570
spec 50529 0 50571
mp 13145 50572 6058
mp 4627 50573 6058
subst 1010 0 1 50503 50574
mp 119 45841 50575
mp 123 6058 50576
= 592 0
imp 50578 89
all 50579
imp 50580 89
imp 112 4195
imp 50581 50582
spec 27619 0 27620
spec 50583 17 50584
mp 23084 50585 6058
mp 26119 50586 26121
mp 35322 35323 50587
intro 50588
dne 50589
intro 50590
mp 50489 50577 50591
intro 50592
intro 50593
intro 50594
intro 50595
gen 50596
gen 50597
mp 50497 50498 50598
imp 32794 89
all 50600
spec 40638 17 40651
imp 50249 971
imp 50603 89
imp 132 50604
imp 50605 89
imp 22743 89
all 50607
spec 23271 127 23284
= 3230 593
imp 50610 89
all 50611
imp 50612 89
imp 50613 750
imp 50614 89
imp 147 50615
imp 50616 89
= 394 150
= 142 25
imp 50619 942
imp 50620 89
imp 50621 89
imp 50618 50622
imp 50623 89
imp 50624 89
all 50625
imp 50626 89
imp 50627 89
all 50628
= 695 921
imp 50630 89
all 50631
imp 50632 89
+ 926 127
= 894 50634
imp 50635 89
all 50636
imp 50637 89
imp 50638 89
imp 50633 50639
imp 50640 89
= 592 906
imp 50642 89
all 50643
imp 50644 89
+ 911 142
= 877 50646
imp 50647 89
all 50648
imp 50649 89
imp 50650 89
imp 50645 50651
imp 50652 89
= 3230 887
imp 50654 89
all 50655
imp 50656 89
= 695 33103
imp 50658 89
all 50659
imp 50660 89
+ 33108 127
= 2063 50662
imp 50663 89
all 50664
imp 50665 89
imp 50666 89
imp 50661 50667
imp 50668 89
= 184 13314
imp 50670 89
all 50671
imp 50672 89
+ 13319 17
= 870 50674
imp 50675 89
all 50676
imp 50677 89
imp 50678 89
imp 50673 50679
imp 50680 89
* 1781 877
s 50682
= 864 50683
imp 50684 89
all 50685
imp 50686 89
* 1 50683
+ 50688 394
= 2063 50689
imp 50690 89
all 50691
imp 50692 89
imp 50693 89
imp 50687 50694
imp 50695 89
= 542 41465
= 17 128
imp 50698 45684
imp 50699 89
imp 50700 89
imp 50697 50701
imp 50702 89
imp 50703 89
all 50704
imp 50705 89
imp 50706 89
all 50707
imp 50708 89
imp 13753 50709
imp 50696 50710
imp 50681 50711
imp 50669 50712
imp 50657 50713
= 2183 894
imp 50715 89
all 50716
imp 50717 89
= 592 23214
imp 50719 89
all 50720
imp 50721 89
+ 23219 142
= 2069 50723
imp 50724 89
all 50725
imp 50726 89
imp 50727 89
imp 50722 50728
imp 50729 89
= 695 13352
imp 50731 89
all 50732
imp 50733 89
+ 13357 127
= 877 50735
imp 50736 89
all 50737
imp 50738 89
imp 50739 89
imp 50734 50740
imp 50741 89
* 3283 2063
s 50743
= 184 50744
imp 50745 89
all 50746
imp 50747 89
* 1 50744
+ 50749 17
= 2069 50750
imp 50751 89
all 50752
imp 50753 89
imp 50754 89
imp 50748 50755
imp 50756 89
imp 936 45803
imp 50758 89
imp 50759 89
imp 935 50760
imp 50761 89
imp 50762 89
all 50763
imp 50764 89
imp 50765 89
all 50766
imp 50767 89
imp 13790 50768
imp 50757 50769
imp 50742 50770
imp 50730 50771
imp 50718 50772
all 50773
= 14903 870
imp 50775 89
all 50776
imp 50777 89
= 864 24255
imp 50779 89
all 50780
imp 50781 89
+ 24260 394
= 2377 50783
imp 50784 89
all 50785
imp 50786 89
imp 50787 89
imp 50782 50788
imp 50789 89
* 23845 2069
s 50791
= 184 50792
imp 50793 89
all 50794
imp 50795 89
* 1 50792
+ 50797 17
= 2377 50798
imp 50799 89
all 50800
imp 50801 89
imp 50802 89
imp 50796 50803
imp 50804 89
= 127 45676
= 865 887
imp 50807 201
imp 50808 89
imp 123 50809
imp 50810 89
imp 50811 89
imp 936 50812
imp 50813 89
imp 50814 89
imp 50806 50815
imp 50816 89
imp 50817 89
all 50818
imp 50819 89
imp 50820 89
all 50821
imp 50822 89
imp 30580 50823
imp 50805 50824
imp 40752 50825
imp 50790 50826
imp 50778 50827
all 50828
all 50829
= 8001 877
imp 50831 89
all 50832
imp 50833 89
= 592 24270
imp 50835 89
all 50836
imp 50837 89
+ 24275 142
= 2588 50839
imp 50840 89
all 50841
imp 50842 89
imp 50843 89
imp 50838 50844
imp 50845 89
= 695 30435
imp 50847 89
all 50848
imp 50849 89
+ 30440 127
= 2069 50851
imp 50852 89
all 50853
imp 50854 89
imp 50855 89
imp 50850 50856
imp 50857 89
* 23944 2377
s 50859
= 184 50860
imp 50861 89
all 50862
imp 50863 89
* 1 50860
+ 50865 17
= 2588 50866
imp 50867 89
all 50868
imp 50869 89
imp 50870 89
imp 50864 50871
imp 50872 89
= 887 894
imp 50874 201
imp 50875 89
imp 123 50876
imp 50877 89
imp 50878 89
imp 936 50879
imp 50880 89
imp 50881 89
imp 935 50882
imp 50883 89
imp 50884 89
all 50885
imp 50886 89
imp 50887 89
all 50888
imp 50889 89
imp 30645 50890
imp 50873 50891
imp 50858 50892
imp 50846 50893
imp 50834 50894
all 50895
all 50896
all 50897
= 542 870
imp 50899 201
imp 50900 89
imp 123 50901
imp 50902 89
imp 50903 89
imp 936 50904
imp 50905 89
imp 50906 89
imp 935 50907
imp 50908 89
imp 50909 89
all 50910
imp 50911 89
imp 50912 89
all 50913
imp 50914 89
imp 21674 50915
imp 41235 50916
imp 21869 50917
imp 41223 50918
imp 44971 50919
all 50920
all 50921
all 50922
all 50923
spec 50924 142 6058
spec 50898 5 50925
spec 50830 1 50926
spec 50774 127 50927
spec 50714 17 50928
mp 869 50929 6058
mp 18998 50930 6058
mp 22743 50931 6058
mp 50653 50932 6058
mp 50641 50933 6058
= 2183 1780
imp 50935 89
all 50936
imp 50937 89
imp 50938 30113
imp 50939 89
imp 43378 50940
imp 50941 89
= 14903 1940
imp 50943 89
all 50944
imp 50945 89
imp 50946 30135
imp 50947 89
imp 43393 50948
imp 50949 89
subst 14539 394 150 6058 14541
+ 394 127
+ 50952 1
= 50953 5
imp 50954 89
all 50955
imp 50956 89
subst 2391 142 25 6058 30352
= 50953 41465
imp 50959 89
all 50960
imp 50961 89
imp 136 50962
imp 43378 50963
= 48572 505
imp 50965 89
all 50966
imp 50967 89
imp 123 50968
imp 43393 50969
all 50970
= 14700 150
imp 50972 89
all 50973
imp 50974 89
imp 123 50975
imp 14465 50976
all 50977
all 50978
spec 159 127 6058
spec 50979 17 50980
spec 50971 5 50981
spec 50964 1 50982
imp 44402 750
imp 50984 89
imp 147 50985
= 12873 894
imp 50987 89
all 50988
imp 50989 89
= 12878 870
imp 50991 89
all 50992
imp 50993 89
= 7 30413
imp 50995 89
all 50996
imp 50997 89
+ 30418 5
= 2063 50999
imp 51000 89
all 51001
imp 51002 89
imp 51003 89
imp 50998 51004
imp 51005 89
= 8001 720
imp 51007 89
all 51008
imp 51009 89
imp 51010 14686
imp 51011 89
imp 3859 51012
imp 51013 89
imp 51006 51014
imp 50790 51015
imp 50994 51016
= 12899 877
imp 51018 89
all 51019
imp 51020 89
= 184 24270
imp 51022 89
all 51023
imp 51024 89
+ 24275 17
= 2588 51026
imp 51027 89
all 51028
imp 51029 89
imp 51030 89
imp 51025 51031
imp 51032 89
= 7 30435
imp 51034 89
all 51035
imp 51036 89
+ 30440 5
= 2069 51038
imp 51039 89
all 51040
imp 51041 89
imp 51042 89
imp 51037 51043
imp 51044 89
= 2473 865
imp 51046 89
all 51047
imp 51048 89
imp 51049 201
imp 51050 89
imp 123 51051
imp 51052 89
imp 51045 51053
imp 51033 51054
imp 51021 51055
all 51056
spec 51057 127 6058
spec 51017 17 51058
spec 30468 887 30469
mp 30462 51060 30471
mp 50718 51061 6058
mp 50990 51059 51062
mp 50730 51063 6058
mp 50742 51064 6058
mp 147 6058 6058
intro 51066
intro 51067
mp 50986 51065 51068
intro 51069
dne 51070
mp 147 50983 51071
mp 123 51072 6058
subst 50957 25 142 50958 51073
subst 50220 150 394 50951 51074
mp 43393 6058 51075
s 50952
+ 51077 1
= 51078 5
imp 51079 89
all 51080
imp 51081 89
imp 17665 89
= 51078 41465
imp 51084 89
all 51085
imp 51086 89
imp 136 51087
imp 30113 51088
s 45815
+ 51090 1
= 51091 505
imp 51092 89
all 51093
imp 51094 89
imp 123 51095
imp 30135 51096
all 51097
s 14699
+ 51099 1
= 51100 150
imp 51101 89
all 51102
imp 51103 89
imp 123 51104
imp 31585 51105
all 51106
all 51107
spec 802 127 6058
spec 51108 17 51109
spec 51098 5 51110
spec 51089 1 51111
mp 50984 6058 6058
intro 51113
intro 51114
mp 50986 51065 51115
intro 51116
dne 51117
= 720 1
imp 51119 89
imp 51120 20696
imp 14516 51121
spec 225 549 6058
spec 51122 542 51123
= 8001 6
imp 51125 89
all 51126
imp 51127 89
imp 51128 14516
spec 282 549 6058
spec 51129 542 51130
mp 50946 51131 6058
mp 44398 51124 51132
mp 51083 51133 6058
mp 44402 51118 51134
mp 750 51112 51135
mp 123 51136 6058
mp 797 6058 51137
intro 51138
= 7 148
imp 51140 89
all 51141
imp 51142 89
= 1 148
refl 150
law 51145
subst 51144 150 1276 48322 51146
s 48869
+ 51148 1
= 51149 5
imp 51150 89
all 51151
imp 51152 89
subst 48642 25 42 48039 48644
= 51149 18
imp 51155 89
all 51156
imp 51157 89
imp 3859 51158
imp 971 51159
s 48563
+ 51161 1
= 51162 150
imp 51163 89
all 51164
imp 51165 89
imp 123 51166
imp 27587 51167
all 51168
all 51169
spec 802 5 6058
spec 51170 1 51171
spec 800 127 51172
spec 51160 17 51173
refl 549
law 51175
subst 32824 549 542 6058 51176
mp 937 6058 51177
mp 201 51174 51178
mp 147 51179 51071
subst 51153 42 25 51154 51180
subst 51143 1276 150 51147 51181
mp 797 6058 51182
intro 51183
mp 51083 51139 51184
intro 51185
dne 51186
subst 51082 25 142 50958 51187
subst 3633 150 394 50951 51188
intro 51189
mp 50947 51076 51190
intro 51191
intro 51192
mp 938 6058 6058
intro 51194
intro 51195
mp 940 6058 51196
intro 51197
dne 51198
mp 938 51193 51199
intro 51200
mp 123 6058 6058
intro 51202
intro 51203
mp 940 6058 51204
intro 51205
dne 51206
mp 123 51201 51207
intro 51208
mp 941 6058 6058
intro 51210
intro 51211
mp 50620 6058 51212
intro 51213
dne 51214
mp 941 51209 51215
intro 51216
mp 50619 6058 6058
intro 51218
intro 51219
mp 50620 6058 51220
intro 51221
dne 51222
mp 50619 51217 51223
intro 51224
mp 50621 6058 6058
intro 51226
intro 51227
mp 50623 6058 51228
intro 51229
dne 51230
mp 50621 51225 51231
intro 51232
mp 50618 6058 6058
intro 51234
intro 51235
mp 50623 6058 51236
intro 51237
dne 51238
mp 50618 51233 51239
intro 51240
mp 50624 51241 6058
mp 50950 6058 51242
intro 51243
gen 51244
mp 50626 6058 51245
intro 51246
dne 51247
mp 50942 6058 51248
intro 51249
gen 51250
mp 50629 50934 51251
intro 51252
dne 51253
mp 50617 6058 51254
intro 51255
gen 51256
mp 50608 50609 51257
intro 51258
dne 51259
mp 50606 6058 51260
intro 51261
gen 51262
mp 50601 50602 51263
intro 51264
dne 51265
intro 51266
intro 51267
intro 51268
gen 51269
gen 51270
intro 51271
gen 51272
mp 50484 50599 51273
spec 50461 127 51274
spec 50452 17 51275
spec 50432 5 51276
spec 107 127 6058
mp 27947 51277 51278
mp 848 51279 6058
mp 863 51280 6058
intro 51281
intro 51282
intro 51283
intro 51284
intro 51285
gen 51286
gen 51287
gen 51288
gen 51289
gen 51290
gen 51291
gen 51292
gen 51293
mp 988 50413 51294
intro 51295
+ 591 17
+ 51297 1
= 51298 150
imp 51299 89
all 51300
imp 51301 89
= 793 51297
imp 51303 89
all 51304
imp 51305 89
+ 593 127
= 51078 51307
imp 51308 89
all 51309
imp 51310 89
+ 51307 1
= 51312 5
imp 51313 89
all 51314
imp 51315 89
imp 51316 51082
imp 51311 51317
+ 542 142
s 51319
+ 51320 1
= 51321 17
imp 51322 89
all 51323
imp 51324 89
= 51321 5
imp 51326 89
all 51327
imp 51328 89
imp 123 51329
imp 51325 51330
all 51331
+ 313 5
s 150
spec 140 51334 6058
spec 51332 51333 51335
spec 51318 25 51336
= 51334 51333
= 792 1
imp 51339 51082
spec 125 51334 6058
spec 51340 51333 51341
= 1 51297
s 143
= 592 51344
spec 11 127 6058
spec 51345 5 51346
refl 51333
law 51348
subst 51343 51333 51334 51347 51349
mp 51338 51342 51350
mp 51306 51337 51351
= 51312 41465
imp 51353 89
all 51354
imp 51355 89
imp 136 51356
imp 30113 51357
+ 1780 17
+ 51359 1
= 51360 505
imp 51361 89
all 51362
imp 51363 89
imp 123 51364
imp 30135 51365
all 51366
+ 1940 17
+ 51368 1
= 51369 150
imp 51370 89
all 51371
imp 51372 89
imp 123 51373
imp 31585 51374
all 51375
all 51376
spec 159 313 6058
spec 51377 17 51378
spec 51367 5 51379
spec 51358 1 51380
mp 750 51381 6058
mp 123 51382 6058
mp 51302 51352 51383
intro 51384
intro 51385
gen 51386
gen 51387
gen 51388
gen 51389
mp 803 51296 51390
intro 51391
imp 409 790
all 51393
all 51394
imp 24731 790
spec 51394 208 6058
spec 51396 1 51397
mp 24727 51398 24743
gen 51399
intro 51400
all 51396
imp 51394 51402
all 51403
imp 24753 790
all 51405
ind 51394
mp 51406 51407 24768
imp 4602 89
imp 1564 89
imp 4589 51410
imp 51411 89
imp 51412 89
all 51413
imp 771 51410
imp 51415 89
imp 51416 89
all 51417
imp 51418 89
spec 51417 1 6058
mp 4589 6058 6058
mp 1564 51421 6058
intro 51422
mp 51412 51420 51423
intro 51424
mp 51419 6058 51425
intro 51426
dne 51427
intro 51428
gen 51429
mp 4602 6058 51430
intro 51431
dne 51432
= 765 127
imp 51434 775
imp 51435 89
imp 51436 89
imp 259 51437
imp 51438 89
imp 51439 89
imp 255 51440
imp 51441 89
imp 51442 89
all 51443
imp 51444 89
imp 51445 89
all 51446
imp 51447 89
= 765 142
imp 51449 775
imp 51450 89
imp 51451 89
imp 259 51452
imp 51453 89
imp 51454 89
imp 255 51455
imp 51456 89
imp 51457 89
all 51458
imp 51459 89
imp 51460 89
all 51461
imp 51462 89
imp 967 790
spec 51464 1 6058
= 1559 3155
imp 51466 89
all 51467
imp 51468 89
= 1559 24888
imp 51470 89
all 51471
imp 51472 89
* 24888 5
= 24796 51474
imp 51475 89
all 51476
imp 51477 89
imp 123 51478
imp 255 51479
imp 51473 51480
= 1559 3842
imp 51482 89
all 51483
imp 51484 89
= 24796 24958
imp 51486 89
all 51487
imp 51488 89
imp 123 51489
imp 255 51490
imp 51485 51491
all 51492
spec 24817 369 24818
spec 51493 1 51494
spec 51481 1 51495
= 7 24888
imp 51497 89
all 51498
imp 51499 89
= 246 51
imp 51501 89
all 51502
imp 51503 89
+ 36376 1
= 51505 163
imp 51506 89
all 51507
imp 51508 89
imp 259 51509
imp 51504 51510
imp 1563 51511
spec 24815 51 24819
spec 51512 5 51513
imp 28213 89
spec 27135 5 27136
imp 24701 89
spec 24830 5 24831
mp 23080 51518 23094
= 765 0
* 4245 5
= 51521 1
= 51521 64
* 4245 1
refl 51524
law 51525
subst 51523 4245 0 28419 51526
subst 51522 48 0 46900 51527
subst 51520 0 5 24706 51528
* 3155 5
= 1 51530
refl 767
law 51532
subst 51531 767 17 6058 51533
subst 21473 767 0 51529 51534
mp 1022 6058 51535
intro 51536
subst 206 0 5 6058 24857
mp 1023 51537 51538
intro 51539
mp 51517 51519 51540
mp 255 51516 51541
subst 772 51 5 6058 27143
mp 4281 6058 51543
intro 51544
mp 51515 51542 51545
mp 4291 51514 51546
mp 51504 51547 30022
mp 255 51548 51541
subst 51500 4251 51 18505 51549
mp 51469 51496 51550
= 24877 0
mul0 369
law 51553
subst 51552 0 1 14167 51554
subst 21473 767 0 51555 51534
mp 1022 6058 51556
intro 51557
mp 206 51558 24858
intro 51559
mp 14160 24833 51560
mp 259 51551 51561
mp 107 51562 24863
subst 28132 767 17 6058 51563
subst 967 55 1 24795 51564
mp 453 51465 51565
mp 259 51566 51561
= 765 394
imp 51568 775
imp 51569 89
imp 51570 89
imp 259 51571
imp 51572 89
imp 51573 89
imp 255 51574
imp 51575 89
imp 51576 89
all 51577
imp 51578 89
imp 51579 89
all 51580
imp 51581 89
= 765 542
imp 51583 775
imp 51584 89
imp 51585 89
imp 259 51586
imp 51587 89
imp 51588 89
imp 255 51589
imp 51590 89
imp 51591 89
all 51592
imp 51593 89
imp 51594 89
all 51595
imp 51596 89
* 764 17
= 51598 394
all 24669
imp 51600 89
imp 51599 51601
imp 51602 89
imp 51603 89
imp 259 51604
imp 51605 89
imp 51606 89
imp 523 51607
imp 51608 89
imp 51609 89
all 51610
imp 51611 89
spec 51595 5 6058
= 246 1003
imp 51614 89
all 51615
imp 51616 89
* 268 268
* 51618 5
= 51619 142
imp 51620 775
imp 51621 89
imp 51622 89
imp 51617 51623
imp 51624 89
imp 51625 89
imp 255 51626
imp 51627 89
spec 51610 268 6058
= 246 1215
imp 51630 89
all 51631
imp 51632 89
imp 259 51633
imp 1351 51634
spec 266 127 6058
spec 51635 1 51636
* 24888 17
* 764 127
= 51639 0
subst 3536 127 0 6058 23797
* 4245 127
= 51642 1
= 51642 2914
* 4245 17
refl 51645
law 51646
subst 51644 4245 0 28419 51647
subst 51643 40445 0 25808 51648
subst 51640 0 127 51641 51649
= 1 3843
refl 51638
law 51652
subst 51651 51638 142 6058 51653
subst 4776 51638 0 51650 51654
mp 1345 6058 51655
intro 51656
mp 1574 51657 31688
intro 51658
mp 31680 31687 51659
mp 389 51637 51660
mp 259 51661 6058
mp 51617 6058 51662
* 1003 1003
* 51664 17
= 51665 1
* 24888 765
* 369 17
* 3842 51668
= 51669 1
= 51669 24952
refl 51667
law 51672
subst 51671 765 17 6058 51673
subst 51670 51638 142 6058 51674
* 5 24888
* 1 51676
* 1 51677
= 1 51669
* 1 64
* 24888 51680
* 5 24905
* 3842 51682
= 51683 1
* 1 3704
* 1 51685
* 127 51686
* 5 42268
* 142 51688
= 51689 1
* 127 51685
* 1 51691
* 142 42268
* 5 51693
= 51694 59
= 51693 1
* 127 3704
* 1 51697
* 142 4503
* 5 51699
= 51700 59
= 51699 1
* 3704 127
spec 25873 127 25876
* 163 127
* 161 142
= 51706 24983
refl 51705
law 51708
subst 51707 163 3704 25879 51709
= 1 51706
spec 25885 127 25886
subst 51711 51705 51697 51712 51709
subst 51702 51705 51703 51710 51713
subst 51702 51703 51676 51704 51714
refl 51698
law 51716
subst 51701 51697 51676 51715 51717
* 2914 3704
spec 24977 3704 24979
* 268 3704
* 1003 4503
* 1 4503
= 51722 51723
refl 51721
law 51725
subst 51724 268 2914 24987 51726
= 1 51722
spec 24994 3704 25000
subst 51728 51721 51691 51729 51726
subst 51696 51721 51719 51727 51730
subst 51696 51719 51698 51720 51731
subst 51696 51698 51677 51718 51732
refl 51692
law 51734
subst 51695 51691 51677 51733 51735
* 2914 51685
spec 24977 51685 24979
* 268 51685
* 1003 42268
* 1 42268
= 51740 51741
refl 51739
law 51743
subst 51742 268 2914 24987 51744
= 1 51740
spec 24994 51685 25000
subst 51746 51739 51687 51747 51744
subst 51690 51739 51737 51745 51748
subst 51690 51737 51692 51738 51749
subst 51690 51692 51678 51736 51750
* 127 51680
* 127 51752
* 142 51682
* 142 51754
= 51755 1096
= 51754 1
* 127 64
* 1 51758
* 142 24905
* 5 51760
= 51761 59
= 51760 1
* 1 163
* 5 161
= 51765 59
refl 51764
law 51767
subst 51766 163 3704 25879 51768
* 2914 5
spec 24977 5 24979
* 268 5
* 1003 17
= 51773 25092
refl 51772
law 51775
subst 51774 268 2914 24987 51776
= 1 51773
spec 24994 5 25000
subst 51778 51772 51758 51779 51776
subst 51763 51772 51770 51777 51780
subst 51763 51770 51764 51771 51781
subst 51763 51764 51685 51769 51782
refl 51759
law 51784
subst 51762 51758 51685 51783 51785
* 2914 64
spec 24977 64 24979
* 268 64
* 1003 24905
* 1 24905
= 51790 51791
refl 51789
law 51793
subst 51792 268 2914 24987 51794
= 1 51790
spec 24994 64 25000
subst 51796 51789 51752 51797 51794
subst 51757 51789 51787 51795 51798
subst 51757 51787 51759 51788 51799
subst 51757 51759 51686 51786 51800
refl 51753
law 51802
subst 51756 51752 51686 51801 51803
spec 25009 51680 25010
subst 51684 51753 51687 51804 51805
subst 51684 51687 51678 51751 51806
* 5 59
= 767 51808
spec 85 1 24978
spec 51809 5 51810
subst 51671 765 51680 51811 51673
subst 51670 51681 51678 51807 51812
subst 51679 51667 51678 51813 51673
* 1 24968
* 51815 5
* 5 3842
* 5 51817
* 51818 17
= 51819 1
* 24968 5
* 1 51821
* 51817 17
* 5 51823
= 51824 59
= 51823 1
* 1 51474
* 3842 17
* 5 51828
= 51829 59
= 51828 1
* 127 163
* 142 161
= 51833 1096
refl 51832
law 51835
subst 51834 163 3704 25879 51836
spec 25009 5 25010
subst 51831 51832 51697 51837 51838
subst 51831 51697 51676 51715 51839
refl 51827
law 51841
subst 51830 51474 51676 51840 51842
* 51817 1
* 5 24952
= 51844 51845
spec 85 24888 24978
spec 51846 5 51847
subst 51826 51827 51677 51843 51848
refl 51822
law 51850
subst 51825 51821 51677 51849 51851
* 51818 1
* 5 51844
= 51853 51854
spec 85 24968 24978
spec 51855 5 51856
subst 51820 51822 51678 51852 51857
= 51665 25092
= 51664 1
* 2914 2914
* 24971 24971
= 51862 1
* 1 24970
* 5 24972
= 51865 59
refl 51864
law 51867
subst 51866 24970 24968 25004 51868
spec 24977 2914 24979
subst 51863 51864 51815 51869 51870
* 2914 268
* 24971 1003
= 51873 24975
refl 51872
law 51875
subst 51874 268 2914 24987 51876
* 1 1003
= 51664 51878
refl 51618
law 51880
subst 51879 268 2914 24987 51881
subst 51860 51872 51861 51877 51882
subst 51860 51861 51815 51871 51883
refl 51619
law 51885
subst 51859 51618 51815 51884 51886
subst 51666 51816 51678 51858 51887
subst 51666 51678 51667 51814 51888
subst 51666 51667 142 51675 51889
mp 51620 6058 51890
mp 774 51891 6058
intro 51892
mp 51622 51663 51893
intro 51894
mp 51625 22783 51895
intro 51896
mp 51628 51629 51897
intro 51898
mp 51612 51613 51899
intro 51900
intro 51901
mp 774 6058 6058
intro 51903
intro 51904
mp 776 6058 51905
intro 51906
dne 51907
mp 774 51902 51908
intro 51909
mp 766 6058 6058
intro 51911
intro 51912
mp 776 6058 51913
intro 51914
dne 51915
mp 766 51910 51916
intro 51917
mp 777 6058 6058
intro 51919
intro 51920
mp 779 6058 51921
intro 51922
dne 51923
mp 777 51918 51924
intro 51925
mp 779 6058 22722
intro 51927
dne 51928
mp 259 51926 51929
intro 51930
mp 780 6058 6058
intro 51932
intro 51933
mp 782 6058 51934
intro 51935
dne 51936
mp 780 51931 51937
intro 51938
mp 782 6058 22785
intro 51940
dne 51941
mp 255 51939 51942
intro 51943
mp 783 51944 6058
mp 51597 6058 51945
intro 51946
gen 51947
mp 785 6058 51948
intro 51949
dne 51950
mp 51582 6058 51951
intro 51952
gen 51953
mp 788 51567 51954
intro 51955
dne 51956
intro 51957
mp 207 51958 51558
intro 51959
mp 4223 51960 51537
intro 51961
mp 4475 51962 24841
mp 51463 6058 51963
intro 51964
gen 51965
mp 4588 6058 51966
intro 51967
dne 51968
intro 51969
mp 51411 6058 28539
intro 51971
dne 51972
mp 1564 51970 51973
intro 51974
intro 51421
intro 51976
mp 51411 6058 51977
intro 51978
dne 51979
mp 4589 51975 51980
intro 51981
mp 51412 51982 6058
mp 51448 6058 51983
intro 51984
gen 51985
mp 51414 51433 51986
intro 51987
dne 51988
mp 789 6058 51989
intro 51990
= 765 5
imp 51992 775
imp 51993 89
imp 51994 89
imp 259 51995
imp 51996 89
imp 51997 89
imp 255 51998
imp 51999 89
imp 52000 89
all 52001
imp 52002 89
spec 787 1 6058
* 4251 1
= 52005 1
imp 52006 51409
imp 52007 89
imp 52008 89
imp 51504 52009
imp 52010 89
imp 52011 89
imp 259 52012
imp 52013 89
spec 52001 51 6058
mp 51504 6058 30022
* 4251 5
= 52017 1
= 52017 64
refl 52005
law 52020
subst 52019 4251 51 18505 52021
subst 52018 55 1 24795 52022
mp 52006 6058 52023
mp 4602 52024 6058
intro 52025
mp 52008 52016 52026
intro 52027
mp 52011 22720 52028
intro 52029
mp 52014 52015 52030
intro 52031
mp 52003 52004 52032
intro 52033
mp 789 6058 52034
intro 52035
mp 51409 51991 52036
intro 52037
dne 52038
intro 52039
intro 52040
mp 453 51465 25253
intro 52042
gen 52043
mp 51394 52041 52044
intro 52045
gen 52046
intro 52047
gen 52048
mp 51404 51408 52049
mp 51395 51401 52050
mp 791 51392 52051
intro 52052
= 752 31936
imp 52054 89
all 52055
imp 52056 89
* 593 127
= 36184 52058
imp 52059 89
all 52060
imp 52061 89
+ 52058 1
= 52063 5
imp 52064 89
all 52065
imp 52066 89
= 36184 5
imp 52068 89
all 52069
imp 52070 89
imp 52067 52071
imp 52062 52072
s 28673
+ 52074 1
= 52075 17
imp 52076 89
all 52077
imp 52078 89
= 52075 5
imp 52080 89
all 52081
imp 52082 89
imp 123 52083
imp 52079 52084
all 52085
s 163
spec 140 52087 6058
spec 52086 49583 52088
spec 52073 70 52089
+ 161 51
+ 52091 1
= 52092 31936
imp 52093 89
all 52094
imp 52095 89
= 752 52091
imp 52097 89
all 52098
imp 52099 89
+ 25844 51
= 36184 52101
imp 52102 89
all 52103
imp 52104 89
+ 52101 1
= 52106 5
imp 52107 89
all 52108
imp 52109 89
imp 52110 52071
imp 52105 52111
+ 163 51
spec 52086 52113 52088
spec 52112 49583 52114
= 52087 52113
= 751 1
imp 52117 52071
spec 125 52087 6058
spec 52118 52113 52119
+ 51 3704
= 1 52091
= 52091 1
+ 3704 51
+ 4503 1
+ 1 4503
= 52125 52126
spec 15 3704 6058
spec 52127 51 52128
= 52091 13921
refl 52113
law 52131
subst 52130 163 3704 25879 52132
subst 52123 52124 52121 52129 52133
subst 52122 52113 52121 52134 52132
+ 4503 51
= 1 52136
= 52136 1
+ 3704 0
s 52139
+ 4503 0
s 52141
= 52142 208
add0 3704
law 52144
refl 52140
law 52146
subst 52143 52139 3704 52145 52147
addS 3704 0
law 52149
subst 52138 52140 36405 52148 52150
refl 52124
law 52152
subst 52137 52124 36405 52151 52153
= 751 208
refl 52087
law 52156
subst 52155 163 3704 25879 52157
subst 52117 36405 52124 52154 52158
subst 52117 52124 52121 52129 52159
subst 52117 52121 52113 52135 52160
mp 52116 52120 52161
mp 52100 52115 52162
+ 161 17
+ 52164 1
= 52165 31936
imp 52166 89
all 52167
imp 52168 89
= 52092 52164
imp 52170 89
all 52171
imp 52172 89
+ 25844 127
= 52106 52174
imp 52175 89
all 52176
imp 52177 89
+ 52174 1
= 52179 5
imp 52180 89
all 52181
imp 52182 89
imp 52183 52110
imp 52178 52184
+ 28673 51
+ 52186 1
= 52187 17
imp 52188 89
all 52189
imp 52190 89
= 52187 5
imp 52192 89
all 52193
imp 52194 89
imp 123 52195
imp 52191 52196
all 52197
+ 163 5
spec 140 52113 6058
spec 52198 52199 52200
spec 52185 49583 52201
= 162 161
imp 52203 89
all 52204
imp 52205 89
= 50103 25844
imp 52207 89
all 52208
imp 52209 89
+ 25844 5
= 52106 52211
imp 52212 89
all 52213
imp 52214 89
imp 259 52215
imp 52210 52216
+ 28673 1
= 52218 28673
imp 52219 89
all 52220
imp 52221 89
+ 28673 17
+ 52223 1
+ 28673 5
= 52224 52225
imp 52226 89
all 52227
imp 52228 89
imp 123 52229
imp 52222 52230
all 52231
+ 28688 1
= 52233 127
imp 52234 89
all 52235
imp 52236 89
+ 28688 17
+ 52238 1
= 52239 150
imp 52240 89
all 52241
imp 52242 89
imp 123 52243
imp 52237 52244
all 52245
all 52246
spec 159 163 6058
spec 52247 163 52248
spec 52232 51 52249
spec 52217 5 52250
spec 107 163 6058
mp 52206 52251 52252
mp 255 52253 6058
mp 52173 52202 52254
= 52199 49583
= 52164 1
imp 52257 52183
spec 125 52199 6058
spec 52258 49583 52259
+ 5 3704
= 1 31936
= 31936 1
* 14623 5
* 14562 17
= 52265 1
+ 1765 163
+ 5201 161
= 52268 1
+ 5 163
+ 17 161
= 52271 25
refl 52270
law 52273
subst 52272 163 3704 25879 52274
+ 1 161
= 52268 52276
spec 56 5 6058
refl 52267
law 52279
subst 52277 1765 5 52278 52280
subst 52269 52270 52261 52275 52281
spec 31495 5 31496
subst 52266 52267 52261 52282 52283
= 31936 25092
refl 49583
law 52286
subst 52285 313 14623 14669 52287
subst 52263 52264 52261 52284 52288
subst 52262 49583 52261 52289 52287
+ 3704 5
spec 52127 5 52128
= 52164 42
refl 52199
law 52294
subst 52293 163 3704 25879 52295
subst 52257 52291 52261 52292 52296
subst 52257 52261 49583 52290 52297
mp 52256 52260 52298
mp 52169 52255 52299
mp 52096 52163 52300
mp 52057 52090 52301
= 52063 1003
imp 52303 89
all 52304
imp 52305 89
imp 136 52306
imp 30113 52307
= 27602 1215
imp 52309 89
all 52310
imp 52311 89
imp 123 52312
imp 30135 52313
all 52314
spec 31594 17 31595
spec 52315 5 52316
spec 52308 1 52317
mp 750 52318 6058
mp 123 52319 6058
mp 35386 52302 52320
intro 52321
intro 52322
intro 52323
gen 52324
gen 52325
gen 52326
gen 52327
mp 763 52053 52328
intro 52329
imp 393 298
imp 259 52331
all 52332
= 48564 5
imp 52334 89
all 52335
imp 52336 89
imp 52337 89
imp 52333 52338
imp 52339 89
imp 52340 89
imp 259 52341
imp 52342 89
imp 52343 89
all 52344
+ 542 127
+ 52346 1
= 52347 5
imp 52348 89
all 52349
imp 52350 89
imp 52351 89
imp 301 52352
imp 52353 89
imp 52354 89
imp 259 52355
imp 52356 89
imp 52357 89
all 52358
imp 52359 89
spec 311 128 6058
spec 52360 5 52361
imp 2867 33768
all 52363
all 52364
imp 52365 89
imp 2957 52366
imp 52367 89
imp 52368 89
all 52369
imp 52370 89
imp 52371 89
all 52372
imp 52373 89
imp 729 680
imp 713 52375
all 52376
all 52377
imp 52378 89
all 52379
imp 32554 298
imp 259 52381
all 52382
imp 2990 680
imp 2867 52384
all 52385
all 52386
imp 52387 89
all 52388
imp 52389 89
imp 1915 52390
imp 52383 52391
imp 259 52392
imp 3516 680
imp 541 52394
all 52395
all 52396
imp 52397 89
all 52398
imp 52399 89
imp 13413 52400
imp 301 52401
imp 259 52402
all 52403
imp 15533 680
imp 541 52405
all 52406
all 52407
imp 52408 89
all 52409
imp 52410 89
imp 14347 52411
imp 301 52412
imp 259 52413
all 52414
all 52415
spec 693 142 6058
spec 52416 127 52417
spec 52404 17 52418
spec 52393 1 52419
mp 259 52420 6058
mp 52333 52421 6058
= 1735 48563
imp 52423 89
all 52424
imp 52425 89
= 1911 52346
imp 52427 89
all 52428
imp 52429 89
imp 52351 1915
imp 52430 52431
spec 13416 41465 13417
spec 52432 1 52433
= 41465 41465
spec 52424 5 6058
refl 41465
law 52437
mp 52435 52436 52438
intro 52439
mp 52426 52434 52440
mp 52337 52441 6058
mp 3859 52422 52442
= 864 31099
imp 52444 89
all 52445
imp 52446 89
+ 31104 394
= 17 52448
imp 52449 89
all 52450
imp 52451 89
imp 52452 89
imp 52447 52453
imp 52454 89
imp 3516 355
imp 14832 52456
all 52457
all 52458
imp 52459 89
imp 52455 52460
imp 52461 89
imp 52462 89
all 52463
imp 52464 89
imp 52465 89
all 52466
imp 52467 89
s 52058
= 592 52469
imp 52470 89
all 52471
imp 52472 89
* 1 52469
+ 52474 142
= 5 52475
imp 52476 89
all 52477
imp 52478 89
imp 52479 89
imp 52473 52480
imp 52481 89
= 142 31743
imp 52483 89
all 52484
imp 52485 89
imp 52486 89
imp 31741 52487
imp 52488 89
= 127 31743
imp 52490 89
all 52491
imp 52492 89
imp 52493 89
imp 31741 52494
imp 52495 89
imp 52489 52496
imp 2867 52497
all 52498
all 52499
imp 52500 89
imp 52482 52501
imp 52502 89
imp 52503 89
all 52504
imp 32554 446
imp 259 52506
all 52507
imp 50220 527
imp 259 52509
all 52510
= 184 32153
imp 52512 89
all 52513
imp 52514 89
+ 32158 17
= 5 52516
imp 52517 89
all 52518
imp 52519 89
imp 52520 89
imp 52515 52521
imp 52522 89
= 394 551
imp 52524 89
all 52525
imp 52526 89
imp 52527 89
imp 548 52528
imp 52529 89
imp 52530 565
imp 14832 52531
all 52532
all 52533
imp 52534 89
imp 52523 52535
imp 52536 89
imp 52537 89
all 52538
imp 52539 89
imp 294 52540
imp 52511 52541
imp 523 52542
imp 294 398
imp 259 52544
all 52545
= 5 5221
imp 52547 89
all 52548
imp 52549 89
imp 52550 89
imp 5219 52551
imp 52552 89
= 542 722
imp 52554 89
all 52555
imp 52556 89
imp 52557 89
imp 719 52558
imp 52559 89
= 127 722
imp 52561 89
all 52562
imp 52563 89
imp 52564 89
imp 719 52565
imp 52566 89
imp 52560 52567
imp 541 52568
all 52569
all 52570
imp 52571 89
imp 52553 52572
imp 52573 89
imp 52574 89
all 52575
imp 52576 89
imp 393 52577
imp 52546 52578
imp 389 52579
all 52580
spec 581 1 6058
spec 580 5 52582
spec 52581 127 52583
spec 52543 17 52584
mp 255 52585 6058
mp 52508 52586 6058
= 52347 17
imp 52588 89
all 52589
imp 52590 89
= 128 52346
imp 52592 89
all 52593
imp 52594 89
+ 549 142
= 143 52596
imp 52597 89
all 52598
imp 52599 89
+ 52596 1
= 52601 5
imp 52602 89
all 52603
imp 52604 89
imp 52605 665
imp 52600 52606
spec 49099 48563 49100
spec 52607 5 52608
= 41486 48563
spec 52593 394 6058
spec 31349 394 31350
mp 52610 52611 52612
intro 52613
mp 52595 52609 52614
mp 52591 52615 6058
mp 132 52587 52616
imp 2587 355
imp 3210 52618
all 52619
all 52620
imp 52621 89
imp 3245 52622
imp 52623 89
imp 52624 89
all 52625
imp 52626 89
imp 52627 89
all 52628
imp 52629 89
spec 52628 1 6058
imp 2990 52496
imp 2867 52632
all 52633
all 52634
imp 52635 89
imp 52482 52636
imp 52637 89
spec 52463 17 6058
mp 52482 6058 6058
= 394 3528
imp 52641 89
all 52642
imp 52643 89
imp 52644 89
imp 3527 52645
imp 52646 89
= 142 3528
imp 52648 89
all 52649
imp 52650 89
imp 52651 89
imp 3527 52652
imp 52653 89
imp 52647 52654
imp 14828 52655
= 394 722
imp 52657 89
all 52658
imp 52659 89
imp 52660 89
imp 719 52661
imp 52662 89
imp 52560 52663
imp 3210 52664
all 52665
spec 52666 5 6058
spec 52656 1 52667
mp 2867 52668 6058
imp 3388 52647
imp 14828 52670
imp 2587 52560
imp 3210 52672
all 52673
spec 52674 5 6058
spec 52671 1 52675
mp 2867 52676 6058
mp 2990 52677 6058
mp 52489 52669 52678
intro 52679
intro 52680
gen 52681
gen 52682
mp 52635 52640 52683
intro 52684
mp 52638 52639 52685
intro 52686
mp 52465 52631 52687
intro 52688
intro 52689
mp 52500 6058 6058
intro 52691
intro 52692
mp 52502 6058 52693
intro 52694
dne 52695
mp 52500 52690 52696
intro 52697
intro 52640
intro 52699
mp 52502 6058 52700
intro 52701
dne 52702
mp 52482 52698 52703
intro 52704
mp 52503 52705 6058
mp 52630 6058 52706
intro 52707
gen 52708
mp 52505 52617 52709
intro 52710
dne 52711
mp 52468 6058 52712
intro 52713
gen 52714
mp 52380 52443 52715
intro 52716
dne 52717
intro 52718
mp 52337 6058 6058
intro 52720
intro 52721
mp 52339 6058 52722
intro 52723
dne 52724
mp 52337 52719 52725
intro 52726
mp 52333 6058 6058
intro 52728
intro 52729
mp 52339 6058 52730
intro 52731
dne 52732
mp 52333 52727 52733
intro 52734
mp 52340 6058 6058
intro 52736
intro 52737
mp 52342 6058 52738
intro 52739
dne 52740
mp 52340 52735 52741
intro 52742
mp 52342 6058 22722
intro 52744
dne 52745
mp 259 52743 52746
intro 52747
mp 52343 52748 6058
mp 52374 6058 52749
intro 52750
gen 52751
mp 52345 52362 52752
intro 52753
dne 52754
gen 52755
gen 52756
gen 52757
gen 52758
mp 746 52330 52759
intro 52760
imp 729 52496
imp 4430 52762
all 52763
all 52764
imp 52765 89
all 52766
imp 52767 89
imp 294 52768
all 52769
spec 52769 5 6058
mp 14461 52771 14744
intro 52772
imp 31737 52762
all 52774
all 52775
imp 52776 89
all 52777
imp 52778 89
imp 453 52779
imp 52769 52780
all 52781
imp 2762 681
all 52783
all 52784
imp 52785 89
all 52786
imp 52787 89
imp 23080 52788
ind 52769
imp 31750 33621
imp 2762 52791
all 52792
all 52793
spec 52786 0 6058
mp 52794 52795 33651
intro 52796
intro 52797
mp 52789 52790 52798
imp 2990 565
imp 3489 52800
all 52801
all 52802
imp 52803 89
all 52804
imp 52805 89
imp 3535 89
all 52807
spec 33451 5 33464
imp 3516 52567
imp 2816 52810
all 52811
all 52812
imp 52813 89
all 52814
imp 52815 89
= 5 856
imp 52817 89
all 52818
imp 52819 89
imp 52820 89
imp 854 52821
imp 52822 89
imp 52663 52567
imp 713 52824
all 52825
all 52826
imp 52827 89
imp 52823 52828
imp 52829 89
imp 52830 89
all 52831
imp 32554 2390
imp 259 52833
all 52834
= 184 17447
imp 52836 89
all 52837
imp 52838 89
+ 17452 17
= 5 52840
imp 52841 89
all 52842
imp 52843 89
imp 52844 89
imp 52839 52845
imp 52846 89
= 542 2983
imp 52848 89
all 52849
imp 52850 89
imp 52851 89
imp 2981 52852
imp 52853 89
= 127 2983
imp 52855 89
all 52856
imp 52857 89
imp 52858 89
imp 2981 52859
imp 52860 89
imp 52854 52861
imp 2867 52862
all 52863
all 52864
imp 52865 89
imp 52847 52866
imp 52867 89
imp 52868 89
all 52869
imp 52870 89
imp 32554 52871
imp 52835 52872
imp 1351 52873
imp 294 24782
imp 259 52875
all 52876
= 5 3991
imp 52878 89
all 52879
imp 52880 89
imp 52881 89
imp 3990 52882
imp 52883 89
= 549 3509
imp 52885 89
all 52886
imp 52887 89
imp 52888 89
imp 3507 52889
imp 52890 89
= 127 3509
imp 52892 89
all 52893
imp 52894 89
imp 52895 89
imp 3507 52896
imp 52897 89
imp 52891 52898
imp 541 52899
all 52900
all 52901
imp 52902 89
imp 52884 52903
imp 52904 89
imp 52905 89
all 52906
imp 52907 89
imp 50220 52908
imp 52877 52909
imp 26178 52910
all 52911
imp 32328 565
imp 541 52913
all 52914
all 52915
imp 52916 89
imp 537 52917
imp 52918 89
imp 52919 89
all 52920
imp 52921 89
imp 294 52922
imp 530 52923
imp 523 52924
all 52925
all 52926
spec 581 5 6058
spec 52927 127 52928
spec 52912 17 52929
spec 52874 1 52930
mp 389 52931 6058
= 8 549
imp 52933 89
all 52934
imp 52935 89
imp 52936 2390
imp 259 52937
spec 52938 1 6058
mp 259 52939 6058
= 143 542
imp 52941 89
all 52942
imp 52943 89
imp 3859 123
imp 26092 52945
spec 139 127 44822
spec 52946 394 52947
mp 393 52948 6058
mp 52944 52949 6058
mp 50220 52940 52950
intro 52951
intro 52952
gen 52953
mp 401 52932 52954
imp 14347 123
imp 32587 52956
spec 139 542 44822
spec 52957 127 52958
imp 40336 3946
imp 2990 3922
all 52961
imp 13271 14915
all 52963
all 52964
spec 586 542 6058
spec 52965 394 52966
spec 52962 17 52967
spec 52960 1 52968
mp 3535 52969 6058
mp 52936 52959 52970
mp 14502 52971 6058
mp 393 52955 52972
imp 2587 52861
imp 3673 52974
all 52975
all 52976
imp 52977 89
all 52978
imp 52979 89
spec 52978 1 6058
= 542 14961
imp 52982 89
all 52983
imp 52984 89
imp 52985 89
imp 14960 52986
imp 52987 89
= 142 14961
imp 52989 89
all 52990
imp 52991 89
imp 52992 89
imp 14960 52993
imp 52994 89
imp 52988 52995
imp 14787 52996
= 394 3509
imp 52998 89
all 52999
imp 53000 89
imp 53001 89
imp 3507 53002
imp 53003 89
imp 52891 53004
imp 14832 53005
all 53006
spec 53007 5 6058
spec 52997 1 53008
mp 713 53009 6058
imp 13172 52988
imp 14787 53011
imp 7265 52891
imp 14832 53013
all 53014
spec 53015 5 6058
spec 53012 1 53016
mp 713 53017 6058
mp 3516 53018 6058
mp 52663 53010 53019
intro 53020
spec 23611 394 23612
spec 23618 394 23619
mp 2816 53023 6058
mp 26097 53022 53024
mp 32560 53025 6058
mp 713 53021 53026
mp 52567 6058 53027
intro 53028
= 142 15154
imp 53030 89
all 53031
imp 53032 89
imp 53033 89
imp 15152 53034
imp 53035 89
subst 1174 5 394 6058 24705
= 7 32613
imp 53038 89
all 53039
imp 53040 89
+ 32618 5
= 887 53042
imp 53043 89
all 53044
imp 53045 89
imp 53046 89
imp 53041 53047
imp 53048 89
= 142 17561
imp 53050 89
all 53051
imp 53052 89
imp 53053 89
imp 17559 53054
imp 53055 89
imp 30128 21541
imp 45728 53057
imp 40764 119
imp 30565 53059
all 53060
spec 50548 394 50569
spec 53061 127 53062
spec 53058 1 53063
mp 32626 53064 6058
mp 53049 53065 6058
subst 53056 127 1 53066 6058
intro 53067
* 6 887
s 53069
= 184 53070
imp 53071 89
all 53072
imp 53073 89
* 1 53070
+ 53075 17
= 894 53076
imp 53077 89
all 53078
imp 53079 89
imp 53080 89
imp 53074 53081
imp 53082 89
subst 14539 394 5 53037 14541
subst 53083 5 394 53084 6058
mp 53049 53068 53085
subst 53036 394 5 53037 53086
mp 52567 6058 53087
intro 53088
mp 32560 53029 53089
intro 53090
dne 53091
intro 53092
intro 53093
gen 53094
gen 53095
mp 52813 52981 53096
intro 53097
intro 53098
mp 52827 6058 6058
intro 53100
intro 53101
mp 52829 6058 53102
intro 53103
dne 53104
mp 52827 53099 53105
intro 53106
mp 52823 6058 6058
intro 53108
intro 53109
mp 52829 6058 53110
intro 53111
dne 53112
mp 52823 53107 53113
intro 53114
mp 52830 53115 6058
mp 52980 6058 53116
intro 53117
gen 53118
mp 52832 52973 53119
intro 53120
dne 53121
mp 52816 6058 53122
intro 53123
gen 53124
mp 52808 52809 53125
intro 53126
dne 53127
mp 52806 6058 53128
intro 53129
gen 53130
mp 52767 43192 53131
intro 53132
dne 53133
intro 53134
imp 201 123
imp 28382 53136
spec 139 208 44822
spec 53137 17 53138
spec 117 1 6058
mp 117 53139 53140
mp 453 53141 6058
mp 294 53135 53142
intro 53143
intro 53144
gen 53145
mp 52782 52799 53146
mp 52770 52773 53147
intro 53148
intro 53149
intro 53150
gen 53151
gen 53152
gen 53153
gen 53154
mp 694 52761 53155
intro 53156
+ 500 5
= 53158 394
imp 53159 89
all 53160
imp 53161 89
imp 53162 89
imp 646 53163
imp 53164 89
+ 500 17
= 53166 394
imp 53167 89
all 53168
imp 53169 89
imp 53170 89
imp 490 53171
imp 53172 89
= 695 850
imp 53174 89
all 53175
imp 53176 89
* 850 1
+ 53178 127
= 53179 542
imp 53180 89
all 53181
imp 53182 89
imp 53183 89
imp 53177 53184
imp 53185 89
+ 53178 5
= 53187 542
imp 53188 89
all 53189
imp 53190 89
imp 53191 89
imp 28800 53192
imp 53193 89
imp 53194 1010
imp 53186 53195
* 17447 1
+ 53197 17
= 53198 549
imp 53199 89
all 53200
imp 53201 89
imp 53202 89
imp 52839 53203
imp 53204 89
+ 53197 5
= 53206 549
imp 53207 89
all 53208
imp 53209 89
imp 53210 89
imp 28815 53211
imp 53212 89
imp 53213 119
imp 53205 53214
all 53215
= 617 720
imp 53217 89
all 53218
imp 53219 89
imp 53220 89
imp 616 53221
imp 53222 89
= 319 720
imp 53224 89
all 53225
imp 53226 89
imp 53227 89
imp 317 53228
imp 53229 89
imp 53230 119
imp 53223 53231
all 53232
all 53233
spec 636 142 6058
spec 53234 332 53235
spec 53216 5 53236
spec 53196 1 53237
imp 28808 53194
* 544 1
+ 53240 5
= 53241 549
imp 53242 89
all 53243
imp 53244 89
imp 53245 89
imp 548 53246
imp 53247 89
imp 558 53248
all 53249
= 720 348
imp 53251 89
all 53252
imp 53253 89
imp 53254 89
imp 337 53255
imp 53256 89
= 339 720
imp 53258 89
all 53259
imp 53260 89
imp 53261 89
imp 337 53262
imp 53263 89
imp 53257 53264
all 53265
all 53266
spec 641 142 6058
spec 53267 127 53268
spec 53250 17 53269
spec 53239 5 53270
mp 499 53271 6058
mp 53173 53238 53272
spec 53239 1 53270
mp 654 53274 6058
mp 53165 53273 53275
intro 53276
intro 53277
gen 53278
gen 53279
gen 53280
gen 53281
gen 53282
mp 661 53157 53283
intro 53284
mp 337 6058 6058
intro 53286
intro 53287
mp 354 6058 53288
intro 53289
dne 53290
mp 337 6058 53291
mp 352 6058 6058
intro 53293
intro 53294
mp 354 6058 53295
intro 53296
dne 53297
spec 53168 1 6058
* 458 5
+ 53300 17
= 53301 1
subst 2391 142 348 6058 30352
= 53301 42
= 500 491
spec 66 333 6058
spec 53305 1 53306
refl 339
law 53308
subst 53304 338 347 53307 53309
subst 53302 348 142 53303 53310
mp 340 53299 53311
intro 53312
mp 53170 6058 53313
intro 53314
gen 53315
mp 351 53298 53316
intro 53317
dne 53318
mp 343 53292 53319
intro 53320
intro 53321
gen 53322
gen 53323
gen 53324
gen 53325
mp 642 53285 53326
intro 53327
imp 603 89
all 53329
+ 598 17
= 599 53331
= 14647 13707
imp 53333 3419
spec 50334 17 50335
spec 53334 598 53335
+ 27588 142
= 53337 1
* 593 1
+ 53339 127
+ 27588 127
= 53340 53341
= 592 1780
imp 53343 89
all 53344
imp 53345 89
+ 2887 127
= 53347 542
+ 53339 142
= 53349 542
imp 53350 219
imp 53348 53351
imp 53346 53352
= 864 1940
imp 53354 89
all 53355
imp 53356 89
+ 31098 142
= 53358 549
* 1780 1
+ 53360 394
= 53361 549
imp 53362 219
imp 53359 53363
imp 53357 53364
all 53365
= 3230 1502
imp 53367 89
all 53368
imp 53369 89
+ 3231 394
= 53371 720
* 1940 1
+ 53373 17
= 53374 720
imp 53375 219
imp 53372 53376
imp 53370 53377
all 53378
all 53379
= 592 1726
imp 53381 89
all 53382
imp 53383 89
+ 34216 127
= 53385 865
+ 43429 17
= 53387 865
imp 53388 219
imp 53386 53389
imp 53384 53390
all 53391
all 53392
all 53393
all 50265
spec 611 394 6058
spec 53395 142 53396
spec 53394 17 53397
spec 53380 127 53398
spec 53366 1 53399
spec 53353 5 53400
mp 31810 53401 6058
mp 603 53402 6058
mp 600 53403 6058
mp 123 24639 53404
= 53337 542
= 53340 542
imp 53407 294
imp 53406 53408
imp 32072 53409
+ 31098 394
= 53411 549
+ 53360 142
= 53413 549
imp 53414 219
imp 53412 53415
imp 32076 53416
all 53417
= 2183 1502
imp 53419 89
all 53420
imp 53421 89
+ 3231 542
= 53423 720
imp 53424 53376
imp 53422 53425
all 53426
all 53427
spec 53394 127 53397
spec 53428 17 53429
spec 53418 5 53430
spec 53410 1 53431
mp 597 53432 6058
mp 600 53433 6058
mp 603 53434 6058
mp 219 53405 53435
subst 1174 5 1 53436 24705
subst 1459 1 5 53437 14166
refl 53331
law 53439
subst 53342 5 1 53438 53440
= 1 53347
refl 602
law 53443
subst 53442 602 394 6058 53444
subst 21735 602 53331 53441 53445
subst 53338 394 53331 53446 6058
mp 53332 53336 53447
mp 17396 6058 53448
intro 53449
gen 53450
mp 53330 6058 53451
intro 53452
dne 53453
mp 37 6058 53454
intro 53455
gen 53456
mp 620 6058 53457
intro 53458
dne 53459
intro 53460
mp 628 6058 6058
intro 53462
intro 53463
mp 630 6058 53464
intro 53465
dne 53466
mp 628 53461 53467
intro 53468
mp 317 6058 6058
intro 53470
intro 53471
mp 630 6058 53472
intro 53473
dne 53474
mp 317 53469 53475
intro 53476
mp 631 53477 6058
intro 53478
mp 621 6058 6058
intro 53480
intro 53481
mp 623 6058 53482
intro 53483
dne 53484
mp 621 53479 53485
intro 53486
intro 49609
intro 53488
mp 623 6058 53489
intro 53490
dne 53491
mp 616 53487 53492
intro 53493
mp 624 53494 6058
intro 53495
intro 53496
gen 53497
gen 53498
gen 53499
gen 53500
mp 637 53328 53501
intro 53502
s 53337
+ 53504 1
= 53505 53337
imp 53506 89
all 53507
imp 53508 89
spec 196 599 6058
+ 53347 1
= 53511 53337
imp 53512 89
all 53513
imp 53514 89
= 53505 53347
imp 53516 89
all 53517
imp 53518 89
+ 37677 394
s 53520
+ 53521 1
+ 27601 142
= 53522 53523
imp 53524 89
all 53525
imp 53526 89
+ 53523 1
= 53528 5
imp 53529 89
all 53530
imp 53531 89
= 53522 5
imp 53533 89
all 53534
imp 53535 89
imp 53532 53536
imp 53527 53537
* 1940 142
+ 53539 542
s 53540
+ 53541 1
= 53542 17
imp 53543 89
all 53544
imp 53545 89
= 53542 5
imp 53547 89
all 53548
imp 53549 89
imp 123 53550
imp 53546 53551
all 53552
s 599
spec 140 53554 6058
spec 53553 602 53555
spec 53538 599 53556
+ 27588 593
+ 53558 1
= 53559 53347
imp 53560 89
all 53561
imp 53562 89
= 53505 53558
imp 53564 89
all 53565
imp 53566 89
+ 37677 1780
= 53522 53568
imp 53569 89
all 53570
imp 53571 89
+ 53568 1
= 53573 5
imp 53574 89
all 53575
imp 53576 89
imp 53577 53536
imp 53572 53578
+ 598 591
spec 53553 53580 53555
spec 53579 602 53581
+ 27588 591
+ 53583 1
= 53584 53558
imp 53585 89
all 53586
imp 53587 89
= 53505 53583
imp 53589 89
all 53590
imp 53591 89
+ 37677 593
= 53522 53593
imp 53594 89
all 53595
imp 53596 89
+ 53593 1
= 53598 5
imp 53599 89
all 53600
imp 53601 89
imp 53602 53536
imp 53597 53603
+ 598 313
spec 53553 53605 53555
spec 53604 53580 53606
= 53554 53605
= 53504 1
imp 53609 53536
spec 125 53554 6058
spec 53610 53605 53611
= 1 53583
addS 598 127
law 53614
refl 53605
law 53616
subst 53613 53605 53554 53615 53617
mp 53608 53612 53618
mp 53592 53607 53619
= 27589 27588
imp 53621 89
all 53622
imp 53623 89
+ 37677 1
= 53625 37677
imp 53626 89
all 53627
imp 53628 89
+ 37677 5
= 53598 53630
imp 53631 89
all 53632
imp 53633 89
imp 14686 53634
imp 53629 53635
+ 53539 1
= 53637 53539
imp 53638 89
all 53639
imp 53640 89
+ 53539 17
+ 53642 1
+ 53539 5
= 53643 53644
imp 53645 89
all 53646
imp 53647 89
imp 123 53648
imp 53641 53649
all 53650
+ 3712 1
= 53652 127
imp 53653 89
all 53654
imp 53655 89
+ 3712 17
+ 53657 1
= 53658 150
imp 53659 89
all 53660
imp 53661 89
imp 123 53662
imp 53656 53663
all 53664
all 53665
spec 159 598 6058
spec 53666 598 53667
spec 53651 313 53668
spec 53636 591 53669
spec 107 598 6058
mp 53624 53670 53671
mp 597 53672 6058
mp 53588 53620 53673
mp 53567 53582 53674
+ 2887 1
= 53676 53347
imp 53677 89
all 53678
imp 53679 89
= 53559 2887
imp 53681 89
all 53682
imp 53683 89
= 53573 27601
imp 53685 89
all 53686
imp 53687 89
= 27602 5
imp 53689 89
all 53690
imp 53691 89
imp 53692 53577
imp 53688 53693
+ 53539 1940
+ 53695 1
= 53696 17
imp 53697 89
all 53698
imp 53699 89
= 53696 5
imp 53701 89
all 53702
imp 53703 89
imp 123 53704
imp 53700 53705
all 53706
spec 140 53580 6058
spec 53707 601 53708
spec 53694 602 53709
* 593 183
+ 53711 1
= 53712 2887
imp 53713 89
all 53714
imp 53715 89
= 53559 53711
imp 53717 89
all 53718
imp 53719 89
* 1780 313
= 53573 53721
imp 53722 89
all 53723
imp 53724 89
+ 53721 1
= 53726 5
imp 53727 89
all 53728
imp 53729 89
imp 53730 53577
imp 53725 53731
* 591 6
spec 53707 53733 53708
spec 53732 601 53734
= 53580 53733
= 53558 1
imp 53737 53577
spec 125 53580 6058
spec 53738 53733 53739
= 1 53711
mulS 591 5
law 53742
refl 53733
law 53744
subst 53741 53733 53580 53743 53745
mp 53736 53740 53746
mp 53720 53735 53747
= 53726 31098
imp 53749 89
all 53750
imp 53751 89
imp 3651 53752
imp 32630 53753
= 31586 3231
imp 53755 89
all 53756
imp 53757 89
imp 123 53758
imp 32634 53759
all 53760
= 14903 127
imp 53762 89
all 53763
imp 53764 89
* 1502 17
+ 53766 1
= 53767 163
imp 53768 89
all 53769
imp 53770 89
imp 123 53771
imp 53765 53772
all 53773
all 53774
spec 172 591 6058
spec 53775 591 53776
spec 53761 6 53777
spec 53754 1 53778
mp 37676 53779 37710
mp 201 53780 6058
mp 53716 53748 53781
mp 53684 53710 53782
= 602 602
spec 53678 17 6058
mp 53784 53785 53444
intro 53786
mp 53680 53783 53787
mp 53563 53675 53788
mp 53519 53557 53789
= 602 599
= 53347 1
imp 53792 53532
spec 125 602 6058
spec 53793 599 53794
= 1 53337
refl 599
law 53797
subst 53796 599 394 6058 53798
subst 53792 394 599 53799 6058
mp 53791 53795 53800
mp 53515 53790 53801
mp 53509 53510 53802
intro 53803
mp 201 53804 35413
intro 53805
dne 53806
intro 53807
intro 53808
intro 53809
gen 53810
gen 53811
gen 53812
gen 53813
gen 53814
gen 53815
mp 612 53503 53816
intro 53817
mp 219 28517 49993
subst 1459 1 5 6058 14166
mp 119 45841 53820
mp 123 6058 53821
intro 53822
mp 4210 53819 53823
intro 53824
gen 53825
gen 53826
mp 590 53818 53827
intro 53828
+ 5 347
= 53830 142
spec 26090 347 6058
* 5 458
+ 17 53833
= 53834 1
spec 13449 347 13450
subst 53835 348 142 53303 53836
mp 53831 53832 53837
intro 53838
mp 26092 6058 53839
intro 53840
gen 53841
mp 351 53298 53842
intro 53843
dne 53844
intro 53845
gen 53846
gen 53847
gen 53848
gen 53849
mp 587 53829 53850
intro 53851
s 50289
* 53853 1
* 850 17
s 53855
= 53854 53856
imp 53857 89
all 53858
imp 53859 89
imp 967 53860
all 53861
imp 53862 89
all 53863
imp 219 398
imp 259 53865
all 53866
* 3958 1
* 1643 17
s 53869
= 53868 53870
imp 53871 89
all 53872
imp 53873 89
imp 453 53874
all 53875
imp 53876 89
all 53877
imp 53878 89
imp 53867 53879
imp 389 53880
spec 472 17 6058
spec 53881 5 53882
mp 523 53883 6058
mp 530 53884 6058
+ 855 127
= 5 53886
imp 53887 89
all 53888
imp 53889 89
imp 53890 89
imp 53177 53891
imp 53892 89
imp 729 52567
imp 713 53894
all 53895
all 53896
imp 53897 89
imp 53893 53898
imp 53899 89
imp 53900 89
all 53901
imp 53902 89
s 53300
* 457 394
+ 53905 17
* 53904 53906
+ 394 53907
= 53908 492
imp 53909 89
all 53910
imp 53911 89
imp 53912 89
imp 490 53913
imp 53914 89
* 17447 127
s 53916
* 17446 549
+ 53918 142
* 53917 53919
+ 549 53920
= 53921 551
imp 53922 89
all 53923
imp 53924 89
imp 53925 89
imp 548 53926
imp 53927 89
imp 558 53928
imp 541 53929
all 53930
all 53931
imp 53932 89
imp 53915 53933
imp 53934 89
s 338
* 332 142
+ 53937 5
* 53936 53938
+ 142 53939
spec 53901 53940 6058
= 25 457
imp 53942 89
all 53943
imp 53944 89
spec 27694 332 27695
= 143 457
imp 53947 89
all 53948
imp 53949 89
imp 3859 136
imp 50217 53951
spec 42714 127 42715
spec 53952 332 53953
mp 3445 53954 6058
+ 4012 1
= 53956 457
imp 53957 89
all 53958
imp 53959 89
= 143 4012
imp 53961 89
all 53962
imp 53963 89
= 1735 819
imp 53965 89
all 53966
imp 53967 89
+ 819 1
= 53969 5
imp 53970 89
all 53971
imp 53972 89
imp 53973 3859
imp 53968 53974
= 1911 17
imp 53976 89
all 53977
imp 53978 89
imp 123 1915
imp 53979 53980
all 53981
spec 140 127 6058
spec 53982 1612 53983
spec 53975 332 53984
= 127 1612
spec 49883 1612 49884
= 1 4012
refl 1612
law 53989
subst 53988 1612 127 34303 53990
mp 53986 53987 53991
mp 53964 53985 53992
= 53969 598
imp 53994 89
all 53995
imp 53996 89
imp 3859 53997
imp 46860 53998
+ 5201 1
= 54000 2887
imp 54001 89
all 54002
imp 54003 89
imp 123 54004
imp 13876 54005
all 54006
= 54000 163
imp 54008 89
all 54009
imp 54010 89
imp 123 54011
imp 523 54012
all 54013
all 54014
spec 172 51 6058
spec 54015 183 54016
spec 54007 127 54017
spec 53999 127 54018
spec 250 17 6058
mp 50183 54019 54020
mp 27947 54021 51278
mp 53960 53993 54022
mp 53950 53955 54023
mp 53945 53946 54024
mp 490 6058 54025
* 1 53938
+ 54027 142
* 54028 333
+ 54029 5
= 53940 54030
spec 53910 54028 6058
s 500
* 54033 53906
+ 394 54034
* 1 53906
+ 54036 394
* 54037 458
+ 54038 17
= 54035 54039
s 53178
* 849 542
+ 54042 5
* 54041 54043
+ 542 54044
* 1 54043
+ 54046 542
* 54047 850
+ 54048 5
= 54045 54049
all 54050
s 53197
* 17446 17
+ 54053 5
* 54052 54054
+ 17 54055
* 1 54054
+ 54057 17
* 54058 17447
+ 54059 5
= 54056 54060
all 54061
all 54062
spec 485 332 6058
spec 54063 142 54064
spec 54051 5 54065
spec 54040 1 54066
mp 54031 54032 54067
intro 54068
mp 53912 54026 54069
intro 54070
mp 53915 6058 54071
= 53240 53920
imp 54073 89
all 54074
imp 54075 89
* 3345 1
= 54077 5
imp 54078 89
all 54079
imp 54080 89
= 14414 3991
imp 54082 89
all 54083
imp 54084 89
imp 54085 89
imp 3990 54086
imp 54087 89
imp 54081 54088
imp 3998 54089
+ 54042 127
* 53856 54091
* 17363 1
= 54093 5
imp 54094 89
all 54095
imp 54096 89
= 14701 28789
imp 54098 89
all 54099
imp 54100 89
imp 54101 89
imp 28788 54102
imp 54103 89
imp 54097 54104
imp 28796 54105
all 54106
* 1523 1
= 54108 5
imp 54109 89
all 54110
imp 54111 89
+ 887 5
= 54113 1529
imp 54114 89
all 54115
imp 54116 89
imp 54117 89
imp 1527 54118
imp 54119 89
imp 54112 54120
imp 1536 54121
all 54122
all 54123
+ 894 5
= 54125 492
imp 54126 89
all 54127
imp 54128 89
imp 54129 89
imp 490 54130
imp 54131 89
imp 504 54132
imp 40477 54133
all 54134
all 54135
all 54136
spec 518 542 6058
spec 54137 394 54138
spec 54124 5 54139
spec 54107 1 54140
spec 54090 54092 54141
mp 558 54142 6058
= 53240 53917
imp 54144 89
all 54145
imp 54146 89
* 17485 142
s 54148
= 54077 54149
imp 54150 89
all 54151
imp 54152 89
* 54149 5
= 54077 54154
imp 54155 89
all 54156
imp 54157 89
imp 54153 54158
= 54093 17
imp 54160 89
all 54161
imp 54162 89
= 54093 69
imp 54164 89
all 54165
imp 54166 89
imp 54163 54167
all 54168
spec 279 53853 6058
spec 54169 53856 54170
spec 54159 54091 54171
* 14933 1
= 54173 54149
imp 54174 89
all 54175
imp 54176 89
imp 3633 54177
spec 54178 5 6058
mp 541 54179 6058
mp 54147 54172 54180
mp 54076 54143 54181
intro 54182
intro 54183
gen 54184
gen 54185
mp 53932 54072 54186
intro 54187
mp 53935 53941 54188
intro 54189
mp 53903 6058 54190
intro 54191
gen 54192
mp 53864 53885 54193
intro 54194
dne 54195
intro 54196
intro 54197
intro 54198
gen 54199
gen 54200
gen 54201
gen 54202
mp 582 53852 54203
intro 54204
mp 490 6058 6058
intro 54206
intro 54207
mp 498 6058 54208
intro 54209
dne 54210
mp 490 6058 54211
mp 496 6058 6058
intro 54213
intro 54214
mp 498 6058 54215
intro 54216
dne 54217
= 45815 53886
imp 54219 89
all 54220
imp 54221 89
= 53178 17
imp 54223 89
all 54224
+ 549 127
+ 17452 142
= 54226 54227
imp 54228 89
all 54229
imp 54230 89
* 8 850
+ 54232 127
= 45815 54233
spec 54229 8 6058
* 18 17447
+ 54236 142
= 13707 54237
* 5 850
+ 54239 127
subst 3389 542 54240 6058 41463
* 17 17447
+ 54242 142
+ 54243 1
= 54244 54237
* 17447 5
= 1 54246
refl 53178
law 54248
subst 54247 53178 17 6058 54249
subst 1147 17 53178 54250 24838
+ 54243 54246
= 54252 1
* 5 25635
+ 3036 127
+ 54254 54255
+ 5 54256
+ 25859 54257
+ 42370 54258
+ 1 54259
= 1 54237
= 54237 1
+ 54254 3036
+ 5 54263
+ 25859 54264
+ 42370 54265
+ 1 54266
+ 54267 127
* 17 25697
+ 54269 26817
+ 17 54270
+ 2763 54271
+ 35918 54272
+ 5 54273
+ 54274 142
= 54275 1
+ 54266 127
+ 1 54277
+ 54273 142
+ 5 54279
= 54280 8
= 54279 1
+ 54265 127
+ 42370 54283
+ 54272 142
+ 35918 54285
= 54286 42386
= 54285 1
+ 54264 127
+ 25859 54289
+ 54271 142
+ 2763 54291
= 54292 48912
= 54291 1
+ 54263 127
+ 5 54295
+ 54270 142
+ 17 54297
= 54298 25
+ 54270 1
+ 54269 42452
= 54300 54301
* 127 21028
+ 54303 5
+ 54304 1
+ 54303 8
= 54305 54306
all 54307
spec 23 54254 6058
spec 54308 3036 54309
spec 54302 127 54310
refl 54296
law 54312
subst 54299 54295 54256 54311 54313
+ 54271 1
+ 17 54300
= 54315 54316
= 174 13911
all 54318
spec 23 5 6058
spec 54319 54263 54320
spec 54317 127 54321
subst 54294 54296 54257 54314 54322
refl 54290
law 54324
subst 54293 54289 54257 54323 54325
+ 54272 1
+ 2763 54315
= 54327 54328
+ 26943 5
+ 54330 1
+ 26943 8
= 54331 54332
all 54333
spec 23 25859 6058
spec 54334 54264 54335
spec 54329 127 54336
subst 54288 54290 54258 54326 54337
refl 54284
law 54339
subst 54287 54283 54258 54338 54340
+ 54273 1
+ 35918 54327
= 54342 54343
* 17 21028
+ 54345 5
+ 54346 1
+ 54345 8
= 54347 54348
all 54349
spec 23 42370 6058
spec 54350 54265 54351
spec 54344 127 54352
subst 54282 54284 54259 54341 54353
refl 54278
law 54355
subst 54281 54277 54259 54354 54356
+ 54274 1
+ 5 54342
= 54358 54359
spec 22 54266 13457
spec 54360 127 54361
subst 54276 54278 54260 54357 54362
= 54237 14647
= 54236 1
+ 25635 394
+ 51 54366
* 13 54367
+ 25697 542
+ 51 54369
* 13433 54370
= 54371 1
+ 42370 25859
+ 1 54373
+ 54374 54264
+ 35918 2763
+ 5 54376
+ 54377 54271
= 54378 1
+ 54373 54264
+ 1 54380
+ 54376 54271
+ 5 54382
= 54383 8
+ 54376 1
+ 35918 48912
= 54385 54386
spec 54350 25859 54351
spec 54387 54264 54388
refl 54381
law 54390
subst 54384 54380 54266 54389 54391
+ 54377 1
+ 5 54385
= 54393 54394
spec 22 54373 13457
spec 54395 54264 54396
subst 54379 54381 54267 54392 54397
* 1 54367
* 5 54367
+ 54399 54400
* 5 54370
* 17 54370
+ 54402 54403
= 54404 1
+ 54374 54400
+ 54377 54403
= 54407 54393
= 54403 1
* 5 54366
+ 35149 54410
* 17 54369
+ 25405 54412
= 54413 1
+ 5 54410
+ 17 54412
= 54416 25
+ 25697 1
* 17 54418
+ 54269 70
= 54419 54420
* 127 8
+ 163 268
= 54422 54423
all 54424
spec 74 5 6058
spec 54425 25635 54426
spec 54421 394 54427
refl 54415
law 54429
subst 54417 54410 54263 54428 54430
+ 1 54412
= 54413 54432
refl 54411
law 54434
subst 54433 35149 5 27773 54435
subst 54414 54415 54264 54431 54436
* 17 246
+ 25405 70
= 54438 54439
spec 54425 51 54426
spec 54440 54366 54441
subst 54409 54411 54264 54437 54442
refl 54406
law 54444
subst 54408 54400 54264 54443 54445
+ 1 54403
= 54404 54447
= 54402 1
* 1 54366
+ 52 54450
* 5 54369
+ 35149 54452
= 54453 1
+ 1 54450
+ 5 54452
= 54456 8
* 5 54418
+ 35918 59
= 54458 54459
spec 73 25635 35160
spec 54460 394 54461
refl 54455
law 54463
subst 54457 54450 54373 54462 54464
+ 1 54452
= 54453 54466
refl 54451
law 54468
subst 54467 52 1 35153 54469
subst 54454 54455 54374 54465 54470
spec 35159 54366 35161
subst 54449 54451 54374 54471 54472
refl 54401
law 54474
subst 54448 54399 54374 54473 54475
subst 54405 54406 54375 54446 54476
* 13433 1
+ 59 70
= 54478 54479
spec 79 5 14312
spec 54480 54367 54481
subst 54372 54401 54375 54477 54482
subst 54372 54375 54267 54398 54483
* 13 850
* 13433 17447
= 54486 54478
= 17447 1
+ 54366 51
+ 54369 51
= 54490 1
+ 51 394
+ 25635 54492
+ 25697 246
+ 51 54418
= 54494 54495
+ 21028 8
+ 21028 1
+ 5 54498
= 54497 54499
all 54500
spec 34 25635 6058
spec 54501 51 54502
spec 54496 394 54503
+ 25635 14576
+ 25697 21259
= 54506 54418
spec 48108 51 48109
refl 54505
law 54509
subst 54507 14576 54492 54508 54510
+ 54369 1
+ 25697 1911
= 54512 54513
+ 21028 5
+ 54515 1
= 54516 54497
all 54517
spec 23 25635 6058
spec 54518 394 54519
spec 54514 51 54520
subst 54491 54505 54493 54511 54521
subst 54491 54493 54367 54504 54522
s 54366
= 1 54490
+ 54366 0
s 54526
+ 54369 0
s 54528
= 54529 208
add0 54366
law 54531
refl 54527
law 54533
subst 54530 54526 54366 54532 54534
addS 54366 0
law 54536
subst 54491 54527 54524 54535 54537
refl 54489
law 54539
subst 54525 54489 54524 54538 54540
= 17447 208
= 17446 1
* 14562 394
* 54492 542
= 54545 1
+ 394 25635
spec 48108 25635 48109
+ 819 25635
+ 1487 25697
+ 1 25697
= 54550 54551
spec 56 394 6058
refl 54549
law 54554
subst 54552 819 394 54553 54555
* 54492 1
+ 55 1218
= 54557 54558
spec 18436 142 18437
spec 54559 394 54560
subst 54546 54549 54547 54556 54561
subst 54546 54547 54366 54548 54562
= 17446 14267
= 593 1
= 1 14576
= 14576 1
+ 394 0
s 54568
= 54569 208
add0 142
law 54571
refl 14656
law 54573
subst 54570 14655 142 54572 54574
addS 142 0
law 54576
subst 54567 14656 591 54575 54577
refl 14574
law 54579
subst 54566 14574 591 54578 54580
subst 54565 14574 14562 14582 54581
refl 849
law 54583
subst 54564 591 14562 54582 54584
subst 54543 54544 54366 54563 54585
refl 850
law 54587
subst 54542 849 54366 54586 54588
subst 54488 54524 54489 54541 54589
subst 54488 54489 54367 54523 54590
refl 54485
law 54592
subst 54487 850 54367 54591 54593
= 54236 17452
refl 54232
law 54596
subst 54595 8 13 13480 54597
subst 54365 54485 54368 54594 54598
subst 54365 54368 54267 54484 54599
refl 54233
law 54601
subst 54364 54232 54267 54600 54602
subst 54262 54268 54260 54363 54603
subst 54261 54233 54260 54604 54602
+ 54257 54374
+ 26817 142
+ 54269 54607
+ 17 54608
+ 54609 54377
= 54610 1
+ 25859 54256
+ 42370 54612
+ 1 54613
+ 5 54614
+ 2763 54608
+ 35918 54616
+ 5 54617
+ 17 54618
= 54619 1
+ 5 54613
+ 1 54621
+ 17 54617
+ 5 54623
= 54624 8
= 54623 1
+ 5 54612
+ 42370 54627
+ 17 54616
+ 35918 54629
= 54630 42386
+ 17 48912
+ 2763 25
= 54632 54633
spec 13914 25859 13915
spec 54634 54256 54635
refl 54628
law 54637
subst 54631 54627 54258 54636 54638
+ 17 42386
+ 35918 25
= 54640 54641
spec 13914 42370 13915
spec 54642 54612 54643
subst 54626 54628 54259 54639 54644
refl 54622
law 54646
subst 54625 54621 54259 54645 54647
spec 13914 1 13915
spec 32 54613 54649
subst 54620 54622 54260 54648 54650
+ 54256 54374
+ 5 54652
+ 54608 54377
+ 17 54654
= 54655 25
= 54654 1
+ 25859 54255
+ 42370 54658
+ 1 54659
+ 54254 54660
+ 2763 54607
+ 35918 54662
+ 5 54663
+ 54269 54664
= 54665 1
+ 54254 54659
+ 1 54667
+ 54269 54663
+ 5 54669
= 54670 8
= 54669 1
+ 54254 54658
+ 42370 54673
+ 54269 54662
+ 35918 54675
= 54676 42386
+ 54269 48912
+ 54269 1
+ 2763 54679
= 54678 54680
+ 54303 1
+ 5 54682
= 54306 54683
all 54684
spec 34 54254 6058
spec 54685 25859 54686
spec 54681 54255 54687
refl 54674
law 54689
subst 54677 54673 54612 54688 54690
+ 54269 42386
+ 35918 54679
= 54692 54693
spec 54685 42370 54686
spec 54694 54658 54695
subst 54672 54674 54613 54691 54696
refl 54668
law 54698
subst 54671 54667 54613 54697 54699
+ 54269 8
+ 5 54679
= 54701 54702
spec 54685 1 54686
spec 54703 54659 54704
subst 54666 54668 54614 54700 54705
+ 54255 54374
+ 54254 54707
+ 54607 54377
+ 54269 54709
= 54710 54679
= 54709 1
+ 42370 48910
+ 1 54713
+ 3036 54714
+ 2763 142
+ 35918 54716
+ 5 54717
+ 26817 54718
= 54719 1
+ 3036 54713
+ 1 54721
+ 26817 54717
+ 5 54723
= 54724 8
= 54723 1
+ 3036 48910
+ 42370 54727
+ 26817 54716
+ 35918 54729
= 54730 42386
+ 26817 48912
+ 2763 42452
= 54732 54733
+ 26873 8
+ 26873 1
+ 5 54736
= 54735 54737
all 54738
spec 34 3036 6058
spec 54739 25859 54740
spec 54734 127 54741
refl 54728
law 54743
subst 54731 54727 54658 54742 54744
+ 26817 42386
+ 35918 42452
= 54746 54747
spec 54739 42370 54740
spec 54748 48910 54749
subst 54726 54728 54659 54745 54750
refl 54722
law 54752
subst 54725 54721 54659 54751 54753
+ 26817 8
+ 5 42452
= 54755 54756
spec 54739 1 54740
spec 54757 54713 54758
subst 54720 54722 54660 54754 54759
+ 127 54374
+ 3036 54761
+ 142 54377
+ 26817 54763
= 54764 42452
= 54763 1
+ 127 54373
+ 1 54767
+ 142 54376
+ 5 54769
= 54770 8
= 54769 1
+ 42370 48923
+ 35918 48925
= 54774 42386
refl 54773
law 54776
subst 54775 48923 48910 48928 54777
+ 142 42386
+ 35918 143
= 54779 54780
spec 14570 42370 14571
spec 54781 25859 54782
subst 54772 54773 54713 54778 54783
refl 54768
law 54785
subst 54771 54767 54713 54784 54786
spec 14570 1 14571
spec 48918 54373 54788
subst 54766 54768 54714 54787 54789
refl 54762
law 54791
subst 54765 54761 54714 54790 54792
+ 54607 1
+ 26817 143
= 54794 54795
+ 26873 5
+ 54797 1
= 54798 54735
all 54799
spec 23 3036 6058
spec 54800 127 54801
spec 54796 54374 54802
subst 54712 54762 54715 54793 54803
subst 54712 54715 54660 54760 54804
refl 54708
law 54806
subst 54711 54707 54660 54805 54807
+ 54608 1
+ 54269 54794
= 54809 54810
spec 54308 54255 54309
spec 54811 54374 54812
subst 54657 54708 54661 54808 54813
subst 54657 54661 54614 54706 54814
refl 54653
law 54816
subst 54656 54652 54614 54815 54817
+ 54609 1
+ 17 54809
= 54819 54820
spec 54319 54256 54320
spec 54821 54374 54822
subst 54611 54653 54615 54818 54823
subst 54611 54615 54260 54651 54824
+ 54257 53178
+ 54609 54246
= 54827 54819
= 54246 1
* 54367 1
* 54370 5
= 54831 1
* 54366 1
+ 55 54833
* 54369 5
+ 1765 54835
= 54836 1
+ 1 54833
+ 5 54835
= 54839 8
= 54835 1
+ 25897 1218
* 25697 5
+ 54843 1377
= 54844 1
+ 42370 1218
+ 35918 1377
= 54847 42386
refl 54846
law 54849
subst 54848 1218 25859 42411 54850
= 54844 50013
= 54843 1
* 142 25859
* 394 2763
= 54855 1
* 24983 394
* 3036 1
* 5 1218
= 54858 54859
spec 85 142 24978
spec 54860 394 54861
* 1096 394
* 1215 542
= 54864 14267
refl 54863
law 54866
subst 54865 1096 24983 28715 54867
= 1 54864
spec 28462 1 28463
spec 24997 394 54870
subst 54869 54863 54854 54871 54867
subst 54856 54863 54857 54868 54872
subst 54856 54857 42370 54862 54873
* 394 1377
= 54875 1218
refl 25898
law 54877
subst 54876 1218 25859 42411 54878
* 25697 1
* 394 1379
= 54880 54881
spec 28462 394 28463
spec 54882 1 54883
subst 54853 25898 54854 54879 54884
subst 54853 54854 42370 54874 54885
refl 54842
law 54887
subst 54852 25897 42370 54886 54888
subst 54845 54846 54373 54851 54889
* 54369 1
+ 54880 1379
= 54891 54892
* 54515 1
* 21028 1
+ 54895 59
= 54894 54896
all 54897
spec 80 25635 6058
spec 54898 394 54899
spec 54893 1 54900
subst 54841 54842 54373 54890 54901
refl 54838
law 54903
subst 54840 54833 54373 54902 54904
+ 1 54835
= 54836 54906
refl 54834
law 54908
subst 54907 55 1 24795 54909
subst 54837 54838 54374 54905 54910
* 54370 1
+ 55 54891
= 54912 54913
spec 18436 54366 18437
spec 54914 1 54915
subst 54832 54834 54374 54911 54916
= 54246 64
subst 54918 850 54367 54591 54249
subst 54829 54830 54374 54917 54919
refl 54826
law 54921
subst 54828 53178 54374 54920 54922
+ 1 54246
= 54252 54924
= 54243 1
= 54243 14647
= 54242 1
= 54242 70
refl 54239
law 54930
subst 54929 850 54367 54591 54931
subst 54928 54400 54264 54443 54932
refl 54240
law 54934
subst 54927 54239 54264 54933 54935
subst 54926 54289 54257 54323 54936
+ 54240 53178
refl 54938
law 54939
subst 54925 54240 54257 54937 54940
subst 54253 54826 54606 54923 54941
subst 54253 54606 54260 54825 54942
subst 54253 54260 54233 54605 54943
subst 54245 53178 17 54251 54944
subst 54238 54240 542 54241 54945
mp 54234 54235 54946
intro 54947
mp 54231 6058 54948
intro 54949
gen 54950
mp 54225 6058 54951
intro 54952
dne 54953
mp 54222 6058 54954
intro 54955
gen 54956
mp 495 54218 54957
intro 54958
dne 54959
mp 509 54212 54960
intro 54961
intro 54962
intro 54963
gen 54964
gen 54965
gen 54966
gen 54967
gen 54968
mp 519 54205 54969
intro 54970
* 696 994
+ 127 54972
= 54973 1
* 17 24888
* 1 54975
+ 17 4508
+ 5 54977
+ 54976 54978
+ 25130 54979
+ 51685 54980
+ 64 54981
* 5 994
+ 54983 127
* 54984 591
+ 54985 17
= 1 54986
= 54986 1
+ 54976 54977
+ 25130 54989
+ 51685 54990
+ 64 54991
+ 54992 5
* 127 3842
* 5 54994
+ 127 25163
+ 54995 54996
+ 25864 54997
+ 42268 54998
+ 24905 54999
+ 55000 17
= 55001 1
+ 54991 5
+ 64 55003
+ 54999 17
+ 24905 55005
+ 24905 1
= 55006 55007
= 55005 1
+ 54990 5
+ 51685 55010
+ 54998 17
+ 42268 55012
+ 42268 1
= 55013 55014
= 55012 1
+ 54989 5
+ 25130 55017
+ 54997 17
+ 25864 55019
+ 25864 1
= 55020 55021
= 55019 1
+ 54977 5
+ 54976 55024
+ 54996 17
+ 54995 55026
+ 54995 1
= 55027 55028
= 55026 1
+ 5 4508
+ 17 55031
+ 127 25
+ 17 128
= 55033 55034
spec 48919 5 48920
spec 55035 4508 55036
+ 4508 5
+ 17 55038
+ 25163 17
+ 127 55040
= 55041 128
spec 46542 5 46543
refl 55039
law 55044
subst 55042 55038 55031 55043 55045
+ 54996 1
+ 127 46540
= 55047 55048
spec 48936 4508 48937
spec 55049 5 55050
subst 55030 55039 55032 55046 55051
subst 55030 55032 54978 55037 55052
refl 55025
law 55054
subst 55029 55024 54978 55053 55055
+ 54997 1
+ 54995 55047
= 55057 55058
* 142 27928
* 17 55060
+ 55061 5
+ 55062 1
+ 55061 8
= 55063 55064
all 55065
spec 23 54976 6058
spec 55066 54977 55067
spec 55059 5 55068
subst 55023 55025 54979 55056 55069
refl 55018
law 55071
subst 55022 55017 54979 55070 55072
+ 54998 1
+ 25864 55057
= 55074 55075
+ 42333 5
+ 55077 1
+ 42333 8
= 55078 55079
all 55080
spec 23 25130 6058
spec 55081 54989 55082
spec 55076 5 55083
subst 55016 55018 54980 55073 55084
refl 55011
law 55086
subst 55015 55010 54980 55085 55087
+ 54999 1
+ 42268 55074
= 55089 55090
+ 42281 5
+ 55092 1
+ 42281 8
= 55093 55094
all 55095
spec 23 51685 6058
spec 55096 54990 55097
spec 55091 5 55098
subst 55009 55011 54981 55088 55099
refl 55004
law 55101
subst 55008 55003 54981 55100 55102
+ 55000 1
+ 24905 55089
= 55104 55105
+ 55038 1
+ 4508 8
= 55107 55108
all 55109
spec 23 64 6058
spec 55110 54991 55111
spec 55106 5 55112
subst 55002 55004 54982 55103 55113
= 54986 42
= 54985 1
+ 25130 17
+ 64 55117
* 55118 14623
+ 25864 127
+ 24905 55120
* 55121 14562
= 55122 1
+ 64 51685
+ 55124 54990
+ 24905 42268
+ 55126 1
+ 24905 55014
= 55127 55128
spec 55110 51685 55111
spec 55129 54990 55130
* 64 14623
* 55117 14623
+ 55132 55133
* 24905 14562
* 55120 14562
+ 55135 55136
= 55137 1
+ 55124 55133
+ 55126 55136
= 55140 55127
= 55136 1
+ 25130 54976
+ 55143 54977
+ 25864 54995
+ 55145 1
+ 25864 55028
= 55146 55147
spec 55081 54976 55082
spec 55148 54977 55149
* 25130 14623
* 17 14623
+ 55151 55152
* 25864 14562
* 127 14562
+ 55154 55155
= 55156 1
+ 55143 55152
+ 55145 55155
= 55159 55146
= 55155 1
+ 25405 4508
+ 46727 25163
= 55163 46541
refl 55162
law 55165
subst 55164 25405 17 25406 55166
* 127 246
+ 46727 268
= 55168 55169
* 142 8
+ 1003 1096
= 55171 55172
all 55173
spec 74 17 6058
spec 55174 51 55175
spec 55170 127 55176
subst 55161 55162 54977 55167 55177
refl 55158
law 55179
subst 55160 55152 54977 55178 55180
+ 1 55155
= 55156 55182
= 55154 1
* 25130 51
* 25130 127
+ 55185 55186
* 25864 51
* 25864 142
+ 55188 55189
= 55190 1
+ 25130 55186
+ 25864 55189
= 55193 55021
= 55189 1
* 4508 127
* 1 55196
* 25163 142
* 5 55198
= 55199 59
spec 25168 127 25169
refl 55197
law 55202
subst 55200 55196 54975 55201 55203
* 25864 1
* 5 25166
= 55205 55206
spec 85 4508 24978
spec 55207 127 55208
subst 55195 55197 54976 55204 55209
refl 55192
law 55211
subst 55194 55186 54976 55210 55212
+ 1 55189
= 55190 55214
spec 53 25130 6058
refl 55187
law 55217
subst 55215 55185 25130 55216 55218
subst 55191 55192 55143 55213 55219
* 25864 246
+ 55188 55205
= 55221 55222
* 42333 8
* 42333 5
* 42333 1
+ 55225 55226
= 55224 55227
all 55228
spec 74 25130 6058
spec 55229 51 55230
spec 55223 127 55231
subst 55184 55187 55143 55220 55232
refl 55153
law 55234
subst 55183 55151 55143 55233 55235
subst 55157 55158 55144 55181 55236
* 55120 1
+ 55205 268
= 55238 55239
* 55077 1
+ 55226 59
= 55241 55242
all 55243
spec 80 25130 6058
spec 55244 17 55245
spec 55240 14623 55246
subst 55142 55153 55144 55237 55247
subst 55142 55144 54990 55150 55248
refl 55139
law 55250
subst 55141 55133 54990 55249 55251
+ 1 55136
= 55137 55253
= 55135 1
* 64 51
* 64 127
+ 55256 55257
* 24905 51
+ 55259 42291
= 55260 1
+ 64 55257
+ 24905 42291
= 55263 55007
spec 35925 127 35926
refl 55262
law 55266
subst 55264 55257 51685 55265 55267
+ 1 42291
= 55260 55269
spec 53 64 6058
refl 55258
law 55272
subst 55270 55256 64 55271 55273
subst 55261 55262 55124 55268 55274
* 24905 246
+ 55259 35923
= 55276 55277
* 4508 8
* 4508 5
+ 55280 25162
= 55279 55281
all 55282
spec 74 64 6058
spec 55283 51 55284
spec 55278 127 55285
subst 55255 55258 55124 55275 55286
refl 55134
law 55288
subst 55254 55132 55124 55287 55289
subst 55138 55139 55125 55252 55290
* 55121 1
+ 35923 55238
= 55292 55293
* 55038 1
+ 25162 59
= 55295 55296
all 55297
spec 80 64 6058
spec 55298 55117 55299
spec 55294 14623 55300
subst 55123 55134 55125 55291 55301
subst 55123 55125 54992 55131 55302
* 55118 313
* 55121 591
= 55305 55292
refl 55304
law 55307
subst 55306 313 14623 14669 55308
* 1 591
= 54985 55310
= 54984 1
+ 64 25130
+ 55313 17
+ 24905 25864
+ 55315 1
+ 24905 55021
= 55316 55317
spec 55110 25130 55111
spec 55318 17 55319
= 54984 13707
= 54983 1
* 1 55031
* 5 25
+ 24905 59
= 55324 55325
spec 73 5 35160
spec 55326 4508 55327
= 54983 59
= 994 1
= 994 42
refl 475
law 55332
subst 55331 378 4508 25174 55333
subst 55330 55038 55031 55043 55334
refl 478
law 55336
subst 55329 475 55031 55335 55337
subst 55322 55323 55313 55328 55338
refl 479
law 55340
subst 55321 478 55313 55339 55341
subst 55312 55314 55118 55320 55342
refl 480
law 55344
subst 55311 479 55118 55343 55345
subst 55116 55304 55119 55309 55346
subst 55116 55119 54992 55303 55347
refl 481
law 55349
subst 55115 480 54992 55348 55350
subst 54988 54993 54982 55114 55351
subst 54987 481 54982 55352 55350
+ 54976 55031
+ 25130 55354
+ 51685 55355
+ 64 55356
+ 17 55357
+ 17 25163
+ 54995 55359
+ 25864 55360
+ 42268 55361
+ 24905 55362
+ 127 55363
= 55364 1
+ 17 55356
+ 64 55366
+ 127 55362
+ 24905 55368
= 55369 55007
= 55368 1
+ 17 55355
+ 51685 55372
+ 127 55361
+ 42268 55374
= 55375 55014
= 55374 1
+ 17 55354
+ 25130 55378
+ 127 55360
+ 25864 55380
= 55381 55021
= 55380 1
+ 54976 55032
+ 127 55359
+ 54995 55385
= 55386 55028
refl 55384
law 55388
subst 55387 55032 54978 55037 55389
+ 127 55028
+ 54995 128
= 55391 55392
spec 48919 54976 48920
spec 55393 55031 55394
subst 55383 55384 54979 55390 55395
refl 55379
law 55397
subst 55382 55378 54979 55396 55398
+ 127 55021
+ 25864 128
= 55400 55401
spec 48919 25130 48920
spec 55402 55354 55403
subst 55377 55379 54980 55399 55404
refl 55373
law 55406
subst 55376 55372 54980 55405 55407
+ 127 55014
+ 42268 128
= 55409 55410
spec 48919 51685 48920
spec 55411 55355 55412
subst 55371 55373 54981 55408 55413
refl 55367
law 55415
subst 55370 55366 54981 55414 55416
+ 127 55007
+ 24905 128
= 55418 55419
spec 48919 64 48920
spec 55420 55356 55421
subst 55365 55367 54982 55417 55422
= 54973 128
= 54972 1
+ 51 31472
* 55426 55031
+ 5 24971
+ 51 55428
* 55429 55359
= 55430 1
+ 51685 55143
+ 64 55432
+ 55031 55433
+ 42268 55145
+ 24905 55435
+ 55359 55436
= 55437 1
+ 54976 4508
+ 25130 55439
+ 51685 55440
+ 64 55441
+ 5 55442
+ 54995 25163
+ 25864 55444
+ 42268 55445
+ 24905 55446
+ 17 55447
= 55448 1
+ 5 55441
+ 64 55450
+ 17 55446
+ 24905 55452
= 55453 55007
= 55452 1
+ 5 55440
+ 51685 55456
+ 17 55445
+ 42268 55458
= 55459 55014
= 55458 1
+ 5 55439
+ 25130 55462
+ 17 55444
+ 25864 55464
= 55465 55021
+ 17 55028
+ 54995 25
= 55467 55468
spec 13914 54976 13915
spec 55469 4508 55470
refl 55463
law 55472
subst 55466 55462 55354 55471 55473
+ 17 55021
+ 25864 25
= 55475 55476
spec 13914 25130 13915
spec 55477 55439 55478
subst 55461 55463 55355 55474 55479
refl 55457
law 55481
subst 55460 55456 55355 55480 55482
+ 17 55014
+ 42268 25
= 55484 55485
spec 13914 51685 13915
spec 55486 55440 55487
subst 55455 55457 55356 55483 55488
refl 55451
law 55490
subst 55454 55450 55356 55489 55491
+ 17 55007
+ 24905 25
= 55493 55494
spec 13914 64 13915
spec 55495 55441 55496
subst 55449 55451 55357 55492 55497
+ 4508 55433
+ 5 55499
+ 25163 55436
+ 17 55501
= 55502 25
= 55501 1
+ 4508 55432
+ 64 55505
+ 25163 55435
+ 24905 55507
= 55508 55007
= 55507 1
+ 4508 55143
+ 51685 55511
+ 25163 55145
+ 42268 55513
= 55514 55014
= 55513 1
+ 4508 54976
+ 25130 55517
+ 25163 54995
+ 25864 55519
= 55520 55021
spec 46542 54976 46543
refl 55518
law 55523
subst 55521 55517 55439 55522 55524
+ 25163 55021
+ 25864 46540
= 55526 55527
spec 46602 25130 46603
spec 55528 54976 55529
subst 55516 55518 55440 55525 55530
refl 55512
law 55532
subst 55515 55511 55440 55531 55533
+ 25163 55014
+ 42268 46540
= 55535 55536
spec 46602 51685 46603
spec 55537 55143 55538
subst 55510 55512 55441 55534 55539
refl 55506
law 55541
subst 55509 55505 55441 55540 55542
+ 25163 55007
+ 24905 46540
= 55544 55545
spec 46602 64 46603
spec 55546 55432 55547
subst 55504 55506 55442 55543 55548
refl 55500
law 55550
subst 55503 55499 55442 55549 55551
+ 55359 1
+ 17 46540
= 55553 55554
spec 54319 4508 54320
spec 55555 55433 55556
subst 55438 55500 55443 55552 55557
subst 55438 55443 55357 55498 55558
* 51 55031
* 31472 55031
+ 55560 55561
* 51 55359
* 55428 55359
+ 55563 55564
= 55565 1
+ 55031 55561
+ 55359 55564
= 55568 55553
= 55564 1
+ 51685 54976
+ 55313 55571
+ 42268 54995
+ 55315 55573
= 55574 1
+ 25130 55571
+ 64 55576
+ 25864 55573
+ 24905 55578
= 55579 55007
+ 25864 55014
+ 42268 55021
= 55581 55582
+ 5 42334
= 55079 55584
all 55585
spec 34 25130 6058
spec 55586 51685 55587
spec 55583 54976 55588
refl 55577
law 55590
subst 55580 55576 55432 55589 55591
spec 55318 55571 55319
subst 55575 55577 55433 55592 55593
* 2914 55031
+ 55323 55595
* 5 55359
* 24971 55359
+ 55597 55598
= 55599 1
+ 55313 55595
+ 55315 55598
= 55602 55316
= 55598 1
* 2914 4508
+ 51770 55605
* 24971 17
* 24971 25163
+ 55607 55608
= 55609 1
+ 51685 55605
+ 42268 55608
= 55612 55014
= 55608 1
* 127 4508
* 1 55615
* 142 25163
* 5 55617
= 55618 59
= 55617 1
* 378 127
* 993 142
= 55622 24983
refl 55621
law 55624
subst 55623 378 4508 25174 55625
= 1 55622
* 142 268
= 25937 55628
spec 24998 17 24999
spec 55629 127 55630
subst 55627 55621 55615 55631 55625
subst 55620 55621 55196 55626 55632
subst 55620 55196 54975 55201 55633
refl 55616
law 55635
subst 55619 55615 54975 55634 55636
spec 24977 4508 24979
subst 55614 55616 54976 55637 55638
refl 55611
law 55640
subst 55613 55605 54976 55639 55641
+ 1 55608
= 55609 55643
= 55607 1
subst 55645 51764 51685 51769 51771
refl 55606
law 55647
subst 55644 51770 51685 55646 55648
subst 55610 55611 55571 55642 55649
* 24971 25
+ 55607 24975
= 55651 55652
* 4498 8
* 4498 5
* 4498 1
+ 55655 55656
= 55654 55657
all 55658
spec 74 2914 6058
spec 55659 5 55660
spec 55653 4508 55661
subst 55604 55606 55571 55650 55662
refl 55601
law 55664
subst 55603 55595 55571 55663 55665
+ 1 55598
= 55599 55667
refl 55596
law 55669
subst 55668 55323 55313 55328 55670
subst 55600 55601 55572 55666 55671
* 55428 1
+ 59 24975
= 55673 55674
spec 79 2914 14312
spec 55675 55031 55676
subst 55570 55596 55572 55672 55677
subst 55570 55572 55433 55594 55678
refl 55567
law 55680
subst 55569 55561 55433 55679 55681
+ 1 55564
= 55565 55683
= 55563 1
* 51 4508
+ 1765 55686
* 51 25163
+ 5201 55688
= 55689 1
+ 5 55686
+ 17 55688
= 55692 25
spec 56 4508 6058
refl 55691
law 55695
subst 55693 55686 4508 55694 55696
+ 1 55688
= 55689 55698
refl 55687
law 55700
subst 55699 1765 5 52278 55701
subst 55690 55691 55031 55697 55702
* 51 25
+ 5201 55
= 55704 55705
spec 18516 5 18517
spec 55706 4508 55707
subst 55685 55687 55031 55703 55708
refl 55562
law 55710
subst 55684 55560 55031 55709 55711
subst 55566 55567 55434 55682 55712
* 55429 1
+ 55 55673
= 55714 55715
spec 18436 31472 18437
spec 55716 55031 55717
subst 55431 55562 55434 55713 55718
subst 55431 55434 55357 55559 55719
* 55426 475
* 55429 994
= 55722 55714
refl 55721
law 55724
subst 55723 475 55031 55335 55725
* 1 994
= 54972 55727
= 696 1
+ 31472 51
+ 55428 51
= 55731 1
+ 51 2914
+ 1 55733
spec 13440 2914 13442
+ 2914 51
+ 1 55736
+ 24971 51
+ 5 55738
= 55739 8
spec 31507 51 31508
refl 55737
law 55742
subst 55740 55736 55733 55741 55743
+ 55428 1
+ 5 31335
= 55745 55746
spec 22 2914 13457
spec 55747 51 55748
subst 55732 55737 55734 55744 55749
subst 55732 55734 55426 55735 55750
s 31472
= 1 55731
+ 31472 0
s 55754
+ 55428 0
s 55756
= 55757 208
add0 31472
law 55759
refl 55755
law 55761
subst 55758 55754 31472 55760 55762
addS 31472 0
law 55764
subst 55732 55755 55752 55763 55765
refl 55730
law 55767
subst 55753 55730 55752 55766 55768
= 696 208
refl 474
law 55771
subst 55770 318 31472 31503 55772
subst 55729 55752 55730 55769 55773
subst 55729 55730 55426 55751 55774
refl 476
law 55776
subst 55728 474 55426 55775 55777
subst 55425 55721 55427 55726 55778
subst 55425 55427 55357 55720 55779
refl 477
law 55781
subst 55424 476 55357 55780 55782
subst 54974 55358 54982 55423 55783
subst 54974 54982 481 55353 55784
gen 55785
gen 55786
gen 55787
gen 55788
mp 486 54971 55789
intro 55790
imp 453 53860
all 55792
imp 55793 89
all 55794
imp 55795 89
imp 219 55796
all 55797
spec 55797 1 6058
mp 107 55799 24863
intro 55800
imp 317 53860
all 55802
imp 55803 89
all 55804
imp 55805 89
imp 409 55806
imp 55797 55807
all 55808
imp 24753 464
all 55810
imp 55811 89
all 55812
imp 55813 89
imp 112 55814
ind 55797
s 50225
* 55817 1
* 333 0
s 55819
= 55818 55820
imp 55821 89
all 55822
imp 55823 89
imp 24753 55824
all 55825
spec 55812 0 6058
mp 55826 55827 24768
intro 55828
intro 55829
mp 55815 55816 55830
spec 53137 5 53138
mp 117 55832 53140
mp 409 55833 6058
mp 219 6058 55834
* 17447 17
s 55836
= 53868 55837
imp 55838 89
all 55839
imp 55840 89
imp 3493 55841
all 55842
imp 55843 89
all 55844
imp 55845 89
* 414 5
= 55847 54041
imp 55848 89
all 55849
imp 55850 89
imp 55851 89
all 55852
* 544 5
= 55854 54052
imp 55855 89
all 55856
imp 55857 89
imp 55858 89
all 55859
imp 55860 89
imp 967 55861
imp 27947 55862
imp 52835 55863
imp 1351 55864
imp 50220 24782
imp 259 55866
all 55867
* 715 5
s 54077
= 55869 55870
imp 55871 89
all 55872
imp 55873 89
imp 55874 89
all 55875
imp 55876 89
imp 409 55877
imp 26092 55878
imp 55868 55879
imp 26178 55880
all 55881
imp 393 18159
imp 259 55883
all 55884
* 2977 5
* 1961 1
s 55887
= 55886 55888
imp 55889 89
all 55890
imp 55891 89
imp 55892 89
all 55893
imp 55894 89
imp 409 55895
imp 405 55896
imp 55885 55897
imp 4002 55898
all 55899
all 55900
spec 430 127 6058
spec 55901 17 55902
spec 55882 17 55903
spec 55865 5 55904
mp 389 55905 6058
mp 401 55906 6058
mp 25996 55907 27982
mp 1289 55908 6058
* 17485 17
s 55910
= 54173 55911
imp 55912 89
all 55913
imp 55914 89
imp 32650 55915
all 55916
imp 55917 89
all 55918
imp 55919 89
* 15148 1
* 17555 17
s 55922
= 55921 55923
imp 55924 89
all 55925
imp 55926 89
imp 3609 55927
all 55928
imp 55929 89
all 55930
imp 55931 89
* 142 55911
+ 55933 17
* 17485 55934
s 55935
= 54173 55936
imp 55937 89
all 55938
imp 55939 89
imp 32650 55940
all 55941
* 17 54041
+ 55943 1
spec 55930 55944 6058
* 2977 1
= 55946 5
imp 55947 89
all 55948
imp 55949 89
s 54246
* 53917 55951
* 127 55951
+ 55953 5
* 17447 55954
s 55955
= 1 55936
* 17485 1
s 55958
* 142 55959
+ 55960 1
* 17485 55961
s 55962
* 54149 55959
= 55963 55964
* 17555 1
s 55966
* 5 55967
+ 55968 1
* 17555 55969
s 55970
* 17555 5
s 55972
* 55973 55967
= 55971 55974
all 55975
spec 441 17447 6058
spec 55976 127 55977
spec 55965 5 55978
refl 55956
law 55980
subst 55957 55956 55952 55979 55981
* 54149 55911
= 54173 55983
imp 55984 89
all 55985
imp 55986 89
* 17555 394
s 55988
= 55946 55989
imp 55990 89
all 55991
imp 55992 89
* 55989 5
= 55946 55994
imp 55995 89
all 55996
imp 55997 89
imp 55993 55998
= 54108 17
imp 56000 89
all 56001
imp 56002 89
= 54108 69
imp 56004 89
all 56005
imp 56006 89
imp 56003 56007
all 56008
* 208 542
s 56010
spec 279 56011 6058
spec 56009 53917 56012
spec 55999 55951 56013
= 55921 55989
imp 56015 89
all 56016
imp 56017 89
imp 3633 56018
spec 56019 1 6058
spec 224 142 28516
mp 32650 32651 6058
mp 32554 56021 56022
mp 3538 56023 6058
mp 1002 56020 56024
mp 54177 56014 56025
mp 55987 6058 56026
intro 56027
* 17555 127
s 56029
* 55989 56030
= 55921 56031
imp 56032 89
all 56033
imp 56034 89
subst 1459 1 142 6058 14166
* 13329 1
= 56037 5
imp 56038 89
all 56039
imp 56040 89
* 55951 53917
= 1 55983
* 54149 1
* 1 54149
= 56044 56045
spec 66 53917 6058
spec 56046 55951 56047
refl 55952
law 56049
subst 56043 55952 56042 56048 56050
* 4065 1
= 56052 55911
imp 56053 89
all 56054
imp 56055 89
= 56037 56030
imp 56057 89
all 56058
imp 56059 89
* 56030 5
= 56037 56061
imp 56062 89
all 56063
imp 56064 89
imp 56060 56065
* 13367 1
= 56067 17
imp 56068 89
all 56069
imp 56070 89
= 56067 69
imp 56072 89
all 56073
imp 56074 89
imp 56071 56075
all 56076
spec 279 37033 6058
spec 56077 55951 56078
spec 56066 53917 56079
* 37033 17
= 56081 55951
spec 56054 17 6058
mp 56082 56083 6058
intro 56084
mp 56056 56080 56085
subst 56041 56042 55952 56051 56086
subst 56035 142 1 56036 56087
mp 55987 6058 56088
intro 56089
mp 3538 56028 56090
intro 56091
dne 56092
subst 55950 55952 55956 55982 56093
intro 56094
gen 56095
mp 55942 55945 56096
intro 56097
mp 55932 6058 56098
intro 56099
gen 56100
mp 55850 6058 56101
intro 56102
dne 56103
mp 55920 6058 56104
intro 56105
gen 56106
mp 55853 55909 56107
intro 56108
dne 56109
mp 55846 6058 56110
intro 56111
gen 56112
mp 55795 55835 56113
intro 56114
dne 56115
intro 56116
intro 56117
gen 56118
mp 55809 55831 56119
mp 55798 55801 56120
intro 56121
intro 56122
gen 56123
gen 56124
mp 473 55791 56125
intro 56126
* 17 52087
+ 56128 5
* 127 56129
s 56130
= 56131 1
* 5 3155
* 1 56133
+ 25092 24905
+ 56134 56135
+ 51 56136
s 378
* 56138 52087
= 1 56139
= 56139 1
+ 51 24905
+ 51 25092
* 56142 56143
* 46532 52121
= 56145 1
+ 56134 24905
+ 56143 56147
* 5 54975
+ 56149 4508
+ 52121 56150
= 56151 1
+ 25092 56147
+ 51 56153
+ 3704 56150
+ 51 56155
= 56156 246
+ 56149 1
+ 3704 56158
+ 56149 28629
= 56159 56160
+ 4503 8
+ 5 52125
= 56162 56163
all 56164
spec 34 25092 6058
spec 56165 56134 56166
spec 56161 24905 56167
refl 56154
law 56169
subst 56157 56153 56136 56168 56170
+ 52121 1
+ 51 28629
= 56172 56173
spec 13498 25092 13499
spec 56174 56147 56175
subst 56152 56154 56137 56171 56176
* 51 56143
* 24905 56143
+ 56178 56179
* 51 52121
* 4508 52121
+ 56181 56182
= 56183 1
+ 56143 56179
+ 52121 56182
= 56186 56172
= 56182 1
+ 24905 56134
= 46574 46524
spec 15 24905 6058
spec 56190 56134 56191
* 24905 25092
+ 55259 56193
* 4508 51
* 4508 3704
+ 56195 56196
= 56197 1
+ 24905 56193
+ 4508 56196
= 56200 46574
= 56196 1
* 1 3155
* 5 56203
* 17 51676
= 56205 1
* 64 3155
spec 35925 3155 35926
* 59 3155
* 69 24888
= 56210 24968
refl 56209
law 56212
subst 56211 59 64 25095 56213
= 1 56210
spec 84 3155 35956
subst 56215 56209 56204 56216 56213
subst 56206 56209 56207 56214 56217
subst 56206 56207 56134 56208 56218
* 17 25092
* 5 56220
* 17 51697
= 56222 70
= 51697 1
* 25092 17
spec 25138 17 25139
* 70 17
= 51705 2914
refl 56227
law 56229
subst 56228 70 25092 25144 56230
= 1 51705
spec 25151 17 25154
subst 56232 56227 56220 56233 56230
subst 56224 56227 56225 56231 56234
subst 56224 56225 56203 56226 56235
refl 56221
law 56237
subst 56223 56220 56203 56236 56238
spec 26947 25092 26948
subst 56202 56221 56204 56239 56240
subst 56202 56204 56134 56219 56241
refl 56199
law 56243
subst 56201 56193 56134 56242 56244
+ 1 56196
= 56197 56246
spec 53 24905 6058
refl 56194
law 56249
subst 56247 55259 24905 56248 56250
subst 56198 56199 56189 56245 56251
* 4508 246
+ 56195 25162
= 56253 56254
* 25163 8
+ 25164 25166
= 56256 56257
all 56258
spec 74 24905 6058
spec 56259 51 56260
spec 56255 25092 56261
subst 56188 56194 56189 56252 56262
subst 56188 56189 56147 56192 56263
refl 56185
law 56265
subst 56187 56179 56147 56264 56266
+ 1 56182
= 56183 56268
= 56181 1
* 51 25092
+ 4251 56271
* 51 3704
+ 4251 56273
= 56274 1
+ 51 56271
+ 51 56273
= 56277 246
spec 56 25092 6058
refl 56276
law 56280
subst 56278 56271 25092 56279 56281
+ 1 56273
= 56274 56283
refl 56272
law 56285
subst 56284 4251 51 18505 56286
subst 56275 56276 56143 56282 56287
spec 18512 25092 18518
subst 56270 56272 56143 56288 56289
refl 56180
law 56291
subst 56269 56178 56143 56290 56292
subst 56184 56185 56148 56267 56293
* 46532 1
+ 55 25162
= 56295 56296
spec 18436 24905 18437
spec 56297 56143 56298
subst 56146 56180 56148 56294 56299
subst 56146 56148 56137 56177 56300
* 56142 432
* 46532 52087
= 56303 56295
= 52087 1
+ 25092 51
+ 1 3704
= 28629 56307
spec 15 25092 6058
spec 56308 51 56309
s 25092
= 1 52124
= 52124 1
+ 25092 0
s 56314
= 52140 208
add0 25092
law 56317
refl 56315
law 56319
subst 56316 56314 25092 56318 56320
addS 25092 0
law 56322
subst 56313 56315 56311 56321 56323
refl 56306
law 56325
subst 56312 56306 56311 56324 56326
= 52087 208
refl 432
law 56329
subst 56328 70 25092 25144 56330
subst 56305 56311 56306 56327 56331
subst 56305 56306 56143 56310 56332
refl 56302
law 56334
subst 56304 432 56143 56333 56335
* 1 52087
= 56139 56337
= 56138 1
+ 24905 51
spec 56190 51 56191
s 24905
= 1 46535
= 46535 1
+ 24905 0
s 56345
+ 4508 0
s 56347
= 56348 208
add0 24905
law 56350
refl 56346
law 56352
subst 56349 56345 24905 56351 56353
addS 24905 0
law 56355
subst 56344 56346 56342 56354 56356
refl 56340
law 56358
subst 56343 56340 56342 56357 56359
= 56138 208
refl 437
law 56362
subst 56361 69 24905 24913 56363
subst 56339 56342 56340 56360 56364
subst 56339 56340 56142 56341 56365
refl 438
law 56367
subst 56338 437 56142 56366 56368
subst 56141 56302 56144 56336 56369
subst 56141 56144 56137 56301 56370
subst 56140 438 56137 56371 56368
+ 56136 51
+ 3704 4508
+ 56149 56374
+ 56375 51
= 56376 1
+ 51 56135
+ 56134 56378
+ 56149 246
+ 51 56158
= 56380 56381
* 17 54994
+ 56383 8
+ 56383 1
+ 5 56385
= 56384 56386
all 56387
spec 34 56134 6058
spec 56388 51 56389
spec 56382 56135 56390
+ 56135 51
+ 56134 56392
+ 56374 51
+ 56149 56394
= 56395 56158
= 56394 1
+ 25092 56142
+ 3704 246
= 56399 56173
spec 56165 51 56166
spec 56400 24905 56401
+ 25092 56340
+ 3704 46535
= 56404 28629
refl 56403
law 56406
subst 56405 56340 56142 56341 56407
+ 56374 1
+ 3704 46574
= 56409 56410
+ 4503 5
+ 56412 1
= 56413 56162
all 56414
spec 23 25092 6058
spec 56415 24905 56416
spec 56411 51 56417
subst 56397 56403 56398 56408 56418
subst 56397 56398 56378 56402 56419
refl 56393
law 56421
subst 56396 56392 56378 56420 56422
+ 56375 1
+ 56149 56409
= 56424 56425
+ 56383 5
+ 56427 1
= 56428 56384
all 56429
spec 23 56134 6058
spec 56430 56135 56431
spec 56426 51 56432
subst 56377 56393 56379 56423 56433
subst 56377 56379 56137 56391 56434
s 56136
= 1 56376
+ 56136 0
s 56438
+ 56375 0
s 56440
= 56441 208
add0 56136
law 56443
refl 56439
law 56445
subst 56442 56438 56136 56444 56446
addS 56136 0
law 56448
subst 56377 56439 56436 56447 56449
refl 56373
law 56451
subst 56437 56373 56436 56450 56452
= 56131 208
= 56130 1
+ 51791 5
+ 1 56456
* 17 56457
* 5 4508
+ 56459 17
+ 5 56460
* 127 56461
= 56462 1
* 17 56456
+ 70 56464
* 127 56460
+ 163 56466
= 56467 1
+ 25092 56464
+ 3704 56466
= 56470 28629
= 56466 1
* 17 51791
+ 56473 69
* 127 56459
+ 56475 378
= 56476 1
+ 56134 69
+ 56149 378
= 56479 56158
refl 56478
law 56481
subst 56480 69 24905 24913 56482
+ 1 378
= 56476 56484
= 56475 1
* 17 24905
* 1 56487
* 5 55615
= 56489 59
= 55615 1
* 24905 17
spec 26947 17 26948
* 69 17
= 55621 2914
refl 56494
law 56496
subst 56495 69 24905 24913 56497
= 1 55621
spec 26957 17 26958
subst 56499 56494 56487 56500 56497
subst 56491 56494 56492 56498 56501
subst 56491 56492 56133 56493 56502
refl 56488
law 56504
subst 56490 56487 56133 56503 56505
* 25092 24905
spec 25138 24905 25139
* 70 24905
* 163 4508
= 56510 25130
refl 56509
law 56512
subst 56511 70 25092 25144 56513
= 1 56510
spec 25151 24905 25154
subst 56515 56509 56473 56516 56513
subst 56486 56509 56507 56514 56517
subst 56486 56507 56488 56508 56518
subst 56486 56488 56134 56506 56519
refl 56474
law 56521
subst 56485 56473 56134 56520 56522
subst 56477 56478 56147 56483 56523
+ 56459 1
* 127 56525
+ 56475 268
= 56526 56527
spec 55174 51791 55175
spec 56528 5 56529
subst 56472 56474 56147 56524 56530
refl 56469
law 56532
subst 56471 56464 56147 56531 56533
+ 1 56466
= 56467 56535
refl 56465
law 56537
subst 56536 70 25092 25144 56538
subst 56468 56469 56153 56534 56539
spec 55174 1 55175
spec 54424 56456 56541
subst 56463 56465 56153 56540 56542
subst 56463 56153 56136 56168 56543
= 56130 268
= 56129 1
+ 56456 1
+ 56460 5
= 56548 1
+ 51791 13
+ 56459 8
+ 5 56525
= 56551 56552
* 17 25163
+ 56554 8
+ 56554 1
+ 5 56556
= 56555 56557
all 56558
spec 34 51791 6058
spec 56559 1 56560
spec 56553 5 56561
+ 51791 8
+ 56459 18
= 56564 56525
refl 56563
law 56566
subst 56565 8 13 13480 56567
+ 56460 1
+ 56459 25
= 56569 56570
+ 56554 5
+ 56572 1
= 56573 56555
all 56574
spec 23 51791 6058
spec 56575 5 56576
spec 56571 1 56577
subst 56549 56563 56550 56568 56578
subst 56549 56550 56457 56562 56579
= 56129 13
= 56128 1
* 5 56143
* 17 52121
= 56584 1
+ 5 51791
spec 13449 51791 13450
* 5 25092
+ 35149 56588
* 17 3704
+ 25405 56590
= 56591 1
+ 5 56588
+ 17 56590
= 56594 25
= 56590 1
* 64 17
spec 35925 17 35926
* 59 17
* 69 127
= 56600 2914
refl 56599
law 56602
subst 56601 59 64 25095 56603
= 1 56600
spec 84 17 35956
subst 56605 56599 56588 56606 56603
subst 56596 56599 56597 56604 56607
subst 56596 56597 51791 56598 56608
refl 56593
law 56610
subst 56595 56588 51791 56609 56611
+ 1 56590
= 56591 56613
refl 56589
law 56615
subst 56614 35149 5 27773 56616
subst 56592 56593 56586 56612 56617
spec 54440 25092 54441
subst 56585 56589 56586 56618 56619
subst 56585 56586 56456 56587 56620
= 56128 70
refl 433
law 56623
subst 56622 432 56143 56333 56624
subst 56582 56583 56456 56621 56625
refl 434
law 56627
subst 56581 433 56456 56626 56628
subst 56546 56547 56457 56580 56629
refl 435
law 56631
subst 56545 434 56457 56630 56632
subst 56455 56458 56136 56544 56633
refl 436
law 56635
subst 56454 435 56136 56634 56636
subst 56132 56436 56373 56453 56637
subst 56132 56373 56137 56435 56638
subst 56132 56137 438 56372 56639
gen 56640
gen 56641
gen 56642
mp 442 56127 56643
intro 56644
* 1643 5
* 37033 1
s 56647
= 56646 56648
imp 56649 89
all 56650
imp 56651 89
imp 56652 89
all 56653
imp 56654 89
= 58 394
imp 56656 89
all 56657
spec 52834 208 6058
mp 250 56659 46382
spec 14087 127 14092
+ 208 5
= 56662 17
spec 451 5 6058
= 13298 1
= 1 13301
subst 56666 7 13429 13527 13525
+ 246 5
spec 13497 5 35136
= 13298 42
refl 56662
law 56671
subst 56670 208 246 13940 56672
subst 56665 56668 13429 56669 56673
subst 56665 13429 7 56667 56674
subst 56665 7 17 6058 56675
mp 56663 56664 56676
intro 56677
mp 453 56661 56678
mp 3441 56679 6058
mp 967 56660 56680
* 835 5
s 56052
= 56682 56683
imp 56684 89
all 56685
imp 56686 89
imp 56687 89
all 56688
imp 56689 89
* 1643 1
* 1642 1642
* 1642 56692
s 56693
= 56691 56694
imp 56695 89
all 56696
= 246 1642
imp 56698 89
all 56699
imp 56700 89
spec 376 410 6058
= 246 598
imp 56703 89
all 56704
imp 56705 89
imp 259 56706
imp 46860 56707
spec 266 183 6058
spec 56708 394 56709
mp 50183 56710 54020
mp 26178 56711 6058
mp 56701 56702 56712
* 2336 5
s 56037
= 56714 56715
imp 56716 89
all 56717
imp 56718 89
imp 56719 89
all 56720
imp 56721 89
* 591 834
* 31936 56723
+ 56724 5
* 835 56725
= 56726 56683
imp 56727 89
all 56728
imp 56729 89
* 313 1642
* 49583 56731
+ 56732 1
spec 56720 56733 6058
* 1643 56733
* 37033 56732
s 56736
= 56735 56737
spec 56728 56732 6058
= 56726 1
* 1643 56732
+ 56741 56691
* 835 56724
+ 56743 56682
= 56744 1
+ 56741 56694
* 834 834
* 834 56747
s 56748
+ 56743 56749
= 56750 1
* 543 56732
s 56752
+ 56741 56753
* 3344 56724
s 56755
+ 56743 56756
= 56757 1
+ 1643 543
* 56759 56732
s 56760
+ 835 3344
* 56762 56724
s 56763
* 1 56724
s 56765
= 56764 56766
= 1 4065
= 4065 1
+ 313 183
* 56770 542
s 56771
+ 591 313
* 56773 549
s 56774
= 56775 1
+ 1642 543
s 56777
= 1 56762
+ 835 1
+ 834 1
s 56781
= 56780 56782
spec 11 1642 6058
spec 56783 543 56784
refl 56759
law 56786
subst 56779 56759 56778 56785 56787
= 56775 208
* 56773 1
+ 601 318
= 56790 56791
+ 593 5
* 56793 1
+ 53339 59
= 56794 56795
all 56796
spec 80 313 6058
spec 56797 183 56798
spec 56792 542 56799
refl 56772
law 56801
subst 56789 56771 56777 56800 56802
subst 56776 56778 56759 56788 56803
s 14280
= 4065 56805
+ 313 17
s 56807
= 1 56773
addS 313 17
law 56810
refl 56770
law 56812
subst 56809 56770 56808 56811 56813
= 593 208
+ 591 127
= 1 56816
refl 56807
law 56818
subst 56817 56807 142 6058 56819
refl 591
law 56821
subst 56815 142 56807 56820 56822
subst 54565 56808 56770 56814 56823
refl 37033
law 56825
subst 56806 591 56770 56824 56826
subst 56769 56772 56759 56804 56827
subst 56768 37033 56759 56828 56826
refl 56761
law 56830
subst 56767 56759 37033 56829 56831
+ 56741 56752
s 56833
+ 56743 56755
s 56835
= 56836 208
= 1 56763
* 56762 1
* 835 1
* 3344 1
+ 56840 56841
= 56839 56842
+ 2336 5
* 56844 1
* 2336 1
+ 56846 59
= 56845 56847
all 56848
spec 80 1643 6058
spec 56849 543 56850
spec 56843 56732 56851
refl 56760
law 56853
subst 56838 56760 56833 56852 56854
refl 56834
law 56856
subst 56837 56833 56760 56855 56857
addS 56741 56752
law 56859
subst 56758 56834 56761 56858 56860
subst 56758 56761 56737 56832 56861
+ 56743 208
= 56750 56863
= 1 56755
= 56755 1
* 183 49583
* 542 56731
* 56867 56868
* 549 56723
* 1 56870
= 56871 56748
* 313 31936
= 1 56873
= 56873 1
* 313 50237
* 591 35373
= 56877 601
refl 56876
law 56879
subst 56878 50237 542 6058 56880
+ 56459 3704
+ 24905 56882
+ 5 56883
= 1 56877
= 56877 1
+ 5 24905
* 14623 56887
* 14562 54977
= 56889 1
+ 56887 56882
+ 54977 1
+ 17 46574
= 56892 56893
spec 54319 24905 54320
spec 56894 56882 56895
* 51 56887
* 127 56887
+ 56897 56898
* 51 54977
* 142 54977
+ 56900 56901
= 56902 1
+ 56887 56898
+ 54977 56901
= 56905 56892
= 56901 1
+ 3704 56459
spec 52127 56459 52128
* 127 24905
+ 163 56910
* 142 4508
+ 161 56912
= 56913 1
+ 3704 56910
+ 4503 56912
= 56916 52125
= 56912 1
* 5 378
* 17 993
= 56920 70
refl 56919
law 56922
subst 56921 378 4508 25174 56923
* 3704 17
spec 25873 17 25876
* 163 17
* 161 127
= 56928 2914
refl 56927
law 56930
subst 56929 163 3704 25879 56931
= 1 56928
spec 25885 17 25886
subst 56933 56927 56910 56934 56931
subst 56918 56927 56925 56932 56935
subst 56918 56925 56919 56926 56936
subst 56918 56919 56459 56924 56937
refl 56915
law 56939
subst 56917 56910 56459 56938 56940
+ 1 56912
= 56913 56942
refl 56911
law 56944
subst 56943 163 3704 25879 56945
subst 56914 56915 56908 56941 56946
* 142 25
+ 161 1096
= 56948 56949
spec 34985 5 34986
spec 56950 24905 56951
subst 56907 56911 56908 56947 56952
subst 56907 56908 56882 56909 56953
refl 56904
law 56955
subst 56906 56898 56882 56954 56956
+ 1 56901
= 56902 56958
= 56900 1
* 51 24905
+ 1765 56961
+ 5201 55686
= 56963 1
+ 5 56961
+ 17 55686
= 56966 25
spec 56 24905 6058
refl 56965
law 56969
subst 56967 56961 24905 56968 56970
+ 1 55686
= 56963 56972
refl 56962
law 56974
subst 56973 1765 5 52278 56975
subst 56964 56965 56887 56971 56976
spec 55706 24905 55707
subst 56960 56962 56887 56977 56978
refl 56899
law 56980
subst 56959 56897 56887 56979 56981
subst 56903 56904 56891 56957 56982
spec 31495 56887 31496
subst 56890 56899 56891 56983 56984
subst 56890 56891 56884 56896 56985
* 14623 50237
* 14562 35373
= 56988 31493
= 35373 1
* 13486 5
* 14623 17
= 56992 1
+ 1765 69
+ 5201 378
= 56995 1
+ 5 69
+ 17 378
= 56998 25
refl 56997
law 57000
subst 56999 69 24905 24913 57001
= 56995 56484
refl 56994
law 57004
subst 57003 1765 5 52278 57005
subst 56996 56997 56887 57002 57006
= 31475 31478
spec 18436 17 18437
spec 57008 5 57009
subst 56993 56994 56887 57007 57010
= 35373 25092
refl 50237
law 57013
subst 57012 183 13486 31414 57014
subst 56990 56991 56887 57011 57015
refl 56987
law 57017
subst 56989 50237 56887 57016 57018
* 1 35373
= 56877 57020
subst 57021 313 14623 14669 56880
subst 56886 56987 56888 57019 57022
subst 56886 56888 56884 56986 57023
subst 56885 56876 56884 57024 56880
* 13486 52261
+ 17 4503
* 14623 57027
= 57028 1
+ 24905 56459
+ 52261 57030
+ 4508 56554
+ 57027 57032
= 57033 1
+ 3704 57030
+ 5 57035
+ 4503 57032
+ 17 57037
= 57038 25
= 57037 1
+ 24905 56908
+ 4503 56554
+ 4508 57042
= 57043 46574
refl 57041
law 57045
subst 57044 56908 56882 56909 57046
+ 4503 46574
+ 4508 52125
= 57048 57049
+ 3005 8
+ 3005 1
+ 5 57052
= 57051 57053
all 57054
spec 34 3704 6058
spec 57055 24905 57056
spec 57050 56459 57057
subst 57040 57041 56883 57047 57058
refl 57036
law 57060
subst 57039 57035 56883 57059 57061
+ 57027 1
+ 17 52125
= 57063 57064
spec 54319 3704 54320
spec 57065 57030 57066
subst 57034 57036 56884 57062 57067
* 51 52261
* 17 52261
+ 57069 57070
* 51 57027
* 127 57027
+ 57072 57073
= 57074 1
+ 52261 57070
+ 57027 57073
= 57077 57063
= 57073 1
+ 69 56590
* 127 4503
+ 378 57081
= 57082 1
+ 24905 56590
+ 4508 57081
= 57085 46574
= 57081 1
* 24905 127
spec 26947 127 26948
* 378 142
= 57090 24983
refl 56600
law 57092
subst 57091 69 24905 24913 57093
= 1 57090
spec 26957 127 26958
subst 57095 56600 56590 57096 57093
subst 57087 56600 57088 57094 57097
subst 57087 57088 56459 57089 57098
refl 57084
law 57100
subst 57086 56590 56459 57099 57101
+ 1 57081
= 57082 57103
refl 57080
law 57105
subst 57104 69 24905 24913 57106
subst 57083 57084 57030 57102 57107
* 127 25
+ 378 268
= 57109 57110
spec 55174 5 55175
spec 57111 3704 57112
subst 57079 57080 57030 57108 57113
refl 57076
law 57115
subst 57078 57070 57030 57114 57116
+ 1 57073
= 57074 57118
= 57072 1
+ 1765 56273
* 51 4503
+ 5201 57122
= 57123 1
+ 5 56273
+ 17 57122
= 57126 25
spec 56 3704 6058
refl 57125
law 57129
subst 57127 56273 3704 57128 57130
+ 1 57122
= 57123 57132
refl 57121
law 57134
subst 57133 1765 5 52278 57135
subst 57124 57125 52261 57131 57136
spec 55706 3704 55707
subst 57120 57121 52261 57137 57138
refl 57071
law 57140
subst 57119 57069 52261 57139 57141
subst 57075 57076 57031 57117 57142
spec 57008 52261 57009
subst 57029 57071 57031 57143 57144
subst 57029 57031 56884 57068 57145
* 13486 49583
* 14623 31936
= 57148 31475
refl 57147
law 57150
subst 57149 49583 52261 52289 57151
* 1 31936
= 56873 57153
refl 56867
law 57155
subst 57154 183 13486 31414 57156
subst 56875 57147 57026 57152 57157
subst 56875 57026 56884 57146 57158
subst 56875 56884 56876 57025 57159
subst 56875 56876 1642 56881 57160
subst 56874 56867 1642 57161 57156
* 834 1
= 57163 56748
= 1 56870
= 56870 1
* 542 313
* 57167 1642
* 549 591
* 57169 834
* 1 834
= 57170 57171
spec 14281 313 14282
refl 57168
law 57174
subst 57172 57167 1642 57173 57175
= 1 57170
* 57169 1
* 549 601
= 57178 57179
spec 21138 313 21139
spec 57180 1642 57181
subst 57177 57168 56868 57182 57175
subst 57166 57168 56692 57176 57183
refl 56868
law 57185
subst 57165 56868 56692 57184 57186
refl 56693
law 57188
subst 57164 56692 56868 57187 57189
subst 56872 1642 56867 57162 57190
* 31936 1
* 3344 57192
* 56873 14279
= 57193 57194
* 17362 59
* 598 14298
= 57196 57197
all 57198
* 27588 59
* 2887 70
= 57200 57201
all 57202
all 57203
spec 384 183 6058
spec 57204 542 57205
spec 57199 49583 57206
spec 57195 56731 57207
subst 56866 56869 56693 57191 57208
refl 56752
law 57210
subst 56865 56752 56693 57209 57211
refl 56746
law 57213
subst 56864 56693 56752 57212 57214
subst 56751 56754 56737 56862 57215
+ 56743 1
= 56744 57217
refl 56742
law 57219
subst 57218 56691 56694 6058 57220
subst 56745 56746 56737 57216 57221
+ 56724 1
* 835 57223
+ 56743 56840
= 57224 57225
* 2336 8
+ 56714 56846
= 57227 57228
all 57229
spec 74 1643 6058
spec 57230 56732 57231
spec 57226 1 57232
subst 56740 56742 56737 57222 57233
mp 56738 56739 57234
intro 57235
mp 56730 56734 57236
intro 57237
mp 56722 6058 57238
intro 57239
gen 57240
mp 56697 56713 57241
intro 57242
dne 57243
mp 56690 6058 57244
intro 57245
gen 57246
mp 56658 56681 57247
intro 57248
dne 57249
mp 56655 6058 57250
intro 57251
gen 57252
mp 408 6058 57253
intro 57254
dne 57255
intro 57256
intro 57257
intro 57258
intro 57259
gen 57260
gen 57261
gen 57262
gen 57263
mp 431 56645 57264
intro 57265
* 993 69
= 57267 1
* 127 83
* 127 69
* 142 57270
= 57271 1
* 127 35924
* 161 163
= 1 57274
spec 25885 70 25886
refl 380
law 57277
subst 57275 380 57273 57276 57278
= 57271 1096
= 57270 1
* 17 163
= 1 57282
= 57282 1
= 57282 70
refl 35924
law 57286
subst 57285 70 25092 25144 57287
subst 57284 56588 51791 56609 57288
subst 57283 35924 51791 57289 57287
* 17 64
= 56910 1
* 1 69
= 56919 59
refl 57293
law 57295
subst 57294 69 24905 24913 57296
* 25092 5
spec 25138 5 25139
* 70 5
= 56927 25092
refl 57300
law 57302
subst 57301 70 25092 25144 57303
= 1 56927
spec 25151 5 25154
subst 57305 57300 57291 57306 57303
subst 57292 57300 57298 57304 57307
subst 57292 57298 57293 57299 57308
subst 57292 57293 51791 57297 57309
= 57270 268
refl 83
law 57312
subst 57311 59 64 25095 57313
subst 57281 57291 51791 57310 57314
subst 57281 51791 35924 57290 57315
refl 57269
law 57317
subst 57280 83 35924 57316 57318
subst 57272 57273 380 57279 57319
spec 55629 59 55630
subst 57268 57269 380 57320 57321
gen 57322
gen 57323
gen 57324
gen 57325
mp 385 57266 57326
intro 57327
* 17 3155
s 57329
= 49570 57330
imp 57331 89
all 57332
imp 57333 89
s 59
* 6 57335
= 57336 371
spec 57332 57335 6058
s 64
* 208 57339
* 1 764
s 57341
= 57340 57342
* 6 5
s 57344
* 28319 57345
= 57346 1
+ 764 57341
+ 764 57348
+ 764 57349
+ 1 57350
+ 1 57351
+ 1 57352
+ 51 57353
+ 51 57354
* 208 22271
s 57356
* 6 3166
s 57358
= 1 57359
= 57359 1
+ 57354 51
+ 369 370
+ 369 57363
+ 369 57364
+ 5 57365
+ 5 57366
+ 5 57367
+ 51 57368
+ 57369 51
= 57370 1
+ 57353 51
+ 51 57372
+ 57368 51
+ 51 57374
= 57375 246
= 57374 1
+ 51 57352
+ 1 57378
spec 13440 57352 13442
+ 57352 51
+ 1 57381
+ 57367 51
+ 5 57383
= 57384 8
= 57383 1
+ 51 57351
+ 1 57387
spec 13440 57351 13442
+ 57351 51
+ 1 57390
+ 57366 51
+ 5 57392
= 57393 8
= 57392 1
+ 51 57350
+ 1 57396
spec 13440 57350 13442
+ 57350 51
+ 1 57399
+ 57365 51
+ 5 57401
= 57402 8
= 57401 1
+ 51 57349
+ 764 57405
+ 369 246
= 57407 35245
spec 35236 51 35237
spec 57408 57349 57409
+ 57349 51
+ 764 57411
+ 57364 51
+ 369 57413
= 57414 3161
= 57413 1
+ 51 57348
+ 764 57417
spec 57408 57348 57409
+ 57348 51
+ 764 57420
+ 57363 51
+ 369 57422
= 57423 3161
= 57422 1
+ 51 57341
+ 764 57426
spec 57408 57341 57409
+ 57341 51
+ 764 57429
+ 370 51
+ 369 57431
= 57432 3161
+ 370 1
+ 1 370
= 57434 57435
spec 15 57341 6058
spec 57436 51 57437
refl 57430
law 57439
subst 57433 57429 57426 57438 57440
+ 57363 1
+ 369 57434
= 57442 57443
+ 3155 5
+ 57445 1
= 57446 35233
all 57447
spec 23 764 6058
spec 57448 57341 57449
spec 57444 51 57450
subst 57425 57430 57427 57441 57451
subst 57425 57427 57417 57428 57452
refl 57421
law 57454
subst 57424 57420 57417 57453 57455
+ 57364 1
+ 369 57442
= 57457 57458
spec 57448 57348 57449
spec 57459 51 57460
subst 57416 57421 57418 57456 57461
subst 57416 57418 57405 57419 57462
refl 57412
law 57464
subst 57415 57411 57405 57463 57465
+ 57365 1
+ 369 57457
= 57467 57468
spec 57448 57349 57449
spec 57469 51 57470
subst 57404 57412 57406 57466 57471
subst 57404 57406 57396 57410 57472
refl 57400
law 57474
subst 57403 57399 57396 57473 57475
+ 57366 1
+ 5 57467
= 57477 57478
spec 22 57350 13457
spec 57479 51 57480
subst 57395 57400 57397 57476 57481
subst 57395 57397 57387 57398 57482
refl 57391
law 57484
subst 57394 57390 57387 57483 57485
+ 57367 1
+ 5 57477
= 57487 57488
spec 22 57351 13457
spec 57489 51 57490
subst 57386 57391 57388 57486 57491
subst 57386 57388 57378 57389 57492
refl 57382
law 57494
subst 57385 57381 57378 57493 57495
+ 57368 1
+ 5 57487
= 57497 57498
spec 22 57352 13457
spec 57499 51 57500
subst 57377 57382 57379 57496 57501
subst 57377 57379 57354 57380 57502
refl 57373
law 57504
subst 57376 57372 57354 57503 57505
+ 57369 1
+ 51 57497
= 57507 57508
spec 13498 57353 13499
spec 57509 51 57510
subst 57371 57373 57355 57506 57511
s 57354
= 1 57370
+ 57354 0
s 57515
+ 57369 0
s 57517
= 57518 208
add0 57354
law 57520
refl 57516
law 57522
subst 57519 57515 57354 57521 57523
addS 57354 0
law 57525
subst 57371 57516 57513 57524 57526
refl 57362
law 57528
subst 57514 57362 57513 57527 57529
= 57359 208
= 57358 1
* 246 35130
+ 5 369
+ 5 57534
+ 51 57535
* 13436 57536
= 57537 1
+ 1 57349
+ 35130 57539
+ 5 57364
+ 57536 57541
= 57542 1
+ 35129 57539
+ 51 57544
+ 57535 57541
+ 51 57546
= 57547 246
= 57546 1
+ 35128 57539
+ 1 57550
+ 57534 57541
+ 5 57552
= 57553 8
= 57552 1
+ 764 57539
+ 1 57556
+ 369 57541
+ 5 57558
= 57559 8
spec 35232 57349 35238
refl 57557
law 57562
subst 57560 57556 57351 57561 57563
+ 57534 1
= 57565 35231
spec 22 764 13457
spec 57566 57539 57567
subst 57555 57557 57352 57564 57568
refl 57551
law 57570
subst 57554 57550 57352 57569 57571
+ 57535 1
+ 5 57565
= 57573 57574
spec 22 35128 13457
spec 57575 57539 57576
subst 57549 57551 57353 57572 57577
refl 57545
law 57579
subst 57548 57544 57353 57578 57580
+ 57536 1
+ 51 57573
= 57582 57583
spec 13498 35129 13499
spec 57584 57539 57585
subst 57543 57545 57354 57581 57586
* 51 35130
* 1 35130
+ 57588 57589
* 51 57536
* 5 57536
+ 57591 57592
= 57593 1
+ 35130 57589
+ 57536 57592
= 57596 57582
= 57592 1
* 1 35129
+ 52 57599
* 5 57535
+ 35149 57601
= 57602 1
+ 1 57599
+ 5 57601
= 57605 8
= 57601 1
* 1 35128
+ 764 57608
* 5 57534
+ 369 57610
= 57611 3161
* 5 8
+ 369 59
= 57613 57614
spec 73 1 35160
spec 57615 764 57616
refl 57609
law 57618
subst 57612 57608 57348 57617 57619
spec 57615 35128 57616
subst 57607 57609 57349 57620 57621
refl 57604
law 57623
subst 57606 57599 57349 57622 57624
+ 1 57601
= 57602 57626
refl 57600
law 57628
subst 57627 52 1 35153 57629
subst 57603 57604 57539 57625 57630
spec 35159 35129 35161
subst 57598 57600 57539 57631 57632
refl 57595
law 57634
subst 57597 57589 57539 57633 57635
+ 1 57592
= 57593 57637
= 57591 1
* 51 35129
+ 4251 57640
* 51 57535
+ 4251 57642
= 57643 1
+ 51 57640
+ 51 57642
= 57646 246
= 57642 1
* 51 35128
+ 55 57649
* 51 57534
+ 1765 57651
= 57652 1
+ 1 57649
+ 5 57651
= 57655 8
= 57651 1
* 51 764
+ 55 57658
* 51 369
+ 1765 57660
= 57661 1
+ 1 57658
+ 5 57660
= 57664 8
spec 56 764 6058
refl 57663
law 57667
subst 57665 57658 764 57666 57668
+ 1 57660
= 57661 57670
refl 57659
law 57672
subst 57671 55 1 24795 57673
subst 57662 57663 35128 57669 57674
spec 18516 1 18517
spec 18515 764 57676
subst 57657 57659 35128 57675 57677
refl 57654
law 57679
subst 57656 57649 35128 57678 57680
+ 1 57651
= 57652 57682
refl 57650
law 57684
subst 57683 55 1 24795 57685
subst 57653 57654 35129 57681 57686
spec 18515 35128 57676
subst 57648 57650 35129 57687 57688
refl 57645
law 57690
subst 57647 57640 35129 57689 57691
+ 1 57642
= 57643 57693
refl 57641
law 57695
subst 57694 4251 51 18505 57696
subst 57644 57645 35130 57692 57697
spec 18512 35129 18518
subst 57639 57641 35130 57698 57699
refl 57590
law 57701
subst 57638 57588 35130 57700 57702
subst 57594 57595 57540 57636 57703
spec 18435 35130 35190
subst 57538 57590 57540 57704 57705
subst 57538 57540 57354 57587 57706
* 246 22271
* 13436 3166
= 57709 18433
refl 57708
law 57711
subst 57710 22271 35130 35206 57712
* 1 3166
= 57358 57714
refl 57356
law 57716
subst 57715 208 246 13940 57717
subst 57532 57708 57533 57713 57718
subst 57532 57533 57354 57707 57719
refl 57357
law 57721
subst 57531 57356 57354 57720 57722
subst 57361 57513 57362 57530 57723
subst 57361 57362 57355 57512 57724
subst 57360 57357 57355 57725 57722
+ 51 35128
* 27350 57727
+ 51 13436
+ 51 57534
* 57729 57730
= 57731 1
+ 1 57539
+ 51 57733
+ 57727 57734
+ 5 57541
+ 51 57736
+ 57730 57737
= 57738 1
+ 35128 57734
+ 51 57740
+ 57534 57737
+ 51 57742
= 57743 246
= 57742 1
+ 764 57734
+ 1 57746
+ 369 57737
+ 5 57748
= 57749 8
= 57748 1
+ 764 57733
+ 51 57752
+ 369 57736
+ 51 57754
= 57755 246
= 57754 1
spec 35232 57539 35238
subst 57757 57557 57352 57564 57758
refl 57753
law 57760
subst 57756 57752 57352 57759 57761
spec 57408 57733 57409
subst 57751 57753 57378 57762 57763
refl 57747
law 57765
subst 57750 57746 57378 57764 57766
spec 57566 57734 57567
subst 57745 57747 57379 57767 57768
subst 57745 57379 57354 57380 57769
refl 57741
law 57771
subst 57744 57740 57354 57770 57772
+ 57730 1
+ 51 57565
= 57774 57775
spec 13498 35128 13499
spec 57776 57734 57777
subst 57739 57741 57355 57773 57778
* 51 57727
* 246 57727
+ 57780 57781
* 51 57730
* 13436 57730
+ 57783 57784
= 57785 1
+ 57727 57781
+ 57730 57784
= 57788 57774
= 57784 1
+ 1 57348
+ 57727 57791
+ 5 57363
+ 57730 57793
= 57794 1
+ 35128 57791
+ 51 57796
+ 57534 57793
+ 51 57798
= 57799 246
= 57798 1
+ 764 57791
+ 1 57802
+ 369 57793
+ 5 57804
= 57805 8
spec 35232 57348 35238
refl 57803
law 57808
subst 57806 57802 57539 57807 57809
spec 57566 57791 57567
subst 57801 57803 57733 57810 57811
refl 57797
law 57813
subst 57800 57796 57733 57812 57814
spec 57776 57791 57777
subst 57795 57797 57734 57815 57816
* 1 57727
+ 57780 57818
* 5 57730
+ 57783 57820
= 57821 1
+ 57727 57818
+ 57730 57820
= 57824 57774
= 57820 1
+ 52 57608
+ 35149 57610
= 57828 1
+ 1 57608
+ 5 57610
= 57831 8
refl 57830
law 57833
subst 57832 57608 57348 57617 57834
+ 1 57610
= 57828 57836
refl 57827
law 57838
subst 57837 52 1 35153 57839
subst 57829 57830 57791 57835 57840
spec 35159 35128 35161
subst 57826 57827 57791 57841 57842
refl 57823
law 57844
subst 57825 57818 57791 57843 57845
+ 1 57820
= 57821 57847
= 57783 1
+ 4251 57649
+ 4251 57651
= 57851 1
+ 51 57649
+ 51 57651
= 57854 246
refl 57853
law 57856
subst 57855 57649 35128 57678 57857
= 57851 57682
refl 57850
law 57860
subst 57859 4251 51 18505 57861
subst 57852 57853 57727 57858 57862
spec 18512 35128 18518
subst 57849 57850 57727 57863 57864
refl 57819
law 57866
subst 57848 57780 57727 57865 57867
subst 57822 57823 57792 57846 57868
spec 18435 57727 35190
subst 57790 57819 57792 57869 57870
subst 57790 57792 57734 57817 57871
refl 57787
law 57873
subst 57789 57781 57734 57872 57874
+ 1 57784
= 57785 57876
refl 57782
law 57878
subst 57877 57780 57727 57865 57879
subst 57786 57787 57735 57875 57880
* 57729 1
+ 55 18433
= 57882 57883
spec 18436 246 18437
spec 57884 57727 57885
subst 57732 57782 57735 57881 57886
subst 57732 57735 57355 57779 57887
* 208 1
s 57889
* 27350 57890
* 57729 57345
= 57892 57882
= 57345 1
+ 35128 51
+ 57534 51
= 57896 1
+ 1 35208
spec 13440 764 13442
+ 1 35253
+ 5 35255
= 57901 8
refl 57900
law 57903
subst 57902 35253 35208 35254 57904
spec 57566 51 57567
subst 57897 57900 57898 57905 57906
subst 57897 57898 57727 57899 57907
s 35128
= 1 57896
+ 35128 0
s 57911
+ 57534 0
s 57913
= 57914 208
add0 35128
law 57916
refl 57912
law 57918
subst 57915 57911 35128 57917 57919
addS 35128 0
law 57921
subst 57897 57912 57909 57920 57922
refl 57895
law 57924
subst 57910 57895 57909 57923 57925
= 57345 208
= 57344 1
* 246 1
* 13436 5
= 57930 1
+ 55 764
+ 1765 369
= 57933 35151
refl 57932
law 57935
subst 57934 55 1 24795 57936
spec 18435 1 35190
subst 57931 57932 35128 57937 57938
= 57344 64
refl 57889
law 57941
subst 57940 208 246 13940 57942
subst 57928 57929 35128 57939 57943
refl 57890
law 57945
subst 57927 57889 35128 57944 57946
subst 57894 57909 57895 57926 57947
subst 57894 57895 57727 57908 57948
refl 57891
law 57950
subst 57893 57890 57727 57949 57951
* 1 57345
= 57346 57953
s 208
= 28319 1
+ 246 51
+ 13436 51
= 57958 1
+ 51 13921
+ 51 13444
= 57961 246
refl 57960
law 57963
subst 57962 13921 246 13923 57964
spec 13497 51 35136
subst 57959 57960 27350 57965 57966
s 246
= 1 57958
+ 246 0
s 57970
+ 13436 0
s 57972
= 57973 208
add0 246
law 57975
refl 57971
law 57977
subst 57974 57970 246 57976 57978
addS 246 0
law 57980
subst 57959 57971 57968 57979 57981
refl 57957
law 57983
subst 57969 57957 57968 57982 57984
= 28319 208
refl 57955
law 57987
subst 57986 208 246 13940 57988
subst 57956 57968 57957 57985 57989
subst 57956 57957 27350 57967 57990
* 57955 57890
refl 57992
law 57993
subst 57954 57955 27350 57991 57994
subst 57347 57891 57728 57952 57995
subst 57347 57728 57355 57888 57996
subst 57347 57355 57357 57726 57997
subst 57343 208 5 49569 57998
mp 57337 57338 57999
intro 58000
mp 57334 6058 58001
intro 58002
gen 58003
mp 211 49562 58004
intro 58005
dne 58006
intro 58007
gen 58008
mp 377 57328 58009
intro 58010
spec 213 1 6058
mp 207 58012 14169
intro 58013
gen 58014
mp 368 58011 58015
intro 58016
imp 346 89
all 58018
= 53158 17
imp 58020 89
all 58021
imp 58022 89
imp 58023 89
imp 646 58024
imp 58025 89
imp 58026 89
all 58027
imp 58028 89
* 208 5
spec 330 58030 6058
spec 58029 17 58031
imp 654 89
all 58033
imp 58034 89
spec 58033 1 6058
imp 53165 654
* 411 1
+ 58038 5
= 58039 542
imp 58040 89
all 58041
imp 58042 89
imp 58043 89
imp 31741 58044
imp 58045 89
imp 58046 31750
all 58047
= 339 549
imp 58049 89
all 58050
imp 58051 89
imp 58052 89
imp 337 58053
imp 58054 89
= 549 348
imp 58056 89
all 58057
imp 58058 89
imp 58059 89
imp 337 58060
imp 58061 89
imp 58055 58062
all 58063
all 58064
spec 359 127 6058
spec 58065 17 58066
spec 58048 5 58067
spec 58037 1 58068
mp 346 58069 6058
mp 355 58036 58070
intro 58071
mp 58035 6058 58072
intro 58073
gen 58074
mp 58019 58032 58075
intro 58076
dne 58077
gen 58078
gen 58079
gen 58080
mp 366 58017 58081
intro 58082
mp 345 6058 53288
intro 58084
dne 58085
mp 337 6058 58086
mp 343 6058 6058
intro 58088
intro 58089
mp 345 6058 58090
intro 58091
dne 58092
spec 494 1 6058
= 1 53301
subst 58095 339 142 6058 53309
subst 4776 339 348 53310 58096
mp 349 58094 58097
intro 58098
mp 496 6058 58099
intro 58100
gen 58101
mp 342 58093 58102
intro 58103
dne 58104
mp 352 58087 58105
intro 58106
intro 58107
gen 58108
gen 58109
gen 58110
gen 58111
mp 360 58083 58112
intro 58113
= 319 183
imp 58115 89
all 58116
imp 58117 89
imp 58118 89
imp 317 58119
imp 58120 89
imp 58121 89
all 58122
imp 58123 89
imp 329 58124
all 58125
= 49571 0
imp 58127 89
all 58128
imp 58129 89
imp 58130 89
imp 24731 58131
imp 58132 89
imp 58133 89
all 58134
imp 58135 89
ind 329
+ 58 0
= 58138 0
imp 58139 89
all 58140
imp 58141 89
imp 58142 89
imp 250 58143
imp 58144 89
spec 58134 0 6058
mp 250 6058 46382
* 208 0
+ 58148 0
= 58149 0
spec 58140 0 6058
* 6 0
+ 58152 0
= 58153 1
mul0 208
law 58155
add0 58148
law 58157
subst 58154 58148 0 58156 58158
mp 58150 58151 58159
intro 58160
mp 58142 58147 58161
intro 58162
mp 58145 58146 58163
intro 58164
mp 58136 58137 58165
+ 601 5
= 58167 313
imp 58168 89
all 58169
imp 58170 89
imp 58171 89
imp 3493 58172
imp 58173 89
imp 58174 89
all 58175
imp 58176 89
mp 323 6058 6058
intro 58178
intro 58179
mp 325 6058 58180
intro 58181
dne 58182
+ 53339 5
= 58184 591
imp 58185 89
all 58186
imp 58187 89
imp 58188 89
imp 32650 58189
imp 58190 89
imp 58191 89
all 58192
imp 58193 89
= 6 313
imp 58195 89
= 28252 591
imp 58197 89
all 58198
imp 58199 89
+ 601 183
= 58201 313
imp 58202 89
all 58203
imp 58204 89
imp 58205 89
imp 58200 58206
imp 58207 89
spec 58192 6 6058
imp 13504 89
imp 58210 28354
imp 3651 58211
spec 225 6 6058
spec 58212 313 58213
mp 31737 58214 6058
mp 58196 58215 6058
mp 58200 6058 58216
+ 318 6
= 58218 183
spec 58203 1 6058
+ 598 183
= 58221 1
s 319
s 53331
= 58224 208
refl 58223
law 58226
subst 58225 319 17 6058 58227
addS 318 5
law 58229
subst 58222 58223 183 58228 58230
mp 58219 58220 58231
intro 58232
mp 58205 58217 58233
intro 58234
mp 58208 58209 58235
intro 58236
mp 58194 6058 58237
intro 58238
+ 601 0
= 58240 313
imp 58241 89
all 58242
imp 58243 89
imp 58244 89
imp 46860 58245
imp 58246 89
spec 58192 0 6058
mp 46860 6058 46862
* 313 208
+ 58250 0
= 58251 183
spec 58242 208 6058
+ 53733 0
= 58254 1
+ 318 313
= 53580 1
+ 64 1
+ 64 183
= 58258 58259
subst 13766 6 313 6058 46310
subst 46864 313 6 58261 46873
+ 58 6
refl 58263
law 58264
subst 58260 6 313 58262 58265
subst 58257 58218 183 58231 58266
mulS 313 1
law 58268
add0 58250
law 58270
subst 58255 58250 58256 58269 58271
subst 58255 58256 183 58267 58272
mp 58252 58253 58273
intro 58274
mp 58244 58249 58275
intro 58276
mp 58247 58248 58277
intro 58278
mp 58194 6058 58279
intro 58280
mp 58196 58239 58281
intro 58282
dne 58283
mp 58194 6058 58284
intro 58285
gen 58286
mp 322 58183 58287
intro 58288
dne 58289
intro 58290
mp 325 6058 53472
intro 58292
dne 58293
mp 317 58291 58294
mp 58177 6058 58295
intro 58296
gen 58297
mp 328 6058 58298
intro 58299
dne 58300
intro 58301
gen 58302
mp 58126 58166 58303
gen 58304
mp 331 58114 58305
intro 58306
imp 28359 298
imp 259 58308
all 58309
imp 58310 302
imp 58311 89
imp 58312 89
imp 259 58313
imp 58314 89
imp 58315 89
all 58316
imp 58317 89
imp 310 58318
all 58319
imp 1058 298
imp 259 58321
all 58322
imp 58323 215
imp 58324 89
imp 58325 89
imp 259 58326
imp 58327 89
imp 58328 89
all 58329
imp 58330 89
ind 310
= 59 183
imp 58333 89
all 58334
imp 58335 89
imp 1058 58336
imp 259 58337
all 58338
imp 117 89
imp 58339 58340
imp 58341 89
imp 58342 89
imp 250 58343
imp 58344 89
spec 58329 208 6058
spec 196 0 6058
spec 27754 1 27755
spec 27753 0 58348
mp 259 58349 6058
mp 1058 58350 6058
mp 45298 58347 58351
intro 58352
dne 58353
intro 58354
intro 58355
gen 58356
mp 58339 6058 58357
mp 117 58358 53140
intro 58359
mp 58342 58147 58360
intro 58361
mp 58345 58346 58362
intro 58363
mp 58331 58332 58364
= 8 591
imp 58366 89
all 58367
imp 58368 89
imp 58369 298
imp 259 58370
all 58371
imp 58372 27880
imp 58373 89
imp 58374 89
imp 259 58375
imp 58376 89
imp 58377 89
all 58378
imp 58379 89
* 5 183
= 246 58381
imp 58382 89
all 58383
imp 58384 89
* 17 313
= 59 58386
imp 58387 89
all 58388
imp 58389 89
imp 28359 58390
imp 259 58391
all 58392
= 128 58381
imp 58394 89
all 58395
imp 58396 89
imp 58397 89
imp 58393 58398
imp 58399 89
imp 58400 89
imp 58385 58401
imp 58402 89
spec 58378 35200 6058
spec 265 6 37369
mp 259 58405 6058
spec 250 5 6058
mp 49219 58406 58407
mp 58385 6058 58408
imp 13766 89
spec 25390 183 25392
imp 393 446
imp 259 58412
spec 58413 1 6058
mp 259 58414 6058
spec 281 17 26102
spec 224 183 28516
mp 28359 58417 6058
mp 58410 58418 6058
mp 317 58416 58419
mp 294 58415 58420
mp 298 58411 58421
mp 58390 6058 58422
intro 58423
= 64 58381
spec 58388 5 6058
= 25092 58386
subst 1459 1 183 6058 14166
* 1 313
= 318 58429
spec 66 183 6058
spec 58430 5 58431
subst 58427 183 1 58428 58432
mp 58425 58426 58433
intro 58434
mp 58390 6058 58435
intro 58436
mp 58410 58424 58437
intro 58438
dne 58439
intro 58440
intro 58441
gen 58442
mp 58393 6058 58443
= 8 58381
imp 58445 89
all 58446
imp 58447 89
spec 49099 1 49100
spec 42713 35200 58449
mp 136 58450 6058
spec 289 1 6058
spec 288 6 58452
mp 49219 58453 58407
mp 58448 58451 58454
mp 58397 58444 58455
intro 58456
mp 58400 58409 58457
intro 58458
mp 58403 58404 58459
intro 58460
intro 58461
mp 303 6058 14122
intro 58463
dne 58464
mp 136 58462 58465
intro 58466
mp 301 6058 6058
intro 58468
intro 58469
mp 303 6058 58470
intro 58471
dne 58472
mp 301 58467 58473
intro 58474
mp 304 6058 6058
intro 58476
intro 58477
mp 306 6058 58478
intro 58479
dne 58480
mp 304 58475 58481
intro 58482
mp 306 6058 22722
intro 58484
dne 58485
mp 259 58483 58486
intro 58487
mp 307 58488 6058
mp 58380 6058 58489
intro 58490
gen 58491
mp 309 6058 58492
intro 58493
dne 58494
intro 58495
gen 58496
mp 58320 58365 58497
gen 58498
mp 312 58307 58499
intro 58500
+ 25405 1
= 58502 69
imp 58503 89
all 58504
imp 58505 89
= 25 25405
imp 58507 89
all 58508
imp 58509 89
= 128 46727
imp 58511 89
all 58512
imp 58513 89
+ 46727 1
= 58515 5
imp 58516 89
all 58517
imp 58518 89
imp 58519 136
imp 58514 58520
spec 42714 35149 42715
spec 58521 59 58522
= 5 35149
spec 45839 35149 45840
= 1 25405
refl 35149
law 58527
subst 58526 35149 5 27773 58528
mp 58524 58525 58529
mp 58510 58523 58530
= 58515 163
imp 58532 89
all 58533
imp 58534 89
imp 259 58535
imp 25996 58536
= 162 1003
imp 58538 89
all 58539
imp 58540 89
imp 123 58541
imp 27947 58542
all 58543
spec 27874 5 27875
spec 58544 51 58545
spec 58537 1 58546
mp 14461 58547 14744
mp 259 58548 6058
mp 58506 58531 58549
intro 58550
gen 58551
gen 58552
mp 290 58501 58553
intro 58554
+ 13446 1
= 58556 13444
imp 58557 89
all 58558
imp 58559 89
= 48934 18
imp 58561 89
all 58562
imp 58563 89
imp 58564 42711
all 58565
spec 181 5 6058
spec 58566 1 58567
spec 179 51 58568
= 184 13444
imp 58570 89
all 58571
imp 58572 89
= 58556 183
imp 58574 89
all 58575
imp 58576 89
+ 14646 1
= 58578 313
imp 58579 89
all 58580
imp 58581 89
= 58578 5
imp 58583 89
all 58584
imp 58585 89
imp 3651 58586
imp 58582 58587
+ 14574 1
= 58589 17
imp 58590 89
all 58591
imp 58592 89
= 58589 5
imp 58594 89
all 58595
imp 58596 89
imp 123 58597
imp 58593 58598
all 58599
spec 140 13444 6058
spec 58600 6 58601
spec 58588 13921 58602
= 13444 6
imp 13506 58586
spec 125 13444 6058
spec 58605 6 58606
subst 13766 6 13436 13523 46310
subst 13506 13436 6 58608 13451
mp 58604 58607 58609
mp 58577 58603 58610
= 7 13444
imp 58612 89
all 58613
imp 58614 89
spec 27691 13921 27692
mp 188 58616 6058
= 208 13921
spec 28139 13921 28140
subst 13924 13921 246 13923 13938
subst 13920 246 13921 58620 13940
mp 58618 58619 58621
mp 58615 58617 58622
mp 58573 58611 58623
mp 58560 58569 58624
intro 58625
gen 58626
gen 58627
mp 283 58555 58628
intro 58629
= 1096 378
imp 58631 89
all 58632
imp 58633 89
= 51758 69
spec 58632 64 6058
subst 51774 268 17 6058 51776
subst 51763 51772 69 58637 51780
mp 58635 58636 58638
intro 58639
mp 58634 6058 58640
intro 58641
gen 58642
mp 271 6058 58643
intro 58644
dne 58645
intro 58646
gen 58647
gen 58648
gen 58649
mp 280 58630 58650
intro 58651
+ 4251 1
= 58653 69
imp 58654 89
all 58655
imp 58656 89
= 58653 5
imp 58658 89
all 58659
imp 58660 89
imp 58661 259
imp 4255 58662
spec 27754 4251 27755
spec 58663 59 58664
= 51 4251
imp 24650 259
spec 125 51 6058
spec 58667 4251 58668
mp 58666 58669 28433
mp 4255 58665 58670
= 58653 163
imp 58672 89
all 58673
imp 58674 89
imp 259 58675
imp 523 58676
= 54000 1003
imp 58678 89
all 58679
imp 58680 89
imp 123 58681
imp 389 58682
all 58683
spec 54015 5 54016
spec 58684 51 58685
spec 58677 1 58686
mp 255 58687 6058
mp 259 58688 6058
mp 58657 58671 58689
intro 58690
intro 58691
gen 58692
gen 58693
mp 267 58652 58694
intro 58695
gen 49227
mp 251 58696 58697
intro 58698
= 236 235
= 235 25840
imp 58701 3462
imp 3441 58702
= 25840 236
imp 58704 1009
imp 42711 58705
all 58706
spec 241 5 6058
spec 58707 17 58708
spec 58703 1 58709
mp 405 58710 27884
* 127 6
= 1 58712
refl 235
law 58714
subst 58713 235 236 6058 58715
mp 58700 58711 58716
subst 1174 5 17 58717 24705
mp 37 6058 58718
intro 58719
= 25840 235
imp 58721 17396
imp 147 58722
* 142 208
= 58724 236
imp 58725 32710
imp 1739 58726
all 58727
spec 241 17 6058
spec 58728 5 58729
spec 58723 1 58730
mp 132 58731 6058
mp 237 58732 6058
mp 37 6058 58733
intro 58734
mp 27879 58720 58735
intro 58736
dne 58737
intro 58738
gen 58739
gen 58740
gen 58741
mp 245 58699 58742
intro 58743
= 35200 0
= 142 143
subst 58746 0 1 14167 45313
subst 21541 128 17 6058 58747
intro 58748
= 58258 0
= 55007 0
imp 58751 206
spec 233 64 6058
spec 58752 1 58753
+ 24905 5
= 58755 1
= 1 58381
mulS 1 5
law 58758
refl 35200
law 58760
subst 58757 35200 58258 58759 58761
subst 58756 35200 0 6058 58762
mp 58750 58754 58763
mp 206 58749 58764
intro 58765
+ 58712 35200
+ 58712 0
= 58767 58768
+ 1 58381
= 58770 13926
= 58381 0
imp 58771 58772
+ 1 58386
= 58774 13
= 58386 5
imp 58775 58776
all 58777
spec 46 35200 6058
spec 58778 0 58779
spec 58773 58712 58780
* 142 183
+ 58782 58381
= 58783 1
* 128 6
* 41465 183
= 58786 1
* 17 6
= 46162 1
+ 58782 0
= 1 58790
add0 58712
law 58792
refl 58768
law 58794
subst 58791 58768 58712 58793 58795
= 1 58782
refl 58712
law 58798
subst 58797 58712 58788 6058 58799
subst 58789 58712 58768 58796 58800
* 1 183
= 58786 58802
refl 58785
law 58804
subst 58803 128 17 6058 58805
subst 58787 58788 58768 58801 58806
+ 3704 127
+ 64 58808
+ 1 58809
= 1 58786
* 13707 13436
* 41460 13486
= 58813 1
+ 1 64
+ 58815 58808
+ 56887 1
+ 5 55007
= 58817 58818
spec 22 64 13457
spec 58819 58808 58820
* 1 13436
* 127 13436
+ 58822 58823
* 5 13486
* 142 13486
+ 58825 58826
= 58827 1
+ 58815 58823
+ 56887 58826
= 58830 58817
= 58826 1
+ 127 3704
spec 14648 3704 14649
+ 46727 163
+ 25437 161
= 58836 1
+ 127 163
+ 142 161
= 58839 143
refl 58838
law 58841
subst 58840 163 3704 25879 58842
= 58836 52276
refl 58835
law 58845
subst 58844 46727 127 46739 58846
subst 58837 58838 58833 58843 58847
spec 46746 5 46747
subst 58832 58835 58833 58848 58849
subst 58832 58833 58808 58834 58850
refl 58829
law 58852
subst 58831 58823 58808 58851 58853
+ 1 58826
= 58827 58855
= 58825 1
+ 52 64
+ 35149 24905
+ 1 24905
= 58859 58860
refl 58858
law 58862
subst 58861 52 1 35153 58863
spec 35159 5 35161
subst 58857 58858 58815 58864 58865
refl 58824
law 58867
subst 58856 58822 58815 58866 58868
subst 58828 58829 58816 58854 58869
* 41460 1
+ 59 1096
= 58871 58872
spec 79 127 14312
spec 58873 13436 58874
subst 58814 58824 58816 58870 58875
subst 58814 58816 58810 58821 58876
* 13707 6
* 41460 183
= 58879 58871
refl 58878
law 58881
subst 58880 6 13436 13523 58882
subst 58803 128 13707 41467 58805
subst 58787 58878 58812 58883 58884
subst 58787 58812 58810 58877 58885
subst 58811 58785 58810 58886 58805
+ 58808 58815
+ 4503 142
+ 58889 56887
= 58890 1
+ 64 127
+ 1 58892
+ 3704 58893
+ 24905 142
+ 5 58895
+ 4503 58896
= 58897 1
+ 3704 58892
+ 1 58899
+ 4503 58895
+ 5 58901
= 58902 8
+ 4503 55007
+ 24905 52125
= 58904 58905
spec 57055 64 57056
spec 58906 127 58907
refl 58900
law 58909
subst 58903 58899 58809 58908 58910
spec 57055 1 57056
spec 56164 58892 58912
subst 58898 58900 58810 58911 58913
+ 127 58815
+ 3704 58915
+ 142 56887
+ 4503 58917
= 58918 52125
= 58917 1
+ 127 64
+ 1 58921
+ 142 24905
+ 5 58923
= 58924 8
spec 14648 64 14649
refl 58922
law 58927
subst 58925 58921 58892 58926 58928
spec 48918 64 54788
subst 58920 58922 58893 58929 58930
refl 58916
law 58932
subst 58919 58915 58893 58931 58933
+ 58889 1
+ 4503 143
= 58935 58936
+ 3005 5
+ 58938 1
= 58939 57051
all 58940
spec 23 3704 6058
spec 58941 127 58942
spec 58937 58815 58943
subst 58891 58916 58894 58934 58944
subst 58891 58894 58810 58914 58945
+ 58808 35200
+ 58889 58381
= 58948 58935
= 58381 1
= 58381 59
subst 58951 6 13436 13523 58761
subst 58950 58822 58815 58866 58952
refl 58947
law 58954
subst 58949 35200 58815 58953 58955
= 58783 58770
= 58782 1
= 58782 1096
subst 58959 6 13436 13523 58799
subst 58958 58823 58808 58851 58960
refl 58767
law 58962
subst 58957 58712 58808 58961 58963
subst 58784 58947 58888 58956 58964
subst 58784 58888 58810 58946 58965
subst 58784 58810 58785 58887 58966
subst 58784 58785 58768 58807 58967
mp 58769 58781 58968
mp 58745 58766 58969
mp 17396 6058 58970
intro 58971
gen 58972
mp 131 6058 58973
intro 58974
dne 58975
intro 58976
intro 58977
gen 58978
gen 58979
gen 58980
mp 242 58744 58981
intro 58982
= 13904 0
imp 58984 46384
imp 232 58985
all 58986
= 13926 0
imp 58988 47200
ind 232
mp 58989 58990 47248
= 9 0
nz 8
law 58993
= 1 13905
addS 5 1
law 58996
subst 58995 13904 9 58997 13942
subst 13431 13904 0 6058 58998
mp 58992 58994 58999
intro 59000
dne 59001
intro 59002
intro 59003
gen 59004
mp 58987 58991 59005
gen 59006
mp 234 58983 59007
intro 59008
spec 23089 1 23090
spec 14089 5 59010
spec 23611 1 23612
mp 123 59012 6058
mp 202 59013 6058
mp 201 59011 59014
mp 219 59015 6058
mp 23075 23076 59016
intro 59017
dne 59018
intro 59019
intro 59020
gen 59021
gen 59022
mp 230 59009 59023
intro 59024
mp 207 58012 6058
spec 748 1 6058
+ 591 5
= 59028 1
subst 51144 150 17 6058 51146
subst 1147 17 150 59030 24838
= 59028 143
+ 51 13707
+ 127 208
+ 142 6
= 1 59035
= 59035 1
+ 127 246
+ 142 13436
= 59039 1
+ 51 128
+ 51 41465
= 59042 246
refl 59041
law 59044
subst 59043 128 13707 41467 59045
spec 14566 1 14572
subst 59040 59041 59033 59046 59047
= 59035 143
refl 59034
law 59050
subst 59049 208 246 13940 59051
subst 59037 59038 59033 59048 59052
subst 59036 59034 59033 59053 59051
+ 14623 1
+ 14562 5
= 59056 1
+ 14562 1
= 59058 14565
spec 13498 127 13499
spec 59059 1 59060
subst 59057 59041 59033 59046 59061
= 59028 13
refl 695
law 59064
subst 59063 313 14623 14669 59065
subst 59029 59055 59033 59062 59066
subst 59029 59033 59034 59054 59067
subst 59032 208 5 49569 59068
subst 59029 150 17 59031 59069
mp 968 59027 59070
intro 59071
mp 750 6058 59072
intro 59073
gen 59074
mp 211 59026 59075
intro 59076
dne 59077
mp 971 6058 59078
intro 59079
= 127 128
subst 59081 0 1 14167 45498
subst 21473 25 5 6058 59082
mp 37 6058 59083
intro 59084
dne 59085
mp 971 6058 59086
intro 59087
mp 207 59080 59088
intro 59089
dne 59090
mp 971 6058 59091
intro 59092
gen 59093
mp 122 6058 59094
intro 59095
dne 59096
intro 59097
intro 59098
gen 59099
gen 59100
mp 226 59025 59101
intro 59102
imp 12971 89
all 59104
imp 59105 89
imp 3151 59106
all 59107
imp 221 59108
all 59109
imp 112 89
imp 59111 1058
all 59112
ind 221
mp 112 6058 24762
intro 59115
dne 59116
intro 59117
gen 59118
mp 59113 59114 59119
spec 189 17 44806
spec 27881 1 6058
imp 665 50201
spec 190 17 6058
spec 59123 1 59124
mp 136 59125 6058
subst 4195 208 5 49569 59126
mp 971 6058 59127
intro 59128
mp 302 59122 59129
mp 294 59121 59130
subst 58369 208 5 49569 59131
mp 26022 6058 59132
intro 59133
gen 59134
mp 211 59026 59135
intro 59136
dne 59137
mp 59106 6058 59138
intro 59139
spec 112 6 6058
subst 28359 0 1 14167 59141
mp 59106 6058 59142
intro 59143
mp 207 59140 59144
intro 59145
dne 59146
intro 59147
gen 59148
intro 59149
gen 59150
mp 59110 59120 59151
mp 222 59103 59152
intro 59153
imp 46384 89
= 6 208
imp 59156 89
all 59157
imp 59158 89
imp 59155 59159
imp 213 59160
all 59161
imp 47200 89
imp 46380 89
all 59164
imp 59165 89
imp 59163 59166
ind 213
mp 47200 6058 24857
intro 59169
dne 59170
intro 59171
mp 59167 59168 59172
= 208 208
spec 59157 1 6058
mp 59174 59175 46634
intro 59176
intro 59177
intro 59178
gen 59179
mp 59162 59173 59180
mp 214 59154 59181
intro 59182
mp 201 59011 6058
spec 125 1 6058
spec 124 5 59185
mp 1459 59186 47847
mp 219 59184 59187
mp 23075 23076 59188
intro 59189
intro 59190
gen 59191
gen 59192
mp 205 59183 59193
intro 59194
nz 1
law 59196
= 13904 13507
= 46613 13926
imp 59199 46160
+ 1 183
= 59201 13
= 183 5
imp 59202 59203
all 59204
spec 46 208 6058
spec 59205 0 59206
spec 59200 5 59207
subst 13302 5 13507 48755 6058
subst 13906 13429 7 56667 13944
subst 13906 7 13507 59209 59210
mp 59198 59208 59211
mp 46384 59197 59212
mp 89 6058 59213
intro 59214
gen 59215
mp 194 6058 59216
intro 59217
dne 59218
intro 59219
gen 59220
mp 197 59195 59221
intro 59222
spec 27687 1 6058
= 51333 208
subst 1174 5 25 48645 24705
= 51333 1
+ 51 42
s 25
= 1 51334
= 51334 1
+ 42 51
+ 1276 51
= 59233 1
+ 1 13486
spec 13440 17 13442
+ 1 13446
+ 5 14646
= 59238 8
refl 59237
law 59240
subst 59239 13446 13486 31351 59241
= 48458 13912
spec 22 17 13457
spec 59243 51 59244
subst 59234 59237 59235 59242 59245
subst 59234 59235 59228 59236 59246
s 42
= 1 59233
+ 42 0
s 59250
+ 1276 0
s 59252
= 59253 208
add0 42
law 59255
refl 59251
law 59257
subst 59254 59250 42 59256 59258
addS 42 0
law 59260
subst 59234 59251 59248 59259 59261
refl 59232
law 59263
subst 59249 59232 59248 59262 59264
= 51334 208
refl 59229
law 59267
subst 59266 25 42 48039 59268
subst 59231 59248 59232 59265 59269
subst 59231 59232 59228 59247 59270
subst 59230 59229 59228 59271 59268
+ 14623 5
= 59273 1
+ 51 150
= 59275 246
refl 13495
law 59277
subst 59276 25 42 48039 59278
= 59055 59041
spec 13498 17 13499
spec 59280 1 59281
subst 59274 13495 59228 59279 59282
= 51333 13
refl 184
law 59285
subst 59284 183 13486 31414 59286
subst 59227 13494 59228 59283 59287
subst 59227 59228 59229 59272 59288
subst 59225 25 5 59226 59289
mp 185 59224 59290
intro 59291
mp 27689 6058 59292
intro 59293
gen 59294
mp 122 6058 59295
intro 59296
dne 59297
intro 59298
gen 59299
gen 59300
mp 191 59223 59301
intro 59302
spec 145 1 6058
+ 128 5
= 59305 18
= 48934 128
= 41465 127
imp 59307 59308
= 48564 8
= 48563 5
imp 59310 59311
all 59312
spec 40 128 6058
spec 59313 17 59314
spec 59309 5 59315
+ 41465 17
= 59317 1
+ 1 1276
+ 148 5
= 1 59320
= 59320 1
+ 1214 5
= 59323 1
+ 5 13707
spec 32 127 54649
+ 17 41465
= 59327 25
refl 13912
law 59329
subst 59328 128 13707 41467 59330
+ 17 143
= 48467 59332
spec 54319 127 54320
spec 59333 1 59334
subst 59324 13912 59325 59331 59335
subst 59324 59325 59319 59326 59336
= 59320 13
refl 174
law 59339
subst 59338 150 1276 48322 59340
subst 59322 48458 59319 59337 59341
subst 59321 174 59319 59342 59340
+ 13707 5
+ 41460 17
= 59345 1
+ 1 150
+ 5 148
= 59348 8
refl 59347
law 59350
subst 59349 150 1276 48322 59351
+ 41460 1
= 59353 48917
spec 22 127 13457
spec 59354 5 59355
subst 59346 59347 59319 59352 59356
= 59317 42
refl 59305
law 59359
subst 59358 128 13707 41467 59360
subst 59318 59344 59319 59357 59361
subst 59318 59319 174 59343 59362
subst 59318 174 18 6058 59363
mp 59306 59316 59364
mp 129 59304 59365
intro 59366
mp 147 6058 59367
intro 59368
gen 59369
mp 177 6058 59370
intro 59371
dne 59372
intro 59373
gen 59374
gen 59375
gen 59376
mp 182 59303 59377
intro 59378
= 50103 161
imp 59380 89
all 59381
imp 59382 89
= 52218 25844
imp 59384 89
all 59385
imp 59386 89
+ 3704 1096
+ 25844 59388
= 59389 161
spec 59385 59388 6058
+ 4503 64
+ 28673 59392
= 59393 2914
= 1 45815
refl 505
law 59396
subst 59395 505 142 6058 59397
subst 2391 142 505 59398 30352
* 45815 5
+ 4503 59400
+ 28673 59401
* 45815 1
= 59402 59403
subst 41466 128 17 6058 41469
subst 1147 17 128 59405 24838
= 59402 1
+ 3704 3005
+ 25859 59408
+ 64 59409
* 505 128
* 45815 41465
= 1 59412
= 59412 1
* 48375 13707
+ 17 542
* 59416 41460
= 59417 1
+ 64 3704
+ 25859 3005
+ 59419 59420
+ 24905 4503
+ 2763 25562
+ 59422 59423
= 59424 1
+ 3704 59420
+ 64 59426
+ 4503 59423
+ 24905 59428
= 59429 55007
+ 4503 48912
+ 2763 52125
= 59431 59432
spec 57055 25859 57056
spec 59433 3005 59434
refl 59427
law 59436
subst 59430 59426 59409 59435 59437
+ 59422 1
= 59439 58905
spec 55110 3704 55111
spec 59440 59420 59441
subst 59425 59427 59410 59438 59442
* 5 13707
* 394 13707
+ 59444 59445
* 17 41460
* 542 41460
+ 59447 59448
= 59449 1
+ 59419 59445
+ 59422 59448
= 59452 59439
= 59448 1
+ 1218 25844
+ 1377 28673
= 59456 1
+ 25859 25844
+ 2763 28673
= 59459 48912
spec 42388 127 42389
refl 59458
law 59462
subst 59460 25844 3005 59461 59463
+ 1 28673
= 59456 59465
refl 59455
law 59467
subst 59466 1218 25859 42411 59468
subst 59457 59458 59420 59464 59469
* 542 8
+ 1377 1379
= 59471 59472
spec 42432 1 42433
spec 59473 127 59474
subst 59454 59455 59420 59470 59475
refl 59451
law 59477
subst 59453 59445 59420 59476 59478
+ 1 59448
= 59449 59480
= 59447 1
+ 59 3704
+ 69 4503
= 59484 52126
refl 59483
law 59486
subst 59485 59 64 25095 59487
spec 54425 1 54426
spec 72 127 59489
subst 59482 59483 59419 59488 59490
refl 59446
law 59492
subst 59481 59444 59419 59491 59493
subst 59450 59451 59421 59479 59494
* 59416 1
+ 70 1379
= 59496 59497
* 150 1
+ 268 59
= 59499 59500
all 59501
spec 80 5 6058
spec 59502 394 59503
spec 59498 13707 59504
subst 59418 59446 59421 59495 59505
subst 59418 59421 59410 59443 59506
* 48375 128
* 59416 41465
= 59509 59496
refl 59508
law 59511
subst 59510 128 13707 41467 59512
* 1 41465
= 59412 59514
spec 48108 5 48109
refl 59411
law 59517
subst 59515 505 48375 59516 59518
subst 59414 59508 59415 59513 59519
subst 59414 59415 59410 59507 59520
subst 59413 59411 59410 59521 59518
+ 25859 3704
+ 64 59523
+ 3005 59524
+ 2763 4503
+ 24905 59526
+ 25562 59527
= 59528 1
+ 3005 59523
+ 64 59530
+ 25562 59526
+ 24905 59532
= 59533 55007
= 59532 1
+ 3005 3704
+ 25859 59536
+ 25562 4503
+ 2763 59538
= 59539 48912
+ 25562 1
+ 1 25562
= 59541 59542
spec 15 3005 6058
spec 59543 3704 59544
refl 59537
law 59546
subst 59540 59536 59408 59545 59547
+ 25562 48912
+ 2763 59541
= 59549 59550
+ 25660 8
+ 25660 1
+ 5 59553
= 59552 59554
all 59555
spec 34 3005 6058
spec 59556 25859 59557
spec 59551 3704 59558
subst 59535 59537 59409 59548 59559
refl 59531
law 59561
subst 59534 59530 59409 59560 59562
+ 25562 55007
+ 24905 59541
= 59564 59565
spec 59556 64 59557
spec 59566 59523 59567
subst 59529 59531 59410 59563 59568
+ 3704 34285
+ 3005 59570
+ 25562 59401
= 59572 59541
= 59401 1
+ 64 25859
+ 3704 59575
+ 24905 2763
+ 4503 59577
= 59578 1
+ 3704 25859
+ 64 59580
+ 4503 2763
+ 24905 59582
= 59583 55007
spec 52127 25859 52128
refl 59581
law 59586
subst 59584 59580 59523 59585 59587
spec 58906 25859 58907
subst 59579 59581 59524 59588 59589
= 59401 52125
= 59400 1
* 48375 1
* 59416 5
= 59594 1
+ 59 1218
+ 69 1377
= 59597 1
+ 64 1218
+ 24905 1377
= 59600 55007
refl 59599
law 59602
subst 59601 1218 25859 42411 59603
= 59597 50013
refl 59596
law 59606
subst 59605 59 64 25095 59607
subst 59598 59599 59575 59604 59608
spec 59498 1 59504
subst 59595 59596 59575 59609 59610
= 59400 64
refl 34285
law 59613
subst 59612 505 48375 59516 59614
subst 59592 59593 59575 59611 59615
refl 59570
law 59617
subst 59591 34285 59575 59616 59618
subst 59574 59576 59524 59590 59619
refl 59571
law 59621
subst 59573 59570 59524 59620 59622
+ 1 59401
= 59402 59624
+ 25844 59570
refl 59626
law 59627
subst 59625 25844 3005 59461 59628
subst 59407 59571 59525 59623 59629
subst 59407 59525 59410 59569 59630
subst 59407 59410 59411 59522 59631
subst 59404 128 17 59406 59632
subst 59394 505 142 59399 59633
mp 59390 59391 59634
intro 59635
mp 59387 6058 59636
intro 59637
gen 59638
mp 131 6058 59639
intro 59640
dne 59641
mp 59383 6058 59642
intro 59643
gen 59644
mp 146 6058 59645
intro 59646
dne 59647
intro 59648
intro 59649
gen 59650
gen 59651
gen 59652
gen 59653
mp 173 59379 59654
intro 59655
= 50953 148
imp 59657 89
all 59658
imp 59659 89
+ 51319 1
= 59661 50952
imp 59662 89
all 59663
imp 59664 89
+ 50952 8
= 59666 148
spec 59663 8 6058
+ 51319 18
= 59669 13707
= 59669 48572
= 59669 1
+ 5 48869
+ 1 59673
+ 505 128
+ 45815 41465
= 1 59676
= 59676 1
+ 48375 13707
+ 59416 41460
= 59680 1
+ 1 48869
+ 5 59682
spec 32 48869 54649
+ 394 13707
+ 5 59685
+ 542 41460
+ 17 59687
= 59688 25
= 59687 1
+ 1 50952
+ 5 51319
= 59692 8
spec 48108 127 48109
refl 59691
law 59695
subst 59693 50952 48869 59694 59696
+ 549 8
+ 5 12873
= 59698 59699
all 59700
spec 34 394 6058
spec 59701 1 59702
spec 14638 127 59703
subst 59690 59691 59682 59697 59704
refl 59686
law 59706
subst 59689 59685 59682 59705 59707
+ 59416 1
+ 17 1911
= 59709 59710
spec 54319 394 54320
spec 59711 13707 59712
subst 59681 59686 59683 59708 59713
subst 59681 59683 59674 59684 59714
+ 48375 128
+ 59416 41465
= 59717 59709
refl 59716
law 59719
subst 59718 128 13707 41467 59720
+ 1 41465
= 59676 59722
refl 59675
law 59724
subst 59723 505 48375 59516 59725
subst 59678 59716 59679 59721 59726
subst 59678 59679 59674 59715 59727
subst 59677 59675 59674 59728 59725
+ 48869 13
+ 48879 13433
= 59731 1
+ 1 48375
+ 127 59733
+ 5 59416
+ 142 59735
= 59736 1
+ 127 48375
+ 1 59738
+ 142 59416
+ 5 59740
= 59741 8
+ 142 25
= 59743 59332
spec 14570 5 14571
spec 59744 394 59745
refl 59739
law 59747
subst 59742 59738 59673 59746 59748
spec 48918 48375 54788
subst 59737 59739 59674 59749 59750
+ 394 13
+ 127 59752
+ 542 13433
+ 142 59754
= 59755 143
= 59754 1
+ 1 505
+ 5 45815
= 59759 8
refl 59758
law 59761
subst 59760 505 48375 59516 59762
spec 14638 5 59703
subst 59757 59758 59733 59763 59764
refl 59753
law 59766
subst 59756 59752 59733 59765 59767
+ 48879 1
+ 142 1911
= 59769 59770
spec 14591 394 14592
spec 59771 13 59772
subst 59732 59753 59734 59768 59773
subst 59732 59734 59674 59751 59774
+ 48869 8
+ 48879 18
= 59777 59769
refl 59776
law 59779
subst 59778 8 13 13480 59780
+ 1 18
= 59669 59782
refl 59666
law 59784
subst 59783 50952 48869 59694 59785
subst 59672 59776 59730 59781 59786
subst 59672 59730 59674 59775 59787
subst 59672 59674 59675 59729 59788
subst 59671 128 17 59406 59789
subst 59670 505 142 59399 59790
mp 59667 59668 59791
intro 59792
mp 59665 6058 59793
intro 59794
gen 59795
mp 131 6058 59796
intro 59797
dne 59798
mp 59660 6058 59799
intro 59800
gen 59801
mp 146 6058 59802
intro 59803
dne 59804
intro 59805
intro 59806
gen 59807
gen 59808
gen 59809
gen 59810
mp 160 59656 59811
intro 59812
= 48916 17
spec 27863 8 6058
+ 394 18
= 59816 1
= 59816 13
= 1 48563
subst 59819 41465 127 6058 52438
subst 3536 127 41465 59820 23797
+ 1 41460
+ 48563 5
= 1 59823
= 59823 1
+ 41486 5
= 59826 1
+ 5 14647
spec 32 142 54649
+ 17 505
= 59830 25
spec 14580 1 14581
refl 48917
law 59833
subst 59831 143 14647 59832 59834
+ 17 1735
= 48479 59836
spec 54319 142 54320
spec 59837 1 59838
subst 59827 48917 59828 59835 59839
subst 59827 59828 59822 59829 59840
= 59823 13
spec 14580 5 14581
refl 48934
law 59844
subst 59842 41465 41460 59843 59845
subst 59825 59353 59822 59841 59846
subst 59824 48934 59822 59847 59845
+ 142 13
+ 394 13433
= 59850 1
+ 5 48563
= 59852 8
refl 59722
law 59854
subst 59853 41465 41460 59843 59855
spec 14639 1 14640
spec 14569 5 59857
subst 59851 59722 59822 59856 59858
= 59816 1735
refl 48916
law 59861
subst 59860 8 13 13480 59862
subst 59817 59849 59822 59859 59863
subst 59817 59822 48934 59848 59864
subst 59818 41465 127 59821 59865
subst 59817 128 17 59406 59866
mp 59814 59815 59867
intro 59868
mp 27865 6058 59869
intro 59870
gen 59871
mp 131 6058 59872
intro 59873
dne 59874
mp 42711 6058 59875
intro 59876
gen 59877
mp 131 6058 59878
intro 59879
dne 59880
intro 59881
intro 59882
gen 59883
gen 59884
gen 59885
mp 141 59813 59886
intro 59887
= 13507 1
spec 121 0 6058
= 13509 1
subst 59891 5 1 6058 13513
mp 59889 59890 59892
intro 59893
intro 59894
gen 59895
gen 59896
mp 126 59888 59897
intro 59898
= 13921 208
spec 115 51 6058
subst 1456 208 246 13940 46634
subst 13925 246 208 59902 13923
mp 59900 59901 59903
intro 59904
gen 59905
mp 118 59899 59906
intro 59907
spec 110 1 6058
mp 3 59909 49369
intro 59910
gen 59911
mp 113 59908 59912
intro 59913
= 13926 1
spec 105 0 6058
mp 59915 59916 13930
intro 59917
gen 59918
mp 108 59914 59919
intro 59920
* 1 0
= 59922 0
spec 100 0 6058
mul0 1
law 59925
mp 59923 59924 59926
intro 59927
gen 59928
mp 103 59921 59929
intro 59930
spec 95 1 6058
mp 56 59932 24795
intro 59933
gen 59934
mp 98 59931 59935
intro 59936
spec 90 51 6058
mp 53 59938 35153
intro 59939
gen 59940
mp 93 59937 59941
intro 59942
* 69 208
* 17 236
= 59944 59945
imp 84 59946
all 59947
* 59 0
* 5 59922
= 59949 59950
ind 84
* 69 0
= 59953 1
= 47253 70
= 1 24843
refl 59922
law 59957
subst 59956 59922 0 59926 59958
refl 24843
law 59960
subst 59955 0 59922 59959 59961
= 1 47253
subst 59963 24843 0 24845 59961
subst 14159 24843 59950 59962 59964
mul0 59
law 59966
subst 59954 0 59950 59965 59967
mp 59951 59952 59968
* 378 6
= 59970 1
+ 82 69
* 378 5
+ 59973 378
= 59974 1
+ 83 69
+ 57270 378
= 59977 1
+ 59 5
* 17 59979
+ 69 17
* 127 59981
= 59982 268
= 1 58788
mulS 5 1
law 59985
refl 236
law 59987
subst 59984 236 59979 59986 59988
refl 59980
law 59990
subst 59983 59979 236 59989 59991
= 1 59982
* 127 1118
+ 57270 268
= 59994 59995
spec 55174 59 55175
spec 59996 5 59997
subst 59993 59980 59976 59998 59991
subst 59978 59980 59945 59992 59999
= 59974 56484
refl 59972
law 60002
subst 60001 82 83 6058 60003
subst 59975 59976 59945 60000 60004
mulS 69 1
law 60006
subst 59971 59972 59945 60005 60007
intro 60008
gen 60009
mp 59948 59969 60010
gen 60011
gen 60012
mp 87 59943 60013
intro 60014
* 1249 5
= 60016 1
* 1 18
* 5 1249
= 60019 1
+ 25092 64
+ 3704 24905
= 60022 1
+ 70 64
+ 163 24905
= 60025 1038
spec 66 1 6058
spec 65 5 60027
refl 60024
law 60029
subst 60026 64 59 60028 60030
= 60022 58860
spec 65 17 60027
refl 60021
law 60034
subst 60032 25092 70 60033 60035
subst 60023 60024 77 60031 60036
* 5 128
+ 3704 59
= 60038 60039
spec 73 17 35160
spec 60040 5 60041
subst 60020 60021 77 60037 60042
* 1249 1
* 1 1249
= 60044 60045
spec 66 18 6058
spec 60046 1 60047
subst 60017 60018 77 60043 60048
gen 60049
gen 60050
gen 60051
mp 81 60015 60052
intro 60053
* 17 13904
+ 69 235
= 60055 60056
imp 72 60057
all 60058
* 5 13926
+ 59 24843
= 60060 60061
ind 72
* 17 13507
= 60064 1
+ 59 0
+ 69 0
= 60067 1118
refl 60066
law 60069
subst 60068 0 24843 59964 60070
= 1 60067
add0 59
law 60073
subst 60072 60066 59 60074 60070
subst 24842 60066 60061 60071 60075
= 60064 70
refl 60060
law 60078
subst 60077 13926 1 13930 60079
subst 60065 59 60061 60076 60080
mp 60062 60063 60081
* 127 13905
= 60083 1
* 17 9
* 127 13303
= 60086 1
+ 68 17
* 127 18
+ 60089 127
= 60090 1
+ 71 17
+ 378 163
+ 60093 127
= 60094 1
+ 70 17
+ 69 60096
+ 163 127
+ 378 60098
= 60099 1025
mulS 17 1
law 60101
subst 58713 235 60096 60102 58715
refl 60097
law 60104
subst 60100 60096 235 60103 60105
+ 60093 1
+ 378 1038
= 60107 60108
+ 46518 1
+ 993 8
= 60110 60111
all 60112
spec 23 69 6058
spec 60113 70 60114
spec 60109 17 60115
subst 60095 60097 60056 60106 60116
= 60090 13707
refl 60088
law 60119
subst 60118 68 71 6058 60120
subst 60091 60092 60056 60117 60121
mulS 17 8
law 60123
subst 60087 60088 60056 60122 60124
= 60083 268
refl 60055
law 60127
subst 60126 13904 9 58997 60128
subst 60084 60085 60056 60125 60129
intro 60130
gen 60131
mp 60059 60082 60132
gen 60133
gen 60134
mp 75 60054 60135
intro 60136
= 236 58030
imp 65 60138
all 60139
= 59922 48
ind 65
= 24843 1
subst 46901 48 0 46900 46903
subst 60143 0 48 60144 59926
mp 60141 60142 60145
= 58788 1
= 59981 1
+ 64 5
* 6 17
= 1 60150
spec 62 1 6058
spec 61 5 60152
refl 58030
law 60154
subst 60151 58030 60149 60153 60155
= 59981 42
refl 59979
law 60158
subst 60157 59 64 6058 60159
subst 60148 60149 58030 60156 60160
subst 60147 59979 58030 60161 59986
intro 60162
gen 60163
mp 60140 60146 60164
gen 60165
mp 67 60137 60166
intro 60167
* 6 208
+ 236 208
= 60169 60170
imp 61 60171
all 60172
+ 59922 0
= 58148 60174
ind 61
= 58152 1
= 1 47250
add0 59922
law 60179
refl 60174
law 60181
subst 60178 60174 59922 60180 60182
subst 14159 59922 60174 60183 59959
subst 60177 0 60174 60184 58156
mp 60175 60176 60185
* 183 6
= 60187 1
+ 50237 183
= 60189 1
+ 60 6
+ 69 5
+ 60192 183
= 60193 1
+ 60 5
s 60195
+ 60192 17
s 60197
= 60198 1
+ 59979 1
s 60200
+ 59981 5
s 60202
= 60203 1
+ 59979 208
+ 59981 6
= 60206 46613
refl 60205
law 60208
subst 60207 59979 236 59989 60209
= 1 60206
addS 59979 1
law 60212
subst 60211 60205 60201 60213 60209
subst 60204 60205 60170 60210 60214
= 60198 208
+ 60192 1
+ 1118 5
= 60217 60218
+ 475 1
+ 1025 5
= 60220 60221
all 60222
spec 29 59 6058
spec 60223 1 60224
spec 60219 5 60225
refl 60196
law 60227
subst 60216 60195 60200 60226 60228
subst 60199 60201 60170 60215 60229
addS 60 5
law 60231
subst 60194 60196 60170 60230 60232
= 60189 59201
subst 60234 58 60 6058 58265
subst 60190 60191 60170 60233 60235
mulS 6 1
law 60237
subst 60188 58263 60170 60236 60238
intro 60239
gen 60240
mp 60173 60186 60241
gen 60242
mp 63 60168 60243
intro 60244
* 51 208
= 60246 208
imp 56 60247
all 60248
* 51 0
= 60250 0
ind 56
mul0 51
law 60253
mp 60251 60252 60254
* 51 6
= 60256 1
+ 55 51
+ 1765 51
= 60259 1
+ 55 0
s 60261
+ 1765 0
s 60263
= 60264 1
subst 28144 55 1 6058 28146
= 60264 208
add0 55
law 60268
refl 60262
law 60270
subst 60267 60261 55 60269 60271
subst 60265 28135 208 60266 60272
addS 55 0
law 60274
subst 60260 60262 208 60273 60275
mulS 51 1
law 60277
subst 60257 60258 208 60276 60278
intro 60279
gen 60280
mp 60249 60255 60281
mp 57 60245 60282
intro 60283
= 35149 1
+ 59922 1
+ 24843 5
= 60287 1
= 60287 13
refl 60286
law 60290
subst 60289 59922 0 59926 60291
subst 60288 2 1 49369 60292
mulS 1 0
law 60294
subst 60285 60286 1 60293 60295
gen 60296
mp 54 60284 60297
intro 60298
* 0 208
= 60300 0
imp 49 60301
all 60302
= 4245 0
ind 49
mp 60304 60305 28419
* 0 6
= 60307 1
+ 48 0
+ 1328 0
= 60310 1
add0 48
law 60312
subst 60311 48 0 6058 60313
mulS 0 1
law 60315
subst 60308 60309 0 60314 60316
intro 60317
gen 60318
mp 60303 60306 60319
mp 50 60299 60320
intro 60321
= 128 25
imp 60323 17396
= 143 8
imp 60325 32710
all 60326
spec 40 17 6058
spec 60327 5 60328
spec 60324 1 60329
= 1276 1
spec 14 5 13922
subst 60331 13 8 60332 6058
subst 48652 42 8 60333 48039
mp 36 60330 60334
intro 60335
gen 60336
gen 60337
gen 60338
mp 47 60322 60339
intro 60340
+ 17 208
= 60342 13904
imp 60343 37
imp 38 60344
all 60345
= 13507 13926
imp 60347 119
ind 38
subst 59891 13926 1 13930 6058
subst 1010 13507 1 60350 48755
intro 60351
mp 60348 60349 60352
= 59229 9
inj 25 8
law 60355
+ 127 6
= 60357 1
subst 60358 13904 9 58997 6058
= 1 60357
addS 17 1
law 60361
refl 60342
law 60363
subst 60360 60342 59229 60362 60364
subst 59231 60342 9 60359 60365
mp 60354 60356 60366
mp 36 6058 60367
intro 60368
intro 60369
gen 60370
mp 60346 60353 60371
gen 60372
gen 60373
mp 41 60341 60374
intro 60375
+ 127 18
= 60377 1
+ 1249 5
= 60379 1
= 1266 55034
spec 54319 17 54320
spec 60381 1 60382
= 60379 13
refl 19
law 60385
subst 60384 18 13433 48444 60386
subst 60380 13455 31 60383 60387
= 1 60379
+ 1249 1
= 60390 55033
spec 48936 5 48937
spec 60391 1 60392
subst 60389 19 20 60393 60386
subst 60378 19 31 60388 60394
gen 60395
gen 60396
gen 60397
mp 35 60376 60398
intro 60399
+ 17 13
+ 150 17
= 1 60402
spec 48936 1 48937
spec 54318 5 60404
refl 26
law 60406
subst 60403 26 60401 60405 60407
= 60377 128
refl 20
law 60410
subst 60409 8 13 13480 60411
subst 60378 60401 26 60408 60412
subst 60380 20 26 60413 60393
gen 60414
gen 60415
gen 60416
mp 30 60400 60417
intro 60418
+ 18 208
+ 17 13904
= 60420 60421
imp 21 60422
all 60423
+ 8 0
+ 5 13926
= 60425 60426
ind 21
+ 18 0
= 60429 1
= 18 25
= 1 13507
refl 13926
law 60433
subst 60432 13926 1 13930 60434
subst 60431 1 13926 60435 13204
add0 8
law 60437
subst 60430 8 60426 60436 60438
mp 60427 60428 60439
+ 1249 6
= 60441 1
s 19
s 60379
= 60444 1
s 20
s 60377
= 60447 1
+ 17 9
+ 127 13303
= 60450 128
refl 60449
law 60452
subst 60451 9 13904 58998 60453
= 1 60450
addS 17 8
law 60456
subst 60455 60449 60446 60457 60453
subst 60448 60449 60421 60454 60458
= 60444 208
refl 60443
law 60461
subst 60460 19 20 6058 60462
subst 60445 60446 60421 60459 60463
addS 18 1
law 60465
subst 60442 60443 60421 60464 60466
intro 60467
gen 60468
mp 60424 60440 60469
gen 60470
gen 60471
mp 24 60419 60472
intro 60473
= 13904 56662
imp 14 60475
all 60476
= 13926 2
ind 14
= 1 13014
subst 60480 2 1 49369 13104
subst 59889 1 2 60481 13930
mp 60478 60479 60482
= 1 13298
spec 11 1 6058
spec 10 5 60485
subst 60484 56662 13462 60486 56672
subst 13304 8 13 6058 13427
subst 13431 13462 56662 60487 60488
subst 13906 9 56662 60489 58997
intro 60490
gen 60491
mp 60477 60483 60492
gen 60493
mp 16 60474 60494
intro 60495
+ 6 208
s 13904
= 60497 60498
imp 10 60499
all 60500
+ 208 0
= 60502 13927
ind 10
+ 6 0
= 60505 1
subst 59156 1 13926 60435 46634
add0 208
law 60508
subst 60506 208 13927 60507 60509
mp 60503 60504 60510
+ 183 6
= 60512 1
s 7
s 13301
= 60515 1
s 9
s 13303
= 60518 208
refl 60517
law 60520
subst 60519 9 13904 58998 60521
= 60515 208
refl 60514
law 60524
subst 60523 7 9 6058 60525
subst 60516 60517 60498 60522 60526
addS 6 1
law 60528
subst 60513 60514 60498 60527 60529
intro 60530
gen 60531
mp 60501 60511 60532
gen 60533
mp 12 60496 60534
intro 60535
+ 0 208
= 60537 208
imp 3 60538
all 60539
= 13016 0
ind 3
mp 60541 60542 13018
+ 0 6
= 60544 1
s 2
s 13014
= 60547 208
refl 60546
law 60549
subst 60548 2 1 6058 60550
addS 0 1
law 60552
subst 60545 60546 208 60551 60553
intro 60554
gen 60555
mp 60540 60543 60556
mp 4 60536 60557"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((((((n2 * n2) * n1) = n0) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((n3 * n3) * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n4) + n14) = (Nat.succ ((Nat.succ n1) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n1) * n3))) + n4)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n14) + n17) = n1) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ n14) * n3))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n3))) + n16)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((((((∀ n18 : Nat, (((n0 + n18) = n17) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = n17) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((n18 * n19) = n17) → False)) → False) → (((n18 = (Nat.succ 0)) → False) → (n18 = n17)))) → False)) → False) → False)) → False) → (((∀ n18 : Nat, (((n17 * n18) = (Nat.succ n14)) → False)) → False) → False)) → False) → False)) → False) → (n16 = (Nat.succ n15))) → (((((∀ n17 : Nat, (((((((∀ n18 : Nat, (((n0 + n18) = n17) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = n17) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((n18 * n19) = n17) → False)) → False) → (((n18 = (Nat.succ 0)) → False) → (n18 = n17)))) → False)) → False) → False)) → False) → (((∀ n18 : Nat, (((n17 * n18) = (Nat.succ n14)) → False)) → False) → False)) → False) → False)) → False) → False) → (n16 = n15)) → False)) → False))))))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n1) * n6))) + n7)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((n14 + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n6))) → False)) → False) → (((∀ n16 : Nat, ((n5 = ((n16 * (Nat.succ ((Nat.succ n14) * n6))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n17))) + n15)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ n1)) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → (((((((∀ n21 : Nat, (((n0 + n21) = n18) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = n18) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((n21 * n22) = n18) → False)) → False) → (((n21 = (Nat.succ 0)) → False) → (n21 = n18)))) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((((((n18 = 0) → (n21 = 0)) → ((((∀ n22 : Nat, ((((Nat.succ 0) + n22) = n18) → False)) → False) → ((∀ n22 : Nat, (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = n18) → False)) → False) → ((((n18 * n21) + n22) = n14) → False)) → False) → False)) → False)) → False)) → False) → ((n20 = (n19 + n21)) → False)) → False) → False)) → False)) → (((((((∀ n21 : Nat, (((n0 + n21) = n18) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = n18) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((n21 * n22) = n18) → False)) → False) → (((n21 = (Nat.succ 0)) → False) → (n21 = n18)))) → False)) → False) → False)) → False) → False) → (n20 = n19)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n14 : Nat, ((n8 = ((n14 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n14 : Nat, ((n8 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n13)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ n1)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n14) * n9))) → False)) → False) → (((∀ n19 : Nat, ((n8 = ((n19 * (Nat.succ ((Nat.succ n14) * n9))) + n15)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n19 : Nat, ((n10 = ((n19 * (Nat.succ ((Nat.succ n14) * n11))) + n16)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n9))) → False)) → False) → (((∀ n19 : Nat, ((n8 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n9))) + n17)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) → False)) → False) → (((∀ n19 : Nat, ((n10 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + n18)) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, (((n0 + n19) = n14) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = n14) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((n19 * n20) = n14) → False)) → False) → (((n19 = (Nat.succ 0)) → False) → (n19 = n14)))) → False)) → False) → False)) → False) → (((n17 = (n14 * n15)) → ((n18 = (n15 + (n14 * n16))) → False)) → False)) → (((((((∀ n19 : Nat, (((n0 + n19) = n14) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = n14) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((n19 * n20) = n14) → False)) → False) → (((n19 = (Nat.succ 0)) → False) → (n19 = n14)))) → False)) → False) → False)) → False) → False) → (((n17 = n15) → ((n18 = n16) → False)) → False)) → False)) → False))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n14 : Nat, ((((n4 * n12) + n14) = (n1 * n13)) → False)) → False)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n1) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n3))) → False)) → False) → (((∀ n28 : Nat, ((n2 = ((n28 * (Nat.succ ((Nat.succ n26) * n3))) + n27)) → False)) → False) → False)) → False) → ((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = n27) → False)) → False) → ((∀ n28 : Nat, (((∀ n29 : Nat, (((n28 * n29) = n27) → False)) → False) → (((n28 = (Nat.succ 0)) → False) → (n28 = n27)))) → False)) → False) → (((∀ n28 : Nat, ((((Nat.succ n27) + n28) = n0) → False)) → False) → False)) → False))))) → ((((∀ n26 : Nat, (((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = n26) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((n27 * n28) = n26) → False)) → False) → (((n27 = (Nat.succ 0)) → False) → (n27 = n26)))) → False)) → False) → (((∀ n27 : Nat, ((((Nat.succ n26) + n27) = n0) → False)) → False) → ((∀ n27 : Nat, (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = n1) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n26) + n28) = (Nat.succ ((Nat.succ n27) * n3))) → False)) → False) → (((∀ n28 : Nat, ((n2 = ((n28 * (Nat.succ ((Nat.succ n27) * n3))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n26) + n29) = n1) → False)) → False) → (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n1) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n26) * n3))) → False)) → False) → (((∀ n29 : Nat, ((n2 = ((n29 * (Nat.succ ((Nat.succ n26) * n3))) + n28)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n3))) → False)) → False) → (((∀ n29 : Nat, ((n2 = ((n29 * (Nat.succ ((Nat.succ n27) * n3))) + n28)) → False)) → False) → False)) → False) → (n26 = n27)))))))) → False)) → False) → False)) → False) → (((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n1) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ (n29 * (Nat.succ (Nat.succ 0)))) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + (n29 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n4) + n28) = (Nat.succ ((Nat.succ n1) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n1) * n27))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = (Nat.succ n1)) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ (n29 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + (n29 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n5) + n28) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n27))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, ((((n6 * n6) + n26) = n5) → False)) → False) → (((∀ n26 : Nat, ((((Nat.succ n5) + n26) = ((Nat.succ n6) * (Nat.succ n6))) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ 0) + n26) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n26 : Nat, ((n7 = ((n26 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n9) + n26) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n26 : Nat, ((n7 = ((n26 * (Nat.succ ((Nat.succ n5) * n8))) + n9)) → False)) → False) → False)) → False) → ((∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n26) + n29) = n5) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n8))) → False)) → False) → (((∀ n29 : Nat, ((n7 = ((n29 * (Nat.succ ((Nat.succ n26) * n8))) + n27)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n8))) → False)) → False) → (((∀ n29 : Nat, ((n7 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n8))) + n28)) → False)) → False) → False)) → False) → ((((((((Nat.succ n26) = 0) → False) → ((∀ n29 : Nat, (((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = n29) → False)) → False) → ((∀ n30 : Nat, (((∀ n31 : Nat, (((n30 * n31) = n29) → False)) → False) → (((n30 = (Nat.succ 0)) → False) → (n30 = n29)))) → False)) → False) → (((∀ n30 : Nat, (((n29 * n30) = (Nat.succ n26)) → False)) → False) → ((∀ n30 : Nat, ((((Nat.succ n29) + n30) = n0) → False)) → False)))) → False)) → False) → (n28 = (Nat.succ n27))) → ((((((((Nat.succ n26) = 0) → False) → ((∀ n29 : Nat, (((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = n29) → False)) → False) → ((∀ n30 : Nat, (((∀ n31 : Nat, (((n30 * n31) = n29) → False)) → False) → (((n30 = (Nat.succ 0)) → False) → (n30 = n29)))) → False)) → False) → (((∀ n30 : Nat, (((n29 * n30) = (Nat.succ n26)) → False)) → False) → ((∀ n30 : Nat, ((((Nat.succ n29) + n30) = n0) → False)) → False)))) → False)) → False) → False) → (n28 = n27)) → False)) → False))))))) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ 0) + n26) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n26 : Nat, ((n14 = ((n26 * (Nat.succ ((Nat.succ 0) * n15))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n16) + n26) = (Nat.succ ((Nat.succ n5) * n15))) → False)) → False) → (((∀ n26 : Nat, ((n14 = ((n26 * (Nat.succ ((Nat.succ n5) * n15))) + n16)) → False)) → False) → False)) → False) → ((∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n26) + n29) = n5) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n15))) → False)) → False) → (((∀ n29 : Nat, ((n14 = ((n29 * (Nat.succ ((Nat.succ n26) * n15))) + n27)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n15))) → False)) → False) → (((∀ n29 : Nat, ((n14 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n15))) + n28)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((((((∀ n30 : Nat, (((n0 + n30) = n29) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = n29) → False)) → False) → ((∀ n30 : Nat, (((∀ n31 : Nat, (((n30 * n31) = n29) → False)) → False) → (((n30 = (Nat.succ 0)) → False) → (n30 = n29)))) → False)) → False) → False)) → False) → (((∀ n30 : Nat, (((n29 * n30) = (Nat.succ n26)) → False)) → False) → False)) → False) → False)) → False) → (n28 = (Nat.succ n27))) → (((((∀ n29 : Nat, (((((((∀ n30 : Nat, (((n0 + n30) = n29) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = n29) → False)) → False) → ((∀ n30 : Nat, (((∀ n31 : Nat, (((n30 * n31) = n29) → False)) → False) → (((n30 = (Nat.succ 0)) → False) → (n30 = n29)))) → False)) → False) → False)) → False) → (((∀ n30 : Nat, (((n29 * n30) = (Nat.succ n26)) → False)) → False) → False)) → False) → False)) → False) → False) → (n28 = n27)) → False)) → False))))))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n9) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n11))) → False)) → False) → (((∀ n28 : Nat, ((n10 = ((n28 * (Nat.succ ((Nat.succ n26) * n11))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ 0) + n28) = n27) → False)) → False) → (((((∀ n28 : Nat, (((n27 + n28) = n5) → False)) → False) → (((((n27 = 0) → False) → ((∀ n28 : Nat, (((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = n28) → False)) → False) → ((∀ n29 : Nat, (((∀ n30 : Nat, (((n29 * n30) = n28) → False)) → False) → (((n29 = (Nat.succ 0)) → False) → (n29 = n28)))) → False)) → False) → (((∀ n29 : Nat, (((n28 * n29) = n27) → False)) → False) → ((∀ n29 : Nat, ((((Nat.succ n28) + n29) = n0) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ 0) + n27) = n26) → False)) → False) → (((∀ n27 : Nat, (((n26 + n27) = n5) → False)) → False) → (((((n26 = 0) → False) → ((∀ n27 : Nat, (((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = n27) → False)) → False) → ((∀ n28 : Nat, (((∀ n29 : Nat, (((n28 * n29) = n27) → False)) → False) → (((n28 = (Nat.succ 0)) → False) → (n28 = n27)))) → False)) → False) → (((∀ n28 : Nat, (((n27 * n28) = n26) → False)) → False) → ((∀ n28 : Nat, ((((Nat.succ n27) + n28) = n0) → False)) → False)))) → False)) → False) → ((∀ n27 : Nat, (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = n9) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n26) + n28) = (Nat.succ ((Nat.succ n27) * n11))) → False)) → False) → (((∀ n28 : Nat, ((n10 = ((n28 * (Nat.succ ((Nat.succ n27) * n11))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n26) + n29) = n9) → False)) → False) → (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n9) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n26) * n11))) → False)) → False) → (((∀ n29 : Nat, ((n10 = ((n29 * (Nat.succ ((Nat.succ n26) * n11))) + n28)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n11))) → False)) → False) → (((∀ n29 : Nat, ((n10 = ((n29 * (Nat.succ ((Nat.succ n27) * n11))) + n28)) → False)) → False) → False)) → False) → (n26 = n27)))))))) → False)) → False) → False)) → False) → ((∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n26) + n29) = n9) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n11))) → False)) → False) → (((∀ n29 : Nat, ((n10 = ((n29 * (Nat.succ ((Nat.succ n26) * n11))) + n27)) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n26) * n13))) → False)) → False) → (((∀ n29 : Nat, ((n12 = ((n29 * (Nat.succ ((Nat.succ n26) * n13))) + n28)) → False)) → False) → False)) → False) → ((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, (((∀ n35 : Nat, (((((∀ n36 : Nat, ((((Nat.succ 0) + n36) = n29) → False)) → False) → (((((((Nat.succ n30) * (Nat.succ n30)) * n29) = n27) → ((((∀ n36 : Nat, (((∀ n37 : Nat, ((((n36 * n36) * n37) = n29) → False)) → False) → (n36 = (Nat.succ 0)))) → (((((((((∀ n36 : Nat, ((((Nat.succ 0) + n36) = (Nat.succ ((Nat.succ 0) * n32))) → False)) → False) → (((∀ n36 : Nat, ((n31 = ((n36 * (Nat.succ ((Nat.succ 0) * n32))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n36 : Nat, ((((Nat.succ n35) + n36) = (Nat.succ ((Nat.succ n1) * n32))) → False)) → False) → (((∀ n36 : Nat, ((n31 = ((n36 * (Nat.succ ((Nat.succ n1) * n32))) + n35)) → False)) → False) → False)) → False) → ((∀ n36 : Nat, (∀ n37 : Nat, (∀ n38 : Nat, (∀ n39 : Nat, (∀ n40 : Nat, (((∀ n41 : Nat, ((((Nat.succ n36) + n41) = n1) → False)) → False) → (((((∀ n41 : Nat, ((((Nat.succ n37) + n41) = (Nat.succ ((Nat.succ n36) * n3))) → False)) → False) → (((∀ n41 : Nat, ((n2 = ((n41 * (Nat.succ ((Nat.succ n36) * n3))) + n37)) → False)) → False) → False)) → False) → (((((∀ n41 : Nat, ((((Nat.succ n38) + n41) = (Nat.succ ((Nat.succ n36) * n34))) → False)) → False) → (((∀ n41 : Nat, ((n33 = ((n41 * (Nat.succ ((Nat.succ n36) * n34))) + n38)) → False)) → False) → False)) → False) → (((((∀ n41 : Nat, ((((Nat.succ n39) + n41) = (Nat.succ ((Nat.succ n36) * n32))) → False)) → False) → (((∀ n41 : Nat, ((n31 = ((n41 * (Nat.succ ((Nat.succ n36) * n32))) + n39)) → False)) → False) → False)) → False) → (((((∀ n41 : Nat, ((((Nat.succ n40) + n41) = (Nat.succ ((Nat.succ (Nat.succ n36)) * n32))) → False)) → False) → (((∀ n41 : Nat, ((n31 = ((n41 * (Nat.succ ((Nat.succ (Nat.succ n36)) * n32))) + n40)) → False)) → False) → False)) → False) → ((((∀ n41 : Nat, ((((Nat.succ n38) + n41) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((((n38 = (Nat.succ 0)) → ((∀ n41 : Nat, (((n37 * n41) = n29) → False)) → False)) → ((((∀ n41 : Nat, (((n37 * n41) = n29) → False)) → False) → (n38 = (Nat.succ 0))) → False)) → False) → ((n40 = ((n39 * (Nat.succ (Nat.succ 0))) + n38)) → False)) → False) → False)) → False))))))))))) → False)) → False) → False)) → False) → ((n28 = ((n35 * n6) + n30)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n26 : Nat, ((((Nat.succ n19) + n26) = (Nat.succ ((Nat.succ n5) * n18))) → False)) → False) → (((∀ n26 : Nat, ((n17 = ((n26 * (Nat.succ ((Nat.succ n5) * n18))) + n19)) → False)) → False) → False)) → False) → ((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, (((n26 + n28) = n5) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n18))) → False)) → False) → (((∀ n28 : Nat, ((n17 = ((n28 * (Nat.succ ((Nat.succ n26) * n18))) + n27)) → False)) → False) → False)) → False) → ((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ 0) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n29))) + n27)) → False)) → False) → False)) → False) → ((∀ n30 : Nat, (∀ n31 : Nat, (∀ n32 : Nat, (((∀ n33 : Nat, ((((Nat.succ n30) + n33) = (Nat.succ n5)) → False)) → False) → (((((∀ n33 : Nat, ((((Nat.succ n31) + n33) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n33 : Nat, ((n28 = ((n33 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → (((((∀ n33 : Nat, ((((Nat.succ n32) + n33) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n33 : Nat, ((n28 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + n32)) → False)) → False) → False)) → False) → (((((((∀ n33 : Nat, (((n0 + n33) = n30) → False)) → False) → (((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = n30) → False)) → False) → ((∀ n33 : Nat, (((∀ n34 : Nat, (((n33 * n34) = n30) → False)) → False) → (((n33 = (Nat.succ 0)) → False) → (n33 = n30)))) → False)) → False) → False)) → False) → ((∀ n33 : Nat, (((((((n30 = 0) → (n33 = 0)) → ((((∀ n34 : Nat, ((((Nat.succ 0) + n34) = n30) → False)) → False) → ((∀ n34 : Nat, (((((∀ n35 : Nat, ((((Nat.succ n34) + n35) = n30) → False)) → False) → ((((n30 * n33) + n34) = n26) → False)) → False) → False)) → False)) → False)) → False) → ((n32 = (n31 + n33)) → False)) → False) → False)) → False)) → (((((((∀ n33 : Nat, (((n0 + n33) = n30) → False)) → False) → (((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = n30) → False)) → False) → ((∀ n33 : Nat, (((∀ n34 : Nat, (((n33 * n34) = n30) → False)) → False) → (((n33 = (Nat.succ 0)) → False) → (n33 = n30)))) → False)) → False) → False)) → False) → False) → (n32 = n31)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n26 : Nat, ((n20 = ((n26 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ 0) + n26) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ 0) * n23))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n21))) → False)) → False) → (((∀ n26 : Nat, ((n20 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n21))) + n24)) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n23))) + n25)) → False)) → False) → False)) → False) → ((∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n26) + n31) = (Nat.succ n5)) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n27) + n31) = (Nat.succ ((Nat.succ n26) * n21))) → False)) → False) → (((∀ n31 : Nat, ((n20 = ((n31 * (Nat.succ ((Nat.succ n26) * n21))) + n27)) → False)) → False) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n28) + n31) = (Nat.succ ((Nat.succ n26) * n23))) → False)) → False) → (((∀ n31 : Nat, ((n22 = ((n31 * (Nat.succ ((Nat.succ n26) * n23))) + n28)) → False)) → False) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n29) + n31) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n21))) → False)) → False) → (((∀ n31 : Nat, ((n20 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n21))) + n29)) → False)) → False) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n23))) → False)) → False) → (((∀ n31 : Nat, ((n22 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n23))) + n30)) → False)) → False) → False)) → False) → (((((((∀ n31 : Nat, (((n0 + n31) = n26) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ (Nat.succ 0)) + n31) = n26) → False)) → False) → ((∀ n31 : Nat, (((∀ n32 : Nat, (((n31 * n32) = n26) → False)) → False) → (((n31 = (Nat.succ 0)) → False) → (n31 = n26)))) → False)) → False) → False)) → False) → (((n29 = (n26 * n27)) → ((n30 = (n27 + (n26 * n28))) → False)) → False)) → (((((((∀ n31 : Nat, (((n0 + n31) = n26) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ (Nat.succ 0)) + n31) = n26) → False)) → False) → ((∀ n31 : Nat, (((∀ n32 : Nat, (((n31 * n32) = n26) → False)) → False) → (((n31 = (Nat.succ 0)) → False) → (n31 = n26)))) → False)) → False) → False)) → False) → False) → (((n29 = n27) → ((n30 = n28) → False)) → False)) → False)) → False))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n26 : Nat, (((n24 + n26) = (n25 + n25)) → False)) → False))))))))))))))))))))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∃ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((((n2 * n2) * n1) = n0) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((n3 * n3) * n4) = n1)) → (n3 = (Nat.succ 0))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n4) + n14) = (Nat.succ ((Nat.succ n1) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n1) * n3))) + n4)))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n14) + n17) = n1)) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ n14) * n3))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n3))) + n16)))) → (((∃ n17 : Nat, (((∃ n18 : Nat, ((n0 + n18) = n17)) ∧ ((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = n17)) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, ((n18 * n19) = n17)) → (((n18 = (Nat.succ 0)) → False) → (n18 = n17)))))) ∧ (∃ n18 : Nat, ((n17 * n18) = (Nat.succ n14))))) → (n16 = (Nat.succ n15))) ∧ (((∃ n17 : Nat, (((∃ n18 : Nat, ((n0 + n18) = n17)) ∧ ((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = n17)) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, ((n18 * n19) = n17)) → (((n18 = (Nat.succ 0)) → False) → (n18 = n17)))))) ∧ (∃ n18 : Nat, ((n17 * n18) = (Nat.succ n14))))) → False) → (n16 = n15))))))))))) → ((((∃ n14 : Nat, (((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n1) * n6))) + n7)))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, ((n14 + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n6)))) ∧ (∃ n16 : Nat, (n5 = ((n16 * (Nat.succ ((Nat.succ n14) * n6))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n17))) + n15)))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ n1))) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → ((((∃ n21 : Nat, ((n0 + n21) = n18)) ∧ ((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = n18)) ∧ (∀ n21 : Nat, ((∃ n22 : Nat, ((n21 * n22) = n18)) → (((n21 = (Nat.succ 0)) → False) → (n21 = n18)))))) → (∃ n21 : Nat, ((((n18 = 0) → (n21 = 0)) ∧ ((∃ n22 : Nat, (((Nat.succ 0) + n22) = n18)) → (∃ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n22) + n23) = n18)) ∧ (((n18 * n21) + n22) = n14))))) ∧ (n20 = (n19 + n21))))) ∧ ((((∃ n21 : Nat, ((n0 + n21) = n18)) ∧ ((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = n18)) ∧ (∀ n21 : Nat, ((∃ n22 : Nat, ((n21 * n22) = n18)) → (((n21 = (Nat.succ 0)) → False) → (n21 = n18)))))) → False) → (n20 = n19)))))))))))))))))) → ((((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n14 : Nat, (n8 = ((n14 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n14 : Nat, (n8 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n13)))) ∧ (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ n1))) → (((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n14) * n9)))) ∧ (∃ n19 : Nat, (n8 = ((n19 * (Nat.succ ((Nat.succ n14) * n9))) + n15)))) → (((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n19 : Nat, (n10 = ((n19 * (Nat.succ ((Nat.succ n14) * n11))) + n16)))) → (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n9)))) ∧ (∃ n19 : Nat, (n8 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n9))) + n17)))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11)))) ∧ (∃ n19 : Nat, (n10 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + n18)))) → ((((∃ n19 : Nat, ((n0 + n19) = n14)) ∧ ((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = n14)) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, ((n19 * n20) = n14)) → (((n19 = (Nat.succ 0)) → False) → (n19 = n14)))))) → ((n17 = (n14 * n15)) ∧ (n18 = (n15 + (n14 * n16))))) ∧ ((((∃ n19 : Nat, ((n0 + n19) = n14)) ∧ ((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = n14)) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, ((n19 * n20) = n14)) → (((n19 = (Nat.succ 0)) → False) → (n19 = n14)))))) → False) → ((n17 = n15) ∧ (n18 = n16)))))))))))))))))) → (∃ n14 : Nat, (((n4 * n12) + n14) = (n1 * n13)))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n1)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n3)))) ∧ (∃ n28 : Nat, (n2 = ((n28 * (Nat.succ ((Nat.succ n26) * n3))) + n27)))) → (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = n27)) ∧ (∀ n28 : Nat, ((∃ n29 : Nat, ((n28 * n29) = n27)) → (((n28 = (Nat.succ 0)) → False) → (n28 = n27))))) ∧ (∃ n28 : Nat, (((Nat.succ n27) + n28) = n0))))))) ∧ ((∀ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = n26)) ∧ (∀ n27 : Nat, ((∃ n28 : Nat, ((n27 * n28) = n26)) → (((n27 = (Nat.succ 0)) → False) → (n27 = n26))))) → ((∃ n27 : Nat, (((Nat.succ n26) + n27) = n0)) → (∃ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n27) + n28) = n1)) ∧ ((∃ n28 : Nat, (((Nat.succ n26) + n28) = (Nat.succ ((Nat.succ n27) * n3)))) ∧ (∃ n28 : Nat, (n2 = ((n28 * (Nat.succ ((Nat.succ n27) * n3))) + n26))))))))) ∧ (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n26) + n29) = n1)) → ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n1)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n26) * n3)))) ∧ (∃ n29 : Nat, (n2 = ((n29 * (Nat.succ ((Nat.succ n26) * n3))) + n28)))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n3)))) ∧ (∃ n29 : Nat, (n2 = ((n29 * (Nat.succ ((Nat.succ n27) * n3))) + n28)))) → (n26 = n27)))))))))) → ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n1)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ (n29 * (Nat.succ (Nat.succ 0)))) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + (n29 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n4) + n28) = (Nat.succ ((Nat.succ n1) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n1) * n27))) + n4)))))))) → ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = (Nat.succ n1))) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ (n29 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + (n29 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n5) + n28) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n27))) + n5)))))))) → (((∃ n26 : Nat, (((n6 * n6) + n26) = n5)) ∧ (∃ n26 : Nat, (((Nat.succ n5) + n26) = ((Nat.succ n6) * (Nat.succ n6))))) → ((((∃ n26 : Nat, (((Nat.succ 0) + n26) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n26 : Nat, (n7 = ((n26 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n26 : Nat, (((Nat.succ n9) + n26) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n26 : Nat, (n7 = ((n26 * (Nat.succ ((Nat.succ n5) * n8))) + n9)))) ∧ (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n26) + n29) = n5)) → (((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n8)))) ∧ (∃ n29 : Nat, (n7 = ((n29 * (Nat.succ ((Nat.succ n26) * n8))) + n27)))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n8)))) ∧ (∃ n29 : Nat, (n7 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n8))) + n28)))) → ((((((Nat.succ n26) = 0) → False) ∧ (∀ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = n29)) ∧ (∀ n30 : Nat, ((∃ n31 : Nat, ((n30 * n31) = n29)) → (((n30 = (Nat.succ 0)) → False) → (n30 = n29))))) → ((∃ n30 : Nat, ((n29 * n30) = (Nat.succ n26))) → (∃ n30 : Nat, (((Nat.succ n29) + n30) = n0)))))) → (n28 = (Nat.succ n27))) ∧ ((((((Nat.succ n26) = 0) → False) ∧ (∀ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = n29)) ∧ (∀ n30 : Nat, ((∃ n31 : Nat, ((n30 * n31) = n29)) → (((n30 = (Nat.succ 0)) → False) → (n30 = n29))))) → ((∃ n30 : Nat, ((n29 * n30) = (Nat.succ n26))) → (∃ n30 : Nat, (((Nat.succ n29) + n30) = n0)))))) → False) → (n28 = n27))))))))))) → ((((∃ n26 : Nat, (((Nat.succ 0) + n26) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n26 : Nat, (n14 = ((n26 * (Nat.succ ((Nat.succ 0) * n15))) + 0)))) ∧ (((∃ n26 : Nat, (((Nat.succ n16) + n26) = (Nat.succ ((Nat.succ n5) * n15)))) ∧ (∃ n26 : Nat, (n14 = ((n26 * (Nat.succ ((Nat.succ n5) * n15))) + n16)))) ∧ (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n26) + n29) = n5)) → (((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n15)))) ∧ (∃ n29 : Nat, (n14 = ((n29 * (Nat.succ ((Nat.succ n26) * n15))) + n27)))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n15)))) ∧ (∃ n29 : Nat, (n14 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n15))) + n28)))) → (((∃ n29 : Nat, (((∃ n30 : Nat, ((n0 + n30) = n29)) ∧ ((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = n29)) ∧ (∀ n30 : Nat, ((∃ n31 : Nat, ((n30 * n31) = n29)) → (((n30 = (Nat.succ 0)) → False) → (n30 = n29)))))) ∧ (∃ n30 : Nat, ((n29 * n30) = (Nat.succ n26))))) → (n28 = (Nat.succ n27))) ∧ (((∃ n29 : Nat, (((∃ n30 : Nat, ((n0 + n30) = n29)) ∧ ((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = n29)) ∧ (∀ n30 : Nat, ((∃ n31 : Nat, ((n30 * n31) = n29)) → (((n30 = (Nat.succ 0)) → False) → (n30 = n29)))))) ∧ (∃ n30 : Nat, ((n29 * n30) = (Nat.succ n26))))) → False) → (n28 = n27))))))))))) → (((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n9)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n11)))) ∧ (∃ n28 : Nat, (n10 = ((n28 * (Nat.succ ((Nat.succ n26) * n11))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ 0) + n28) = n27)) ∧ ((∃ n28 : Nat, ((n27 + n28) = n5)) ∧ (((n27 = 0) → False) ∧ (∀ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = n28)) ∧ (∀ n29 : Nat, ((∃ n30 : Nat, ((n29 * n30) = n28)) → (((n29 = (Nat.succ 0)) → False) → (n29 = n28))))) → ((∃ n29 : Nat, ((n28 * n29) = n27)) → (∃ n29 : Nat, (((Nat.succ n28) + n29) = n0)))))))))))) ∧ ((∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ 0) + n27) = n26)) → ((∃ n27 : Nat, ((n26 + n27) = n5)) → ((((n26 = 0) → False) ∧ (∀ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = n27)) ∧ (∀ n28 : Nat, ((∃ n29 : Nat, ((n28 * n29) = n27)) → (((n28 = (Nat.succ 0)) → False) → (n28 = n27))))) → ((∃ n28 : Nat, ((n27 * n28) = n26)) → (∃ n28 : Nat, (((Nat.succ n27) + n28) = n0)))))) → (∃ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n27) + n28) = n9)) ∧ ((∃ n28 : Nat, (((Nat.succ n26) + n28) = (Nat.succ ((Nat.succ n27) * n11)))) ∧ (∃ n28 : Nat, (n10 = ((n28 * (Nat.succ ((Nat.succ n27) * n11))) + n26)))))))))) ∧ (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n26) + n29) = n9)) → ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n9)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n26) * n11)))) ∧ (∃ n29 : Nat, (n10 = ((n29 * (Nat.succ ((Nat.succ n26) * n11))) + n28)))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n11)))) ∧ (∃ n29 : Nat, (n10 = ((n29 * (Nat.succ ((Nat.succ n27) * n11))) + n28)))) → (n26 = n27)))))))))) → ((∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n26) + n29) = n9)) → (((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ ((Nat.succ n26) * n11)))) ∧ (∃ n29 : Nat, (n10 = ((n29 * (Nat.succ ((Nat.succ n26) * n11))) + n27)))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n26) * n13)))) ∧ (∃ n29 : Nat, (n12 = ((n29 * (Nat.succ ((Nat.succ n26) * n13))) + n28)))) → (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, (∃ n35 : Nat, ((∃ n36 : Nat, (((Nat.succ 0) + n36) = n29)) ∧ (((((Nat.succ n30) * (Nat.succ n30)) * n29) = n27) ∧ ((∀ n36 : Nat, ((∃ n37 : Nat, (((n36 * n36) * n37) = n29)) → (n36 = (Nat.succ 0)))) ∧ ((((∃ n36 : Nat, (((Nat.succ 0) + n36) = (Nat.succ ((Nat.succ 0) * n32)))) ∧ (∃ n36 : Nat, (n31 = ((n36 * (Nat.succ ((Nat.succ 0) * n32))) + 0)))) ∧ (((∃ n36 : Nat, (((Nat.succ n35) + n36) = (Nat.succ ((Nat.succ n1) * n32)))) ∧ (∃ n36 : Nat, (n31 = ((n36 * (Nat.succ ((Nat.succ n1) * n32))) + n35)))) ∧ (∀ n36 : Nat, (∀ n37 : Nat, (∀ n38 : Nat, (∀ n39 : Nat, (∀ n40 : Nat, ((∃ n41 : Nat, (((Nat.succ n36) + n41) = n1)) → (((∃ n41 : Nat, (((Nat.succ n37) + n41) = (Nat.succ ((Nat.succ n36) * n3)))) ∧ (∃ n41 : Nat, (n2 = ((n41 * (Nat.succ ((Nat.succ n36) * n3))) + n37)))) → (((∃ n41 : Nat, (((Nat.succ n38) + n41) = (Nat.succ ((Nat.succ n36) * n34)))) ∧ (∃ n41 : Nat, (n33 = ((n41 * (Nat.succ ((Nat.succ n36) * n34))) + n38)))) → (((∃ n41 : Nat, (((Nat.succ n39) + n41) = (Nat.succ ((Nat.succ n36) * n32)))) ∧ (∃ n41 : Nat, (n31 = ((n41 * (Nat.succ ((Nat.succ n36) * n32))) + n39)))) → (((∃ n41 : Nat, (((Nat.succ n40) + n41) = (Nat.succ ((Nat.succ (Nat.succ n36)) * n32)))) ∧ (∃ n41 : Nat, (n31 = ((n41 * (Nat.succ ((Nat.succ (Nat.succ n36)) * n32))) + n40)))) → ((∃ n41 : Nat, (((Nat.succ n38) + n41) = (Nat.succ (Nat.succ 0)))) ∧ ((((n38 = (Nat.succ 0)) → (∃ n41 : Nat, ((n37 * n41) = n29))) ∧ ((∃ n41 : Nat, ((n37 * n41) = n29)) → (n38 = (Nat.succ 0)))) ∧ (n40 = ((n39 * (Nat.succ (Nat.succ 0))) + n38)))))))))))))))) ∧ (n28 = ((n35 * n6) + n30))))))))))))))))))) → ((((∃ n26 : Nat, (((Nat.succ n19) + n26) = (Nat.succ ((Nat.succ n5) * n18)))) ∧ (∃ n26 : Nat, (n17 = ((n26 * (Nat.succ ((Nat.succ n5) * n18))) + n19)))) ∧ (∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, ((n26 + n28) = n5)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n18)))) ∧ (∃ n28 : Nat, (n17 = ((n28 * (Nat.succ ((Nat.succ n26) * n18))) + n27)))) → (∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ 0) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + 0)))) ∧ (((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n29))) + n27)))) ∧ (∀ n30 : Nat, (∀ n31 : Nat, (∀ n32 : Nat, ((∃ n33 : Nat, (((Nat.succ n30) + n33) = (Nat.succ n5))) → (((∃ n33 : Nat, (((Nat.succ n31) + n33) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n33 : Nat, (n28 = ((n33 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → (((∃ n33 : Nat, (((Nat.succ n32) + n33) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n33 : Nat, (n28 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + n32)))) → ((((∃ n33 : Nat, ((n0 + n33) = n30)) ∧ ((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = n30)) ∧ (∀ n33 : Nat, ((∃ n34 : Nat, ((n33 * n34) = n30)) → (((n33 = (Nat.succ 0)) → False) → (n33 = n30)))))) → (∃ n33 : Nat, ((((n30 = 0) → (n33 = 0)) ∧ ((∃ n34 : Nat, (((Nat.succ 0) + n34) = n30)) → (∃ n34 : Nat, ((∃ n35 : Nat, (((Nat.succ n34) + n35) = n30)) ∧ (((n30 * n33) + n34) = n26))))) ∧ (n32 = (n31 + n33))))) ∧ ((((∃ n33 : Nat, ((n0 + n33) = n30)) ∧ ((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = n30)) ∧ (∀ n33 : Nat, ((∃ n34 : Nat, ((n33 * n34) = n30)) → (((n33 = (Nat.succ 0)) → False) → (n33 = n30)))))) → False) → (n32 = n31)))))))))))))))))) → ((((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n26 : Nat, (n20 = ((n26 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ (((∃ n26 : Nat, (((Nat.succ 0) + n26) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ 0) * n23))) + 0)))) ∧ (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n21)))) ∧ (∃ n26 : Nat, (n20 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n21))) + n24)))) ∧ (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n23))) + n25)))) ∧ (∀ n26 : Nat, (∀ n27 : Nat, (∀ n28 : Nat, (∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n26) + n31) = (Nat.succ n5))) → (((∃ n31 : Nat, (((Nat.succ n27) + n31) = (Nat.succ ((Nat.succ n26) * n21)))) ∧ (∃ n31 : Nat, (n20 = ((n31 * (Nat.succ ((Nat.succ n26) * n21))) + n27)))) → (((∃ n31 : Nat, (((Nat.succ n28) + n31) = (Nat.succ ((Nat.succ n26) * n23)))) ∧ (∃ n31 : Nat, (n22 = ((n31 * (Nat.succ ((Nat.succ n26) * n23))) + n28)))) → (((∃ n31 : Nat, (((Nat.succ n29) + n31) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n21)))) ∧ (∃ n31 : Nat, (n20 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n21))) + n29)))) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n23)))) ∧ (∃ n31 : Nat, (n22 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n23))) + n30)))) → ((((∃ n31 : Nat, ((n0 + n31) = n26)) ∧ ((∃ n31 : Nat, (((Nat.succ (Nat.succ 0)) + n31) = n26)) ∧ (∀ n31 : Nat, ((∃ n32 : Nat, ((n31 * n32) = n26)) → (((n31 = (Nat.succ 0)) → False) → (n31 = n26)))))) → ((n29 = (n26 * n27)) ∧ (n30 = (n27 + (n26 * n28))))) ∧ ((((∃ n31 : Nat, ((n0 + n31) = n26)) ∧ ((∃ n31 : Nat, (((Nat.succ (Nat.succ 0)) + n31) = n26)) ∧ (∀ n31 : Nat, ((∃ n32 : Nat, ((n31 * n32) = n26)) → (((n31 = (Nat.succ 0)) → False) → (n31 = n26)))))) → False) → ((n29 = n27) ∧ (n30 = n28)))))))))))))))))) → (∃ n26 : Nat, ((n24 + n26) = (n25 + n25)))))))))))))))))))))))))))))))))))))))))) :=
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
