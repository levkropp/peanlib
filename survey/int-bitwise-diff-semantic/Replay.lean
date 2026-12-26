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
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
v n12
= 24 108
imp 109 9
all 110
imp 111 9
* 5 2
s 113
+ 114 3
= 115 55
imp 116 9
all 117
imp 118 9
+ 60 113
= 39 120
imp 121 9
all 122
imp 123 9
imp 124 9
imp 119 125
imp 126 9
imp 48 127
imp 112 128
all 129
all 130
v n9
s 132
+ 133 3
v n10
s 135
* 136 5
s 137
= 134 138
imp 139 9
all 140
imp 141 9
* 3 138
+ 143 132
= 13 144
imp 145 9
all 146
imp 147 9
imp 148 9
imp 142 149
imp 150 9
imp 151 9
imp 131 152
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
= 25 0
v n5
= 165 0
imp 164 166
+ 1 3
= 168 49
imp 169 9
all 170
imp 171 9
v n8
= 31 173
imp 174 9
all 175
imp 176 9
* 49 25
+ 178 3
= 179 108
imp 180 9
imp 177 181
imp 182 9
imp 183 9
all 184
imp 185 9
imp 172 186
imp 187 9
imp 167 188
imp 189 9
= 39 0
imp 164 191
* 49 165
+ 193 3
v n11
= 194 195
imp 196 9
imp 177 197
imp 198 9
imp 199 9
all 200
imp 201 9
imp 172 202
imp 203 9
imp 192 204
imp 205 9
= 32 0
imp 164 207
* 49 39
+ 209 3
= 210 135
imp 211 9
imp 177 212
imp 213 9
imp 214 9
all 215
imp 216 9
imp 172 217
imp 218 9
imp 208 219
imp 220 9
= 2 0
= 13 165
imp 222 223
= 168 2
imp 225 9
all 226
imp 227 9
= 74 2
imp 229 9
all 230
imp 231 9
* 2 3
+ 233 32
= 234 25
imp 235 9
all 236
imp 237 9
imp 238 9
imp 232 239
imp 240 9
imp 228 241
imp 242 9
imp 224 243
imp 244 9
= 5 39
imp 222 246
= 24 2
imp 248 9
all 249
imp 250 9
+ 233 13
= 252 165
imp 253 9
all 254
imp 255 9
imp 256 9
imp 251 257
imp 258 9
imp 228 259
imp 260 9
imp 247 261
imp 262 9
= 3 32
imp 222 264
= 31 2
imp 266 9
all 267
imp 268 9
+ 233 5
= 270 39
imp 271 9
all 272
imp 273 9
imp 274 9
imp 269 275
imp 276 9
imp 228 277
imp 278 9
imp 265 279
imp 280 9
v n14
* 282 5
= 3 283
imp 166 284
v n13
* 286 13
= 3 287
imp 191 288
imp 166 9
imp 191 9
= 13 0
= 5 0
v n15
= 3 294
imp 293 295
imp 292 296
imp 291 297
imp 290 298
= 5 1
= 3 282
imp 300 301
imp 292 302
imp 291 303
imp 290 304
= 13 1
= 3 286
imp 293 307
imp 306 308
imp 291 309
imp 290 310
= 3 108
imp 300 312
imp 306 313
imp 291 314
imp 290 315
imp 316 9
imp 311 317
imp 318 9
imp 319 9
imp 305 320
imp 321 9
imp 322 9
imp 299 323
imp 324 9
imp 325 9
imp 289 326
imp 327 9
imp 328 9
imp 285 329
imp 330 9
imp 281 331
imp 263 332
imp 245 333
imp 221 334
imp 206 335
imp 190 336
imp 163 337
all 338
all 339
all 340
all 341
all 342
all 343
all 344
all 345
= 210 132
imp 347 9
imp 177 348
imp 349 9
imp 350 9
all 351
imp 352 9
imp 172 353
imp 354 9
imp 208 355
imp 356 9
imp 357 334
imp 206 358
imp 190 359
imp 163 360
all 361
all 362
all 363
all 364
all 365
all 366
all 367
all 368
= 5 3
imp 369 370
imp 346 371
all 372
all 373
all 374
all 375
all 376
all 377
all 378
all 379
+ 233 0
+ 3 3
= 381 382
imp 383 9
imp 228 384
imp 385 9
all 386
= 4 2
imp 388 9
all 389
imp 390 9
+ 233 1
+ 382 1
= 392 393
imp 394 9
imp 391 395
imp 396 9
all 397
imp 398 9
imp 387 399
imp 400 9
imp 401 9
imp 380 402
imp 403 9
imp 404 9
imp 107 405
imp 406 9
= 3 6
imp 166 408
* 1 13
= 3 410
imp 191 411
= 3 0
imp 293 413
imp 292 414
imp 291 415
imp 290 416
= 3 1
imp 300 418
imp 292 419
imp 291 420
imp 290 421
imp 293 418
imp 306 423
imp 291 424
imp 290 425
imp 306 419
imp 291 427
imp 290 428
imp 429 9
imp 426 430
imp 431 9
imp 432 9
imp 422 433
imp 434 9
imp 435 9
imp 417 436
imp 437 9
imp 438 9
imp 412 439
imp 440 9
imp 441 9
imp 409 442
imp 443 9
imp 281 444
imp 263 445
imp 245 446
imp 221 447
imp 206 448
imp 190 449
imp 163 450
all 451
all 452
all 453
all 454
all 455
all 456
all 457
all 458
imp 357 447
imp 206 460
imp 190 461
imp 163 462
all 463
all 464
all 465
all 466
all 467
all 468
all 469
all 470
imp 471 370
imp 459 472
all 473
all 474
all 475
all 476
* 0 13
= 3 478
imp 191 479
imp 306 414
imp 291 481
imp 290 482
imp 300 413
imp 306 484
imp 291 485
imp 290 486
imp 487 9
imp 483 488
imp 489 9
imp 490 9
imp 422 491
imp 492 9
imp 493 9
imp 417 494
imp 495 9
imp 496 9
imp 480 497
imp 498 9
imp 499 9
imp 409 500
imp 501 9
imp 281 502
imp 263 503
imp 245 504
imp 221 505
imp 206 506
imp 190 507
imp 163 508
all 509
all 510
all 511
all 512
all 513
all 514
all 515
all 516
= 179 195
imp 518 9
imp 177 519
imp 520 9
imp 521 9
all 522
imp 523 9
imp 172 524
imp 525 9
imp 167 526
imp 527 9
= 194 108
imp 529 9
imp 177 530
imp 531 9
imp 532 9
all 533
imp 534 9
imp 172 535
imp 536 9
imp 192 537
imp 538 9
* 0 5
= 3 540
imp 166 541
imp 292 484
imp 291 543
imp 290 544
imp 426 488
imp 546 9
imp 547 9
imp 545 548
imp 549 9
imp 550 9
imp 417 551
imp 552 9
imp 553 9
imp 412 554
imp 555 9
imp 556 9
imp 542 557
imp 558 9
imp 281 559
imp 263 560
imp 245 561
imp 357 562
imp 539 563
imp 528 564
imp 163 565
all 566
all 567
all 568
all 569
all 570
all 571
all 572
all 573
imp 574 370
imp 517 575
all 576
all 577
all 578
all 579
imp 221 562
imp 206 581
imp 190 582
imp 163 583
all 584
all 585
all 586
all 587
all 588
all 589
all 590
all 591
imp 206 563
imp 190 593
imp 163 594
all 595
all 596
all 597
all 598
all 599
all 600
all 601
all 602
imp 603 370
imp 592 604
all 605
all 606
all 607
all 608
imp 483 430
imp 610 9
imp 611 9
imp 545 612
imp 613 9
imp 614 9
imp 417 615
imp 616 9
imp 617 9
imp 480 618
imp 619 9
imp 620 9
imp 542 621
imp 622 9
imp 281 623
imp 263 624
imp 245 625
imp 221 626
imp 206 627
imp 190 628
imp 163 629
all 630
all 631
all 632
all 633
all 634
all 635
all 636
all 637
imp 357 626
imp 206 639
imp 190 640
imp 163 641
all 642
all 643
all 644
all 645
all 646
all 647
all 648
all 649
imp 650 370
imp 638 651
all 652
all 653
all 654
all 655
imp 656 9
imp 609 657
imp 658 9
imp 659 9
imp 580 660
imp 661 9
imp 662 9
imp 477 663
imp 664 9
imp 477 9
imp 580 666
imp 667 9
imp 668 9
imp 609 669
imp 670 9
imp 671 9
imp 656 672
imp 673 9
imp 580 9
imp 477 675
imp 676 9
imp 677 9
imp 656 678
imp 679 9
imp 680 9
imp 609 681
imp 682 9
imp 422 548
imp 684 9
imp 685 9
imp 417 686
imp 687 9
imp 688 9
imp 412 689
imp 690 9
imp 691 9
imp 409 692
imp 693 9
imp 281 694
imp 263 695
imp 245 696
imp 221 697
imp 206 698
imp 190 699
imp 163 700
all 701
all 702
all 703
all 704
all 705
all 706
all 707
all 708
imp 357 697
imp 206 710
imp 190 711
imp 163 712
all 713
all 714
all 715
all 716
all 717
all 718
all 719
all 720
imp 721 370
imp 709 722
all 723
all 724
all 725
all 726
imp 727 9
imp 727 728
imp 729 9
imp 730 9
imp 727 731
imp 732 9
imp 733 9
imp 727 734
imp 735 9
imp 736 9
imp 683 737
imp 738 9
imp 739 9
imp 674 740
imp 741 9
imp 742 9
imp 665 743
imp 744 9
imp 745 9
imp 380 746
imp 747 9
imp 748 9
imp 107 749
imp 750 9
imp 407 751"
noncomputable def certificate : Peanis.Proof :=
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
v n12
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
* 5 2
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
v n9
s 72
+ 73 3
v n10
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 72
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 71 92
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
v n6
= 104 0
v n5
= 106 0
imp 105 107
+ 1 3
v n7
= 109 110
imp 111 9
all 112
imp 113 9
v n8
= 31 115
imp 116 9
all 117
imp 118 9
* 110 104
+ 120 3
v n11
= 121 122
imp 123 9
imp 119 124
imp 125 9
imp 126 9
all 127
imp 128 9
imp 114 129
imp 130 9
imp 108 131
imp 132 9
= 39 0
imp 105 134
* 110 106
+ 136 3
= 137 75
imp 138 9
imp 119 139
imp 140 9
imp 141 9
all 142
imp 143 9
imp 114 144
imp 145 9
imp 135 146
imp 147 9
= 32 0
imp 105 149
* 110 39
+ 151 3
= 152 72
imp 153 9
imp 119 154
imp 155 9
imp 156 9
all 157
imp 158 9
imp 114 159
imp 160 9
imp 150 161
imp 162 9
= 2 0
= 13 106
imp 164 165
= 109 2
imp 167 9
all 168
imp 169 9
s 32
+ 171 3
= 172 2
imp 173 9
all 174
imp 175 9
* 2 3
+ 177 32
= 178 104
imp 179 9
all 180
imp 181 9
imp 182 9
imp 176 183
imp 184 9
imp 170 185
imp 186 9
imp 166 187
imp 188 9
= 5 39
imp 164 190
= 24 2
imp 192 9
all 193
imp 194 9
+ 177 13
= 196 106
imp 197 9
all 198
imp 199 9
imp 200 9
imp 195 201
imp 202 9
imp 170 203
imp 204 9
imp 191 205
imp 206 9
= 3 32
imp 164 208
= 31 2
imp 210 9
all 211
imp 212 9
+ 177 5
= 214 39
imp 215 9
all 216
imp 217 9
imp 218 9
imp 213 219
imp 220 9
imp 170 221
imp 222 9
imp 209 223
imp 224 9
v n13
* 226 5
= 3 227
imp 107 228
* 25 13
= 3 230
imp 134 231
imp 107 9
imp 134 9
= 13 0
= 5 0
v n14
= 3 237
imp 236 238
imp 235 239
imp 234 240
imp 233 241
= 5 1
= 3 226
imp 243 244
imp 235 245
imp 234 246
imp 233 247
= 13 1
= 3 25
imp 236 250
imp 249 251
imp 234 252
imp 233 253
= 3 122
imp 243 255
imp 249 256
imp 234 257
imp 233 258
imp 259 9
imp 254 260
imp 261 9
imp 262 9
imp 248 263
imp 264 9
imp 265 9
imp 242 266
imp 267 9
imp 268 9
imp 232 269
imp 270 9
imp 271 9
imp 229 272
imp 273 9
imp 225 274
imp 207 275
imp 189 276
imp 163 277
imp 148 278
imp 133 279
imp 103 280
all 281
all 282
all 283
all 284
all 285
all 286
all 287
all 288
= 121 75
imp 290 9
imp 119 291
imp 292 9
imp 293 9
all 294
imp 295 9
imp 114 296
imp 297 9
imp 108 298
imp 299 9
= 137 122
imp 301 9
imp 119 302
imp 303 9
imp 304 9
all 305
imp 306 9
imp 114 307
imp 308 9
imp 135 309
imp 310 9
* 25 5
= 3 312
imp 107 313
* 226 13
= 3 315
imp 134 316
imp 243 250
imp 235 318
imp 234 319
imp 233 320
imp 236 244
imp 249 322
imp 234 323
imp 233 324
imp 325 260
imp 326 9
imp 327 9
imp 321 328
imp 329 9
imp 330 9
imp 242 331
imp 332 9
imp 333 9
imp 317 334
imp 335 9
imp 336 9
imp 314 337
imp 338 9
imp 225 339
imp 207 340
imp 189 341
imp 163 342
imp 311 343
imp 300 344
imp 103 345
all 346
all 347
all 348
all 349
all 350
all 351
all 352
all 353
imp 289 354
all 355
all 356
all 357
all 358
all 359
all 360
all 361
= 121 25
imp 363 9
imp 119 364
imp 365 9
imp 366 9
all 367
imp 368 9
imp 114 369
imp 370 9
imp 108 371
imp 372 9
= 152 75
imp 374 9
imp 119 375
imp 376 9
imp 377 9
all 378
imp 379 9
imp 114 380
imp 381 9
imp 150 382
imp 383 9
* 237 5
= 3 385
imp 107 386
v n15
= 3 388
imp 236 389
imp 235 390
imp 234 391
imp 233 392
imp 243 238
imp 235 394
imp 234 395
imp 233 396
imp 249 318
imp 234 398
imp 233 399
imp 400 9
imp 325 401
imp 402 9
imp 403 9
imp 397 404
imp 405 9
imp 406 9
imp 393 407
imp 408 9
imp 409 9
imp 317 410
imp 411 9
imp 412 9
imp 387 413
imp 414 9
imp 225 415
imp 207 416
imp 189 417
imp 384 418
imp 311 419
imp 373 420
imp 103 421
all 422
all 423
all 424
all 425
all 426
all 427
all 428
all 429
imp 163 418
imp 311 431
imp 373 432
imp 103 433
all 434
all 435
all 436
all 437
all 438
all 439
all 440
all 441
= 5 3
imp 442 443
imp 430 444
all 445
all 446
all 447
all 448
all 449
all 450
all 451
all 452
= 3 6
imp 107 454
* 1 13
= 3 456
imp 134 457
= 3 0
imp 236 459
imp 235 460
imp 234 461
imp 233 462
= 3 1
imp 243 464
imp 235 465
imp 234 466
imp 233 467
imp 236 464
imp 249 469
imp 234 470
imp 233 471
imp 249 465
imp 234 473
imp 233 474
imp 475 9
imp 472 476
imp 477 9
imp 478 9
imp 468 479
imp 480 9
imp 481 9
imp 463 482
imp 483 9
imp 484 9
imp 458 485
imp 486 9
imp 487 9
imp 455 488
imp 489 9
imp 225 490
imp 207 491
imp 189 492
imp 384 493
imp 311 494
imp 373 495
imp 103 496
all 497
all 498
all 499
all 500
all 501
all 502
all 503
all 504
imp 163 493
imp 311 506
imp 373 507
imp 103 508
all 509
all 510
all 511
all 512
all 513
all 514
all 515
all 516
imp 517 443
imp 505 518
all 519
all 520
all 521
all 522
* 0 13
= 3 524
imp 134 525
imp 249 460
imp 234 527
imp 233 528
imp 243 459
imp 249 530
imp 234 531
imp 233 532
imp 533 9
imp 529 534
imp 535 9
imp 536 9
imp 468 537
imp 538 9
imp 539 9
imp 463 540
imp 541 9
imp 542 9
imp 526 543
imp 544 9
imp 545 9
imp 455 546
imp 547 9
imp 225 548
imp 207 549
imp 189 550
imp 384 551
imp 311 552
imp 373 553
imp 103 554
all 555
all 556
all 557
all 558
all 559
all 560
all 561
all 562
= 137 25
imp 564 9
imp 119 565
imp 566 9
imp 567 9
all 568
imp 569 9
imp 114 570
imp 571 9
imp 135 572
imp 573 9
* 0 5
= 3 575
imp 107 576
imp 235 530
imp 234 578
imp 233 579
imp 472 534
imp 581 9
imp 582 9
imp 580 583
imp 584 9
imp 585 9
imp 463 586
imp 587 9
imp 588 9
imp 458 589
imp 590 9
imp 591 9
imp 577 592
imp 593 9
imp 225 594
imp 207 595
imp 189 596
imp 163 597
imp 574 598
imp 133 599
imp 103 600
all 601
all 602
all 603
all 604
all 605
all 606
all 607
all 608
imp 609 443
imp 563 610
all 611
all 612
all 613
all 614
imp 384 597
imp 311 616
imp 373 617
imp 103 618
all 619
all 620
all 621
all 622
all 623
all 624
all 625
all 626
imp 311 598
imp 373 628
imp 103 629
all 630
all 631
all 632
all 633
all 634
all 635
all 636
all 637
imp 638 443
imp 627 639
all 640
all 641
all 642
all 643
imp 529 476
imp 645 9
imp 646 9
imp 580 647
imp 648 9
imp 649 9
imp 463 650
imp 651 9
imp 652 9
imp 526 653
imp 654 9
imp 655 9
imp 577 656
imp 657 9
imp 225 658
imp 207 659
imp 189 660
imp 384 661
imp 311 662
imp 373 663
imp 103 664
all 665
all 666
all 667
all 668
all 669
all 670
all 671
all 672
imp 163 661
imp 311 674
imp 373 675
imp 103 676
all 677
all 678
all 679
all 680
all 681
all 682
all 683
all 684
imp 685 443
imp 673 686
all 687
all 688
all 689
all 690
imp 691 9
imp 644 692
imp 693 9
imp 694 9
imp 615 695
imp 696 9
imp 697 9
imp 523 698
imp 699 9
imp 523 9
imp 615 701
imp 702 9
imp 703 9
imp 644 704
imp 705 9
imp 706 9
imp 691 707
imp 708 9
imp 615 9
imp 523 710
imp 711 9
imp 712 9
imp 691 713
imp 714 9
imp 715 9
imp 644 716
imp 717 9
imp 468 583
imp 719 9
imp 720 9
imp 463 721
imp 722 9
imp 723 9
imp 458 724
imp 725 9
imp 726 9
imp 455 727
imp 728 9
imp 225 729
imp 207 730
imp 189 731
imp 384 732
imp 311 733
imp 373 734
imp 103 735
all 736
all 737
all 738
all 739
all 740
all 741
all 742
all 743
imp 163 732
imp 311 745
imp 373 746
imp 103 747
all 748
all 749
all 750
all 751
all 752
all 753
all 754
all 755
imp 756 443
imp 744 757
all 758
all 759
all 760
all 761
imp 762 9
imp 762 763
imp 764 9
imp 765 9
imp 762 766
imp 767 9
imp 768 9
imp 762 769
imp 770 9
imp 771 9
imp 718 772
imp 773 9
imp 774 9
imp 709 775
imp 776 9
imp 777 9
imp 700 778
imp 779 9
imp 780 9
imp 453 781
imp 782 9
= 24 104
imp 784 9
all 785
imp 786 9
* 5 110
s 788
+ 789 3
= 790 54
imp 791 9
all 792
imp 793 9
+ 59 788
= 39 795
imp 796 9
all 797
imp 798 9
imp 799 9
imp 794 800
imp 801 9
imp 48 802
imp 787 803
all 804
all 805
s 39
* 807 5
s 808
= 172 809
imp 810 9
all 811
imp 812 9
* 3 809
+ 814 32
= 13 815
imp 816 9
all 817
imp 818 9
imp 819 9
imp 813 820
imp 821 9
imp 822 9
imp 806 823
imp 824 9
imp 825 9
imp 22 826
imp 827 9
imp 828 9
all 829
imp 830 9
imp 831 9
all 832
imp 833 9
imp 834 9
all 835
imp 836 9
all 837
all 838
hyp
+ 177 0
+ 3 3
= 841 842
imp 843 9
imp 170 844
imp 845 9
all 846
= 4 2
imp 848 9
all 849
imp 850 9
+ 177 1
+ 842 1
= 852 853
imp 854 9
imp 851 855
imp 856 9
all 857
imp 858 9
imp 847 859
imp 860 9
imp 861 9
imp 453 862
imp 863 9
imp 864 9
imp 839 865
mp 839 840 840
intro 867
intro 868
mp 866 840 869
intro 870
dne 871
mp 839 840 872
mp 864 840 840
intro 874
intro 875
mp 866 840 876
intro 877
dne 878
mp 453 840 840
intro 880
intro 881
mp 863 879 882
intro 883
dne 884
mp 453 840 885
= 121 226
imp 887 9
imp 119 888
imp 889 9
imp 890 9
all 891
imp 892 9
imp 114 893
imp 894 9
imp 108 895
imp 896 9
= 152 122
imp 898 9
imp 119 899
imp 900 9
imp 901 9
all 902
imp 903 9
imp 114 904
imp 905 9
imp 150 906
imp 907 9
imp 908 493
imp 574 909
imp 897 910
imp 103 911
all 912
all 913
all 914
all 915
all 916
all 917
all 918
all 919
imp 574 506
imp 897 921
imp 103 922
all 923
all 924
all 925
all 926
all 927
all 928
all 929
all 930
= 13 3
imp 931 932
imp 920 933
= 121 237
imp 935 9
imp 119 936
imp 937 9
imp 938 9
all 939
imp 940 9
imp 114 941
imp 942 9
imp 108 943
imp 944 9
= 137 226
imp 946 9
imp 119 947
imp 948 9
imp 949 9
all 950
imp 951 9
imp 114 952
imp 953 9
imp 135 954
imp 955 9
imp 956 494
imp 945 957
imp 103 958
all 959
all 960
all 961
all 962
all 963
all 964
all 965
all 966
imp 956 506
imp 945 968
imp 103 969
all 970
all 971
all 972
all 973
all 974
all 975
all 976
all 977
imp 978 443
imp 967 979
all 980
= 121 388
imp 982 9
imp 119 983
imp 984 9
imp 985 9
all 986
imp 987 9
imp 114 988
imp 989 9
imp 108 990
imp 991 9
imp 992 495
imp 103 993
all 994
all 995
all 996
all 997
all 998
all 999
all 1000
all 1001
imp 992 507
imp 103 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
imp 1012 443
imp 1002 1013
all 1014
all 1015
imp 472 401
imp 1017 9
imp 1018 9
imp 468 1019
imp 1020 9
imp 1021 9
imp 463 1022
imp 1023 9
imp 1024 9
imp 458 1025
imp 1026 9
imp 1027 9
imp 455 1028
imp 1029 9
imp 225 1030
imp 207 1031
imp 189 1032
imp 384 1033
imp 311 1034
imp 373 1035
imp 103 1036
all 1037
all 1038
all 1039
all 1040
all 1041
all 1042
all 1043
all 1044
imp 163 1033
imp 311 1046
imp 373 1047
imp 103 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
all 1055
all 1056
imp 1057 443
imp 1045 1058
all 1059
all 1060
all 1061
all 1062
imp 468 404
imp 1064 9
imp 1065 9
imp 463 1066
imp 1067 9
imp 1068 9
imp 317 1069
imp 1070 9
imp 1071 9
imp 455 1072
imp 1073 9
imp 225 1074
imp 207 1075
imp 189 1076
imp 384 1077
imp 311 1078
imp 373 1079
imp 103 1080
all 1081
all 1082
all 1083
all 1084
all 1085
all 1086
all 1087
all 1088
imp 163 1077
imp 311 1090
imp 373 1091
imp 103 1092
all 1093
all 1094
all 1095
all 1096
all 1097
all 1098
all 1099
all 1100
imp 1101 443
imp 1089 1102
all 1103
all 1104
all 1105
all 1106
all 1107
imp 463 407
imp 1109 9
imp 1110 9
imp 317 1111
imp 1112 9
imp 1113 9
imp 387 1114
imp 1115 9
imp 225 1116
imp 207 1117
imp 189 1118
imp 384 1119
imp 311 1120
imp 373 1121
imp 103 1122
all 1123
all 1124
all 1125
all 1126
all 1127
all 1128
all 1129
all 1130
imp 163 1119
imp 311 1132
imp 373 1133
imp 103 1134
all 1135
all 1136
all 1137
all 1138
all 1139
all 1140
all 1141
all 1142
imp 1143 443
imp 1131 1144
all 1145
all 1146
all 1147
all 1148
all 1149
all 1150
spec 452 0 885
spec 1151 1 1152
spec 1108 1 1153
spec 1063 1 1154
spec 522 32 1155
spec 1016 13 1156
spec 981 5 1157
spec 934 3 1158
mp 505 1159 840
mp 517 1160 840
intro 1161
intro 1162
gen 1163
gen 1164
gen 1165
gen 1166
mp 523 840 1167
imp 163 551
imp 311 1169
imp 373 1170
imp 103 1171
all 1172
all 1173
all 1174
all 1175
all 1176
all 1177
all 1178
all 1179
imp 908 551
imp 574 1181
imp 897 1182
imp 103 1183
all 1184
all 1185
all 1186
all 1187
all 1188
all 1189
all 1190
all 1191
imp 574 1169
imp 897 1193
imp 103 1194
all 1195
all 1196
all 1197
all 1198
all 1199
all 1200
all 1201
all 1202
imp 1203 932
imp 1192 1204
imp 956 552
imp 945 1206
imp 103 1207
all 1208
all 1209
all 1210
all 1211
all 1212
all 1213
all 1214
all 1215
imp 956 1169
imp 945 1217
imp 103 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
all 1226
imp 1227 443
imp 1216 1228
all 1229
imp 992 553
imp 103 1231
all 1232
all 1233
all 1234
all 1235
all 1236
all 1237
all 1238
all 1239
imp 992 1170
imp 103 1241
all 1242
all 1243
all 1244
all 1245
all 1246
all 1247
all 1248
all 1249
imp 1250 443
imp 1240 1251
all 1252
all 1253
imp 1180 443
imp 563 1255
all 1256
all 1257
all 1258
imp 529 401
imp 1260 9
imp 1261 9
imp 468 1262
imp 1263 9
imp 1264 9
imp 463 1265
imp 1266 9
imp 1267 9
imp 526 1268
imp 1269 9
imp 1270 9
imp 455 1271
imp 1272 9
imp 225 1273
imp 207 1274
imp 189 1275
imp 384 1276
imp 311 1277
imp 373 1278
imp 103 1279
all 1280
all 1281
all 1282
all 1283
all 1284
all 1285
all 1286
all 1287
imp 163 1276
imp 311 1289
imp 373 1290
imp 103 1291
all 1292
all 1293
all 1294
all 1295
all 1296
all 1297
all 1298
all 1299
imp 1300 443
imp 1288 1301
all 1302
all 1303
all 1304
all 1305
spec 1108 0 1153
spec 1306 0 1307
spec 1259 32 1308
spec 1254 13 1309
spec 1230 5 1310
spec 1205 3 1311
mp 563 1312 840
imp 956 598
imp 373 1314
imp 103 1315
all 1316
all 1317
all 1318
all 1319
all 1320
all 1321
all 1322
all 1323
imp 1324 1203
imp 148 598
imp 897 1326
imp 103 1327
all 1328
all 1329
all 1330
all 1331
all 1332
all 1333
all 1334
all 1335
imp 300 1217
imp 103 1337
all 1338
all 1339
all 1340
all 1341
all 1342
all 1343
all 1344
all 1345
imp 1336 1346
all 1347
imp 133 1326
imp 103 1349
all 1350
all 1351
all 1352
all 1353
all 1354
all 1355
all 1356
all 1357
imp 300 1170
imp 103 1359
all 1360
all 1361
all 1362
all 1363
all 1364
all 1365
all 1366
all 1367
imp 1358 1368
all 1369
all 1370
imp 472 260
imp 1372 9
imp 1373 9
imp 580 1374
imp 1375 9
imp 1376 9
imp 463 1377
imp 1378 9
imp 1379 9
imp 458 1380
imp 1381 9
imp 1382 9
imp 577 1383
imp 1384 9
imp 225 1385
imp 207 1386
imp 189 1387
imp 163 1388
imp 148 1389
imp 133 1390
imp 103 1391
all 1392
all 1393
all 1394
all 1395
all 1396
all 1397
all 1398
all 1399
imp 529 260
imp 1401 9
imp 1402 9
imp 468 1403
imp 1404 9
imp 1405 9
imp 463 1406
imp 1407 9
imp 1408 9
imp 526 1409
imp 1410 9
imp 1411 9
imp 455 1412
imp 1413 9
imp 225 1414
imp 207 1415
imp 189 1416
imp 163 1417
imp 311 1418
imp 300 1419
imp 103 1420
all 1421
all 1422
all 1423
all 1424
all 1425
all 1426
all 1427
all 1428
imp 1400 1429
all 1430
all 1431
all 1432
imp 580 263
imp 1434 9
imp 1435 9
imp 463 1436
imp 1437 9
imp 1438 9
imp 232 1439
imp 1440 9
imp 1441 9
imp 577 1442
imp 1443 9
imp 225 1444
imp 207 1445
imp 189 1446
imp 163 1447
imp 148 1448
imp 133 1449
imp 103 1450
all 1451
all 1452
all 1453
all 1454
all 1455
all 1456
all 1457
all 1458
imp 321 1403
imp 1460 9
imp 1461 9
imp 463 1462
imp 1463 9
imp 1464 9
imp 526 1465
imp 1466 9
imp 1467 9
imp 314 1468
imp 1469 9
imp 225 1470
imp 207 1471
imp 189 1472
imp 163 1473
imp 311 1474
imp 300 1475
imp 103 1476
all 1477
all 1478
all 1479
all 1480
all 1481
all 1482
all 1483
all 1484
imp 1459 1485
all 1486
all 1487
all 1488
all 1489
imp 463 266
imp 1491 9
imp 1492 9
imp 232 1493
imp 1494 9
imp 1495 9
imp 229 1496
imp 1497 9
imp 225 1498
imp 207 1499
imp 189 1500
imp 163 1501
imp 148 1502
imp 133 1503
imp 103 1504
all 1505
all 1506
all 1507
all 1508
all 1509
all 1510
all 1511
all 1512
imp 463 331
imp 1514 9
imp 1515 9
imp 317 1516
imp 1517 9
imp 1518 9
imp 314 1519
imp 1520 9
imp 225 1521
imp 207 1522
imp 189 1523
imp 163 1524
imp 311 1525
imp 300 1526
imp 103 1527
all 1528
all 1529
all 1530
all 1531
all 1532
all 1533
all 1534
all 1535
imp 1513 1536
all 1537
all 1538
all 1539
all 1540
all 1541
spec 361 0 840
spec 1542 0 1543
spec 1490 1 1544
spec 1433 0 1545
spec 1371 13 1546
spec 1348 32 1547
spec 1325 3 1548
mp 609 1549 840
mp 1180 1313 1550
intro 1551
intro 1552
gen 1553
gen 1554
gen 1555
gen 1556
mp 615 840 1557
imp 908 597
imp 574 1559
imp 897 1560
imp 103 1561
all 1562
all 1563
all 1564
all 1565
all 1566
all 1567
all 1568
all 1569
imp 897 599
imp 103 1571
all 1572
all 1573
all 1574
all 1575
all 1576
all 1577
all 1578
all 1579
imp 1580 932
imp 1570 1581
imp 956 616
imp 945 1583
imp 103 1584
all 1585
all 1586
all 1587
all 1588
all 1589
all 1590
all 1591
all 1592
imp 945 1314
imp 103 1594
all 1595
all 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
imp 1603 443
imp 1593 1604
all 1605
imp 992 617
imp 103 1607
all 1608
all 1609
all 1610
all 1611
all 1612
all 1613
all 1614
all 1615
imp 992 628
imp 103 1617
all 1618
all 1619
all 1620
all 1621
all 1622
all 1623
all 1624
all 1625
imp 1626 443
imp 1616 1627
all 1628
all 1629
imp 580 1019
imp 1631 9
imp 1632 9
imp 463 1633
imp 1634 9
imp 1635 9
imp 458 1636
imp 1637 9
imp 1638 9
imp 577 1639
imp 1640 9
imp 225 1641
imp 207 1642
imp 189 1643
imp 384 1644
imp 311 1645
imp 373 1646
imp 103 1647
all 1648
all 1649
all 1650
all 1651
all 1652
all 1653
all 1654
all 1655
imp 163 1644
imp 311 1657
imp 373 1658
imp 103 1659
all 1660
all 1661
all 1662
all 1663
all 1664
all 1665
all 1666
all 1667
imp 1668 443
imp 1656 1669
all 1670
all 1671
all 1672
all 1673
imp 580 404
imp 1675 9
imp 1676 9
imp 463 1677
imp 1678 9
imp 1679 9
imp 317 1680
imp 1681 9
imp 1682 9
imp 577 1683
imp 1684 9
imp 225 1685
imp 207 1686
imp 189 1687
imp 384 1688
imp 311 1689
imp 373 1690
imp 103 1691
all 1692
all 1693
all 1694
all 1695
all 1696
all 1697
all 1698
all 1699
imp 163 1688
imp 311 1701
imp 373 1702
imp 103 1703
all 1704
all 1705
all 1706
all 1707
all 1708
all 1709
all 1710
all 1711
imp 1712 443
imp 1700 1713
all 1714
all 1715
all 1716
all 1717
all 1718
spec 1151 0 1152
spec 1719 1 1720
spec 1674 0 1721
spec 643 32 1722
spec 1630 13 1723
spec 1606 5 1724
spec 1582 3 1725
mp 627 1726 840
mp 638 1727 840
intro 1728
intro 1729
gen 1730
gen 1731
gen 1732
gen 1733
mp 644 840 1734
imp 908 661
imp 574 1736
imp 897 1737
imp 103 1738
all 1739
all 1740
all 1741
all 1742
all 1743
all 1744
all 1745
all 1746
imp 574 674
imp 897 1748
imp 103 1749
all 1750
all 1751
all 1752
all 1753
all 1754
all 1755
all 1756
all 1757
imp 1758 932
imp 1747 1759
imp 956 662
imp 945 1761
imp 103 1762
all 1763
all 1764
all 1765
all 1766
all 1767
all 1768
all 1769
all 1770
imp 956 674
imp 945 1772
imp 103 1773
all 1774
all 1775
all 1776
all 1777
all 1778
all 1779
all 1780
all 1781
imp 1782 443
imp 1771 1783
all 1784
imp 992 663
imp 103 1786
all 1787
all 1788
all 1789
all 1790
all 1791
all 1792
all 1793
all 1794
imp 992 675
imp 103 1796
all 1797
all 1798
all 1799
all 1800
all 1801
all 1802
all 1803
all 1804
imp 1805 443
imp 1795 1806
all 1807
all 1808
imp 580 1262
imp 1810 9
imp 1811 9
imp 463 1812
imp 1813 9
imp 1814 9
imp 526 1815
imp 1816 9
imp 1817 9
imp 577 1818
imp 1819 9
imp 225 1820
imp 207 1821
imp 189 1822
imp 384 1823
imp 311 1824
imp 373 1825
imp 103 1826
all 1827
all 1828
all 1829
all 1830
all 1831
all 1832
all 1833
all 1834
imp 163 1823
imp 311 1836
imp 373 1837
imp 103 1838
all 1839
all 1840
all 1841
all 1842
all 1843
all 1844
all 1845
all 1846
imp 1847 443
imp 1835 1848
all 1849
all 1850
all 1851
all 1852
spec 1719 0 1720
spec 1853 1 1854
spec 690 32 1855
spec 1809 13 1856
spec 1785 5 1857
spec 1760 3 1858
mp 673 1859 840
mp 685 1860 840
intro 1861
intro 1862
gen 1863
gen 1864
gen 1865
gen 1866
mp 691 1735 1867
intro 1868
mp 694 1558 1869
intro 1870
mp 697 1168 1871
intro 1872
mp 700 840 1873
mp 691 840 1867
mp 523 1558 1167
intro 1876
mp 703 1735 1877
intro 1878
mp 706 1875 1879
intro 1880
mp 709 840 1881
mp 615 1168 1557
intro 1883
mp 712 1875 1884
intro 1885
mp 715 1735 1886
intro 1887
mp 718 840 1888
imp 908 732
imp 574 1890
imp 897 1891
imp 103 1892
all 1893
all 1894
all 1895
all 1896
all 1897
all 1898
all 1899
all 1900
imp 574 745
imp 897 1902
imp 103 1903
all 1904
all 1905
all 1906
all 1907
all 1908
all 1909
all 1910
all 1911
imp 1912 932
imp 1901 1913
imp 956 733
imp 945 1915
imp 103 1916
all 1917
all 1918
all 1919
all 1920
all 1921
all 1922
all 1923
all 1924
imp 956 745
imp 945 1926
imp 103 1927
all 1928
all 1929
all 1930
all 1931
all 1932
all 1933
all 1934
all 1935
imp 1936 443
imp 1925 1937
all 1938
imp 992 734
imp 103 1940
all 1941
all 1942
all 1943
all 1944
all 1945
all 1946
all 1947
all 1948
imp 992 746
imp 103 1950
all 1951
all 1952
all 1953
all 1954
all 1955
all 1956
all 1957
all 1958
imp 1959 443
imp 1949 1960
all 1961
all 1962
spec 1063 0 1154
spec 761 32 1964
spec 1963 13 1965
spec 1939 5 1966
spec 1914 3 1967
mp 744 1968 840
mp 756 1969 840
intro 1970
intro 1971
gen 1972
gen 1973
gen 1974
gen 1975
mp 762 840 1976
mp 762 1977 1976
intro 1978
mp 765 1977 1979
intro 1980
mp 768 1977 1981
intro 1982
mp 771 1889 1983
intro 1984
mp 774 1882 1985
intro 1986
mp 777 1874 1987
intro 1988
mp 780 886 1989
intro 1990
mp 783 873 1991
intro 1992
intro 1993
intro 1994
imp 235 238
imp 236 1996
imp 233 1997
imp 234 1998
imp 249 244
imp 236 2000
imp 233 2001
imp 234 2002
imp 235 250
imp 243 2004
imp 233 2005
imp 234 2006
imp 249 255
imp 243 2008
imp 233 2009
imp 234 2010
imp 2011 9
imp 2007 2012
imp 2013 9
imp 2014 9
imp 2003 2015
imp 2016 9
imp 2017 9
imp 1999 2018
imp 2019 9
imp 2020 9
imp 314 2021
imp 2022 9
imp 2023 9
imp 317 2024
imp 2025 9
mp 2023 840 840
intro 2027
intro 2028
mp 2025 840 2029
intro 2030
dne 2031
mp 314 840 840
intro 2033
intro 2034
mp 2022 2032 2035
intro 2036
dne 2037
mp 314 840 2038
mp 317 840 840
intro 2040
intro 2041
mp 2025 840 2042
intro 2043
dne 2044
mp 317 840 2045
mp 2020 840 840
intro 2047
intro 2048
mp 2022 2032 2049
intro 2050
dne 2051
mp 1999 840 840
intro 2053
intro 2054
mp 2019 2052 2055
intro 2056
dne 2057
mp 234 2058 840
mp 233 2059 840
mp 236 2060 840
mp 235 2061 840
intro 2062
intro 2063
intro 2064
intro 2065
mp 242 840 2066
mp 2017 840 840
intro 2068
intro 2069
mp 2019 2052 2070
intro 2071
dne 2072
mp 2014 840 840
intro 2074
intro 2075
mp 2016 2073 2076
intro 2077
dne 2078
mp 2007 840 840
intro 2080
intro 2081
mp 2013 2079 2082
intro 2083
dne 2084
mp 234 2085 840
mp 233 2086 840
mp 243 2087 840
mp 235 2088 840
intro 2089
intro 2090
intro 2091
intro 2092
mp 321 840 2093
mp 2003 840 840
intro 2095
intro 2096
mp 2016 2073 2097
intro 2098
dne 2099
mp 234 2100 840
mp 233 2101 840
mp 236 2102 840
mp 249 2103 840
intro 2104
intro 2105
intro 2106
intro 2107
mp 325 840 2108
mp 2011 840 840
intro 2110
intro 2111
mp 2013 2079 2112
intro 2113
dne 2114
mp 234 2115 840
mp 233 2116 840
mp 243 2117 840
mp 249 2118 840
intro 2119
intro 2120
intro 2121
intro 2122
mp 259 2109 2123
intro 2124
mp 327 2094 2125
intro 2126
mp 330 2067 2127
intro 2128
mp 333 2046 2129
intro 2130
mp 336 2039 2131
intro 2132
intro 2133
= 24 226
imp 2135 9
all 2136
imp 2137 9
imp 2138 68
all 2139
all 2140
+ 76 3
s 122
* 2143 5
s 2144
= 2142 2145
imp 2146 9
all 2147
imp 2148 9
* 3 2145
+ 2150 75
= 13 2151
imp 2152 9
all 2153
imp 2154 9
imp 2155 9
imp 2149 2156
imp 2157 9
imp 2158 9
imp 2141 2159
imp 2160 9
imp 2161 9
imp 22 2162
imp 2163 9
imp 2164 9
all 2165
imp 2166 9
imp 2167 9
all 2168
imp 2169 9
= 110 0
imp 2171 107
= 109 115
imp 2173 9
all 2174
imp 2175 9
= 31 72
imp 2177 9
all 2178
imp 2179 9
* 115 104
+ 2181 3
= 2182 25
imp 2183 9
imp 2180 2184
imp 2185 9
imp 2186 9
all 2187
imp 2188 9
imp 2176 2189
imp 2190 9
imp 2172 2191
imp 2192 9
imp 2171 105
* 115 110
+ 2195 3
= 2196 122
imp 2197 9
imp 2180 2198
imp 2199 9
imp 2200 9
all 2201
imp 2202 9
imp 2176 2203
imp 2204 9
imp 2194 2205
imp 2206 9
imp 2171 134
* 115 106
+ 2209 3
= 2210 75
imp 2211 9
imp 2180 2212
imp 2213 9
imp 2214 9
all 2215
imp 2216 9
imp 2176 2217
imp 2218 9
imp 2208 2219
imp 2220 9
= 32 104
imp 164 2222
+ 807 3
= 2224 2
imp 2225 9
all 2226
imp 2227 9
+ 177 39
= 2229 110
imp 2230 9
all 2231
imp 2232 9
imp 2233 9
imp 2228 2234
imp 2235 9
imp 170 2236
imp 2237 9
imp 2223 2238
imp 2239 9
= 3 39
imp 164 2241
= 214 106
imp 2243 9
all 2244
imp 2245 9
imp 2246 9
imp 213 2247
imp 2248 9
imp 170 2249
imp 2250 9
imp 2242 2251
imp 2252 9
* 237 32
= 3 2254
imp 107 2255
imp 105 316
imp 105 9
imp 149 389
imp 235 2259
imp 2258 2260
imp 233 2261
= 32 1
imp 2263 238
imp 235 2264
imp 2258 2265
imp 233 2266
imp 149 244
imp 249 2268
imp 2258 2269
imp 233 2270
imp 2263 250
imp 249 2272
imp 2258 2273
imp 233 2274
imp 2275 9
imp 2271 2276
imp 2277 9
imp 2278 9
imp 2267 2279
imp 2280 9
imp 2281 9
imp 2262 2282
imp 2283 9
imp 2284 9
imp 2257 2285
imp 2286 9
imp 2287 9
imp 2256 2288
imp 2289 9
imp 2253 2290
imp 2240 2291
imp 189 2292
imp 2221 2293
imp 2207 2294
imp 2193 2295
imp 2170 2296
= 24 237
imp 2298 9
all 2299
imp 2300 9
imp 2301 68
all 2302
all 2303
+ 2143 3
s 25
* 2306 5
s 2307
= 2305 2308
imp 2309 9
all 2310
imp 2311 9
* 3 2308
+ 2313 122
= 13 2314
imp 2315 9
all 2316
imp 2317 9
imp 2318 9
imp 2312 2319
imp 2320 9
imp 2321 9
imp 2304 2322
imp 2323 9
imp 2324 9
imp 22 2325
imp 2326 9
imp 2327 9
all 2328
imp 2329 9
imp 2330 9
all 2331
imp 2332 9
= 115 0
imp 2334 105
= 109 72
imp 2336 9
all 2337
imp 2338 9
= 31 75
imp 2340 9
all 2341
imp 2342 9
* 72 110
+ 2344 3
= 2345 226
imp 2346 9
imp 2343 2347
imp 2348 9
imp 2349 9
all 2350
imp 2351 9
imp 2339 2352
imp 2353 9
imp 2335 2354
imp 2355 9
imp 2334 2171
* 72 115
+ 2358 3
= 2359 25
imp 2360 9
imp 2343 2361
imp 2362 9
imp 2363 9
all 2364
imp 2365 9
imp 2339 2366
imp 2367 9
imp 2357 2368
imp 2369 9
imp 2334 107
* 72 104
+ 2372 3
= 2373 122
imp 2374 9
imp 2343 2375
imp 2376 9
imp 2377 9
all 2378
imp 2379 9
imp 2339 2380
imp 2381 9
imp 2371 2382
imp 2383 9
= 5 110
imp 164 2385
= 196 115
imp 2387 9
all 2388
imp 2389 9
imp 2390 9
imp 195 2391
imp 2392 9
imp 170 2393
imp 2394 9
imp 2386 2395
imp 2396 9
= 3 106
imp 164 2398
= 214 104
imp 2400 9
all 2401
imp 2402 9
imp 2403 9
imp 213 2404
imp 2405 9
imp 170 2406
imp 2407 9
imp 2399 2408
imp 2409 9
* 388 5
= 3 2411
imp 105 2412
imp 2171 2255
imp 2171 9
v n16
= 3 2416
imp 236 2417
imp 149 2418
imp 2415 2419
imp 2258 2420
imp 243 389
imp 149 2422
imp 2415 2423
imp 2258 2424
imp 2263 239
imp 2415 2426
imp 2258 2427
imp 2263 245
imp 2415 2429
imp 2258 2430
imp 2431 9
imp 2428 2432
imp 2433 9
imp 2434 9
imp 2425 2435
imp 2436 9
imp 2437 9
imp 2421 2438
imp 2439 9
imp 2440 9
imp 2414 2441
imp 2442 9
imp 2443 9
imp 2413 2444
imp 2445 9
imp 2410 2446
imp 2397 2447
imp 2240 2448
imp 2384 2449
imp 2370 2450
imp 2356 2451
imp 2333 2452
all 2453
= 24 388
imp 2455 9
all 2456
imp 2457 9
imp 2458 68
all 2459
all 2460
+ 2306 3
s 226
* 2463 5
s 2464
= 2462 2465
imp 2466 9
all 2467
imp 2468 9
* 3 2465
+ 2470 25
= 13 2471
imp 2472 9
all 2473
imp 2474 9
imp 2475 9
imp 2469 2476
imp 2477 9
imp 2478 9
imp 2461 2479
imp 2480 9
imp 2481 9
imp 22 2482
imp 2483 9
imp 2484 9
all 2485
imp 2486 9
imp 2487 9
all 2488
imp 2489 9
= 72 0
imp 2491 2171
= 109 75
imp 2493 9
all 2494
imp 2495 9
= 31 122
imp 2497 9
all 2498
imp 2499 9
* 75 115
+ 2501 3
= 2502 237
imp 2503 9
imp 2500 2504
imp 2505 9
imp 2506 9
all 2507
imp 2508 9
imp 2496 2509
imp 2510 9
imp 2492 2511
imp 2512 9
imp 2491 2334
* 75 72
+ 2515 3
= 2516 226
imp 2517 9
imp 2500 2518
imp 2519 9
imp 2520 9
all 2521
imp 2522 9
imp 2496 2523
imp 2524 9
imp 2514 2525
imp 2526 9
imp 2491 105
* 75 110
+ 2529 3
= 2530 25
imp 2531 9
imp 2500 2532
imp 2533 9
imp 2534 9
all 2535
imp 2536 9
imp 2496 2537
imp 2538 9
imp 2528 2539
imp 2540 9
= 13 110
imp 164 2542
= 178 115
imp 2544 9
all 2545
imp 2546 9
imp 2547 9
imp 176 2548
imp 2549 9
imp 170 2550
imp 2551 9
imp 2543 2552
imp 2553 9
= 5 115
imp 164 2555
= 196 72
imp 2557 9
all 2558
imp 2559 9
imp 2560 9
imp 195 2561
imp 2562 9
imp 170 2563
imp 2564 9
imp 2556 2565
imp 2566 9
= 3 104
imp 164 2568
= 214 110
imp 2570 9
all 2571
imp 2572 9
imp 2573 9
imp 213 2574
imp 2575 9
imp 170 2576
imp 2577 9
imp 2569 2578
imp 2579 9
* 2416 5
= 3 2581
imp 2171 2582
* 388 13
= 3 2584
imp 2334 2585
imp 2334 9
v n17
= 3 2588
imp 236 2589
imp 235 2590
imp 2587 2591
imp 2415 2592
imp 243 2417
imp 235 2594
imp 2587 2595
imp 2415 2596
imp 249 390
imp 2587 2598
imp 2415 2599
imp 249 394
imp 2587 2601
imp 2415 2602
imp 2603 9
imp 2600 2604
imp 2605 9
imp 2606 9
imp 2597 2607
imp 2608 9
imp 2609 9
imp 2593 2610
imp 2611 9
imp 2612 9
imp 2586 2613
imp 2614 9
imp 2615 9
imp 2583 2616
imp 2617 9
imp 2580 2618
imp 2567 2619
imp 2554 2620
imp 2541 2621
imp 2527 2622
imp 2513 2623
imp 2490 2624
all 2625
all 2626
= 24 2416
imp 2628 9
all 2629
imp 2630 9
imp 2631 68
all 2632
all 2633
+ 2463 3
s 237
* 2636 5
s 2637
= 2635 2638
imp 2639 9
all 2640
imp 2641 9
* 3 2638
+ 2643 226
= 13 2644
imp 2645 9
all 2646
imp 2647 9
imp 2648 9
imp 2642 2649
imp 2650 9
imp 2651 9
imp 2634 2652
imp 2653 9
imp 2654 9
imp 22 2655
imp 2656 9
imp 2657 9
all 2658
imp 2659 9
imp 2660 9
all 2661
imp 2662 9
= 75 0
imp 2664 2334
= 109 122
imp 2666 9
all 2667
imp 2668 9
= 31 25
imp 2670 9
all 2671
imp 2672 9
* 122 72
+ 2674 3
= 2675 388
imp 2676 9
imp 2673 2677
imp 2678 9
imp 2679 9
all 2680
imp 2681 9
imp 2669 2682
imp 2683 9
imp 2665 2684
imp 2685 9
imp 2664 2491
* 122 75
+ 2688 3
= 2689 237
imp 2690 9
imp 2673 2691
imp 2692 9
imp 2693 9
all 2694
imp 2695 9
imp 2669 2696
imp 2697 9
imp 2687 2698
imp 2699 9
imp 2664 149
* 122 39
+ 2702 3
= 2703 226
imp 2704 9
imp 2673 2705
imp 2706 9
imp 2707 9
all 2708
imp 2709 9
imp 2669 2710
imp 2711 9
imp 2701 2712
imp 2713 9
= 13 115
imp 164 2715
= 178 72
imp 2717 9
all 2718
imp 2719 9
imp 2720 9
imp 176 2721
imp 2722 9
imp 170 2723
imp 2724 9
imp 2716 2725
imp 2726 9
= 5 72
imp 164 2728
= 196 75
imp 2730 9
all 2731
imp 2732 9
imp 2733 9
imp 195 2734
imp 2735 9
imp 170 2736
imp 2737 9
imp 2729 2738
imp 2739 9
* 2588 5
= 3 2741
imp 2334 2742
* 2416 13
= 3 2744
imp 2491 2745
imp 2491 9
v n18
= 3 2748
imp 236 2749
imp 235 2750
imp 2747 2751
imp 2587 2752
imp 243 2589
imp 235 2754
imp 2747 2755
imp 2587 2756
imp 249 2418
imp 2747 2758
imp 2587 2759
imp 249 2422
imp 2747 2761
imp 2587 2762
imp 2763 9
imp 2760 2764
imp 2765 9
imp 2766 9
imp 2757 2767
imp 2768 9
imp 2769 9
imp 2753 2770
imp 2771 9
imp 2772 9
imp 2746 2773
imp 2774 9
imp 2775 9
imp 2743 2776
imp 2777 9
imp 225 2778
imp 2740 2779
imp 2727 2780
imp 2714 2781
imp 2700 2782
imp 2686 2783
imp 2663 2784
all 2785
all 2786
all 2787
= 24 2588
imp 2789 9
all 2790
imp 2791 9
imp 2792 68
all 2793
all 2794
+ 2636 3
s 388
* 2797 5
s 2798
= 2796 2799
imp 2800 9
all 2801
imp 2802 9
* 3 2799
+ 2804 237
= 13 2805
imp 2806 9
all 2807
imp 2808 9
imp 2809 9
imp 2803 2810
imp 2811 9
imp 2812 9
imp 2795 2813
imp 2814 9
imp 2815 9
imp 22 2816
imp 2817 9
imp 2818 9
all 2819
imp 2820 9
imp 2821 9
all 2822
imp 2823 9
= 122 0
imp 2825 2491
= 109 25
imp 2827 9
all 2828
imp 2829 9
= 31 226
imp 2831 9
all 2832
imp 2833 9
* 25 75
+ 2835 3
= 2836 2416
imp 2837 9
imp 2834 2838
imp 2839 9
imp 2840 9
all 2841
imp 2842 9
imp 2830 2843
imp 2844 9
imp 2826 2845
imp 2846 9
imp 2825 134
* 25 106
+ 2849 3
= 2850 388
imp 2851 9
imp 2834 2852
imp 2853 9
imp 2854 9
all 2855
imp 2856 9
imp 2830 2857
imp 2858 9
imp 2848 2859
imp 2860 9
imp 2825 149
* 25 39
+ 2863 3
= 2864 237
imp 2865 9
imp 2834 2866
imp 2867 9
imp 2868 9
all 2869
imp 2870 9
imp 2830 2871
imp 2872 9
imp 2862 2873
imp 2874 9
= 13 72
imp 164 2876
= 178 75
imp 2878 9
all 2879
imp 2880 9
imp 2881 9
imp 176 2882
imp 2883 9
imp 170 2884
imp 2885 9
imp 2877 2886
imp 2887 9
* 2748 5
= 3 2889
imp 2491 2890
* 2588 13
= 3 2892
imp 134 2893
v n19
= 3 2895
imp 236 2896
imp 235 2897
imp 234 2898
imp 2747 2899
imp 243 2749
imp 235 2901
imp 234 2902
imp 2747 2903
imp 249 2590
imp 234 2905
imp 2747 2906
imp 249 2594
imp 234 2908
imp 2747 2909
imp 2910 9
imp 2907 2911
imp 2912 9
imp 2913 9
imp 2904 2914
imp 2915 9
imp 2916 9
imp 2900 2917
imp 2918 9
imp 2919 9
imp 2894 2920
imp 2921 9
imp 2922 9
imp 2891 2923
imp 2924 9
imp 225 2925
imp 207 2926
imp 2888 2927
imp 2875 2928
imp 2861 2929
imp 2847 2930
imp 2824 2931
all 2932
all 2933
all 2934
all 2935
= 24 2748
imp 2937 9
all 2938
imp 2939 9
imp 2940 68
all 2941
all 2942
+ 2797 3
s 2416
* 2945 5
s 2946
= 2944 2947
imp 2948 9
all 2949
imp 2950 9
* 3 2947
+ 2952 388
= 13 2953
imp 2954 9
all 2955
imp 2956 9
imp 2957 9
imp 2951 2958
imp 2959 9
imp 2960 9
imp 2943 2961
imp 2962 9
imp 2963 9
imp 22 2964
imp 2965 9
imp 2966 9
all 2967
imp 2968 9
imp 2969 9
all 2970
imp 2971 9
= 25 0
imp 2973 107
= 109 226
imp 2975 9
all 2976
imp 2977 9
= 31 237
imp 2979 9
all 2980
imp 2981 9
* 226 104
+ 2983 3
= 2984 2588
imp 2985 9
imp 2982 2986
imp 2987 9
imp 2988 9
all 2989
imp 2990 9
imp 2978 2991
imp 2992 9
imp 2974 2993
imp 2994 9
imp 2973 134
* 226 106
+ 2997 3
= 2998 2416
imp 2999 9
imp 2982 3000
imp 3001 9
imp 3002 9
all 3003
imp 3004 9
imp 2978 3005
imp 3006 9
imp 2996 3007
imp 3008 9
imp 2973 149
* 226 39
+ 3011 3
= 3012 388
imp 3013 9
imp 2982 3014
imp 3015 9
imp 3016 9
all 3017
imp 3018 9
imp 2978 3019
imp 3020 9
imp 3010 3021
imp 3022 9
* 2895 5
= 3 3024
imp 107 3025
* 2748 13
= 3 3027
imp 134 3028
v n20
= 3 3030
imp 236 3031
imp 235 3032
imp 234 3033
imp 233 3034
imp 243 2896
imp 235 3036
imp 234 3037
imp 233 3038
imp 249 2750
imp 234 3040
imp 233 3041
imp 249 2754
imp 234 3043
imp 233 3044
imp 3045 9
imp 3042 3046
imp 3047 9
imp 3048 9
imp 3039 3049
imp 3050 9
imp 3051 9
imp 3035 3052
imp 3053 9
imp 3054 9
imp 3029 3055
imp 3056 9
imp 3057 9
imp 3026 3058
imp 3059 9
imp 225 3060
imp 207 3061
imp 189 3062
imp 3023 3063
imp 3009 3064
imp 2995 3065
imp 2972 3066
all 3067
all 3068
all 3069
all 3070
all 3071
= 24 2895
imp 3073 9
all 3074
imp 3075 9
imp 3076 68
all 3077
all 3078
s 2588
* 3080 5
s 3081
= 74 3082
imp 3083 9
all 3084
imp 3085 9
* 3 3082
+ 3087 72
= 13 3088
imp 3089 9
all 3090
imp 3091 9
imp 3092 9
imp 3086 3093
imp 3094 9
imp 3095 9
imp 3079 3096
imp 3097 9
imp 3098 9
imp 22 3099
imp 3100 9
imp 3101 9
all 3102
imp 3103 9
imp 3104 9
all 3105
imp 3106 9
= 121 2748
imp 3108 9
imp 119 3109
imp 3110 9
imp 3111 9
all 3112
imp 3113 9
imp 114 3114
imp 3115 9
imp 108 3116
imp 3117 9
= 137 2588
imp 3119 9
imp 119 3120
imp 3121 9
imp 3122 9
all 3123
imp 3124 9
imp 114 3125
imp 3126 9
imp 135 3127
imp 3128 9
= 152 2416
imp 3130 9
imp 119 3131
imp 3132 9
imp 3133 9
all 3134
imp 3135 9
imp 114 3136
imp 3137 9
imp 150 3138
imp 3139 9
* 3030 5
= 3 3141
imp 107 3142
* 2895 13
= 3 3144
imp 134 3145
v n21
= 3 3147
imp 236 3148
imp 235 3149
imp 234 3150
imp 233 3151
imp 243 3031
imp 235 3153
imp 234 3154
imp 233 3155
imp 249 2897
imp 234 3157
imp 233 3158
imp 249 2901
imp 234 3160
imp 233 3161
imp 3162 9
imp 3159 3163
imp 3164 9
imp 3165 9
imp 3156 3166
imp 3167 9
imp 3168 9
imp 3152 3169
imp 3170 9
imp 3171 9
imp 3146 3172
imp 3173 9
imp 3174 9
imp 3143 3175
imp 3176 9
imp 225 3177
imp 207 3178
imp 189 3179
imp 3140 3180
imp 3129 3181
imp 3118 3182
imp 3107 3183
all 3184
all 3185
all 3186
all 3187
all 3188
all 3189
= 121 2895
imp 3191 9
imp 119 3192
imp 3193 9
imp 3194 9
all 3195
imp 3196 9
imp 114 3197
imp 3198 9
imp 108 3199
imp 3200 9
= 137 2748
imp 3202 9
imp 119 3203
imp 3204 9
imp 3205 9
all 3206
imp 3207 9
imp 114 3208
imp 3209 9
imp 135 3210
imp 3211 9
= 152 2588
imp 3213 9
imp 119 3214
imp 3215 9
imp 3216 9
all 3217
imp 3218 9
imp 114 3219
imp 3220 9
imp 150 3221
imp 3222 9
* 3147 5
= 3 3224
imp 107 3225
* 3030 13
= 3 3227
imp 134 3228
v n22
= 3 3230
imp 236 3231
imp 235 3232
imp 234 3233
imp 233 3234
imp 243 3148
imp 235 3236
imp 234 3237
imp 233 3238
imp 249 3032
imp 234 3240
imp 233 3241
imp 249 3036
imp 234 3243
imp 233 3244
imp 3245 9
imp 3242 3246
imp 3247 9
imp 3248 9
imp 3239 3249
imp 3250 9
imp 3251 9
imp 3235 3252
imp 3253 9
imp 3254 9
imp 3229 3255
imp 3256 9
imp 3257 9
imp 3226 3258
imp 3259 9
imp 225 3260
imp 207 3261
imp 189 3262
imp 3223 3263
imp 3212 3264
imp 3201 3265
imp 103 3266
all 3267
all 3268
all 3269
all 3270
all 3271
all 3272
all 3273
spec 3274 110 840
spec 3190 104 3275
spec 3072 39 3276
spec 2936 106 3277
spec 2788 32 3278
spec 2627 5 3279
spec 2454 13 3280
spec 2297 3 3281
mp 103 3282 840
mp 311 3283 840
mp 300 3284 840
mp 163 3285 840
mp 207 3286 840
mp 189 3287 840
mp 225 3288 840
mp 2026 2134 3289
intro 3290
intro 3291
intro 3292
intro 3293
intro 3294
intro 3295
intro 3296
gen 3297
gen 3298
gen 3299
gen 3300
gen 3301
gen 3302
gen 3303
gen 3304
intro 3305
gen 3306
gen 3307
gen 3308
gen 3309
gen 3310
gen 3311
gen 3312
mp 362 1995 3313"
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
