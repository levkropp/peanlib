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
v n0
+ 1 2
v n3
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n4
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 1
+ 22 2
v n1
* 1 24
s 25
= 23 26
imp 27 8
all 28
imp 29 8
v n2
* 2 26
+ 32 1
= 31 33
imp 34 8
all 35
imp 36 8
imp 37 8
imp 30 38
imp 39 8
v n5
s 41
+ 42 2
v n10
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
v n8
* 42 51
s 52
= 50 53
imp 54 8
all 55
imp 56 8
v n9
* 2 53
+ 59 12
= 58 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 57 65
imp 66 8
s 4
+ 68 2
v n6
* 42 70
s 71
= 69 72
imp 73 8
all 74
imp 75 8
v n7
* 2 72
+ 78 4
= 77 79
imp 80 8
all 81
imp 82 8
imp 83 8
imp 76 84
imp 85 8
s 31
+ 87 2
s 42
* 89 51
s 90
= 88 91
imp 92 8
all 93
imp 94 8
* 2 91
+ 96 31
= 58 97
imp 98 8
all 99
imp 100 8
imp 101 8
imp 95 102
imp 103 8
s 24
+ 105 2
* 89 70
s 107
= 106 108
imp 109 8
all 110
imp 111 8
* 2 108
+ 113 24
= 77 114
imp 115 8
all 116
imp 117 8
imp 118 8
imp 112 119
imp 120 8
= 12 0
= 24 4
= 2 31
imp 124 8
imp 123 125
imp 126 8
imp 122 127
= 3 41
imp 129 8
all 130
imp 131 8
* 12 49
* 133 4
* 22 31
+ 134 135
= 24 136
* 133 31
= 2 138
imp 139 8
imp 137 140
imp 141 8
imp 132 142
imp 143 8
imp 128 144
imp 145 8
imp 121 146
imp 104 147
imp 86 148
imp 67 149
imp 48 150
all 151
all 152
all 153
all 154
all 155
imp 156 8
imp 40 157
imp 158 8
imp 159 8
imp 21 160
imp 161 8
imp 162 8
all 163
imp 164 8
imp 165 8
all 166
imp 167 8
imp 168 8
all 169
imp 170 8
imp 171 8
all 172
imp 173 8
all 174
* 1 41
s 176
= 3 177
imp 178 8
all 179
imp 180 8
* 2 177
+ 182 0
= 70 183
imp 184 8
all 185
imp 186 8
imp 187 8
imp 181 188
imp 189 8
= 23 6
imp 191 8
all 192
imp 193 8
+ 13 1
= 12 195
imp 196 8
all 197
imp 198 8
imp 199 8
imp 194 200
imp 201 8
v n12
= 43 203
imp 204 8
all 205
imp 206 8
* 42 44
s 208
= 50 209
imp 210 8
all 211
imp 212 8
v n11
* 2 209
+ 215 12
= 214 216
imp 217 8
all 218
imp 219 8
imp 220 8
imp 213 221
imp 222 8
= 69 53
imp 224 8
all 225
imp 226 8
+ 59 4
= 58 228
imp 229 8
all 230
imp 231 8
imp 232 8
imp 227 233
imp 234 8
* 89 44
s 236
= 88 237
imp 238 8
all 239
imp 240 8
* 2 237
+ 242 31
= 214 243
imp 244 8
all 245
imp 246 8
imp 247 8
imp 241 248
imp 249 8
= 106 91
imp 251 8
all 252
imp 253 8
+ 96 24
= 58 255
imp 256 8
all 257
imp 258 8
imp 259 8
imp 254 260
imp 261 8
imp 262 146
imp 250 263
imp 235 264
imp 223 265
imp 207 266
all 267
all 268
all 269
all 270
all 271
s 77
* 273 41
s 274
= 88 275
imp 276 8
all 277
imp 278 8
* 2 275
+ 280 31
= 70 281
imp 282 8
all 283
imp 284 8
imp 285 8
imp 279 286
imp 287 8
* 273 4
s 289
= 106 290
imp 291 8
all 292
imp 293 8
* 2 290
+ 295 24
= 12 296
imp 297 8
all 298
imp 299 8
imp 300 8
imp 294 301
imp 302 8
= 3 24
imp 304 8
all 305
imp 306 8
= 70 0
= 24 0
imp 308 309
= 3 77
imp 311 8
all 312
imp 313 8
* 70 24
* 22 2
+ 315 316
* 22 70
* 318 2
= 317 319
imp 314 320
imp 321 8
imp 310 322
imp 323 8
imp 324 8
imp 307 325
imp 326 8
imp 303 327
imp 288 328
imp 272 329
imp 202 330
imp 190 331
all 332
all 333
all 334
all 335
all 336
all 337
all 338
* 49 24
s 340
= 69 341
imp 342 8
all 343
imp 344 8
* 2 341
+ 346 4
= 31 347
imp 348 8
all 349
imp 350 8
imp 351 8
imp 345 352
imp 353 8
= 88 70
imp 355 8
all 356
imp 357 8
* 87 77
s 359
= 106 360
imp 361 8
all 362
imp 363 8
* 2 360
+ 365 24
= 51 366
imp 367 8
all 368
imp 369 8
imp 370 8
imp 364 371
imp 372 8
* 87 4
s 374
= 106 375
imp 376 8
all 377
imp 378 8
* 2 375
+ 380 24
= 12 381
imp 382 8
all 383
imp 384 8
imp 385 8
imp 379 386
imp 387 8
imp 373 388
imp 358 389
all 390
all 391
imp 392 8
imp 354 393
imp 394 8
imp 395 8
all 396
imp 397 8
imp 398 8
all 399
imp 400 8
all 401
all 402
all 403
all 404
imp 405 8
imp 339 406
imp 407 8
imp 408 8
imp 175 409
imp 410 8"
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
* 51 112
s 717
= 216 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 0
= 127 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
s 51
+ 732 1
* 51 5
s 734
= 733 735
imp 736 89
all 737
imp 738 89
* 1 735
+ 740 51
= 17 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 739 746
imp 747 89
+ 563 1
v n10
= 749 750
imp 751 89
all 752
imp 753 89
* 563 690
s 755
= 562 756
imp 757 89
all 758
imp 759 89
v n9
* 1 756
+ 762 127
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
* 563 512
s 771
= 665 772
imp 773 89
all 774
imp 775 89
* 1 772
+ 777 112
= 519 778
imp 779 89
all 780
imp 781 89
imp 782 89
imp 776 783
imp 784 89
s 563
* 786 690
s 787
= 169 788
imp 789 89
all 790
imp 791 89
* 1 788
+ 793 17
= 761 794
imp 795 89
all 796
imp 797 89
imp 798 89
imp 792 799
imp 800 89
* 786 512
s 802
= 7 803
imp 804 89
all 805
imp 806 89
* 1 803
+ 808 5
= 519 809
imp 810 89
all 811
imp 812 89
imp 813 89
imp 807 814
imp 815 89
= 127 0
= 5 112
= 1 17
imp 819 89
imp 818 820
imp 821 89
imp 817 822
= 216 364
imp 824 89
all 825
imp 826 89
* 127 561
* 828 112
* 732 17
+ 829 830
= 5 831
* 828 17
= 1 833
imp 834 89
imp 832 835
imp 836 89
imp 827 837
imp 838 89
imp 823 839
imp 840 89
imp 816 841
imp 801 842
imp 785 843
imp 770 844
imp 754 845
all 846
all 847
all 848
all 849
all 850
imp 851 89
imp 748 852
imp 853 89
imp 854 89
imp 731 855
imp 856 89
imp 857 89
all 858
imp 859 89
imp 860 89
all 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 866 89
all 867
imp 868 89
all 869
= 113 690
imp 871 89
all 872
imp 873 89
* 283 512
s 875
= 169 876
imp 877 89
all 878
imp 879 89
* 1 876
+ 881 17
= 519 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 880 887
imp 888 89
= 17 0
= 5 0
imp 890 891
* 732 1
+ 69 893
* 830 1
= 894 895
imp 493 896
imp 897 89
imp 892 898
imp 899 89
imp 900 89
imp 229 901
imp 902 89
imp 624 903
imp 889 904
imp 874 905
all 906
all 907
all 908
imp 851 909
imp 748 910
imp 731 911
all 912
all 913
all 914
all 915
all 916
* 51 364
s 918
= 216 919
imp 920 89
all 921
imp 922 89
* 1 919
+ 924 0
= 512 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 923 930
imp 931 89
= 733 718
imp 933 89
all 934
imp 935 89
+ 723 51
= 127 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 936 942
imp 943 89
v n12
= 749 945
imp 946 89
all 947
imp 948 89
* 563 750
s 950
= 562 951
imp 952 89
all 953
imp 954 89
v n11
* 1 951
+ 957 127
= 956 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 955 963
imp 964 89
= 665 756
imp 966 89
all 967
imp 968 89
+ 762 112
= 761 970
imp 971 89
all 972
imp 973 89
imp 974 89
imp 969 975
imp 976 89
* 786 750
s 978
= 169 979
imp 980 89
all 981
imp 982 89
* 1 979
+ 984 17
= 956 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 983 990
imp 991 89
= 7 788
imp 993 89
all 994
imp 995 89
+ 793 5
= 761 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 1004 841
imp 992 1005
imp 977 1006
imp 965 1007
imp 949 1008
all 1009
all 1010
all 1011
all 1012
all 1013
s 519
* 1015 364
s 1016
= 169 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 17
= 512 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
* 1015 112
s 1031
= 7 1032
imp 1033 89
all 1034
imp 1035 89
* 1 1032
+ 1037 5
= 127 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1036 1043
imp 1044 89
= 512 0
imp 1046 891
= 216 519
imp 1048 89
all 1049
imp 1050 89
* 512 5
+ 1052 893
* 732 512
* 1054 1
= 1053 1055
imp 1051 1056
imp 1057 89
imp 1047 1058
imp 1059 89
imp 1060 89
imp 229 1061
imp 1062 89
imp 1045 1063
imp 1030 1064
imp 1014 1065
imp 944 1066
imp 932 1067
all 1068
all 1069
all 1070
all 1071
all 1072
all 1073
all 1074
imp 716 89
imp 1075 1076
imp 1077 89
hyp
mp 870 1079 1079
mp 1075 1079 1079
mp 716 1081 1079
intro 1082
mp 1078 1080 1083
intro 1084
intro 1085
+ 519 1
= 1087 519
imp 1088 89
all 1089
imp 1090 89
+ 690 1
= 1092 690
imp 1093 89
all 1094
imp 1095 89
s 690
* 1097 512
s 1098
= 665 1099
imp 1100 89
all 1101
imp 1102 89
* 1 1099
+ 1104 112
= 519 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
* 1097 127
s 1113
= 7 1114
imp 1115 89
all 1116
imp 1117 89
* 1 1114
+ 1119 5
= 364 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 1118 1125
imp 1126 89
= 519 0
imp 1128 890
= 216 690
imp 1130 89
all 1131
imp 1132 89
* 519 17
+ 1134 893
* 732 519
* 1136 1
= 1135 1137
imp 1133 1138
imp 1139 89
imp 1129 1140
imp 1141 89
imp 1142 89
imp 229 1143
imp 1144 89
imp 1127 1145
imp 1112 1146
imp 1096 1147
+ 761 1
= 1149 761
imp 1150 89
all 1151
imp 1152 89
s 761
* 1154 519
s 1155
= 169 1156
imp 1157 89
all 1158
imp 1159 89
* 1 1156
+ 1161 17
= 690 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1160 1167
imp 1168 89
* 1154 364
s 1170
= 7 1171
imp 1172 89
all 1173
imp 1174 89
* 1 1171
+ 1176 5
= 512 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1175 1182
imp 1183 89
= 690 0
imp 1185 891
= 216 761
imp 1187 89
all 1188
imp 1189 89
* 690 5
+ 1191 893
* 732 690
* 1193 1
= 1192 1194
imp 1190 1195
imp 1196 89
imp 1186 1197
imp 1198 89
imp 1199 89
imp 229 1200
imp 1201 89
imp 1184 1202
imp 1169 1203
imp 1153 1204
all 1205
= 113 750
imp 1207 89
all 1208
imp 1209 89
* 283 690
s 1211
= 169 1212
imp 1213 89
all 1214
imp 1215 89
* 1 1212
+ 1217 17
= 761 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1216 1223
imp 1224 89
= 7 876
imp 1226 89
all 1227
imp 1228 89
+ 881 5
= 519 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1229 1235
imp 1236 89
imp 1237 903
imp 1225 1238
imp 1210 1239
all 1240
all 1241
* 51 512
s 1243
= 216 1244
imp 1245 89
all 1246
imp 1247 89
* 1 1244
+ 1249 0
= 519 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1248 1255
imp 1256 89
= 364 741
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 739 1262
imp 1263 89
v n13
= 749 1265
imp 1266 89
all 1267
imp 1268 89
* 563 956
s 1270
= 562 1271
imp 1272 89
all 1273
imp 1274 89
* 1 1271
+ 1276 127
= 945 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 1275 1282
imp 1283 89
= 750 778
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
imp 776 1289
imp 1290 89
* 786 956
s 1292
= 169 1293
imp 1294 89
all 1295
imp 1296 89
* 1 1293
+ 1298 17
= 945 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1297 1304
imp 1305 89
= 750 809
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 807 1311
imp 1312 89
imp 1313 841
imp 1306 1314
imp 1291 1315
imp 1284 1316
imp 1269 1317
all 1318
all 1319
all 1320
all 1321
all 1322
= 113 956
imp 1324 89
all 1325
imp 1326 89
* 283 761
s 1328
= 169 1329
imp 1330 89
all 1331
imp 1332 89
* 1 1329
+ 1334 17
= 750 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1333 1340
imp 1341 89
= 690 617
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 616 1347
imp 1348 89
imp 1349 903
imp 1342 1350
imp 1327 1351
all 1352
all 1353
all 1354
imp 1323 1355
imp 1264 1356
imp 1257 1357
* 51 519
s 1359
= 216 1360
imp 1361 89
all 1362
imp 1363 89
* 1 1360
+ 1365 0
= 690 1366
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
imp 1364 1371
imp 1372 89
v n14
= 749 1374
imp 1375 89
all 1376
imp 1377 89
* 563 945
s 1379
= 562 1380
imp 1381 89
all 1382
imp 1383 89
* 1 1380
+ 1385 127
= 1265 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1384 1391
imp 1392 89
* 786 945
s 1394
= 169 1395
imp 1396 89
all 1397
imp 1398 89
* 1 1395
+ 1400 17
= 1265 1401
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 1399 1406
imp 1407 89
imp 1408 842
imp 785 1409
imp 1393 1410
imp 1378 1411
all 1412
all 1413
all 1414
all 1415
all 1416
= 113 945
imp 1418 89
all 1419
imp 1420 89
* 283 750
s 1422
= 169 1423
imp 1424 89
all 1425
imp 1426 89
* 1 1423
+ 1428 17
= 956 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 1427 1434
imp 1435 89
imp 1436 904
imp 1421 1437
all 1438
all 1439
all 1440
imp 1417 1441
imp 748 1442
imp 1373 1443
all 1444
= 761 724
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 722 1450
imp 1451 89
v n15
= 749 1453
imp 1454 89
all 1455
imp 1456 89
= 1374 763
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
imp 760 1462
imp 1463 89
= 1374 794
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 792 1469
imp 1470 89
imp 1471 842
imp 785 1472
imp 1464 1473
imp 1457 1474
all 1475
all 1476
all 1477
all 1478
all 1479
= 113 1265
imp 1481 89
all 1482
imp 1483 89
= 945 882
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 880 1489
imp 1490 89
imp 1491 904
imp 1484 1492
all 1493
all 1494
all 1495
imp 1480 1496
imp 748 1497
imp 1452 1498
all 1499
all 1500
v n16
= 749 1502
imp 1503 89
all 1504
imp 1505 89
imp 1506 845
all 1507
all 1508
all 1509
all 1510
all 1511
= 113 1374
imp 1513 89
all 1514
imp 1515 89
imp 1516 905
all 1517
all 1518
all 1519
imp 1512 1520
imp 748 1521
imp 731 1522
all 1523
all 1524
all 1525
spec 916 512 1079
spec 1526 364 1527
spec 1501 127 1528
spec 1445 112 1529
spec 1358 17 1530
mp 932 1531 1079
mp 944 1532 1079
mp 1014 1533 1079
spec 1242 512 1534
spec 1206 5 1535
spec 1148 1 1536
spec 92 512 1079
mp 1091 1537 1538
mp 1030 1539 1079
mp 1045 1540 1079
intro 1541
intro 1542
intro 1543
intro 1544
intro 1545
gen 1546
gen 1547
gen 1548
gen 1549
gen 1550
gen 1551
gen 1552
mp 1075 1086 1553
intro 1554
= 665 690
imp 1556 89
all 1557
imp 1558 89
s 283
* 1560 512
s 1561
= 169 1562
imp 1563 89
all 1564
imp 1565 89
* 1 1562
+ 1567 17
= 519 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1566 1573
imp 1574 89
* 1560 127
s 1576
= 7 1577
imp 1578 89
all 1579
imp 1580 89
* 1 1577
+ 1582 5
= 364 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1581 1588
imp 1589 89
= 168 0
imp 1591 891
= 216 283
imp 1593 89
all 1594
imp 1595 89
* 168 5
+ 1597 893
* 732 168
* 1599 1
= 1598 1600
imp 1596 1601
imp 1602 89
imp 1592 1603
imp 1604 89
imp 1605 89
imp 229 1606
imp 1607 89
imp 1590 1608
imp 1575 1609
imp 1559 1610
all 1611
all 1612
imp 908 1613
all 1614
= 2 519
imp 1616 89
all 1617
imp 1618 89
= 169 919
imp 1620 89
all 1621
imp 1622 89
+ 924 17
= 512 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1623 1629
imp 1630 89
= 7 718
imp 1632 89
all 1633
imp 1634 89
+ 723 5
= 127 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1635 1641
imp 1642 89
= 0 0
imp 1644 891
= 216 0
imp 1646 89
all 1647
imp 1648 89
* 0 5
+ 1650 893
* 732 0
* 1652 1
= 1651 1653
imp 1649 1654
imp 1655 89
imp 1645 1656
imp 1657 89
imp 1658 89
imp 229 1659
imp 1660 89
imp 1643 1661
imp 1631 1662
imp 1619 1663
all 1664
all 1665
ind 908
= 1 51
= 1 5
refl 1
law 1670
subst 1669 1 51 1079 1671
spec 220 0 1079
subst 229 51 1 1672 1673
mp 229 1079 1674
intro 1079
mp 1645 1079 1676
spec 181 0 1079
= 2 0
imp 1679 89
all 1680
imp 1681 89
imp 97 229
imp 1649 1683
imp 108 229
imp 225 1685
all 1686
spec 125 51 1079
spec 1687 0 1688
spec 1684 0 1689
mp 1649 1690 1079
spec 92 0 1079
mp 1682 1691 1692
mp 1649 1678 1693
intro 1694
dne 1695
intro 1696
mp 1655 1677 1697
intro 1698
mp 1658 1675 1699
intro 1700
intro 1701
* 51 127
s 1703
= 169 1704
imp 1705 89
all 1706
imp 1707 89
* 1 1704
+ 1709 17
= 364 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1708 1715
imp 1716 89
= 7 1704
imp 1718 89
all 1719
imp 1720 89
+ 1709 5
= 364 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1721 1727
imp 1728 89
imp 1729 104
imp 1717 1730
= 7 919
imp 1732 89
all 1733
imp 1734 89
+ 924 5
= 512 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1735 1741
imp 1742 89
imp 1743 104
imp 1631 1744
all 1745
imp 1237 104
imp 889 1747
all 1748
all 1749
= 690 462
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 460 1755
imp 1756 89
imp 1349 104
imp 1757 1758
all 1759
all 1760
all 1761
spec 630 112 1079
spec 1762 17 1763
spec 1750 0 1764
spec 1746 1 1765
spec 1731 51 1766
mp 1643 1767 1079
mp 944 1768 1079
mp 1668 1702 1769
intro 1770
= 665 1244
imp 1772 89
all 1773
imp 1774 89
+ 1249 112
= 519 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1775 1781
imp 1782 89
= 7 1244
imp 1784 89
all 1785
imp 1786 89
+ 1249 5
= 519 1788
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
imp 1787 1793
imp 1794 89
= 17 1
imp 1795 1796
imp 1783 1797
= 169 1360
imp 1799 89
all 1800
imp 1801 89
+ 1365 17
= 690 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 1802 1808
imp 1809 89
= 7 1360
imp 1811 89
all 1812
imp 1813 89
+ 1365 5
= 690 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1814 1820
imp 1821 89
imp 1822 104
imp 1810 1823
all 1824
= 7 1212
imp 1826 89
all 1827
imp 1828 89
+ 1217 5
= 761 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1829 1835
imp 1836 89
imp 1837 104
imp 1225 1838
all 1839
all 1840
= 750 462
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 460 1846
imp 1847 89
= 750 617
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
imp 616 1853
imp 1854 89
imp 1855 104
imp 1848 1856
all 1857
all 1858
all 1859
spec 630 364 1079
spec 1860 127 1861
spec 1841 0 1862
spec 1825 5 1863
spec 1798 0 1864
mp 1631 1865 1079
mp 932 1866 1079
mp 891 1771 1867
intro 1868
intro 1869
intro 1870
gen 1871
gen 1872
mp 1666 1667 1873
* 561 519
s 1875
= 7 1876
imp 1877 89
all 1878
imp 1879 89
* 1 1876
+ 1881 5
= 690 1882
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 1880 1887
imp 1888 89
imp 1889 89
all 1890
* 168 690
s 1892
= 7 1893
imp 1894 89
all 1895
imp 1896 89
* 1 1893
+ 1898 5
= 761 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1897 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
= 750 318
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
imp 307 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
all 1919
spec 335 512 1079
spec 1920 364 1921
spec 1909 17 1922
= 283 0
imp 1924 890
= 216 561
imp 1926 89
all 1927
imp 1928 89
* 283 17
* 732 5
+ 1930 1931
* 732 283
* 1933 5
= 1932 1934
imp 1929 1935
imp 1936 89
imp 1925 1937
imp 1938 89
imp 1939 89
imp 225 1940
imp 1941 89
= 7 772
imp 1943 89
all 1944
imp 1945 89
+ 777 5
= 519 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1946 1952
imp 1953 89
imp 1954 89
all 1955
imp 699 89
all 1957
imp 1958 89
= 761 318
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 307 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
all 1969
spec 335 364 1079
spec 1970 127 1971
spec 1959 112 1972
= 561 0
= 112 0
imp 1974 1975
= 216 563
imp 1977 89
all 1978
imp 1979 89
* 561 112
+ 1981 830
* 732 561
* 1983 17
= 1982 1984
imp 1980 1985
imp 1986 89
imp 1976 1987
imp 1988 89
imp 1989 89
imp 493 1990
imp 1991 89
imp 817 891
* 127 5
+ 1994 893
* 732 127
* 1996 1
= 1995 1997
imp 827 1998
imp 1999 89
imp 1993 2000
imp 2001 89
imp 2002 89
imp 229 2003
imp 2004 89
= 112 5
imp 1796 89
imp 2006 2007
imp 2008 89
imp 817 2009
* 828 5
+ 2011 893
= 112 2012
* 828 1
= 17 2014
imp 2015 89
imp 2013 2016
imp 2017 89
imp 827 2018
imp 2019 89
imp 2010 2020
imp 2021 89
imp 817 89
= 1 112
refl 17
law 2025
subst 2024 17 2014 1079 2026
* 364 563
= 216 2028
imp 2029 89
all 2030
imp 2031 89
s 512
* 512 2033
= 216 2034
imp 2035 89
all 2036
imp 2037 89
* 2034 5
= 216 2039
imp 2040 89
all 2041
imp 2042 89
imp 229 2043
imp 2038 2044
spec 236 828 1079
spec 2045 1 2046
= 216 512
imp 2048 89
all 2049
imp 2050 89
= 216 1052
imp 2052 89
all 2053
imp 2054 89
imp 229 2055
imp 2051 2056
spec 236 127 1079
spec 2057 561 2058
mp 827 2059 1079
spec 220 127 1079
mp 1980 2060 2061
mp 2032 2047 2062
mp 229 2063 1079
subst 229 2014 17 2027 2064
mp 493 1079 2065
= 0 561
= 0 1
imp 2068 89
imp 229 2069
spec 189 0 1079
spec 2070 561 2071
mp 1980 2072 2061
= 1 563
refl 561
law 2075
subst 2074 561 0 1079 2076
mp 2067 2073 2077
intro 2078
dne 2079
intro 2080
mp 1976 1079 2081
* 563 1
* 732 112
+ 2083 2084
* 732 563
* 2086 112
= 2085 2087
= 1 127
refl 112
law 2090
subst 2089 112 2012 1079 2091
* 2028 17
+ 2093 1931
* 563 2094
+ 2095 893
* 2086 1
= 2096 2097
* 2028 5
* 732 2099
+ 2095 2100
= 2101 1
* 561 561
* 2103 1995
* 1983 2014
* 563 563
* 364 17
+ 2107 1931
* 2106 2108
= 2109 1
* 2103 1997
* 732 364
* 2112 5
* 2106 2113
= 2114 1
* 1 127
* 127 127
* 1 2117
* 127 2117
* 1 2119
+ 2120 2120
+ 2118 2121
+ 2118 2122
+ 2118 2123
+ 2118 2124
+ 2116 2125
+ 2116 2126
* 2086 2099
= 1 2128
= 2128 1
+ 127 127
+ 51 2131
+ 51 2132
+ 2116 2118
* 2133 2134
+ 364 364
+ 51 2136
+ 51 2137
* 5 364
* 364 364
* 5 2140
+ 2139 2141
* 2138 2142
= 2143 1
+ 2116 2124
+ 2134 2145
* 364 2140
* 5 2147
+ 2148 2148
+ 2141 2149
+ 2141 2150
+ 2141 2151
+ 2139 2152
+ 2142 2153
= 2154 1
+ 2118 2145
+ 2116 2156
+ 2141 2153
+ 2139 2158
+ 2139 1
= 2159 2160
+ 2141 2160
+ 2141 1
+ 2139 2163
= 2162 2164
* 512 512
* 17 2166
+ 2167 8
+ 2167 1
+ 5 2169
= 2168 2170
all 2171
spec 34 2118 1079
spec 2172 2116 2173
spec 2165 2124 2174
refl 2157
law 2176
subst 2161 2156 2126 2175 2177
+ 2142 1
= 2179 2164
* 17 512
+ 2181 5
+ 2182 1
+ 2181 8
= 2183 2184
all 2185
spec 23 2116 1079
spec 2186 2118 2187
spec 2180 2145 2188
subst 2155 2157 2127 2178 2189
* 51 2134
* 2132 2134
+ 2191 2192
* 51 2142
* 2137 2142
+ 2194 2195
= 2196 1
+ 2134 2192
+ 2142 2195
= 2199 2179
= 2195 1
+ 2134 2123
spec 2180 2123 2188
* 2131 2134
+ 2191 2204
* 2136 2142
+ 2194 2206
= 2207 1
+ 2134 2204
+ 2142 2206
= 2210 2179
= 2206 1
+ 2118 2120
+ 2213 2213
+ 2141 2148
+ 2215 2215
= 2216 1
+ 2120 2213
+ 2118 2218
+ 2148 2215
+ 2141 2220
= 2221 2163
+ 2148 2163
+ 2148 1
+ 2141 2224
= 2223 2225
* 512 2166
* 17 2227
+ 2228 8
+ 2228 1
+ 5 2230
= 2229 2231
all 2232
spec 34 2120 1079
spec 2233 2118 2234
spec 2226 2120 2235
refl 2219
law 2237
subst 2222 2218 2122 2236 2238
+ 2215 1
= 2240 2225
+ 2167 5
+ 2242 1
= 2243 2168
all 2244
spec 23 2118 1079
spec 2245 2120 2246
spec 2241 2213 2247
subst 2217 2219 2123 2239 2248
* 127 2134
+ 2250 2250
* 364 2142
+ 2252 2252
= 2253 1
+ 2213 2250
+ 2215 2252
= 2256 2240
= 2252 1
* 127 2116
* 127 2118
+ 2259 2260
* 364 2139
* 364 2141
+ 2262 2263
= 2264 1
+ 2118 2260
+ 2141 2263
= 2267 2163
= 2263 1
* 2116 2117
* 2139 1
* 364 1
* 5 2272
= 2271 2273
spec 86 1 1079
spec 85 127 2275
spec 2274 2117 2276
* 127 1
* 2278 2117
* 364 5
* 2280 2140
* 1 2140
= 2281 2282
* 1 364
= 2272 2284
spec 66 127 1079
spec 2285 1 2286
refl 2279
law 2288
subst 2283 2278 2116 2287 2289
= 1 2281
* 2280 1
* 364 59
= 2292 2293
* 1052 1
* 512 59
= 2295 2296
all 2297
spec 86 127 1079
spec 2298 1 2299
spec 2294 2117 2300
subst 2291 2279 2260 2301 2289
subst 2269 2279 2270 2290 2302
subst 2269 2270 2120 2277 2303
refl 2266
law 2305
subst 2268 2260 2120 2304 2306
+ 1 2263
= 2264 2308
= 2262 1
* 2116 127
spec 2274 127 2276
* 2278 127
* 2280 364
= 2314 2284
refl 2313
law 2316
subst 2315 2278 2116 2287 2317
= 1 2314
spec 2294 127 2300
subst 2319 2313 2259 2320 2317
subst 2310 2313 2311 2318 2321
subst 2310 2311 2118 2312 2322
refl 2261
law 2324
subst 2309 2259 2118 2323 2325
subst 2265 2266 2213 2307 2326
* 364 2160
+ 2262 2272
= 2328 2329
* 512 8
* 512 1
+ 1052 2332
= 2331 2333
all 2334
spec 74 127 1079
spec 2335 2116 2336
spec 2330 2118 2337
subst 2258 2261 2213 2327 2338
refl 2255
law 2340
subst 2257 2250 2213 2339 2341
+ 1 2252
= 2253 2343
refl 2251
law 2345
subst 2344 2250 2213 2339 2346
subst 2254 2255 2214 2342 2347
* 2136 1
+ 2272 2272
= 2349 2350
+ 512 5
* 2352 1
+ 2332 59
= 2353 2354
all 2355
spec 80 127 1079
spec 2356 127 2357
spec 2351 2134 2358
subst 2212 2251 2214 2348 2359
subst 2212 2214 2123 2249 2360
refl 2209
law 2362
subst 2211 2204 2123 2361 2363
+ 1 2206
= 2207 2365
= 2194 1
* 51 2116
* 51 2118
+ 2368 2369
* 51 2139
* 51 2141
+ 2371 2372
= 2373 1
+ 2116 2369
+ 2139 2372
= 2376 2160
spec 56 2118 1079
refl 2375
law 2379
subst 2377 2369 2118 2378 2380
+ 1 2372
= 2373 2382
spec 56 2116 1079
refl 2370
law 2385
subst 2383 2368 2116 2384 2386
subst 2374 2375 2134 2381 2387
* 51 2160
+ 2371 55
= 2389 2390
* 51 8
+ 734 55
= 2392 2393
all 2394
spec 74 51 1079
spec 2395 2116 2396
spec 2391 2118 2397
subst 2367 2370 2134 2388 2398
refl 2205
law 2400
subst 2366 2191 2134 2399 2401
subst 2208 2209 2202 2364 2402
* 2137 1
+ 55 2349
= 2404 2405
+ 51 5
* 2407 1
+ 55 59
= 2408 2409
all 2410
spec 80 51 1079
spec 2411 2131 2412
spec 2406 2134 2413
subst 2201 2205 2202 2403 2414
subst 2201 2202 2145 2203 2415
refl 2198
law 2417
subst 2200 2192 2145 2416 2418
+ 1 2195
= 2196 2420
refl 2193
law 2422
subst 2421 2191 2134 2399 2423
subst 2197 2198 2146 2419 2424
* 2138 1
+ 55 2404
= 2426 2427
spec 2411 2132 2412
spec 2428 2134 2429
subst 2144 2193 2146 2425 2430
subst 2144 2146 2127 2190 2431
* 2133 2014
* 2138 2099
= 2434 2426
= 2099 1
+ 127 2117
* 2437 1
+ 364 2140
* 2439 5
= 2440 1
* 2117 1
+ 2278 2442
* 2140 5
+ 2280 2444
= 2445 1
+ 2116 2442
+ 2139 2444
= 2448 2160
= 2444 1
* 127 2278
* 364 2280
= 2452 2272
refl 2451
law 2454
subst 2453 2278 2116 2287 2455
* 2140 1
* 364 2272
= 2457 2458
spec 2298 127 2299
spec 2459 1 2460
subst 2450 2451 2259 2456 2461
subst 2450 2259 2118 2323 2462
refl 2447
law 2464
subst 2449 2442 2118 2463 2465
+ 1 2444
= 2445 2467
refl 2443
law 2469
subst 2468 2278 2116 2287 2470
subst 2446 2447 2134 2466 2471
* 2439 1
+ 2272 2457
= 2473 2474
spec 2356 2117 2357
spec 2475 1 2476
subst 2441 2443 2134 2472 2477
= 2099 64
= 2028 1
+ 51 127
* 127 2481
+ 51 364
* 364 2483
= 2484 1
* 127 51
+ 2486 2117
* 364 51
+ 2488 2140
+ 1 2140
= 2489 2490
spec 53 127 1079
refl 2487
law 2493
subst 2491 2486 127 2492 2494
* 364 216
+ 2488 2272
= 2496 2497
spec 2335 51 2336
spec 2498 127 2499
subst 2485 2487 2437 2495 2500
= 2028 2272
= 563 1
+ 127 51
+ 364 1
+ 1 364
= 2505 2506
spec 15 127 1079
spec 2507 51 2508
+ 364 51
= 1 2510
= 2510 1
+ 127 0
s 2513
+ 364 0
s 2515
= 2516 193
add0 127
law 2518
refl 2514
law 2520
subst 2517 2513 127 2519 2521
addS 127 0
law 2523
subst 2512 2514 561 2522 2524
refl 2504
law 2526
subst 2511 2504 561 2525 2527
subst 2503 2504 2481 2509 2528
refl 828
law 2530
subst 2502 561 2481 2529 2531
subst 2480 2482 2437 2501 2532
refl 2014
law 2534
subst 2479 828 2437 2533 2535
subst 2436 2438 2134 2478 2536
refl 2433
law 2538
subst 2435 2014 2134 2537 2539
* 1 2099
= 2128 2541
= 2086 1
+ 51 51
* 2544 2481
* 2544 2483
= 2546 1
+ 2481 2481
+ 2483 2483
= 2549 1
+ 127 2481
+ 51 2551
+ 364 2483
+ 51 2553
= 2554 216
+ 364 216
+ 51 2505
= 2556 2557
+ 512 8
+ 512 1
+ 5 2560
= 2559 2561
all 2562
spec 34 127 1079
spec 2563 51 2564
spec 2558 127 2565
refl 2552
law 2567
subst 2555 2551 2132 2566 2568
+ 2483 1
= 2570 2557
+ 2407 1
+ 51 8
= 2572 2573
all 2574
spec 23 51 1079
spec 2575 127 2576
spec 2571 2481 2577
subst 2550 2552 2133 2569 2578
* 51 2481
+ 2580 2580
* 51 2483
+ 2582 2582
= 2583 1
+ 2481 2580
+ 2483 2582
= 2586 2570
= 2582 1
* 51 51
+ 2589 1703
+ 2589 918
= 2591 1
+ 51 1703
+ 51 918
= 2594 216
spec 56 127 1079
refl 2593
law 2597
subst 2595 1703 127 2596 2598
+ 1 918
= 2591 2600
spec 56 51 1079
refl 2590
law 2603
subst 2601 2589 51 2602 2604
subst 2592 2593 2481 2599 2605
* 51 216
+ 2589 55
= 2607 2608
spec 2395 51 2396
spec 2609 127 2610
subst 2588 2590 2481 2606 2611
refl 2585
law 2613
subst 2587 2580 2481 2612 2614
+ 1 2582
= 2583 2616
refl 2581
law 2618
subst 2617 2580 2481 2612 2619
subst 2584 2585 2548 2615 2620
* 2544 1
+ 55 55
= 2622 2623
spec 2411 51 2412
spec 2624 2481 2625
subst 2547 2581 2548 2621 2626
subst 2547 2548 2133 2579 2627
* 2544 561
* 2544 563
= 2630 2622
refl 2629
law 2632
subst 2631 561 2481 2529 2633
* 1 563
= 2086 2635
= 1 2544
= 2544 1
+ 51 0
s 2639
= 2640 193
add0 51
law 2642
refl 2640
law 2644
subst 2641 2639 51 2643 2645
addS 51 0
law 2647
subst 2638 2640 732 2646 2648
refl 2544
law 2650
subst 2637 2544 732 2649 2651
refl 1983
law 2653
subst 2636 732 2544 2652 2654
subst 2543 2629 2545 2634 2655
subst 2543 2545 2133 2628 2656
refl 2105
law 2658
subst 2542 1983 2133 2657 2659
subst 2130 2433 2135 2540 2660
subst 2130 2135 2127 2432 2661
subst 2129 2105 2127 2662 2659
+ 127 2437
+ 51 2664
+ 2116 2116
* 2665 2666
+ 364 2439
+ 51 2668
+ 2139 2139
* 2669 2670
= 2671 1
+ 2666 2125
+ 2670 1
+ 2139 2160
= 2674 2675
spec 2186 2116 2187
spec 2676 2125 2677
* 51 2666
* 2664 2666
+ 2679 2680
* 51 2670
* 2668 2670
+ 2682 2683
= 2684 1
+ 2666 2680
+ 2670 2683
= 2687 2674
= 2683 1
+ 2118 2118
+ 2690 2123
+ 2141 2141
+ 2692 1
+ 2141 2163
= 2693 2694
spec 2245 2118 2246
spec 2695 2123 2696
* 127 2666
* 2437 2666
+ 2698 2699
* 364 2670
* 2439 2670
+ 2701 2702
= 2703 1
+ 2690 2699
+ 2692 2702
= 2706 2693
= 2702 1
+ 2690 2121
spec 2695 2121 2696
* 2117 2666
+ 2698 2711
* 2140 2670
+ 2701 2713
= 2714 1
+ 2690 2711
+ 2692 2713
= 2717 2693
= 2713 1
* 2117 2116
+ 2720 2720
* 2140 2139
+ 2722 2722
= 2723 1
+ 2120 2720
+ 2148 2722
= 2726 2224
= 2722 1
* 127 2259
* 364 2262
= 2730 2272
refl 2729
law 2732
subst 2731 2259 2118 2323 2733
spec 2459 2116 2460
subst 2728 2729 2260 2734 2735
subst 2728 2260 2120 2304 2736
refl 2725
law 2738
subst 2727 2720 2120 2737 2739
+ 1 2722
= 2723 2741
refl 2721
law 2743
subst 2742 2720 2120 2737 2744
subst 2724 2725 2121 2740 2745
* 2140 2160
+ 2722 2457
= 2747 2748
* 2166 8
* 2166 5
* 2166 1
+ 2751 2752
= 2750 2753
all 2754
spec 74 2117 1079
spec 2755 2116 2756
spec 2749 2116 2757
subst 2719 2721 2121 2746 2758
refl 2716
law 2760
subst 2718 2711 2121 2759 2761
+ 1 2713
= 2714 2763
= 2701 1
+ 2259 2259
+ 2262 2262
= 2767 1
+ 2118 2259
+ 2141 2262
= 2770 2163
refl 2769
law 2772
subst 2771 2259 2118 2323 2773
+ 1 2262
= 2767 2775
refl 2766
law 2777
subst 2776 2259 2118 2323 2778
subst 2768 2769 2690 2774 2779
spec 2330 2116 2337
subst 2765 2766 2690 2780 2781
refl 2712
law 2783
subst 2764 2698 2690 2782 2784
subst 2715 2716 2709 2762 2785
spec 2475 2666 2476
subst 2708 2712 2709 2786 2787
subst 2708 2709 2123 2710 2788
refl 2705
law 2790
subst 2707 2699 2123 2789 2791
+ 1 2702
= 2703 2793
refl 2700
law 2795
subst 2794 2698 2690 2782 2796
subst 2704 2705 2691 2792 2797
* 2668 1
+ 2272 2473
= 2799 2800
spec 2356 2437 2357
spec 2801 2666 2802
subst 2689 2700 2691 2798 2803
subst 2689 2691 2125 2697 2804
refl 2686
law 2806
subst 2688 2680 2125 2805 2807
+ 1 2683
= 2684 2809
= 2682 1
+ 2368 2368
+ 2371 2371
= 2813 1
+ 2116 2368
+ 2139 2371
= 2816 2160
refl 2815
law 2818
subst 2817 2368 2116 2384 2819
+ 1 2371
= 2813 2821
refl 2812
law 2823
subst 2822 2368 2116 2384 2824
subst 2814 2815 2666 2820 2825
spec 2391 2116 2397
subst 2811 2812 2666 2826 2827
refl 2681
law 2829
subst 2810 2679 2666 2828 2830
subst 2685 2686 2673 2808 2831
* 2669 1
+ 55 2799
= 2833 2834
spec 2411 2664 2412
spec 2835 2666 2836
subst 2672 2681 2673 2832 2837
subst 2672 2673 2127 2678 2838
* 2665 1997
* 2669 2113
= 2841 2833
= 2113 1
* 2131 1
* 2136 5
= 2845 1
+ 2278 2278
+ 2280 2280
= 2848 1
+ 2116 2278
+ 2139 2280
= 2851 2160
refl 2850
law 2853
subst 2852 2278 2116 2287 2854
+ 1 2280
= 2848 2856
refl 2847
law 2858
subst 2857 2278 2116 2287 2859
subst 2849 2850 2666 2855 2860
spec 2351 1 2358
subst 2846 2847 2666 2861 2862
= 2113 64
= 2112 1
* 2544 127
* 2544 364
= 2867 1
+ 1703 1703
+ 918 918
= 2870 1
+ 127 1703
+ 364 918
= 2873 2505
refl 2872
law 2875
subst 2874 1703 127 2596 2876
= 2870 2600
refl 2869
law 2879
subst 2878 1703 127 2596 2880
subst 2871 2872 2131 2877 2881
spec 2624 127 2625
subst 2868 2869 2131 2882 2883
= 2112 2284
refl 1996
law 2886
subst 2885 732 2544 2652 2887
subst 2865 2866 2131 2884 2888
refl 1997
law 2890
subst 2864 1996 2131 2889 2891
subst 2843 2844 2666 2863 2892
refl 2840
law 2894
subst 2842 1997 2666 2893 2895
* 1 2113
= 2114 2897
= 2106 1
* 2481 2481
* 2483 2483
= 2901 1
+ 2481 2437
spec 2571 2437 2577
+ 2580 2482
+ 2582 2484
= 2906 1
+ 2481 2482
+ 2483 2484
= 2909 2570
refl 2908
law 2911
subst 2910 2482 2437 2501 2912
+ 1 2484
= 2906 2914
refl 2905
law 2916
subst 2915 2580 2481 2612 2917
subst 2907 2908 2903 2913 2918
* 2483 1
+ 55 2272
= 2920 2921
spec 2411 127 2412
spec 2922 2481 2923
subst 2902 2905 2903 2919 2924
subst 2902 2903 2665 2904 2925
* 2481 561
* 2483 563
= 2928 2920
refl 2927
law 2930
subst 2929 561 2481 2529 2931
= 2106 2635
refl 2103
law 2934
subst 2933 561 2481 2529 2935
subst 2899 2927 2900 2932 2936
subst 2899 2900 2665 2926 2937
refl 2111
law 2939
subst 2898 2103 2665 2938 2940
subst 2115 2840 2667 2896 2941
subst 2115 2667 2127 2839 2942
subst 2115 2127 2105 2663 2943
* 2106 1
= 2109 2945
mp 827 1079 1079
refl 2104
law 2948
subst 2946 1995 1997 2947 2949
subst 2110 2111 2105 2944 2950
* 5 127
* 5 2117
* 5 2119
+ 2953 2954
+ 2953 2955
+ 2952 2956
+ 2118 2957
+ 2118 2958
+ 2116 2959
+ 2116 2960
+ 2116 2961
+ 2116 2962
+ 1 2963
+ 1 2964
= 1 2109
+ 1 2952
+ 1 2967
* 2665 2968
* 17 364
+ 5 2970
+ 5 2971
* 2669 2972
= 2973 1
+ 2118 2956
+ 2118 2975
+ 2116 2976
+ 2116 2977
+ 2116 2978
+ 2116 2979
+ 2968 2980
* 17 2140
* 17 2147
+ 2982 2983
+ 2982 2984
+ 2141 2985
+ 2141 2986
+ 2139 2987
+ 2139 2988
+ 2139 2989
+ 2139 2990
+ 2972 2991
= 2992 1
+ 2967 2980
+ 1 2994
+ 2971 2991
+ 5 2996
= 2997 8
= 2996 1
+ 2952 2980
+ 1 3000
+ 2970 2991
+ 5 3002
= 3003 8
= 3002 1
+ 2952 2979
+ 2116 3006
+ 2970 2990
+ 2139 3008
= 3009 2160
= 3008 1
+ 2952 2978
+ 2116 3012
+ 2970 2989
+ 2139 3014
= 3015 2160
= 3014 1
+ 2952 2977
+ 2116 3018
+ 2970 2988
+ 2139 3020
= 3021 2160
= 3020 1
+ 2952 2976
+ 2116 3024
+ 2970 2987
+ 2139 3026
= 3027 2160
= 3026 1
+ 2952 2975
+ 2118 3030
+ 2970 2986
+ 2141 3032
= 3033 2163
+ 2970 2163
+ 2970 1
+ 2141 3036
= 3035 3037
* 112 512
+ 3039 8
+ 3039 1
+ 5 3041
= 3040 3042
all 3043
spec 34 2952 1079
spec 3044 2118 3045
spec 3038 2956 3046
refl 3031
law 3048
subst 3034 3030 2958 3047 3049
spec 3038 2975 3046
subst 3029 3031 2959 3050 3051
refl 3025
law 3053
subst 3028 3024 2959 3052 3054
+ 2970 2160
+ 2139 3036
= 3056 3057
spec 3044 2116 3045
spec 3058 2976 3059
subst 3023 3025 2960 3055 3060
refl 3019
law 3062
subst 3022 3018 2960 3061 3063
spec 3058 2977 3059
subst 3017 3019 2961 3064 3065
refl 3013
law 3067
subst 3016 3012 2961 3066 3068
spec 3058 2978 3059
subst 3011 3013 2962 3069 3070
refl 3007
law 3072
subst 3010 3006 2962 3071 3073
spec 3058 2979 3059
subst 3005 3007 2963 3074 3075
refl 3001
law 3077
subst 3004 3000 2963 3076 3078
+ 2971 1
+ 5 3036
= 3080 3081
spec 23 1 1079
spec 22 2952 3083
spec 3082 2980 3084
subst 2999 3001 2964 3079 3085
refl 2995
law 3087
subst 2998 2994 2964 3086 3088
+ 2972 1
+ 5 3080
= 3090 3091
spec 22 2967 3083
spec 3092 2980 3093
subst 2993 2995 2965 3089 3094
* 51 2968
* 2664 2968
+ 3096 3097
* 51 2972
* 2668 2972
+ 3099 3100
= 3101 1
+ 2968 3097
+ 2972 3100
= 3104 3090
= 3100 1
+ 2116 2953
+ 2116 3107
+ 2118 2955
+ 2118 3109
+ 2116 3110
+ 2116 3111
+ 3108 3112
+ 2139 2982
+ 2139 3114
+ 2141 2984
+ 2141 3116
+ 2139 3117
+ 2139 3118
+ 3115 3119
= 3120 1
+ 3107 3112
+ 2116 3122
+ 3114 3119
+ 2139 3124
= 3125 2160
= 3124 1
+ 2953 3112
+ 2116 3128
+ 2982 3119
+ 2139 3130
= 3131 2160
= 3130 1
+ 2953 3111
+ 2116 3134
+ 2982 3118
+ 2139 3136
= 3137 2160
= 3136 1
+ 2953 3110
+ 2116 3140
+ 2982 3117
+ 2139 3142
= 3143 2160
= 3142 1
+ 2953 3109
+ 2118 3146
+ 2982 3116
+ 2141 3148
= 3149 2163
+ 2982 2163
+ 2982 1
+ 2141 3152
= 3151 3153
* 112 2166
+ 3155 8
+ 3155 1
+ 5 3157
= 3156 3158
all 3159
spec 34 2953 1079
spec 3160 2118 3161
spec 3154 2955 3162
refl 3147
law 3164
subst 3150 3146 2975 3163 3165
spec 3154 3109 3162
subst 3145 3147 2976 3166 3167
refl 3141
law 3169
subst 3144 3140 2976 3168 3170
+ 2982 2160
+ 2139 3152
= 3172 3173
spec 3160 2116 3161
spec 3174 3110 3175
subst 3139 3141 2977 3171 3176
refl 3135
law 3178
subst 3138 3134 2977 3177 3179
spec 3174 3111 3175
subst 3133 3135 2978 3180 3181
refl 3129
law 3183
subst 3132 3128 2978 3182 3184
+ 3114 1
= 3186 3173
spec 2186 2953 2187
spec 3187 3112 3188
subst 3127 3129 2979 3185 3189
refl 3123
law 3191
subst 3126 3122 2979 3190 3192
+ 3115 1
+ 2139 3186
= 3194 3195
spec 2186 3107 2187
spec 3196 3112 3197
subst 3121 3123 2980 3193 3198
* 127 2968
* 2437 2968
+ 3200 3201
* 364 2972
* 2439 2972
+ 3203 3204
= 3205 1
+ 3108 3201
+ 3115 3204
= 3208 3194
= 3204 1
+ 2118 2954
+ 2118 3211
+ 3108 3212
+ 2141 2983
+ 2141 3214
+ 3115 3215
= 3216 1
+ 3107 3212
+ 2116 3218
+ 3114 3215
+ 2139 3220
= 3221 2160
= 3220 1
+ 2953 3212
+ 2116 3224
+ 2982 3215
+ 2139 3226
= 3227 2160
= 3226 1
+ 2953 3211
+ 2118 3230
+ 2982 3214
+ 2141 3232
= 3233 2163
spec 3154 2954 3162
refl 3231
law 3236
subst 3234 3230 3109 3235 3237
spec 3154 3211 3162
subst 3229 3231 3110 3238 3239
refl 3225
law 3241
subst 3228 3224 3110 3240 3242
spec 3187 3212 3188
subst 3223 3225 3111 3243 3244
refl 3219
law 3246
subst 3222 3218 3111 3245 3247
spec 3196 3212 3197
subst 3217 3219 3112 3248 3249
* 2117 2968
+ 3200 3251
* 2140 2972
+ 3203 3253
= 3254 1
+ 3108 3251
+ 3115 3253
= 3257 3194
= 3253 1
* 2117 2967
+ 2442 3260
* 2140 2971
+ 2444 3262
= 3263 1
+ 2118 3260
+ 2141 3262
= 3266 2163
= 3262 1
* 2117 2952
+ 2442 3269
* 2140 2970
+ 2444 3271
= 3272 1
+ 2118 3269
+ 2141 3271
= 3275 2163
= 3271 1
* 127 2953
* 364 2982
= 3279 1
* 2952 2117
* 2970 1
* 17 2272
= 3282 3283
* 148 1
* 112 59
= 3285 3286
all 3287
spec 86 5 1079
spec 3288 127 3289
spec 3284 2117 3290
* 1994 2117
* 2107 2140
= 3293 2282
spec 2285 5 2286
refl 3292
law 3296
subst 3294 1994 2952 3295 3297
= 1 3293
* 2107 1
* 364 70
= 3300 3301
spec 2298 5 2299
spec 3302 2117 3303
subst 3299 3292 3278 3304 3297
subst 3280 3292 3281 3298 3305
subst 3280 3281 2954 3291 3306
* 127 2952
* 127 3308
* 364 2970
* 364 3310
= 3311 2272
= 3310 1
* 2952 127
spec 3284 127 3290
* 1994 127
* 2107 364
= 3317 2284
refl 3316
law 3319
subst 3318 1994 2952 3295 3320
= 1 3317
spec 3302 127 3303
subst 3322 3316 3308 3323 3320
subst 3313 3316 3314 3321 3324
subst 3313 3314 2953 3315 3325
refl 3309
law 3327
subst 3312 3308 2953 3326 3328
spec 2459 2952 2460
subst 3277 3309 3278 3329 3330
subst 3277 3278 2954 3307 3331
refl 3274
law 3333
subst 3276 3269 2954 3332 3334
+ 1 3271
= 3272 3336
refl 3270
law 3338
subst 3337 2442 2118 2463 3339
subst 3273 3274 3211 3335 3340
* 2140 8
+ 2444 2457
= 3342 3343
spec 2755 1 2756
spec 3344 2952 3345
subst 3268 3270 3211 3341 3346
refl 3265
law 3348
subst 3267 3260 3211 3347 3349
+ 1 3262
= 3263 3351
refl 3261
law 3353
subst 3352 2442 2118 2463 3354
subst 3264 3265 3212 3350 3355
spec 3344 2967 3345
subst 3259 3261 3212 3356 3357
refl 3256
law 3359
subst 3258 3251 3212 3358 3360
+ 1 3253
= 3254 3362
= 3203 1
* 127 2967
+ 2278 3365
* 364 2971
+ 2280 3367
= 3368 1
+ 2116 3365
+ 2139 3367
= 3371 2160
= 3367 1
+ 2278 3308
+ 2280 3310
= 3375 1
+ 2116 3308
+ 2139 3310
= 3378 2160
refl 3377
law 3380
subst 3379 3308 2953 3326 3381
+ 1 3310
= 3375 3383
refl 3374
law 3385
subst 3384 2278 2116 2287 3386
subst 3376 3377 3107 3382 3387
* 364 8
+ 2280 2272
= 3389 3390
spec 2335 1 2336
spec 3391 2952 3392
subst 3373 3374 3107 3388 3393
refl 3370
law 3395
subst 3372 3365 3107 3394 3396
+ 1 3367
= 3368 3398
refl 3366
law 3400
subst 3399 2278 2116 2287 3401
subst 3369 3370 3108 3397 3402
spec 3391 2967 3392
subst 3364 3366 3108 3403 3404
refl 3252
law 3406
subst 3363 3200 3108 3405 3407
subst 3255 3256 3213 3361 3408
spec 2475 2968 2476
subst 3210 3252 3213 3409 3410
subst 3210 3213 3112 3250 3411
refl 3207
law 3413
subst 3209 3201 3112 3412 3414
+ 1 3204
= 3205 3416
refl 3202
law 3418
subst 3417 3200 3108 3405 3419
subst 3206 3207 3113 3415 3420
spec 2801 2968 2802
subst 3106 3202 3113 3421 3422
subst 3106 3113 2980 3199 3423
refl 3103
law 3425
subst 3105 3097 2980 3424 3426
+ 1 3100
= 3101 3428
= 3099 1
* 51 2967
+ 55 3431
* 51 2971
+ 734 3433
= 3434 1
+ 1 3431
+ 5 3433
= 3437 8
= 3433 1
* 51 2952
+ 55 3440
* 51 2970
+ 734 3442
= 3443 1
+ 1 3440
+ 5 3442
= 3446 8
spec 56 2952 1079
refl 3445
law 3449
subst 3447 3440 2952 3448 3450
+ 1 3442
= 3443 3452
spec 56 1 1079
refl 3441
law 3455
subst 3453 55 1 3454 3456
subst 3444 3445 2967 3451 3457
spec 2395 1 2396
spec 2394 2952 3459
subst 3439 3441 2967 3458 3460
refl 3436
law 3462
subst 3438 3431 2967 3461 3463
+ 1 3433
= 3434 3465
refl 3432
law 3467
subst 3466 55 1 3454 3468
subst 3435 3436 2968 3464 3469
spec 2394 2967 3459
subst 3430 3432 2968 3470 3471
refl 3098
law 3473
subst 3429 3096 2968 3472 3474
subst 3102 3103 2981 3427 3475
spec 2835 2968 2836
subst 2974 3098 2981 3476 3477
subst 2974 2981 2965 3095 3478
* 2665 1995
* 2669 2108
= 3481 2833
= 2108 1
+ 1 1
+ 2952 3484
+ 5 5
+ 2970 3486
= 3487 1
+ 2952 1
+ 1 3489
+ 2970 5
+ 5 3491
= 3492 8
+ 1 2970
= 3036 3494
spec 15 2952 1079
spec 3495 1 3496
refl 3490
law 3498
subst 3493 3489 2967 3497 3499
+ 2970 8
= 3501 3081
spec 3044 1 3045
spec 3502 1 3503
subst 3488 3490 2968 3500 3504
+ 2952 893
+ 2970 1931
= 3507 3036
= 1931 1
* 2544 5
= 3510 1
+ 734 734
= 3512 1
+ 1 55
+ 5 734
= 3515 8
refl 3514
law 3517
subst 3516 55 1 3454 3518
+ 1 734
= 3512 3520
refl 2623
law 3522
subst 3521 55 1 3454 3523
subst 3513 3514 3484 3519 3524
spec 2624 1 2625
subst 3511 2623 3484 3525 3526
= 1931 64
refl 893
law 3529
subst 3528 732 2544 2652 3530
subst 3509 2622 3484 3527 3531
refl 3506
law 3533
subst 3508 893 3484 3532 3534
+ 1 1931
= 2108 3536
refl 1995
law 3538
subst 3537 1994 2952 3295 3539
subst 3483 3506 3485 3535 3540
subst 3483 3485 2968 3505 3541
refl 3480
law 3543
subst 3482 1995 2968 3542 3544
* 1 2108
= 2109 3546
subst 3547 2103 2665 2938 2949
subst 2110 3480 2969 3545 3548
subst 2110 2969 2965 3479 3549
subst 2966 2104 2965 3550 2949
+ 2116 2957
+ 2116 3552
+ 1 3553
+ 1 3554
+ 2116 2690
+ 2116 3556
+ 3555 3557
+ 2970 2985
+ 2139 3559
+ 2139 3560
+ 5 3561
+ 5 3562
+ 2139 2692
+ 2139 3564
+ 3563 3565
= 3566 1
+ 3554 3557
+ 1 3568
+ 3562 3565
+ 5 3570
= 3571 8
= 3570 1
+ 3553 3557
+ 1 3574
+ 3561 3565
+ 5 3576
= 3577 8
= 3576 1
+ 3552 3557
+ 2116 3580
+ 3560 3565
+ 2139 3582
= 3583 2160
= 3582 1
+ 2957 3557
+ 2116 3586
+ 3559 3565
+ 2139 3588
= 3589 2160
= 3588 1
+ 2956 3557
+ 2952 3592
+ 2985 3565
+ 2970 3594
= 3595 3036
= 3594 1
+ 2955 3557
+ 2953 3598
+ 2984 3565
+ 2982 3600
= 3601 3152
= 3600 1
+ 2116 3212
+ 2116 3604
+ 2953 3605
+ 2139 3215
+ 2139 3607
+ 2982 3608
= 3609 1
+ 2953 3604
+ 2116 3611
+ 2982 3607
+ 2139 3613
= 3614 2160
= 3613 1
spec 3174 3212 3175
subst 3616 3225 3111 3243 3617
refl 3612
law 3619
subst 3615 3611 3111 3618 3620
spec 3174 3604 3175
subst 3610 3612 3112 3621 3622
+ 2954 3557
+ 2953 3624
+ 2983 3565
+ 2982 3626
= 3627 3152
= 3626 1
+ 2954 3556
+ 2116 3630
+ 2983 3564
+ 2139 3632
= 3633 2160
= 3632 1
+ 2954 2690
+ 2116 3636
+ 2983 2692
+ 2139 3638
= 3639 2160
= 3638 1
+ 2954 2118
+ 2118 3642
+ 2983 2141
+ 2141 3644
= 3645 2163
+ 2983 1
+ 1 2983
= 3647 3648
spec 15 2954 1079
spec 3649 2118 3650
refl 3643
law 3652
subst 3646 3642 3211 3651 3653
+ 2983 2163
+ 2141 3647
= 3655 3656
* 112 2227
+ 3658 8
+ 3658 1
+ 5 3660
= 3659 3661
all 3662
spec 34 2954 1079
spec 3663 2118 3664
spec 3657 2118 3665
subst 3641 3643 3212 3654 3666
refl 3637
law 3668
subst 3640 3636 3212 3667 3669
+ 2983 2160
+ 2139 3647
= 3671 3672
spec 3663 2116 3664
spec 3673 2690 3674
subst 3635 3637 3604 3670 3675
refl 3631
law 3677
subst 3634 3630 3604 3676 3678
spec 3673 3556 3674
subst 3629 3631 3605 3679 3680
refl 3625
law 3682
subst 3628 3624 3605 3681 3683
+ 2984 1
+ 2982 3647
= 3685 3686
+ 3155 5
+ 3688 1
= 3689 3156
all 3690
spec 23 2953 1079
spec 3691 2954 3692
spec 3687 3557 3693
subst 3603 3625 3606 3684 3694
subst 3603 3606 3112 3623 3695
refl 3599
law 3697
subst 3602 3598 3112 3696 3698
+ 2985 1
+ 2982 3685
= 3700 3701
spec 3691 2955 3692
spec 3702 3557 3703
subst 3597 3599 3128 3699 3704
subst 3597 3128 2978 3182 3705
refl 3593
law 3707
subst 3596 3592 2978 3706 3708
+ 3559 1
+ 2970 3700
= 3710 3711
+ 3039 5
+ 3713 1
= 3714 3040
all 3715
spec 23 2952 1079
spec 3716 2956 3717
spec 3712 3557 3718
subst 3591 3593 3012 3709 3719
subst 3591 3012 2961 3066 3720
refl 3587
law 3722
subst 3590 3586 2961 3721 3723
+ 3560 1
+ 2139 3710
= 3725 3726
spec 2186 2957 2187
spec 3727 3557 3728
subst 3585 3587 2962 3724 3729
refl 3581
law 3731
subst 3584 3580 2962 3730 3732
+ 3561 1
+ 2139 3725
= 3734 3735
spec 2186 3552 2187
spec 3736 3557 3737
subst 3579 3581 2963 3733 3738
refl 3575
law 3740
subst 3578 3574 2963 3739 3741
+ 3562 1
+ 5 3734
= 3743 3744
spec 22 3553 3083
spec 3745 3557 3746
subst 3573 3575 2964 3742 3747
refl 3569
law 3749
subst 3572 3568 2964 3748 3750
+ 3563 1
+ 5 3743
= 3752 3753
spec 22 3554 3083
spec 3754 3557 3755
subst 3567 3569 2965 3751 3756
* 732 2014
+ 3555 3758
+ 3563 2100
= 3760 3752
= 2100 1
* 2544 2134
* 2544 2142
= 3764 1
+ 2134 2134
+ 2142 2142
= 3767 1
+ 2118 2134
+ 2116 3769
+ 2141 2142
+ 2139 3771
= 3772 2160
spec 2165 2118 2174
refl 3770
law 3775
subst 3773 3769 3556 3774 3776
spec 2180 2134 2188
subst 3768 3770 3557 3777 3778
+ 2191 2191
+ 2194 2194
= 3781 1
+ 2134 2191
+ 2142 2194
= 3784 2179
refl 3783
law 3786
subst 3785 2191 2134 2399 3787
+ 1 2194
= 3781 3789
refl 3780
law 3791
subst 3790 2191 2134 2399 3792
subst 3782 3783 3766 3788 3793
spec 2624 2134 2625
subst 3765 3780 3766 3794 3795
subst 3765 3766 3557 3779 3796
* 2544 2014
* 2544 2099
= 3799 2622
refl 3798
law 3801
subst 3800 2014 2134 2537 3802
= 2100 2541
refl 3758
law 3805
subst 3804 732 2544 2652 3806
subst 3762 3798 3763 3803 3807
subst 3762 3763 3557 3797 3808
refl 3759
law 3810
subst 3761 3758 3557 3809 3811
+ 1 2100
= 2101 3813
* 561 2012
= 2095 1
+ 2952 2953
+ 1 3817
+ 1 3818
* 2481 3819
+ 2970 2982
+ 5 3821
+ 5 3822
* 2483 3823
= 3824 1
+ 2116 2955
+ 2116 3826
+ 3819 3827
+ 2139 2984
+ 2139 3829
+ 3823 3830
= 3831 1
+ 3818 3827
+ 1 3833
+ 3822 3830
+ 5 3835
= 3836 8
= 3835 1
+ 3817 3827
+ 1 3839
+ 3821 3830
+ 5 3841
= 3842 8
= 3841 1
+ 2116 2956
+ 2116 3845
+ 2952 3846
+ 2139 2985
+ 2139 3848
+ 2970 3849
= 3850 1
+ 2952 3845
+ 2116 3852
+ 2970 3848
+ 2139 3854
= 3855 2160
spec 3058 2956 3059
refl 3853
law 3858
subst 3856 3852 3552 3857 3859
spec 3058 3845 3059
subst 3851 3853 3553 3860 3861
+ 2953 3827
+ 2952 3863
+ 2982 3830
+ 2970 3865
= 3866 3036
= 3865 1
+ 2953 3826
+ 2116 3869
+ 2982 3829
+ 2139 3871
= 3872 2160
spec 3174 2955 3175
refl 3870
law 3875
subst 3873 3869 3845 3874 3876
spec 3174 3826 3175
subst 3868 3870 3846 3877 3878
refl 3864
law 3880
subst 3867 3863 3846 3879 3881
+ 3821 1
+ 2970 3152
= 3883 3884
spec 3716 2953 3717
spec 3885 3827 3886
subst 3844 3864 3847 3882 3887
subst 3844 3847 3553 3862 3888
refl 3840
law 3890
subst 3843 3839 3553 3889 3891
+ 3822 1
+ 5 3883
= 3893 3894
spec 22 3817 3083
spec 3895 3827 3896
subst 3838 3840 3554 3892 3897
refl 3834
law 3899
subst 3837 3833 3554 3898 3900
+ 3823 1
+ 5 3893
= 3902 3903
spec 22 3818 3083
spec 3904 3827 3905
subst 3832 3834 3555 3901 3906
* 51 3819
* 127 3819
+ 3908 3909
* 51 3823
* 364 3823
+ 3911 3912
= 3913 1
+ 3819 3909
+ 3823 3912
= 3916 3902
= 3912 1
* 127 3818
+ 2278 3919
* 364 3822
+ 2280 3921
= 3922 1
+ 2116 3919
+ 2139 3921
= 3925 2160
= 3921 1
* 127 3817
+ 2278 3928
* 364 3821
+ 2280 3930
= 3931 1
+ 2116 3928
+ 2139 3930
= 3934 2160
= 3930 1
+ 3308 3278
+ 3310 3279
= 3938 1
+ 2953 3278
+ 2982 3279
= 3941 3152
refl 3940
law 3943
subst 3942 3278 2954 3307 3944
+ 1 3279
= 3938 3946
refl 3937
law 3948
subst 3947 3308 2953 3326 3949
subst 3939 3940 2955 3945 3950
* 364 3036
+ 3310 2272
= 3952 3953
spec 2335 2952 2336
spec 3954 2953 3955
subst 3936 3937 2955 3951 3956
refl 3933
law 3958
subst 3935 3928 2955 3957 3959
+ 1 3930
= 3931 3961
refl 3929
law 3963
subst 3962 2278 2116 2287 3964
subst 3932 3933 3826 3960 3965
spec 3391 3817 3392
subst 3927 3929 3826 3966 3967
refl 3924
law 3969
subst 3926 3919 3826 3968 3970
+ 1 3921
= 3922 3972
refl 3920
law 3974
subst 3973 2278 2116 2287 3975
subst 3923 3924 3827 3971 3976
spec 3391 3818 3392
subst 3918 3920 3827 3977 3978
refl 3915
law 3980
subst 3917 3909 3827 3979 3981
+ 1 3912
= 3913 3983
= 3911 1
* 51 3818
+ 55 3986
* 51 3822
+ 734 3988
= 3989 1
+ 1 3986
+ 5 3988
= 3992 8
= 3988 1
* 51 3817
+ 55 3995
* 51 3821
+ 734 3997
= 3998 1
+ 1 3995
+ 5 3997
= 4001 8
= 3997 1
* 51 2953
+ 3440 4004
* 51 2982
+ 3442 4006
= 4007 1
+ 2952 4004
+ 2970 4006
= 4010 3036
spec 56 2953 1079
refl 4009
law 4013
subst 4011 4004 2953 4012 4014
+ 1 4006
= 4007 4016
refl 4005
law 4018
subst 4017 3440 2952 3448 4019
subst 4008 4009 3817 4015 4020
* 51 3036
+ 3442 55
= 4022 4023
spec 2395 2952 2396
spec 4024 2953 4025
subst 4003 4005 3817 4021 4026
refl 4000
law 4028
subst 4002 3995 3817 4027 4029
+ 1 3997
= 3998 4031
refl 3996
law 4033
subst 4032 55 1 3454 4034
subst 3999 4000 3818 4030 4035
spec 2394 3817 3459
subst 3994 3996 3818 4036 4037
refl 3991
law 4039
subst 3993 3986 3818 4038 4040
+ 1 3988
= 3989 4042
refl 3987
law 4044
subst 4043 55 1 3454 4045
subst 3990 3991 3819 4041 4046
spec 2394 3818 3459
subst 3985 3987 3819 4047 4048
refl 3910
law 4050
subst 3984 3908 3819 4049 4051
subst 3914 3915 3828 3982 4052
spec 2922 3819 2923
subst 3825 3910 3828 4053 4054
subst 3825 3828 3555 3907 4055
* 2481 2012
* 2483 2094
= 4058 2920
= 2094 1
+ 3817 3484
+ 3821 3486
= 4062 1
+ 1 2953
+ 1 4064
+ 2952 4065
+ 5 2982
+ 5 4067
+ 2970 4068
= 4069 1
+ 2952 4064
+ 1 4071
+ 2970 4067
+ 5 4073
= 4074 8
spec 3502 2953 3503
refl 4072
law 4077
subst 4075 4071 3818 4076 4078
spec 3502 4064 3503
subst 4070 4072 3819 4079 4080
+ 2953 3484
+ 2952 4082
+ 2982 3486
+ 2970 4084
= 4085 3036
= 4084 1
+ 2953 1
+ 1 4088
+ 2982 5
+ 5 4090
= 4091 8
+ 1 2982
= 3152 4093
spec 15 2953 1079
spec 4094 1 4095
refl 4089
law 4097
subst 4092 4088 4064 4096 4098
+ 2982 8
+ 5 3152
= 4100 4101
spec 3160 1 3161
spec 4102 1 4103
subst 4087 4089 4065 4099 4104
refl 4083
law 4106
subst 4086 4082 4065 4105 4107
spec 3885 3484 3886
subst 4063 4083 4066 4108 4109
subst 4063 4066 3819 4081 4110
+ 3817 893
+ 3821 1931
= 4113 3883
refl 4112
law 4115
subst 4114 893 3484 3532 4116
= 2094 3536
= 2093 1
* 2437 5
* 2439 17
= 4121 1
* 2117 5
+ 1994 4123
* 2140 17
+ 2107 4125
= 4126 1
+ 2952 4123
+ 2970 4125
= 4129 3036
= 4125 1
* 127 1994
* 364 2107
= 4133 2272
refl 4132
law 4135
subst 4134 1994 2952 3295 4136
spec 2459 5 2460
subst 4131 4132 3308 4137 4138
subst 4131 3308 2953 3326 4139
refl 4128
law 4141
subst 4130 4123 2953 4140 4142
+ 1 4125
= 4126 4144
refl 4124
law 4146
subst 4145 1994 2952 3295 4147
subst 4127 4128 3817 4143 4148
spec 2475 5 2476
subst 4122 4124 3817 4149 4150
* 1 17
= 2093 4152
refl 2011
law 4154
subst 4153 828 2437 2533 4155
subst 4119 4120 3817 4151 4156
refl 2012
law 4158
subst 4118 2011 3817 4157 4159
subst 4060 4112 4061 4117 4160
subst 4060 4061 3819 4111 4161
refl 4057
law 4163
subst 4059 2012 3819 4162 4164
* 1 2094
= 2095 4166
refl 3815
law 4168
subst 4167 561 2481 2529 4169
subst 3816 4057 3820 4165 4170
subst 3816 3820 3555 4056 4171
+ 3815 3758
refl 4173
law 4174
subst 3814 3815 3555 4172 4175
subst 2102 3759 3558 3812 4176
subst 2102 3558 2965 3757 4177
subst 2102 2965 2104 3551 4178
subst 2102 2104 2105 2951 4179
subst 2098 2014 17 2027 4180
subst 2088 2012 112 2092 4181
intro 4182
mp 1986 2082 4183
intro 4184
mp 1989 2066 4185
intro 4186
intro 4187
mp 2015 1079 1079
intro 4189
intro 4190
mp 2017 1079 4191
intro 4192
dne 4193
mp 2015 4188 4194
intro 4195
mp 2013 1079 1079
intro 4197
intro 4198
mp 2017 1079 4199
intro 4200
dne 4201
mp 2013 4196 4202
intro 4203
mp 2019 1079 1079
intro 4205
intro 4206
mp 2021 1079 4207
intro 4208
dne 4209
mp 827 4210 1079
mp 2018 4204 4211
intro 4212
= 0 127
imp 4214 89
= 2 364
imp 4216 89
all 4217
imp 4218 89
imp 2069 229
imp 97 4220
spec 210 0 1079
spec 4221 127 4222
spec 97 127 1079
mp 4219 4223 4224
refl 0
law 4226
subst 191 0 127 1079 4227
mp 817 1079 4228
intro 4229
mp 4215 4225 4230
mp 827 4213 4231
mp 1992 1079 4232
intro 4233
subst 2024 17 1 1079 2026
subst 229 1 17 4235 1079
mp 493 1079 4236
* 193 127
+ 4238 2084
* 732 193
* 4240 112
= 4239 4241
= 1 364
refl 127
law 4244
subst 4243 127 0 1079 4245
+ 55 2084
* 732 51
* 4248 112
= 4247 4249
= 127 1
subst 4251 5 0 1079 1079
subst 2089 112 0 4252 2091
* 51 0
+ 4254 2084
= 4255 1
+ 17 17
* 4248 17
= 1 4249
= 4249 1
* 2544 17
* 2544 112
= 4262 1
* 51 17
+ 4264 4264
+ 717 717
= 4266 1
+ 17 4264
+ 112 717
= 4269 113
spec 56 17 1079
refl 4268
law 4272
subst 4270 4264 17 4271 4273
+ 1 717
= 4266 4275
refl 4265
law 4277
subst 4276 4264 17 4271 4278
subst 4267 4268 4257 4274 4279
spec 2624 17 2625
subst 4263 4265 4257 4280 4281
* 1 112
= 4249 4283
= 4248 1
* 2544 51
= 4286 1
+ 2589 2589
= 4288 1
+ 51 2589
= 4290 216
refl 4290
law 4292
subst 4291 2589 51 2602 4293
+ 1 2589
= 4288 4295
refl 4288
law 4297
subst 4296 2589 51 2602 4298
subst 4289 4290 2544 4294 4299
spec 2624 51 2625
subst 4287 4288 2544 4300 4301
= 4248 52
refl 4248
law 4304
subst 4303 732 2544 2652 4305
subst 4285 4286 2544 4302 4306
refl 4258
law 4308
subst 4284 4248 2544 4307 4309
subst 4260 4261 4257 4282 4310
subst 4259 4258 4257 4311 4309
+ 0 4257
spec 3 4257 1079
+ 0 830
+ 0 2084
= 4316 2
= 2084 1
= 2084 4283
refl 830
law 4320
subst 4319 732 2544 2652 4321
subst 4318 4261 4257 4282 4322
refl 4315
law 4324
subst 4317 830 4257 4323 4325
+ 1 2084
= 4255 4327
mul0 51
law 4329
+ 4254 830
refl 4331
law 4332
subst 4328 4254 0 4330 4333
subst 4256 4315 4313 4326 4334
subst 4256 4313 4257 4314 4335
subst 4256 4257 4258 4312 4336
subst 4250 0 112 4253 4337
subst 4242 0 127 4246 4338
intro 4339
mp 817 1079 1079
mp 891 4340 4341
intro 4342
mp 1986 2082 4343
intro 4344
mp 1989 4237 4345
intro 4346
intro 4347
mp 1796 1079 1079
intro 4349
intro 4350
mp 2008 1079 4351
intro 4352
dne 4353
mp 1796 4348 4354
intro 4355
mp 2006 1079 1079
intro 4357
intro 4358
mp 2008 1079 4359
intro 4360
dne 4361
mp 2006 4356 4362
intro 4363
mp 2010 1079 1079
intro 4365
intro 4366
mp 2021 1079 4367
intro 4368
dne 4369
mp 817 4370 1079
mp 2009 4364 4371
mp 1992 1079 4372
intro 4373
mp 2023 4234 4374
intro 4375
dne 4376
intro 4377
= 665 803
imp 4379 89
all 4380
imp 4381 89
+ 808 112
= 519 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
imp 4382 4388
imp 4389 89
= 562 788
imp 4391 89
all 4392
imp 4393 89
+ 793 127
= 761 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4394 4400
imp 4401 89
= 169 756
imp 4403 89
all 4404
imp 4405 89
+ 762 17
= 761 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4406 4412
imp 4413 89
+ 2033 1
= 4415 956
imp 4416 89
all 4417
imp 4418 89
* 2033 761
s 4420
= 665 4421
imp 4422 89
all 4423
imp 4424 89
* 1 4421
+ 4426 112
= 750 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4425 4432
imp 4433 89
* 2033 519
s 4435
= 169 4436
imp 4437 89
all 4438
imp 4439 89
* 1 4436
+ 4441 17
= 690 4442
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 4440 4447
imp 4448 89
s 2033
* 4450 761
s 4451
= 749 4452
imp 4453 89
all 4454
imp 4455 89
* 1 4452
+ 4457 364
= 750 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4456 4463
imp 4464 89
* 4450 519
s 4466
= 7 4467
imp 4468 89
all 4469
imp 4470 89
* 1 4467
+ 4472 5
= 690 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
imp 4471 4478
imp 4479 89
= 364 0
= 127 17
imp 1669 89
imp 4482 4483
imp 4484 89
imp 4481 4485
= 127 2094
= 1 2099
imp 4488 89
imp 4487 4489
imp 4490 89
imp 2051 4491
imp 4492 89
imp 4486 4493
imp 4494 89
imp 4480 4495
imp 4465 4496
imp 4449 4497
imp 4434 4498
imp 4419 4499
+ 1015 1
= 4501 945
imp 4502 89
all 4503
imp 4504 89
* 1015 750
s 4506
= 562 4507
imp 4508 89
all 4509
imp 4510 89
* 1 4507
+ 4512 127
= 956 4513
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 4511 4518
imp 4519 89
* 1015 690
s 4521
= 665 4522
imp 4523 89
all 4524
imp 4525 89
* 1 4522
+ 4527 112
= 761 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 4526 4533
imp 4534 89
s 1015
* 4536 750
s 4537
= 169 4538
imp 4539 89
all 4540
imp 4541 89
* 1 4538
+ 4543 17
= 956 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 4542 4549
imp 4550 89
* 4536 690
s 4552
= 7 4553
imp 4554 89
all 4555
imp 4556 89
* 1 4553
+ 4558 5
= 761 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4557 4564
imp 4565 89
imp 1046 822
* 2034 112
+ 4568 830
= 5 4569
* 2034 17
= 1 4571
imp 4572 89
imp 4570 4573
imp 4574 89
imp 1051 4575
imp 4576 89
imp 4567 4577
imp 4578 89
imp 4566 4579
imp 4551 4580
imp 4535 4581
imp 4520 4582
imp 4505 4583
all 4584
+ 1097 1
= 4586 1265
imp 4587 89
all 4588
imp 4589 89
* 1097 956
s 4591
= 749 4592
imp 4593 89
all 4594
imp 4595 89
* 1 4592
+ 4597 364
= 945 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 4596 4603
imp 4604 89
* 1097 761
s 4606
= 665 4607
imp 4608 89
all 4609
imp 4610 89
* 1 4607
+ 4612 112
= 750 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4611 4618
imp 4619 89
s 1097
* 4621 956
s 4622
= 169 4623
imp 4624 89
all 4625
imp 4626 89
* 1 4623
+ 4628 17
= 945 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 4627 4634
imp 4635 89
* 4621 761
s 4637
= 7 4638
imp 4639 89
all 4640
imp 4641 89
* 1 4638
+ 4643 5
= 750 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 4642 4649
imp 4650 89
= 5 127
imp 4652 820
imp 4653 89
imp 1128 4654
* 519 1015
* 4656 127
+ 4657 830
= 5 4658
* 4656 17
= 1 4660
imp 4661 89
imp 4659 4662
imp 4663 89
imp 1133 4664
imp 4665 89
imp 4655 4666
imp 4667 89
imp 4651 4668
imp 4636 4669
imp 4620 4670
imp 4605 4671
imp 4590 4672
all 4673
all 4674
+ 1154 1
= 4676 1374
imp 4677 89
all 4678
imp 4679 89
* 1154 945
s 4681
= 562 4682
imp 4683 89
all 4684
imp 4685 89
* 1 4682
+ 4687 127
= 1265 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4686 4693
imp 4694 89
* 1154 750
s 4696
= 665 4697
imp 4698 89
all 4699
imp 4700 89
* 1 4697
+ 4702 112
= 956 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 4701 4708
imp 4709 89
s 1154
* 4711 945
s 4712
= 169 4713
imp 4714 89
all 4715
imp 4716 89
* 1 4713
+ 4718 17
= 1265 4719
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
imp 4717 4724
imp 4725 89
* 4711 750
s 4727
= 7 4728
imp 4729 89
all 4730
imp 4731 89
* 1 4728
+ 4733 5
= 956 4734
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
imp 4732 4739
imp 4740 89
imp 1185 822
* 690 1097
* 4743 112
+ 4744 830
= 5 4745
* 4743 17
= 1 4747
imp 4748 89
imp 4746 4749
imp 4750 89
imp 1190 4751
imp 4752 89
imp 4742 4753
imp 4754 89
imp 4741 4755
imp 4726 4756
imp 4710 4757
imp 4695 4758
imp 4680 4759
all 4760
all 4761
all 4762
* 563 1265
s 4764
= 562 4765
imp 4766 89
all 4767
imp 4768 89
* 1 4765
+ 4770 127
= 1374 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4769 4776
imp 4777 89
= 665 1271
imp 4779 89
all 4780
imp 4781 89
+ 1276 112
= 945 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 4782 4788
imp 4789 89
* 786 1265
s 4791
= 169 4792
imp 4793 89
all 4794
imp 4795 89
* 1 4792
+ 4797 17
= 1374 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 4796 4803
imp 4804 89
= 7 1293
imp 4806 89
all 4807
imp 4808 89
+ 1298 5
= 945 4810
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 4809 4815
imp 4816 89
imp 4817 841
imp 4805 4818
imp 4790 4819
imp 4778 4820
imp 1457 4821
all 4822
all 4823
all 4824
all 4825
spec 4826 127 1079
spec 4763 5 4827
spec 4675 1 4828
spec 4585 112 4829
spec 4500 17 4830
mp 754 4831 1079
mp 4414 4832 1079
mp 1954 4833 1079
mp 4402 4834 1079
mp 4390 4835 1079
mp 2022 4378 4836
intro 4837
mp 1999 1079 1079
intro 4839
intro 4840
mp 2001 1079 4841
intro 4842
dne 4843
mp 1999 4838 4844
intro 4845
mp 1993 1079 1079
intro 4847
intro 4848
mp 2001 1079 4849
intro 4850
dne 4851
mp 1993 4846 4852
intro 4853
mp 2002 1079 1079
intro 4855
intro 4856
mp 2004 1079 4857
intro 4858
dne 4859
mp 2002 4854 4860
intro 4861
mp 229 1079 1079
intro 4863
intro 4864
mp 2004 1079 4865
intro 4866
dne 4867
mp 229 4862 4868
intro 4869
= 2505 750
imp 4871 89
all 4872
imp 4873 89
= 2560 956
imp 4875 89
all 4876
imp 4877 89
= 7 4436
imp 4879 89
all 4880
imp 4881 89
+ 4441 5
= 690 4883
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 4882 4888
imp 4889 89
imp 4481 890
+ 2107 893
* 2112 1
= 4892 4893
imp 2051 4894
imp 4895 89
imp 4891 4896
imp 4897 89
imp 4898 89
imp 229 4899
imp 4900 89
imp 4890 4901
imp 4434 4902
imp 4878 4903
= 1087 945
imp 4905 89
all 4906
imp 4907 89
= 169 4507
imp 4909 89
all 4910
imp 4911 89
+ 4512 17
= 956 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 4912 4918
imp 4919 89
= 7 4522
imp 4921 89
all 4922
imp 4923 89
+ 4527 5
= 761 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4924 4930
imp 4931 89
imp 4932 1063
imp 4920 4933
imp 4908 4934
all 4935
spec 4936 5 1079
spec 4904 1 4937
= 2505 563
imp 4939 89
all 4940
imp 4941 89
= 2560 2033
imp 4943 89
all 4944
imp 4945 89
= 4415 5
imp 4947 89
all 4948
imp 4949 89
= 2560 5
imp 4951 89
all 4952
imp 4953 89
imp 4950 4954
imp 4946 4955
= 1087 17
imp 4957 89
all 4958
imp 4959 89
= 1087 5
imp 4961 89
all 4962
imp 4963 89
imp 108 4964
imp 4960 4965
all 4966
spec 125 127 1079
spec 4967 561 4968
spec 4956 761 4969
spec 102 127 1079
mp 4942 4970 4971
mp 754 4972 1079
mp 4874 4938 4973
mp 4414 4974 1079
mp 1954 4975 1079
mp 2005 4870 4976
mp 1992 1079 4977
intro 4978
gen 4979
mp 1956 1973 4980
intro 4981
dne 4982
mp 1942 1079 4983
intro 4984
gen 4985
mp 1891 1923 4986
intro 4987
dne 4988
intro 4989
mp 1559 4990 1079
intro 4991
intro 4992
intro 4993
gen 4994
gen 4995
intro 4996
gen 4997
mp 1615 1874 4998
intro 4999
intro 5000
intro 5001
gen 5002
gen 5003
gen 5004
gen 5005
gen 5006
mp 917 1555 5007
intro 5008
s 750
= 749 5010
imp 5011 89
all 5012
imp 5013 89
imp 5014 845
all 5015
all 5016
all 5017
all 5018
all 5019
imp 5020 89
imp 748 5021
imp 5022 89
imp 5023 89
imp 731 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 869 5038
all 5039
= 749 0
imp 5041 89
all 5042
imp 5043 89
imp 5044 845
all 5045
all 5046
all 5047
all 5048
all 5049
imp 5050 89
imp 748 5051
imp 5052 89
imp 5053 89
imp 731 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
ind 869
= 216 735
imp 5070 89
all 5071
imp 5072 89
+ 740 0
= 17 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5073 5079
imp 5080 89
= 169 0
imp 5082 89
all 5083
imp 5084 89
* 168 0
s 5086
= 7 5087
imp 5088 89
all 5089
imp 5090 89
* 1 5087
+ 5092 5
= 0 5093
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 5091 5098
imp 5099 89
imp 5100 325
imp 5085 5101
all 5102
all 5103
imp 5104 89
imp 5081 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
all 5111
= 665 735
imp 5113 89
all 5114
imp 5115 89
+ 740 112
= 17 5117
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
imp 5116 5122
imp 5123 89
imp 5124 5105
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 683 5101
all 5133
all 5134
imp 5135 89
imp 679 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
all 5144
= 0 692
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
imp 689 5150
imp 5151 89
imp 5152 325
imp 683 5153
all 5154
all 5155
imp 5156 89
imp 679 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
all 5165
all 5166
spec 715 0 1079
spec 5167 0 5168
spec 5145 0 5169
spec 5132 0 5170
imp 748 5105
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
spec 5132 51 5170
= 519 724
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 722 5184
imp 5185 89
= 945 763
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 760 5191
imp 5192 89
= 945 794
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 792 5198
imp 5199 89
imp 5200 842
imp 785 5201
imp 5193 5202
imp 5044 5203
all 5204
all 5205
all 5206
all 5207
all 5208
imp 5209 89
imp 748 5210
imp 5211 89
imp 5212 89
imp 5186 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
spec 5066 112 1079
imp 992 842
imp 785 5226
imp 965 5227
imp 5044 5228
all 5229
all 5230
all 5231
all 5232
all 5233
imp 5234 89
imp 748 5235
imp 5236 89
imp 5237 89
imp 932 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
spec 5222 17 1079
= 216 1704
imp 5248 89
all 5249
imp 5250 89
+ 1709 0
= 364 5252
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 5251 5257
imp 5258 89
= 112 741
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
imp 739 5264
imp 5265 89
* 563 761
s 5267
= 562 5268
imp 5269 89
all 5270
imp 5271 89
* 1 5268
+ 5273 127
= 750 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5272 5279
imp 5280 89
= 690 778
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 776 5286
imp 5287 89
* 786 761
s 5289
= 169 5290
imp 5291 89
all 5292
imp 5293 89
* 1 5290
+ 5295 17
= 750 5296
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 5294 5301
imp 5302 89
= 690 809
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
imp 807 5308
imp 5309 89
imp 5310 841
imp 5303 5311
imp 5288 5312
imp 5281 5313
imp 5044 5314
all 5315
all 5316
all 5317
all 5318
all 5319
imp 5320 89
imp 5266 5321
imp 5322 89
imp 5323 89
imp 5259 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
spec 5244 5 1079
spec 5327 1 1079
mp 731 1079 1079
mp 748 1079 1079
= 749 364
imp 5334 89
all 5335
imp 5336 89
spec 181 127 1079
= 4415 0
imp 5339 89
all 5340
imp 5341 89
imp 97 4950
imp 5342 5343
= 4501 17
imp 5345 89
all 5346
imp 5347 89
= 4501 5
imp 5349 89
all 5350
imp 5351 89
imp 108 5352
imp 5348 5353
all 5354
spec 125 561 1079
spec 5355 0 5356
spec 5344 127 5357
mp 5044 5358 1079
mp 4219 5359 4224
mp 5337 5338 5360
intro 5361
dne 5362
intro 5363
intro 5364
intro 5365
intro 5366
intro 5367
gen 5368
gen 5369
gen 5370
gen 5371
gen 5372
mp 5050 5333 5373
intro 5374
mp 5053 5332 5375
intro 5376
mp 5056 5331 5377
intro 5378
mp 5329 5330 5379
intro 5380
mp 5246 5247 5381
intro 5382
mp 5224 5225 5383
intro 5384
intro 5385
mp 5104 1079 1079
intro 5387
intro 5388
mp 5172 1079 5389
intro 5390
dne 5391
mp 5104 5386 5392
intro 5393
intro 5333
intro 5395
mp 5172 1079 5396
intro 5397
dne 5398
mp 748 5394 5399
intro 5400
mp 5173 5401 1079
mp 5068 1079 5402
intro 5403
gen 5404
mp 5175 1079 5405
intro 5406
dne 5407
mp 5068 1079 5408
intro 5409
gen 5410
mp 5178 5179 5411
intro 5412
dne 5413
intro 5414
mp 5106 1079 5389
intro 5416
dne 5417
mp 5104 5415 5418
intro 5419
mp 5081 1079 1079
intro 5421
intro 5422
mp 5106 1079 5423
intro 5424
dne 5425
mp 5081 5420 5426
intro 5427
mp 5107 5428 1079
mp 5068 1079 5429
intro 5430
gen 5431
mp 5109 1079 5432
intro 5433
dne 5434
mp 5068 1079 5435
intro 5436
gen 5437
mp 5112 5171 5438
intro 5439
dne 5440
mp 5068 5069 5441
s 956
= 749 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 845
all 5448
all 5449
all 5450
all 5451
all 5452
imp 5453 89
imp 748 5454
imp 5455 89
imp 5456 89
imp 731 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
s 945
= 749 5472
imp 5473 89
all 5474
imp 5475 89
imp 5476 845
all 5477
all 5478
all 5479
all 5480
all 5481
imp 5482 89
imp 748 5483
imp 5484 89
imp 5485 89
imp 731 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
s 1265
= 749 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 845
all 5506
all 5507
all 5508
all 5509
all 5510
imp 5511 89
imp 748 5512
imp 5513 89
imp 5514 89
imp 731 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
s 1374
= 749 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 845
all 5535
all 5536
all 5537
all 5538
all 5539
imp 5540 89
imp 748 5541
imp 5542 89
imp 5543 89
imp 731 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
* 2033 127
s 5559
= 7 5560
imp 5561 89
all 5562
imp 5563 89
* 1 5560
+ 5565 5
= 364 5566
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 5564 5571
imp 5572 89
imp 5573 89
all 5574
= 7 381
imp 5576 89
all 5577
imp 5578 89
* 1 381
+ 5580 5
= 512 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5579 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
= 519 318
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
imp 307 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
all 5601
spec 335 112 1079
spec 5602 17 5603
spec 5591 127 5604
s 1453
= 749 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 845
all 5611
all 5612
all 5613
all 5614
all 5615
imp 5616 89
imp 748 5617
imp 5618 89
imp 5619 89
imp 731 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 1045 89
all 5635
= 364 643
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 641 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
= 512 318
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 307 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
all 5656
spec 335 17 1079
spec 5657 5 5658
spec 5646 364 5659
s 1502
= 749 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 845
all 5666
all 5667
all 5668
all 5669
all 5670
imp 5671 89
imp 748 5672
imp 5673 89
imp 5674 89
imp 731 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 1046 89
* 761 1154
* 5691 127
+ 5692 2084
s 5693
+ 5694 1
* 4711 5
s 5696
= 5695 5697
imp 5698 89
all 5699
imp 5700 89
* 1 5697
+ 5702 5693
= 17 5703
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 5701 5708
imp 5709 89
= 169 5443
imp 5711 89
all 5712
imp 5713 89
* 168 761
s 5715
= 7 5716
imp 5717 89
all 5718
imp 5719 89
* 1 5716
+ 5721 5
= 750 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 5720 5727
imp 5728 89
imp 5729 325
imp 5714 5730
all 5731
all 5732
imp 5733 89
imp 5710 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
s 5010
* 5742 5
s 5743
= 665 5744
imp 5745 89
all 5746
imp 5747 89
* 1 5744
+ 5749 112
= 17 5750
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 5748 5755
imp 5756 89
= 169 5472
imp 5758 89
all 5759
imp 5760 89
* 168 750
s 5762
= 7 5763
imp 5764 89
all 5765
imp 5766 89
* 1 5763
+ 5768 5
= 956 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5767 5774
imp 5775 89
imp 5776 325
imp 5761 5777
all 5778
all 5779
imp 5780 89
imp 5757 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
+ 2039 893
* 168 956
s 5791
= 7 5792
imp 5793 89
all 5794
imp 5795 89
* 1 5792
+ 5797 5
= 945 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 5796 5803
imp 5804 89
imp 5805 325
imp 683 5806
all 5807
all 5808
imp 5809 89
imp 679 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
all 5818
= 1265 692
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 689 5824
imp 5825 89
imp 5826 325
imp 683 5827
all 5828
all 5829
imp 5830 89
imp 679 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
all 5839
all 5840
spec 715 364 1079
spec 5841 127 5842
spec 5819 2033 5843
spec 5789 5790 5844
v n17
s 5846
= 749 5847
imp 5848 89
all 5849
imp 5850 89
imp 5851 845
all 5852
all 5853
all 5854
all 5855
all 5856
imp 5857 89
imp 748 5858
imp 5859 89
imp 5860 89
imp 731 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
v n18
s 5876
= 749 5877
imp 5878 89
all 5879
imp 5880 89
imp 5881 845
all 5882
all 5883
all 5884
all 5885
all 5886
imp 5887 89
imp 748 5888
imp 5889 89
imp 5890 89
imp 731 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
* 956 5443
* 5906 364
s 5907
+ 5908 1
s 5443
* 5910 5
s 5911
= 5909 5912
imp 5913 89
all 5914
imp 5915 89
* 1 5912
+ 5917 5907
= 17 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5916 5923
imp 5924 89
= 169 5501
imp 5926 89
all 5927
imp 5928 89
imp 5929 5730
all 5930
all 5931
imp 5932 89
imp 5925 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
s 5472
* 5941 5
s 5942
= 665 5943
imp 5944 89
all 5945
imp 5946 89
* 1 5943
+ 5948 112
= 17 5949
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
imp 5947 5954
imp 5955 89
= 169 5530
imp 5957 89
all 5958
imp 5959 89
imp 5960 5777
all 5961
all 5962
imp 5963 89
imp 5956 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
spec 5819 1097 5843
spec 5972 4747 5973
v n19
s 5975
= 749 5976
imp 5977 89
all 5978
imp 5979 89
imp 5980 845
all 5981
all 5982
all 5983
all 5984
all 5985
imp 5986 89
imp 748 5987
imp 5988 89
imp 5989 89
imp 731 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
v n20
s 6005
= 749 6006
imp 6007 89
all 6008
imp 6009 89
imp 6010 845
all 6011
all 6012
all 6013
all 6014
all 6015
imp 6016 89
imp 748 6017
imp 6018 89
imp 6019 89
imp 731 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 5980 5203
all 6035
all 6036
all 6037
all 6038
all 6039
imp 6040 89
imp 748 6041
imp 6042 89
imp 6043 89
imp 5186 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
spec 6032 112 1079
imp 5881 5228
all 6057
all 6058
all 6059
all 6060
all 6061
imp 6062 89
imp 748 6063
imp 6064 89
imp 6065 89
imp 932 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
spec 6053 17 1079
imp 5851 5314
all 6076
all 6077
all 6078
all 6079
all 6080
imp 6081 89
imp 5266 6082
imp 6083 89
imp 6084 89
imp 5259 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
spec 6072 5 1079
spec 6088 1 1079
* 51 761
s 6093
= 216 6094
imp 6095 89
all 6096
imp 6097 89
* 1 6094
+ 6099 0
= 750 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6098 6105
imp 6106 89
= 216 5443
imp 6108 89
all 6109
imp 6110 89
= 216 5472
imp 6112 89
all 6113
imp 6114 89
* 51 750
s 6116
= 7 6117
imp 6118 89
all 6119
imp 6120 89
* 1 6117
+ 6122 5
= 956 6123
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 6121 6128
imp 6129 89
imp 6130 1729
imp 6115 6131
imp 5805 5588
imp 5929 6133
all 6134
spec 6135 0 1079
spec 6132 0 6136
spec 220 750 1079
mp 6111 6137 6138
mp 6107 6139 1079
mp 731 1079 6140
= 733 1360
imp 6142 89
all 6143
imp 6144 89
+ 1365 51
= 690 6146
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 6145 6151
imp 6152 89
* 51 690
s 6154
= 7 6155
imp 6156 89
all 6157
imp 6158 89
* 1 6155
+ 6160 5
= 761 6161
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 6159 6166
imp 6167 89
s 4264
= 7 6169
imp 6170 89
all 6171
imp 6172 89
* 1 6169
+ 6174 5
= 112 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6173 6180
imp 6181 89
imp 6168 6182
imp 6115 6183
spec 5931 0 1079
spec 6184 51 6185
mp 6111 6186 6138
mp 6153 6187 1079
mp 748 1079 6188
= 127 1453
imp 6190 89
* 2033 1453
s 6192
= 7 6193
imp 6194 89
all 6195
imp 6196 89
* 1 6193
+ 6198 5
= 1502 6199
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
imp 6197 6204
imp 6205 89
imp 6206 89
all 6207
* 168 1502
s 6209
= 7 6210
imp 6211 89
all 6212
imp 6213 89
* 1 6210
+ 6215 5
= 5846 6216
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 6214 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
= 5876 318
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
imp 307 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
all 6236
spec 335 1374 1079
spec 6237 1265 6238
spec 6226 127 6239
= 17 127
imp 818 89
imp 6241 6242
imp 6243 89
imp 4481 6244
* 2028 127
+ 6246 2084
= 17 6247
* 2028 112
= 5 6249
imp 6250 89
imp 6248 6251
imp 6252 89
imp 2051 6253
imp 6254 89
imp 6245 6255
imp 6256 89
* 1015 1374
s 6258
= 7 6259
imp 6260 89
all 6261
imp 6262 89
* 1 6259
+ 6264 5
= 1453 6265
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 6263 6270
imp 6271 89
imp 6272 89
all 6273
* 168 1453
s 6275
= 7 6276
imp 6277 89
all 6278
imp 6279 89
* 1 6276
+ 6281 5
= 1502 6282
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
imp 6280 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
= 5846 318
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 307 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
all 6302
spec 335 1265 1079
spec 6303 945 6304
spec 6292 364 6305
= 112 364
imp 6241 89
imp 6307 6308
imp 6309 89
imp 1046 6310
* 2034 364
+ 6312 1996
= 112 6313
* 2034 127
= 17 6315
imp 6316 89
imp 6314 6317
imp 6318 89
imp 1051 6319
imp 6320 89
imp 6311 6321
imp 6322 89
* 4621 5846
s 6324
= 7 6325
imp 6326 89
all 6327
imp 6328 89
* 1 6325
+ 6330 5
= 5876 6331
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 6329 6336
imp 6337 89
imp 6338 89
all 6339
* 168 5876
s 6341
= 7 6342
imp 6343 89
all 6344
imp 6345 89
* 1 6342
+ 6347 5
= 5975 6348
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
imp 6346 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
= 6005 318
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 307 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
all 6368
spec 335 1502 1079
spec 6369 1453 6370
spec 6358 2033 6371
= 127 512
imp 6307 89
imp 6373 6374
imp 6375 89
imp 1128 6376
* 4656 512
+ 6378 2112
= 127 6379
* 4656 364
= 112 6381
imp 6382 89
imp 6380 6383
imp 6384 89
imp 1133 6385
imp 6386 89
imp 6377 6387
imp 6388 89
* 4711 1502
s 6390
= 7 6391
imp 6392 89
all 6393
imp 6394 89
* 1 6391
+ 6396 5
= 5846 6397
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 6395 6402
imp 6403 89
imp 6404 89
all 6405
* 168 5846
s 6407
= 7 6408
imp 6409 89
all 6410
imp 6411 89
* 1 6408
+ 6413 5
= 5876 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6412 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
= 5975 318
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 307 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
all 6434
spec 335 1453 1079
spec 6435 1374 6436
spec 6424 1015 6437
= 364 519
imp 6373 89
imp 6439 6440
imp 6441 89
imp 1185 6442
* 4743 519
+ 6444 1054
= 364 6445
* 4743 512
= 127 6447
imp 6448 89
imp 6446 6449
imp 6450 89
imp 1190 6451
imp 6452 89
imp 6443 6453
imp 6454 89
= 112 519
= 17 512
= 5 364
= 761 0
= 512 1
imp 6439 89
imp 6460 6461
imp 6462 89
imp 6459 6463
= 216 750
imp 6465 89
all 6466
imp 6467 89
* 5691 1
+ 6469 1136
= 512 6470
* 5691 519
= 364 6472
imp 6473 89
imp 6471 6474
imp 6475 89
imp 6468 6476
imp 6477 89
imp 6464 6478
imp 6479 89
= 512 127
= 364 1
imp 6482 89
imp 6481 6483
imp 6484 89
imp 6459 6485
+ 5692 893
= 512 6487
= 364 6469
imp 6489 89
imp 6488 6490
imp 6491 89
imp 6468 6492
imp 6493 89
imp 6486 6494
imp 6495 89
= 364 112
imp 6497 89
imp 2089 6498
imp 6499 89
imp 6459 6500
= 1 5693
* 5691 112
= 364 6503
imp 6504 89
imp 6502 6505
imp 6506 89
imp 6468 6507
imp 6508 89
imp 6501 6509
imp 6510 89
imp 2024 89
imp 6241 6512
imp 6513 89
imp 6459 6514
= 17 5693
= 1 6503
imp 6517 89
imp 6516 6518
imp 6519 89
imp 6468 6520
imp 6521 89
imp 6515 6522
imp 6523 89
* 4711 5876
s 6525
= 169 6526
imp 6527 89
all 6528
imp 6529 89
* 1 6526
+ 6531 17
= 5975 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 6530 6537
imp 6538 89
* 1154 1502
s 6540
= 665 6541
imp 6542 89
all 6543
imp 6544 89
* 1 6541
+ 6546 112
= 5846 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 6545 6552
imp 6553 89
* 1154 5876
s 6555
= 562 6556
imp 6557 89
all 6558
imp 6559 89
* 1 6556
+ 6561 127
= 5975 6562
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6560 6567
imp 6568 89
= 4676 6005
imp 6570 89
all 6571
imp 6572 89
+ 5010 1
v n21
= 6574 6575
imp 6576 89
all 6577
imp 6578 89
* 5010 5975
s 6580
= 749 6581
imp 6582 89
all 6583
imp 6584 89
* 1 6581
+ 6586 364
= 6005 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6585 6592
imp 6593 89
* 5010 5846
s 6595
= 562 6596
imp 6597 89
all 6598
imp 6599 89
* 1 6596
+ 6601 127
= 5876 6602
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
imp 6600 6607
imp 6608 89
* 5742 5975
s 6610
= 665 6611
imp 6612 89
all 6613
imp 6614 89
* 1 6611
+ 6616 112
= 6005 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6615 6622
imp 6623 89
* 5742 5846
s 6625
= 7 6626
imp 6627 89
all 6628
imp 6629 89
* 1 6626
+ 6631 5
= 5876 6632
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
imp 6630 6637
imp 6638 89
imp 6639 6524
imp 6624 6640
imp 6609 6641
imp 6594 6642
imp 6579 6643
+ 5443 1
v n22
= 6645 6646
imp 6647 89
all 6648
imp 6649 89
* 5443 6005
s 6651
= 4415 6652
imp 6653 89
all 6654
imp 6655 89
* 1 6652
+ 6657 512
= 6575 6658
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
imp 6656 6663
imp 6664 89
* 5443 5876
s 6666
= 749 6667
imp 6668 89
all 6669
imp 6670 89
* 1 6667
+ 6672 364
= 5975 6673
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 6671 6678
imp 6679 89
* 5910 6005
s 6681
= 169 6682
imp 6683 89
all 6684
imp 6685 89
* 1 6682
+ 6687 17
= 6575 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6686 6693
imp 6694 89
* 5910 5876
s 6696
= 7 6697
imp 6698 89
all 6699
imp 6700 89
* 1 6697
+ 6702 5
= 5975 6703
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 6701 6708
imp 6709 89
= 750 0
imp 2089 89
imp 6458 6712
imp 6713 89
imp 6711 6714
= 216 956
imp 6716 89
all 6717
imp 6718 89
* 750 5010
* 6720 364
+ 6721 1996
= 5 6722
* 6720 127
= 1 6724
imp 6725 89
imp 6723 6726
imp 6727 89
imp 6719 6728
imp 6729 89
imp 6715 6730
imp 6731 89
imp 6710 6732
imp 6695 6733
imp 6680 6734
imp 6665 6735
imp 6650 6736
all 6737
+ 5472 1
v n23
= 6739 6740
imp 6741 89
all 6742
imp 6743 89
* 5472 6575
s 6745
= 4501 6746
imp 6747 89
all 6748
imp 6749 89
* 1 6746
+ 6751 519
= 6646 6752
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
imp 6750 6757
imp 6758 89
* 5472 5975
s 6760
= 665 6761
imp 6762 89
all 6763
imp 6764 89
* 1 6761
+ 6766 112
= 6005 6767
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
imp 6765 6772
imp 6773 89
* 5941 6575
s 6775
= 169 6776
imp 6777 89
all 6778
imp 6779 89
* 1 6776
+ 6781 17
= 6646 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6780 6787
imp 6788 89
* 5941 5975
s 6790
= 7 6791
imp 6792 89
all 6793
imp 6794 89
* 1 6791
+ 6796 5
= 6005 6797
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
imp 6795 6802
imp 6803 89
= 956 0
= 5 512
imp 6806 820
imp 6807 89
imp 6805 6808
= 216 945
imp 6810 89
all 6811
imp 6812 89
* 5906 512
+ 6814 830
= 5 6815
* 5906 17
= 1 6817
imp 6818 89
imp 6816 6819
imp 6820 89
imp 6813 6821
imp 6822 89
imp 6809 6823
imp 6824 89
imp 6804 6825
imp 6789 6826
imp 6774 6827
imp 6759 6828
imp 6744 6829
all 6830
all 6831
+ 5501 1
v n24
= 6833 6834
imp 6835 89
all 6836
imp 6837 89
* 5501 6646
s 6839
= 562 6840
imp 6841 89
all 6842
imp 6843 89
* 1 6840
+ 6845 127
= 6740 6846
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 6844 6851
imp 6852 89
* 5501 6005
s 6854
= 665 6855
imp 6856 89
all 6857
imp 6858 89
* 1 6855
+ 6860 112
= 6575 6861
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 6859 6866
imp 6867 89
s 5501
* 6869 6646
s 6870
= 169 6871
imp 6872 89
all 6873
imp 6874 89
* 1 6871
+ 6876 17
= 6740 6877
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 6875 6882
imp 6883 89
* 6869 6005
s 6885
= 7 6886
imp 6887 89
all 6888
imp 6889 89
* 1 6886
+ 6891 5
= 6575 6892
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 6890 6897
imp 6898 89
= 945 0
imp 6900 822
= 216 1265
imp 6902 89
all 6903
imp 6904 89
* 945 5472
* 6906 112
+ 6907 830
= 5 6908
* 6906 17
= 1 6910
imp 6911 89
imp 6909 6912
imp 6913 89
imp 6905 6914
imp 6915 89
imp 6901 6916
imp 6917 89
imp 6899 6918
imp 6884 6919
imp 6868 6920
imp 6853 6921
imp 6838 6922
all 6923
all 6924
all 6925
v n25
= 749 6927
imp 6928 89
all 6929
imp 6930 89
* 563 6740
s 6932
= 562 6933
imp 6934 89
all 6935
imp 6936 89
* 1 6933
+ 6938 127
= 6834 6939
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 6937 6944
imp 6945 89
* 563 6575
s 6947
= 665 6948
imp 6949 89
all 6950
imp 6951 89
* 1 6948
+ 6953 112
= 6646 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6952 6959
imp 6960 89
* 786 6740
s 6962
= 169 6963
imp 6964 89
all 6965
imp 6966 89
* 1 6963
+ 6968 17
= 6834 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 6967 6974
imp 6975 89
* 786 6575
s 6977
= 7 6978
imp 6979 89
all 6980
imp 6981 89
* 1 6978
+ 6983 5
= 6646 6984
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 6982 6989
imp 6990 89
imp 6991 841
imp 6976 6992
imp 6961 6993
imp 6946 6994
imp 6931 6995
all 6996
all 6997
all 6998
all 6999
spec 7000 690 1079
spec 6926 112 7001
spec 6832 17 7002
spec 6738 5 7003
spec 6644 1 7004
mp 6573 7005 1079
mp 6569 7006 1079
mp 6554 7007 1079
mp 6539 7008 1079
mp 6404 7009 1079
subst 6524 1 127 1079 7010
subst 6511 5 364 1079 7011
subst 6496 17 512 1079 7012
subst 6480 112 519 1079 7013
intro 7014
= 749 4728
imp 7016 89
all 7017
imp 7018 89
+ 4733 364
= 956 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 7019 7025
imp 7026 89
* 5742 956
s 7028
= 169 7029
imp 7030 89
all 7031
imp 7032 89
* 1 7029
+ 7034 17
= 945 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7033 7040
imp 7041 89
= 7 7029
imp 7043 89
all 7044
imp 7045 89
+ 7034 5
= 945 7047
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 7046 7052
imp 7053 89
imp 7054 104
imp 7042 7055
* 5910 945
s 7057
= 169 7058
imp 7059 89
all 7060
imp 7061 89
* 1 7058
+ 7063 17
= 1265 7064
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 7062 7069
imp 7070 89
= 7 7058
imp 7072 89
all 7073
imp 7074 89
+ 7063 5
= 1265 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 7075 7081
imp 7082 89
imp 7083 104
imp 7071 7084
all 7085
* 283 1265
s 7087
= 169 7088
imp 7089 89
all 7090
imp 7091 89
* 1 7088
+ 7093 17
= 1374 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 7092 7099
imp 7100 89
= 7 7088
imp 7102 89
all 7103
imp 7104 89
+ 7093 5
= 1374 7106
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
imp 7105 7111
imp 7112 89
imp 7113 104
imp 7101 7114
all 7115
all 7116
= 1453 462
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
imp 460 7122
imp 7123 89
= 1453 617
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
imp 616 7129
imp 7130 89
imp 7131 104
imp 7124 7132
all 7133
all 7134
all 7135
spec 630 750 1079
spec 7136 761 7137
spec 7117 1097 7138
spec 7086 1 7139
spec 7056 127 7140
+ 4711 1
= 7142 6006
imp 7143 89
all 7144
imp 7145 89
+ 5742 1
s 6575
= 7147 7148
imp 7149 89
all 7150
imp 7151 89
imp 6639 7054
imp 7152 7153
s 6646
= 169 7155
imp 7156 89
all 7157
imp 7158 89
* 168 945
s 7160
= 7 7161
imp 7162 89
all 7163
imp 7164 89
* 1 7161
+ 7166 5
= 1265 7167
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 7165 7172
imp 7173 89
imp 6355 7174
imp 7159 7175
all 7176
spec 7177 1097 1079
spec 7154 1 7178
= 6574 5
imp 7180 89
all 7181
imp 7182 89
= 7147 6
imp 7184 89
all 7185
imp 7186 89
imp 7183 7187
spec 175 1097 1079
spec 7188 5975 7189
mp 6573 7190 1079
mp 7146 7179 7191
mp 6404 7192 1079
mp 4741 7141 7193
mp 7027 7194 1079
mp 2089 7015 7195
intro 7196
= 4415 4713
imp 7198 89
all 7199
imp 7200 89
+ 4718 512
= 1265 7202
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
imp 7201 7207
imp 7208 89
* 5742 1265
s 7210
= 665 7211
imp 7212 89
all 7213
imp 7214 89
* 1 7211
+ 7216 112
= 1374 7217
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 7215 7222
imp 7223 89
= 7 7211
imp 7225 89
all 7226
imp 7227 89
+ 7216 5
= 1374 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7228 7234
imp 7235 89
imp 7236 1796
imp 7224 7237
* 5910 1374
s 7239
= 169 7240
imp 7241 89
all 7242
imp 7243 89
* 1 7240
+ 7245 17
= 1453 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 7244 7251
imp 7252 89
= 7 7240
imp 7254 89
all 7255
imp 7256 89
+ 7245 5
= 1453 7258
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
imp 7257 7263
imp 7264 89
imp 7265 104
imp 7253 7266
all 7267
* 283 1453
s 7269
= 169 7270
imp 7271 89
all 7272
imp 7273 89
* 1 7270
+ 7275 17
= 1502 7276
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 7274 7281
imp 7282 89
= 7 7270
imp 7284 89
all 7285
imp 7286 89
+ 7275 5
= 1502 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7287 7293
imp 7294 89
imp 7295 104
imp 7283 7296
all 7297
all 7298
= 5846 462
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 460 7304
imp 7305 89
= 5846 617
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 616 7311
imp 7312 89
imp 7313 104
imp 7306 7314
all 7315
all 7316
all 7317
spec 630 945 1079
spec 7318 956 7319
spec 7299 1097 7320
spec 7268 5 7321
spec 7238 364 7322
= 7 6611
imp 7324 89
all 7325
imp 7326 89
+ 6616 5
= 6005 7328
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
imp 7327 7333
imp 7334 89
imp 7335 7236
imp 7152 7336
* 168 6005
s 7338
= 7 7339
imp 7340 89
all 7341
imp 7342 89
* 1 7339
+ 7344 5
= 6575 7345
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
imp 7343 7350
imp 7351 89
* 168 1374
s 7353
= 7 7354
imp 7355 89
all 7356
imp 7357 89
* 1 7354
+ 7359 5
= 1453 7360
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 7358 7365
imp 7366 89
imp 7352 7367
imp 7159 7368
all 7369
spec 7370 1097 1079
spec 7337 5 7371
mp 7146 7372 7191
mp 6539 7373 1079
mp 4726 7323 7374
mp 7209 7375 1079
mp 6458 7197 7376
intro 7377
= 4501 4697
imp 7379 89
all 7380
imp 7381 89
+ 4702 519
= 956 7383
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 7382 7388
imp 7389 89
* 5010 956
s 7391
= 562 7392
imp 7393 89
all 7394
imp 7395 89
* 1 7392
+ 7397 127
= 945 7398
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
imp 7396 7403
imp 7404 89
= 7 7392
imp 7406 89
all 7407
imp 7408 89
+ 7397 5
= 945 7410
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
imp 7409 7415
imp 7416 89
= 112 1
imp 7417 7418
imp 7405 7419
* 5443 945
s 7421
= 169 7422
imp 7423 89
all 7424
imp 7425 89
* 1 7422
+ 7427 17
= 1265 7428
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 7426 7433
imp 7434 89
= 7 7422
imp 7436 89
all 7437
imp 7438 89
+ 7427 5
= 1265 7440
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
imp 7439 7445
imp 7446 89
imp 7447 104
imp 7435 7448
all 7449
spec 7117 690 7138
spec 7450 17 7451
spec 7420 512 7452
= 4676 6006
imp 7454 89
all 7455
imp 7456 89
= 6574 7148
imp 7458 89
all 7459
imp 7460 89
= 7 6596
imp 7462 89
all 7463
imp 7464 89
+ 6601 5
= 5876 7466
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
imp 7465 7471
imp 7472 89
imp 7473 7417
imp 7461 7474
spec 7177 690 1079
spec 7475 17 7476
+ 6005 1
= 7478 6006
imp 7479 89
all 7480
imp 7481 89
+ 6575 1
= 7483 5
imp 7484 89
all 7485
imp 7486 89
imp 7487 7183
imp 6579 7488
= 6645 17
imp 7490 89
all 7491
imp 7492 89
= 6645 5
imp 7494 89
all 7495
imp 7496 89
imp 108 7497
imp 7493 7498
all 7499
spec 125 1097 1079
spec 7500 5975 7501
spec 7489 5976 7502
mp 6573 7503 1079
spec 102 5975 1079
mp 7482 7504 7505
mp 7457 7477 7506
mp 6554 7507 1079
mp 4710 7453 7508
mp 7390 7509 1079
mp 6457 7378 7510
intro 7511
= 4586 4682
imp 7513 89
all 7514
imp 7515 89
+ 4687 690
= 1265 7517
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 7516 7522
imp 7523 89
* 5010 1265
s 7525
= 749 7526
imp 7527 89
all 7528
imp 7529 89
* 1 7526
+ 7531 364
= 1374 7532
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
imp 7530 7537
imp 7538 89
= 7 7526
imp 7540 89
all 7541
imp 7542 89
+ 7531 5
= 1374 7544
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 7543 7549
imp 7550 89
imp 7551 4251
imp 7539 7552
* 5443 1374
s 7554
= 169 7555
imp 7556 89
all 7557
imp 7558 89
* 1 7555
+ 7560 17
= 1453 7561
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 7559 7566
imp 7567 89
= 7 7555
imp 7569 89
all 7570
imp 7571 89
+ 7560 5
= 1453 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 7572 7578
imp 7579 89
imp 7580 104
imp 7568 7581
all 7582
spec 7299 690 7320
spec 7583 112 7584
spec 7553 519 7585
= 7 6581
imp 7587 89
all 7588
imp 7589 89
+ 6586 5
= 6005 7591
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 7590 7596
imp 7597 89
imp 7598 7551
imp 7461 7599
spec 7370 690 1079
spec 7600 112 7601
mp 7457 7602 7506
mp 6569 7603 1079
mp 4695 7586 7604
mp 7524 7605 1079
mp 6456 7512 7606
mp 6455 1079 7607
intro 7608
gen 7609
mp 6406 6438 7610
intro 7611
dne 7612
mp 6389 1079 7613
intro 7614
gen 7615
mp 6340 6372 7616
intro 7617
dne 7618
mp 6323 1079 7619
intro 7620
gen 7621
mp 6274 6306 7622
intro 7623
dne 7624
mp 6257 1079 7625
intro 7626
gen 7627
mp 6208 6240 7628
intro 7629
dne 7630
intro 7631
= 2505 1502
imp 7633 89
all 7634
imp 7635 89
imp 6483 4950
imp 4954 7637
spec 210 127 1079
spec 7638 1453 7639
= 4415 6
imp 7641 89
all 7642
imp 7643 89
imp 7644 4954
spec 252 127 1079
spec 7645 1453 7646
mp 5665 7647 1079
mp 7636 7640 7648
mp 6191 7649 1079
mp 1506 7632 7650
mp 841 1079 7651
intro 7652
imp 191 6244
* 1 193
* 7655 127
+ 7656 2084
= 17 7657
* 7655 112
= 5 7659
imp 7660 89
imp 7658 7661
imp 7662 89
imp 229 7663
imp 7664 89
imp 7654 7665
imp 7666 89
subst 4243 127 1453 1079 4245
= 1502 0
imp 1796 6242
imp 7670 89
imp 7669 7671
= 216 5846
imp 7673 89
all 7674
imp 7675 89
* 1502 5661
* 7677 1
+ 7678 2084
= 17 7679
* 7677 112
= 5 7681
imp 7682 89
imp 7680 7683
imp 7684 89
imp 7676 7685
imp 7686 89
imp 7672 7687
imp 7688 89
* 5661 690
s 7690
= 6645 7691
imp 7692 89
all 7693
imp 7694 89
* 1 7691
+ 7696 956
= 761 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7695 7702
imp 7703 89
= 562 7691
imp 7705 89
all 7706
imp 7707 89
+ 7696 127
= 761 7709
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
imp 7708 7714
imp 7715 89
* 5847 761
s 7717
= 749 7718
imp 7719 89
all 7720
imp 7721 89
* 1 7718
+ 7723 364
= 750 7724
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
imp 7722 7729
imp 7730 89
= 7 7718
imp 7732 89
all 7733
imp 7734 89
+ 7723 5
= 750 7736
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 7735 7741
imp 7742 89
imp 7743 4251
imp 7731 7744
* 5877 750
s 7746
= 169 7747
imp 7748 89
all 7749
imp 7750 89
* 1 7747
+ 7752 17
= 956 7753
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 7751 7758
imp 7759 89
= 7 7747
imp 7761 89
all 7762
imp 7763 89
+ 7752 5
= 956 7765
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 7764 7770
imp 7771 89
imp 7772 104
imp 7760 7773
all 7774
* 283 956
s 7776
= 169 7777
imp 7778 89
all 7779
imp 7780 89
* 1 7777
+ 7782 17
= 945 7783
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
imp 7781 7788
imp 7789 89
= 7 7777
imp 7791 89
all 7792
imp 7793 89
+ 7782 5
= 945 7795
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
imp 7794 7800
imp 7801 89
imp 7802 104
imp 7790 7803
all 7804
all 7805
= 1265 462
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 460 7811
imp 7812 89
= 1265 617
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 616 7818
imp 7819 89
imp 7820 104
imp 7813 7821
all 7822
all 7823
all 7824
spec 630 690 1079
spec 7825 519 7826
spec 7806 1453 7827
spec 7775 112 7828
spec 7745 750 7829
* 6 761
s 7831
= 749 7832
imp 7833 89
all 7834
imp 7835 89
* 1 7832
+ 7837 364
= 750 7838
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
imp 7836 7843
imp 7844 89
subst 7845 127 1453 1079 1079
mp 7716 7830 7846
* 5661 1374
s 7848
= 6645 7849
imp 7850 89
all 7851
imp 7852 89
* 1 7849
+ 7854 956
= 1453 7855
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 7853 7860
imp 7861 89
+ 5661 1
= 7863 5661
imp 7864 89
all 7865
imp 7866 89
+ 5847 1
= 7868 5847
imp 7869 89
all 7870
imp 7871 89
* 5847 1453
s 7873
= 7 7874
imp 7875 89
all 7876
imp 7877 89
* 1 7874
+ 7879 5
= 1502 7880
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
imp 7878 7885
imp 7886 89
imp 7887 7743
imp 7872 7888
= 169 5877
imp 7890 89
all 7891
imp 7892 89
imp 6223 5776
imp 7893 7894
all 7895
spec 7896 1453 1079
spec 7889 750 7897
spec 92 5606 1079
mp 7867 7898 7899
mp 7862 7900 1079
mp 7704 7847 7901
intro 7902
mp 6190 7903 1079
subst 2089 112 750 7904 2091
= 17 956
imp 7906 187
imp 7907 89
imp 7669 7908
* 7677 956
+ 7910 893
= 17 7911
= 5 7678
imp 7913 89
imp 7912 7914
imp 7915 89
imp 7676 7916
imp 7917 89
imp 7909 7918
imp 7919 89
* 5661 512
s 7921
= 6574 7922
imp 7923 89
all 7924
imp 7925 89
* 1 7922
+ 7927 750
= 519 7928
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
imp 7926 7933
imp 7934 89
= 665 7922
imp 7936 89
all 7937
imp 7938 89
+ 7927 112
= 519 7940
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
imp 7939 7945
imp 7946 89
* 5847 519
s 7948
= 562 7949
imp 7950 89
all 7951
imp 7952 89
* 1 7949
+ 7954 127
= 690 7955
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
imp 7953 7960
imp 7961 89
= 7 7949
imp 7963 89
all 7964
imp 7965 89
+ 7954 5
= 690 7967
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
imp 7966 7972
imp 7973 89
imp 7974 7418
imp 7962 7975
* 5877 690
s 7977
= 169 7978
imp 7979 89
all 7980
imp 7981 89
* 1 7978
+ 7983 17
= 761 7984
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
imp 7982 7989
imp 7990 89
= 7 7978
imp 7992 89
all 7993
imp 7994 89
+ 7983 5
= 761 7996
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
imp 7995 8001
imp 8002 89
imp 8003 104
imp 7991 8004
all 8005
= 7 1329
imp 8007 89
all 8008
imp 8009 89
+ 1334 5
= 750 8011
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 8010 8016
imp 8017 89
imp 8018 104
imp 1342 8019
all 8020
all 8021
= 956 462
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
imp 460 8027
imp 8028 89
= 956 617
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
imp 616 8034
imp 8035 89
imp 8036 104
imp 8029 8037
all 8038
all 8039
all 8040
spec 630 512 1079
spec 8041 364 8042
spec 8022 1453 8043
spec 8006 17 8044
spec 7976 761 8045
* 6 519
s 8047
= 562 8048
imp 8049 89
all 8050
imp 8051 89
* 1 8048
+ 8053 127
= 690 8054
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 8052 8059
imp 8060 89
subst 8061 127 1453 1079 1079
mp 7947 8046 8062
* 5661 945
s 8064
= 6574 8065
imp 8066 89
all 8067
imp 8068 89
* 1 8065
+ 8070 750
= 1265 8071
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
imp 8069 8076
imp 8077 89
* 5847 1265
s 8079
= 7 8080
imp 8081 89
all 8082
imp 8083 89
* 1 8080
+ 8085 5
= 1374 8086
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 8084 8091
imp 8092 89
imp 8093 7974
imp 7872 8094
imp 7367 1906
imp 7893 8096
all 8097
spec 8098 1453 1079
spec 8095 761 8099
mp 7867 8100 7899
mp 8078 8101 1079
mp 7935 8063 8102
intro 8103
mp 6190 8104 1079
subst 2024 17 761 8105 2026
= 1 956
= 5 750
imp 8108 89
imp 8107 8109
imp 8110 89
imp 7669 8111
* 732 750
+ 7910 8113
= 1 8114
* 7677 750
= 5 8116
imp 8117 89
imp 8115 8118
imp 8119 89
imp 7676 8120
imp 8121 89
imp 8112 8122
imp 8123 89
* 1453 5606
* 8125 750
* 732 761
+ 8126 8127
s 8114
+ 8129 1
s 5661
* 8131 690
s 8132
= 8130 8133
imp 8134 89
all 8135
imp 8136 89
* 1 8133
+ 8138 8114
= 761 8139
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
imp 8137 8144
imp 8145 89
= 169 8133
imp 8147 89
all 8148
imp 8149 89
+ 8138 17
= 761 8151
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 8150 8156
imp 8157 89
s 5847
* 8159 761
s 8160
= 665 8161
imp 8162 89
all 8163
imp 8164 89
* 1 8161
+ 8166 112
= 750 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8165 8172
imp 8173 89
= 7 8161
imp 8175 89
all 8176
imp 8177 89
+ 8166 5
= 750 8179
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 8178 8184
imp 8185 89
imp 8186 1796
imp 8174 8187
s 5877
* 8189 750
s 8190
= 169 8191
imp 8192 89
all 8193
imp 8194 89
* 1 8191
+ 8196 17
= 956 8197
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 8195 8202
imp 8203 89
= 7 8191
imp 8205 89
all 8206
imp 8207 89
+ 8196 5
= 956 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8208 8214
imp 8215 89
imp 8216 104
imp 8204 8217
all 8218
spec 7806 5606 7827
spec 8219 5 8220
spec 8188 8128 8221
s 6
* 8223 761
s 8224
= 665 8225
imp 8226 89
all 8227
imp 8228 89
* 1 8225
+ 8230 112
= 750 8231
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 8229 8236
imp 8237 89
subst 8238 127 1453 1079 1079
mp 8158 8222 8239
mp 8146 8240 1079
refl 5
law 8242
subst 819 5 8128 8241 8243
= 8114 956
= 1 750
imp 8246 89
imp 8245 8247
imp 8248 89
imp 7669 8249
= 8114 8114
= 1 8116
imp 8252 89
imp 8251 8253
imp 8254 89
imp 7676 8255
imp 8256 89
imp 8250 8257
imp 8258 89
* 8125 761
s 8116
+ 8261 1
* 8131 512
s 8263
= 8262 8264
imp 8265 89
all 8266
imp 8267 89
* 1 8264
+ 8269 8116
= 519 8270
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
imp 8268 8275
imp 8276 89
= 7 8264
imp 8278 89
all 8279
imp 8280 89
+ 8269 5
= 519 8282
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
imp 8281 8287
imp 8288 89
* 8159 519
s 8290
= 169 8291
imp 8292 89
all 8293
imp 8294 89
* 1 8291
+ 8296 17
= 690 8297
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
imp 8295 8302
imp 8303 89
= 7 8291
imp 8305 89
all 8306
imp 8307 89
+ 8296 5
= 690 8309
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
imp 8308 8314
imp 8315 89
imp 8316 104
imp 8304 8317
* 8189 690
s 8319
= 169 8320
imp 8321 89
all 8322
imp 8323 89
* 1 8320
+ 8325 17
= 761 8326
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
imp 8324 8331
imp 8332 89
= 7 8320
imp 8334 89
all 8335
imp 8336 89
+ 8325 5
= 761 8338
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
imp 8337 8343
imp 8344 89
imp 8345 104
imp 8333 8346
all 8347
spec 8022 5606 8043
spec 8348 1 8349
spec 8318 8260 8350
* 8223 519
s 8352
= 169 8353
imp 8354 89
all 8355
imp 8356 89
* 1 8353
+ 8358 17
= 690 8359
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
imp 8357 8364
imp 8365 89
subst 8366 127 1453 1079 1079
mp 8289 8351 8367
mp 8277 8368 1079
subst 1669 1 8260 8369 1671
= 216 1502
imp 8371 89
all 8372
imp 8373 89
= 8128 8128
= 8260 8260
imp 8376 89
imp 8375 8377
imp 8378 89
imp 8374 8379
= 1453 0
= 8128 750
= 8260 761
imp 8383 89
imp 8382 8384
imp 8385 89
imp 8381 8386
subst 229 1453 0 1079 1079
mp 1649 1690 8388
mp 1682 8389 1692
mp 1649 1678 8390
intro 8391
dne 8392
intro 8393
mp 8387 1079 8394
refl 8128
law 8396
mp 8375 1079 8397
refl 8260
law 8399
mp 8376 8398 8400
intro 8401
intro 8402
mp 8380 8395 8403
intro 8404
subst 8259 8260 1 8370 8405
subst 8124 8128 5 8244 8406
subst 7920 761 17 8106 8407
subst 7689 750 112 7905 8408
subst 7667 1453 127 7668 8409
mp 841 1079 8410
intro 8411
mp 6191 7653 8412
intro 8413
dne 8414
intro 8415
intro 8416
intro 8417
intro 8418
intro 8419
gen 8420
gen 8421
gen 8422
gen 8423
gen 8424
mp 5671 6189 8425
intro 8426
mp 5674 6141 8427
intro 8428
mp 5677 6092 8429
intro 8430
mp 6090 6091 8431
intro 8432
mp 6074 6075 8433
intro 8434
mp 6055 6056 8435
intro 8436
intro 8437
mp 5932 1079 1079
intro 8439
intro 8440
mp 5934 1079 8441
intro 8442
dne 8443
mp 5932 8438 8444
intro 8445
mp 5925 1079 1079
intro 8447
intro 8448
mp 5934 1079 8449
intro 8450
dne 8451
mp 5925 8446 8452
intro 8453
mp 5935 8454 1079
mp 6034 1079 8455
intro 8456
gen 8457
mp 5937 1079 8458
intro 8459
dne 8460
mp 6004 1079 8461
intro 8462
gen 8463
mp 5940 5974 8464
intro 8465
dne 8466
intro 8467
mp 5733 1079 1079
intro 8469
intro 8470
mp 5735 1079 8471
intro 8472
dne 8473
mp 5733 8468 8474
intro 8475
mp 5710 1079 1079
intro 8477
intro 8478
mp 5735 1079 8479
intro 8480
dne 8481
mp 5710 8476 8482
intro 8483
mp 5736 8484 1079
mp 5905 1079 8485
intro 8486
gen 8487
mp 5738 1079 8488
intro 8489
dne 8490
mp 5875 1079 8491
intro 8492
gen 8493
mp 5741 5845 8494
intro 8495
dne 8496
intro 8497
= 0 512
imp 8499 89
spec 4221 512 4222
spec 97 512 1079
mp 1619 8501 8502
subst 191 0 512 1079 4227
mp 1046 1079 8504
intro 8505
mp 8500 8503 8506
mp 1051 8498 8507
mp 5689 1079 8508
intro 8509
= 562 5697
imp 8511 89
all 8512
imp 8513 89
+ 5702 127
= 17 8515
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
imp 8514 8520
imp 8521 89
imp 8522 5734
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
all 8528
spec 5789 5 5844
= 749 5912
imp 8531 89
all 8532
imp 8533 89
+ 5917 364
= 17 8535
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 8534 8540
imp 8541 89
imp 8542 5933
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
all 8548
spec 5972 17 5973
= 6645 8133
imp 8551 89
all 8552
imp 8553 89
+ 8138 956
= 761 8555
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
imp 8554 8560
imp 8561 89
spec 8188 750 8221
mp 8158 8563 8239
mp 8562 8564 1079
subst 819 5 750 8565 8243
= 956 956
imp 8567 8247
imp 8568 89
imp 7669 8569
= 956 8114
imp 8571 8253
imp 8572 89
imp 7676 8573
imp 8574 89
imp 8570 8575
imp 8576 89
= 6574 8264
imp 8578 89
all 8579
imp 8580 89
+ 8269 750
= 519 8582
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
imp 8581 8587
imp 8588 89
spec 8318 761 8350
mp 8289 8590 8367
mp 8589 8591 1079
subst 1669 1 761 8592 1671
= 750 8128
= 761 8260
imp 8595 89
imp 8594 8596
imp 8597 89
imp 8374 8598
= 750 750
= 761 761
imp 8601 89
imp 8600 8602
imp 8603 89
imp 8381 8604
refl 750
law 8606
mp 8600 1079 8607
refl 761
law 8609
mp 8601 8608 8610
intro 8611
intro 8612
mp 8605 1079 8613
mp 8599 8614 8394
intro 8615
subst 8577 761 1 8593 8616
subst 8124 750 5 8566 8617
subst 7920 761 17 8106 8618
subst 7689 750 112 7905 8619
subst 7667 1453 127 7668 8620
mp 841 1079 8621
intro 8622
mp 6191 7653 8623
intro 8624
dne 8625
intro 8626
intro 8627
intro 8628
intro 8629
intro 8630
gen 8631
gen 8632
gen 8633
gen 8634
gen 8635
mp 5671 6189 8636
intro 8637
mp 5674 6141 8638
intro 8639
mp 5677 6092 8640
intro 8641
mp 6090 6091 8642
intro 8643
mp 6074 6075 8644
intro 8645
mp 6055 6056 8646
intro 8647
intro 8648
mp 8543 1079 8441
intro 8650
dne 8651
mp 5932 8649 8652
intro 8653
mp 8542 1079 1079
intro 8655
intro 8656
mp 8543 1079 8657
intro 8658
dne 8659
mp 8542 8654 8660
intro 8661
mp 8544 8662 1079
mp 6034 1079 8663
intro 8664
gen 8665
mp 8546 1079 8666
intro 8667
dne 8668
mp 6004 1079 8669
intro 8670
gen 8671
mp 8549 8550 8672
intro 8673
dne 8674
intro 8675
mp 8523 1079 8471
intro 8677
dne 8678
mp 5733 8676 8679
intro 8680
mp 8522 1079 1079
intro 8682
intro 8683
mp 8523 1079 8684
intro 8685
dne 8686
mp 8522 8681 8687
intro 8688
mp 8524 8689 1079
mp 5905 1079 8690
intro 8691
gen 8692
mp 8526 1079 8693
intro 8694
dne 8695
mp 5875 1079 8696
intro 8697
gen 8698
mp 8529 8530 8699
intro 8700
dne 8701
mp 5689 1079 8702
intro 8703
mp 5690 8510 8704
intro 8705
dne 8706
mp 5689 1079 8707
intro 8708
gen 8709
mp 5636 5660 8710
intro 8711
dne 8712
mp 5634 1079 8713
intro 8714
gen 8715
mp 5575 5605 8716
intro 8717
dne 8718
intro 8719
mp 851 1079 1079
intro 8721
intro 8722
mp 853 1079 8723
intro 8724
dne 8725
mp 851 8720 8726
intro 8727
mp 853 1079 5396
intro 8729
dne 8730
mp 748 8728 8731
intro 8732
mp 854 1079 1079
intro 8734
intro 8735
mp 856 1079 8736
intro 8737
dne 8738
mp 854 8733 8739
intro 8740
intro 5332
intro 8742
mp 856 1079 8743
intro 8744
dne 8745
mp 731 8741 8746
intro 8747
mp 857 8748 1079
mp 5558 1079 8749
intro 8750
gen 8751
mp 859 1079 8752
intro 8753
dne 8754
mp 5529 1079 8755
intro 8756
gen 8757
mp 862 1079 8758
intro 8759
dne 8760
mp 5500 1079 8761
intro 8762
gen 8763
mp 865 1079 8764
intro 8765
dne 8766
mp 5471 1079 8767
intro 8768
gen 8769
mp 868 1079 8770
intro 8771
dne 8772
intro 8773
gen 8774
mp 5040 5442 8775
mp 870 5009 8776
intro 8777
imp 363 268
imp 229 8779
all 8780
+ 364 17
+ 8782 1
= 8783 5
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
imp 8781 8788
imp 8789 89
imp 8790 89
imp 229 8791
imp 8792 89
imp 8793 89
all 8794
+ 512 112
+ 8796 1
= 8797 5
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 271 8802
imp 8803 89
imp 8804 89
imp 229 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
spec 281 113 1079
spec 8810 5 8811
* 563 5
s 8813
= 562 8814
imp 8815 89
all 8816
imp 8817 89
* 1 8814
+ 8819 127
= 17 8820
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
imp 8818 8825
imp 8826 89
= 169 519
imp 8828 89
all 8829
imp 8830 89
imp 1906 325
imp 8831 8832
all 8833
all 8834
imp 8835 89
imp 8827 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
all 8842
imp 8843 89
imp 699 650
imp 683 8845
all 8846
all 8847
imp 8848 89
all 8849
= 2505 5
imp 8851 89
all 8852
imp 8853 89
= 8 364
imp 8855 89
all 8856
imp 8857 89
imp 8858 268
imp 229 8859
all 8860
imp 1906 650
imp 8831 8862
all 8863
all 8864
imp 8865 89
all 8866
imp 8867 89
imp 4954 8868
imp 8861 8869
imp 229 8870
imp 5729 650
imp 511 8872
all 8873
all 8874
imp 8875 89
all 8876
imp 8877 89
imp 4964 8878
imp 271 8879
imp 229 8880
all 8881
= 1092 5
imp 8883 89
all 8884
imp 8885 89
= 956 521
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
imp 518 8891
imp 8892 89
imp 8893 650
imp 511 8894
all 8895
all 8896
imp 8897 89
all 8898
imp 8899 89
imp 8886 8900
imp 271 8901
imp 229 8902
all 8903
all 8904
spec 663 127 1079
spec 8905 112 8906
spec 8882 17 8907
spec 8871 1 8908
mp 229 8909 1079
mp 8781 8910 1079
= 2505 8782
imp 8912 89
all 8913
imp 8914 89
= 2560 8796
imp 8916 89
all 8917
imp 8918 89
imp 8801 4954
imp 8919 8920
+ 127 5
spec 4967 8922 4968
spec 8921 1 8923
= 8922 8922
spec 8913 5 1079
refl 8922
law 8927
mp 8925 8926 8928
intro 8929
mp 8915 8924 8930
mp 8787 8931 1079
mp 8854 8911 8932
* 2033 5
s 8934
= 749 8935
imp 8936 89
all 8937
imp 8938 89
* 1 8935
+ 8940 364
= 17 8941
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
imp 8939 8946
imp 8947 89
= 169 690
imp 8949 89
all 8950
imp 8951 89
imp 8952 5730
all 8953
all 8954
imp 8955 89
imp 8948 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
* 563 112
s 8965
= 562 8966
imp 8967 89
all 8968
imp 8969 89
* 1 8966
+ 8971 127
= 5 8972
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
imp 8970 8977
imp 8978 89
= 127 5581
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 5579 8984
imp 8985 89
= 112 5581
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 5579 8991
imp 8992 89
imp 8986 8993
imp 8831 8994
all 8995
all 8996
imp 8997 89
imp 8979 8998
imp 8999 89
imp 9000 89
all 9001
imp 8858 416
imp 229 9003
all 9004
= 8 512
imp 9006 89
all 9007
imp 9008 89
imp 9009 497
imp 229 9010
all 9011
= 169 5560
imp 9013 89
all 9014
imp 9015 89
+ 5565 17
= 5 9017
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 9016 9022
imp 9023 89
= 364 521
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
imp 518 9029
imp 9030 89
imp 9031 535
imp 8952 9032
all 9033
all 9034
imp 9035 89
imp 9024 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 264 9041
imp 9012 9042
imp 493 9043
imp 264 368
imp 229 9045
all 9046
= 169 384
imp 9048 89
all 9049
imp 9050 89
* 1 384
+ 9052 17
= 5 9053
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
imp 9051 9058
imp 9059 89
= 512 692
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
imp 689 9065
imp 9066 89
= 112 692
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
imp 689 9072
imp 9073 89
imp 9067 9074
imp 511 9075
all 9076
all 9077
imp 9078 89
imp 9060 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 363 9084
imp 9047 9085
imp 359 9086
all 9087
spec 551 1 1079
spec 550 5 9089
spec 9088 112 9090
spec 9044 17 9091
mp 225 9092 1079
mp 9005 9093 1079
= 8797 17
imp 9095 89
all 9096
imp 9097 89
= 113 8796
imp 9099 89
all 9100
imp 9101 89
+ 519 127
= 128 9103
imp 9104 89
all 9105
imp 9106 89
+ 9103 1
= 9108 5
imp 9109 89
all 9110
imp 9111 89
imp 9112 635
imp 9107 9113
= 2505 17
imp 9115 89
all 9116
imp 9117 89
imp 108 8854
imp 9118 9119
all 9120
spec 125 17 1079
spec 9121 8782 9122
spec 9114 5 9123
+ 17 364
= 9125 8782
spec 9100 364 1079
+ 1 112
= 113 9128
spec 15 17 1079
spec 9129 364 9130
mp 9126 9127 9131
intro 9132
mp 9102 9124 9133
mp 9098 9134 1079
mp 117 9094 9135
* 1015 5
s 9137
= 4415 9138
imp 9139 89
all 9140
imp 9141 89
* 1 9138
+ 9143 512
= 17 9144
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
imp 9142 9149
imp 9150 89
= 169 761
imp 9152 89
all 9153
imp 9154 89
imp 9155 5777
all 9156
all 9157
imp 9158 89
imp 9151 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
spec 9165 1 1079
imp 1906 8993
imp 8831 9169
all 9170
all 9171
imp 9172 89
imp 8979 9173
imp 9174 89
spec 8959 17 1079
mp 8979 1079 1079
= 364 1230
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
imp 1229 9182
imp 9183 89
= 127 1230
imp 9185 89
all 9186
imp 9187 89
imp 9188 89
imp 1229 9189
imp 9190 89
imp 9184 9191
imp 1559 9192
= 364 692
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
imp 689 9198
imp 9199 89
imp 9067 9200
imp 9155 9201
all 9202
spec 9203 5 1079
spec 9193 1 9204
mp 8831 9205 1079
imp 8018 9184
imp 1559 9207
imp 5776 9067
imp 9155 9209
all 9210
spec 9211 5 1079
spec 9208 1 9212
mp 8831 9213 1079
mp 1906 9214 1079
mp 8986 9206 9215
intro 9216
intro 9217
gen 9218
gen 9219
mp 9172 9177 9220
intro 9221
mp 9175 9176 9222
intro 9223
mp 8961 9168 9224
intro 9225
intro 9226
mp 8997 1079 1079
intro 9228
intro 9229
mp 8999 1079 9230
intro 9231
dne 9232
mp 8997 9227 9233
intro 9234
intro 9177
intro 9236
mp 8999 1079 9237
intro 9238
dne 9239
mp 8979 9235 9240
intro 9241
mp 9000 9242 1079
mp 9167 1079 9243
intro 9244
gen 9245
mp 9002 9136 9246
intro 9247
dne 9248
mp 8964 1079 9249
intro 9250
gen 9251
mp 8850 8933 9252
intro 9253
dne 9254
intro 9255
mp 8787 1079 1079
intro 9257
intro 9258
mp 8789 1079 9259
intro 9260
dne 9261
mp 8787 9256 9262
intro 9263
mp 8781 1079 1079
intro 9265
intro 9266
mp 8789 1079 9267
intro 9268
dne 9269
mp 8781 9264 9270
intro 9271
mp 8790 1079 1079
intro 9273
intro 9274
mp 8792 1079 9275
intro 9276
dne 9277
mp 8790 9272 9278
intro 9279
mp 8792 1079 4865
intro 9281
dne 9282
mp 229 9280 9283
intro 9284
mp 8793 9285 1079
mp 8844 1079 9286
intro 9287
gen 9288
mp 8795 8812 9289
intro 9290
dne 9291
gen 9292
gen 9293
gen 9294
gen 9295
mp 716 8778 9296
intro 9297
= 169 127
imp 9299 89
all 9300
imp 9301 89
imp 699 8993
imp 9302 9303
all 9304
all 9305
imp 9306 89
all 9307
imp 9308 89
imp 264 9309
all 9310
= 25 17
imp 9312 89
all 9313
imp 9314 89
spec 9310 5 1079
spec 92 5 1079
mp 9315 9316 9317
intro 9318
= 169 561
imp 9320 89
all 9321
imp 9322 89
imp 9323 9303
all 9324
all 9325
imp 9326 89
all 9327
imp 9328 89
imp 423 9329
imp 9310 9330
all 9331
= 2 17
imp 9333 89
all 9334
imp 9335 89
imp 5085 651
all 9337
all 9338
imp 9339 89
all 9340
imp 9341 89
imp 9336 9342
ind 9310
= 0 318
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 307 9349
imp 9350 89
imp 5588 9351
imp 5085 9352
all 9353
all 9354
spec 9340 0 1079
= 169 17
imp 9357 89
all 9358
imp 9359 89
spec 181 5 1079
= 665 0
imp 9362 89
all 9363
imp 9364 89
= 665 5
imp 9366 89
all 9367
imp 9368 89
imp 97 9369
imp 9365 9370
= 562 17
imp 9372 89
all 9373
imp 9374 89
= 562 5
imp 9376 89
all 9377
imp 9378 89
imp 108 9379
imp 9375 9380
all 9381
spec 125 6 1079
spec 9382 0 9383
spec 9371 5 9384
mp 5085 9385 1079
spec 97 5 1079
mp 9336 9386 9387
mp 9360 9361 9388
intro 9389
dne 9390
intro 9391
intro 9392
gen 9393
gen 9394
mp 9355 9356 9395
intro 9396
intro 9397
mp 9343 9344 9398
mp 264 1079 1079
= 169 563
imp 9401 89
all 9402
imp 9403 89
imp 1906 535
imp 9404 9405
all 9406
all 9407
imp 9408 89
all 9409
imp 9410 89
imp 1237 89
all 9412
spec 1959 5 1972
= 169 2033
imp 9415 89
all 9416
imp 9417 89
imp 5729 9074
imp 9418 9419
all 9420
all 9421
imp 9422 89
all 9423
imp 9424 89
* 561 364
s 9426
= 169 9427
imp 9428 89
all 9429
imp 9430 89
* 1 9427
+ 9432 17
= 5 9433
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 9431 9438
imp 9439 89
imp 9200 9074
imp 683 9441
all 9442
all 9443
imp 9444 89
imp 9440 9445
imp 9446 89
imp 9447 89
all 9448
= 59 512
imp 9450 89
all 9451
imp 9452 89
imp 8858 9453
imp 229 9454
all 9455
= 169 772
imp 9457 89
all 9458
imp 9459 89
+ 777 17
= 5 9461
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 9460 9466
imp 9467 89
= 512 1899
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
imp 1897 9473
imp 9474 89
= 112 1899
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
imp 1897 9480
imp 9481 89
imp 9475 9482
imp 8831 9483
all 9484
all 9485
imp 9486 89
imp 9468 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 8858 9492
imp 9456 9493
imp 827 9494
= 59 519
imp 9496 89
all 9497
imp 9498 89
imp 264 9499
imp 229 9500
all 9501
* 283 519
s 9503
= 169 9504
imp 9505 89
all 9506
imp 9507 89
* 1 9504
+ 9509 17
= 5 9510
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
imp 9508 9515
imp 9516 89
= 519 5722
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
imp 5720 9522
imp 9523 89
= 112 5722
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
imp 5720 9529
imp 9530 89
imp 9524 9531
imp 511 9532
all 9533
all 9534
imp 9535 89
imp 9517 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 9009 9541
imp 9502 9542
imp 2051 9543
all 9544
= 690 521
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
imp 518 9550
imp 9551 89
imp 9552 535
imp 511 9553
all 9554
all 9555
imp 9556 89
imp 507 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 264 9562
imp 500 9563
imp 493 9564
all 9565
all 9566
spec 551 5 1079
spec 9567 112 9568
spec 9545 17 9569
spec 9495 1 9570
mp 359 9571 1079
= 8 519
imp 9573 89
all 9574
imp 9575 89
imp 9576 9453
imp 229 9577
spec 9578 1 1079
mp 229 9579 1079
= 128 512
imp 9581 89
all 9582
imp 9583 89
= 25 364
imp 9585 89
all 9586
imp 9587 89
imp 8854 108
imp 9588 9589
spec 125 1 1079
spec 124 112 9591
spec 9590 364 9592
mp 363 9593 1079
mp 9584 9594 1079
mp 9009 9580 9595
intro 9596
intro 9597
gen 9598
mp 371 9572 9599
= 1087 127
imp 9601 89
all 9602
imp 9603 89
= 25 690
imp 9605 89
all 9606
imp 9607 89
imp 8886 108
imp 9608 9609
spec 124 512 9591
spec 9610 112 9611
= 8 690
imp 9613 89
all 9614
imp 9615 89
imp 1889 9616
= 8 761
imp 9618 89
all 9619
imp 9620 89
imp 1906 9621
all 9622
= 8 750
imp 9624 89
all 9625
imp 9626 89
imp 1916 9627
all 9628
all 9629
spec 556 512 1079
spec 9630 364 9631
spec 9623 17 9632
spec 9617 1 9633
mp 1237 9634 1079
mp 9576 9612 9635
mp 9604 9636 1079
mp 363 9600 9637
= 169 1015
imp 9639 89
all 9640
imp 9641 89
imp 5776 9482
imp 9642 9643
all 9644
all 9645
imp 9646 89
all 9647
imp 9648 89
spec 9647 1 1079
imp 6458 89
= 665 519
imp 9652 89
all 9653
imp 9654 89
= 512 1830
imp 9656 89
all 9657
imp 9658 89
imp 9659 89
imp 1829 9660
imp 9661 89
= 127 1830
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
imp 1829 9667
imp 9668 89
imp 9662 9669
imp 9655 9670
= 364 5722
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
imp 5720 9676
imp 9677 89
imp 9524 9678
imp 8952 9679
all 9680
spec 9681 5 1079
spec 9671 1 9682
mp 683 9683 1079
= 7 1423
imp 9685 89
all 9686
imp 9687 89
+ 1428 5
= 956 9689
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
imp 9688 9694
imp 9695 89
imp 9696 9662
imp 9655 9697
imp 5805 9524
imp 8952 9699
all 9700
spec 9701 5 1079
spec 9698 1 9702
mp 683 9703 1079
mp 5729 9704 1079
mp 9200 9684 9705
intro 9706
= 25 512
imp 9708 89
all 9709
imp 9710 89
imp 2007 9369
imp 121 9712
spec 210 5 1079
spec 9713 364 9714
= 665 6
imp 9716 89
all 9717
imp 9718 89
imp 9719 121
spec 252 5 1079
spec 9720 364 9721
mp 9418 9722 1079
mp 9711 9715 9723
mp 9651 9724 1079
mp 683 9707 9725
mp 9074 1079 9726
intro 9727
* 6 690
s 9729
= 169 9730
imp 9731 89
all 9732
imp 9733 89
* 1 9730
+ 9735 17
= 127 9736
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
imp 9734 9741
imp 9742 89
subst 819 5 364 1079 8243
= 7 4421
imp 9745 89
all 9746
imp 9747 89
+ 4426 5
= 750 9749
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
imp 9748 9754
imp 9755 89
= 127 4925
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
imp 4924 9761
imp 9762 89
= 562 4421
imp 9764 89
all 9765
imp 9766 89
+ 4426 127
= 750 9768
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
imp 9767 9773
imp 9774 89
= 749 4507
imp 9776 89
all 9777
imp 9778 89
+ 4512 364
= 956 9780
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
imp 9779 9785
imp 9786 89
= 7 4507
imp 9788 89
all 9789
imp 9790 89
+ 4512 5
= 956 9792
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
imp 9791 9797
imp 9798 89
imp 9799 4251
imp 9787 9800
= 169 4592
imp 9802 89
all 9803
imp 9804 89
+ 4597 17
= 945 9806
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
imp 9805 9811
imp 9812 89
= 7 4592
imp 9814 89
all 9815
imp 9816 89
+ 4597 5
= 945 9818
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 9817 9823
imp 9824 89
imp 9825 104
imp 9813 9826
all 9827
* 283 945
s 9829
= 169 9830
imp 9831 89
all 9832
imp 9833 89
* 1 9830
+ 9835 17
= 1265 9836
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
imp 9834 9841
imp 9842 89
= 7 9830
imp 9844 89
all 9845
imp 9846 89
+ 9835 5
= 1265 9848
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
imp 9847 9853
imp 9854 89
imp 9855 104
imp 9843 9856
all 9857
all 9858
= 1374 462
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
imp 460 9864
imp 9865 89
= 1374 617
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
imp 616 9871
imp 9872 89
imp 9873 104
imp 9866 9874
all 9875
all 9876
all 9877
spec 630 761 1079
spec 9878 690 9879
spec 9859 364 9880
spec 9828 112 9881
spec 9801 1 9882
mp 9775 9883 1079
mp 9756 9884 1079
subst 9763 112 1 9885 1079
intro 9886
* 6 750
s 9888
= 169 9889
imp 9890 89
all 9891
imp 9892 89
* 1 9889
+ 9894 17
= 956 9895
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 9893 9900
imp 9901 89
= 1 512
refl 364
law 9904
subst 9903 364 5 9744 9905
subst 9902 5 364 9906 1079
mp 9756 9887 9907
subst 9743 364 5 9744 9908
mp 9074 1079 9909
intro 9910
mp 9651 9728 9911
intro 9912
dne 9913
intro 9914
intro 9915
gen 9916
gen 9917
mp 9422 9650 9918
intro 9919
intro 9920
mp 9444 1079 1079
intro 9922
intro 9923
mp 9446 1079 9924
intro 9925
dne 9926
mp 9444 9921 9927
intro 9928
mp 9440 1079 1079
intro 9930
intro 9931
mp 9446 1079 9932
intro 9933
dne 9934
mp 9440 9929 9935
intro 9936
mp 9447 9937 1079
mp 9649 1079 9938
intro 9939
gen 9940
mp 9449 9638 9941
intro 9942
dne 9943
mp 9425 1079 9944
intro 9945
gen 9946
mp 9413 9414 9947
intro 9948
dne 9949
mp 9411 1079 9950
intro 9951
gen 9952
mp 9308 9400 9953
intro 9954
dne 9955
intro 9956
= 25 168
imp 9958 89
all 9959
imp 9960 89
imp 186 108
imp 9961 9962
spec 124 193 9591
spec 9963 17 9964
spec 102 1 1079
mp 102 9965 9966
mp 423 9967 1079
mp 264 9957 9968
intro 9969
intro 9970
gen 9971
mp 9332 9399 9972
mp 9311 9319 9973
intro 9974
intro 9975
intro 9976
gen 9977
gen 9978
gen 9979
gen 9980
mp 664 9298 9981
intro 9982
+ 470 5
= 9984 364
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
imp 616 9989
imp 9990 89
+ 470 17
= 9992 364
imp 9993 89
all 9994
imp 9995 89
imp 9996 89
imp 460 9997
imp 9998 89
= 665 9427
imp 10000 89
all 10001
imp 10002 89
* 9427 1
+ 10004 112
= 10005 512
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
imp 10003 10010
imp 10011 89
= 7 9427
imp 10013 89
all 10014
imp 10015 89
+ 10004 5
= 10017 512
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
imp 10016 10022
imp 10023 89
imp 10024 1796
imp 10012 10025
* 772 1
+ 10027 17
= 10028 519
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
imp 9460 10033
imp 10034 89
+ 10027 5
= 10036 519
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 1946 10041
imp 10042 89
imp 10043 104
imp 10035 10044
all 10045
= 587 690
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
imp 586 10051
imp 10052 89
= 289 690
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
imp 287 10058
imp 10059 89
imp 10060 104
imp 10053 10061
all 10062
all 10063
spec 606 127 1079
spec 10064 302 10065
spec 10046 5 10066
spec 10026 1 10067
+ 9432 5
= 512 10069
imp 10070 89
all 10071
imp 10072 89
imp 10073 89
imp 10016 10074
imp 10075 89
imp 10076 10024
* 514 1
+ 10078 5
= 10079 519
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
imp 518 10084
imp 10085 89
imp 528 10086
all 10087
= 690 318
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 307 10093
imp 10094 89
= 309 690
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
imp 307 10100
imp 10101 89
imp 10095 10102
all 10103
all 10104
spec 611 127 1079
spec 10105 112 10106
spec 10088 17 10107
spec 10077 5 10108
mp 469 10109 1079
mp 9999 10068 10110
spec 10077 1 10108
mp 624 10112 1079
mp 9991 10111 10113
intro 10114
intro 10115
gen 10116
gen 10117
gen 10118
gen 10119
gen 10120
mp 631 9983 10121
intro 10122
mp 307 1079 1079
intro 10124
intro 10125
mp 324 1079 10126
intro 10127
dne 10128
mp 307 1079 10129
mp 322 1079 1079
intro 10131
intro 10132
mp 324 1079 10133
intro 10134
dne 10135
spec 9994 1 1079
* 428 5
+ 10138 17
= 10139 1
subst 4243 127 318 1079 4245
= 10139 42
= 470 461
spec 66 303 1079
spec 10143 1 10144
refl 309
law 10146
subst 10142 308 317 10145 10147
subst 10140 318 127 10141 10148
mp 310 10137 10149
intro 10150
mp 9996 1079 10151
intro 10152
gen 10153
mp 321 10136 10154
intro 10155
dne 10156
mp 313 10130 10157
intro 10158
intro 10159
gen 10160
gen 10161
gen 10162
gen 10163
mp 612 10123 10164
intro 10165
imp 573 89
all 10167
= 112 17
+ 568 17
= 569 10170
+ 1 127
= 10172 9128
= 127 112
imp 10173 10174
= 2506 13
= 364 5
imp 10176 10177
all 10178
spec 46 112 1079
spec 10179 17 10180
spec 10175 568 10181
* 563 17
+ 10183 127
= 10184 1
+ 2083 112
+ 10183 112
= 10186 10187
imp 264 1796
imp 121 10189
spec 214 5 1079
spec 10190 1 10191
= 665 563
imp 10193 89
all 10194
imp 10195 89
= 562 2033
imp 10197 89
all 10198
imp 10199 89
+ 8813 112
= 10201 512
+ 2083 127
= 10203 512
imp 10204 204
imp 10202 10205
imp 10200 10206
= 749 1015
imp 10208 89
all 10209
imp 10210 89
+ 8934 127
= 10212 519
* 2033 1
+ 10214 364
= 10215 519
imp 10216 204
imp 10213 10217
imp 10211 10218
all 10219
= 4415 1097
imp 10221 89
all 10222
imp 10223 89
+ 9137 364
= 10225 690
* 1015 1
+ 10227 17
= 10228 690
imp 10229 204
imp 10226 10230
imp 10224 10231
all 10232
all 10233
= 562 1154
imp 10235 89
all 10236
imp 10237 89
* 1097 5
+ 10239 112
= 10240 761
* 1097 1
+ 10242 17
= 10243 761
imp 10244 204
imp 10241 10245
imp 10238 10246
all 10247
all 10248
all 10249
= 569 750
= 572 750
imp 10252 204
imp 10251 10253
imp 567 10254
all 10255
all 10256
all 10257
all 10258
spec 581 364 1079
spec 10259 127 10260
spec 10250 17 10261
spec 10234 112 10262
spec 10220 1 10263
spec 10207 5 10264
mp 10196 10265 1079
mp 573 10266 1079
mp 570 10267 1079
mp 108 10192 10268
= 749 2033
imp 10270 89
all 10271
imp 10272 89
= 10184 512
= 10186 512
imp 10275 264
imp 10274 10276
imp 10273 10277
= 4415 1015
imp 10279 89
all 10280
imp 10281 89
+ 8934 364
= 10283 519
+ 10214 127
= 10285 519
imp 10286 204
imp 10284 10287
imp 10282 10288
all 10289
= 4501 1097
imp 10291 89
all 10292
imp 10293 89
+ 9137 512
= 10295 690
imp 10296 10230
imp 10294 10297
all 10298
all 10299
spec 10250 112 10261
spec 10300 17 10301
spec 10290 5 10302
spec 10278 1 10303
mp 567 10304 1079
mp 570 10305 1079
mp 573 10306 1079
mp 204 10269 10307
subst 819 5 1 10308 8243
subst 1669 1 5 10309 1671
refl 10170
law 10311
subst 10188 5 1 10310 10312
= 1 10201
refl 572
law 10315
subst 10314 572 364 1079 10316
subst 6460 572 10170 10313 10317
subst 10185 364 10170 10318 1079
mp 10171 10182 10319
mp 10169 1079 10320
intro 10321
gen 10322
mp 10168 1079 10323
intro 10324
dne 10325
mp 37 1079 10326
intro 10327
gen 10328
mp 590 1079 10329
intro 10330
dne 10331
intro 10332
mp 598 1079 1079
intro 10334
intro 10335
mp 600 1079 10336
intro 10337
dne 10338
mp 598 10333 10339
intro 10340
mp 287 1079 1079
intro 10342
intro 10343
mp 600 1079 10344
intro 10345
dne 10346
mp 287 10341 10347
intro 10348
mp 601 10349 1079
intro 10350
mp 591 1079 1079
intro 10352
intro 10353
mp 593 1079 10354
intro 10355
dne 10356
mp 591 10351 10357
intro 10358
mp 586 1079 1079
intro 10360
intro 10361
mp 593 1079 10362
intro 10363
dne 10364
mp 586 10359 10365
intro 10366
mp 594 10367 1079
intro 10368
intro 10369
gen 10370
gen 10371
gen 10372
gen 10373
mp 607 10166 10374
intro 10375
s 10184
+ 10377 1
= 10378 10184
imp 10379 89
all 10380
imp 10381 89
spec 181 569 1079
+ 10201 1
= 10384 10184
imp 10385 89
all 10386
imp 10387 89
= 10378 10201
imp 10389 89
all 10390
imp 10391 89
* 2033 112
+ 10393 364
s 10394
+ 10395 1
* 2033 17
+ 10397 127
= 10396 10398
imp 10399 89
all 10400
imp 10401 89
+ 10398 1
= 10403 5
imp 10404 89
all 10405
imp 10406 89
= 10396 5
imp 10408 89
all 10409
imp 10410 89
imp 10407 10411
imp 10402 10412
* 1015 127
+ 10414 512
s 10415
+ 10416 1
= 10417 17
imp 10418 89
all 10419
imp 10420 89
= 10417 5
imp 10422 89
all 10423
imp 10424 89
imp 108 10425
imp 10421 10426
all 10427
s 569
spec 125 10429 1079
spec 10428 572 10430
spec 10413 569 10431
+ 10183 563
+ 10433 1
= 10434 10201
imp 10435 89
all 10436
imp 10437 89
= 10378 10433
imp 10439 89
all 10440
imp 10441 89
+ 10393 2033
= 10396 10443
imp 10444 89
all 10445
imp 10446 89
+ 10443 1
= 10448 5
imp 10449 89
all 10450
imp 10451 89
imp 10452 10411
imp 10447 10453
+ 568 561
spec 10428 10455 10430
spec 10454 572 10456
+ 10183 561
+ 10458 1
= 10459 10433
imp 10460 89
all 10461
imp 10462 89
= 10378 10458
imp 10464 89
all 10465
imp 10466 89
+ 10393 563
= 10396 10468
imp 10469 89
all 10470
imp 10471 89
+ 10468 1
= 10473 5
imp 10474 89
all 10475
imp 10476 89
imp 10477 10411
imp 10472 10478
+ 568 283
spec 10428 10480 10430
spec 10479 10455 10481
= 10429 10480
= 10377 1
imp 10484 10411
spec 110 10429 1079
spec 10485 10480 10486
= 1 10458
addS 568 112
law 10489
refl 10480
law 10491
subst 10488 10480 10429 10490 10492
mp 10483 10487 10493
mp 10467 10482 10494
+ 10183 1
= 10496 10183
imp 10497 89
all 10498
imp 10499 89
+ 10393 1
= 10501 10393
imp 10502 89
all 10503
imp 10504 89
= 749 5
imp 10506 89
all 10507
imp 10508 89
+ 10393 5
= 10473 10510
imp 10511 89
all 10512
imp 10513 89
imp 10509 10514
imp 10505 10515
+ 10414 1
= 10517 10414
imp 10518 89
all 10519
imp 10520 89
+ 10414 17
+ 10522 1
+ 10414 5
= 10523 10524
imp 10525 89
all 10526
imp 10527 89
imp 108 10528
imp 10521 10529
all 10530
* 1097 364
+ 10532 1
= 10533 112
imp 10534 89
all 10535
imp 10536 89
+ 10532 17
+ 10538 1
= 10539 135
imp 10540 89
all 10541
imp 10542 89
imp 108 10543
imp 10537 10544
all 10545
all 10546
spec 144 568 1079
spec 10547 568 10548
spec 10531 283 10549
spec 10516 561 10550
spec 92 568 1079
mp 10500 10551 10552
mp 567 10553 1079
mp 10463 10495 10554
mp 10442 10457 10555
+ 8813 1
= 10557 10201
imp 10558 89
all 10559
imp 10560 89
= 10434 8813
imp 10562 89
all 10563
imp 10564 89
= 10448 10397
imp 10566 89
all 10567
imp 10568 89
+ 10397 1
= 10570 5
imp 10571 89
all 10572
imp 10573 89
imp 10574 10452
imp 10569 10575
+ 10414 1015
+ 10577 1
= 10578 17
imp 10579 89
all 10580
imp 10581 89
= 10578 5
imp 10583 89
all 10584
imp 10585 89
imp 108 10586
imp 10582 10587
all 10588
spec 125 10455 1079
spec 10589 571 10590
spec 10576 572 10591
* 563 168
+ 10593 1
= 10594 8813
imp 10595 89
all 10596
imp 10597 89
= 10434 10593
imp 10599 89
all 10600
imp 10601 89
* 2033 283
= 10448 10603
imp 10604 89
all 10605
imp 10606 89
+ 10603 1
= 10608 5
imp 10609 89
all 10610
imp 10611 89
imp 10612 10452
imp 10607 10613
* 561 6
spec 10589 10615 10590
spec 10614 571 10616
= 10455 10615
= 10433 1
imp 10619 10452
spec 110 10455 1079
spec 10620 10615 10621
= 1 10593
mulS 561 5
law 10624
refl 10615
law 10626
subst 10623 10615 10455 10625 10627
mp 10618 10622 10628
mp 10602 10617 10629
= 749 563
imp 10631 89
all 10632
imp 10633 89
= 4415 2033
imp 10635 89
all 10636
imp 10637 89
= 10608 8934
imp 10639 89
all 10640
imp 10641 89
imp 9369 10642
imp 10638 10643
= 4501 1015
imp 10645 89
all 10646
imp 10647 89
* 1015 17
+ 10649 1
= 10650 9137
imp 10651 89
all 10652
imp 10653 89
imp 108 10654
imp 10648 10655
all 10656
= 4586 112
imp 10658 89
all 10659
imp 10660 89
* 1097 17
+ 10662 1
= 10663 148
imp 10664 89
all 10665
imp 10666 89
imp 108 10667
imp 10661 10668
all 10669
all 10670
spec 157 561 1079
spec 10671 561 10672
spec 10657 6 10673
spec 10644 1 10674
spec 92 561 1079
mp 10634 10675 10676
mp 186 10677 1079
mp 10598 10630 10678
mp 10565 10592 10679
= 572 572
spec 10559 17 1079
mp 10681 10682 10316
intro 10683
mp 10561 10680 10684
mp 10438 10556 10685
mp 10392 10432 10686
= 572 569
= 10201 1
imp 10689 10407
spec 110 572 1079
spec 10690 569 10691
= 1 10184
refl 569
law 10694
subst 10693 569 364 1079 10695
subst 10689 364 569 10696 1079
mp 10688 10692 10697
mp 10388 10687 10698
mp 10382 10383 10699
intro 10700
imp 204 89
spec 559 1 1079
spec 558 5 10703
mp 10702 10704 1079
mp 186 10701 10705
intro 10706
dne 10707
intro 10708
intro 10709
intro 10710
gen 10711
gen 10712
gen 10713
gen 10714
gen 10715
gen 10716
mp 582 10376 10717
intro 10718
spec 210 1 1079
spec 209 5 10720
imp 272 264
spec 206 5 1079
spec 10722 1 10723
mp 200 10724 1079
mp 204 10721 10725
imp 1796 121
spec 110 5 1079
spec 10727 1 10728
subst 1669 1 5 1079 1671
mp 104 10729 10730
mp 108 1079 10731
intro 10732
mp 4483 10726 10733
intro 10734
gen 10735
gen 10736
mp 560 10719 10737
intro 10738
+ 5 317
= 10740 127
spec 9586 317 1079
* 5 428
+ 17 10743
= 10744 1
= 25 42
spec 15 5 1079
spec 10746 317 10747
subst 10745 318 127 10141 10748
mp 10741 10742 10749
intro 10750
mp 9588 1079 10751
intro 10752
gen 10753
mp 321 10136 10754
intro 10755
dne 10756
intro 10757
gen 10758
gen 10759
gen 10760
gen 10761
mp 557 10739 10762
intro 10763
= 7 127
imp 10765 89
all 10766
imp 10767 89
* 6 364
s 10769
* 10770 1
* 9427 17
s 10772
= 10771 10773
imp 10774 89
all 10775
imp 10776 89
imp 10768 10777
all 10778
imp 10779 89
all 10780
imp 204 368
imp 229 10782
all 10783
* 6 512
s 10785
* 10786 1
* 876 17
s 10788
= 10787 10789
imp 10790 89
all 10791
imp 10792 89
imp 423 10793
all 10794
imp 10795 89
all 10796
imp 10797 89
imp 10784 10798
imp 359 10799
spec 442 17 1079
spec 10800 5 10801
mp 493 10802 1079
mp 500 10803 1079
+ 9432 112
= 5 10805
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
imp 10003 10810
imp 10811 89
imp 699 9074
imp 683 10813
all 10814
all 10815
imp 10816 89
imp 10812 10817
imp 10818 89
imp 10819 89
all 10820
imp 10821 89
s 10138
* 427 364
+ 10824 17
* 10823 10825
+ 364 10826
= 10827 462
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
imp 460 10832
imp 10833 89
* 772 112
s 10835
* 771 519
+ 10837 127
* 10836 10838
+ 519 10839
= 10840 521
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
imp 518 10845
imp 10846 89
imp 528 10847
imp 511 10848
all 10849
all 10850
imp 10851 89
imp 10834 10852
imp 10853 89
s 308
* 302 127
+ 10856 5
* 10855 10857
+ 127 10858
spec 10820 10859 1079
= 25 427
imp 10861 89
all 10862
imp 10863 89
imp 121 9719
spec 175 5 1079
spec 10865 302 10866
= 128 427
imp 10868 89
all 10869
imp 10870 89
= 25 127
imp 10872 89
all 10873
imp 10874 89
= 113 364
imp 10876 89
all 10877
imp 10878 89
imp 8854 121
imp 10879 10880
= 128 17
imp 10882 89
all 10883
imp 10884 89
imp 108 635
imp 10885 10886
all 10887
spec 125 5 1079
spec 10888 112 10889
spec 10881 302 10890
mp 10875 10891 1079
+ 1703 1
= 10893 427
imp 10894 89
all 10895
imp 10896 89
= 128 1703
imp 10898 89
all 10899
imp 10900 89
= 2505 918
imp 10902 89
all 10903
imp 10904 89
+ 918 1
= 10906 5
imp 10907 89
all 10908
imp 10909 89
imp 10910 8854
imp 10905 10911
= 2560 17
imp 10913 89
all 10914
imp 10915 89
imp 108 4954
imp 10916 10917
all 10918
spec 125 112 1079
spec 10919 717 10920
spec 10912 302 10921
= 112 717
imp 4251 8854
spec 110 112 1079
spec 10924 717 10925
= 1 1703
spec 56 112 1079
refl 717
law 10929
subst 10927 717 112 10928 10930
mp 10923 10926 10931
mp 10901 10922 10932
= 128 127
imp 10934 89
all 10935
imp 10936 89
= 10906 568
imp 10938 89
all 10939
imp 10940 89
imp 8854 10941
imp 1929 10942
+ 4264 1
= 10944 8813
imp 10945 89
all 10946
imp 10947 89
imp 108 10948
imp 1980 10949
all 10950
= 10944 148
imp 10952 89
all 10953
imp 10954 89
imp 108 10955
imp 493 10956
all 10957
all 10958
spec 157 51 1079
spec 10959 168 10960
spec 10951 112 10961
spec 10943 112 10962
spec 220 17 1079
mp 1596 10963 10964
spec 92 112 1079
mp 10937 10965 10966
mp 10897 10933 10967
mp 10871 10892 10968
mp 10864 10867 10969
mp 460 1079 10970
* 1 10857
+ 10972 127
* 10973 303
+ 10974 5
= 10859 10975
spec 10829 10973 1079
s 470
* 10978 10825
+ 364 10979
* 1 10825
+ 10981 364
* 10982 428
+ 10983 17
= 10980 10984
s 10004
* 9426 512
+ 10987 5
* 10986 10988
+ 512 10989
* 1 10988
+ 10991 512
* 10992 9427
+ 10993 5
= 10990 10994
all 10995
s 10027
* 771 17
+ 10998 5
* 10997 10999
+ 17 11000
* 1 10999
+ 11002 17
* 11003 772
+ 11004 5
= 11001 11005
all 11006
all 11007
spec 455 302 1079
spec 11008 127 11009
spec 10996 5 11010
spec 10985 1 11011
mp 10976 10977 11012
intro 11013
mp 10831 10971 11014
intro 11015
mp 10834 1079 11016
= 10078 10839
imp 11018 89
all 11019
imp 11020 89
= 690 9510
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
imp 9508 11026
imp 11027 89
* 9504 1
= 11029 5
imp 11030 89
all 11031
imp 11032 89
+ 690 5
= 11034 9510
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
imp 9508 11039
imp 11040 89
imp 11033 11041
imp 11028 11042
+ 10987 112
* 10773 11044
* 561 690
s 11046
= 169 11047
imp 11048 89
all 11049
imp 11050 89
* 1 11047
+ 11052 17
= 761 11053
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 11051 11058
imp 11059 89
* 11047 1
= 11061 5
imp 11062 89
all 11063
imp 11064 89
+ 761 5
= 11066 11053
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
imp 11051 11071
imp 11072 89
imp 11065 11073
imp 11060 11074
all 11075
* 1329 1
= 11077 5
imp 11078 89
all 11079
imp 11080 89
+ 750 5
= 11082 1335
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
imp 1333 11087
imp 11088 89
imp 11081 11089
imp 1342 11090
all 11091
all 11092
+ 956 5
= 11094 462
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
imp 460 11099
imp 11100 89
imp 474 11101
imp 8029 11102
all 11103
all 11104
all 11105
spec 488 512 1079
spec 11106 364 11107
spec 11093 5 11108
spec 11076 1 11109
spec 11043 11045 11110
mp 528 11111 1079
= 10078 10836
imp 11113 89
all 11114
imp 11115 89
* 4436 127
s 11117
= 11029 11118
imp 11119 89
all 11120
imp 11121 89
* 11118 5
= 11029 11123
imp 11124 89
all 11125
imp 11126 89
imp 11122 11127
= 11061 17
imp 11129 89
all 11130
imp 11131 89
= 11061 69
imp 11133 89
all 11134
imp 11135 89
imp 11132 11136
all 11137
spec 249 10770 1079
spec 11138 10773 11139
spec 11128 11044 11140
= 7 512
imp 11142 89
all 11143
imp 11144 89
* 8048 1
= 11146 11118
imp 11147 89
all 11148
imp 11149 89
imp 11145 11150
spec 11151 5 1079
mp 511 11152 1079
mp 11116 11141 11153
mp 11021 11112 11154
intro 11155
intro 11156
gen 11157
gen 11158
mp 10851 11017 11159
intro 11160
mp 10854 10860 11161
intro 11162
mp 10822 1079 11163
intro 11164
gen 11165
mp 10781 10804 11166
intro 11167
dne 11168
intro 11169
intro 11170
intro 11171
gen 11172
gen 11173
gen 11174
gen 11175
mp 552 10764 11176
intro 11177
mp 460 1079 1079
intro 11179
intro 11180
mp 468 1079 11181
intro 11182
dne 11183
mp 460 1079 11184
mp 466 1079 1079
intro 11186
intro 11187
mp 468 1079 11188
intro 11189
dne 11190
+ 512 17
= 11192 10805
imp 11193 89
all 11194
imp 11195 89
= 10004 17
imp 11197 89
all 11198
+ 519 112
+ 777 127
= 11200 11201
imp 11202 89
all 11203
imp 11204 89
* 8 9427
+ 11206 112
= 11192 11207
spec 11203 8 1079
* 18 772
+ 11210 127
= 9128 11211
* 5 9427
+ 11213 112
= 1 519
refl 512
law 11216
subst 11215 512 11214 1079 11217
* 17 772
+ 11219 127
+ 11220 1
= 11221 11211
* 772 5
= 1 11223
refl 10004
law 11225
subst 11224 10004 17 1079 11226
subst 2024 17 10004 11227 2026
+ 11220 11223
= 11229 1
* 127 364
* 1 11231
* 5 11231
+ 2139 112
+ 11233 11234
+ 5 11235
+ 2284 11236
+ 11232 11237
+ 1 11238
= 1 11211
= 11211 1
+ 11233 2139
+ 5 11242
+ 2284 11243
+ 11232 11244
+ 1 11245
+ 11246 112
* 364 512
* 5 11248
* 5 512
* 17 11248
+ 11251 2181
+ 17 11252
+ 11250 11253
+ 11249 11254
+ 5 11255
+ 11256 127
= 11257 1
+ 11245 112
+ 1 11259
+ 11255 127
+ 5 11261
= 11262 8
= 11261 1
+ 11244 112
+ 11232 11265
+ 11254 127
+ 11249 11267
+ 11249 1
= 11268 11269
= 11267 1
+ 11243 112
+ 2284 11272
+ 11253 127
+ 11250 11274
+ 11250 1
= 11275 11276
= 11274 1
+ 11242 112
+ 5 11279
+ 11252 127
+ 17 11281
= 11282 25
+ 11252 1
+ 2181 1
+ 11251 11285
= 11284 11286
* 512 519
* 112 11288
+ 11289 5
+ 11290 1
+ 11289 8
= 11291 11292
all 11293
spec 23 11233 1079
spec 11294 2139 11295
spec 11287 112 11296
refl 11280
law 11298
subst 11283 11279 11235 11297 11299
+ 11253 1
+ 17 11284
= 11301 11302
+ 112 8
= 159 11304
all 11305
spec 23 5 1079
spec 11306 11242 11307
spec 11303 112 11308
subst 11278 11280 11236 11300 11309
refl 11273
law 11311
subst 11277 11272 11236 11310 11312
+ 11254 1
+ 11250 11301
= 11314 11315
* 17 519
+ 11317 5
+ 11318 1
+ 11317 8
= 11319 11320
all 11321
spec 23 2284 1079
spec 11322 11243 11323
spec 11316 112 11324
subst 11271 11273 11237 11313 11325
refl 11266
law 11327
subst 11270 11265 11237 11326 11328
+ 11255 1
+ 11249 11314
= 11330 11331
* 17 11288
+ 11333 5
+ 11334 1
+ 11333 8
= 11335 11336
all 11337
spec 23 11232 1079
spec 11338 11244 11339
spec 11332 112 11340
subst 11264 11266 11238 11329 11341
refl 11260
law 11343
subst 11263 11259 11238 11342 11344
+ 11256 1
+ 5 11330
= 11346 11347
spec 22 11245 3083
spec 11348 112 11349
subst 11258 11260 11239 11345 11350
= 11211 10172
= 11210 1
+ 11231 364
+ 51 11354
* 13 11355
+ 5 17
+ 11248 512
+ 51 11358
* 11357 11359
= 11360 1
+ 11232 2284
+ 1 11362
+ 11363 11243
+ 11249 11250
+ 5 11365
+ 11366 11253
= 11367 1
+ 11362 11243
+ 1 11369
+ 11365 11253
+ 5 11371
= 11372 8
+ 11365 1
+ 11249 11276
= 11374 11375
spec 11338 2284 11339
spec 11376 11243 11377
refl 11370
law 11379
subst 11373 11369 11245 11378 11380
+ 11366 1
+ 5 11374
= 11382 11383
spec 22 11362 3083
spec 11384 11243 11385
subst 11368 11370 11246 11381 11386
* 1 11355
* 5 11355
+ 11388 11389
* 5 11359
* 17 11359
+ 11391 11392
= 11393 1
+ 11363 11389
+ 11366 11392
= 11396 11382
= 11392 1
* 5 51
* 5 11354
+ 11399 11400
* 17 51
* 17 11358
+ 11402 11403
= 11404 1
+ 5 11400
+ 17 11403
= 11407 25
+ 11248 1
* 17 11409
+ 11251 70
= 11410 11411
* 112 8
+ 148 238
= 11413 11414
all 11415
spec 74 5 1079
spec 11416 11231 11417
spec 11412 364 11418
refl 11406
law 11420
subst 11408 11400 11242 11419 11421
+ 1 11403
= 11404 11423
spec 53 5 1079
refl 11401
law 11426
subst 11424 11399 5 11425 11427
subst 11405 11406 11243 11422 11428
* 17 216
+ 11402 70
= 11430 11431
spec 11416 51 11417
spec 11432 11354 11433
subst 11398 11401 11243 11429 11434
refl 11395
law 11436
subst 11397 11389 11243 11435 11437
+ 1 11392
= 11393 11439
= 11391 1
* 1 11354
+ 52 11442
* 5 11358
+ 11399 11444
= 11445 1
+ 1 11442
+ 5 11444
= 11448 8
* 5 11409
+ 11249 59
= 11450 11451
spec 74 1 1079
spec 73 11231 11453
spec 11452 364 11454
refl 11447
law 11456
subst 11449 11442 11362 11455 11457
+ 1 11444
= 11445 11459
spec 53 1 1079
refl 11443
law 11462
subst 11460 52 1 11461 11463
subst 11446 11447 11363 11458 11464
* 5 216
+ 11399 59
= 11466 11467
spec 73 51 11453
spec 11468 11354 11469
subst 11441 11443 11363 11465 11470
refl 11390
law 11472
subst 11440 11388 11363 11471 11473
subst 11394 11395 11364 11438 11474
* 11357 1
+ 59 70
= 11476 11477
spec 80 1 1079
spec 79 5 11479
spec 11478 11355 11480
subst 11361 11390 11364 11475 11481
subst 11361 11364 11246 11387 11482
* 13 9427
* 11357 772
= 11485 11476
= 772 1
+ 11354 51
+ 11358 51
= 11489 1
+ 11231 2483
+ 11248 216
+ 51 11409
= 11492 11493
+ 11288 8
+ 11288 1
+ 5 11496
= 11495 11497
all 11498
spec 34 11231 1079
spec 11499 51 11500
spec 11494 364 11501
+ 11231 2510
+ 512 51
+ 11248 11504
= 11505 11409
+ 1 512
= 2560 11507
spec 15 364 1079
spec 11508 51 11509
refl 11503
law 11511
subst 11506 2510 2483 11510 11512
+ 11358 1
+ 11248 2560
= 11514 11515
+ 11288 5
+ 11517 1
= 11518 11495
all 11519
spec 23 11231 1079
spec 11520 364 11521
spec 11516 51 11522
subst 11490 11503 11491 11513 11523
subst 11490 11491 11355 11502 11524
s 11354
= 1 11489
+ 11354 0
s 11528
+ 11358 0
s 11530
= 11531 193
add0 11354
law 11533
refl 11529
law 11535
subst 11532 11528 11354 11534 11536
addS 11354 0
law 11538
subst 11490 11529 11526 11537 11539
refl 11488
law 11541
subst 11527 11488 11526 11540 11542
= 772 193
= 771 1
* 2481 364
* 2483 512
= 11547 1
+ 364 11231
spec 11508 11231 11509
+ 918 11231
+ 1243 11248
+ 1 11248
= 11552 11553
spec 56 364 1079
refl 11551
law 11556
subst 11554 918 364 11555 11557
spec 2922 364 2923
subst 11548 11551 11549 11558 11559
subst 11548 11549 11354 11550 11560
* 1 512
= 771 11562
refl 9426
law 11564
subst 11563 561 2481 2529 11565
subst 11545 11546 11354 11561 11566
refl 9427
law 11568
subst 11544 9426 11354 11567 11569
subst 11487 11526 11488 11543 11570
subst 11487 11488 11355 11525 11571
refl 11484
law 11573
subst 11486 9427 11355 11572 11574
= 11210 777
spec 10746 1 10747
refl 11206
law 11578
subst 11576 8 13 11577 11579
subst 11353 11484 11356 11575 11580
subst 11353 11356 11246 11483 11581
refl 11207
law 11583
subst 11352 11206 11246 11582 11584
subst 11241 11247 11239 11351 11585
subst 11240 11207 11239 11586 11584
+ 11236 11363
+ 2181 127
+ 11251 11589
+ 17 11590
+ 11591 11366
= 11592 1
+ 2284 11235
+ 11232 11594
+ 1 11595
+ 5 11596
+ 11250 11590
+ 11249 11598
+ 5 11599
+ 17 11600
= 11601 1
+ 5 11595
+ 1 11603
+ 17 11599
+ 5 11605
= 11606 8
= 11605 1
+ 5 11594
+ 11232 11609
+ 17 11598
+ 11249 11611
= 11612 11269
+ 17 11276
+ 11250 25
= 11614 11615
+ 5 113
= 11304 11617
all 11618
spec 34 5 1079
spec 11619 2284 11620
spec 11616 11235 11621
refl 11610
law 11623
subst 11613 11609 11237 11622 11624
+ 17 11269
+ 11249 25
= 11626 11627
spec 11619 11232 11620
spec 11628 11594 11629
subst 11608 11610 11238 11625 11630
refl 11604
law 11632
subst 11607 11603 11238 11631 11633
spec 11619 1 11620
spec 32 11595 11635
subst 11602 11604 11239 11634 11636
+ 11235 11363
+ 5 11638
+ 11590 11366
+ 17 11640
= 11641 25
= 11640 1
+ 2284 11234
+ 11232 11644
+ 1 11645
+ 11233 11646
+ 11250 11589
+ 11249 11648
+ 5 11649
+ 11251 11650
= 11651 1
+ 11233 11645
+ 1 11653
+ 11251 11649
+ 5 11655
= 11656 8
= 11655 1
+ 11233 11644
+ 11232 11659
+ 11251 11648
+ 11249 11661
= 11662 11269
+ 11251 11276
+ 11251 1
+ 11250 11665
= 11664 11666
+ 11289 1
+ 5 11668
= 11292 11669
all 11670
spec 34 11233 1079
spec 11671 2284 11672
spec 11667 11234 11673
refl 11660
law 11675
subst 11663 11659 11594 11674 11676
+ 11251 11269
+ 11249 11665
= 11678 11679
spec 11671 11232 11672
spec 11680 11644 11681
subst 11658 11660 11595 11677 11682
refl 11654
law 11684
subst 11657 11653 11595 11683 11685
+ 11251 8
+ 5 11665
= 11687 11688
spec 11671 1 11672
spec 11689 11645 11690
subst 11652 11654 11596 11686 11691
+ 11234 11363
+ 11233 11693
+ 11589 11366
+ 11251 11695
= 11696 11665
= 11695 1
+ 2284 112
+ 11232 11699
+ 1 11700
+ 2139 11701
+ 11250 127
+ 11249 11703
+ 5 11704
+ 2181 11705
= 11706 1
+ 2139 11700
+ 1 11708
+ 2181 11704
+ 5 11710
= 11711 8
= 11710 1
+ 2139 11699
+ 11232 11714
+ 2181 11703
+ 11249 11716
= 11717 11269
+ 2181 11276
+ 11250 11285
= 11719 11720
* 112 519
+ 11722 8
+ 11722 1
+ 5 11724
= 11723 11725
all 11726
spec 34 2139 1079
spec 11727 2284 11728
spec 11721 112 11729
refl 11715
law 11731
subst 11718 11714 11644 11730 11732
+ 2181 11269
+ 11249 11285
= 11734 11735
spec 11727 11232 11728
spec 11736 11699 11737
subst 11713 11715 11645 11733 11738
refl 11709
law 11740
subst 11712 11708 11645 11739 11741
+ 5 11285
= 2184 11743
spec 11727 1 11728
spec 11744 11700 11745
subst 11707 11709 11646 11742 11746
+ 112 11363
+ 2139 11748
+ 127 11366
+ 2181 11750
= 11751 11285
= 11750 1
+ 112 11362
+ 1 11754
+ 127 11365
+ 5 11756
= 11757 8
= 11756 1
+ 112 2284
+ 11232 11760
+ 127 11250
+ 11249 11762
= 11763 11269
= 128 10172
spec 15 112 1079
spec 11765 2284 11766
refl 11761
law 11768
subst 11764 11760 11699 11767 11769
+ 127 11269
+ 11249 128
= 11771 11772
+ 364 8
+ 5 2505
= 11774 11775
all 11776
spec 34 112 1079
spec 11777 11232 11778
spec 11773 2284 11779
subst 11759 11761 11700 11770 11780
refl 11755
law 11782
subst 11758 11754 11700 11781 11783
+ 127 8
+ 5 128
= 11785 11786
spec 11777 1 11778
spec 11787 11362 11788
subst 11753 11755 11701 11784 11789
refl 11749
law 11791
subst 11752 11748 11701 11790 11792
+ 11589 1
+ 2181 128
= 11794 11795
+ 11722 5
+ 11797 1
= 11798 11723
all 11799
spec 23 2139 1079
spec 11800 112 11801
spec 11796 11363 11802
subst 11698 11749 11702 11793 11803
subst 11698 11702 11646 11747 11804
refl 11694
law 11806
subst 11697 11693 11646 11805 11807
+ 11590 1
+ 11251 11794
= 11809 11810
spec 11294 11234 11295
spec 11811 11363 11812
subst 11643 11694 11647 11808 11813
subst 11643 11647 11596 11692 11814
refl 11639
law 11816
subst 11642 11638 11596 11815 11817
+ 11591 1
+ 17 11809
= 11819 11820
spec 11306 11235 11307
spec 11821 11363 11822
subst 11593 11639 11597 11818 11823
subst 11593 11597 11239 11637 11824
+ 11236 10004
+ 11591 11223
= 11827 11819
= 11223 1
* 11355 1
* 11359 5
= 11831 1
* 11354 1
+ 55 11833
* 11358 5
+ 734 11835
= 11836 1
+ 1 11833
+ 5 11835
= 11839 8
= 11835 1
* 11231 1
+ 11842 2272
* 11248 5
+ 11844 1052
= 11845 1
+ 11232 2272
+ 11249 1052
= 11848 11269
= 2332 11562
spec 66 364 1079
spec 11850 1 11851
refl 11847
law 11853
subst 11849 2272 2284 11852 11854
+ 1 1052
= 11845 11856
= 11844 1
* 127 2284
* 364 11250
= 11860 1
* 2116 364
spec 2274 364 2276
* 2278 364
* 2280 512
= 11865 11562
refl 11864
law 11867
subst 11866 2278 2116 2287 11868
= 1 11865
spec 2294 364 2300
subst 11870 11864 11859 11871 11868
subst 11861 11864 11862 11869 11872
subst 11861 11862 11232 11863 11873
* 127 2272
* 364 1052
= 11876 2272
refl 11875
law 11878
subst 11877 2272 2284 11852 11879
* 11248 1
* 364 2332
= 11881 11882
spec 2298 364 2299
spec 11883 1 11884
subst 11858 11875 11859 11880 11885
subst 11858 11859 11232 11874 11886
refl 11843
law 11888
subst 11857 11842 11232 11887 11889
subst 11846 11847 11362 11855 11890
* 11358 1
+ 11881 2332
= 11892 11893
* 11517 1
* 11288 1
+ 11896 59
= 11895 11897
all 11898
spec 80 11231 1079
spec 11899 364 11900
spec 11894 1 11901
subst 11841 11843 11362 11891 11902
refl 11838
law 11904
subst 11840 11833 11362 11903 11905
+ 1 11835
= 11836 11907
refl 11834
law 11909
subst 11908 55 1 3454 11910
subst 11837 11838 11363 11906 11911
* 11359 1
+ 55 11892
= 11913 11914
spec 2411 11354 2412
spec 11915 1 11916
subst 11832 11834 11363 11912 11917
= 11223 64
subst 11919 9427 11355 11572 11226
subst 11829 11830 11363 11918 11920
refl 11826
law 11922
subst 11828 10004 11363 11921 11923
+ 1 11223
= 11229 11925
= 11220 1
= 11220 10172
= 11219 1
= 11219 70
refl 11213
law 11931
subst 11930 9427 11355 11572 11932
subst 11929 11389 11243 11435 11933
refl 11214
law 11935
subst 11928 11213 11243 11934 11936
subst 11927 11272 11236 11310 11937
+ 11214 10004
refl 11939
law 11940
subst 11926 11214 11236 11938 11941
subst 11230 11826 11588 11924 11942
subst 11230 11588 11239 11825 11943
subst 11230 11239 11207 11587 11944
subst 11222 10004 17 11228 11945
subst 11212 11214 512 11218 11946
mp 11208 11209 11947
intro 11948
mp 11205 1079 11949
intro 11950
gen 11951
mp 11199 1079 11952
intro 11953
dne 11954
mp 11196 1079 11955
intro 11956
gen 11957
mp 465 11191 11958
intro 11959
dne 11960
mp 479 11185 11961
intro 11962
intro 11963
intro 11964
gen 11965
gen 11966
gen 11967
gen 11968
gen 11969
mp 489 11178 11970
intro 11971
* 127 112
+ 11973 17
* 666 11974
+ 112 11975
= 11976 1
* 5 112
* 1 11978
* 17 112
* 1 11980
* 112 112
* 17 11982
* 1 11983
+ 17 11980
+ 5 11985
+ 11984 11986
+ 11981 11987
+ 11979 11988
+ 64 11989
* 5 11974
+ 11991 112
* 11992 561
+ 11993 17
= 1 11994
= 11994 1
+ 11984 11985
+ 11981 11997
+ 11979 11998
+ 64 11999
+ 12000 5
* 5 17
* 17 127
* 5 12003
* 112 127
* 5 12005
* 112 2117
* 5 12007
+ 112 12005
+ 12008 12009
+ 12006 12010
+ 12004 12011
+ 12002 12012
+ 12013 17
= 12014 1
+ 11999 5
+ 64 12016
+ 12012 17
+ 12002 12018
+ 12002 1
= 12019 12020
= 12018 1
+ 11998 5
+ 11979 12023
+ 12011 17
+ 12004 12025
+ 12004 1
= 12026 12027
= 12025 1
+ 11997 5
+ 11981 12030
+ 12010 17
+ 12006 12032
+ 12006 1
= 12033 12034
= 12032 1
+ 11985 5
+ 11984 12037
+ 12009 17
+ 12008 12039
+ 12008 1
= 12040 12041
= 12039 1
+ 5 11980
+ 17 12044
+ 112 25
+ 17 113
= 12046 12047
all 11787
spec 34 17 1079
spec 12049 5 12050
spec 12048 11980 12051
+ 11980 5
+ 17 12053
+ 12005 17
+ 112 12055
= 12056 113
+ 12005 1
+ 1 12005
= 12058 12059
spec 15 11980 1079
spec 12060 5 12061
refl 12054
law 12063
subst 12057 12053 12044 12062 12064
+ 12009 1
+ 112 12058
= 12066 12067
+ 8922 1
= 12069 11785
all 12070
spec 23 17 1079
spec 12071 11980 12072
spec 12068 5 12073
subst 12043 12054 12045 12065 12074
subst 12043 12045 11986 12052 12075
refl 12038
law 12077
subst 12042 12037 11986 12076 12078
+ 12010 1
+ 12008 12066
= 12080 12081
* 127 2140
* 17 12083
+ 12084 5
+ 12085 1
+ 12084 8
= 12086 12087
all 12088
spec 23 11984 1079
spec 12089 11985 12090
spec 12082 5 12091
subst 12036 12038 11987 12079 12092
refl 12031
law 12094
subst 12035 12030 11987 12093 12095
+ 12011 1
+ 12006 12080
= 12097 12098
* 17 11231
+ 12100 5
+ 12101 1
+ 12100 8
= 12102 12103
all 12104
spec 23 11981 1079
spec 12105 11997 12106
spec 12099 5 12107
subst 12029 12031 11988 12096 12108
refl 12024
law 12110
subst 12028 12023 11988 12109 12111
+ 12012 1
+ 12004 12097
= 12113 12114
* 112 364
* 17 12116
+ 12117 5
+ 12118 1
+ 12117 8
= 12119 12120
all 12121
spec 23 11979 1079
spec 12122 11998 12123
spec 12115 5 12124
subst 12022 12024 11989 12112 12125
refl 12017
law 12127
subst 12021 12016 11989 12126 12128
+ 12013 1
+ 12002 12113
= 12130 12131
+ 12053 1
+ 11980 8
= 12133 12134
all 12135
spec 23 64 1079
spec 12136 11999 12137
spec 12132 5 12138
subst 12015 12017 11990 12129 12139
= 11994 42
= 11993 1
+ 11981 17
+ 64 12143
+ 51 112
* 12144 12145
+ 12006 112
+ 12002 12147
* 12148 2481
= 12149 1
+ 64 11979
+ 12151 11998
+ 12002 12004
+ 12153 1
+ 12002 12027
= 12154 12155
spec 12136 11979 12137
spec 12156 11998 12157
* 64 12145
* 12143 12145
+ 12159 12160
* 12002 2481
* 12147 2481
+ 12162 12163
= 12164 1
+ 12151 12160
+ 12153 12163
= 12167 12154
= 12163 1
+ 11981 11984
+ 12170 11985
+ 12006 12008
+ 12172 1
+ 12006 12041
= 12173 12174
spec 12105 11984 12106
spec 12175 11985 12176
* 11981 12145
* 17 12145
+ 12178 12179
* 12006 2481
* 112 2481
+ 12181 12182
= 12183 1
+ 12170 12179
+ 12172 12182
= 12186 12173
= 12182 1
+ 11402 11980
* 112 51
+ 12190 12005
= 12191 12059
spec 53 17 1079
refl 12189
law 12194
subst 12192 11402 17 12193 12195
* 112 216
+ 12190 238
= 12197 12198
* 127 8
+ 1994 2278
= 12200 12201
all 12202
spec 74 17 1079
spec 12203 51 12204
spec 12199 112 12205
subst 12188 12189 11985 12196 12206
refl 12185
law 12208
subst 12187 12179 11985 12207 12209
+ 1 12182
= 12183 12211
= 12181 1
* 11981 51
* 11981 112
+ 12214 12215
* 12006 51
* 12006 127
+ 12217 12218
= 12219 1
+ 11981 12215
+ 12006 12218
= 12222 12034
= 12218 1
* 11980 112
* 1 12225
* 12005 127
* 5 12227
= 12228 59
* 12005 1
* 112 2278
= 12230 12231
* 1994 1
* 127 59
= 12233 12234
all 12235
spec 86 17 1079
spec 12236 112 12237
spec 12232 112 12238
refl 12226
law 12240
subst 12229 12225 11983 12239 12241
* 12006 1
* 5 12230
= 12243 12244
spec 85 11980 2275
spec 12245 112 12246
subst 12224 12226 11984 12242 12247
refl 12221
law 12249
subst 12223 12215 11984 12248 12250
+ 1 12218
= 12219 12252
spec 53 11981 1079
refl 12216
law 12255
subst 12253 12214 11981 12254 12256
subst 12220 12221 12170 12251 12257
* 12006 216
+ 12217 12243
= 12259 12260
* 12100 8
* 12100 5
* 12100 1
+ 12263 12264
= 12262 12265
all 12266
spec 74 11981 1079
spec 12267 51 12268
spec 12261 112 12269
subst 12213 12216 12170 12258 12270
refl 12180
law 12272
subst 12212 12178 12170 12271 12273
subst 12184 12185 12171 12210 12274
* 12147 1
+ 12243 238
= 12276 12277
* 12101 1
+ 12264 59
= 12279 12280
all 12281
spec 80 11981 1079
spec 12282 17 12283
spec 12278 12145 12284
subst 12169 12180 12171 12275 12285
subst 12169 12171 11998 12177 12286
refl 12166
law 12288
subst 12168 12160 11998 12287 12289
+ 1 12163
= 12164 12291
= 12162 1
* 64 51
* 64 112
+ 12294 12295
* 12002 51
* 12002 127
+ 12297 12298
= 12299 1
+ 64 12295
+ 12002 12298
= 12302 12020
* 12002 1
* 5 70
= 12304 12305
spec 85 5 2275
spec 12306 112 12307
refl 12301
law 12309
subst 12303 12295 11979 12308 12310
+ 1 12298
= 12299 12312
spec 53 64 1079
refl 12296
law 12315
subst 12313 12294 64 12314 12316
subst 12300 12301 12151 12311 12317
* 12002 216
+ 12297 12304
= 12319 12320
* 11980 8
* 11980 5
* 11980 1
+ 12323 12324
= 12322 12325
all 12326
spec 74 64 1079
spec 12327 51 12328
spec 12321 112 12329
subst 12293 12296 12151 12318 12330
refl 12161
law 12332
subst 12292 12159 12151 12331 12333
subst 12165 12166 12152 12290 12334
* 12148 1
+ 12304 12276
= 12336 12337
* 12053 1
+ 12324 59
= 12339 12340
all 12341
spec 80 64 1079
spec 12342 12143 12343
spec 12338 12145 12344
subst 12150 12161 12152 12335 12345
subst 12150 12152 12000 12158 12346
* 12144 283
* 12148 561
= 12349 12336
= 561 1
+ 112 51
spec 11765 51 11766
= 1 2504
= 2504 1
+ 112 0
s 12356
= 2514 193
add0 112
law 12359
refl 12357
law 12361
subst 12358 12356 112 12360 12362
addS 112 0
law 12364
subst 12355 12357 283 12363 12365
refl 12352
law 12367
subst 12354 12352 283 12366 12368
subst 12351 12352 12145 12353 12369
refl 12348
law 12371
subst 12350 283 12145 12370 12372
* 1 561
= 11993 12374
= 11992 1
+ 64 11981
+ 12377 17
+ 12002 12006
+ 12379 1
+ 12002 12034
= 12380 12381
spec 12136 11981 12137
spec 12382 17 12383
= 11992 9128
= 11991 1
* 1 12044
* 5 25
+ 12002 59
= 12388 12389
spec 73 5 11453
spec 12390 11980 12391
= 11991 59
= 11974 1
= 11974 42
= 2278 2116
spec 66 112 1079
spec 12396 17 12397
refl 445
law 12399
subst 12395 348 11980 12398 12400
subst 12394 12053 12044 12062 12401
refl 448
law 12403
subst 12393 445 12044 12402 12404
subst 12386 12387 12377 12392 12405
refl 449
law 12407
subst 12385 448 12377 12406 12408
subst 12376 12378 12144 12384 12409
refl 450
law 12411
subst 12375 449 12144 12410 12412
subst 12142 12348 12146 12373 12413
subst 12142 12146 12000 12347 12414
refl 451
law 12416
subst 12141 450 12000 12415 12417
subst 11996 12001 11990 12140 12418
subst 11995 451 11990 12419 12417
+ 11984 12044
+ 11981 12421
+ 11979 12422
+ 64 12423
+ 17 12424
+ 17 12005
+ 12008 12426
+ 12006 12427
+ 12004 12428
+ 12002 12429
+ 112 12430
= 12431 1
+ 17 12423
+ 64 12433
+ 112 12429
+ 12002 12435
= 12436 12020
= 12435 1
+ 17 12422
+ 11979 12439
+ 112 12428
+ 12004 12441
= 12442 12027
= 12441 1
+ 17 12421
+ 11981 12445
+ 112 12427
+ 12006 12447
= 12448 12034
= 12447 1
+ 11984 12045
+ 112 12426
+ 12008 12452
= 12453 12041
refl 12451
law 12455
subst 12454 12045 11986 12052 12456
+ 112 12041
+ 12008 113
= 12458 12459
spec 12049 11984 12050
spec 12460 12044 12461
subst 12450 12451 11987 12457 12462
refl 12446
law 12464
subst 12449 12445 11987 12463 12465
+ 112 12034
+ 12006 113
= 12467 12468
spec 12049 11981 12050
spec 12469 12421 12470
subst 12444 12446 11988 12466 12471
refl 12440
law 12473
subst 12443 12439 11988 12472 12474
+ 112 12027
+ 12004 113
= 12476 12477
spec 12049 11979 12050
spec 12478 12422 12479
subst 12438 12440 11989 12475 12480
refl 12434
law 12482
subst 12437 12433 11989 12481 12483
+ 112 12020
+ 12002 113
= 12485 12486
spec 12049 64 12050
spec 12487 12423 12488
subst 12432 12434 11990 12484 12489
= 11976 113
= 11975 1
+ 1 4283
+ 51 12493
* 12494 12044
+ 5 2952
+ 51 12496
* 12497 12426
= 12498 1
+ 11979 12170
+ 64 12500
+ 12044 12501
+ 12004 12172
+ 12002 12503
+ 12426 12504
= 12505 1
+ 11984 11980
+ 11981 12507
+ 11979 12508
+ 64 12509
+ 5 12510
+ 12008 12005
+ 12006 12512
+ 12004 12513
+ 12002 12514
+ 17 12515
= 12516 1
+ 5 12509
+ 64 12518
+ 17 12514
+ 12002 12520
= 12521 12020
= 12520 1
+ 5 12508
+ 11979 12524
+ 17 12513
+ 12004 12526
= 12527 12027
= 12526 1
+ 5 12507
+ 11981 12530
+ 17 12512
+ 12006 12532
= 12533 12034
+ 17 12041
+ 12008 25
= 12535 12536
spec 11619 11984 11620
spec 12537 11980 12538
refl 12531
law 12540
subst 12534 12530 12421 12539 12541
+ 17 12034
+ 12006 25
= 12543 12544
spec 11619 11981 11620
spec 12545 12507 12546
subst 12529 12531 12422 12542 12547
refl 12525
law 12549
subst 12528 12524 12422 12548 12550
+ 17 12027
+ 12004 25
= 12552 12553
spec 11619 11979 11620
spec 12554 12508 12555
subst 12523 12525 12423 12551 12556
refl 12519
law 12558
subst 12522 12518 12423 12557 12559
+ 17 12020
+ 12002 25
= 12561 12562
spec 11619 64 11620
spec 12563 12509 12564
subst 12517 12519 12424 12560 12565
+ 11980 12501
+ 5 12567
+ 12005 12504
+ 17 12569
= 12570 25
= 12569 1
+ 11980 12500
+ 64 12573
+ 12005 12503
+ 12002 12575
= 12576 12020
= 12575 1
+ 11980 12170
+ 11979 12579
+ 12005 12172
+ 12004 12581
= 12582 12027
= 12581 1
+ 11980 11984
+ 11981 12585
+ 12005 12008
+ 12006 12587
= 12588 12034
spec 12060 11984 12061
refl 12586
law 12591
subst 12589 12585 12507 12590 12592
+ 12005 12034
+ 12006 12058
= 12594 12595
+ 11231 8
+ 11231 1
+ 5 12598
= 12597 12599
all 12600
spec 34 11980 1079
spec 12601 11981 12602
spec 12596 11984 12603
subst 12584 12586 12508 12593 12604
refl 12580
law 12606
subst 12583 12579 12508 12605 12607
+ 12005 12027
+ 12004 12058
= 12609 12610
spec 12601 11979 12602
spec 12611 12170 12612
subst 12578 12580 12509 12608 12613
refl 12574
law 12615
subst 12577 12573 12509 12614 12616
+ 12005 12020
+ 12002 12058
= 12618 12619
spec 12601 64 12602
spec 12620 12500 12621
subst 12572 12574 12510 12617 12622
refl 12568
law 12624
subst 12571 12567 12510 12623 12625
+ 12426 1
+ 17 12058
= 12627 12628
spec 11306 11980 11307
spec 12629 12501 12630
subst 12506 12568 12511 12626 12631
subst 12506 12511 12424 12566 12632
* 51 12044
* 12493 12044
+ 12634 12635
* 51 12426
* 12496 12426
+ 12637 12638
= 12639 1
+ 12044 12635
+ 12426 12638
= 12642 12627
= 12638 1
+ 11979 11984
+ 12377 12645
+ 12004 12008
+ 12379 12647
= 12648 1
+ 11981 12645
+ 64 12650
+ 12006 12647
+ 12002 12652
= 12653 12020
+ 12006 12027
+ 12004 12034
= 12655 12656
+ 12100 1
+ 5 12658
= 12103 12659
all 12660
spec 34 11981 1079
spec 12661 11979 12662
spec 12657 11984 12663
refl 12651
law 12665
subst 12654 12650 12500 12664 12666
spec 12382 12645 12383
subst 12649 12651 12501 12667 12668
* 4283 12044
+ 12387 12670
* 5 12426
* 2952 12426
+ 12672 12673
= 12674 1
+ 12377 12670
+ 12379 12673
= 12677 12380
= 12673 1
* 4283 5
* 4283 11980
+ 12680 12681
* 2952 17
* 2952 12005
+ 12683 12684
= 12685 1
+ 11979 12681
+ 12004 12684
= 12688 12027
= 12684 1
* 112 11980
* 1 12691
* 127 12005
* 5 12693
= 12694 59
= 12693 1
* 348 112
* 11973 127
= 12698 2116
refl 12697
law 12700
subst 12699 348 11980 12398 12701
= 1 12698
* 11973 1
* 127 238
= 12704 12705
all 2294
spec 86 112 1079
spec 12707 17 12708
spec 12706 112 12709
subst 12703 12697 12691 12710 12701
subst 12696 12697 12225 12702 12711
subst 12696 12225 11983 12239 12712
refl 12692
law 12714
subst 12695 12691 11983 12713 12715
* 2952 1
* 5 2278
= 12717 12718
spec 85 112 2275
spec 12719 11980 12720
subst 12690 12692 11984 12716 12721
refl 12687
law 12723
subst 12689 12681 11984 12722 12724
+ 1 12684
= 12685 12726
= 12683 1
* 1 148
* 5 146
= 12730 59
spec 12396 5 12397
refl 12729
law 12733
subst 12731 148 11978 12732 12734
spec 12719 5 12720
subst 12728 12729 11979 12735 12736
refl 12682
law 12738
subst 12727 12680 11979 12737 12739
subst 12686 12687 12645 12725 12740
* 2952 25
+ 12683 12717
= 12742 12743
* 2970 8
* 2970 5
+ 12746 3282
= 12745 12747
all 12748
spec 74 4283 1079
spec 12749 5 12750
spec 12744 11980 12751
subst 12679 12682 12645 12741 12752
refl 12676
law 12754
subst 12678 12670 12645 12753 12755
+ 1 12673
= 12674 12757
refl 12671
law 12759
subst 12758 12387 12377 12392 12760
subst 12675 12676 12646 12756 12761
* 12496 1
+ 59 12717
= 12763 12764
spec 79 4283 11479
spec 12765 12044 12766
subst 12644 12671 12646 12762 12767
subst 12644 12646 12501 12669 12768
refl 12641
law 12770
subst 12643 12635 12501 12769 12771
+ 1 12638
= 12639 12773
= 12637 1
* 51 11980
+ 734 12776
* 51 12005
+ 4264 12778
= 12779 1
+ 5 12776
+ 17 12778
= 12782 25
spec 56 11980 1079
refl 12781
law 12785
subst 12783 12776 11980 12784 12786
+ 1 12778
= 12779 12788
spec 56 5 1079
refl 12777
law 12791
subst 12789 734 5 12790 12792
subst 12780 12781 12044 12787 12793
* 51 25
+ 4264 55
= 12795 12796
spec 2395 5 2396
spec 12797 11980 12798
subst 12775 12777 12044 12794 12799
refl 12636
law 12801
subst 12774 12634 12044 12800 12802
subst 12640 12641 12502 12772 12803
* 12497 1
+ 55 12763
= 12805 12806
spec 2411 12493 2412
spec 12807 12044 12808
subst 12499 12636 12502 12804 12809
subst 12499 12502 12424 12633 12810
* 12494 445
* 12497 11974
= 12813 12805
refl 12812
law 12815
subst 12814 445 12044 12402 12816
* 1 11974
= 11975 12818
= 666 1
+ 12493 51
+ 12496 51
= 12822 1
+ 51 4283
+ 1 12824
+ 5 216
= 12826 2573
spec 34 1 1079
spec 33 51 12828
spec 12827 4283 12829
+ 4283 51
+ 1 12831
+ 2952 51
+ 5 12833
= 12834 8
= 3489 2967
spec 15 4283 1079
spec 12836 51 12837
refl 12832
law 12839
subst 12835 12831 12824 12838 12840
+ 12496 1
+ 5 3489
= 12842 12843
spec 22 4283 3083
spec 12844 51 12845
subst 12823 12832 12825 12841 12846
subst 12823 12825 12494 12830 12847
s 12493
= 1 12822
+ 12493 0
s 12851
+ 12496 0
s 12853
= 12854 193
add0 12493
law 12856
refl 12852
law 12858
subst 12855 12851 12493 12857 12859
addS 12493 0
law 12861
subst 12823 12852 12849 12860 12862
refl 12821
law 12864
subst 12850 12821 12849 12863 12865
= 666 193
= 568 1
* 12145 1
* 2481 5
= 12870 1
+ 55 238
+ 734 1994
= 12873 1
+ 1 238
+ 5 1994
= 12876 8
spec 12396 1 12397
refl 12875
law 12879
subst 12877 238 4283 12878 12880
+ 1 1994
= 12873 12882
refl 12872
law 12884
subst 12883 55 1 3454 12885
subst 12874 12875 12493 12881 12886
* 2481 1
+ 55 2278
= 12888 12889
spec 2411 112 2412
spec 12890 1 12891
subst 12871 12872 12493 12887 12892
= 568 64
refl 288
law 12895
subst 12894 283 12145 12370 12896
subst 12868 12869 12493 12893 12897
refl 444
law 12899
subst 12867 288 12493 12898 12900
subst 12820 12849 12821 12866 12901
subst 12820 12821 12494 12848 12902
refl 446
law 12904
subst 12819 444 12494 12903 12905
subst 12492 12812 12495 12817 12906
subst 12492 12495 12424 12811 12907
refl 447
law 12909
subst 12491 446 12424 12908 12910
subst 11977 12425 11990 12490 12911
subst 11977 11990 451 12420 12912
gen 12913
gen 12914
gen 12915
gen 12916
mp 456 11972 12917
intro 12918
imp 423 10777
all 12920
imp 12921 89
all 12922
imp 12923 89
imp 204 12924
all 12925
spec 12925 1 1079
spec 92 1 1079
mp 92 12927 12928
intro 12929
imp 287 10777
all 12931
imp 12932 89
all 12933
imp 12934 89
imp 379 12935
imp 12925 12936
all 12937
= 7 0
imp 12939 89
all 12940
imp 12941 89
imp 12942 434
all 12943
imp 12944 89
all 12945
imp 12946 89
imp 97 12947
ind 12925
* 6 112
s 12950
* 12951 1
* 303 0
s 12953
= 12952 12954
imp 12955 89
all 12956
imp 12957 89
imp 12942 12958
all 12959
spec 12945 0 1079
spec 181 1 1079
imp 97 186
imp 5085 12963
= 665 17
imp 12965 89
all 12966
imp 12967 89
imp 108 9369
imp 12968 12969
all 12970
spec 125 193 1079
spec 12971 0 12972
spec 12964 1 12973
mp 12942 12974 1079
spec 97 1 1079
mp 97 12975 12976
mp 180 12962 12977
intro 12978
dne 12979
intro 12980
gen 12981
mp 12960 12961 12982
intro 12983
intro 12984
mp 12948 12949 12985
spec 9963 5 9964
mp 102 12987 9966
mp 379 12988 1079
mp 204 1079 12989
= 7 561
imp 12991 89
all 12992
imp 12993 89
* 772 17
s 12995
= 10787 12996
imp 12997 89
all 12998
imp 12999 89
imp 12994 13000
all 13001
imp 13002 89
all 13003
imp 13004 89
* 384 5
= 13006 10986
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
all 13011
= 169 112
imp 13013 89
all 13014
imp 13015 89
= 113 112
imp 13017 89
all 13018
imp 13019 89
* 514 5
= 13021 10997
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 10768 13028
imp 10937 13029
imp 9456 13030
imp 827 13031
imp 9009 9499
imp 229 13033
all 13034
* 685 5
s 11029
= 13036 13037
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 379 13044
imp 9588 13045
imp 13035 13046
imp 2051 13047
all 13048
= 59 690
imp 13050 89
all 13051
imp 13052 89
imp 363 13053
imp 229 13054
all 13055
* 1893 5
* 1212 1
s 13058
= 13057 13059
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 379 13066
imp 375 13067
imp 13056 13068
imp 1051 13069
all 13070
all 13071
spec 400 112 1079
spec 13072 17 13073
spec 13049 17 13074
spec 13032 5 13075
mp 359 13076 1079
mp 371 13077 1079
spec 92 17 1079
mp 13020 13078 13079
mp 13016 13080 1079
= 7 563
imp 13082 89
all 13083
imp 13084 89
* 4436 17
s 13086
= 11146 13087
imp 13088 89
all 13089
imp 13090 89
imp 13085 13091
all 13092
imp 13093 89
all 13094
imp 13095 89
= 7 2033
imp 13097 89
all 13098
imp 13099 89
* 9730 1
* 4522 17
s 13102
= 13101 13103
imp 13104 89
all 13105
imp 13106 89
imp 13100 13107
all 13108
imp 13109 89
all 13110
imp 13111 89
* 127 13087
+ 13113 17
* 4436 13114
s 13115
= 11146 13116
imp 13117 89
all 13118
imp 13119 89
imp 13085 13120
all 13121
* 17 10986
+ 13123 1
spec 13110 13124 1079
* 1893 1
= 13126 5
imp 13127 89
all 13128
imp 13129 89
s 11223
* 10836 13131
* 112 13131
+ 13133 5
* 772 13134
s 13135
= 1 13116
* 4436 1
s 13138
* 127 13139
+ 13140 1
* 4436 13141
s 13142
* 11118 13139
= 13143 13144
* 4522 1
s 13146
* 5 13147
+ 13148 1
* 4522 13149
s 13150
* 4522 5
s 13152
* 13153 13147
= 13151 13154
all 13155
spec 411 772 1079
spec 13156 112 13157
spec 13145 5 13158
refl 13136
law 13160
subst 13137 13136 13132 13159 13161
* 11118 13087
= 11146 13163
imp 13164 89
all 13165
imp 13166 89
* 4522 364
s 13168
= 13126 13169
imp 13170 89
all 13171
imp 13172 89
* 13169 5
= 13126 13174
imp 13175 89
all 13176
imp 13177 89
imp 13173 13178
= 11077 17
imp 13180 89
all 13181
imp 13182 89
= 11077 69
imp 13184 89
all 13185
imp 13186 89
imp 13183 13187
all 13188
* 193 512
s 13190
spec 249 13191 1079
spec 13189 10836 13192
spec 13179 13131 13193
= 7 364
imp 13195 89
all 13196
imp 13197 89
= 13101 13169
imp 13199 89
all 13200
imp 13201 89
imp 11145 13202
spec 13203 1 1079
spec 209 127 10720
spec 252 1 1079
spec 251 127 13206
mp 13085 13207 1079
mp 8858 13205 13208
mp 6712 13209 1079
mp 13198 13204 13210
mp 11150 13194 13211
mp 13167 1079 13212
intro 13213
* 4522 112
s 13215
* 13169 13216
= 13101 13217
imp 13218 89
all 13219
imp 13220 89
subst 1669 1 127 1079 1671
* 2033 690
s 13223
* 13224 1
= 13225 5
imp 13226 89
all 13227
imp 13228 89
* 13131 10836
= 1 13163
* 11118 1
* 1 11118
= 13232 13233
spec 66 10836 1079
spec 13234 13131 13235
refl 13132
law 13237
subst 13231 13132 13230 13236 13238
* 563 519
s 13240
* 13241 1
= 13242 13087
imp 13243 89
all 13244
imp 13245 89
= 13225 13216
imp 13247 89
all 13248
imp 13249 89
* 13216 5
= 13225 13251
imp 13252 89
all 13253
imp 13254 89
imp 13250 13255
* 1015 761
s 13257
* 13258 1
= 13259 17
imp 13260 89
all 13261
imp 13262 89
= 13259 69
imp 13264 89
all 13265
imp 13266 89
imp 13263 13267
all 13268
* 561 512
s 13270
spec 249 13271 1079
spec 13269 13131 13272
spec 13256 10836 13273
* 13271 17
= 13275 13131
spec 13244 17 1079
mp 13276 13277 1079
intro 13278
mp 13246 13274 13279
subst 13229 13230 13132 13239 13280
subst 13221 127 1 13222 13281
mp 13167 1079 13282
intro 13283
mp 6712 13214 13284
intro 13285
dne 13286
subst 13130 13132 13136 13162 13287
intro 13288
gen 13289
mp 13122 13125 13290
intro 13291
mp 13112 1079 13292
intro 13293
gen 13294
mp 13009 1079 13295
intro 13296
dne 13297
mp 13096 1079 13298
intro 13299
gen 13300
mp 13012 13081 13301
intro 13302
dne 13303
mp 13005 1079 13304
intro 13305
gen 13306
mp 12923 12990 13307
intro 13308
dne 13309
intro 13310
intro 13311
gen 13312
mp 12938 12986 13313
mp 12926 12930 13314
intro 13315
intro 13316
gen 13317
gen 13318
mp 443 12919 13319
intro 13320
s 148
* 17 13322
+ 13323 5
* 112 13324
s 13325
= 13326 1
* 17 17
* 5 13328
* 1 13329
+ 4152 12002
+ 13330 13331
+ 51 13332
s 348
* 13334 13322
= 1 13335
= 13335 1
+ 51 12002
+ 51 4152
* 13338 13339
+ 51 11980
+ 51 11978
* 13341 13342
= 13343 1
+ 13330 12002
+ 13339 13345
* 5 11983
+ 13347 11980
+ 13342 13348
= 13349 1
+ 4152 13345
+ 51 13351
+ 11978 13348
+ 51 13353
= 13354 216
+ 13347 1
+ 11978 13356
+ 11978 1
+ 13347 13358
= 13357 13359
+ 12003 8
+ 12003 1
+ 5 13362
= 13361 13363
all 13364
spec 34 4152 1079
spec 13365 13330 13366
spec 13360 12002 13367
refl 13352
law 13369
subst 13355 13351 13332 13368 13370
+ 13342 1
+ 51 13358
= 13372 13373
spec 2575 4152 2576
spec 13374 13345 13375
subst 13350 13352 13333 13371 13376
* 51 13339
* 12002 13339
+ 13378 13379
* 51 13342
* 11980 13342
+ 13381 13382
= 13383 1
+ 13339 13379
+ 13342 13382
= 13386 13372
= 13382 1
+ 12002 13330
+ 11980 1
+ 1 11980
= 13390 13391
spec 15 12002 1079
spec 13392 13330 13393
* 12002 4152
+ 12297 13395
* 11980 51
* 11980 11978
+ 13397 13398
= 13399 1
+ 12002 13395
+ 11980 13398
= 13402 13390
= 13398 1
* 1 13328
* 5 13405
* 5 11982
* 17 13407
= 13408 1
* 64 13328
spec 12306 13328 12307
* 59 13328
* 69 11982
* 1 11982
= 13413 13414
= 70 4152
spec 66 5 1079
spec 13416 1 13417
refl 13412
law 13419
subst 13415 59 64 13418 13420
= 1 13413
spec 3288 1 3289
spec 84 13328 13423
subst 13422 13412 13406 13424 13420
subst 13409 13412 13410 13421 13425
subst 13409 13410 13330 13411 13426
* 17 4152
* 5 13428
* 112 11978
* 17 13430
= 13431 70
= 13430 1
* 4152 17
* 11978 1
* 5 238
= 13435 13436
spec 85 17 2275
spec 13437 17 13438
* 70 17
* 148 112
= 13441 4283
= 238 4283
spec 66 17 1079
spec 13443 1 13444
refl 13440
law 13446
subst 13442 70 4152 13445 13447
= 1 13441
spec 12236 1 12237
spec 3287 17 13450
subst 13449 13440 13428 13451 13447
subst 13433 13440 13434 13448 13452
subst 13433 13434 13405 13439 13453
refl 13429
law 13455
subst 13432 13428 13405 13454 13456
* 17 238
= 12324 13458
spec 3288 17 3289
spec 13459 4152 13460
subst 13404 13429 13406 13457 13461
subst 13404 13406 13330 13427 13462
refl 13401
law 13464
subst 13403 13395 13330 13463 13465
+ 1 13398
= 13399 13467
spec 53 12002 1079
refl 13396
law 13470
subst 13468 12297 12002 13469 13471
subst 13400 13401 13389 13466 13472
* 11980 216
+ 13397 12324
= 13474 13475
* 12005 8
* 12005 5
+ 13478 12230
= 13477 13479
all 13480
spec 74 12002 1079
spec 13481 51 13482
spec 13476 4152 13483
subst 13388 13396 13389 13473 13484
subst 13388 13389 13345 13394 13485
refl 13385
law 13487
subst 13387 13379 13345 13486 13488
+ 1 13382
= 13383 13490
= 13381 1
* 51 4152
+ 2589 13493
* 51 11978
+ 2589 13495
= 13496 1
+ 51 13493
+ 51 13495
= 13499 216
spec 56 4152 1079
refl 13498
law 13502
subst 13500 13493 4152 13501 13503
+ 1 13495
= 13496 13505
refl 13494
law 13507
subst 13506 2589 51 2602 13508
subst 13497 13498 13339 13504 13509
spec 2609 4152 2610
subst 13492 13494 13339 13510 13511
refl 13380
law 13513
subst 13491 13378 13339 13512 13514
subst 13384 13385 13346 13489 13515
* 13341 1
+ 55 12324
= 13517 13518
spec 2411 12002 2412
spec 13519 13339 13520
subst 13344 13380 13346 13516 13521
subst 13344 13346 13333 13377 13522
* 13338 402
* 13341 13322
= 13525 13517
= 13322 1
+ 4152 51
+ 1 11978
= 13358 13529
spec 15 4152 1079
spec 13530 51 13531
s 4152
+ 11978 51
= 1 13534
= 13534 1
+ 4152 0
s 13537
+ 11978 0
s 13539
= 13540 193
add0 4152
law 13542
refl 13538
law 13544
subst 13541 13537 4152 13543 13545
addS 4152 0
law 13547
subst 13536 13538 13533 13546 13548
refl 13528
law 13550
subst 13535 13528 13533 13549 13551
= 13322 193
refl 402
law 13554
subst 13553 70 4152 13445 13555
subst 13527 13533 13528 13552 13556
subst 13527 13528 13339 13532 13557
refl 13524
law 13559
subst 13526 402 13339 13558 13560
* 1 13322
= 13335 13562
= 13334 1
+ 12002 51
spec 13392 51 13393
s 12002
+ 11980 51
= 1 13568
= 13568 1
+ 12002 0
s 13571
+ 11980 0
s 13573
= 13574 193
add0 12002
law 13576
refl 13572
law 13578
subst 13575 13571 12002 13577 13579
addS 12002 0
law 13581
subst 13570 13572 13567 13580 13582
refl 13565
law 13584
subst 13569 13565 13567 13583 13585
= 13334 193
spec 13443 5 13444
refl 407
law 13589
subst 13587 69 12002 13588 13590
subst 13564 13567 13565 13586 13591
subst 13564 13565 13338 13566 13592
refl 408
law 13594
subst 13563 407 13338 13593 13595
subst 13337 13524 13340 13561 13596
subst 13337 13340 13333 13523 13597
subst 13336 408 13333 13598 13595
+ 13332 51
+ 11978 11980
+ 13347 13601
+ 13602 51
= 13603 1
+ 51 13331
+ 13330 13605
+ 13347 216
+ 51 13356
= 13607 13608
* 17 12007
+ 13610 8
+ 13610 1
+ 5 13612
= 13611 13613
all 13614
spec 34 13330 1079
spec 13615 51 13616
spec 13609 13331 13617
+ 13331 51
+ 13330 13619
+ 13601 51
+ 13347 13621
= 13622 13356
= 13621 1
+ 4152 13338
+ 11978 216
= 13626 13373
spec 13365 51 13366
spec 13627 12002 13628
+ 4152 13565
+ 11978 13568
= 13631 13358
refl 13630
law 13633
subst 13632 13565 13338 13566 13634
+ 13601 1
+ 11978 13390
= 13636 13637
+ 12003 5
+ 13639 1
= 13640 13361
all 13641
spec 23 4152 1079
spec 13642 12002 13643
spec 13638 51 13644
subst 13624 13630 13625 13635 13645
subst 13624 13625 13605 13629 13646
refl 13620
law 13648
subst 13623 13619 13605 13647 13649
+ 13602 1
+ 13347 13636
= 13651 13652
+ 13610 5
+ 13654 1
= 13655 13611
all 13656
spec 23 13330 1079
spec 13657 13331 13658
spec 13653 51 13659
subst 13604 13620 13606 13650 13660
subst 13604 13606 13333 13618 13661
s 13332
= 1 13603
+ 13332 0
s 13665
+ 13602 0
s 13667
= 13668 193
add0 13332
law 13670
refl 13666
law 13672
subst 13669 13665 13332 13671 13673
addS 13332 0
law 13675
subst 13604 13666 13663 13674 13676
refl 13600
law 13678
subst 13664 13600 13663 13677 13679
= 13326 193
= 13325 1
* 1 12002
+ 13683 5
+ 1 13684
* 17 13685
* 5 11980
+ 13687 17
+ 5 13688
* 112 13689
= 13690 1
* 17 13684
+ 70 13692
* 112 13688
+ 148 13694
= 13695 1
+ 4152 13692
+ 11978 13694
= 13698 13358
= 13694 1
* 17 13683
+ 13701 69
* 112 13687
+ 13703 348
= 13704 1
+ 13330 69
+ 13347 348
= 13707 13356
refl 13706
law 13709
subst 13708 69 12002 13588 13710
+ 1 348
= 13704 13712
= 13703 1
* 17 12002
* 1 13715
* 5 12691
= 13717 59
= 12691 1
* 12002 17
spec 13459 17 13460
* 69 17
= 12697 4283
refl 13722
law 13724
subst 13723 69 12002 13588 13725
= 1 12697
* 348 1
* 112 70
= 13728 13729
spec 12236 5 12237
spec 13730 17 13731
subst 13727 13722 13715 13732 13725
subst 13719 13722 13720 13726 13733
subst 13719 13720 13329 13721 13734
refl 13716
law 13736
subst 13718 13715 13329 13735 13737
* 4152 12002
spec 13437 12002 13438
* 70 12002
* 148 11980
= 13742 11981
refl 13741
law 13744
subst 13743 70 4152 13445 13745
= 1 13742
spec 3287 12002 13450
subst 13747 13741 13701 13748 13745
subst 13714 13741 13739 13746 13749
subst 13714 13739 13716 13740 13750
subst 13714 13716 13330 13738 13751
refl 13702
law 13753
subst 13713 13701 13330 13752 13754
subst 13705 13706 13345 13711 13755
+ 13687 1
* 112 13757
+ 13703 238
= 13758 13759
spec 12203 13683 12204
spec 13760 5 13761
subst 13700 13702 13345 13756 13762
refl 13697
law 13764
subst 13699 13692 13345 13763 13765
+ 1 13694
= 13695 13767
refl 13693
law 13769
subst 13768 70 4152 13445 13770
subst 13696 13697 13351 13766 13771
spec 12203 1 12204
spec 11415 13684 13773
subst 13691 13693 13351 13772 13774
subst 13691 13351 13332 13368 13775
= 13325 238
= 13324 1
+ 13684 1
+ 13688 5
= 13780 1
+ 13683 13
+ 13687 8
+ 5 13757
= 13783 13784
* 17 12005
+ 13786 8
+ 13786 1
+ 5 13788
= 13787 13789
all 13790
spec 34 13683 1079
spec 13791 1 13792
spec 13785 5 13793
+ 13683 8
+ 13687 18
= 13796 13757
refl 13795
law 13798
subst 13797 8 13 11577 13799
+ 13688 1
+ 13687 25
= 13801 13802
+ 13786 5
+ 13804 1
= 13805 13787
all 13806
spec 23 13683 1079
spec 13807 5 13808
spec 13803 1 13809
subst 13781 13795 13782 13800 13810
subst 13781 13782 13685 13794 13811
= 13324 13
= 13323 1
* 5 13339
* 17 13342
= 13816 1
+ 5 13683
spec 10746 13683 10747
* 5 4152
+ 11399 13820
* 17 11978
+ 11402 13822
= 13823 1
+ 5 13820
+ 17 13822
= 13826 25
= 13822 1
* 64 17
spec 12306 17 12307
* 59 17
* 69 112
= 13832 4283
refl 13831
law 13834
subst 13833 59 64 13418 13835
= 1 13832
spec 84 17 13423
subst 13837 13831 13820 13838 13835
subst 13828 13831 13829 13836 13839
subst 13828 13829 13683 13830 13840
refl 13825
law 13842
subst 13827 13820 13683 13841 13843
+ 1 13822
= 13823 13845
refl 13821
law 13847
subst 13846 11399 5 11425 13848
subst 13824 13825 13818 13844 13849
spec 11432 4152 11433
subst 13817 13821 13818 13850 13851
subst 13817 13818 13684 13819 13852
= 13323 70
refl 403
law 13855
subst 13854 402 13339 13558 13856
subst 13814 13815 13684 13853 13857
refl 404
law 13859
subst 13813 403 13684 13858 13860
subst 13778 13779 13685 13812 13861
refl 405
law 13863
subst 13777 404 13685 13862 13864
subst 13682 13686 13332 13776 13865
refl 406
law 13867
subst 13681 405 13332 13866 13868
subst 13327 13663 13600 13680 13869
subst 13327 13600 13333 13662 13870
subst 13327 13333 408 13599 13871
gen 13872
gen 13873
gen 13874
mp 412 13321 13875
intro 13876
* 876 5
* 13271 1
s 13879
= 13878 13880
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
all 13885
imp 13886 89
= 58 364
imp 13888 89
all 13889
spec 9455 193 1079
spec 220 1 1079
mp 220 13891 13892
= 113 127
imp 13894 89
all 13895
imp 13896 89
imp 635 186
imp 9302 13898
spec 12971 17 12972
spec 13899 112 13900
+ 193 5
= 13902 17
spec 421 5 1079
+ 6 17
= 13905 1
+ 51 13
+ 168 5
= 1 13908
= 13908 1
+ 51 17
+ 13911 5
= 13912 1
+ 51 18
= 13914 216
refl 2573
law 13916
subst 13915 8 13 11577 13917
+ 13911 1
+ 51 25
= 13919 13920
spec 2575 5 2576
spec 13921 1 13922
subst 13913 2573 13907 13918 13923
= 13908 13
= 168 1
+ 5 51
spec 10746 51 10747
+ 17 51
= 1 13929
= 13929 1
+ 5 0
s 13932
+ 17 0
s 13934
= 13935 193
add0 5
law 13937
refl 13933
law 13939
subst 13936 13932 5 13938 13940
addS 5 0
law 13942
subst 13931 13933 6 13941 13943
refl 13927
law 13945
subst 13930 13927 6 13944 13946
subst 13926 13927 2407 13928 13947
refl 7
law 13949
subst 13925 6 2407 13948 13950
subst 13910 2572 13907 13924 13951
subst 13909 7 13907 13952 13950
+ 216 5
spec 2575 1 2576
spec 2574 5 13955
= 13905 42
= 6 1
+ 1 51
spec 15 1 1079
spec 14 51 13960
= 1 13927
= 13927 1
+ 1 0
s 13964
= 13933 193
add0 1
law 13967
refl 13965
law 13969
subst 13966 13964 1 13968 13970
addS 1 0
law 13972
subst 13963 13965 193 13971 13973
refl 13959
law 13975
subst 13962 13959 193 13974 13976
subst 13958 13959 216 13961 13977
refl 13902
law 13979
subst 13957 193 216 13978 13980
subst 13906 13954 13907 13956 13981
subst 13906 13907 7 13953 13982
subst 13906 7 17 1079 13983
mp 13903 13904 13984
intro 13985
mp 423 13901 13986
mp 13897 13987 1079
mp 10768 13893 13988
* 1876 5
s 13242
= 13990 13991
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
all 13996
imp 13997 89
* 876 1
* 875 875
* 875 14000
s 14001
= 13999 14002
imp 14003 89
all 14004
= 216 875
imp 14006 89
all 14007
imp 14008 89
spec 346 380 1079
= 216 568
imp 14011 89
all 14012
imp 14013 89
imp 229 14014
imp 1929 14015
spec 236 168 1079
spec 14016 364 14017
mp 1596 14018 10964
mp 2051 14019 1079
mp 14009 14010 14020
* 756 5
s 13225
= 14022 14023
imp 14024 89
all 14025
imp 14026 89
imp 14027 89
all 14028
imp 14029 89
* 561 17
* 561 1875
* 14031 14032
+ 14033 5
* 1876 14034
= 14035 13991
imp 14036 89
all 14037
imp 14038 89
* 283 5
* 283 875
* 14040 14041
+ 14042 1
spec 14028 14043 1079
* 876 14043
* 13271 14042
s 14046
= 14045 14047
spec 14037 14042 1079
= 14035 1
* 876 14042
+ 14051 13999
* 1876 14033
+ 14053 13990
= 14054 1
+ 14051 14002
* 1875 1875
* 1875 14057
s 14058
+ 14053 14059
= 14060 1
* 513 14042
s 14062
+ 14051 14063
* 9503 14033
s 14065
+ 14053 14066
= 14067 1
+ 876 513
* 14069 14042
s 14070
+ 1876 9503
* 14072 14033
s 14073
* 1 14033
s 14075
= 14074 14076
= 1 13241
= 13241 1
+ 283 168
* 14080 512
s 14081
+ 561 283
* 14083 519
s 14084
= 14085 1
+ 875 513
s 14087
= 1 14072
+ 1876 1
+ 1875 1
s 14091
= 14090 14092
spec 11 875 1079
spec 14093 513 14094
refl 14069
law 14096
subst 14089 14069 14088 14095 14097
= 14085 193
* 14083 1
+ 571 288
= 14100 14101
+ 563 5
* 14103 1
+ 2083 59
= 14104 14105
all 14106
spec 80 283 1079
spec 14107 168 14108
spec 14102 512 14109
refl 14082
law 14111
subst 14099 14081 14087 14110 14112
subst 14086 14088 14069 14098 14113
* 1 519
s 14115
= 13241 14116
+ 283 17
s 14118
= 1 14083
addS 283 17
law 14121
refl 14080
law 14123
subst 14120 14080 14119 14122 14124
= 563 193
+ 561 112
= 1 14127
refl 14118
law 14129
subst 14128 14118 127 1079 14130
subst 14126 127 14118 14131 2076
subst 2503 14119 14080 14125 14132
refl 13271
law 14134
subst 14117 561 14080 14133 14135
subst 14079 14082 14069 14114 14136
subst 14078 13271 14069 14137 14135
refl 14071
law 14139
subst 14077 14069 13271 14138 14140
+ 14051 14062
s 14142
+ 14053 14065
s 14144
= 14145 193
= 1 14073
* 14072 1
* 1876 1
* 9503 1
+ 14149 14150
= 14148 14151
+ 756 5
* 14153 1
* 756 1
+ 14155 59
= 14154 14156
all 14157
spec 80 876 1079
spec 14158 513 14159
spec 14152 14042 14160
refl 14070
law 14162
subst 14147 14070 14142 14161 14163
refl 14143
law 14165
subst 14146 14142 14070 14164 14166
addS 14051 14062
law 14168
subst 14068 14143 14071 14167 14169
subst 14068 14071 14047 14141 14170
+ 14053 193
= 14060 14172
= 1 14065
= 14065 1
* 168 14040
* 512 14041
* 14176 14177
* 519 14032
* 1 14179
= 14180 14058
* 283 14031
= 1 14182
= 14182 1
* 283 1597
* 561 1930
= 14186 571
refl 14185
law 14188
subst 14187 1597 512 1079 14189
+ 13687 11978
+ 12002 14191
+ 5 14192
= 1 14186
= 14186 1
+ 5 12002
* 12145 14196
* 2481 11985
= 14198 1
+ 14196 14191
+ 11985 1
+ 17 13390
= 14201 14202
spec 11306 12002 11307
spec 14203 14191 14204
* 51 14196
* 112 14196
+ 14206 14207
* 51 11985
* 127 11985
+ 14209 14210
= 14211 1
+ 14196 14207
+ 11985 14210
= 14214 14201
= 14210 1
+ 11978 13687
+ 1 12003
= 13362 14218
spec 15 11978 1079
spec 14219 13687 14220
* 112 12002
+ 148 14222
* 127 11980
+ 146 14224
= 14225 1
+ 11978 14222
+ 12003 14224
= 14228 13362
= 14224 1
* 5 348
* 17 11973
= 14232 70
refl 14231
law 14234
subst 14233 348 11980 12398 14235
* 11978 17
* 12003 1
* 17 2278
= 14238 14239
spec 3288 112 3289
spec 14240 17 14241
* 148 17
* 146 112
= 14244 4283
refl 14243
law 14246
subst 14245 148 11978 12732 14247
= 1 14244
* 146 1
* 127 70
= 14250 14251
spec 12707 5 12708
spec 14252 17 14253
subst 14249 14243 14222 14254 14247
subst 14230 14243 14237 14248 14255
subst 14230 14237 14231 14242 14256
subst 14230 14231 13687 14236 14257
refl 14227
law 14259
subst 14229 14222 13687 14258 14260
+ 1 14224
= 14225 14262
refl 14223
law 14264
subst 14263 148 11978 12732 14265
subst 14226 14227 14217 14261 14266
* 127 25
+ 146 2278
= 14268 14269
all 3391
spec 74 112 1079
spec 14271 5 14272
spec 14270 12002 14273
subst 14216 14223 14217 14267 14274
subst 14216 14217 14191 14221 14275
refl 14213
law 14277
subst 14215 14207 14191 14276 14278
+ 1 14210
= 14211 14280
= 14209 1
* 51 12002
+ 734 14283
+ 4264 12776
= 14285 1
+ 5 14283
+ 17 12776
= 14288 25
spec 56 12002 1079
refl 14287
law 14291
subst 14289 14283 12002 14290 14292
+ 1 12776
= 14285 14294
refl 14284
law 14296
subst 14295 734 5 12790 14297
subst 14286 14287 14196 14293 14298
spec 12797 12002 12798
subst 14282 14284 14196 14299 14300
refl 14208
law 14302
subst 14281 14206 14196 14301 14303
subst 14212 14213 14200 14279 14304
spec 12890 14196 12891
subst 14199 14208 14200 14305 14306
subst 14199 14200 14193 14205 14307
* 12145 1597
* 2481 1930
= 14310 12888
= 1930 1
* 13911 5
* 12145 17
= 14314 1
+ 734 69
+ 4264 348
= 14317 1
+ 5 69
+ 17 348
= 14320 25
refl 14319
law 14322
subst 14321 69 12002 13588 14323
= 14317 13712
refl 14316
law 14326
subst 14325 734 5 12790 14327
subst 14318 14319 14196 14324 14328
= 12869 12872
spec 2411 17 2412
spec 14330 5 14331
subst 14315 14316 14196 14329 14332
= 1930 4152
= 283 1
spec 9129 51 9130
= 1 12352
= 12352 1
= 12357 193
add0 17
law 14340
refl 13935
law 14342
subst 14339 13934 17 14341 14343
addS 17 0
law 14345
subst 14338 13935 168 14344 14346
refl 13929
law 14348
subst 14337 13929 168 14347 14349
subst 14335 13929 13911 14336 14350
refl 1597
law 14352
subst 14334 168 13911 14351 14353
subst 14312 14313 14196 14333 14354
refl 14309
law 14356
subst 14311 1597 14196 14355 14357
* 1 1930
= 14186 14359
subst 14360 283 12145 12370 14189
subst 14195 14309 14197 14358 14361
subst 14195 14197 14193 14308 14362
subst 14194 14185 14193 14363 14189
+ 5 11978
* 13911 14365
+ 17 12003
* 12145 14367
= 14368 1
+ 12002 13687
+ 14365 14370
+ 11980 13786
+ 14367 14372
= 14373 1
+ 11978 14370
+ 5 14375
+ 12003 14372
+ 17 14377
= 14378 25
= 14377 1
+ 12002 14217
+ 12003 13786
+ 11980 14382
= 14383 13390
refl 14381
law 14385
subst 14384 14217 14191 14221 14386
+ 12003 13390
+ 11980 13362
= 14388 14389
+ 12116 8
+ 12116 1
+ 5 14392
= 14391 14393
all 14394
spec 34 11978 1079
spec 14395 12002 14396
spec 14390 13687 14397
subst 14380 14381 14192 14387 14398
refl 14376
law 14400
subst 14379 14375 14192 14399 14401
+ 14367 1
+ 17 13362
= 14403 14404
spec 11306 11978 11307
spec 14405 14370 14406
subst 14374 14376 14193 14402 14407
* 51 14365
* 17 14365
+ 14409 14410
* 51 14367
* 112 14367
+ 14412 14413
= 14414 1
+ 14365 14410
+ 14367 14413
= 14417 14403
= 14413 1
+ 69 13822
* 112 12003
+ 348 14421
= 14422 1
+ 12002 13822
+ 11980 14421
= 14425 13390
= 14421 1
* 12002 112
spec 13459 112 13460
* 348 127
= 14430 2116
refl 13832
law 14432
subst 14431 69 12002 13588 14433
= 1 14430
spec 13730 112 13731
subst 14435 13832 13822 14436 14433
subst 14427 13832 14428 14434 14437
subst 14427 14428 13687 14429 14438
refl 14424
law 14440
subst 14426 13822 13687 14439 14441
+ 1 14421
= 14422 14443
refl 14420
law 14445
subst 14444 69 12002 13588 14446
subst 14423 14424 14370 14442 14447
* 112 25
+ 348 238
= 14449 14450
spec 12203 5 12204
spec 14451 11978 14452
subst 14419 14420 14370 14448 14453
refl 14416
law 14455
subst 14418 14410 14370 14454 14456
+ 1 14413
= 14414 14458
= 14412 1
+ 734 13495
* 51 12003
+ 4264 14462
= 14463 1
+ 5 13495
+ 17 14462
= 14466 25
spec 56 11978 1079
refl 14465
law 14469
subst 14467 13495 11978 14468 14470
+ 1 14462
= 14463 14472
refl 14461
law 14474
subst 14473 734 5 12790 14475
subst 14464 14465 14365 14471 14476
spec 12797 11978 12798
subst 14460 14461 14365 14477 14478
refl 14411
law 14480
subst 14459 14409 14365 14479 14481
subst 14415 14416 14371 14457 14482
spec 14330 14365 14331
subst 14369 14411 14371 14483 14484
subst 14369 14371 14193 14408 14485
* 13911 14040
* 12145 14031
= 14488 12869
= 14031 1
* 12145 5
* 2481 17
= 14492 1
+ 734 148
+ 4264 146
= 14495 1
+ 5 148
+ 17 146
= 14498 25
refl 14497
law 14500
subst 14499 148 11978 12732 14501
+ 1 146
= 14495 14503
refl 14494
law 14505
subst 14504 734 5 12790 14506
subst 14496 14497 14365 14502 14507
spec 12890 5 12891
subst 14493 14494 14365 14508 14509
= 14031 4152
refl 14040
law 14512
subst 14511 283 12145 12370 14513
subst 14490 14491 14365 14510 14514
refl 14487
law 14516
subst 14489 14040 14365 14515 14517
* 1 14031
= 14182 14519
refl 14176
law 14521
subst 14520 168 13911 14351 14522
subst 14184 14487 14366 14518 14523
subst 14184 14366 14193 14486 14524
subst 14184 14193 14185 14364 14525
subst 14184 14185 875 14190 14526
subst 14183 14176 875 14527 14522
* 1875 1
= 14529 14058
= 1 14179
= 14179 1
* 512 283
* 14533 875
* 519 561
* 14535 1875
* 1 1875
= 14536 14537
* 519 1
= 14539 14115
spec 66 512 1079
spec 14540 283 14541
refl 14534
law 14543
subst 14538 14533 875 14542 14544
= 1 14536
* 14535 1
* 519 571
= 14547 14548
* 1191 1
* 690 59
= 14550 14551
all 14552
spec 86 512 1079
spec 14553 283 14554
spec 14549 875 14555
subst 14546 14534 14177 14556 14544
subst 14532 14534 14000 14545 14557
refl 14177
law 14559
subst 14531 14177 14000 14558 14560
refl 14001
law 14562
subst 14530 14000 14177 14561 14563
subst 14181 875 14176 14528 14564
* 14031 1
* 9503 14566
* 14182 14539
= 14567 14568
* 11046 59
* 690 1
* 568 14571
= 14570 14572
all 14573
* 10183 59
* 8813 70
= 14575 14576
all 14577
all 14578
spec 354 168 1079
spec 14579 512 14580
spec 14574 14040 14581
spec 14569 14041 14582
subst 14175 14178 14001 14565 14583
refl 14062
law 14585
subst 14174 14062 14001 14584 14586
refl 14056
law 14588
subst 14173 14001 14062 14587 14589
subst 14061 14064 14047 14171 14590
+ 14053 1
= 14054 14592
refl 14052
law 14594
subst 14593 13999 14002 1079 14595
subst 14055 14056 14047 14591 14596
+ 14033 1
* 1876 14598
+ 14053 14149
= 14599 14600
* 756 8
+ 14022 14155
= 14602 14603
all 14604
spec 74 876 1079
spec 14605 14042 14606
spec 14601 1 14607
subst 14050 14052 14047 14597 14608
mp 14048 14049 14609
intro 14610
mp 14039 14044 14611
intro 14612
mp 14030 1079 14613
intro 14614
gen 14615
mp 14005 14021 14616
intro 14617
dne 14618
mp 13998 1079 14619
intro 14620
gen 14621
mp 13890 13989 14622
intro 14623
dne 14624
mp 13887 1079 14625
intro 14626
gen 14627
mp 378 1079 14628
intro 14629
dne 14630
intro 14631
intro 14632
intro 14633
intro 14634
gen 14635
gen 14636
gen 14637
gen 14638
mp 401 13877 14639
intro 14640
* 11973 69
= 14642 1
* 112 83
* 112 69
* 127 14645
= 14646 1
* 112 12305
* 146 148
= 1 14649
spec 14252 70 14253
refl 350
law 14652
subst 14650 350 14648 14651 14653
= 14646 2278
= 14645 1
* 17 148
= 1 14657
= 14657 1
= 14657 70
refl 12305
law 14661
subst 14660 70 4152 13445 14662
subst 14659 13820 13683 13841 14663
subst 14658 12305 13683 14664 14662
* 17 64
= 14222 1
* 1 69
= 14231 59
refl 14668
law 14670
subst 14669 69 12002 13588 14671
* 4152 5
spec 13437 5 13438
* 70 5
= 14243 4152
refl 14675
law 14677
subst 14676 70 4152 13445 14678
= 1 14243
spec 3287 5 13450
subst 14680 14675 14666 14681 14678
subst 14667 14675 14673 14679 14682
subst 14667 14673 14668 14674 14683
subst 14667 14668 13683 14672 14684
= 14645 238
refl 83
law 14687
subst 14686 59 64 13418 14688
subst 14656 14666 13683 14685 14689
subst 14656 13683 12305 14665 14690
refl 14644
law 14692
subst 14655 83 12305 14691 14693
subst 14647 14648 350 14654 14694
spec 12706 59 12709
subst 14643 14644 350 14695 14696
gen 14697
gen 14698
gen 14699
gen 14700
mp 355 14641 14701
intro 14702
spec 337 1 1079
mp 229 14704 1079
* 168 1
* 17 13328
s 14707
= 14706 14708
imp 14709 89
all 14710
imp 14711 89
s 59
* 6 14713
= 14714 341
spec 14710 14713 1079
s 64
* 193 14717
* 1 1
* 1 14719
s 14720
= 14718 14721
subst 819 5 193 1079 8243
* 6 5
s 14724
* 8223 14725
= 14726 1
+ 14719 14720
+ 14719 14728
+ 14719 14729
+ 1 14730
+ 1 14731
+ 1 14732
+ 51 14733
+ 51 14734
* 193 193
* 193 14736
s 14737
* 6 6
* 6 14739
s 14740
= 1 14741
= 14741 1
+ 14734 51
+ 339 340
+ 339 14745
+ 339 14746
+ 5 14747
+ 5 14748
+ 5 14749
+ 51 14750
+ 14751 51
= 14752 1
+ 14733 51
+ 51 14754
+ 14750 51
+ 51 14756
= 14757 216
= 14756 1
+ 51 14732
+ 1 14760
spec 12827 14732 12829
+ 14732 51
+ 1 14763
+ 14749 51
+ 5 14765
= 14766 8
= 14765 1
+ 51 14731
+ 1 14769
spec 12827 14731 12829
+ 14731 51
+ 1 14772
+ 14748 51
+ 5 14774
= 14775 8
= 14774 1
+ 51 14730
+ 1 14778
spec 12827 14730 12829
+ 14730 51
+ 1 14781
+ 14747 51
+ 5 14783
= 14784 8
= 14783 1
+ 51 14729
+ 14719 14787
+ 339 216
+ 339 1
+ 51 14790
= 14789 14791
+ 13328 8
+ 13328 1
+ 5 14794
= 14793 14795
all 14796
spec 34 14719 1079
spec 14797 51 14798
spec 14792 14729 14799
+ 14729 51
+ 14719 14801
+ 14746 51
+ 339 14803
= 14804 14790
= 14803 1
+ 51 14728
+ 14719 14807
spec 14792 14728 14799
+ 14728 51
+ 14719 14810
+ 14745 51
+ 339 14812
= 14813 14790
= 14812 1
+ 51 14720
+ 14719 14816
spec 14792 14720 14799
+ 14720 51
+ 14719 14819
+ 340 51
+ 339 14821
= 14822 14790
+ 340 1
+ 1 340
= 14824 14825
spec 15 14720 1079
spec 14826 51 14827
refl 14820
law 14829
subst 14823 14819 14816 14828 14830
+ 14745 1
+ 339 14824
= 14832 14833
+ 13328 5
+ 14835 1
= 14836 14793
all 14837
spec 23 14719 1079
spec 14838 14720 14839
spec 14834 51 14840
subst 14815 14820 14817 14831 14841
subst 14815 14817 14807 14818 14842
refl 14811
law 14844
subst 14814 14810 14807 14843 14845
+ 14746 1
+ 339 14832
= 14847 14848
spec 14838 14728 14839
spec 14849 51 14850
subst 14806 14811 14808 14846 14851
subst 14806 14808 14787 14809 14852
refl 14802
law 14854
subst 14805 14801 14787 14853 14855
+ 14747 1
+ 339 14847
= 14857 14858
spec 14838 14729 14839
spec 14859 51 14860
subst 14786 14802 14788 14856 14861
subst 14786 14788 14778 14800 14862
refl 14782
law 14864
subst 14785 14781 14778 14863 14865
+ 14748 1
+ 5 14857
= 14867 14868
spec 22 14730 3083
spec 14869 51 14870
subst 14777 14782 14779 14866 14871
subst 14777 14779 14769 14780 14872
refl 14773
law 14874
subst 14776 14772 14769 14873 14875
+ 14749 1
+ 5 14867
= 14877 14878
spec 22 14731 3083
spec 14879 51 14880
subst 14768 14773 14770 14876 14881
subst 14768 14770 14760 14771 14882
refl 14764
law 14884
subst 14767 14763 14760 14883 14885
+ 14750 1
+ 5 14877
= 14887 14888
spec 22 14732 3083
spec 14889 51 14890
subst 14759 14764 14761 14886 14891
subst 14759 14761 14734 14762 14892
refl 14755
law 14894
subst 14758 14754 14734 14893 14895
+ 14751 1
+ 51 14887
= 14897 14898
spec 2575 14733 2576
spec 14899 51 14900
subst 14753 14755 14735 14896 14901
s 14734
= 1 14752
+ 14734 0
s 14905
+ 14751 0
s 14907
= 14908 193
add0 14734
law 14910
refl 14906
law 14912
subst 14909 14905 14734 14911 14913
addS 14734 0
law 14915
subst 14753 14906 14903 14914 14916
refl 14744
law 14918
subst 14904 14744 14903 14917 14919
= 14741 193
= 14740 1
+ 1 14719
+ 1 14923
+ 51 14924
* 216 14925
+ 5 339
+ 5 14927
+ 51 14928
* 2407 14929
= 14930 1
+ 1 14729
+ 14925 14932
+ 5 14746
+ 14929 14934
= 14935 1
+ 14924 14932
+ 51 14937
+ 14928 14934
+ 51 14939
= 14940 216
= 14939 1
+ 14923 14932
+ 1 14943
+ 14927 14934
+ 5 14945
= 14946 8
= 14945 1
+ 14719 14932
+ 1 14949
+ 339 14934
+ 5 14951
= 14952 8
+ 339 8
+ 5 14790
= 14954 14955
spec 14797 1 14798
spec 14956 14729 14957
refl 14950
law 14959
subst 14953 14949 14731 14958 14960
+ 14927 1
= 14962 14955
spec 22 14719 3083
spec 14963 14932 14964
subst 14948 14950 14732 14961 14965
refl 14944
law 14967
subst 14947 14943 14732 14966 14968
+ 14928 1
+ 5 14962
= 14970 14971
spec 22 14923 3083
spec 14972 14932 14973
subst 14942 14944 14733 14969 14974
refl 14938
law 14976
subst 14941 14937 14733 14975 14977
+ 14929 1
+ 51 14970
= 14979 14980
spec 2575 14924 2576
spec 14981 14932 14982
subst 14936 14938 14734 14978 14983
* 51 14925
* 1 14925
+ 14985 14986
* 51 14929
* 5 14929
+ 14988 14989
= 14990 1
+ 14925 14986
+ 14929 14989
= 14993 14979
= 14989 1
* 1 14924
+ 52 14996
* 5 14928
+ 11399 14998
= 14999 1
+ 1 14996
+ 5 14998
= 15002 8
= 14998 1
* 1 14923
+ 14719 15005
* 5 14927
+ 339 15007
= 15008 14790
* 5 8
+ 339 59
= 15010 15011
spec 73 1 11453
spec 15012 14719 15013
refl 15006
law 15015
subst 15009 15005 14728 15014 15016
spec 15012 14923 15013
subst 15004 15006 14729 15017 15018
refl 15001
law 15020
subst 15003 14996 14729 15019 15021
+ 1 14998
= 14999 15023
refl 14997
law 15025
subst 15024 52 1 11461 15026
subst 15000 15001 14932 15022 15027
spec 11468 14924 11469
subst 14995 14997 14932 15028 15029
refl 14992
law 15031
subst 14994 14986 14932 15030 15032
+ 1 14989
= 14990 15034
= 14988 1
* 51 14924
+ 2589 15037
* 51 14928
+ 2589 15039
= 15040 1
+ 51 15037
+ 51 15039
= 15043 216
= 15039 1
* 51 14923
+ 55 15046
* 51 14927
+ 734 15048
= 15049 1
+ 1 15046
+ 5 15048
= 15052 8
= 15048 1
* 51 14719
+ 55 15055
* 51 339
+ 734 15057
= 15058 1
+ 1 15055
+ 5 15057
= 15061 8
spec 56 14719 1079
refl 15060
law 15064
subst 15062 15055 14719 15063 15065
+ 1 15057
= 15058 15067
refl 15056
law 15069
subst 15068 55 1 3454 15070
subst 15059 15060 14923 15066 15071
spec 2394 14719 3459
subst 15054 15056 14923 15072 15073
refl 15051
law 15075
subst 15053 15046 14923 15074 15076
+ 1 15048
= 15049 15078
refl 15047
law 15080
subst 15079 55 1 3454 15081
subst 15050 15051 14924 15077 15082
spec 2394 14923 3459
subst 15045 15047 14924 15083 15084
refl 15042
law 15086
subst 15044 15037 14924 15085 15087
+ 1 15039
= 15040 15089
refl 15038
law 15091
subst 15090 2589 51 2602 15092
subst 15041 15042 14925 15088 15093
spec 2609 14924 2610
subst 15036 15038 14925 15094 15095
refl 14987
law 15097
subst 15035 14985 14925 15096 15098
subst 14991 14992 14933 15033 15099
spec 2411 1 2412
spec 2410 14925 15101
subst 14931 14987 14933 15100 15102
subst 14931 14933 14734 14984 15103
* 216 14736
* 2407 14739
= 15106 2408
= 14739 1
* 216 216
* 2407 2407
= 15110 1
+ 216 14923
spec 2574 14923 13955
* 1 216
+ 2607 15114
* 51 2407
* 5 2407
+ 15116 15117
= 15118 1
+ 216 15114
+ 2407 15117
= 15121 2572
= 15117 1
+ 52 14719
+ 11399 339
+ 1 339
= 15125 15126
refl 15124
law 15128
subst 15127 52 1 11461 15129
spec 11468 1 11469
subst 15123 15124 14923 15130 15131
refl 15120
law 15133
subst 15122 15114 14923 15132 15134
+ 1 15117
= 15118 15136
= 15116 1
+ 2589 734
= 15139 1
+ 51 55
+ 51 734
= 15142 216
refl 15141
law 15144
subst 15143 55 1 3454 15145
= 15139 3520
refl 2608
law 15148
subst 15147 2589 51 2602 15149
subst 15140 15141 216 15146 15150
spec 2609 1 2610
subst 15138 2608 216 15151 15152
refl 15115
law 15154
subst 15137 2607 216 15153 15155
subst 15119 15120 15112 15135 15156
spec 2410 216 15101
subst 15111 15115 15112 15157 15158
subst 15111 15112 14925 15113 15159
* 216 193
* 2407 6
= 15162 2408
refl 15161
law 15164
subst 15163 193 216 13978 15165
* 1 6
= 14739 15167
refl 14736
law 15169
subst 15168 193 216 13978 15170
subst 15108 15161 15109 15166 15171
subst 15108 15109 14925 15160 15172
refl 15105
law 15174
subst 15107 14736 14925 15173 15175
* 1 14739
= 14740 15177
refl 14737
law 15179
subst 15178 193 216 13978 15180
subst 14922 15105 14926 15176 15181
subst 14922 14926 14734 15104 15182
refl 14738
law 15184
subst 14921 14737 14734 15183 15185
subst 14743 14903 14744 14920 15186
subst 14743 14744 14735 14902 15187
subst 14742 14738 14735 15188 15185
+ 51 216
+ 51 14923
* 15190 15191
+ 51 2407
+ 51 14927
* 15193 15194
= 15195 1
+ 1 14932
+ 51 15197
+ 15191 15198
+ 5 14934
+ 51 15200
+ 15194 15201
= 15202 1
+ 14923 15198
+ 51 15204
+ 14927 15201
+ 51 15206
= 15207 216
= 15206 1
+ 14719 15198
+ 1 15210
+ 339 15201
+ 5 15212
= 15213 8
= 15212 1
+ 14719 15197
+ 51 15216
+ 339 15200
+ 51 15218
= 15219 216
= 15218 1
spec 14956 14932 14957
subst 15221 14950 14732 14961 15222
refl 15217
law 15224
subst 15220 15216 14732 15223 15225
spec 14792 15197 14799
subst 15215 15217 14760 15226 15227
refl 15211
law 15229
subst 15214 15210 14760 15228 15230
spec 14963 15198 14964
subst 15209 15211 14761 15231 15232
subst 15209 14761 14734 14762 15233
refl 15205
law 15235
subst 15208 15204 14734 15234 15236
+ 15194 1
+ 51 14962
= 15238 15239
spec 2575 14923 2576
spec 15240 15198 15241
subst 15203 15205 14735 15237 15242
* 51 15191
* 216 15191
+ 15244 15245
* 51 15194
* 2407 15194
+ 15247 15248
= 15249 1
+ 15191 15245
+ 15194 15248
= 15252 15238
= 15248 1
+ 1 14728
+ 15191 15255
+ 5 14745
+ 15194 15257
= 15258 1
+ 14923 15255
+ 51 15260
+ 14927 15257
+ 51 15262
= 15263 216
= 15262 1
+ 14719 15255
+ 1 15266
+ 339 15257
+ 5 15268
= 15269 8
spec 14956 14728 14957
refl 15267
law 15272
subst 15270 15266 14932 15271 15273
spec 14963 15255 14964
subst 15265 15267 15197 15274 15275
refl 15261
law 15277
subst 15264 15260 15197 15276 15278
spec 15240 15255 15241
subst 15259 15261 15198 15279 15280
* 1 15191
+ 15244 15282
* 5 15194
+ 15247 15284
= 15285 1
+ 15191 15282
+ 15194 15284
= 15288 15238
= 15284 1
+ 52 15005
+ 11399 15007
= 15292 1
+ 1 15005
+ 5 15007
= 15295 8
refl 15294
law 15297
subst 15296 15005 14728 15014 15298
+ 1 15007
= 15292 15300
refl 15291
law 15302
subst 15301 52 1 11461 15303
subst 15293 15294 15255 15299 15304
spec 11468 14923 11469
subst 15290 15291 15255 15305 15306
refl 15287
law 15308
subst 15289 15282 15255 15307 15309
+ 1 15284
= 15285 15311
= 15247 1
+ 2589 15046
+ 2589 15048
= 15315 1
+ 51 15046
+ 51 15048
= 15318 216
refl 15317
law 15320
subst 15319 15046 14923 15074 15321
= 15315 15078
refl 15314
law 15324
subst 15323 2589 51 2602 15325
subst 15316 15317 15191 15322 15326
spec 2609 14923 2610
subst 15313 15314 15191 15327 15328
refl 15283
law 15330
subst 15312 15244 15191 15329 15331
subst 15286 15287 15256 15310 15332
spec 2410 15191 15101
subst 15254 15283 15256 15333 15334
subst 15254 15256 15198 15281 15335
refl 15251
law 15337
subst 15253 15245 15198 15336 15338
+ 1 15248
= 15249 15340
refl 15246
law 15342
subst 15341 15244 15191 15329 15343
subst 15250 15251 15199 15339 15344
* 15193 1
+ 55 2408
= 15346 15347
spec 2411 216 2412
spec 15348 15191 15349
subst 15196 15246 15199 15345 15350
subst 15196 15199 14735 15243 15351
* 193 1
s 15353
* 15190 15354
* 15193 14725
= 15356 15346
= 14725 1
+ 14923 51
+ 14927 51
= 15360 1
+ 51 14719
+ 1 15362
spec 12827 14719 12829
+ 14719 51
+ 1 15365
+ 339 51
+ 5 15367
= 15368 8
= 14790 15126
spec 15 14719 1079
spec 15370 51 15371
refl 15366
law 15373
subst 15369 15365 15362 15372 15374
spec 14963 51 14964
subst 15361 15366 15363 15375 15376
subst 15361 15363 15191 15364 15377
s 14923
= 1 15360
+ 14923 0
s 15381
+ 14927 0
s 15383
= 15384 193
add0 14923
law 15386
refl 15382
law 15388
subst 15385 15381 14923 15387 15389
addS 14923 0
law 15391
subst 15361 15382 15379 15390 15392
refl 15359
law 15394
subst 15380 15359 15379 15393 15395
= 14725 193
= 14724 1
* 216 1
* 2407 5
= 15400 1
+ 55 14719
+ 734 339
= 15403 15126
refl 15402
law 15405
subst 15404 55 1 3454 15406
spec 2410 1 15101
subst 15401 15402 14923 15407 15408
= 14724 64
refl 15353
law 15411
subst 15410 193 216 13978 15412
subst 15398 15399 14923 15409 15413
refl 15354
law 15415
subst 15397 15353 14923 15414 15416
subst 15358 15379 15359 15396 15417
subst 15358 15359 15191 15378 15418
refl 15355
law 15420
subst 15357 15354 15191 15419 15421
* 1 14725
= 14726 15423
s 193
= 8223 1
+ 216 51
+ 2407 51
= 15428 1
+ 51 13959
+ 51 13927
= 15431 216
refl 15430
law 15433
subst 15432 13959 216 13961 15434
spec 2574 51 13955
subst 15429 15430 15190 15435 15436
s 216
= 1 15428
+ 216 0
s 15440
+ 2407 0
s 15442
= 15443 193
add0 216
law 15445
refl 15441
law 15447
subst 15444 15440 216 15446 15448
addS 216 0
law 15450
subst 15429 15441 15438 15449 15451
refl 15427
law 15453
subst 15439 15427 15438 15452 15454
= 8223 193
refl 15425
law 15457
subst 15456 193 216 13978 15458
subst 15426 15438 15427 15455 15459
subst 15426 15427 15190 15437 15460
* 15425 15354
refl 15462
law 15463
subst 15424 15425 15190 15461 15464
subst 14727 15355 15192 15422 15465
subst 14727 15192 14735 15352 15466
subst 14727 14735 14738 15189 15467
subst 14722 193 5 14723 15468
mp 14715 14716 15469
intro 15470
mp 14712 1079 15471
intro 15472
gen 15473
mp 196 14705 15474
intro 15475
dne 15476
intro 15477
gen 15478
mp 347 14703 15479
intro 15480
spec 198 1 1079
spec 2070 1 2071
mp 229 15483 1079
subst 1669 1 0 1079 1671
mp 2068 15484 15485
intro 15486
mp 192 15482 15487
intro 15488
gen 15489
mp 338 15481 15490
intro 15491
imp 316 89
all 15493
= 9984 17
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
imp 616 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
* 193 5
spec 300 15505 1079
spec 15504 17 15506
imp 624 89
all 15508
imp 15509 89
spec 15508 1 1079
imp 9991 624
* 381 1
+ 15513 5
= 15514 512
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
imp 5579 15519
imp 15520 89
imp 15521 5588
all 15522
= 309 519
imp 15524 89
all 15525
imp 15526 89
imp 15527 89
imp 307 15528
imp 15529 89
imp 15530 5598
all 15531
all 15532
spec 329 112 1079
spec 15533 17 15534
spec 15523 5 15535
spec 15512 1 15536
mp 316 15537 1079
mp 325 15511 15538
intro 15539
mp 15510 1079 15540
intro 15541
gen 15542
mp 15494 15507 15543
intro 15544
dne 15545
gen 15546
gen 15547
gen 15548
mp 336 15492 15549
intro 15550
mp 315 1079 10126
intro 15552
dne 15553
mp 307 1079 15554
mp 313 1079 1079
intro 15556
intro 15557
mp 315 1079 15558
intro 15559
dne 15560
spec 464 1 1079
= 1 10139
subst 15563 309 127 1079 10147
subst 6482 309 318 10148 15564
mp 319 15562 15565
intro 15566
mp 466 1079 15567
intro 15568
gen 15569
mp 312 15561 15570
intro 15571
dne 15572
mp 322 15555 15573
intro 15574
intro 15575
gen 15576
gen 15577
gen 15578
gen 15579
mp 330 15551 15580
intro 15581
= 289 168
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
imp 287 15587
imp 15588 89
imp 15589 89
all 15590
imp 15591 89
imp 299 15592
all 15593
= 7 168
imp 15595 89
all 15596
imp 15597 89
+ 14706 5
= 15599 0
imp 15600 89
all 15601
imp 15602 89
imp 15603 89
imp 15598 15604
imp 15605 89
imp 15606 89
all 15607
imp 15608 89
ind 299
+ 58 0
= 15611 0
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
imp 220 15616
imp 15617 89
spec 15607 0 1079
mp 220 1079 13892
* 193 0
+ 15621 0
= 15622 0
spec 15613 0 1079
* 6 0
+ 15625 0
= 15626 1
mul0 193
law 15628
add0 15621
law 15630
subst 15627 15621 0 15629 15631
mp 15623 15624 15632
intro 15633
mp 15615 15620 15634
intro 15635
mp 15618 15619 15636
intro 15637
mp 15609 15610 15638
+ 571 5
= 15640 283
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
imp 12994 15645
imp 15646 89
imp 15647 89
all 15648
imp 15649 89
mp 293 1079 1079
intro 15651
intro 15652
mp 295 1079 15653
intro 15654
dne 15655
+ 2083 5
= 15657 561
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
imp 13085 15662
imp 15663 89
imp 15664 89
all 15665
imp 15666 89
= 6 283
imp 15668 89
s 168
+ 15670 1
= 15671 561
imp 15672 89
all 15673
imp 15674 89
+ 571 168
= 15676 283
imp 15677 89
all 15678
imp 15679 89
imp 15680 89
imp 15675 15681
imp 15682 89
spec 15665 6 1079
imp 13926 89
+ 1560 1
= 15686 5
imp 15687 89
all 15688
imp 15689 89
imp 15685 15690
imp 9369 15691
spec 210 6 1079
spec 15692 283 15693
mp 9323 15694 1079
mp 15669 15695 1079
mp 15675 1079 15696
+ 288 6
= 15698 168
spec 15678 1 1079
+ 568 168
= 15701 1
s 289
s 10170
= 15704 193
refl 15703
law 15706
subst 15705 289 17 1079 15707
addS 288 5
law 15709
subst 15702 15703 168 15708 15710
mp 15699 15700 15711
intro 15712
mp 15680 15697 15713
intro 15714
mp 15683 15684 15715
intro 15716
mp 15667 1079 15717
intro 15718
+ 571 0
= 15720 283
imp 15721 89
all 15722
imp 15723 89
imp 15724 89
imp 1929 15725
imp 15726 89
spec 15665 0 1079
spec 220 112 1079
mp 1929 1079 15729
* 283 193
+ 15731 0
= 15732 168
spec 15722 193 1079
+ 10615 0
= 15735 1
+ 288 283
= 10455 1
+ 64 1
+ 64 168
= 15739 15740
= 1 561
= 1 168
refl 6
law 15744
subst 15743 6 283 1079 15745
refl 283
law 15747
subst 15742 283 6 15746 15748
+ 58 6
refl 15750
law 15751
subst 15741 6 283 15749 15752
subst 15738 15698 168 15711 15753
mulS 283 1
law 15755
add0 15731
law 15757
subst 15736 15731 15737 15756 15758
subst 15736 15737 168 15754 15759
mp 15733 15734 15760
intro 15761
mp 15724 15730 15762
intro 15763
mp 15727 15728 15764
intro 15765
mp 15667 1079 15766
intro 15767
mp 15669 15719 15768
intro 15769
dne 15770
mp 15667 1079 15771
intro 15772
gen 15773
mp 292 15656 15774
intro 15775
dne 15776
intro 15777
mp 295 1079 10344
intro 15779
dne 15780
mp 287 15778 15781
mp 15650 1079 15782
intro 15783
gen 15784
mp 298 1079 15785
intro 15786
dne 15787
intro 15788
gen 15789
mp 15594 15639 15790
gen 15791
mp 301 15582 15792
intro 15793
= 8 283
imp 15795 89
all 15796
imp 15797 89
imp 15798 268
imp 229 15799
all 15800
imp 15801 272
imp 15802 89
imp 15803 89
imp 229 15804
imp 15805 89
imp 15806 89
all 15807
imp 15808 89
imp 280 15809
all 15810
= 8 0
imp 15812 89
all 15813
imp 15814 89
imp 15815 268
imp 229 15816
all 15817
imp 15818 200
imp 15819 89
imp 15820 89
imp 229 15821
imp 15822 89
imp 15823 89
all 15824
imp 15825 89
ind 280
= 59 168
imp 15828 89
all 15829
imp 15830 89
imp 15815 15831
imp 229 15832
all 15833
imp 102 89
imp 15834 15835
imp 15836 89
imp 15837 89
imp 220 15838
imp 15839 89
spec 15824 193 1079
spec 1687 1 1688
spec 1686 0 15842
mp 229 15843 1079
mp 15815 15844 1079
mp 1649 1678 15845
intro 15846
dne 15847
intro 15848
intro 15849
gen 15850
mp 15834 1079 15851
mp 102 15852 9966
intro 15853
mp 15837 15620 15854
intro 15855
mp 15840 15841 15856
intro 15857
mp 15826 15827 15858
= 8 561
imp 15860 89
all 15861
imp 15862 89
imp 15863 268
imp 229 15864
all 15865
imp 635 89
imp 15866 15867
imp 15868 89
imp 15869 89
imp 229 15870
imp 15871 89
imp 15872 89
all 15873
imp 15874 89
* 5 168
= 216 15876
imp 15877 89
all 15878
imp 15879 89
* 17 283
= 59 15881
imp 15882 89
all 15883
imp 15884 89
imp 15798 15885
imp 229 15886
all 15887
= 113 15876
imp 15889 89
all 15890
imp 15891 89
imp 15892 89
imp 15888 15893
imp 15894 89
imp 15895 89
imp 15880 15896
imp 15897 89
spec 15873 15167 1079
= 216 168
imp 15900 89
all 15901
imp 15902 89
spec 236 1 1079
spec 235 6 15904
mp 229 15905 1079
spec 220 5 1079
mp 15903 15906 15907
mp 15880 1079 15908
imp 15743 89
= 70 112
imp 15911 89
all 15912
imp 15913 89
= 70 148
imp 15915 89
all 15916
imp 15917 89
imp 15914 15918
spec 249 1 1079
spec 248 5 15920
spec 15919 168 15921
imp 363 416
imp 229 15923
spec 15924 1 1079
mp 229 15925 1079
spec 251 17 13206
spec 209 168 10720
mp 15798 15928 1079
mp 15910 15929 1079
mp 287 15927 15930
mp 264 15926 15931
mp 268 15922 15932
mp 15885 1079 15933
intro 15934
= 64 15876
spec 15883 5 1079
= 4152 15881
subst 1669 1 168 1079 1671
* 1 283
= 288 15940
spec 66 168 1079
spec 15941 5 15942
subst 15938 168 1 15939 15943
mp 15936 15937 15944
intro 15945
mp 15885 1079 15946
intro 15947
mp 15910 15935 15948
intro 15949
dne 15950
intro 15951
intro 15952
gen 15953
mp 15888 1079 15954
= 8 15876
imp 15956 89
all 15957
imp 15958 89
spec 9121 1 9122
spec 10887 15167 15960
mp 121 15961 1079
spec 259 1 1079
spec 258 6 15963
mp 15903 15964 15907
mp 15959 15962 15965
mp 15892 15955 15966
intro 15967
mp 15895 15909 15968
intro 15969
mp 15898 15899 15970
intro 15971
intro 15972
mp 121 1079 1079
intro 15974
intro 15975
mp 273 1079 15976
intro 15977
dne 15978
mp 121 15973 15979
intro 15980
mp 271 1079 1079
intro 15982
intro 15983
mp 273 1079 15984
intro 15985
dne 15986
mp 271 15981 15987
intro 15988
mp 274 1079 1079
intro 15990
intro 15991
mp 276 1079 15992
intro 15993
dne 15994
mp 274 15989 15995
intro 15996
mp 276 1079 4865
intro 15998
dne 15999
mp 229 15997 16000
intro 16001
mp 277 16002 1079
mp 15875 1079 16003
intro 16004
gen 16005
mp 279 1079 16006
intro 16007
dne 16008
intro 16009
gen 16010
mp 15811 15859 16011
gen 16012
mp 282 15794 16013
intro 16014
+ 11402 1
= 16016 69
imp 16017 89
all 16018
imp 16019 89
= 25 11402
imp 16021 89
all 16022
imp 16023 89
= 113 12190
imp 16025 89
all 16026
imp 16027 89
+ 12190 1
= 16029 5
imp 16030 89
all 16031
imp 16032 89
imp 16033 121
imp 16028 16034
spec 10888 11399 10889
spec 16035 59 16036
= 5 11399
spec 10727 11399 10728
= 1 11402
refl 11399
law 16041
subst 16040 11399 5 11425 16042
mp 16038 16039 16043
mp 16024 16037 16044
= 16029 148
imp 16046 89
all 16047
imp 16048 89
imp 229 16049
imp 13020 16050
= 147 1994
imp 16052 89
all 16053
imp 16054 89
imp 108 16055
imp 10937 16056
all 16057
= 2505 112
imp 16059 89
all 16060
imp 16061 89
+ 2107 1
= 16063 148
imp 16064 89
all 16065
imp 16066 89
imp 108 16067
imp 16062 16068
all 16069
all 16070
spec 157 5 1079
spec 16071 5 16072
spec 16058 51 16073
spec 16051 1 16074
mp 9315 16075 9317
mp 229 16076 1079
mp 16020 16045 16077
intro 16078
gen 16079
gen 16080
mp 260 16015 16081
intro 16082
+ 13929 1
= 16084 13927
imp 16085 89
all 16086
imp 16087 89
= 12069 18
imp 16089 89
all 16090
imp 16091 89
imp 16092 10885
all 16093
spec 166 5 1079
spec 16094 1 16095
spec 164 51 16096
= 169 13927
imp 16098 89
all 16099
imp 16100 89
= 16084 168
imp 16102 89
all 16103
imp 16104 89
+ 12352 1
= 16106 283
imp 16107 89
all 16108
imp 16109 89
= 16106 5
imp 16111 89
all 16112
imp 16113 89
imp 9369 16114
imp 16110 16115
+ 2504 1
= 16117 17
imp 16118 89
all 16119
imp 16120 89
= 16117 5
imp 16122 89
all 16123
imp 16124 89
imp 108 16125
imp 16121 16126
all 16127
spec 125 13927 1079
spec 16128 6 16129
spec 16116 13959 16130
= 13927 6
imp 13931 16114
spec 110 13927 1079
spec 16133 6 16134
subst 15743 6 2407 13948 15745
subst 13931 2407 6 16136 13928
mp 16132 16135 16137
mp 16105 16131 16138
= 7 13927
imp 16140 89
all 16141
imp 16142 89
= 665 168
imp 16144 89
all 16145
imp 16146 89
imp 186 9369
imp 16147 16148
spec 9382 193 9383
spec 16149 13959 16150
mp 173 16151 1079
= 193 13959
imp 13958 186
spec 110 193 1079
spec 16154 13959 16155
subst 13962 13959 216 13961 13976
subst 13958 216 13959 16157 13978
mp 16153 16156 16158
mp 16143 16152 16159
mp 16101 16139 16160
mp 16088 16097 16161
intro 16162
gen 16163
gen 16164
mp 253 16083 16165
intro 16166
= 2278 348
imp 16168 89
all 16169
imp 16170 89
* 112 64
= 16172 69
spec 16169 64 1079
* 127 12002
= 16175 1
* 238 5
* 1994 17
= 16178 4152
refl 16177
law 16180
subst 16179 238 17 1079 16181
= 1 16178
spec 12707 1 12708
spec 12235 5 16184
subst 16183 16177 16172 16185 16181
subst 16176 16177 69 16182 16186
mp 16173 16174 16187
intro 16188
mp 16171 1079 16189
intro 16190
gen 16191
mp 241 1079 16192
intro 16193
dne 16194
intro 16195
gen 16196
gen 16197
gen 16198
mp 250 16167 16199
intro 16200
+ 2589 1
= 16202 69
imp 16203 89
all 16204
imp 16205 89
= 216 2589
imp 16207 89
all 16208
imp 16209 89
= 16202 5
imp 16211 89
all 16212
imp 16213 89
imp 16214 229
imp 16210 16215
spec 1687 2589 1688
spec 16216 59 16217
= 51 2589
= 51 1
imp 16220 229
spec 110 51 1079
spec 16221 2589 16222
= 1 2589
refl 2589
law 16225
subst 16224 2589 51 2602 16226
mp 16219 16223 16227
mp 16210 16218 16228
= 16202 148
imp 16230 89
all 16231
imp 16232 89
imp 229 16233
imp 493 16234
= 10944 1994
imp 16236 89
all 16237
imp 16238 89
imp 108 16239
imp 359 16240
all 16241
spec 10959 5 10960
spec 16242 51 16243
spec 16235 1 16244
mp 225 16245 1079
mp 229 16246 1079
mp 16206 16229 16247
intro 16248
intro 16249
gen 16250
gen 16251
mp 237 16201 16252
intro 16253
imp 97 220
spec 175 0 1079
spec 16255 1 16256
mp 97 16257 12976
gen 16258
mp 221 16254 16259
intro 16260
spec 9382 1 9383
spec 12970 5 16262
spec 9713 1 9714
mp 108 16264 1079
mp 187 16265 1079
mp 186 16263 16266
mp 204 16267 1079
mp 9360 9361 16268
intro 16269
dne 16270
intro 16271
intro 16272
gen 16273
gen 16274
mp 215 16261 16275
intro 16276
mp 192 15482 1079
= 562 112
imp 16279 89
all 16280
imp 16281 89
spec 16280 1 1079
+ 561 5
= 16284 1
= 1 133
refl 135
law 16287
subst 16286 135 17 1079 16288
subst 2024 17 135 16289 2026
= 16284 128
+ 51 9128
+ 112 193
+ 127 6
= 1 16294
= 16294 1
+ 112 216
+ 127 2407
= 16298 1
+ 51 113
+ 51 8922
= 16301 216
spec 11765 1 11766
refl 16300
law 16304
subst 16302 113 9128 16303 16305
+ 127 216
+ 51 128
= 16307 16308
spec 11777 51 11778
spec 16309 1 16310
subst 16299 16300 16292 16306 16311
= 16294 128
refl 16293
law 16314
subst 16313 193 216 13978 16315
subst 16296 16297 16292 16312 16316
subst 16295 16293 16292 16317 16315
+ 12145 1
+ 2481 5
= 16320 1
+ 2481 1
= 16322 16308
spec 2575 112 2576
spec 16323 1 16324
subst 16321 16300 16292 16306 16325
= 16284 13
refl 665
law 16328
subst 16327 283 12145 12370 16329
subst 16285 16319 16292 16326 16330
subst 16285 16292 16293 16318 16331
subst 16291 193 5 14723 16332
subst 16285 135 17 16290 16333
mp 12965 16283 16334
intro 16335
mp 16282 1079 16336
intro 16337
gen 16338
mp 196 16278 16339
intro 16340
dne 16341
mp 12968 1079 16342
intro 16343
= 112 113
= 1 12356
refl 13934
law 16347
subst 16346 13934 17 14341 16348
subst 16345 0 1 15485 16349
subst 7418 25 5 1079 16350
mp 37 1079 16351
intro 16352
dne 16353
mp 12968 1079 16354
intro 16355
mp 192 16344 16356
intro 16357
dne 16358
mp 12968 1079 16359
intro 16360
gen 16361
mp 107 1079 16362
intro 16363
dne 16364
intro 16365
intro 16366
gen 16367
gen 16368
mp 211 16277 16369
intro 16370
imp 186 89
= 8 168
imp 16373 89
all 16374
imp 16375 89
imp 16372 16376
all 16377
imp 206 16378
all 16379
imp 97 89
imp 16381 15815
all 16382
ind 206
mp 97 1079 12976
intro 16385
dne 16386
intro 16387
gen 16388
mp 16383 16384 16389
= 25 283
imp 16391 89
all 16392
imp 16393 89
spec 175 1 1079
spec 174 17 16395
imp 15867 363
spec 16397 1 1079
= 562 6
imp 16399 89
all 16400
imp 16401 89
imp 635 16402
spec 175 17 1079
spec 16403 1 16404
mp 121 16405 1079
subst 9379 193 5 14723 16406
mp 12968 1079 16407
intro 16408
mp 272 16398 16409
mp 264 16396 16410
subst 15863 193 5 14723 16411
mp 16394 1079 16412
intro 16413
gen 16414
mp 196 16278 16415
intro 16416
dne 16417
mp 16376 1079 16418
intro 16419
spec 97 6 1079
subst 15798 0 1 15485 16421
mp 16376 1079 16422
intro 16423
mp 192 16420 16424
intro 16425
dne 16426
intro 16427
gen 16428
intro 16429
gen 16430
mp 16380 16390 16431
mp 207 16371 16432
intro 16433
= 193 0
imp 16435 89
= 6 193
imp 16437 89
all 16438
imp 16439 89
imp 16436 16440
imp 198 16441
all 16442
imp 1644 89
= 0 193
imp 16445 89
all 16446
imp 16447 89
imp 16444 16448
ind 198
mp 1644 1079 4227
intro 16451
dne 16452
intro 16453
mp 16449 16450 16454
= 193 193
spec 16438 1 1079
refl 193
law 16458
mp 16456 16457 16459
intro 16460
intro 16461
intro 16462
gen 16463
mp 16443 16455 16464
mp 199 16434 16465
intro 16466
mp 186 16263 1079
spec 110 1 1079
spec 109 5 16469
subst 819 5 1 1079 8243
mp 1669 16470 16471
mp 204 16468 16472
mp 9360 9361 16473
intro 16474
intro 16475
gen 16476
gen 16477
mp 190 16467 16478
intro 16479
nz 1
law 16481
+ 5 193
= 16483 13932
+ 1 6
= 16485 13964
= 6 0
imp 16486 16487
+ 1 168
= 16489 13
= 168 5
imp 16490 16491
all 16492
spec 46 193 1079
spec 16493 0 16494
spec 16488 5 16495
+ 17 6
= 16497 1
= 1 13934
refl 13932
law 16500
subst 16499 13932 5 13938 16501
subst 13910 5 13932 16502 1079
+ 17 2407
= 16504 1
+ 17 216
= 16506 13920
spec 11619 51 11620
spec 16507 1 16508
subst 16505 2573 13907 13918 16509
= 16497 25
refl 16483
law 16512
subst 16511 193 216 13978 16513
subst 16498 12826 13907 16510 16514
subst 16498 13907 7 13953 16515
subst 16498 7 13932 16503 16516
mp 16484 16496 16517
mp 16435 16482 16518
mp 89 1079 16519
intro 16520
gen 16521
mp 179 1079 16522
intro 16523
dne 16524
intro 16525
gen 16526
mp 182 16480 16527
intro 16528
spec 16145 1 1079
+ 283 5
= 16531 193
= 1 135
refl 25
law 16534
subst 16533 25 5 1079 16535
subst 819 5 25 16536 8243
= 16531 1
+ 51 42
s 25
s 135
= 1 16541
= 16541 1
+ 42 51
+ 5 112
+ 16545 51
= 16546 1
+ 1 13911
spec 12827 17 12829
+ 1 13929
+ 5 12352
= 16551 8
refl 16550
law 16553
subst 16552 13929 13911 14336 16554
+ 16545 1
= 16556 11617
spec 22 17 3083
spec 16557 51 16558
subst 16547 16550 16548 16555 16559
subst 16547 16548 16539 16549 16560
s 42
= 1 16546
+ 42 0
s 16564
+ 16545 0
s 16566
= 16567 193
add0 42
law 16569
refl 16565
law 16571
subst 16568 16564 42 16570 16572
addS 42 0
law 16574
subst 16547 16565 16562 16573 16575
refl 16544
law 16577
subst 16563 16544 16562 16576 16578
= 16541 193
spec 9129 1 9130
refl 16540
law 16582
subst 16580 25 42 16581 16583
subst 16543 16562 16544 16579 16584
subst 16543 16544 16539 16561 16585
subst 16542 16540 16539 16586 16583
+ 12145 5
= 16588 1
+ 51 135
= 16590 216
refl 13920
law 16592
subst 16591 25 42 16581 16593
= 16319 16300
spec 2575 17 2576
spec 16595 1 16596
subst 16589 13920 16539 16594 16597
= 16531 13
refl 169
law 16600
subst 16599 168 13911 14351 16601
subst 16538 13919 16539 16598 16602
subst 16538 16539 16540 16587 16603
subst 16532 25 5 16537 16604
mp 170 16530 16605
intro 16606
mp 16147 1079 16607
intro 16608
gen 16609
mp 107 1079 16610
intro 16611
dne 16612
intro 16613
gen 16614
gen 16615
mp 176 16529 16616
intro 16617
spec 130 1 1079
+ 113 5
= 16620 18
= 12069 113
= 8922 112
imp 16622 16623
= 8783 8
= 8782 5
imp 16625 16626
all 16627
spec 40 113 1079
spec 16628 17 16629
spec 16624 5 16630
+ 8922 17
= 16632 1
+ 1 16545
+ 133 5
= 1 16635
= 16635 1
+ 17 127
+ 16638 5
= 16639 1
+ 5 9128
spec 32 112 11635
+ 17 8922
= 16643 25
refl 11617
law 16645
subst 16644 113 9128 16303 16646
+ 16638 1
+ 17 128
= 16648 16649
spec 11306 112 11307
spec 16650 1 16651
subst 16640 11617 16641 16647 16652
subst 16640 16641 16634 16642 16653
= 16635 13
spec 11765 5 11766
refl 159
law 16657
subst 16655 135 16545 16656 16658
subst 16637 16556 16634 16654 16659
subst 16636 159 16634 16660 16658
+ 9128 5
+ 5 127
+ 16663 17
= 16664 1
+ 1 135
+ 5 133
= 16667 8
refl 16666
law 16669
subst 16668 135 16545 16656 16670
+ 16663 1
= 16672 11786
spec 22 112 3083
spec 16673 5 16674
subst 16665 16666 16634 16671 16675
= 16632 42
refl 16620
law 16678
subst 16677 113 9128 16303 16679
subst 16633 16662 16634 16676 16680
subst 16633 16634 159 16661 16681
subst 16633 159 18 1079 16682
mp 16621 16631 16683
mp 114 16619 16684
intro 16685
mp 132 1079 16686
intro 16687
gen 16688
mp 162 1079 16689
intro 16690
dne 16691
intro 16692
gen 16693
gen 16694
gen 16695
mp 167 16618 16696
intro 16697
* 364 112
+ 16699 1
= 16700 146
imp 16701 89
all 16702
imp 16703 89
* 512 127
+ 16705 1
= 16706 16699
imp 16707 89
all 16708
imp 16709 89
+ 11978 2278
+ 16699 16711
= 16712 146
spec 16708 16711 1079
+ 12003 64
+ 16705 16715
= 16716 4283
= 1 11192
refl 475
law 16719
subst 16718 475 127 1079 16720
subst 4243 127 475 16721 4245
* 11192 5
+ 12003 16723
+ 16705 16724
* 11192 1
= 16725 16726
= 1 8922
refl 113
law 16729
subst 16728 113 17 1079 16730
subst 2024 17 113 16731 2026
= 16725 1
+ 11978 12116
+ 2284 16734
+ 64 16735
* 475 113
* 11192 8922
= 1 16738
= 16738 1
+ 5 364
* 16741 9128
+ 17 512
* 16743 16663
= 16744 1
+ 64 11978
+ 2284 12116
+ 16746 16747
+ 12002 12003
* 127 512
+ 11250 16750
+ 16749 16751
= 16752 1
+ 11978 16747
+ 64 16754
+ 12003 16751
+ 12002 16756
= 16757 12020
+ 12003 11276
+ 11250 13362
= 16759 16760
spec 14395 2284 14396
spec 16761 12116 16762
refl 16755
law 16764
subst 16758 16754 16735 16763 16765
+ 16749 1
+ 12002 13362
= 16767 16768
spec 12136 11978 12137
spec 16769 16747 16770
subst 16753 16755 16736 16766 16771
* 5 9128
* 364 9128
+ 16773 16774
* 17 16663
* 512 16663
+ 16776 16777
= 16778 1
+ 16746 16774
+ 16749 16777
= 16781 16767
= 16777 1
+ 2272 16699
+ 1052 16705
= 16785 1
+ 2284 16699
+ 11250 16705
= 16788 11276
spec 11850 112 11851
refl 16787
law 16791
subst 16789 16699 12116 16790 16792
+ 1 16705
= 16785 16794
refl 16784
law 16796
subst 16795 2272 2284 11852 16797
subst 16786 16787 16747 16793 16798
* 519 8
* 519 5
+ 16801 14539
= 16800 16802
all 16803
spec 74 364 1079
spec 16804 1 16805
spec 2334 112 16806
subst 16783 16784 16747 16799 16807
refl 16780
law 16809
subst 16782 16774 16747 16808 16810
+ 1 16777
= 16778 16812
= 16776 1
+ 59 11978
+ 69 12003
= 16816 14218
refl 16815
law 16818
subst 16817 59 64 13418 16819
spec 11416 1 11417
spec 72 112 16821
subst 16814 16815 16746 16820 16822
refl 16775
law 16824
subst 16813 16773 16746 16823 16825
subst 16779 16780 16748 16811 16826
* 16743 1
+ 70 2332
= 16828 16829
* 135 1
+ 238 59
= 16831 16832
all 16833
spec 80 5 1079
spec 16834 364 16835
spec 16830 9128 16836
subst 16745 16775 16748 16827 16837
subst 16745 16748 16736 16772 16838
* 16741 113
* 16743 8922
= 16841 16828
refl 16840
law 16843
subst 16842 113 9128 16303 16844
* 1 8922
= 16738 16846
spec 11508 5 11509
refl 16737
law 16849
subst 16847 475 16741 16848 16850
subst 16740 16840 16742 16845 16851
subst 16740 16742 16736 16839 16852
subst 16739 16737 16736 16853 16850
+ 2284 11978
+ 64 16855
+ 12116 16856
+ 11250 12003
+ 12002 16858
+ 16750 16859
= 16860 1
+ 12116 16855
+ 64 16862
+ 16750 16858
+ 12002 16864
= 16865 12020
= 16864 1
+ 12116 11978
+ 2284 16868
+ 16750 12003
+ 11250 16870
= 16871 11276
+ 16750 1
+ 1 16750
= 16873 16874
spec 15 12116 1079
spec 16875 11978 16876
refl 16869
law 16878
subst 16872 16868 16734 16877 16879
+ 16750 11276
+ 11250 16873
= 16881 16882
* 364 519
+ 16884 8
+ 16884 1
+ 5 16886
= 16885 16887
all 16888
spec 34 12116 1079
spec 16889 2284 16890
spec 16883 11978 16891
subst 16867 16869 16735 16880 16892
refl 16863
law 16894
subst 16866 16862 16735 16893 16895
+ 16750 12020
+ 12002 16873
= 16897 16898
spec 16889 64 16890
spec 16899 16855 16900
subst 16861 16863 16736 16896 16901
* 475 1
+ 11978 16903
+ 12116 16904
+ 16750 16724
= 16906 16873
= 16724 1
+ 64 2284
+ 11978 16909
+ 12002 11250
+ 12003 16911
= 16912 1
+ 11978 2284
+ 64 16914
+ 12003 11250
+ 12002 16916
= 16917 12020
spec 14219 2284 14220
refl 16915
law 16920
subst 16918 16914 16855 16919 16921
+ 12003 12020
= 16923 16768
spec 14395 64 14396
spec 16924 2284 16925
subst 16913 16915 16856 16922 16926
= 16724 13362
= 16723 1
* 16741 1
* 16743 5
= 16931 1
+ 59 2272
+ 69 1052
= 16934 1
+ 64 2272
+ 12002 1052
= 16937 12020
refl 16936
law 16939
subst 16938 2272 2284 11852 16940
= 16934 11856
refl 16933
law 16943
subst 16942 59 64 13418 16944
subst 16935 16936 16909 16941 16945
spec 16830 1 16836
subst 16932 16933 16909 16946 16947
= 16723 64
refl 16903
law 16950
subst 16949 475 16741 16848 16951
subst 16929 16930 16909 16948 16952
refl 16904
law 16954
subst 16928 16903 16909 16953 16955
subst 16908 16910 16856 16927 16956
refl 16905
law 16958
subst 16907 16904 16856 16957 16959
+ 1 16724
= 16725 16961
+ 16699 16904
refl 16963
law 16964
subst 16962 16699 12116 16790 16965
subst 16733 16905 16857 16960 16966
subst 16733 16857 16736 16902 16967
subst 16733 16736 16737 16854 16968
subst 16727 113 17 16732 16969
subst 16717 475 127 16722 16970
mp 16713 16714 16971
intro 16972
mp 16710 1079 16973
intro 16974
gen 16975
mp 116 1079 16976
intro 16977
dne 16978
mp 16704 1079 16979
intro 16980
gen 16981
mp 131 1079 16982
intro 16983
dne 16984
intro 16985
intro 16986
gen 16987
gen 16988
gen 16989
gen 16990
mp 158 16698 16991
intro 16992
+ 364 112
+ 16994 1
= 16995 133
imp 16996 89
all 16997
imp 16998 89
+ 512 127
+ 17000 1
= 17001 16994
imp 17002 89
all 17003
imp 17004 89
+ 16994 8
= 17006 133
spec 17003 8 1079
+ 17000 18
= 17009 9128
+ 11192 1
= 17009 17011
= 17009 1
+ 112 364
+ 5 17014
+ 1 17015
+ 475 113
+ 11192 8922
= 1 17018
= 17018 1
+ 16741 9128
+ 16743 16663
= 17022 1
+ 1 17014
+ 5 17024
spec 32 17014 11635
+ 364 9128
+ 5 17027
+ 512 16663
+ 17 17029
= 17030 25
= 17029 1
+ 1 16994
+ 5 17000
= 17034 8
spec 11508 112 11509
refl 17033
law 17037
subst 17035 16994 17014 17036 17038
+ 519 8
+ 5 1087
= 17040 17041
all 17042
spec 34 364 1079
spec 17043 1 17044
spec 2562 112 17045
subst 17032 17033 17024 17039 17046
refl 17028
law 17048
subst 17031 17027 17024 17047 17049
+ 16743 1
+ 17 2560
= 17051 17052
spec 11306 364 11307
spec 17053 9128 17054
subst 17023 17028 17025 17050 17055
subst 17023 17025 17016 17026 17056
+ 16741 113
+ 16743 8922
= 17059 17051
refl 17058
law 17061
subst 17060 113 9128 16303 17062
+ 1 8922
= 17018 17064
refl 17017
law 17066
subst 17065 475 16741 16848 17067
subst 17020 17058 17021 17063 17068
subst 17020 17021 17016 17057 17069
subst 17019 17017 17016 17070 17067
+ 17014 13
+ 127 512
+ 17073 11357
= 17074 1
+ 1 16741
+ 112 17076
+ 5 16743
+ 127 17078
= 17079 1
+ 112 16741
+ 1 17081
+ 127 16743
+ 5 17083
= 17084 8
+ 127 25
= 17086 16649
spec 11777 5 11778
spec 17087 364 17088
refl 17082
law 17090
subst 17085 17081 17015 17089 17091
spec 11787 16741 11788
subst 17080 17082 17016 17092 17093
+ 364 13
+ 112 17095
+ 512 11357
+ 127 17097
= 17098 128
= 17097 1
+ 1 475
+ 5 11192
= 17102 8
refl 17101
law 17104
subst 17103 475 16741 16848 17105
spec 2562 5 17045
subst 17100 17101 17076 17106 17107
refl 17096
law 17109
subst 17099 17095 17076 17108 17110
+ 17073 1
+ 127 2560
= 17112 17113
+ 475 1
= 17115 11774
all 17116
spec 23 112 1079
spec 17117 364 17118
spec 17114 13 17119
subst 17075 17096 17077 17111 17120
subst 17075 17077 17016 17094 17121
+ 17014 8
+ 17073 18
= 17124 17112
refl 17123
law 17126
subst 17125 8 13 11577 17127
+ 1 18
= 17009 17129
refl 17006
law 17131
subst 17130 16994 17014 17036 17132
subst 17013 17123 17072 17128 17133
subst 17013 17072 17016 17122 17134
subst 17013 17016 17017 17071 17135
subst 17012 113 17 16732 17136
subst 17010 475 127 16722 17137
mp 17007 17008 17138
intro 17139
mp 17005 1079 17140
intro 17141
gen 17142
mp 116 1079 17143
intro 17144
dne 17145
mp 16999 1079 17146
intro 17147
gen 17148
mp 131 1079 17149
intro 17150
dne 17151
intro 17152
intro 17153
gen 17154
gen 17155
gen 17156
gen 17157
mp 145 16993 17158
intro 17159
= 11785 17
spec 16060 8 1079
+ 364 18
= 17163 1
= 17163 13
= 1 8782
subst 17166 8922 112 1079 8928
subst 2089 112 8922 17167 2091
+ 1 16663
+ 8782 5
= 1 17170
= 17170 1
+ 9125 5
= 17173 1
+ 5 10172
spec 32 127 11635
+ 17 475
= 17177 25
spec 2507 1 2508
refl 11786
law 17180
subst 17178 128 10172 17179 17181
+ 9125 1
+ 17 2505
= 17183 17184
spec 11306 127 11307
spec 17185 1 17186
subst 17174 11786 17175 17182 17187
subst 17174 17175 17169 17176 17188
= 17170 13
spec 2507 5 2508
refl 12069
law 17192
subst 17190 8922 16663 17191 17193
subst 17172 16672 17169 17189 17194
subst 17171 12069 17169 17195 17193
+ 127 13
+ 364 11357
= 17198 1
+ 5 8782
= 17200 8
refl 17064
law 17202
subst 17201 8922 16663 17191 17203
spec 2563 1 2564
spec 11776 5 17205
subst 17199 17064 17169 17204 17206
= 17163 2505
refl 11785
law 17209
subst 17208 8 13 11577 17210
subst 17164 17197 17169 17207 17211
subst 17164 17169 12069 17196 17212
subst 17165 8922 112 17168 17213
subst 17164 113 17 16732 17214
mp 17161 17162 17215
intro 17216
mp 16062 1079 17217
intro 17218
gen 17219
mp 116 1079 17220
intro 17221
dne 17222
mp 10885 1079 17223
intro 17224
gen 17225
mp 116 1079 17226
intro 17227
dne 17228
intro 17229
intro 17230
gen 17231
gen 17232
gen 17233
mp 126 17160 17234
intro 17235
= 13932 1
spec 106 0 1079
= 13934 1
subst 17239 5 1 1079 13938
mp 17237 17238 17240
intro 17241
intro 17242
gen 17243
gen 17244
mp 111 17236 17245
intro 17246
= 13959 193
spec 100 51 1079
= 1 6
subst 17250 193 216 13978 16459
subst 13963 216 193 17251 13961
mp 17248 17249 17252
intro 17253
gen 17254
mp 103 17247 17255
intro 17256
spec 95 1 1079
spec 3 1 1079
mp 3 17258 17259
intro 17260
gen 17261
mp 98 17257 17262
intro 17263
= 13964 1
spec 90 0 1079
mp 17265 17266 13968
intro 17267
gen 17268
mp 93 17264 17269
intro 17270
* 69 193
* 5 193
* 17 17273
= 17272 17274
imp 84 17275
all 17276
* 59 0
* 1 0
* 5 17279
= 17278 17280
ind 84
* 69 0
= 17283 1
* 5 0
* 17 0
= 17286 70
= 1 17285
mul0 1
law 17289
refl 17279
law 17291
subst 17288 17279 0 17290 17292
refl 17285
law 17294
subst 17287 0 17279 17293 17295
= 1 17286
mul0 5
law 17298
subst 17297 17285 0 17299 17295
subst 2068 17285 17280 17296 17300
mul0 59
law 17302
subst 17284 0 17280 17301 17303
mp 17281 17282 17304
* 348 6
= 17306 1
+ 82 69
* 348 5
+ 17309 348
= 17310 1
+ 83 69
+ 14645 348
= 17313 1
+ 59 5
* 17 17315
+ 69 17
* 112 17317
= 17318 238
* 17 6
= 1 17320
mulS 5 1
law 17322
refl 17273
law 17324
subst 17321 17273 17315 17323 17325
refl 17316
law 17327
subst 17319 17315 17273 17326 17328
= 1 17318
+ 69 1
* 112 17331
+ 14645 238
= 17332 17333
spec 12203 59 12204
spec 17334 5 17335
subst 17330 17316 17312 17336 17328
subst 17314 17316 17274 17329 17337
= 17310 13712
refl 17308
law 17340
subst 17339 82 83 1079 17341
subst 17311 17312 17274 17338 17342
mulS 69 1
law 17344
subst 17307 17308 17274 17343 17345
intro 17346
gen 17347
mp 17277 17305 17348
gen 17349
gen 17350
mp 87 17271 17351
intro 17352
+ 112 17
* 17354 5
= 17355 1
* 1 18
* 5 17354
= 17358 1
+ 4152 64
+ 11978 12002
= 17361 1
+ 70 64
+ 148 12002
+ 148 1
= 17364 17365
spec 66 1 1079
spec 65 5 17367
refl 17363
law 17369
subst 17366 64 59 17368 17370
+ 1 12002
= 17361 17372
spec 65 17 17367
refl 17360
law 17375
subst 17373 4152 70 17374 17376
subst 17362 17363 77 17371 17377
* 5 113
+ 11978 59
= 17379 17380
spec 73 17 11453
spec 17381 5 17382
subst 17359 17360 77 17378 17383
* 17354 1
* 1 17354
= 17385 17386
spec 66 18 1079
spec 17387 1 17388
subst 17356 17357 77 17384 17389
gen 17390
gen 17391
gen 17392
mp 81 17353 17393
intro 17394
* 17 16483
* 17 193
+ 69 17397
= 17396 17398
imp 72 17399
all 17400
* 5 13964
+ 59 17285
= 17402 17403
ind 72
* 17 13932
= 17406 1
= 69 1
+ 59 0
+ 69 0
= 17410 17331
refl 17409
law 17412
subst 17411 0 17285 17300 17413
= 1 17410
add0 59
law 17416
subst 17415 17409 59 17417 17413
subst 17408 17409 17403 17414 17418
= 17406 70
refl 17402
law 17421
subst 17420 13964 1 13968 17422
subst 17407 59 17403 17419 17423
mp 17404 17405 17424
* 112 16497
= 17426 1
* 17 9
s 18
* 112 17429
= 17430 1
+ 68 17
* 112 18
+ 17433 112
= 17434 1
+ 71 17
+ 348 148
+ 17437 112
= 17438 1
+ 70 17
+ 69 17440
+ 148 112
+ 348 17442
+ 348 1
= 17443 17444
* 112 6
= 1 17446
mulS 17 1
law 17448
refl 17397
law 17450
subst 17447 17397 17440 17449 17451
refl 17441
law 17453
subst 17445 17440 17397 17452 17454
+ 17437 1
+ 348 17365
= 17456 17457
+ 11973 5
+ 17459 1
+ 11973 8
= 17460 17461
all 17462
spec 23 69 1079
spec 17463 70 17464
spec 17458 17 17465
subst 17439 17441 17398 17455 17466
= 17434 9128
refl 17432
law 17469
subst 17468 68 71 1079 17470
subst 17435 17436 17398 17467 17471
mulS 17 8
law 17473
subst 17431 17432 17398 17472 17474
= 17426 238
addS 5 1
law 17477
refl 17396
law 17479
subst 17476 16483 9 17478 17480
subst 17427 17428 17398 17475 17481
intro 17482
gen 17483
mp 17401 17425 17484
gen 17485
gen 17486
mp 75 17395 17487
intro 17488
= 17273 15505
imp 65 17490
all 17491
= 17279 48
ind 65
= 17285 1
= 1 1650
spec 49 1 1079
refl 48
law 17498
subst 17496 48 0 17497 17499
subst 17495 0 48 17500 17290
mp 17493 17494 17501
= 17320 1
= 17317 1
+ 64 5
* 6 17
= 1 17506
spec 62 1 1079
spec 61 5 17508
refl 15505
law 17510
subst 17507 15505 17505 17509 17511
= 17317 42
refl 17315
law 17514
subst 17513 59 64 1079 17515
subst 17504 17505 15505 17512 17516
subst 17503 17315 15505 17517 17323
intro 17518
gen 17519
mp 17492 17502 17520
gen 17521
mp 67 17489 17522
intro 17523
* 6 193
+ 17273 193
= 17525 17526
imp 61 17527
all 17528
+ 17279 0
= 15621 17530
ind 61
= 15625 1
+ 17285 0
= 1 17534
add0 17279
law 17536
refl 17530
law 17538
subst 17535 17530 17279 17537 17539
subst 2068 17279 17530 17540 17293
subst 17533 0 17530 17541 15629
mp 17531 17532 17542
* 168 6
= 17544 1
+ 1597 168
= 17546 1
+ 60 6
+ 69 5
+ 17549 168
= 17550 1
+ 60 5
s 17552
+ 17549 17
s 17554
= 17555 1
+ 17315 1
s 17557
+ 17317 5
s 17559
= 17560 1
+ 17315 193
+ 17317 6
= 17563 16485
refl 17562
law 17565
subst 17564 17315 17273 17326 17566
= 1 17563
addS 17315 1
law 17569
subst 17568 17562 17558 17570 17566
subst 17561 17562 17526 17567 17571
= 17555 193
+ 17549 1
+ 17331 5
= 17574 17575
+ 445 1
+ 17444 5
= 17577 17578
all 17579
spec 29 59 1079
spec 17580 1 17581
spec 17576 5 17582
refl 17553
law 17584
subst 17573 17552 17557 17583 17585
subst 17556 17558 17526 17572 17586
addS 60 5
law 17588
subst 17551 17553 17526 17587 17589
= 17546 16489
subst 17591 58 60 1079 15752
subst 17547 17548 17526 17590 17592
mulS 6 1
law 17594
subst 17545 15750 17526 17593 17595
intro 17596
gen 17597
mp 17529 17543 17598
gen 17599
mp 63 17524 17600
intro 17601
* 51 193
= 17603 193
imp 56 17604
all 17605
= 4254 0
ind 56
mp 17607 17608 4330
* 51 6
= 17610 1
+ 55 51
+ 734 51
= 17613 1
+ 55 0
s 17615
+ 734 0
s 17617
= 17618 1
s 55
= 735 193
refl 17620
law 17622
subst 17621 55 1 1079 17623
= 17618 193
add0 55
law 17626
refl 17616
law 17628
subst 17625 17615 55 17627 17629
subst 17619 17620 193 17624 17630
addS 55 0
law 17632
subst 17614 17616 193 17631 17633
mulS 51 1
law 17635
subst 17611 17612 193 17634 17636
intro 17637
gen 17638
mp 17606 17609 17639
mp 57 17602 17640
intro 17641
= 11399 1
+ 17279 1
+ 17285 5
= 17645 1
= 17645 13
refl 17644
law 17648
subst 17647 17279 0 17290 17649
subst 17646 2 1 17259 17650
mulS 1 0
law 17652
subst 17643 17644 1 17651 17653
gen 17654
mp 54 17642 17655
intro 17656
* 0 193
= 17658 0
imp 49 17659
all 17660
* 0 0
= 17662 0
ind 49
mul0 0
law 17665
mp 17663 17664 17666
* 0 6
= 17668 1
+ 48 0
+ 1650 0
= 17671 1
add0 48
law 17673
subst 17672 48 0 1079 17674
mulS 0 1
law 17676
subst 17669 17670 0 17675 17677
intro 17678
gen 17679
mp 17661 17667 17680
mp 50 17657 17681
intro 17682
= 113 25
imp 17684 10169
= 128 8
= 127 5
imp 17686 17687
all 17688
spec 40 17 1079
spec 17689 5 17690
spec 17685 1 17691
= 135 1
= 16545 1
spec 14 5 13960
subst 17694 13 8 17695 1079
subst 17693 42 8 17696 16581
mp 36 17692 17697
intro 17698
gen 17699
gen 17700
gen 17701
mp 47 17683 17702
intro 17703
+ 17 193
= 17705 16483
imp 17706 37
imp 38 17707
all 17708
= 13932 13964
imp 17710 104
ind 38
subst 17239 13964 1 13968 1079
subst 1796 13932 1 17713 16502
intro 17714
mp 17711 17712 17715
= 16540 9
inj 25 8
law 17718
+ 112 6
= 17720 1
subst 17721 16483 9 17478 1079
= 1 17720
addS 17 1
law 17724
refl 17705
law 17726
subst 17723 17705 16540 17725 17727
subst 16543 17705 9 17722 17728
mp 17717 17719 17729
mp 36 1079 17730
intro 17731
intro 17732
gen 17733
mp 17709 17716 17734
gen 17735
gen 17736
mp 41 17704 17737
intro 17738
+ 112 18
= 17740 1
+ 17354 5
= 17742 1
+ 11357 1
+ 17 112
+ 17745 1
= 17746 12047
spec 11306 17 11307
spec 17747 1 17748
= 17742 13
spec 9129 5 9130
refl 19
law 17752
subst 17750 18 11357 17751 17753
subst 17743 17744 31 17749 17754
= 1 17742
+ 17354 1
= 17757 12046
spec 12071 5 12072
spec 17758 1 17759
subst 17756 19 20 17760 17753
subst 17741 19 31 17755 17761
gen 17762
gen 17763
gen 17764
mp 35 17739 17765
intro 17766
+ 17 13
+ 135 17
= 1 17769
spec 12071 1 12072
spec 11305 5 17771
refl 26
law 17773
subst 17770 26 17768 17772 17774
= 17740 113
refl 20
law 17777
subst 17776 8 13 11577 17778
subst 17741 17768 26 17775 17779
subst 17743 20 26 17780 17760
gen 17781
gen 17782
gen 17783
mp 30 17767 17784
intro 17785
+ 18 193
+ 17 16483
= 17787 17788
imp 21 17789
all 17790
+ 8 0
+ 5 13964
= 17792 17793
ind 21
+ 18 0
= 17796 1
= 18 25
= 1 13932
refl 13964
law 17800
subst 17799 13964 1 13968 17801
refl 8
law 17803
subst 17798 1 13964 17802 17804
add0 8
law 17806
subst 17797 8 17793 17805 17807
mp 17794 17795 17808
+ 17354 6
= 17810 1
s 19
s 17742
= 17813 1
s 20
s 17740
= 17816 1
+ 17 9
+ 112 17429
= 17819 113
= 1 16497
subst 17821 16483 9 17478 16513
refl 17818
law 17823
subst 17820 9 16483 17822 17824
= 1 17819
addS 17 8
law 17827
subst 17826 17818 17815 17828 17824
subst 17817 17818 17788 17825 17829
= 17813 193
refl 17812
law 17832
subst 17831 19 20 1079 17833
subst 17814 17815 17788 17830 17834
addS 18 1
law 17836
subst 17811 17812 17788 17835 17837
intro 17838
gen 17839
mp 17791 17809 17840
gen 17841
gen 17842
mp 24 17786 17843
intro 17844
= 16483 13902
imp 14 17846
all 17847
= 13964 2
ind 14
+ 0 5
= 1 17851
refl 2
law 17853
subst 17852 2 1 17259 17854
subst 17237 1 2 17855 13968
mp 17849 17850 17856
= 17429 1
s 13
= 1 13905
spec 11 1 1079
spec 10 5 17861
subst 17860 13902 17859 17862 13980
= 17429 193
refl 9
law 17865
subst 17864 8 13 1079 17866
subst 17858 17859 13902 17863 17867
subst 16498 9 13902 17868 17478
intro 17869
gen 17870
mp 17848 17857 17871
gen 17872
mp 16 17845 17873
intro 17874
+ 6 193
s 16483
= 17876 17877
imp 10 17878
all 17879
+ 193 0
= 17881 13965
ind 10
+ 6 0
= 17884 1
subst 16437 1 13964 17802 16459
add0 193
law 17887
subst 17885 193 13965 17886 17888
mp 17882 17883 17889
+ 168 6
= 17891 1
s 7
s 13908
= 17894 1
s 9
s 17429
= 17897 193
refl 17896
law 17899
subst 17898 9 16483 17822 17900
= 17894 193
refl 17893
law 17903
subst 17902 7 9 1079 17904
subst 17895 17896 17877 17901 17905
addS 6 1
law 17907
subst 17892 17893 17877 17906 17908
intro 17909
gen 17910
mp 17880 17890 17911
gen 17912
mp 12 17875 17913
intro 17914
+ 0 193
= 17916 193
imp 3 17917
all 17918
+ 0 0
= 17920 0
ind 3
add0 0
law 17923
mp 17921 17922 17924
+ 0 6
= 17926 1
s 2
s 17851
= 17929 193
refl 17928
law 17931
subst 17930 2 1 1079 17932
addS 0 1
law 17934
subst 17927 17928 193 17933 17935
intro 17936
gen 17937
mp 17919 17925 17938
mp 4 17915 17939"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n5) * n2))) → False)) → False) → (((∀ n10 : Nat, ((n1 = ((n10 * (Nat.succ ((Nat.succ n5) * n2))) + n6)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ n5) * n4))) + n7)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n2))) → False)) → False) → (((∀ n10 : Nat, ((n1 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n2))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n9)) → False)) → False) → False)) → False) → ((((n5 = 0) → (((n8 = n6) → ((n9 = n7) → False)) → False)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n8 = (((n5 * (Nat.succ n5)) * n6) + ((Nat.succ (Nat.succ 0)) * n7))) → ((n9 = ((n5 * (Nat.succ n5)) * n7)) → False)) → False)) → False)) → False))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n7 : Nat, ((n1 = ((n7 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n2))) → False)) → False) → (((∀ n12 : Nat, ((n1 = ((n12 * (Nat.succ ((Nat.succ n7) * n2))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n2))) → False)) → False) → (((∀ n12 : Nat, ((n1 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n2))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n11)) → False)) → False) → False)) → False) → ((((n7 = 0) → (((n10 = n8) → ((n11 = n9) → False)) → False)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n7) → False)) → False) → (((n10 = (((n7 * (Nat.succ n7)) * n8) + ((Nat.succ (Nat.succ 0)) * n9))) → ((n11 = ((n7 * (Nat.succ n7)) * n9)) → False)) → False)) → False)) → False))))))))))) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n0) * n2))) → False)) → False) → (((∀ n7 : Nat, ((n1 = ((n7 * (Nat.succ ((Nat.succ n0) * n2))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n0) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n6) → False)) → False) → (((((n0 = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → (((n0 * n5) + ((Nat.succ (Nat.succ 0)) * n6)) = (((Nat.succ (Nat.succ 0)) * n0) * n6))) → False)) → False) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n5) * n2)))) ∧ (∃ n10 : Nat, (n1 = ((n10 * (Nat.succ ((Nat.succ n5) * n2))) + n6)))) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ n5) * n4))) + n7)))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n2)))) ∧ (∃ n10 : Nat, (n1 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n2))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n9)))) → (((n5 = 0) → ((n8 = n6) ∧ (n9 = n7))) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → ((n8 = (((n5 * (Nat.succ n5)) * n6) + ((Nat.succ (Nat.succ 0)) * n7))) ∧ (n9 = ((n5 * (Nat.succ n5)) * n7)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n7 : Nat, (n1 = ((n7 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n7) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n2)))) ∧ (∃ n12 : Nat, (n1 = ((n12 * (Nat.succ ((Nat.succ n7) * n2))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n2)))) ∧ (∃ n12 : Nat, (n1 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n2))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n11)))) → (((n7 = 0) → ((n10 = n8) ∧ (n11 = n9))) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n7)) → ((n10 = (((n7 * (Nat.succ n7)) * n8) + ((Nat.succ (Nat.succ 0)) * n9))) ∧ (n11 = ((n7 * (Nat.succ n7)) * n9))))))))))))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n0) * n2)))) ∧ (∃ n7 : Nat, (n1 = ((n7 * (Nat.succ ((Nat.succ n0) * n2))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n0) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n6)) ∧ (((n0 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → (((n0 * n5) + ((Nat.succ (Nat.succ 0)) * n6)) = (((Nat.succ (Nat.succ 0)) * n0) * n6))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))))) :=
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
