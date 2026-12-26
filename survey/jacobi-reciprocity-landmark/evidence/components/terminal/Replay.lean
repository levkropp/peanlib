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
= 85 0
imp 86 10
all 87
imp 88 10
* 6 2
= 90 4
imp 91 10
all 92
imp 93 10
= 2 83
imp 95 10
= 2 0
imp 96 97
imp 94 98
all 99
imp 100 10
imp 89 101
imp 102 10
v n5
* 4 6
+ 104 105
* 4 2
+ 82 107
= 106 108
imp 109 10
all 110
imp 111 10
imp 112 10
all 113
imp 114 10
imp 115 10
= 84 82
= 6 82
imp 117 118
+ 83 2
= 120 84
imp 121 10
all 122
imp 123 10
= 32 84
imp 125 10
all 126
imp 127 10
* 84 14
+ 129 2
= 130 0
imp 131 10
imp 128 132
imp 133 10
imp 134 10
all 135
imp 136 10
imp 124 137
imp 138 10
imp 119 139
imp 140 10
* 83 6
s 142
= 85 143
imp 144 10
all 145
imp 146 10
* 2 143
+ 148 83
= 14 149
imp 150 10
all 151
imp 152 10
imp 153 10
imp 147 154
imp 155 10
* 6 40
s 157
+ 158 2
s 24
* 160 0
s 161
= 159 162
imp 163 10
all 164
imp 165 10
* 2 162
+ 167 157
= 4 168
imp 169 10
all 170
imp 171 10
imp 172 10
imp 166 173
imp 174 10
imp 64 175
imp 30 176
all 177
all 178
imp 23 10
imp 179 180
imp 181 10
imp 182 10
imp 156 183
imp 184 10
imp 185 10
all 186
imp 187 10
imp 188 10
all 189
imp 190 10
* 14 14
* 104 6
+ 192 193
* 104 2
+ 26 195
= 194 196
imp 197 10
all 198
imp 199 10
imp 200 10
all 201
imp 202 10
imp 203 10
all 204
imp 205 10
+ 14 105
+ 83 107
= 207 208
imp 209 10
all 210
imp 211 10
imp 212 10
all 213
imp 214 10
imp 206 215
imp 215 206
imp 217 10
imp 216 218
imp 219 10
imp 191 220
imp 141 221
imp 116 222
imp 103 223
all 224
all 225
all 226
all 227
= 85 4
imp 229 10
all 230
imp 231 10
= 90 104
imp 233 10
all 234
imp 235 10
= 2 4
imp 96 237
imp 236 238
all 239
imp 240 10
imp 232 241
imp 242 10
+ 26 193
+ 82 195
= 244 245
imp 246 10
all 247
imp 248 10
imp 249 10
all 250
imp 251 10
imp 252 10
= 120 4
imp 254 10
all 255
imp 256 10
+ 83 14
= 258 0
imp 257 259
+ 4 2
= 261 83
imp 262 10
all 263
imp 264 10
= 14 82
imp 265 266
imp 267 10
imp 260 268
imp 269 10
= 130 4
imp 271 10
imp 128 272
imp 273 10
imp 274 10
all 275
imp 276 10
imp 124 277
imp 278 10
imp 119 279
imp 280 10
v n9
* 6 282
s 283
+ 284 2
= 285 162
imp 286 10
all 287
imp 288 10
+ 167 283
= 4 290
imp 291 10
all 292
imp 293 10
imp 294 10
imp 289 295
imp 296 10
imp 64 297
imp 30 298
all 299
all 300
imp 301 180
imp 302 10
imp 303 10
imp 156 304
imp 305 10
imp 306 10
all 307
imp 308 10
imp 309 10
all 310
imp 311 10
+ 14 193
+ 4 195
= 313 314
imp 315 10
all 316
imp 317 10
imp 318 10
all 319
imp 320 10
imp 321 10
+ 83 195
= 313 323
imp 324 10
all 325
imp 326 10
imp 327 10
all 328
imp 329 10
imp 322 330
imp 312 331
imp 281 332
imp 270 333
imp 253 334
imp 243 335
all 336
all 337
all 338
all 339
all 340
imp 341 10
imp 228 342
imp 343 10
imp 344 10
imp 81 345
imp 346 10
= 14 84
imp 348 10
= 25 33
imp 350 10
all 351
imp 352 10
* 24 40
s 354
= 32 355
imp 356 10
all 357
imp 358 10
* 2 355
+ 360 6
= 282 361
imp 362 10
all 363
imp 364 10
imp 365 10
imp 359 366
imp 367 10
= 85 6
imp 369 10
all 370
imp 371 10
= 90 14
imp 373 10
all 374
imp 375 10
= 2 6
imp 96 377
imp 376 378
all 379
imp 380 10
imp 372 381
imp 382 10
= 2 84
imp 384 10
imp 385 10
imp 383 386
imp 387 10
imp 368 388
imp 353 389
all 390
all 391
s 26
+ 393 2
s 33
* 395 6
s 396
= 394 397
imp 398 10
all 399
imp 400 10
* 2 397
+ 402 26
= 14 403
imp 404 10
all 405
imp 406 10
imp 407 10
imp 401 408
imp 409 10
= 32 40
imp 411 10
all 412
imp 413 10
* 1 4
s 415
= 25 416
imp 417 10
all 418
imp 419 10
* 2 416
+ 421 14
= 104 422
imp 423 10
all 424
imp 425 10
imp 426 10
imp 420 427
imp 428 10
v n11
* 1 430
s 431
= 32 432
imp 433 10
all 434
imp 435 10
v n12
* 2 432
+ 438 6
= 437 439
imp 440 10
all 441
imp 442 10
imp 443 10
imp 436 444
imp 445 10
* 14 6
s 447
+ 448 2
s 1
* 450 4
s 451
= 449 452
imp 453 10
all 454
imp 455 10
* 2 452
+ 457 447
= 104 458
imp 459 10
all 460
imp 461 10
imp 462 10
imp 456 463
imp 464 10
imp 465 10
imp 446 466
imp 467 10
imp 468 10
imp 429 469
imp 470 10
imp 471 10
all 472
imp 473 10
imp 474 10
all 475
imp 476 10
imp 414 477
all 478
imp 479 10
imp 410 480
imp 481 10
imp 482 10
imp 156 483
imp 484 10
imp 485 10
all 486
imp 487 10
imp 488 10
all 489
imp 490 10
s 104
+ 492 2
= 493 397
imp 494 10
all 495
imp 496 10
+ 402 104
= 14 498
imp 499 10
all 500
imp 501 10
imp 502 10
imp 497 503
imp 504 10
* 5 437
s 506
= 32 507
imp 508 10
all 509
imp 510 10
v n13
* 2 507
+ 513 6
= 512 514
imp 515 10
all 516
imp 517 10
imp 518 10
imp 511 519
imp 520 10
v n14
= 90 522
imp 523 10
all 524
imp 525 10
imp 526 118
imp 526 10
* 0 6
+ 192 529
v n16
* 0 2
+ 531 532
= 530 533
imp 534 10
all 535
imp 536 10
imp 537 10
all 538
imp 539 10
imp 540 10
all 541
imp 542 10
= 6 83
imp 543 544
imp 543 10
= 6 84
imp 546 547
imp 548 10
imp 545 549
imp 550 10
imp 528 551
imp 552 10
imp 527 553
imp 554 10
imp 555 10
imp 521 556
imp 557 10
imp 558 10
all 559
imp 560 10
imp 561 466
imp 562 10
imp 563 10
imp 429 564
imp 565 10
imp 566 10
all 567
imp 568 10
imp 569 10
all 570
imp 571 10
imp 414 572
all 573
imp 574 10
imp 505 575
imp 576 10
imp 577 10
imp 156 578
imp 579 10
imp 580 10
all 581
imp 582 10
imp 583 10
all 584
imp 585 10
* 40 2
= 587 4
imp 588 10
all 589
imp 590 10
imp 591 118
imp 591 10
v n10
* 594 6
+ 192 595
* 594 2
+ 26 597
= 596 598
imp 599 10
all 600
imp 601 10
imp 602 10
all 603
imp 604 10
imp 605 10
all 606
imp 607 10
imp 608 544
imp 608 10
imp 610 547
imp 611 10
imp 609 612
imp 613 10
imp 593 614
imp 615 10
imp 592 616
imp 617 10
= 130 594
imp 619 10
imp 128 620
imp 621 10
imp 622 10
all 623
imp 624 10
imp 124 625
imp 626 10
imp 119 627
imp 628 10
= 2 82
imp 117 630
* 84 6
+ 632 2
= 633 26
imp 634 10
imp 128 635
imp 636 10
imp 637 10
all 638
imp 639 10
imp 124 640
imp 641 10
imp 631 642
imp 643 10
+ 2 2
= 447 645
imp 646 10
all 647
imp 648 10
= 14 83
imp 649 650
imp 649 10
imp 652 348
imp 653 10
imp 651 654
imp 655 10
imp 656 10
imp 644 657
imp 658 10
imp 659 10
imp 629 660
imp 661 10
imp 662 10
all 663
imp 664 10
imp 665 10
all 666
imp 667 10
s 84
* 669 6
+ 4 670
* 14 0
* 669 2
+ 672 673
= 671 674
imp 675 10
all 676
imp 677 10
imp 678 10
all 679
imp 680 10
imp 668 681
imp 618 682
imp 586 683
imp 491 684
imp 392 685
all 686
all 687
all 688
all 689
all 690
imp 349 691
imp 103 692
all 693
all 694
all 695
= 25 0
imp 697 10
all 698
imp 699 10
* 24 4
s 701
= 32 702
imp 703 10
all 704
imp 705 10
* 2 702
+ 707 6
= 104 708
imp 709 10
all 710
imp 711 10
imp 712 10
imp 706 713
imp 714 10
imp 715 388
imp 700 716
all 717
all 718
s 40
+ 720 2
* 1 6
s 722
= 721 723
imp 724 10
all 725
imp 726 10
* 2 723
+ 728 40
= 14 729
imp 730 10
all 731
imp 732 10
imp 733 10
imp 727 734
imp 735 10
= 32 4
imp 737 10
all 738
imp 739 10
* 1 33
s 741
= 32 742
imp 743 10
all 744
imp 745 10
* 2 742
+ 747 6
= 40 748
imp 749 10
all 750
imp 751 10
imp 752 10
imp 746 753
imp 754 10
imp 755 466
imp 756 10
imp 757 10
imp 429 758
imp 759 10
imp 760 10
all 761
imp 762 10
imp 763 10
all 764
imp 765 10
imp 740 766
all 767
imp 768 10
imp 736 769
imp 770 10
imp 771 10
imp 156 772
imp 773 10
imp 774 10
all 775
imp 776 10
imp 777 10
all 778
imp 779 10
* 24 430
s 781
= 32 782
imp 783 10
all 784
imp 785 10
* 2 782
+ 787 6
= 437 788
imp 789 10
all 790
imp 791 10
imp 792 10
imp 786 793
imp 794 10
imp 795 388
imp 353 796
all 797
all 798
* 1 522
s 800
= 32 801
imp 802 10
all 803
imp 804 10
v n15
* 2 801
+ 807 6
= 806 808
imp 809 10
all 810
imp 811 10
imp 812 10
imp 805 813
imp 814 10
imp 815 466
imp 816 10
imp 817 10
imp 429 818
imp 819 10
imp 820 10
all 821
imp 822 10
imp 823 10
all 824
imp 825 10
imp 414 826
all 827
imp 828 10
imp 410 829
imp 830 10
imp 831 10
imp 156 832
imp 833 10
imp 834 10
all 835
imp 836 10
imp 837 10
all 838
imp 839 10
* 720 6
s 841
= 493 842
imp 843 10
all 844
imp 845 10
* 2 842
+ 847 104
= 14 848
imp 849 10
all 850
imp 851 10
imp 852 10
imp 846 853
imp 854 10
= 32 282
imp 856 10
all 857
imp 858 10
* 5 512
s 860
= 32 861
imp 862 10
all 863
imp 864 10
* 2 861
+ 866 6
= 522 867
imp 868 10
all 869
imp 870 10
imp 871 10
imp 865 872
imp 873 10
= 90 594
imp 875 10
all 876
imp 877 10
imp 878 118
imp 878 10
+ 437 532
= 530 881
imp 882 10
all 883
imp 884 10
imp 885 10
all 886
imp 887 10
imp 888 10
all 889
imp 890 10
imp 891 544
imp 891 10
imp 893 547
imp 894 10
imp 892 895
imp 896 10
imp 880 897
imp 898 10
imp 879 899
imp 900 10
imp 901 10
imp 874 902
imp 903 10
imp 904 10
all 905
imp 906 10
imp 907 466
imp 908 10
imp 909 10
imp 429 910
imp 911 10
imp 912 10
all 913
imp 914 10
imp 915 10
all 916
imp 917 10
imp 859 918
all 919
imp 920 10
imp 855 921
imp 922 10
imp 923 10
imp 156 924
imp 925 10
imp 926 10
all 927
imp 928 10
imp 929 10
all 930
imp 931 10
+ 5 2
= 933 397
imp 934 10
all 935
imp 936 10
+ 402 4
= 14 938
imp 939 10
all 940
imp 941 10
imp 942 10
imp 937 943
imp 944 10
* 5 806
s 946
= 32 947
imp 948 10
all 949
imp 950 10
* 2 947
+ 952 6
= 531 953
imp 954 10
all 955
imp 956 10
imp 957 10
imp 951 958
imp 959 10
v n17
= 90 961
imp 962 10
all 963
imp 964 10
imp 965 118
imp 965 10
v n19
+ 968 532
= 530 969
imp 970 10
all 971
imp 972 10
imp 973 10
all 974
imp 975 10
imp 976 10
all 977
imp 978 10
imp 979 544
imp 979 10
imp 981 547
imp 982 10
imp 980 983
imp 984 10
imp 967 985
imp 986 10
imp 966 987
imp 988 10
imp 989 10
imp 960 990
imp 991 10
imp 992 10
all 993
imp 994 10
imp 995 466
imp 996 10
imp 997 10
imp 429 998
imp 999 10
imp 1000 10
all 1001
imp 1002 10
imp 1003 10
all 1004
imp 1005 10
imp 414 1006
all 1007
imp 1008 10
imp 945 1009
imp 1010 10
imp 1011 10
imp 156 1012
imp 1013 10
imp 1014 10
all 1015
imp 1016 10
imp 1017 10
all 1018
imp 1019 10
= 130 26
imp 1021 10
imp 128 1022
imp 1023 10
imp 1024 10
all 1025
imp 1026 10
imp 124 1027
imp 1028 10
imp 119 1029
imp 1030 10
= 633 512
imp 1032 10
imp 128 1033
imp 1034 10
imp 1035 10
all 1036
imp 1037 10
imp 124 1038
imp 1039 10
imp 631 1040
imp 1041 10
imp 1042 657
imp 1043 10
imp 1044 10
imp 1031 1045
imp 1046 10
imp 1047 10
all 1048
imp 1049 10
imp 1050 10
all 1051
imp 1052 10
imp 1053 681
imp 1020 1054
imp 932 1055
imp 840 1056
imp 799 1057
all 1058
all 1059
all 1060
all 1061
all 1062
imp 780 1063
imp 719 1064
all 1065
all 1066
all 1067
all 1068
all 1069
all 1070
imp 696 1071
imp 347 1072"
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
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
s 142
+ 253 1
v n5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 253 5
+ 261 127
= 262 255
* 253 1
+ 264 17
= 265 255
imp 266 219
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
s 127
= 184 276
imp 277 89
all 278
imp 279 89
* 276 1
+ 281 17
= 282 142
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
= 7 276
imp 290 89
all 291
imp 292 89
+ 281 5
= 294 142
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 301 119
imp 289 302
all 303
all 304
all 305
all 306
* 183 127
s 308
= 7 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 5
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
* 309 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 313 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
* 276 142
s 337
= 184 338
imp 339 89
all 340
imp 341 89
* 1 338
+ 343 17
= 255 344
imp 345 89
all 346
imp 347 89
imp 348 89
imp 342 349
imp 350 89
= 7 338
imp 352 89
all 353
imp 354 89
+ 343 5
= 255 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 363 119
imp 351 364
all 365
all 366
all 367
all 368
all 369
s 51
+ 371 1
* 51 5
s 373
= 372 374
imp 375 89
all 376
imp 377 89
* 1 374
+ 379 51
= 17 380
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
+ 276 1
= 388 374
imp 389 89
all 390
imp 391 89
+ 379 127
= 17 393
imp 394 89
all 395
imp 396 89
imp 397 89
imp 392 398
imp 399 89
= 7 0
imp 401 89
all 402
imp 403 89
v n7
* 276 405
s 406
= 7 407
imp 408 89
all 409
imp 410 89
v n8
* 1 407
+ 413 5
= 412 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 411 419
imp 420 89
s 69
+ 422 1
s 276
* 424 142
s 425
= 423 426
imp 427 89
all 428
imp 429 89
* 1 426
+ 431 69
= 255 432
imp 433 89
all 434
imp 435 89
imp 436 89
imp 430 437
imp 438 89
imp 439 89
imp 421 440
imp 441 89
imp 442 89
imp 351 443
imp 444 89
imp 445 89
all 446
imp 447 89
imp 448 89
all 449
imp 450 89
imp 404 451
all 452
imp 453 89
imp 400 454
imp 455 89
imp 456 89
imp 387 457
imp 458 89
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
= 1 51
imp 465 466
all 467
all 468
all 469
* 253 412
s 471
= 7 472
imp 473 89
all 474
imp 475 89
v n9
* 1 472
+ 478 5
= 477 479
imp 480 89
all 481
imp 482 89
imp 483 89
imp 476 484
imp 485 89
v n10
= 59 487
imp 488 89
all 489
imp 490 89
= 5 0
imp 491 492
imp 491 89
* 17 17
+ 495 163
v n12
* 127 1
+ 497 498
= 496 499
imp 500 89
all 501
imp 502 89
imp 503 89
all 504
imp 505 89
imp 506 89
all 507
imp 508 89
= 5 51
imp 509 510
imp 509 89
= 5 371
imp 512 513
imp 514 89
imp 511 515
imp 516 89
imp 494 517
imp 518 89
imp 493 519
imp 520 89
imp 521 89
imp 486 522
imp 523 89
imp 524 89
all 525
imp 526 89
imp 527 440
imp 528 89
imp 529 89
imp 351 530
imp 531 89
imp 532 89
all 533
imp 534 89
imp 535 89
all 536
imp 537 89
imp 404 538
all 539
imp 540 89
imp 400 541
imp 542 89
imp 543 89
imp 387 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 549 89
all 550
imp 551 89
imp 552 466
all 553
all 554
all 555
all 556
s 253
* 558 5
s 559
= 388 560
imp 561 89
all 562
imp 563 89
* 1 560
+ 565 127
= 17 566
imp 567 89
all 568
imp 569 89
imp 570 89
imp 564 571
imp 572 89
= 7 256
imp 574 89
all 575
imp 576 89
* 253 477
s 578
= 7 579
imp 580 89
all 581
imp 582 89
* 1 579
+ 584 5
= 487 585
imp 586 89
all 587
imp 588 89
imp 589 89
imp 583 590
imp 591 89
v n11
= 59 593
imp 594 89
all 595
imp 596 89
imp 597 492
imp 597 89
v n13
+ 600 498
= 496 601
imp 602 89
all 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 608 89
all 609
imp 610 89
imp 611 510
imp 611 89
imp 613 513
imp 614 89
imp 612 615
imp 616 89
imp 599 617
imp 618 89
imp 598 619
imp 620 89
imp 621 89
imp 592 622
imp 623 89
imp 624 89
all 625
imp 626 89
imp 627 440
imp 628 89
imp 629 89
imp 351 630
imp 631 89
imp 632 89
all 633
imp 634 89
imp 635 89
all 636
imp 637 89
imp 577 638
all 639
imp 640 89
imp 573 641
imp 642 89
imp 643 89
imp 387 644
imp 645 89
imp 646 89
all 647
imp 648 89
imp 649 89
all 650
imp 651 89
v n6
s 653
* 654 5
s 655
= 254 656
imp 657 89
all 658
imp 659 89
* 1 656
+ 661 142
= 17 662
imp 663 89
all 664
imp 665 89
imp 666 89
imp 660 667
imp 668 89
= 7 405
imp 670 89
all 671
imp 672 89
* 253 593
s 674
= 7 675
imp 676 89
all 677
imp 678 89
* 1 675
+ 680 5
= 497 681
imp 682 89
all 683
imp 684 89
imp 685 89
imp 679 686
imp 687 89
= 59 600
imp 689 89
all 690
imp 691 89
imp 692 492
imp 692 89
v n15
+ 695 498
= 496 696
imp 697 89
all 698
imp 699 89
imp 700 89
all 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 706 510
imp 706 89
imp 708 513
imp 709 89
imp 707 710
imp 711 89
imp 694 712
imp 713 89
imp 693 714
imp 715 89
imp 716 89
imp 688 717
imp 718 89
imp 719 89
all 720
imp 721 89
imp 722 440
imp 723 89
imp 724 89
imp 351 725
imp 726 89
imp 727 89
all 728
imp 729 89
imp 730 89
all 731
imp 732 89
imp 673 733
all 734
imp 735 89
imp 669 736
imp 737 89
imp 738 89
imp 387 739
imp 740 89
imp 741 89
all 742
imp 743 89
imp 744 89
all 745
imp 746 89
* 256 653
s 748
= 7 749
imp 750 89
all 751
imp 752 89
* 1 749
+ 754 5
= 405 755
imp 756 89
all 757
imp 758 89
imp 759 89
imp 753 760
imp 761 89
= 59 412
imp 763 89
all 764
imp 765 89
imp 766 492
imp 766 89
+ 487 498
= 496 769
imp 770 89
all 771
imp 772 89
imp 773 89
all 774
imp 775 89
imp 776 89
all 777
imp 778 89
imp 779 510
imp 779 89
imp 781 513
imp 782 89
imp 780 783
imp 784 89
imp 768 785
imp 786 89
imp 767 787
imp 788 89
imp 789 89
imp 762 790
imp 791 89
imp 792 89
all 793
imp 794 89
= 17 59
imp 796 89
imp 795 797
imp 798 89
imp 799 89
imp 747 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 805 89
all 806
imp 807 89
imp 652 808
all 809
all 810
all 811
all 812
all 813
* 183 142
s 815
= 7 816
imp 817 89
all 818
imp 819 89
* 1 816
+ 821 5
= 255 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 820 827
imp 828 89
= 372 5
imp 830 89
all 831
imp 832 89
= 59 17
imp 834 89
all 835
imp 836 89
imp 466 89
= 1 5
imp 838 839
imp 837 840
all 841
imp 842 89
imp 833 843
imp 844 89
= 1 371
imp 846 89
imp 847 89
imp 845 848
imp 849 89
imp 829 850
imp 280 851
all 852
all 853
= 184 127
imp 855 89
all 856
imp 857 89
imp 858 851
all 859
all 860
imp 854 861
all 862
all 863
all 864
+ 51 1
= 866 5
imp 867 89
all 868
imp 869 89
= 25 69
imp 871 89
all 872
imp 873 89
imp 870 874
all 875
all 876
= 70 5
imp 878 89
all 879
imp 880 89
imp 207 123
imp 881 882
all 883
all 884
= 48 5
imp 886 89
all 887
imp 888 89
imp 889 206
all 890
imp 837 119
imp 881 892
all 893
all 894
= 59 51
imp 896 89
all 897
imp 898 89
imp 899 466
all 900
imp 899 89
imp 845 902
all 903
= 372 17
imp 905 89
all 906
imp 907 89
= 59 127
imp 909 89
all 910
imp 911 89
= 1 17
imp 838 913
imp 912 914
all 915
imp 916 89
imp 908 917
imp 918 89
= 70 51
imp 920 89
all 921
imp 922 89
imp 923 206
imp 923 89
* 142 5
+ 495 926
* 142 1
+ 51 928
= 927 929
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 466
imp 939 89
imp 941 846
imp 942 89
imp 940 943
imp 944 89
imp 925 945
imp 946 89
imp 924 947
imp 948 89
imp 949 466
imp 919 950
all 951
all 952
= 184 142
imp 954 89
all 955
imp 956 89
* 183 255
s 958
= 7 959
imp 960 89
all 961
imp 962 89
* 1 959
+ 964 5
= 653 965
imp 966 89
all 967
imp 968 89
imp 969 89
imp 963 970
imp 971 89
imp 972 850
imp 957 973
all 974
all 975
s 261
= 388 977
imp 978 89
all 979
imp 980 89
* 1 977
+ 982 127
= 17 983
imp 984 89
all 985
imp 986 89
imp 987 89
imp 981 988
imp 989 89
= 7 255
imp 991 89
all 992
imp 993 89
imp 899 492
+ 51 498
= 496 996
imp 997 89
all 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 510
imp 1006 89
imp 1008 513
imp 1009 89
imp 1007 1010
imp 1011 89
imp 902 1012
imp 1013 89
imp 995 1014
imp 1015 89
imp 1016 89
imp 592 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 440
imp 1023 89
imp 1024 89
imp 351 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 994 1033
all 1034
imp 1035 89
imp 990 1036
imp 1037 89
imp 1038 89
imp 387 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 466
imp 976 1048
all 1049
all 1050
all 1051
all 1052
imp 870 212
all 1054
= 388 255
imp 1056 89
all 1057
imp 1058 89
* 142 127
+ 1060 17
= 1061 255
imp 1062 89
imp 1059 1063
imp 1064 89
+ 926 1
= 1066 255
imp 1067 89
imp 994 1068
imp 1069 89
= 127 5
= 17 1
imp 1072 89
imp 1071 1073
imp 1074 89
imp 1070 1075
imp 1065 1076
all 1077
all 1078
all 1079
all 1080
all 1081
all 1082
= 17 0
imp 1084 492
= 866 127
imp 1086 89
all 1087
imp 1088 89
= 7 142
imp 1090 89
all 1091
imp 1092 89
* 127 17
+ 1094 1
= 1095 142
imp 1096 89
imp 1093 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
imp 1089 1102
imp 1103 89
imp 1085 1104
imp 1105 89
imp 1084 206
+ 163 1
= 1108 142
imp 1109 89
imp 1093 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1089 1115
imp 1116 89
imp 1107 1117
imp 1118 89
imp 1119 119
imp 1106 1120
all 1121
all 1122
all 1123
all 1124
= 7 127
imp 1126 89
all 1127
imp 1128 89
+ 69 1
= 1130 127
imp 1131 89
imp 1129 1132
imp 1133 89
imp 1134 1106
all 1135
all 1136
all 1137
all 1138
= 371 0
imp 1140 492
= 866 371
imp 1142 89
all 1143
imp 1144 89
= 7 371
imp 1146 89
all 1147
imp 1148 89
* 371 17
+ 1150 1
= 1151 51
imp 1152 89
imp 1149 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1145 1158
imp 1159 89
imp 1141 1160
imp 1161 89
imp 1140 206
* 371 5
+ 1164 1
= 1165 142
imp 1166 89
imp 1149 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1145 1172
imp 1173 89
imp 1163 1174
imp 1175 89
+ 1 1
= 69 1177
imp 1178 89
all 1179
imp 1180 89
= 17 51
imp 1181 1182
imp 1181 89
= 17 371
imp 1184 1185
imp 1186 89
imp 1183 1187
imp 1188 89
imp 1189 89
imp 1176 1190
imp 1191 89
imp 1192 89
imp 1162 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 466
all 1202
all 1203
* 276 412
s 1205
= 7 1206
imp 1207 89
all 1208
imp 1209 89
* 1 1206
+ 1211 5
= 477 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
imp 1219 440
imp 1220 89
imp 1221 89
imp 351 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 577 1230
all 1231
imp 1232 89
imp 573 1233
imp 1234 89
imp 1235 89
imp 387 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
* 276 487
s 1245
= 7 1246
imp 1247 89
all 1248
imp 1249 89
* 1 1246
+ 1251 5
= 593 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1250 1257
imp 1258 89
imp 1259 440
imp 1260 89
imp 1261 89
imp 351 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 673 1270
all 1271
imp 1272 89
imp 669 1273
imp 1274 89
imp 1275 89
imp 387 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
* 253 255
s 1285
= 7 1286
imp 1287 89
all 1288
imp 1289 89
* 1 1286
+ 1291 5
= 653 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1290 1297
imp 1298 89
imp 1299 797
imp 1300 89
imp 1301 89
imp 1284 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1244 1310
all 1311
all 1312
all 1313
all 1314
* 253 405
s 1316
= 7 1317
imp 1318 89
all 1319
imp 1320 89
* 1 1317
+ 1322 5
= 412 1323
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
imp 1321 1328
imp 1329 89
= 59 477
imp 1331 89
all 1332
imp 1333 89
imp 1334 492
imp 1334 89
+ 593 498
= 496 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1347 510
imp 1347 89
imp 1349 513
imp 1350 89
imp 1348 1351
imp 1352 89
imp 1336 1353
imp 1354 89
imp 1335 1355
imp 1356 89
imp 1357 89
imp 1330 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1363 440
imp 1364 89
imp 1365 89
imp 351 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 404 1374
all 1375
imp 1376 89
imp 387 1377
imp 1378 89
imp 1379 89
imp 387 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
all 1388
all 1389
all 1390
= 866 6
imp 1392 89
all 1393
imp 1394 89
all 1395
= 294 17
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 293 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
all 1406
all 1407
imp 331 322
all 1409
all 1410
all 1411
all 1412
imp 322 89
all 1414
imp 1415 89
all 1416
all 1417
all 1418
= 498 17
imp 1420 89
all 1421
imp 1422 89
imp 1423 206
imp 1423 89
* 255 5
+ 495 1426
* 255 1
+ 142 1428
= 1427 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1439 466
imp 1439 89
imp 1441 846
imp 1442 89
imp 1440 1443
imp 1444 89
imp 1425 1445
imp 1446 89
imp 1424 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
all 1452
all 1453
= 866 17
imp 1455 89
all 1456
imp 1457 89
= 866 69
imp 1459 89
all 1460
imp 1461 89
imp 870 1462
imp 1458 1463
all 1464
all 1465
= 498 69
imp 1467 89
all 1468
imp 1469 89
imp 1423 1470
all 1471
all 1472
all 1473
imp 188 123
all 1475
all 1476
= 8 127
imp 1478 89
all 1479
imp 1480 89
imp 1481 837
imp 870 1482
all 1483
imp 136 89
imp 1484 1485
imp 1486 89
imp 1487 89
imp 870 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
all 1493
all 1494
* 5 5
* 5 1496
s 1497
= 58 1498
imp 1499 89
all 1500
imp 1501 89
imp 870 1502
all 1503
* 1094 59
* 163 70
= 1505 1506
all 1507
all 1508
all 1509
all 1510
= 866 142
imp 1512 89
all 1513
imp 1514 89
= 8 142
imp 1516 89
all 1517
imp 1518 89
= 59 255
imp 1520 89
all 1521
imp 1522 89
imp 1519 1523
imp 870 1524
all 1525
= 25 127
imp 1527 89
all 1528
imp 1529 89
* 959 5
* 276 255
s 1532
* 1533 1
s 1534
= 1531 1535
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 249 1542
imp 1530 1543
imp 1526 1544
imp 1515 1545
all 1546
all 1547
all 1548
all 1549
s 70
* 5 1551
+ 1552 1
* 17 1553
s 1554
* 422 1551
= 1555 1556
all 1557
all 1558
all 1559
imp 219 912
imp 870 1561
all 1562
* 6 142
s 1564
* 1565 1
* 338 17
s 1567
= 1566 1568
imp 1569 89
all 1570
imp 1571 89
imp 1129 1572
all 1573
imp 1574 89
all 1575
imp 1576 89
imp 1563 1577
imp 1458 1578
all 1579
all 1580
s 281
+ 1094 5
* 1582 1583
+ 17 1584
* 1 1583
+ 1586 17
* 1587 276
+ 1588 5
= 1585 1589
all 1590
all 1591
all 1592
all 1593
* 338 1
= 1595 5
imp 1596 89
all 1597
imp 1598 89
+ 255 5
= 1600 344
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 342 1605
imp 1606 89
imp 1599 1607
imp 351 1608
all 1609
all 1610
all 1611
all 1612
all 1613
= 59 142
imp 1615 89
all 1616
imp 1617 89
imp 1481 1618
imp 870 1619
all 1620
= 5 344
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 342 1626
imp 1627 89
= 184 255
imp 1629 89
all 1630
imp 1631 89
* 183 653
s 1633
= 7 1634
imp 1635 89
all 1636
imp 1637 89
* 1 1634
+ 1639 5
= 405 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1638 1645
imp 1646 89
= 127 1640
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1638 1652
imp 1653 89
imp 1647 1654
imp 1632 1655
all 1656
all 1657
imp 1658 89
imp 1628 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1481 1664
imp 1621 1665
imp 1089 1666
all 1667
all 1668
all 1669
all 1670
imp 322 1519
all 1672
all 1673
all 1674
all 1675
= 143 5
imp 1677 89
all 1678
imp 1679 89
= 127 822
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 820 1685
imp 1686 89
imp 1647 1687
imp 1632 1688
all 1689
all 1690
imp 1691 89
all 1692
imp 1693 89
imp 1680 1694
imp 1484 1695
imp 870 1696
all 1697
all 1698
all 1699
all 1700
= 184 653
imp 1702 89
all 1703
imp 1704 89
* 183 405
s 1706
= 7 1707
imp 1708 89
all 1709
imp 1710 89
* 1 1707
+ 1712 5
= 412 1713
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 1711 1718
imp 1719 89
imp 1720 322
imp 1705 1721
all 1722
all 1723
imp 1724 89
imp 990 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
all 1733
all 1734
all 1735
all 1736
* 256 5
s 1738
= 254 1739
imp 1740 89
all 1741
imp 1742 89
* 1 1739
+ 1744 142
= 17 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1743 1750
imp 1751 89
= 7 653
imp 1753 89
all 1754
imp 1755 89
* 253 487
s 1757
= 7 1758
imp 1759 89
all 1760
imp 1761 89
* 1 1758
+ 1763 5
= 593 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1762 1769
imp 1770 89
= 59 497
imp 1772 89
all 1773
imp 1774 89
imp 1775 492
imp 1775 89
v n14
+ 1778 498
= 496 1779
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 510
imp 1789 89
imp 1791 513
imp 1792 89
imp 1790 1793
imp 1794 89
imp 1777 1795
imp 1796 89
imp 1776 1797
imp 1798 89
imp 1799 89
imp 1771 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 440
imp 1806 89
imp 1807 89
imp 351 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1756 1816
all 1817
imp 1818 89
imp 1752 1819
imp 1820 89
imp 1821 89
imp 387 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
= 59 405
imp 1831 89
all 1832
imp 1833 89
imp 1834 492
imp 1834 89
+ 477 498
= 496 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 510
imp 1847 89
imp 1849 513
imp 1850 89
imp 1848 1851
imp 1852 89
imp 1836 1853
imp 1854 89
imp 1835 1855
imp 1856 89
imp 1857 89
imp 1299 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
s 1060
+ 1864 1
s 256
* 1866 5
s 1867
= 1865 1868
imp 1869 89
all 1870
imp 1871 89
* 1 1868
+ 1873 1060
= 17 1874
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
imp 1872 1879
imp 1880 89
= 7 654
imp 1882 89
all 1883
imp 1884 89
imp 1885 1816
all 1886
imp 1887 89
imp 1881 1888
imp 1889 89
imp 1890 89
imp 387 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1863 1899
imp 1830 1900
all 1901
all 1902
all 1903
all 1904
all 1905
all 1906
imp 994 638
all 1908
imp 1909 89
imp 990 1910
imp 1911 89
imp 1912 89
imp 387 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
all 1924
all 1925
all 1926
all 1927
imp 1134 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 870 1934
all 1935
all 1936
imp 492 206
imp 1458 1931
imp 1939 89
imp 1938 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
all 1945
all 1946
= 17 1177
imp 1948 89
all 1949
imp 1950 89
imp 1951 466
imp 1951 89
imp 1953 846
imp 1954 89
imp 1952 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
all 1960
= 1151 255
imp 1962 89
imp 1149 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1145 1968
imp 1969 89
imp 1141 1970
imp 1971 89
imp 1972 1193
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
all 1983
all 1984
+ 142 1426
+ 127 1428
= 1986 1987
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
+ 127 1426
+ 17 1428
= 1995 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
= 1986 1996
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2003 2010
imp 1994 2011
all 2012
all 2013
all 2014
all 2015
+ 161 1426
+ 1094 1428
= 2017 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 1994 2025
all 2026
all 2027
all 2028
all 2029
* 17 142
+ 2031 1426
* 17 127
+ 2033 1428
= 2032 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 1994 2041
all 2042
all 2043
all 2044
all 2045
* 653 5
+ 255 2047
* 653 1
+ 142 2049
= 2048 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
+ 127 2047
+ 17 2049
= 2058 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
* 255 127
+ 2067 2047
+ 161 2049
= 2068 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2066 2076
imp 2057 2077
all 2078
all 2079
all 2080
all 2081
all 2082
imp 231 89
all 2084
imp 2085 89
imp 2086 206
all 2087
imp 837 837
imp 102 2089
all 2090
imp 2091 89
imp 92 2092
imp 2093 89
imp 2094 89
imp 102 2095
imp 2096 89
all 2097
= 1 127
imp 1084 2099
+ 498 5
= 2101 142
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 1129 2106
imp 2107 89
imp 1089 2108
imp 2109 89
imp 2100 2110
imp 2111 89
imp 1134 2112
all 2113
all 2114
all 2115
all 2116
imp 492 913
+ 70 5
= 2119 127
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 249 2124
imp 2125 89
imp 1458 2126
imp 2127 89
imp 2118 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
all 2133
all 2134
imp 912 837
imp 1618 2136
all 2137
imp 2138 89
imp 837 2139
imp 2140 89
imp 2141 89
imp 912 2142
imp 2143 89
imp 1618 837
imp 912 2145
all 2146
imp 2147 89
imp 912 2148
imp 2149 89
imp 2150 89
imp 837 2151
imp 2152 89
imp 2144 2153
all 2154
all 2155
all 2156
= 498 18
imp 2158 89
all 2159
imp 2160 89
= 498 5
imp 2162 89
all 2163
imp 2164 89
imp 2161 2165
imp 1423 2166
all 2167
all 2168
all 2169
imp 2161 1423
imp 2165 2171
all 2172
all 2173
all 2174
+ 17 163
+ 0 498
= 2176 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 881
all 2185
all 2186
+ 127 926
+ 17 928
= 2188 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
+ 17 926
+ 127 928
= 2197 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2196 2205
all 2206
all 2207
all 2208
= 928 127
imp 2210 89
all 2211
imp 2212 89
imp 2196 2003
imp 2213 2214
all 2215
all 2216
all 2217
all 2218
imp 881 2184
all 2220
all 2221
imp 1523 837
imp 1618 2223
all 2224
imp 2225 89
imp 1618 2226
imp 2227 89
imp 2228 89
imp 912 2229
imp 2230 89
imp 912 2223
all 2232
imp 2233 89
imp 1618 2234
imp 2235 89
imp 2236 89
imp 837 2237
imp 2238 89
imp 2231 2239
imp 1994 2240
all 2241
all 2242
all 2243
all 2244
imp 2112 1134
imp 1106 2246
imp 1089 2247
all 2248
all 2249
all 2250
all 2251
imp 2112 1131
imp 1106 2253
all 2254
all 2255
all 2256
all 2257
+ 142 498
= 2176 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2130 2266
all 2267
all 2268
all 2269
= 127 0
= 5 17
imp 2271 2272
+ 928 17
= 2274 127
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 957 2279
imp 2280 89
imp 1515 2281
imp 2282 89
imp 2273 2283
imp 2284 89
imp 1523 2145
all 2286
imp 2287 89
imp 912 2288
imp 2289 89
imp 2290 89
imp 1618 2291
imp 2292 89
imp 2239 2293
imp 2285 2294
all 2295
all 2296
all 2297
all 2298
imp 2144 89
all 2300
imp 2301 89
imp 1530 2302
all 2303
all 2304
all 2305
all 2302
all 2307
imp 881 2165
imp 1423 2309
all 2310
all 2311
all 2312
* 1094 1
= 2314 163
imp 2315 89
all 2316
imp 2317 89
imp 881 2318
all 2319
all 2320
all 2321
imp 1084 89
imp 2318 881
imp 2323 2324
all 2325
all 2326
all 2327
= 498 255
imp 2329 89
all 2330
imp 2331 89
= 498 142
imp 2333 89
all 2334
imp 2335 89
= 59 653
imp 2337 89
all 2338
imp 2339 89
imp 1523 1618
imp 2340 2341
all 2342
imp 2343 89
imp 2336 2344
imp 2345 89
imp 2346 89
imp 2332 2347
imp 2348 89
* 17 255
= 59 2350
imp 2351 89
all 2352
imp 2353 89
= 59 2031
imp 2355 89
all 2356
imp 2357 89
= 59 2033
imp 2359 89
all 2360
imp 2361 89
imp 2358 2362
imp 2354 2363
imp 2349 2364
all 2365
all 2366
all 2367
all 2368
all 2369
imp 119 881
all 2371
all 2372
imp 837 466
imp 912 2374
all 2375
= 55 17
imp 2377 89
all 2378
imp 2379 89
imp 837 899
imp 912 2381
all 2382
imp 2383 89
imp 97 2384
imp 2385 89
imp 2386 89
imp 2380 2387
imp 2388 89
imp 2376 2389
all 2390
all 2391
imp 912 466
imp 837 2393
all 2394
= 59 1094
imp 2396 89
all 2397
imp 2398 89
imp 2399 912
imp 912 2399
imp 2401 89
imp 2400 2402
imp 2403 89
imp 2395 2404
all 2405
all 2406
all 2407
imp 1618 466
imp 837 2409
all 2410
imp 2399 837
imp 837 2399
imp 2413 89
imp 2412 2414
imp 2415 89
imp 2411 2416
all 2417
all 2418
all 2419
= 372 127
imp 2421 89
all 2422
imp 2423 89
imp 838 2099
imp 1618 2425
all 2426
imp 2427 89
imp 2424 2428
imp 2429 89
imp 2165 89
imp 1470 89
imp 2431 2432
imp 1425 2433
imp 2430 2434
all 2435
all 2436
all 2437
imp 845 833
all 2439
= 184 0
imp 2441 89
all 2442
imp 2443 89
* 5 255
s 2445
+ 2446 1
s 183
* 2448 127
s 2449
= 2447 2450
imp 2451 89
all 2452
imp 2453 89
* 1 2450
+ 2455 2445
= 142 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2454 2461
imp 2462 89
imp 322 2463
imp 2444 2464
all 2465
all 2466
imp 387 89
imp 2467 2468
imp 2469 89
imp 2470 89
imp 387 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
all 2479
* 183 412
s 2481
= 7 2482
imp 2483 89
all 2484
imp 2485 89
* 1 2482
+ 2487 5
= 477 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 2486 2493
imp 2494 89
imp 2495 1647
imp 1632 2496
all 2497
all 2498
imp 829 1647
imp 858 2500
imp 2499 2501
all 2502
all 2503
all 2504
all 2505
all 2506
all 2507
all 2508
* 5 405
s 2510
+ 2511 1
= 2512 2450
imp 2513 89
all 2514
imp 2515 89
+ 2455 2510
= 142 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 2516 2522
imp 2523 89
imp 322 2524
imp 1705 2525
all 2526
all 2527
imp 990 89
imp 2528 2529
imp 2530 89
imp 2531 89
imp 387 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
= 184 654
imp 2541 89
all 2542
imp 2543 89
imp 2544 2525
all 2545
all 2546
* 127 255
s 2548
+ 2549 1
= 2550 560
imp 2551 89
all 2552
imp 2553 89
+ 565 2548
= 17 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2554 2560
imp 2561 89
imp 2562 89
imp 2547 2563
imp 2564 89
imp 2565 89
imp 387 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2540 2574
all 2575
all 2576
all 2577
imp 2540 89
all 2579
imp 2580 89
all 2581
all 2582
* 5 653
s 2584
+ 2585 1
= 2586 2450
imp 2587 89
all 2588
imp 2589 89
+ 2455 2584
= 142 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2590 2596
imp 2597 89
imp 322 2598
imp 2444 2599
all 2600
all 2601
imp 400 89
imp 2602 2603
imp 2604 89
imp 2605 89
imp 387 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 466
all 2615
all 2616
imp 573 89
imp 2547 2618
imp 2619 89
imp 2620 89
imp 387 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
= 184 405
imp 2630 89
all 2631
imp 2632 89
* 5 412
s 2634
+ 2635 1
= 2636 2450
imp 2637 89
all 2638
imp 2639 89
+ 2455 2634
= 142 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2640 2646
imp 2647 89
imp 322 2648
imp 2633 2649
all 2650
all 2651
= 388 1739
imp 2653 89
all 2654
imp 2655 89
+ 1744 127
= 17 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2656 2662
imp 2663 89
imp 2664 89
imp 2652 2665
imp 2666 89
imp 2667 89
imp 387 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
* 1 127
= 5 2677
imp 2678 89
imp 2676 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2629 2684
all 2685
all 2686
all 2687
* 5 477
s 2689
+ 2690 1
= 2691 2450
imp 2692 89
all 2693
imp 2694 89
+ 2455 2689
= 142 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2695 2701
imp 2702 89
imp 322 2703
imp 2633 2704
all 2705
all 2706
imp 1752 89
imp 2707 2708
imp 2709 89
imp 2710 89
imp 387 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
* 477 412
* 5 2720
s 2721
+ 2722 1
= 2723 2450
imp 2724 89
all 2725
imp 2726 89
+ 2455 2721
= 142 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2727 2733
imp 2734 89
imp 322 2735
imp 2633 2736
all 2737
all 2738
= 1865 1739
imp 2740 89
all 2741
imp 2742 89
+ 1744 1060
= 17 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2743 2749
imp 2750 89
imp 2751 89
imp 2739 2752
imp 2753 89
imp 2754 89
imp 387 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2676 2763
imp 2719 2764
all 2765
all 2766
all 2767
all 2768
all 2769
imp 870 1003
imp 209 2771
all 2772
all 2773
imp 845 838
all 2775
+ 17 142
+ 2777 1426
+ 17 127
+ 2779 1428
= 2778 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 1994
all 2788
all 2789
all 2790
all 2791
imp 1994 2787
all 2793
all 2794
all 2795
all 2796
+ 127 17
+ 2798 928
= 2188 2799
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 2165
imp 2165 2806
imp 2808 89
imp 2807 2809
imp 2810 89
all 2811
all 2812
all 2813
+ 2779 1
= 2815 5
imp 2816 89
all 2817
imp 2818 89
imp 201 2819
imp 2196 2820
all 2821
all 2822
all 2823
+ 5 127
= 184 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 123
imp 2196 2830
all 2831
all 2832
all 2833
imp 1129 119
imp 858 2835
imp 2196 2836
all 2837
all 2838
all 2839
+ 255 926
+ 0 928
= 2841 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
= 1151 127
imp 2851 89
imp 1149 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 1145 2857
imp 2858 89
imp 1141 2859
imp 2860 89
imp 1705 2649
all 2862
all 2863
imp 2864 2529
imp 2865 89
imp 2866 89
imp 387 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
+ 653 1428
= 1427 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
= 2197 929
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2886 2893
imp 2893 2886
imp 2895 89
imp 2894 2896
imp 2897 89
imp 2875 2898
imp 2861 2899
imp 2850 2900
imp 2430 2901
all 2902
all 2903
all 2904
all 2905
= 372 142
imp 2907 89
all 2908
imp 2909 89
= 1 142
imp 838 2911
imp 1523 2912
all 2913
imp 2914 89
imp 2910 2915
imp 2916 89
+ 653 1426
+ 0 1428
= 2918 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
+ 51 17
= 2928 127
imp 1515 2929
= 143 51
imp 2931 89
all 2932
imp 2933 89
imp 2934 1084
imp 2935 89
imp 2930 2936
imp 2937 89
= 1151 142
imp 2939 89
imp 1149 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 1145 2945
imp 2946 89
imp 1141 2947
imp 2948 89
imp 1705 2704
all 2950
all 2951
imp 2952 2529
imp 2953 89
imp 2954 89
imp 387 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
+ 17 1426
= 2964 1429
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
+ 51 1428
= 2964 2973
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2972 2980
imp 2963 2981
imp 2949 2982
imp 2938 2983
imp 2927 2984
imp 2917 2985
all 2986
all 2987
all 2988
all 2989
all 2990
imp 2991 89
imp 2906 2992
imp 2993 89
imp 2994 89
imp 1737 2995
imp 2996 89
= 372 405
imp 2998 89
all 2999
imp 3000 89
= 1 405
imp 838 3002
imp 766 3003
all 3004
imp 3005 89
imp 3001 3006
imp 3007 89
= 653 371
imp 3009 89
* 405 1
= 3011 653
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
= 3011 255
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
imp 1140 2271
* 371 142
+ 3023 1
= 3024 405
imp 3025 89
imp 1149 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 1145 3031
imp 3032 89
imp 3022 3033
imp 3034 89
= 653 183
= 184 412
imp 3037 89
all 3038
imp 3039 89
* 5 487
s 3041
+ 3042 1
= 3043 2450
imp 3044 89
all 3045
imp 3046 89
+ 2455 3041
= 142 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3047 3053
imp 3054 89
imp 322 3055
imp 3040 3056
all 3057
all 3058
imp 669 89
imp 3059 3060
imp 3061 89
imp 3062 89
imp 387 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3040 2704
all 3072
all 3073
= 388 656
imp 3075 89
all 3076
imp 3077 89
+ 661 127
= 17 3079
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
imp 3078 3084
imp 3085 89
imp 3086 89
imp 3074 3087
imp 3088 89
imp 3089 89
imp 387 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
* 477 5
+ 495 3099
* 412 405
* 477 1
+ 3101 3102
= 3100 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
+ 412 3102
= 3100 3114
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
+ 405 3102
= 3100 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3124 3135
imp 3135 3124
imp 3137 89
imp 3136 3138
imp 3139 89
imp 3113 3140
imp 3140 3113
imp 3142 89
imp 3141 3143
imp 3144 89
imp 3098 3145
imp 3071 3146
imp 3036 3147
imp 3035 3148
imp 3021 3149
imp 3016 3150
imp 3010 3151
imp 3008 3152
imp 2997 3153
all 3154
all 3155
all 3156
all 3157
all 3158
all 3159
all 3160
imp 1185 89
+ 1060 1428
= 1427 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
= 1427 1987
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 1439 3183
imp 3183 1439
imp 3185 89
imp 3184 3186
imp 3187 89
imp 3173 3188
imp 3188 3173
imp 3190 89
imp 3189 3191
imp 3192 89
imp 2431 3193
imp 1425 3194
imp 3162 3195
imp 2430 3196
imp 2997 3197
all 3198
all 3199
all 3200
imp 1425 2165
imp 1470 3202
imp 3202 1470
imp 3204 89
imp 3203 3205
imp 3206 89
imp 2430 3207
all 3208
all 3209
all 3210
= 372 653
imp 3212 89
all 3213
imp 3214 89
= 1 653
imp 838 3216
imp 1834 3217
all 3218
imp 3219 89
imp 3215 3220
imp 3221 89
= 255 371
imp 3223 89
= 2049 255
imp 3225 89
all 3226
imp 3227 89
imp 3228 1084
imp 3228 89
* 412 5
+ 495 3231
* 412 1
+ 405 3233
= 3232 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 1182
imp 3244 89
imp 3246 1185
imp 3247 89
imp 3245 3248
imp 3249 89
imp 3230 3250
imp 3251 89
imp 3229 3252
imp 3253 89
= 2049 142
imp 3255 89
all 3256
imp 3257 89
imp 3258 492
imp 3258 89
+ 653 3233
= 3232 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 510
imp 3271 89
imp 3273 513
imp 3274 89
imp 3272 3275
imp 3276 89
imp 3260 3277
imp 3278 89
imp 3259 3279
imp 3280 89
* 255 142
= 2049 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 206
imp 3286 89
* 405 653
+ 3289 3233
= 3232 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 466
imp 3300 89
imp 3302 846
imp 3303 89
imp 3301 3304
imp 3305 89
imp 3288 3306
imp 3307 89
imp 3287 3308
imp 3309 89
s 371
* 3311 5
+ 17 3312
* 3311 1
+ 1060 3314
= 3313 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3310 3322
imp 3281 3323
imp 3254 3324
imp 3224 3325
imp 3222 3326
imp 2997 3327
all 3328
all 3329
all 3330
all 3331
all 3332
all 3333
imp 1720 850
imp 1705 3335
all 3336
all 3337
+ 256 1
= 3339 656
imp 3340 89
all 3341
imp 3342 89
+ 661 255
= 17 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 3343 3349
imp 3350 89
= 59 1778
imp 3352 89
all 3353
imp 3354 89
imp 3355 492
imp 3355 89
v n16
+ 3358 498
= 496 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 510
imp 3369 89
imp 3371 513
imp 3372 89
imp 3370 3373
imp 3374 89
imp 3357 3375
imp 3376 89
imp 3356 3377
imp 3378 89
imp 3379 89
imp 688 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 440
imp 3386 89
imp 3387 89
imp 351 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 673 3396
all 3397
imp 3398 89
imp 3351 3399
imp 3400 89
imp 3401 89
imp 387 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
* 1778 600
= 59 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 492
imp 3415 89
* 3358 695
+ 3418 498
= 496 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 510
imp 3429 89
imp 3431 513
imp 3432 89
imp 3430 3433
imp 3434 89
imp 3417 3435
imp 3436 89
imp 3416 3437
imp 3438 89
imp 3439 89
imp 688 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 440
imp 3446 89
imp 3447 89
imp 351 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 673 3456
all 3457
imp 3458 89
imp 3086 3459
imp 3460 89
imp 3461 89
imp 387 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 3322
imp 747 3471
imp 3410 3472
imp 3338 3473
all 3474
all 3475
all 3476
all 3477
imp 2997 3478
all 3479
all 3480
all 3481
all 3482
= 5 1177
imp 3484 89
all 3485
imp 3486 89
* 371 1
= 3488 5
imp 3489 89
all 3490
imp 3491 89
imp 3487 3492
imp 3492 3487
imp 3494 89
imp 3493 3495
imp 3496 89
all 3497
imp 1140 839
+ 3488 5
= 3500 17
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
imp 1149 3505
imp 3506 89
imp 1145 3507
imp 3508 89
imp 3499 3509
imp 3510 89
imp 207 466
imp 3511 3512
all 3513
all 3514
+ 17 498
= 2176 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
all 3523
all 3524
* 0 5
+ 127 3526
+ 17 48
= 3527 3528
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 119
imp 119 3535
imp 3537 89
imp 3536 3538
imp 3539 89
all 3540
all 3541
= 142 0
= 5 127
imp 3543 3544
= 866 255
imp 3546 89
all 3547
imp 3548 89
+ 1428 17
= 3550 142
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 1632 3555
imp 3556 89
imp 3549 3557
imp 3558 89
imp 3545 3559
imp 3560 89
imp 3543 913
+ 1428 5
= 3563 127
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 994 3568
imp 3569 89
imp 3549 3570
imp 3571 89
imp 3562 3572
imp 3573 89
imp 2057 119
imp 119 2057
imp 3576 89
imp 3575 3577
imp 3578 89
imp 3574 3579
imp 3561 3580
all 3581
all 3582
all 3583
all 3584
all 3585
imp 1084 3544
+ 498 17
= 3588 142
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 858 3593
imp 3594 89
imp 1089 3595
imp 3596 89
imp 3587 3597
imp 3598 89
imp 2112 119
imp 3599 3600
all 3601
all 3602
all 3603
all 3604
= 2119 0
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 249 3610
imp 3611 89
imp 1458 3612
imp 3613 89
imp 1938 3614
imp 3615 89
imp 3616 206
all 3617
all 3618
= 70 127
imp 3620 89
all 3621
imp 3622 89
imp 206 3623
imp 3623 206
imp 3625 89
imp 3624 3626
imp 3627 89
imp 2130 3628
all 3629
all 3630
all 3631
+ 142 69
+ 127 70
= 3633 3634
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 492 2099
= 2119 142
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 249 3647
imp 3648 89
imp 1458 3649
imp 3650 89
imp 3642 3651
imp 3652 89
imp 3653 913
all 3654
imp 201 3655
imp 3641 3656
all 3657
all 3658
all 3659
imp 3511 206
all 3661
imp 3487 3662
imp 3662 3487
imp 3664 89
imp 3663 3665
imp 3666 89
all 3667
imp 3487 89
imp 3511 466
all 3670
imp 3669 3671
imp 3671 3669
imp 3673 89
imp 3672 3674
imp 3675 89
all 3676
+ 127 1164
+ 17 3488
= 3678 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 1951 3487
imp 3487 1951
imp 3688 89
imp 3687 3689
imp 3690 89
imp 3686 3691
imp 3691 3686
imp 3693 89
imp 3692 3694
imp 3695 89
all 3696
all 3697
imp 1140 913
= 3500 127
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
imp 1149 3704
imp 3705 89
imp 1145 3706
imp 3707 89
imp 3699 3708
imp 3709 89
imp 3710 466
all 3711
imp 1140 1084
* 371 127
+ 3714 1
= 3715 3282
imp 3716 89
imp 1149 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 1145 3722
imp 3723 89
imp 3713 3724
imp 3725 89
= 1165 255
imp 3727 89
imp 1149 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 1145 3733
imp 3734 89
imp 1163 3735
imp 3736 89
= 17 1066
imp 3737 3738
imp 2949 3739
imp 3726 3740
all 3741
all 3742
all 3743
imp 3671 3744
imp 3712 3745
all 3746
all 3747
+ 148 1426
+ 2798 1428
= 3749 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 1994 3757
all 3758
all 3759
all 3760
all 3761
+ 255 127
+ 3763 2047
+ 148 2049
= 3764 3765
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 2066 3772
imp 2057 3773
all 3774
all 3775
all 3776
all 3777
all 3778
imp 3757 1994
all 3780
all 3781
all 3782
all 3783
= 18 1177
imp 3785 89
all 3786
imp 3787 89
imp 3788 3691
imp 3691 3788
imp 3790 89
imp 3789 3791
imp 3792 89
all 3793
all 3794
imp 1140 3216
= 3500 405
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 1149 3801
imp 3802 89
imp 1145 3803
imp 3804 89
imp 3796 3805
imp 3806 89
imp 3807 466
all 3808
= 1 255
imp 1140 3810
= 3500 653
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 1149 3816
imp 3817 89
imp 1145 3818
imp 3819 89
imp 3811 3820
imp 3821 89
imp 3822 466
all 3823
= 1151 412
imp 3825 89
imp 1149 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 1145 3831
imp 3832 89
imp 1141 3833
imp 3834 89
= 1165 653
imp 3836 89
imp 1149 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 1145 3842
imp 3843 89
imp 1163 3844
imp 3845 89
= 142 51
imp 1181 3847
= 142 371
imp 1184 3849
imp 3850 89
imp 3848 3851
imp 3852 89
imp 3853 89
imp 3846 3854
imp 3855 89
imp 3856 89
imp 3835 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
= 1151 405
imp 3866 89
imp 1149 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 1145 3872
imp 3873 89
imp 1141 3874
imp 3875 89
= 127 51
imp 1181 3877
= 127 371
imp 1184 3879
imp 3880 89
imp 3878 3881
imp 3882 89
imp 3883 89
imp 3846 3884
imp 3885 89
imp 3886 89
imp 3876 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
= 1151 3101
imp 3896 89
imp 1149 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 1145 3902
imp 3903 89
imp 1141 3904
imp 3905 89
imp 3846 1190
imp 3907 89
imp 3908 89
imp 3906 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 3322
imp 3895 3918
imp 3865 3919
imp 3824 3920
imp 3809 3921
all 3922
all 3923
all 3924
all 3925
all 3926
all 3927
= 1 69
imp 1140 3929
= 3500 1094
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 1149 3935
imp 3936 89
imp 1145 3937
imp 3938 89
imp 3930 3939
imp 3940 89
imp 3941 466
all 3942
imp 3671 3943
imp 3712 3944
all 3945
all 3946
+ 1164 51
= 3488 3948
imp 3949 89
all 3950
all 3951
imp 3951 89
imp 3953 89
all 3954
= 3948 1177
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
+ 3488 51
= 5 3962
imp 3963 89
all 3964
imp 3965 89
imp 3669 3966
imp 3966 3669
imp 3968 89
imp 3967 3969
imp 3970 89
all 3971
imp 3492 89
imp 3966 3973
all 3974
imp 513 89
imp 881 3976
imp 3966 3977
all 3978
all 3979
* 0 0
+ 3981 1
= 3982 0
imp 3983 89
all 3984
imp 3985 89
* 51 51
= 866 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 3986 3992
imp 3993 89
imp 201 89
imp 3995 219
all 3996
all 3997
s 1496
+ 3999 1
* 6 6
= 4000 4001
imp 4002 89
all 4003
imp 4004 89
all 4005
+ 1496 1
= 4007 1496
imp 4008 89
all 4009
imp 4010 89
imp 4005 89
imp 4011 4012
imp 4013 89
all 4014
= 4007 17
imp 4016 89
all 4017
imp 4018 89
= 184 4001
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 4019 4024
imp 4025 89
= 4007 276
imp 4027 89
all 4028
imp 4029 89
+ 424 1
= 4031 4001
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 4030 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4026 4041
all 4042
all 4043
imp 4026 89
all 4045
imp 4046 89
all 4047
imp 510 89
imp 845 89
imp 202 4050
imp 4049 4051
imp 881 4052
all 4053
all 4054
imp 201 4050
imp 908 4056
imp 881 4057
all 4058
all 4059
= 254 127
imp 4061 89
all 4062
imp 4063 89
s 161
+ 4065 1
= 4066 163
imp 4067 89
all 4068
imp 4069 89
imp 123 4070
imp 1458 4071
imp 4064 4072
all 4073
all 4074
all 4075
all 4076
= 7 1496
imp 4078 89
all 4079
imp 4080 89
imp 833 4081
all 4082
imp 4026 249
imp 908 4084
all 4085
all 4086
all 4084
imp 833 4088
all 4089
imp 839 89
imp 4091 89
imp 838 4092
imp 4093 89
imp 4094 89
imp 837 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4050 4100
imp 833 4101
all 4102
imp 492 89
imp 207 4104
imp 881 4105
all 4106
all 4107
imp 249 89
imp 833 4109
imp 4110 89
imp 4111 89
imp 837 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4050 4117
imp 833 4118
all 4119
+ 495 1
= 4121 127
imp 4122 89
all 4123
imp 4124 89
= 4007 127
imp 4126 89
all 4127
imp 4128 89
= 388 4001
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 4129 4134
imp 4135 89
imp 4136 123
imp 4125 4137
all 4138
all 4139
all 4140
all 4137
imp 837 89
imp 4142 4143
imp 833 4144
all 4145
imp 4146 89
imp 833 4147
imp 4148 89
imp 845 4149
imp 4149 845
imp 4151 89
imp 4150 4152
imp 4153 89
all 4154
imp 912 89
imp 219 4156
imp 833 4157
all 4158
imp 4159 919
imp 4023 4160
imp 908 4161
all 4162
all 4163
= 372 371
imp 4165 89
all 4166
imp 4167 89
= 59 371
imp 4169 89
all 4170
imp 4171 89
imp 838 846
imp 4172 4173
all 4174
imp 4175 89
imp 4168 4176
imp 4177 89
imp 3671 847
imp 847 3671
imp 4180 89
imp 4179 4181
imp 4182 89
imp 845 4183
all 4184
imp 994 1230
all 4186
imp 4187 89
imp 990 4188
imp 4189 89
imp 4190 89
imp 387 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 3671
imp 976 4200
all 4201
all 4202
all 4203
all 4204
imp 2495 850
imp 2633 4206
all 4207
all 4208
+ 654 1
s 405
* 4211 5
s 4212
= 4210 4213
imp 4214 89
all 4215
imp 4216 89
* 1 4213
+ 4218 653
= 17 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4217 4224
imp 4225 89
= 7 412
imp 4227 89
all 4228
imp 4229 89
* 276 593
s 4231
= 7 4232
imp 4233 89
all 4234
imp 4235 89
* 1 4232
+ 4237 5
= 497 4238
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
imp 4236 4243
imp 4244 89
imp 4245 440
imp 4246 89
imp 4247 89
imp 351 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4230 4256
all 4257
imp 4258 89
imp 4226 4259
imp 4260 89
imp 4261 89
imp 387 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
= 3339 4213
imp 4271 89
all 4272
imp 4273 89
+ 4218 255
= 17 4275
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 4274 4280
imp 4281 89
* 253 497
s 4283
= 7 4284
imp 4285 89
all 4286
imp 4287 89
* 1 4284
+ 4289 5
= 600 4290
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
imp 4288 4295
imp 4296 89
imp 4297 3380
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 440
imp 4303 89
imp 4304 89
imp 351 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4230 4313
all 4314
imp 4315 89
imp 4282 4316
imp 4317 89
imp 4318 89
imp 387 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
= 3233 142
imp 4328 89
all 4329
imp 4330 89
imp 4331 492
imp 4331 89
* 487 5
+ 495 4334
* 487 1
+ 653 4336
= 4335 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 510
imp 4347 89
imp 4349 513
imp 4350 89
imp 4348 4351
imp 4352 89
imp 4333 4353
imp 4354 89
imp 4332 4355
imp 4356 89
= 1151 487
imp 4358 89
imp 1149 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 1145 4364
imp 4365 89
imp 1141 4366
imp 4367 89
imp 4368 3909
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
+ 142 3312
+ 2033 3314
= 4377 4378
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4376 4385
imp 4357 4386
imp 4327 4387
imp 4270 4388
imp 4209 4389
all 4390
all 4391
all 4392
all 4393
all 4394
imp 3162 4395
imp 2430 4396
all 4397
all 4398
all 4399
s 412
+ 4401 1
* 276 5
s 4403
= 4402 4404
imp 4405 89
all 4406
imp 4407 89
* 1 4404
+ 4409 412
= 17 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4408 4415
imp 4416 89
imp 1093 451
all 4418
imp 4419 89
imp 4417 4420
imp 4421 89
imp 4422 89
imp 387 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
* 183 593
s 4432
= 7 4433
imp 4434 89
all 4435
imp 4436 89
* 1 4433
+ 4438 5
= 497 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 4437 4444
imp 4445 89
imp 4446 850
imp 2633 4447
all 4448
all 4449
* 276 1778
s 4451
= 7 4452
imp 4453 89
all 4454
imp 4455 89
* 1 4452
+ 4457 5
= 695 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4456 4463
imp 4464 89
imp 4465 440
imp 4466 89
imp 4467 89
imp 351 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4230 4476
all 4477
imp 4478 89
imp 4226 4479
imp 4480 89
imp 4481 89
imp 387 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
* 4401 5
s 4491
= 3339 4492
imp 4493 89
all 4494
imp 4495 89
* 1 4492
+ 4497 255
= 17 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4496 4503
imp 4504 89
= 7 477
imp 4506 89
all 4507
imp 4508 89
* 253 600
s 4510
= 7 4511
imp 4512 89
all 4513
imp 4514 89
* 1 4511
+ 4516 5
= 1778 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 4515 4522
imp 4523 89
imp 4524 522
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 440
imp 4530 89
imp 4531 89
imp 351 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4509 4540
all 4541
imp 4542 89
imp 4505 4543
imp 4544 89
imp 4545 89
imp 387 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
= 254 4213
imp 4555 89
all 4556
imp 4557 89
+ 4218 142
= 17 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4558 4564
imp 4565 89
* 253 695
s 4567
= 7 4568
imp 4569 89
all 4570
imp 4571 89
* 1 4568
+ 4573 5
= 3358 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4572 4579
imp 4580 89
v n17
= 59 4582
imp 4583 89
all 4584
imp 4585 89
imp 4586 492
imp 4586 89
v n19
+ 4589 498
= 496 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 510
imp 4600 89
imp 4602 513
imp 4603 89
imp 4601 4604
imp 4605 89
imp 4588 4606
imp 4607 89
imp 4587 4608
imp 4609 89
imp 4610 89
imp 4581 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 440
imp 4617 89
imp 4618 89
imp 351 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4230 4627
all 4628
imp 4629 89
imp 4566 4630
imp 4631 89
imp 4632 89
imp 387 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
= 1151 653
imp 4642 89
imp 1149 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 1145 4648
imp 4649 89
imp 1141 4650
imp 4651 89
= 1165 600
imp 4653 89
imp 1149 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 1145 4659
imp 4660 89
imp 1163 4661
imp 4662 89
imp 4663 1190
imp 4664 89
imp 4665 89
imp 4652 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 4385
imp 4641 4675
imp 4554 4676
imp 4490 4677
imp 4450 4678
all 4679
all 4680
all 4681
all 4682
all 4683
imp 4431 4684
imp 861 4685
imp 4400 4686
imp 2997 4687
all 4688
all 4689
all 4690
all 4691
all 4692
all 4693
imp 858 973
all 4695
all 4696
s 477
+ 4698 1
= 4699 4404
imp 4700 89
all 4701
imp 4702 89
+ 4409 477
= 17 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
imp 4703 4709
imp 4710 89
imp 1093 1230
all 4712
imp 4713 89
imp 4711 4714
imp 4715 89
imp 4716 89
imp 387 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
* 183 497
s 4726
= 7 4727
imp 4728 89
all 4729
imp 4730 89
* 1 4727
+ 4732 5
= 600 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4731 4738
imp 4739 89
imp 4740 850
imp 2633 4741
all 4742
all 4743
* 276 695
s 4745
= 7 4746
imp 4747 89
all 4748
imp 4749 89
* 1 4746
+ 4751 5
= 3358 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 4750 4757
imp 4758 89
imp 4759 440
imp 4760 89
imp 4761 89
imp 351 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4230 4770
all 4771
imp 4772 89
imp 4226 4773
imp 4774 89
imp 4775 89
imp 387 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
* 253 1778
s 4785
= 7 4786
imp 4787 89
all 4788
imp 4789 89
* 1 4786
+ 4791 5
= 695 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4790 4797
imp 4798 89
imp 4799 522
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 440
imp 4805 89
imp 4806 89
imp 351 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4509 4815
all 4816
imp 4817 89
imp 4505 4818
imp 4819 89
imp 4820 89
imp 387 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
* 253 3358
s 4830
= 7 4831
imp 4832 89
all 4833
imp 4834 89
* 1 4831
+ 4836 5
= 4582 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 4835 4842
imp 4843 89
v n18
= 59 4845
imp 4846 89
all 4847
imp 4848 89
imp 4849 492
imp 4849 89
v n20
+ 4852 498
= 496 4853
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 510
imp 4863 89
imp 4865 513
imp 4866 89
imp 4864 4867
imp 4868 89
imp 4851 4869
imp 4870 89
imp 4850 4871
imp 4872 89
imp 4873 89
imp 4844 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 440
imp 4880 89
imp 4881 89
imp 351 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4230 4890
all 4891
imp 4892 89
imp 4566 4893
imp 4894 89
imp 4895 89
imp 387 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
= 1165 1778
imp 4905 89
imp 1149 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 1145 4911
imp 4912 89
imp 1163 4913
imp 4914 89
imp 4915 1190
imp 4916 89
imp 4917 89
imp 4652 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 4385
imp 4904 4927
imp 4829 4928
imp 4784 4929
imp 4744 4930
all 4931
all 4932
all 4933
all 4934
all 4935
imp 4725 4936
imp 4697 4937
imp 4400 4938
imp 2997 4939
= 405 822
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 820 4945
imp 4946 89
imp 4947 850
imp 858 4948
all 4949
all 4950
s 487
+ 4952 1
= 4953 4404
imp 4954 89
all 4955
imp 4956 89
+ 4409 487
= 17 4958
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
imp 4957 4963
imp 4964 89
= 487 414
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 411 4970
imp 4971 89
imp 4972 440
imp 4973 89
imp 4974 89
imp 351 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 1093 4983
all 4984
imp 4985 89
imp 4965 4986
imp 4987 89
imp 4988 89
imp 387 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
* 183 600
s 4998
= 7 4999
imp 5000 89
all 5001
imp 5002 89
* 1 4999
+ 5004 5
= 1778 5005
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 5003 5010
imp 5011 89
imp 5012 850
imp 2633 5013
all 5014
all 5015
* 276 3358
s 5017
= 7 5018
imp 5019 89
all 5020
imp 5021 89
* 1 5018
+ 5023 5
= 4582 5024
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5022 5029
imp 5030 89
imp 5031 440
imp 5032 89
imp 5033 89
imp 351 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 4230 5042
all 5043
imp 5044 89
imp 4226 5045
imp 5046 89
imp 5047 89
imp 387 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
= 3358 4517
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 4515 5061
imp 5062 89
imp 5063 522
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 440
imp 5069 89
imp 5070 89
imp 351 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 4509 5079
all 5080
imp 5081 89
imp 4505 5082
imp 5083 89
imp 5084 89
imp 387 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
* 253 4582
s 5094
= 7 5095
imp 5096 89
all 5097
imp 5098 89
* 1 5095
+ 5100 5
= 4845 5101
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
imp 5099 5106
imp 5107 89
= 59 4589
imp 5109 89
all 5110
imp 5111 89
imp 5112 492
imp 5112 89
v n21
+ 5115 498
= 496 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5126 510
imp 5126 89
imp 5128 513
imp 5129 89
imp 5127 5130
imp 5131 89
imp 5114 5132
imp 5133 89
imp 5113 5134
imp 5135 89
imp 5136 89
imp 5108 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 440
imp 5143 89
imp 5144 89
imp 351 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 4230 5153
all 5154
imp 5155 89
imp 4566 5156
imp 5157 89
imp 5158 89
imp 387 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
= 1165 695
imp 5168 89
imp 1149 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 1145 5174
imp 5175 89
imp 1163 5176
imp 5177 89
imp 5178 1190
imp 5179 89
imp 5180 89
imp 4652 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 4385
imp 5167 5190
imp 5093 5191
imp 5056 5192
imp 5016 5193
all 5194
all 5195
all 5196
all 5197
all 5198
imp 4997 5199
imp 4951 5200
imp 4400 5201
imp 2997 5202
all 5203
s 593
+ 5205 1
= 5206 4404
imp 5207 89
all 5208
imp 5209 89
+ 4409 593
= 17 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 5210 5216
imp 5217 89
imp 5218 4420
imp 5219 89
imp 5220 89
imp 387 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
* 183 1778
s 5230
= 7 5231
imp 5232 89
all 5233
imp 5234 89
* 1 5231
+ 5236 5
= 695 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5235 5242
imp 5243 89
imp 5244 850
imp 2633 5245
all 5246
all 5247
* 276 4582
s 5249
= 7 5250
imp 5251 89
all 5252
imp 5253 89
* 1 5250
+ 5255 5
= 4845 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5254 5261
imp 5262 89
imp 5263 440
imp 5264 89
imp 5265 89
imp 351 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 4230 5274
all 5275
imp 5276 89
imp 4226 5277
imp 5278 89
imp 5279 89
imp 387 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
* 253 4845
s 5289
= 7 5290
imp 5291 89
all 5292
imp 5293 89
* 1 5290
+ 5295 5
= 4589 5296
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 5294 5301
imp 5302 89
= 59 4852
imp 5304 89
all 5305
imp 5306 89
imp 5307 492
imp 5307 89
v n22
+ 5310 498
= 496 5311
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 510
imp 5321 89
imp 5323 513
imp 5324 89
imp 5322 5325
imp 5326 89
imp 5309 5327
imp 5328 89
imp 5308 5329
imp 5330 89
imp 5331 89
imp 5303 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5337 440
imp 5338 89
imp 5339 89
imp 351 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 4230 5348
all 5349
imp 5350 89
imp 4566 5351
imp 5352 89
imp 5353 89
imp 387 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
= 1165 3358
imp 5363 89
imp 1149 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 1145 5369
imp 5370 89
imp 1163 5371
imp 5372 89
imp 5373 1190
imp 5374 89
imp 5375 89
imp 4652 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 4385
imp 5362 5385
imp 4554 5386
imp 5288 5387
imp 5248 5388
all 5389
all 5390
all 5391
all 5392
all 5393
imp 5229 5394
imp 861 5395
imp 4400 5396
imp 2997 5397
all 5398
all 5399
s 497
+ 5401 1
= 5402 4404
imp 5403 89
all 5404
imp 5405 89
+ 4409 497
= 17 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5406 5412
imp 5413 89
imp 5414 4420
imp 5415 89
imp 5416 89
imp 387 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
= 3358 4439
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
imp 4437 5430
imp 5431 89
imp 5432 850
imp 2633 5433
all 5434
all 5435
= 4589 4458
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 4456 5441
imp 5442 89
imp 5443 440
imp 5444 89
imp 5445 89
imp 351 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 4230 5454
all 5455
imp 5456 89
imp 4226 5457
imp 5458 89
imp 5459 89
imp 387 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
= 4852 4574
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 4572 5473
imp 5474 89
= 59 5115
imp 5476 89
all 5477
imp 5478 89
imp 5479 492
imp 5479 89
v n23
+ 5482 498
= 496 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5493 510
imp 5493 89
imp 5495 513
imp 5496 89
imp 5494 5497
imp 5498 89
imp 5481 5499
imp 5500 89
imp 5480 5501
imp 5502 89
imp 5503 89
imp 5475 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 440
imp 5510 89
imp 5511 89
imp 351 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 4230 5520
all 5521
imp 5522 89
imp 4566 5523
imp 5524 89
imp 5525 89
imp 387 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
= 1165 4582
imp 5535 89
imp 1149 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 1145 5541
imp 5542 89
imp 1163 5543
imp 5544 89
imp 5545 1190
imp 5546 89
imp 5547 89
imp 4652 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 4385
imp 5534 5557
imp 4554 5558
imp 5468 5559
imp 5436 5560
all 5561
all 5562
all 5563
all 5564
all 5565
imp 5425 5566
imp 861 5567
imp 4400 5568
imp 2997 5569
all 5570
all 5571
all 5572
s 600
+ 5574 1
= 5575 4404
imp 5576 89
all 5577
imp 5578 89
+ 4409 600
= 17 5580
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
imp 5579 5585
imp 5586 89
imp 5587 4420
imp 5588 89
imp 5589 89
imp 387 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
= 59 5310
imp 5599 89
all 5600
imp 5601 89
imp 5602 492
imp 5602 89
v n24
+ 5605 498
= 496 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 510
imp 5616 89
imp 5618 513
imp 5619 89
imp 5617 5620
imp 5621 89
imp 5604 5622
imp 5623 89
imp 5603 5624
imp 5625 89
imp 5626 89
imp 4581 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 440
imp 5633 89
imp 5634 89
imp 351 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 4230 5643
all 5644
imp 5645 89
imp 4566 5646
imp 5647 89
imp 5648 89
imp 387 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
= 1165 4845
imp 5658 89
imp 1149 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 1145 5664
imp 5665 89
imp 1163 5666
imp 5667 89
imp 5668 1190
imp 5669 89
imp 5670 89
imp 4652 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5679 4385
imp 5657 5680
imp 4554 5681
imp 4490 5682
imp 4450 5683
all 5684
all 5685
all 5686
all 5687
all 5688
imp 5598 5689
imp 861 5690
imp 4400 5691
imp 2997 5692
all 5693
all 5694
all 5695
all 5696
hyp
spec 4693 255 5698
spec 5697 142 5699
spec 5573 127 5700
spec 5400 17 5701
spec 5204 5 5702
spec 4940 1 5703
mp 2997 5704 5698
mp 4400 5705 5698
mp 861 5706 5698
mp 4431 5707 5698
intro 5708
intro 5709
gen 5710
gen 5711
gen 5712
gen 5713
gen 5714
gen 5715
intro 5716
intro 5717
intro 5718
= 184 4211
imp 5720 89
all 5721
imp 5722 89
imp 5723 4447
all 5724
all 5725
s 4211
* 5727 5
s 5728
= 4210 5729
imp 5730 89
all 5731
imp 5732 89
* 1 5729
+ 5734 653
= 17 5735
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
imp 5733 5740
imp 5741 89
= 7 4401
imp 5743 89
all 5744
imp 5745 89
imp 5746 4476
all 5747
imp 5748 89
imp 5742 5749
imp 5750 89
imp 5751 89
imp 387 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
= 254 5729
imp 5761 89
all 5762
imp 5763 89
+ 5734 142
= 17 5765
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
imp 5764 5770
imp 5771 89
imp 5746 4627
all 5773
imp 5774 89
imp 5772 5775
imp 5776 89
imp 5777 89
imp 387 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 4675
imp 4554 5787
imp 5760 5788
imp 5726 5789
all 5790
all 5791
all 5792
all 5793
imp 4683 5794
all 5795
* 183 487
s 5797
= 7 5798
imp 5799 89
all 5800
imp 5801 89
* 1 5798
+ 5803 5
= 593 5804
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 5802 5809
imp 5810 89
imp 5811 850
imp 2444 5812
all 5813
all 5814
= 4210 374
imp 5816 89
all 5817
imp 5818 89
+ 379 653
= 17 5820
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 5819 5825
imp 5826 89
* 276 600
s 5828
= 7 5829
imp 5830 89
all 5831
imp 5832 89
* 1 5829
+ 5834 5
= 1778 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 5833 5840
imp 5841 89
imp 5842 440
imp 5843 89
imp 5844 89
imp 351 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 404 5853
all 5854
imp 5855 89
imp 5827 5856
imp 5857 89
imp 5858 89
imp 387 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 4297 522
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 440
imp 5873 89
imp 5874 89
imp 351 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 4230 5883
all 5884
imp 5885 89
imp 4282 5886
imp 5887 89
imp 5888 89
imp 387 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
= 254 374
imp 5898 89
all 5899
imp 5900 89
+ 379 142
= 17 5902
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 5901 5907
imp 5908 89
= 59 3358
imp 5910 89
all 5911
imp 5912 89
imp 5913 492
imp 5913 89
+ 4845 498
= 496 5916
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 510
imp 5926 89
imp 5928 513
imp 5929 89
imp 5927 5930
imp 5931 89
imp 5915 5932
imp 5933 89
imp 5914 5934
imp 5935 89
imp 5936 89
imp 4799 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5942 440
imp 5943 89
imp 5944 89
imp 351 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 404 5953
all 5954
imp 5955 89
imp 5909 5956
imp 5957 89
imp 5958 89
imp 387 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
= 1165 497
imp 5968 89
imp 1149 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 1145 5974
imp 5975 89
imp 1163 5976
imp 5977 89
imp 5978 1190
imp 5979 89
imp 5980 89
imp 4652 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 4385
imp 5967 5990
imp 5897 5991
imp 5867 5992
imp 5815 5993
all 5994
all 5995
all 5996
all 5997
ind 4683
imp 4297 1017
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 440
imp 6005 89
imp 6006 89
imp 351 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 4230 6015
all 6016
imp 6017 89
imp 4282 6018
imp 6019 89
imp 6020 89
imp 387 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 1162 5981
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
* 127 142
+ 6038 3314
= 3313 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
* 183 477
s 6047
= 7 6048
imp 6049 89
all 6050
imp 6051 89
* 1 6048
+ 6053 5
= 487 6054
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
imp 6052 6059
imp 6060 89
imp 6061 850
imp 3040 6062
all 6063
all 6064
= 388 4492
imp 6066 89
all 6067
imp 6068 89
+ 4497 127
= 17 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 6069 6075
imp 6076 89
imp 4524 1017
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 440
imp 6083 89
imp 6084 89
imp 351 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 4509 6093
all 6094
imp 6095 89
imp 6077 6096
imp 6097 89
imp 6098 89
imp 387 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 466
imp 6065 6108
imp 957 5812
all 6110
all 6111
imp 4799 1017
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 440
imp 6118 89
imp 6119 89
imp 351 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 994 6128
all 6129
imp 6130 89
imp 990 6131
imp 6132 89
imp 6133 89
imp 387 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 466
imp 6112 6143
all 6144
= 497 965
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
imp 963 6150
imp 6151 89
imp 6152 850
imp 957 6153
all 6154
all 6155
= 3358 585
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 583 6161
imp 6162 89
imp 6163 1017
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 440
imp 6169 89
imp 6170 89
imp 351 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 994 6179
all 6180
imp 6181 89
imp 990 6182
imp 6183 89
imp 6184 89
imp 387 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 6193 466
imp 6156 6194
all 6195
all 6196
spec 1052 653 5698
spec 6197 255 6198
spec 6145 142 6199
spec 6109 17 6200
mp 4209 6201 5698
mp 6029 6202 5698
refl 17
law 6204
subst 2099 17 51 6203 6205
+ 51 3312
+ 1094 3314
= 6207 6208
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 404 4627
all 6216
imp 6217 89
imp 400 6218
imp 6219 89
imp 6220 89
imp 387 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 466
= 4582 479
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 476 6235
imp 6236 89
imp 6237 4874
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 440
imp 6243 89
imp 6244 89
imp 351 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 404 6253
all 6254
imp 6255 89
imp 400 6256
imp 6257 89
imp 6258 89
imp 387 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 466
all 6268
imp 486 5137
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6274 440
imp 6275 89
imp 6276 89
imp 351 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 404 6285
all 6286
imp 6287 89
imp 400 6288
imp 6289 89
imp 6290 89
imp 387 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 466
all 6300
all 6301
spec 556 477 5698
spec 6302 412 6303
spec 6269 405 6304
spec 6230 5 6305
mp 5967 6306 5698
refl 5
law 6308
subst 913 5 51 6307 6309
* 17 51
+ 6311 3314
= 6207 6312
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 1162 4666
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 466
spec 1203 477 5698
spec 6328 1 6329
mp 6037 6330 5698
refl 1
law 6332
subst 839 1 51 6331 6333
* 3311 0
+ 51 6335
+ 3987 3314
= 6336 6337
imp 6338 89
all 6339
imp 6340 89
= 6207 6337
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
spec 6346 0 5698
+ 3987 6335
= 6336 6348
spec 6339 0 5698
= 6336 1
= 1 6348
= 6348 1
+ 51 0
add0 51
law 6355
= 6336 866
= 6335 1
+ 51 51
+ 51 6359
* 6360 0
mul0 6360
law 6362
* 1 0
= 6335 6364
= 3311 1
+ 6359 51
+ 6359 1
+ 51 866
= 6368 6369
+ 51 5
+ 6371 1
+ 51 8
= 6372 6373
all 6374
spec 23 51 5698
spec 6375 51 6376
spec 6370 51 6377
s 6359
= 1 6367
= 6367 1
+ 6359 0
s 6382
= 6383 208
add0 6359
law 6385
refl 6383
law 6387
subst 6384 6382 6359 6386 6388
addS 6359 0
law 6390
subst 6381 6383 6379 6389 6391
refl 6367
law 6393
subst 6380 6367 6379 6392 6394
= 3311 208
= 1 6359
= 6359 1
s 6354
= 6399 208
refl 6399
law 6401
subst 6400 6354 51 6356 6402
addS 51 0
law 6404
subst 6398 6399 371 6403 6405
refl 6359
law 6407
subst 6397 6359 371 6406 6408
refl 3311
law 6410
subst 6396 371 6359 6409 6411
subst 6366 6379 6367 6395 6412
subst 6366 6367 6360 6378 6413
refl 6335
law 6415
subst 6365 3311 6360 6414 6416
subst 6358 6361 0 6363 6417
refl 6336
law 6419
subst 6357 6335 0 6418 6420
+ 1 6335
= 6348 6422
spec 56 51 5698
refl 6348
law 6425
subst 6423 3987 51 6424 6426
subst 6353 6336 6354 6421 6427
subst 6353 6354 51 6356 6428
subst 6352 6348 51 6429 6426
subst 6351 6354 51 6356 6421
subst 6351 51 6348 6430 6431
mp 6349 6350 6432
intro 6433
mp 6341 6347 6434
intro 6435
subst 6319 51 1 6334 6436
subst 6215 51 5 6310 6437
subst 6046 51 17 6206 6438
intro 6439
imp 4663 3884
imp 6441 89
imp 6442 89
imp 2861 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
subst 6451 127 51 5698 5698
mp 6037 6440 6452
intro 6453
= 4210 4492
imp 6455 89
all 6456
imp 6457 89
+ 4497 653
= 17 6459
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 6458 6464
imp 6465 89
imp 4524 1858
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 440
imp 6472 89
imp 6473 89
imp 351 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 4509 6482
all 6483
imp 6484 89
imp 6466 6485
imp 6486 89
imp 6487 89
imp 387 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
subst 6496 127 51 5698 5698
mp 6029 6454 6497
intro 6498
imp 404 4476
all 6500
imp 6501 89
imp 400 6502
imp 6503 89
imp 6504 89
imp 387 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 466
= 3358 414
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 411 6519
imp 6520 89
imp 6521 440
imp 6522 89
imp 6523 89
imp 351 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 404 6532
all 6533
imp 6534 89
imp 400 6535
imp 6536 89
imp 6537 89
imp 387 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 466
all 6547
spec 469 412 5698
spec 6548 405 6549
spec 6514 127 6550
mp 5867 6551 5698
mp 3877 6499 6552
intro 6553
intro 6554
intro 6555
intro 6556
intro 6557
gen 6558
gen 6559
gen 6560
gen 6561
mp 5998 5999 6562
* 4698 5
s 6564
= 254 6565
imp 6566 89
all 6567
imp 6568 89
* 1 6565
+ 6570 142
= 17 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6569 6576
imp 6577 89
= 7 487
imp 6579 89
all 6580
imp 6581 89
imp 6582 5042
all 6583
imp 6584 89
imp 6578 6585
imp 6586 89
imp 6587 89
imp 387 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
* 4211 593
s 6597
= 7 6598
imp 6599 89
all 6600
imp 6601 89
* 1 6598
+ 6603 5
= 497 6604
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 6602 6609
imp 6610 89
= 255 59
imp 6612 89
imp 6611 6613
imp 6614 89
imp 6615 89
imp 6596 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
s 4401
* 6624 5
s 6625
= 388 6626
imp 6627 89
all 6628
imp 6629 89
* 1 6626
+ 6631 127
= 17 6632
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
imp 6630 6637
imp 6638 89
= 7 4698
imp 6640 89
all 6641
imp 6642 89
imp 6643 4770
all 6644
imp 6645 89
imp 6639 6646
imp 6647 89
imp 6648 89
imp 387 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
* 4952 5
s 6658
= 254 6659
imp 6660 89
all 6661
imp 6662 89
* 1 6659
+ 6664 142
= 17 6665
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
imp 6663 6670
imp 6671 89
= 7 593
imp 6673 89
all 6674
imp 6675 89
imp 6676 5274
all 6677
imp 6678 89
imp 6672 6679
imp 6680 89
imp 6681 89
imp 387 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
* 4401 497
s 6691
= 7 6692
imp 6693 89
all 6694
imp 6695 89
* 1 6692
+ 6697 5
= 600 6698
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
imp 6696 6703
imp 6704 89
imp 6705 797
imp 6706 89
imp 6707 89
imp 6690 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6657 6716
imp 577 5042
all 6718
imp 6719 89
imp 573 6720
imp 6721 89
imp 6722 89
imp 387 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
* 276 4845
s 6732
= 7 6733
imp 6734 89
all 6735
imp 6736 89
* 1 6733
+ 6738 5
= 4589 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 6737 6744
imp 6745 89
imp 6746 440
imp 6747 89
imp 6748 89
imp 351 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 673 6757
all 6758
imp 6759 89
imp 669 6760
imp 6761 89
imp 6762 89
imp 387 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 4524 797
imp 6772 89
imp 6773 89
imp 6771 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6731 6782
all 6783
= 4845 1212
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 1210 6789
imp 6790 89
imp 6791 440
imp 6792 89
imp 6793 89
imp 351 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 577 6802
all 6803
imp 6804 89
imp 573 6805
imp 6806 89
imp 6807 89
imp 387 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
= 4852 1252
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 1250 6821
imp 6822 89
imp 6823 440
imp 6824 89
imp 6825 89
imp 351 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 673 6834
all 6835
imp 6836 89
imp 669 6837
imp 6838 89
imp 6839 89
imp 387 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
= 695 1292
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
imp 1290 6853
imp 6854 89
imp 6855 797
imp 6856 89
imp 6857 89
imp 6848 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6816 6866
all 6867
all 6868
spec 1314 477 5698
spec 6869 412 6870
spec 6784 142 6871
spec 6717 127 6872
mp 5760 6873 5698
+ 255 3312
= 6875 6039
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
+ 653 3312
* 142 255
+ 6884 3314
= 6883 6885
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
* 5205 5
s 6893
= 254 6894
imp 6895 89
all 6896
imp 6897 89
* 1 6894
+ 6899 142
= 17 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 6898 6905
imp 6906 89
= 7 497
imp 6908 89
all 6909
imp 6910 89
* 253 4589
s 6912
= 7 6913
imp 6914 89
all 6915
imp 6916 89
* 1 6913
+ 6918 5
= 4852 6919
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
imp 6917 6924
imp 6925 89
imp 6926 5504
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6931 440
imp 6932 89
imp 6933 89
imp 351 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6911 6942
all 6943
imp 6944 89
imp 6907 6945
imp 6946 89
imp 6947 89
imp 387 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
* 4952 1778
s 6957
= 7 6958
imp 6959 89
all 6960
imp 6961 89
* 1 6958
+ 6963 5
= 695 6964
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 6962 6969
imp 6970 89
imp 6971 5937
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 6613
imp 6977 89
imp 6978 89
imp 6956 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
s 4698
* 6987 5
s 6988
= 4210 6989
imp 6990 89
all 6991
imp 6992 89
* 1 6989
+ 6994 653
= 17 6995
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
imp 6993 7000
imp 7001 89
= 7 4952
imp 7003 89
all 7004
imp 7005 89
imp 7006 5153
all 7007
imp 7008 89
imp 7002 7009
imp 7010 89
imp 7011 89
imp 387 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
s 4952
* 7021 5
s 7022
= 388 7023
imp 7024 89
all 7025
imp 7026 89
* 1 7023
+ 7028 127
= 17 7029
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
imp 7027 7034
imp 7035 89
= 7 5205
imp 7037 89
all 7038
imp 7039 89
imp 7040 5348
all 7041
imp 7042 89
imp 7036 7043
imp 7044 89
imp 7045 89
imp 387 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
* 5401 5
s 7055
= 254 7056
imp 7057 89
all 7058
imp 7059 89
* 1 7056
+ 7061 142
= 17 7062
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
imp 7060 7067
imp 7068 89
= 7 600
imp 7070 89
all 7071
imp 7072 89
* 253 4852
s 7074
= 7 7075
imp 7076 89
all 7077
imp 7078 89
* 1 7075
+ 7080 5
= 5115 7081
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
imp 7079 7086
imp 7087 89
imp 7088 5627
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7093 440
imp 7094 89
imp 7095 89
imp 351 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 7073 7104
all 7105
imp 7106 89
imp 7069 7107
imp 7108 89
imp 7109 89
imp 387 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
* 5205 695
s 7119
= 7 7120
imp 7121 89
all 7122
imp 7123 89
* 1 7120
+ 7125 5
= 3358 7126
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 7124 7131
imp 7132 89
imp 7133 4611
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 797
imp 7139 89
imp 7140 89
imp 7118 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7054 7149
imp 577 6942
all 7151
imp 7152 89
imp 573 7153
imp 7154 89
imp 7155 89
imp 387 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
* 253 5115
s 7165
= 7 7166
imp 7167 89
all 7168
imp 7169 89
* 1 7166
+ 7171 5
= 5310 7172
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
imp 7170 7177
imp 7178 89
= 59 5482
imp 7180 89
all 7181
imp 7182 89
imp 7183 492
imp 7183 89
v n25
+ 7186 498
= 496 7187
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7197 510
imp 7197 89
imp 7199 513
imp 7200 89
imp 7198 7201
imp 7202 89
imp 7185 7203
imp 7204 89
imp 7184 7205
imp 7206 89
imp 7207 89
imp 7179 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7213 440
imp 7214 89
imp 7215 89
imp 351 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 673 7224
all 7225
imp 7226 89
imp 669 7227
imp 7228 89
imp 7229 89
imp 387 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
* 256 3358
s 7239
= 7 7240
imp 7241 89
all 7242
imp 7243 89
* 1 7240
+ 7245 5
= 4582 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 7244 7251
imp 7252 89
imp 7253 4874
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 797
imp 7259 89
imp 7260 89
imp 7238 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 7164 7269
all 7270
= 5115 585
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 583 7276
imp 7277 89
imp 7278 5627
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 440
imp 7284 89
imp 7285 89
imp 351 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 577 7294
all 7295
imp 7296 89
imp 573 7297
imp 7298 89
imp 7299 89
imp 387 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
= 5482 681
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 679 7313
imp 7314 89
= 59 5605
imp 7316 89
all 7317
imp 7318 89
imp 7319 492
imp 7319 89
v n26
+ 7322 498
= 496 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7333 510
imp 7333 89
imp 7335 513
imp 7336 89
imp 7334 7337
imp 7338 89
imp 7321 7339
imp 7340 89
imp 7320 7341
imp 7342 89
imp 7343 89
imp 7315 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 7349 440
imp 7350 89
imp 7351 89
imp 351 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 673 7360
all 7361
imp 7362 89
imp 669 7363
imp 7364 89
imp 7365 89
imp 387 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
= 4845 755
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
imp 753 7379
imp 7380 89
imp 7381 5137
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7386 797
imp 7387 89
imp 7388 89
imp 7374 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7308 7397
all 7398
all 7399
imp 592 7208
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 440
imp 7406 89
imp 7407 89
imp 351 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 577 7416
all 7417
imp 7418 89
imp 573 7419
imp 7420 89
imp 7421 89
imp 387 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
= 59 7186
imp 7431 89
all 7432
imp 7433 89
imp 7434 492
imp 7434 89
v n27
+ 7437 498
= 496 7438
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 510
imp 7448 89
imp 7450 513
imp 7451 89
imp 7449 7452
imp 7453 89
imp 7436 7454
imp 7455 89
imp 7435 7456
imp 7457 89
imp 7458 89
imp 688 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 440
imp 7465 89
imp 7466 89
imp 351 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 673 7475
all 7476
imp 7477 89
imp 669 7478
imp 7479 89
imp 7480 89
imp 387 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 762 5332
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 7494 797
imp 7495 89
imp 7496 89
imp 7489 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 7430 7505
all 7506
all 7507
all 7508
spec 813 497 5698
spec 7509 593 7510
spec 7400 487 7511
spec 7271 653 7512
spec 7150 127 7513
mp 7020 7514 5698
+ 405 3312
* 255 653
+ 7517 3314
= 7516 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
+ 412 3312
* 653 405
+ 7527 3314
= 7526 7528
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
+ 477 3312
* 405 412
+ 7537 3314
= 7536 7538
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
= 928 3358
imp 7546 89
all 7547
imp 7548 89
imp 7549 492
imp 7549 89
+ 495 2047
+ 4845 2049
= 7552 7553
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 510
imp 7563 89
imp 7565 513
imp 7566 89
imp 7564 7567
imp 7568 89
imp 7551 7569
imp 7570 89
imp 7550 7571
imp 7572 89
* 5574 5
s 7574
= 4953 7575
imp 7576 89
all 7577
imp 7578 89
* 1 7575
+ 7580 487
= 17 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7579 7586
imp 7587 89
= 7 1778
imp 7589 89
all 7590
imp 7591 89
* 593 487
= 59 7593
imp 7594 89
all 7595
imp 7596 89
imp 7597 492
imp 7597 89
* 600 497
+ 7600 498
= 496 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 510
imp 7611 89
imp 7613 513
imp 7614 89
imp 7612 7615
imp 7616 89
imp 7599 7617
imp 7618 89
imp 7598 7619
imp 7620 89
imp 7621 89
imp 5303 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7627 440
imp 7628 89
imp 7629 89
imp 351 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7592 7638
all 7639
imp 7640 89
imp 7588 7641
imp 7642 89
imp 7643 89
imp 387 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
= 1151 3289
imp 7653 89
imp 1149 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 1145 7659
imp 7660 89
imp 1141 7661
imp 7662 89
= 405 51
imp 1181 7664
= 405 371
imp 1184 7666
imp 7667 89
imp 7665 7668
imp 7669 89
imp 7670 89
imp 5668 7671
imp 7672 89
imp 7673 89
imp 7663 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
s 1778
* 7683 5
s 7684
= 388 7685
imp 7686 89
all 7687
imp 7688 89
* 1 7685
+ 7690 127
= 17 7691
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
imp 7689 7696
imp 7697 89
= 7 695
imp 7699 89
all 7700
imp 7701 89
imp 6926 1800
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7707 440
imp 7708 89
imp 7709 89
imp 351 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 7702 7718
all 7719
imp 7720 89
imp 7698 7721
imp 7722 89
imp 7723 89
imp 387 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
imp 7088 717
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 440
imp 7740 89
imp 7741 89
imp 351 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 994 7750
all 7751
imp 7752 89
imp 990 7753
imp 7754 89
imp 7755 89
imp 387 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
= 5310 585
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
imp 583 7772
imp 7773 89
imp 7774 3380
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 7779 440
imp 7780 89
imp 7781 89
imp 351 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 994 7790
all 7791
imp 7792 89
imp 990 7793
imp 7794 89
imp 7795 89
imp 387 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
all 7807
= 59 695
imp 7809 89
all 7810
imp 7811 89
imp 7812 492
imp 7812 89
+ 4582 498
= 496 7815
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 510
imp 7825 89
imp 7827 513
imp 7828 89
imp 7826 7829
imp 7830 89
imp 7814 7831
imp 7832 89
imp 7813 7833
imp 7834 89
imp 7835 89
imp 592 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 7841 440
imp 7842 89
imp 7843 89
imp 351 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 994 7852
all 7853
imp 7854 89
imp 990 7855
imp 7856 89
imp 7857 89
imp 387 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
all 7869
all 7870
spec 1927 142 5698
spec 7871 497 7872
spec 7808 593 7873
spec 7767 487 7874
+ 487 3312
* 412 477
+ 7877 3314
= 7876 7878
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
s 695
* 7886 5
s 7887
= 388 7888
imp 7889 89
all 7890
imp 7891 89
* 1 7888
+ 7893 127
= 17 7894
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
imp 7892 7899
imp 7900 89
= 7 3358
imp 7902 89
all 7903
imp 7904 89
imp 7088 1800
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 7910 440
imp 7911 89
imp 7912 89
imp 351 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7905 7921
all 7922
imp 7923 89
imp 7901 7924
imp 7925 89
imp 7926 89
imp 387 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7179 717
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 7942 440
imp 7943 89
imp 7944 89
imp 351 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 994 7953
all 7954
imp 7955 89
imp 990 7956
imp 7957 89
imp 7958 89
imp 387 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
= 5482 585
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 583 7975
imp 7976 89
imp 7977 3380
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 440
imp 7983 89
imp 7984 89
imp 351 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 994 7993
all 7994
imp 7995 89
imp 990 7996
imp 7997 89
imp 7998 89
imp 387 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
all 8010
spec 7871 600 7872
spec 8011 497 8012
spec 7970 593 8013
+ 593 3312
* 477 487
+ 8016 3314
= 8015 8017
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
= 1165 5115
imp 8025 89
imp 1149 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 1145 8031
imp 8032 89
imp 1163 8033
imp 8034 89
imp 8035 1190
imp 8036 89
imp 8037 89
imp 4368 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
all 8047
= 1151 593
imp 8049 89
imp 1149 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 1145 8055
imp 8056 89
imp 1141 8057
imp 8058 89
imp 8059 1193
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
spec 1984 653 5698
spec 8070 4582 8071
+ 497 3312
* 487 593
+ 8074 3314
= 8073 8075
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
= 1165 5310
imp 8083 89
imp 1149 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 1145 8089
imp 8090 89
imp 1163 8091
imp 8092 89
imp 8093 1190
imp 8094 89
imp 8095 89
imp 4368 8096
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
spec 8070 4845 8071
+ 600 3312
* 593 497
+ 8109 3314
= 8108 8110
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
+ 3282 3312
= 8118 8110
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
+ 3282 3314
= 8108 8126
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
+ 1778 3312
* 653 255
+ 8135 3314
= 8134 8136
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
+ 8135 3312
+ 17 3314
= 8144 8145
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
= 8134 8145
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 8152 8159
imp 8143 8160
+ 695 3312
+ 127 3314
= 8162 8163
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
+ 127 3312
= 8171 8145
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
= 8162 8145
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8178 8185
imp 8170 8186
all 8187
= 4377 8163
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
= 4377 8145
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8178 8202
imp 8195 8203
all 8204
all 8205
spec 2015 3311 5698
spec 8206 593 8207
spec 8188 1094 8208
spec 8161 8016 8209
+ 7683 1
s 4582
* 8212 5
s 8213
= 8211 8214
imp 8215 89
all 8216
imp 8217 89
* 1 8214
+ 8219 1778
= 17 8220
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
imp 8218 8225
imp 8226 89
= 7 4845
imp 8228 89
all 8229
imp 8230 89
* 253 5310
s 8232
= 7 8233
imp 8234 89
all 8235
imp 8236 89
* 1 8233
+ 8238 5
= 5482 8239
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 8237 8244
imp 8245 89
* 695 1778
= 59 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 492
imp 8251 89
* 4582 3358
+ 8254 498
= 496 8255
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 8265 510
imp 8265 89
imp 8267 513
imp 8268 89
imp 8266 8269
imp 8270 89
imp 8253 8271
imp 8272 89
imp 8252 8273
imp 8274 89
imp 8275 89
imp 8246 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 8281 440
imp 8282 89
imp 8283 89
imp 351 8284
imp 8285 89
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8231 8292
all 8293
imp 8294 89
imp 8227 8295
imp 8296 89
imp 8297 89
imp 387 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
= 3339 8214
imp 8307 89
all 8308
imp 8309 89
+ 8219 255
= 17 8311
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
imp 8310 8316
imp 8317 89
imp 8246 3380
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8323 440
imp 8324 89
imp 8325 89
imp 351 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8231 8334
all 8335
imp 8336 89
imp 8318 8337
imp 8338 89
imp 8339 89
imp 387 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
= 4210 8214
imp 8349 89
all 8350
imp 8351 89
+ 8219 653
= 17 8353
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
imp 8352 8358
imp 8359 89
imp 8246 7836
imp 8361 89
imp 8362 89
all 8363
imp 8364 89
imp 8365 440
imp 8366 89
imp 8367 89
imp 351 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
imp 8231 8376
all 8377
imp 8378 89
imp 8360 8379
imp 8380 89
imp 8381 89
imp 387 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
= 184 4582
imp 8391 89
all 8392
imp 8393 89
* 183 4845
s 8395
= 7 8396
imp 8397 89
all 8398
imp 8399 89
* 1 8396
+ 8401 5
= 4589 8402
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 8400 8407
imp 8408 89
imp 8409 850
imp 8394 8410
all 8411
all 8412
= 184 4845
imp 8414 89
all 8415
imp 8416 89
* 183 4589
s 8418
= 7 8419
imp 8420 89
all 8421
imp 8422 89
* 1 8419
+ 8424 5
= 4852 8425
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 8423 8430
imp 8431 89
imp 8432 850
imp 8417 8433
all 8434
all 8435
+ 4211 1
s 4845
* 8438 5
s 8439
= 8437 8440
imp 8441 89
all 8442
imp 8443 89
* 1 8440
+ 8445 405
= 17 8446
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
imp 8444 8451
imp 8452 89
= 7 4589
imp 8454 89
all 8455
imp 8456 89
* 253 5482
s 8458
= 7 8459
imp 8460 89
all 8461
imp 8462 89
* 1 8459
+ 8464 5
= 5605 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 8463 8470
imp 8471 89
imp 8472 5937
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 8477 440
imp 8478 89
imp 8479 89
imp 351 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 8457 8488
all 8489
imp 8490 89
imp 8453 8491
imp 8492 89
imp 8493 89
imp 387 8494
imp 8495 89
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
= 4210 8440
imp 8503 89
all 8504
imp 8505 89
+ 8445 653
= 17 8507
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
imp 8506 8512
imp 8513 89
imp 8472 7836
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 8519 440
imp 8520 89
imp 8521 89
imp 351 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8457 8530
all 8531
imp 8532 89
imp 8514 8533
imp 8534 89
imp 8535 89
imp 387 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
= 388 8440
imp 8545 89
all 8546
imp 8547 89
+ 8445 127
= 17 8549
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 8548 8554
imp 8555 89
= 59 3418
imp 8557 89
all 8558
imp 8559 89
imp 8560 492
imp 8560 89
* 4845 4582
+ 8563 498
= 496 8564
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 8574 510
imp 8574 89
imp 8576 513
imp 8577 89
imp 8575 8578
imp 8579 89
imp 8562 8580
imp 8581 89
imp 8561 8582
imp 8583 89
imp 8584 89
imp 8472 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
imp 8590 440
imp 8591 89
imp 8592 89
imp 351 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
imp 8457 8601
all 8602
imp 8603 89
imp 8556 8604
imp 8605 89
imp 8606 89
imp 387 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
= 3313 8136
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 8615 8622
imp 8544 8623
imp 8502 8624
imp 8436 8625
= 184 4589
imp 8627 89
all 8628
imp 8629 89
* 183 4852
s 8631
= 7 8632
imp 8633 89
all 8634
imp 8635 89
* 1 8632
+ 8637 5
= 5115 8638
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
imp 8636 8643
imp 8644 89
imp 8645 850
imp 8630 8646
all 8647
all 8648
s 4589
* 8650 5
s 8651
= 4402 8652
imp 8653 89
all 8654
imp 8655 89
* 1 8652
+ 8657 412
= 17 8658
imp 8659 89
all 8660
imp 8661 89
imp 8662 89
imp 8656 8663
imp 8664 89
= 7 4852
imp 8666 89
all 8667
imp 8668 89
* 253 5605
s 8670
= 7 8671
imp 8672 89
all 8673
imp 8674 89
* 1 8671
+ 8676 5
= 7186 8677
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
imp 8675 8682
imp 8683 89
imp 8684 4611
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 8689 440
imp 8690 89
imp 8691 89
imp 351 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8669 8700
all 8701
imp 8702 89
imp 8665 8703
imp 8704 89
imp 8705 89
imp 387 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
= 254 8652
imp 8715 89
all 8716
imp 8717 89
+ 8657 142
= 17 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 8718 8724
imp 8725 89
imp 8684 5937
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 8731 440
imp 8732 89
imp 8733 89
imp 351 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 8669 8742
all 8743
imp 8744 89
imp 8726 8745
imp 8746 89
imp 8747 89
imp 387 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
= 388 8652
imp 8757 89
all 8758
imp 8759 89
+ 8657 127
= 17 8761
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
imp 8760 8766
imp 8767 89
= 59 8254
imp 8769 89
all 8770
imp 8771 89
imp 8772 492
imp 8772 89
* 4589 4845
+ 8775 498
= 496 8776
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8786 510
imp 8786 89
imp 8788 513
imp 8789 89
imp 8787 8790
imp 8791 89
imp 8774 8792
imp 8793 89
imp 8773 8794
imp 8795 89
imp 8796 89
imp 8684 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8802 440
imp 8803 89
imp 8804 89
imp 351 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
imp 8669 8813
all 8814
imp 8815 89
imp 8768 8816
imp 8817 89
imp 8818 89
imp 387 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
* 405 127
+ 8828 3314
= 3313 8829
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8827 8836
imp 8756 8837
imp 8714 8838
imp 8649 8839
all 8840
= 184 4852
imp 8842 89
all 8843
imp 8844 89
* 183 5115
s 8846
= 7 8847
imp 8848 89
all 8849
imp 8850 89
* 1 8847
+ 8852 5
= 5310 8853
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
imp 8851 8858
imp 8859 89
imp 8860 850
imp 8845 8861
all 8862
all 8863
s 4852
* 8865 5
s 8866
= 3339 8867
imp 8868 89
all 8869
imp 8870 89
* 1 8867
+ 8872 255
= 17 8873
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
imp 8871 8878
imp 8879 89
= 7 5115
imp 8881 89
all 8882
imp 8883 89
* 253 7186
s 8885
= 7 8886
imp 8887 89
all 8888
imp 8889 89
* 1 8886
+ 8891 5
= 7322 8892
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
imp 8890 8897
imp 8898 89
imp 8899 4874
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8904 440
imp 8905 89
imp 8906 89
imp 351 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8884 8915
all 8916
imp 8917 89
imp 8880 8918
imp 8919 89
imp 8920 89
imp 387 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
= 254 8867
imp 8930 89
all 8931
imp 8932 89
+ 8872 142
= 17 8934
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8933 8939
imp 8940 89
imp 8899 4611
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
imp 8946 440
imp 8947 89
imp 8948 89
imp 351 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
imp 8884 8957
all 8958
imp 8959 89
imp 8941 8960
imp 8961 89
imp 8962 89
imp 387 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
= 388 8867
imp 8972 89
all 8973
imp 8974 89
+ 8872 127
= 17 8976
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
imp 8975 8981
imp 8982 89
= 59 8563
imp 8984 89
all 8985
imp 8986 89
imp 8987 492
imp 8987 89
* 4852 4589
+ 8990 498
= 496 8991
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 9001 510
imp 9001 89
imp 9003 513
imp 9004 89
imp 9002 9005
imp 9006 89
imp 8989 9007
imp 9008 89
imp 8988 9009
imp 9010 89
imp 9011 89
imp 8899 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 9017 440
imp 9018 89
imp 9019 89
imp 351 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 8884 9028
all 9029
imp 9030 89
imp 8983 9031
imp 9032 89
imp 9033 89
imp 387 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
imp 9042 3322
imp 8971 9043
imp 8929 9044
imp 8864 9045
all 9046
all 9047
* 183 5310
s 9049
= 7 9050
imp 9051 89
all 9052
imp 9053 89
* 1 9050
+ 9055 5
= 5482 9056
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
imp 9054 9061
imp 9062 89
imp 9063 850
imp 1705 9064
all 9065
all 9066
* 253 7322
s 9068
= 7 9069
imp 9070 89
all 9071
imp 9072 89
* 1 9069
+ 9074 5
= 7437 9075
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
imp 9073 9080
imp 9081 89
imp 9082 5137
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 440
imp 9088 89
imp 9089 89
imp 351 9090
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 673 9098
all 9099
imp 9100 89
imp 3351 9101
imp 9102 89
imp 9103 89
imp 387 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 9082 4874
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
imp 9117 440
imp 9118 89
imp 9119 89
imp 351 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
all 9126
imp 9127 89
imp 673 9128
all 9129
imp 9130 89
imp 669 9131
imp 9132 89
imp 9133 89
imp 387 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
= 59 8775
imp 9143 89
all 9144
imp 9145 89
imp 9146 492
imp 9146 89
* 5115 4852
+ 9149 498
= 496 9150
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 510
imp 9160 89
imp 9162 513
imp 9163 89
imp 9161 9164
imp 9165 89
imp 9148 9166
imp 9167 89
imp 9147 9168
imp 9169 89
imp 9170 89
imp 9082 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 440
imp 9177 89
imp 9178 89
imp 351 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
imp 673 9187
all 9188
imp 9189 89
imp 3086 9190
imp 9191 89
imp 9192 89
imp 387 9193
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 3322
imp 9142 9202
imp 9112 9203
imp 9067 9204
all 9205
all 9206
all 9207
= 5605 1713
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
imp 1711 9213
imp 9214 89
imp 9215 850
imp 1705 9216
all 9217
all 9218
v n28
= 9220 681
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
imp 679 9225
imp 9226 89
imp 9227 5332
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9232 440
imp 9233 89
imp 9234 89
imp 351 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
imp 673 9243
all 9244
imp 9245 89
imp 3351 9246
imp 9247 89
imp 9248 89
imp 387 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9227 5137
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9262 440
imp 9263 89
imp 9264 89
imp 351 9265
imp 9266 89
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
imp 673 9273
all 9274
imp 9275 89
imp 669 9276
imp 9277 89
imp 9278 89
imp 387 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
= 59 8990
imp 9288 89
all 9289
imp 9290 89
imp 9291 492
imp 9291 89
* 5310 5115
+ 9294 498
= 496 9295
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 9305 510
imp 9305 89
imp 9307 513
imp 9308 89
imp 9306 9309
imp 9310 89
imp 9293 9311
imp 9312 89
imp 9292 9313
imp 9314 89
imp 9315 89
imp 9227 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 9321 440
imp 9322 89
imp 9323 89
imp 351 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 673 9332
all 9333
imp 9334 89
imp 3086 9335
imp 9336 89
imp 9337 89
imp 387 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 9346 3322
imp 9287 9347
imp 9257 9348
imp 9219 9349
all 9350
all 9351
all 9352
all 9353
imp 2997 9354
imp 688 5504
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9360 440
imp 9361 89
imp 9362 89
imp 351 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 673 9371
all 9372
imp 9373 89
imp 3351 9374
imp 9375 89
imp 9376 89
imp 387 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
imp 688 5332
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9390 440
imp 9391 89
imp 9392 89
imp 351 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 673 9401
all 9402
imp 9403 89
imp 669 9404
imp 9405 89
imp 9406 89
imp 387 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
all 9413
imp 9414 89
= 59 9149
imp 9416 89
all 9417
imp 9418 89
imp 9419 492
imp 9419 89
* 5482 5310
+ 9422 498
= 496 9423
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9433 510
imp 9433 89
imp 9435 513
imp 9436 89
imp 9434 9437
imp 9438 89
imp 9421 9439
imp 9440 89
imp 9420 9441
imp 9442 89
imp 9443 89
imp 688 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9449 440
imp 9450 89
imp 9451 89
imp 351 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 673 9460
all 9461
imp 9462 89
imp 3086 9463
imp 9464 89
imp 9465 89
imp 387 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9474 3322
imp 9415 9475
imp 9385 9476
imp 3338 9477
all 9478
all 9479
all 9480
all 9481
imp 2997 9482
all 9483
imp 688 5627
imp 9485 89
imp 9486 89
all 9487
imp 9488 89
imp 9489 440
imp 9490 89
imp 9491 89
imp 351 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 673 9500
all 9501
imp 9502 89
imp 3351 9503
imp 9504 89
imp 9505 89
imp 387 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
* 5310 600
= 59 9515
imp 9516 89
all 9517
imp 9518 89
imp 9519 492
imp 9519 89
* 5605 695
+ 9522 498
= 496 9523
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 9533 510
imp 9533 89
imp 9535 513
imp 9536 89
imp 9534 9537
imp 9538 89
imp 9521 9539
imp 9540 89
imp 9520 9541
imp 9542 89
imp 9543 89
imp 688 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 9549 440
imp 9550 89
imp 9551 89
imp 351 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 673 9560
all 9561
imp 9562 89
imp 3086 9563
imp 9564 89
imp 9565 89
imp 387 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
imp 9574 3322
imp 747 9575
imp 9514 9576
imp 3338 9577
all 9578
all 9579
all 9580
all 9581
imp 2997 9582
all 9583
all 9584
spec 3482 412 5698
spec 9585 405 9586
spec 9484 3358 9587
spec 9355 695 9588
mp 2997 9589 5698
spec 9208 1778 9590
spec 9048 127 9591
spec 8841 17 9592
spec 8626 593 9593
mp 8413 9594 5698
mp 8390 9595 5698
mp 8348 9596 5698
mp 8306 9597 5698
mp 8133 8210 9598
* 1094 3101
+ 9600 3312
= 9601 8110
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
+ 9600 3314
= 8118 9609
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
* 1060 2720
+ 9617 3314
= 8144 9618
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
+ 9617 3312
= 9626 8145
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9633 8152
imp 9625 9634
+ 3289 3312
= 9636 8163
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
= 9636 8145
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 8178 9650
imp 9643 9651
all 9652
* 59 8135
spec 8206 1094 8207
spec 9653 9654 9655
spec 9635 8016 9656
* 1 255
* 2584 9658
* 17 405
* 9660 2584
= 9661 1
* 5 7517
* 1 9663
* 69 3289
= 1 9665
= 9665 1
* 64 7517
* 5 17
* 9669 1
* 5 70
= 9670 9671
spec 86 1 5698
spec 85 5 9673
spec 9672 7517 9674
* 64 8135
* 9669 3289
= 9677 9670
* 1 405
= 3011 9679
spec 66 653 5698
spec 9680 255 9681
refl 9676
law 9683
subst 9678 8135 7517 9682 9684
* 1 3289
= 9665 9686
* 1 17
= 70 9688
spec 66 5 5698
spec 9689 1 9690
refl 9654
law 9692
subst 9687 59 64 9691 9693
subst 9667 9676 9668 9685 9694
subst 9667 9668 9664 9675 9695
subst 9666 9654 9664 9696 9693
* 1 7517
* 5 9698
* 5 7527
* 17 9700
= 9701 1
* 59 7517
* 69 7527
* 1 7527
= 9704 9705
refl 9703
law 9707
subst 9706 59 64 9691 9708
= 1 9704
* 163 1
* 127 59
= 9711 9712
all 9713
spec 86 5 5698
spec 9714 1 9715
spec 84 7517 9716
subst 9710 9703 9699 9717 9708
subst 9702 9703 9668 9709 9718
subst 9702 9668 9664 9675 9719
* 653 9658
* 5 9721
* 405 2584
* 17 9723
= 9724 70
= 9723 1
* 1 8135
* 5 3289
= 9728 59
refl 9727
law 9730
subst 9729 8135 7517 9682 9731
* 1 653
* 9733 255
* 2510 1
* 5 3011
= 9735 9736
spec 85 653 9673
spec 9737 255 9738
* 2049 255
* 405 5
* 9741 653
= 9742 9733
spec 9680 1 9681
refl 9740
law 9745
subst 9743 2049 9733 9744 9746
= 1 9742
* 9741 1
* 405 59
= 9749 9750
* 3231 1
* 412 59
= 9752 9753
all 9754
spec 86 653 5698
spec 9755 1 9756
spec 9751 255 9757
subst 9748 9740 9721 9758 9746
subst 9726 9740 9734 9747 9759
subst 9726 9734 9727 9739 9760
subst 9726 9727 9698 9732 9761
refl 9722
law 9763
subst 9725 9721 9698 9762 9764
* 9660 1
* 17 3011
= 9766 9767
spec 9714 653 9715
spec 9768 9658 9769
subst 9662 9722 9699 9765 9770
subst 9662 9699 9664 9720 9771
subst 9662 9664 9654 9697 9772
* 142 477
* 127 412
* 9774 9775
+ 9776 3314
= 3313 9777
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
refl 1094
law 9785
+ 9660 3314
= 4377 9787
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
+ 9775 3314
= 6875 9795
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
+ 9774 3314
= 6883 9803
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
= 6875 8145
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
* 9774 17
+ 9818 3314
= 8144 9819
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 9817 9826
imp 9810 9827
* 255 487
+ 9829 3314
= 7516 9830
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
+ 8828 3312
* 9829 17
+ 9839 3314
= 9838 9840
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 8178 9847
imp 9837 9848
all 9849
+ 142 3314
= 7526 9851
imp 9852 89
all 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
* 412 127
+ 9859 3312
+ 161 3314
= 9860 9861
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 8178 9868
imp 9858 9869
all 9870
all 9871
= 6875 9851
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
+ 2067 3312
= 9880 9861
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 8178 9887
imp 9879 9888
all 9889
all 9890
all 9891
spec 2082 3311 5698
spec 9892 127 9893
spec 9872 2584 9894
spec 9850 17 9895
spec 9828 9658 9896
imp 8093 3884
imp 9898 89
imp 9899 89
imp 8059 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
s 3358
* 9909 5
s 9910
= 4699 9911
imp 9912 89
all 9913
imp 9914 89
* 1 9911
+ 9916 477
= 17 9917
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
imp 9915 9922
imp 9923 89
= 7 4582
imp 9925 89
all 9926
imp 9927 89
= 59 7322
imp 9929 89
all 9930
imp 9931 89
imp 9932 492
imp 9932 89
+ 9220 498
= 496 9935
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 9945 510
imp 9945 89
imp 9947 513
imp 9948 89
imp 9946 9949
imp 9950 89
imp 9934 9951
imp 9952 89
imp 9933 9953
imp 9954 89
imp 9955 89
imp 8684 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 9961 440
imp 9962 89
imp 9963 89
imp 351 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
imp 9928 9972
all 9973
imp 9974 89
imp 9924 9975
imp 9976 89
imp 9977 89
imp 387 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
= 5206 9911
imp 9987 89
all 9988
imp 9989 89
+ 9916 593
= 17 9991
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
imp 9990 9996
imp 9997 89
* 276 5482
s 9999
= 7 10000
imp 10001 89
all 10002
imp 10003 89
* 1 10000
+ 10005 5
= 5605 10006
imp 10007 89
all 10008
imp 10009 89
imp 10010 89
imp 10004 10011
imp 10012 89
imp 10013 440
imp 10014 89
imp 10015 89
imp 351 10016
imp 10017 89
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
imp 9928 10024
all 10025
imp 10026 89
imp 9998 10027
imp 10028 89
imp 10029 89
imp 387 10030
imp 10031 89
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
all 10036
imp 10037 89
= 184 3358
imp 10039 89
all 10040
imp 10041 89
imp 10042 8646
all 10043
all 10044
imp 8394 8861
all 10046
all 10047
= 5402 8214
imp 10049 89
all 10050
imp 10051 89
+ 8219 497
= 17 10053
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
imp 10052 10058
imp 10059 89
* 276 5605
s 10061
= 7 10062
imp 10063 89
all 10064
imp 10065 89
* 1 10062
+ 10067 5
= 7186 10068
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
imp 10066 10073
imp 10074 89
imp 10075 440
imp 10076 89
imp 10077 89
imp 351 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
imp 8231 10086
all 10087
imp 10088 89
imp 10060 10089
imp 10090 89
imp 10091 89
imp 387 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
= 4953 8214
imp 10101 89
all 10102
imp 10103 89
+ 8219 487
= 17 10105
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
imp 10104 10110
imp 10111 89
= 59 7437
imp 10113 89
all 10114
imp 10115 89
imp 10116 492
imp 10116 89
v n29
+ 10119 498
= 496 10120
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 10130 510
imp 10130 89
imp 10132 513
imp 10133 89
imp 10131 10134
imp 10135 89
imp 10118 10136
imp 10137 89
imp 10117 10138
imp 10139 89
imp 10140 89
imp 8899 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
imp 10146 440
imp 10147 89
imp 10148 89
imp 351 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
imp 8231 10157
all 10158
imp 10159 89
imp 10112 10160
imp 10161 89
imp 10162 89
imp 387 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
= 1151 497
imp 10172 89
imp 1149 10173
imp 10174 89
imp 10175 89
all 10176
imp 10177 89
imp 1145 10178
imp 10179 89
imp 1141 10180
imp 10181 89
= 1165 5482
imp 10183 89
imp 1149 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 1145 10189
imp 10190 89
imp 1163 10191
imp 10192 89
imp 10193 1190
imp 10194 89
imp 10195 89
imp 10182 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
* 17 477
+ 10205 3314
= 6883 10206
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
imp 10204 10213
imp 10171 10214
imp 8502 10215
imp 10100 10216
imp 10048 10217
imp 8417 9064
all 10219
all 10220
= 5575 8440
imp 10222 89
all 10223
imp 10224 89
+ 8445 600
= 17 10226
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
imp 10225 10231
imp 10232 89
* 276 7186
s 10234
= 7 10235
imp 10236 89
all 10237
imp 10238 89
* 1 10235
+ 10240 5
= 7322 10241
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
imp 10239 10246
imp 10247 89
imp 10248 440
imp 10249 89
imp 10250 89
imp 351 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 8457 10259
all 10260
imp 10261 89
imp 10233 10262
imp 10263 89
imp 10264 89
imp 387 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
= 254 8440
imp 10274 89
all 10275
imp 10276 89
+ 8445 142
= 17 10278
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
imp 10277 10283
imp 10284 89
= 59 9220
imp 10286 89
all 10287
imp 10288 89
imp 10289 492
imp 10289 89
v n30
+ 10292 498
= 496 10293
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
imp 10303 510
imp 10303 89
imp 10305 513
imp 10306 89
imp 10304 10307
imp 10308 89
imp 10291 10309
imp 10310 89
imp 10290 10311
imp 10312 89
imp 10313 89
imp 9082 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 10319 440
imp 10320 89
imp 10321 89
imp 351 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 8457 10330
all 10331
imp 10332 89
imp 10285 10333
imp 10334 89
imp 10335 89
imp 387 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
= 1151 600
imp 10345 89
imp 1149 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 1145 10351
imp 10352 89
imp 1141 10353
imp 10354 89
= 1165 5605
imp 10356 89
imp 1149 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 1145 10362
imp 10363 89
imp 1163 10364
imp 10365 89
imp 10366 1190
imp 10367 89
imp 10368 89
imp 10355 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
= 7516 4378
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
imp 10377 10384
imp 10344 10385
imp 8714 10386
imp 10273 10387
imp 10221 10388
all 10389
* 183 5482
s 10391
= 7 10392
imp 10393 89
all 10394
imp 10395 89
* 1 10392
+ 10397 5
= 5605 10398
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
imp 10396 10403
imp 10404 89
imp 10405 850
imp 8630 10406
all 10407
all 10408
= 8211 8652
imp 10410 89
all 10411
imp 10412 89
+ 8657 1778
= 17 10414
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
imp 10413 10419
imp 10420 89
* 276 7322
s 10422
= 7 10423
imp 10424 89
all 10425
imp 10426 89
* 1 10423
+ 10428 5
= 7437 10429
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
imp 10427 10434
imp 10435 89
imp 10436 440
imp 10437 89
imp 10438 89
imp 351 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 8669 10447
all 10448
imp 10449 89
imp 10421 10450
imp 10451 89
imp 10452 89
imp 387 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
* 253 7437
s 10462
= 7 10463
imp 10464 89
all 10465
imp 10466 89
* 1 10463
+ 10468 5
= 9220 10469
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 10467 10474
imp 10475 89
= 59 10119
imp 10477 89
all 10478
imp 10479 89
imp 10480 492
imp 10480 89
v n31
+ 10483 498
= 496 10484
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
imp 10494 510
imp 10494 89
imp 10496 513
imp 10497 89
imp 10495 10498
imp 10499 89
imp 10482 10500
imp 10501 89
imp 10481 10502
imp 10503 89
imp 10504 89
imp 10476 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 10510 440
imp 10511 89
imp 10512 89
imp 351 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
imp 8669 10521
all 10522
imp 10523 89
imp 8726 10524
imp 10525 89
imp 10526 89
imp 387 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
= 1151 1778
imp 10536 89
imp 1149 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
imp 1145 10542
imp 10543 89
imp 1141 10544
imp 10545 89
= 1165 7186
imp 10547 89
imp 1149 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 1145 10553
imp 10554 89
imp 1163 10555
imp 10556 89
imp 10557 1190
imp 10558 89
imp 10559 89
imp 10546 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 10568 4385
imp 10535 10569
imp 8929 10570
imp 10461 10571
imp 10409 10572
all 10573
all 10574
* 183 5605
s 10576
= 7 10577
imp 10578 89
all 10579
imp 10580 89
* 1 10577
+ 10582 5
= 7186 10583
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 10581 10588
imp 10589 89
imp 10590 850
imp 8845 10591
all 10592
all 10593
= 4210 8867
imp 10595 89
all 10596
imp 10597 89
+ 8872 653
= 17 10599
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
imp 10598 10604
imp 10605 89
* 276 7437
s 10607
= 7 10608
imp 10609 89
all 10610
imp 10611 89
* 1 10608
+ 10613 5
= 9220 10614
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
imp 10612 10619
imp 10620 89
imp 10621 440
imp 10622 89
imp 10623 89
imp 351 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
imp 8884 10632
all 10633
imp 10634 89
imp 10606 10635
imp 10636 89
imp 10637 89
imp 387 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
s 5115
* 10647 5
s 10648
= 3339 10649
imp 10650 89
all 10651
imp 10652 89
* 1 10649
+ 10654 255
= 17 10655
imp 10656 89
all 10657
imp 10658 89
imp 10659 89
imp 10653 10660
imp 10661 89
= 7 5310
imp 10663 89
all 10664
imp 10665 89
imp 9082 522
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
imp 10671 440
imp 10672 89
imp 10673 89
imp 351 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
imp 10666 10682
all 10683
imp 10684 89
imp 10662 10685
imp 10686 89
imp 10687 89
imp 387 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
* 253 9220
s 10697
= 7 10698
imp 10699 89
all 10700
imp 10701 89
* 1 10698
+ 10703 5
= 10119 10704
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
imp 10702 10709
imp 10710 89
= 59 10292
imp 10712 89
all 10713
imp 10714 89
imp 10715 492
imp 10715 89
v n32
+ 10718 498
= 496 10719
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10729 510
imp 10729 89
imp 10731 513
imp 10732 89
imp 10730 10733
imp 10734 89
imp 10717 10735
imp 10736 89
imp 10716 10737
imp 10738 89
imp 10739 89
imp 10711 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 10745 440
imp 10746 89
imp 10747 89
imp 351 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 8884 10756
all 10757
imp 10758 89
imp 8941 10759
imp 10760 89
imp 10761 89
imp 387 10762
imp 10763 89
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
= 1165 7322
imp 10771 89
imp 1149 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 1145 10777
imp 10778 89
imp 1163 10779
imp 10780 89
imp 10781 1190
imp 10782 89
imp 10783 89
imp 4652 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
imp 10792 4385
imp 10770 10793
imp 10696 10794
imp 10646 10795
imp 10594 10796
all 10797
all 10798
all 10799
spec 10800 412 5698
spec 10575 127 10801
spec 10390 653 10802
spec 10218 5 10803
= 184 9909
imp 10805 89
all 10806
imp 10807 89
imp 10808 8646
all 10809
all 10810
imp 280 8861
all 10812
all 10813
imp 858 8861
all 10815
all 10816
imp 10814 10817
= 5482 822
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
imp 820 10823
imp 10824 89
imp 10825 850
imp 280 10826
all 10827
all 10828
imp 858 10826
all 10830
all 10831
imp 10829 10832
all 10833
spec 864 4845 5698
spec 10834 4582 10835
spec 10818 600 10836
mp 10811 10837 5698
mp 10045 10804 10838
mp 10038 10839 5698
mp 8390 10840 5698
mp 9986 10841 5698
mp 9908 10842 5698
mp 9802 9897 10843
= 3233 4852
imp 10845 89
all 10846
imp 10847 89
= 255 0
imp 10848 10849
imp 10848 89
+ 5310 4336
= 4335 10852
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
= 255 51
imp 10862 10863
imp 10862 89
imp 10865 3223
imp 10866 89
imp 10864 10867
imp 10868 89
imp 10851 10869
imp 10870 89
imp 10850 10871
imp 10872 89
s 5310
+ 10874 1
= 10875 8214
imp 10876 89
all 10877
imp 10878 89
+ 8219 5310
= 17 10880
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
imp 10879 10885
imp 10886 89
* 276 5115
s 10888
= 7 10889
imp 10890 89
all 10891
imp 10892 89
* 1 10889
+ 10894 5
= 5310 10895
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
imp 10893 10900
imp 10901 89
imp 10902 440
imp 10903 89
imp 10904 89
imp 351 10905
imp 10906 89
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 8231 10913
all 10914
imp 10915 89
imp 10887 10916
imp 10917 89
imp 10918 89
imp 387 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
s 5482
+ 10928 1
= 10929 8440
imp 10930 89
all 10931
imp 10932 89
+ 8445 5482
= 17 10934
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
imp 10933 10939
imp 10940 89
* 276 5310
s 10942
= 7 10943
imp 10944 89
all 10945
imp 10946 89
* 1 10943
+ 10948 5
= 5482 10949
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 10947 10954
imp 10955 89
imp 10956 440
imp 10957 89
imp 10958 89
imp 351 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
imp 8457 10967
all 10968
imp 10969 89
imp 10941 10970
imp 10971 89
imp 10972 89
imp 387 10973
imp 10974 89
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
all 10979
imp 10980 89
= 3102 5115
imp 10982 89
all 10983
imp 10984 89
= 653 0
imp 10985 10986
imp 10985 89
* 593 5
+ 495 10989
* 593 1
+ 5482 10991
= 10990 10992
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
all 11000
imp 11001 89
= 653 51
imp 11002 11003
imp 11002 89
imp 11005 3009
imp 11006 89
imp 11004 11007
imp 11008 89
imp 10988 11009
imp 11010 89
imp 10987 11011
imp 11012 89
imp 8059 10196
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
* 17 412
+ 11022 3314
= 6875 11023
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
all 11028
imp 11029 89
imp 11021 11030
imp 11013 11031
imp 8544 11032
imp 10981 11033
imp 8436 11034
s 5605
+ 11036 1
= 11037 8652
imp 11038 89
all 11039
imp 11040 89
+ 8657 5605
= 17 11042
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
imp 11041 11047
imp 11048 89
imp 8669 10024
all 11050
imp 11051 89
imp 11049 11052
imp 11053 89
imp 11054 89
imp 387 11055
imp 11056 89
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
= 8437 8652
imp 11064 89
all 11065
imp 11066 89
+ 8657 405
= 17 11068
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
imp 11067 11073
imp 11074 89
imp 11075 8745
imp 11076 89
imp 11077 89
imp 387 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
= 4336 5310
imp 11087 89
all 11088
imp 11089 89
imp 11090 492
imp 11090 89
* 497 5
+ 495 11093
* 497 1
+ 5605 11095
= 11094 11096
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
imp 11106 510
imp 11106 89
imp 11108 513
imp 11109 89
imp 11107 11110
imp 11111 89
imp 11092 11112
imp 11113 89
imp 11091 11114
imp 11115 89
imp 10182 10369
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
= 6883 4378
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 11124 11131
imp 11116 11132
imp 11086 11133
imp 11063 11134
imp 8649 11135
all 11136
s 7186
+ 11138 1
= 11139 8867
imp 11140 89
all 11141
imp 11142 89
+ 8872 7186
= 17 11144
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
imp 11143 11149
imp 11150 89
imp 8884 10086
all 11152
imp 11153 89
imp 11151 11154
imp 11155 89
imp 11156 89
imp 387 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
imp 8880 8960
imp 11166 89
imp 11167 89
imp 387 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
= 10991 5482
imp 11177 89
all 11178
imp 11179 89
imp 11180 492
imp 11180 89
* 600 5
+ 495 11183
* 600 1
+ 7186 11185
= 11184 11186
imp 11187 89
all 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 510
imp 11196 89
imp 11198 513
imp 11199 89
imp 11197 11200
imp 11201 89
imp 11182 11202
imp 11203 89
imp 11181 11204
imp 11205 89
imp 10355 10560
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11214 4385
imp 11206 11215
imp 11176 11216
imp 11165 11217
imp 8864 11218
all 11219
all 11220
= 184 5115
imp 11222 89
all 11223
imp 11224 89
imp 11225 9064
all 11226
all 11227
= 4210 10649
imp 11229 89
all 11230
imp 11231 89
+ 10654 653
= 17 11233
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
imp 11232 11238
imp 11239 89
imp 10666 10259
all 11241
imp 11242 89
imp 11240 11243
imp 11244 89
imp 11245 89
imp 387 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 10666 9128
all 11255
imp 11256 89
imp 10662 11257
imp 11258 89
imp 11259 89
imp 387 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
= 11095 142
imp 11269 89
all 11270
imp 11271 89
imp 11272 492
imp 11272 89
* 1778 5
+ 495 11275
* 1778 1
+ 653 11277
= 11276 11278
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
all 11286
imp 11287 89
imp 11288 510
imp 11288 89
imp 11290 513
imp 11291 89
imp 11289 11292
imp 11293 89
imp 11274 11294
imp 11295 89
imp 11273 11296
imp 11297 89
imp 10546 3909
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11306 4385
imp 11298 11307
imp 11268 11308
imp 11254 11309
imp 11228 11310
all 11311
all 11312
all 11313
imp 2633 10406
all 11315
all 11316
imp 4230 10447
all 11318
imp 11319 89
imp 4226 11320
imp 11321 89
imp 11322 89
imp 387 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 10476 5137
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 11336 440
imp 11337 89
imp 11338 89
imp 351 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 4230 11347
all 11348
imp 11349 89
imp 4282 11350
imp 11351 89
imp 11352 89
imp 387 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
= 11185 142
imp 11362 89
all 11363
imp 11364 89
imp 11365 492
imp 11365 89
* 695 5
+ 495 11368
* 695 1
+ 653 11370
= 11369 11371
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 11381 510
imp 11381 89
imp 11383 513
imp 11384 89
imp 11382 11385
imp 11386 89
imp 11367 11387
imp 11388 89
imp 11366 11389
imp 11390 89
= 1151 695
imp 11392 89
imp 1149 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 1145 11398
imp 11399 89
imp 1141 11400
imp 11401 89
imp 11402 3909
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11410 4385
imp 11391 11411
imp 11361 11412
imp 11331 11413
imp 11317 11414
all 11415
all 11416
all 11417
all 11418
imp 7666 89
= 372 412
imp 11421 89
all 11422
imp 11423 89
= 1 412
imp 838 11425
imp 1334 11426
all 11427
imp 11428 89
imp 11424 11429
imp 11430 89
= 372 477
imp 11432 89
all 11433
imp 11434 89
= 1 477
imp 838 11436
imp 491 11437
all 11438
imp 11439 89
imp 11435 11440
imp 11441 89
= 412 371
imp 11443 89
= 7186 2488
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
imp 2486 11449
imp 11450 89
imp 11451 850
imp 2633 11452
all 11453
all 11454
= 9220 4238
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
imp 4236 11460
imp 11461 89
imp 11462 440
imp 11463 89
imp 11464 89
imp 351 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 4230 11473
all 11474
imp 11475 89
imp 4226 11476
imp 11477 89
imp 11478 89
imp 387 11479
imp 11480 89
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
all 11485
imp 11486 89
= 10119 4290
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
imp 4288 11492
imp 11493 89
imp 11494 5332
imp 11495 89
imp 11496 89
all 11497
imp 11498 89
imp 11499 440
imp 11500 89
imp 11501 89
imp 351 11502
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 4230 11510
all 11511
imp 11512 89
imp 4282 11513
imp 11514 89
imp 11515 89
imp 387 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
= 11277 142
imp 11525 89
all 11526
imp 11527 89
imp 11528 492
imp 11528 89
* 3358 5
+ 495 11531
* 3358 1
+ 653 11533
= 11532 11534
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
imp 11544 510
imp 11544 89
imp 11546 513
imp 11547 89
imp 11545 11548
imp 11549 89
imp 11530 11550
imp 11551 89
imp 11529 11552
imp 11553 89
= 1151 3358
imp 11555 89
imp 1149 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 1145 11561
imp 11562 89
imp 1141 11563
imp 11564 89
imp 11565 3909
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
imp 11573 4385
imp 11554 11574
imp 11524 11575
imp 11487 11576
imp 11455 11577
all 11578
all 11579
all 11580
all 11581
all 11582
imp 11444 11583
imp 11442 11584
= 372 487
imp 11586 89
all 11587
imp 11588 89
= 1 487
imp 838 11590
imp 597 11591
all 11592
imp 11593 89
imp 11589 11594
imp 11595 89
= 477 371
imp 11597 89
imp 4297 5504
imp 11599 89
imp 11600 89
all 11601
imp 11602 89
imp 11603 440
imp 11604 89
imp 11605 89
imp 351 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 4230 11614
all 11615
imp 11616 89
imp 4282 11617
imp 11618 89
imp 11619 89
imp 387 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
= 11370 142
imp 11629 89
all 11630
imp 11631 89
imp 11632 492
imp 11632 89
* 4582 5
+ 495 11635
* 4582 1
+ 653 11637
= 11636 11638
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 11648 510
imp 11648 89
imp 11650 513
imp 11651 89
imp 11649 11652
imp 11653 89
imp 11634 11654
imp 11655 89
imp 11633 11656
imp 11657 89
= 1151 4582
imp 11659 89
imp 1149 11660
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
imp 1145 11665
imp 11666 89
imp 1141 11667
imp 11668 89
imp 11669 3909
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
imp 11677 4385
imp 11658 11678
imp 11628 11679
imp 4270 11680
imp 4209 11681
all 11682
all 11683
all 11684
all 11685
all 11686
imp 11598 11687
imp 11596 11688
all 11689
spec 4399 405 5698
spec 11690 3358 11691
spec 11585 695 11692
mp 11431 11693 5698
mp 11420 11694 5698
spec 11419 1778 11695
spec 11314 4589 11696
spec 11221 17 11697
spec 11137 255 11698
spec 11035 1 11699
mp 8413 11700 5698
mp 10927 11701 5698
mp 8348 11702 5698
mp 10873 11703 5698
mp 8104 11704 5698
mp 9794 10844 11705
subst 9784 1094 1094 9786 11706
subst 8152 9659 9654 9773 11707
mp 9616 9657 11708
+ 8109 3312
= 11710 9609
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
* 497 600
+ 11718 3312
= 11719 8145
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
all 11724
imp 11725 89
+ 11718 3314
= 3313 11727
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11726 11734
= 3313 8163
imp 11736 89
all 11737
imp 11738 89
imp 11739 89
all 11740
imp 11741 89
imp 8178 11742
all 11743
spec 2208 3311 5698
spec 11744 8016 11745
spec 11735 9654 11746
= 3313 9618
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
* 477 8135
* 487 3289
= 11756 4336
= 1 593
refl 487
law 11759
subst 11758 487 8135 5698 11760
refl 11755
law 11762
subst 11757 8135 487 11761 11763
+ 3101 3312
+ 3101 3314
= 11765 11766
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
= 8015 6208
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
all 11778
imp 11779 89
= 8073 3315
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
+ 2720 3312
= 11788 8145
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
* 497 2720
+ 11796 3312
* 1060 17
+ 11798 3314
= 11797 11799
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
all 11804
imp 11805 89
imp 11795 11806
imp 11787 11807
* 600 127
+ 11809 3312
* 3282 17
+ 11811 3314
= 11810 11812
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
all 11817
imp 11818 89
imp 8178 11819
imp 8133 11820
all 11821
= 8134 9851
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
* 1778 127
+ 11830 3312
= 11831 9861
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
all 11836
imp 11837 89
imp 8178 11838
imp 11829 11839
all 11840
all 11841
spec 9892 477 9893
spec 11842 59 11843
spec 11822 8135 11844
spec 11808 8135 11845
= 1151 7593
imp 11847 89
imp 1149 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 1145 11853
imp 11854 89
imp 1141 11855
imp 11856 89
= 593 51
imp 1181 11858
= 593 371
imp 1184 11860
imp 11861 89
imp 11859 11862
imp 11863 89
imp 11864 89
imp 8093 11865
imp 11866 89
imp 11867 89
imp 11857 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
imp 1140 11425
= 3500 477
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
imp 1149 11882
imp 11883 89
imp 1145 11884
imp 11885 89
imp 11877 11886
imp 11887 89
imp 11888 466
all 11889
imp 1140 11436
= 3500 487
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
imp 1149 11896
imp 11897 89
imp 1145 11898
imp 11899 89
imp 11891 11900
imp 11901 89
imp 11902 466
all 11903
imp 1140 11590
= 3500 593
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
imp 1149 11910
imp 11911 89
imp 1145 11912
imp 11913 89
imp 11905 11914
imp 11915 89
imp 11916 466
all 11917
imp 10193 3854
imp 11919 89
imp 11920 89
imp 10182 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
imp 10193 3884
imp 11930 89
imp 11931 89
imp 8059 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
all 11938
imp 11939 89
* 497 593
= 1151 11941
imp 11942 89
imp 1149 11943
imp 11944 89
imp 11945 89
all 11946
imp 11947 89
imp 1145 11948
imp 11949 89
imp 1141 11950
imp 11951 89
imp 11952 10196
imp 11953 89
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
all 11958
imp 11959 89
imp 11960 3322
imp 11940 11961
imp 11929 11962
imp 11904 11963
imp 11918 11964
imp 1140 11758
= 3500 497
imp 11967 89
all 11968
imp 11969 89
imp 11970 89
imp 1149 11971
imp 11972 89
imp 1145 11973
imp 11974 89
imp 11966 11975
imp 11976 89
imp 11977 466
all 11978
imp 1181 10863
imp 1184 3223
imp 11981 89
imp 11980 11982
imp 11983 89
imp 11984 89
imp 10366 11985
imp 11986 89
imp 11987 89
imp 10355 11988
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
all 11994
imp 11995 89
imp 10366 3884
imp 11997 89
imp 11998 89
imp 10182 11999
imp 12000 89
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
all 12005
imp 12006 89
= 1151 7600
imp 12008 89
imp 1149 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 1145 12014
imp 12015 89
imp 1141 12016
imp 12017 89
imp 12018 10369
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
+ 2067 3314
= 3313 12027
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
imp 12026 12034
imp 12007 12035
imp 11996 12036
imp 11918 12037
imp 11979 12038
all 12039
= 1 497
imp 1140 12041
= 3500 600
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
imp 1149 12047
imp 12048 89
imp 1145 12049
imp 12050 89
imp 12042 12051
imp 12052 89
imp 12053 466
all 12054
imp 10557 3854
imp 12056 89
imp 12057 89
imp 10546 12058
imp 12059 89
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 10557 3884
imp 12067 89
imp 12068 89
imp 10355 12069
imp 12070 89
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
= 1151 3411
imp 12078 89
imp 1149 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 1145 12084
imp 12085 89
imp 1141 12086
imp 12087 89
imp 12088 10560
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
imp 12096 3322
imp 12077 12097
imp 12066 12098
imp 11979 12099
imp 12055 12100
all 12101
all 12102
= 1 600
imp 1140 12104
= 3500 1778
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
imp 1149 12110
imp 12111 89
imp 1145 12112
imp 12113 89
imp 12105 12114
imp 12115 89
imp 12116 466
all 12117
imp 11402 3857
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
all 12124
imp 12125 89
imp 10546 3887
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
all 12132
imp 12133 89
= 1151 8247
imp 12135 89
imp 1149 12136
imp 12137 89
imp 12138 89
all 12139
imp 12140 89
imp 1145 12141
imp 12142 89
imp 1141 12143
imp 12144 89
imp 12145 3909
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
all 12151
imp 12152 89
imp 12153 3322
imp 12134 12154
imp 12126 12155
imp 12055 12156
imp 12118 12157
all 12158
all 12159
all 12160
= 1 1778
imp 1140 12162
= 3500 695
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
imp 1149 12168
imp 12169 89
imp 1145 12170
imp 12171 89
imp 12163 12172
imp 12173 89
imp 12174 466
all 12175
imp 11565 3857
imp 12177 89
imp 12178 89
all 12179
imp 12180 89
imp 12181 89
all 12182
imp 12183 89
* 3358 405
= 1151 12185
imp 12186 89
imp 1149 12187
imp 12188 89
imp 12189 89
all 12190
imp 12191 89
imp 1145 12192
imp 12193 89
imp 1141 12194
imp 12195 89
imp 12196 3909
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 12204 3322
imp 3895 12205
imp 12184 12206
imp 3824 12207
imp 12176 12208
all 12209
all 12210
all 12211
all 12212
spec 3927 412 5698
spec 12213 405 12214
spec 12161 4589 12215
spec 12103 5 12216
spec 12040 1 12217
spec 11965 477 12218
= 388 8214
imp 12220 89
all 12221
imp 12222 89
+ 8219 127
= 17 12224
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
imp 12223 12229
imp 12230 89
imp 12231 10089
imp 12232 89
imp 12233 89
imp 387 12234
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
all 12240
imp 12241 89
imp 12242 3671
imp 10048 12243
imp 957 9064
all 12245
all 12246
imp 994 10259
all 12248
imp 12249 89
imp 990 12250
imp 12251 89
imp 12252 89
imp 387 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 12261 3671
imp 12247 12262
all 12263
= 5605 965
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
imp 963 12269
imp 12270 89
imp 12271 850
imp 957 12272
all 12273
all 12274
= 7437 1212
imp 12276 89
all 12277
imp 12278 89
imp 12279 89
imp 1210 12280
imp 12281 89
imp 12282 440
imp 12283 89
imp 12284 89
imp 351 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
all 12291
imp 12292 89
imp 994 12293
all 12294
imp 12295 89
imp 990 12296
imp 12297 89
imp 12298 89
imp 387 12299
imp 12300 89
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
all 12305
imp 12306 89
imp 12307 3671
imp 12275 12308
all 12309
all 12310
spec 4204 4845 5698
spec 12311 4582 12312
spec 12264 600 12313
spec 12244 412 12314
mp 10045 12315 10838
mp 10038 12316 5698
mp 11904 12219 12317
imp 11890 11420
imp 11420 11890
imp 12320 89
imp 12319 12321
spec 4184 405 5698
mp 11431 12323 5698
mp 12320 5698 5698
intro 12325
intro 12326
mp 12322 12324 12327
intro 12328
dne 12329
mp 11420 12330 5698
mp 11890 12318 12331
mp 9908 12332 5698
mp 8104 12333 5698
mp 11876 12334 5698
mp 11780 11846 12335
= 3313 8145
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
spec 3524 3311 5698
spec 12343 8135 12344
mp 11773 12336 12345
subst 11754 11755 8016 11764 12346
subst 11726 9654 9654 9693 12347
mp 11717 11747 12348
mp 9608 11709 12349
mp 8125 9599 12350
mp 8117 5698 12351
intro 12352
gen 12353
mp 8106 8107 12354
intro 12355
dne 12356
mp 8082 5698 12357
intro 12358
gen 12359
mp 8048 8072 12360
intro 12361
dne 12362
mp 8024 5698 12363
intro 12364
gen 12365
mp 7937 8014 12366
intro 12367
dne 12368
mp 7885 5698 12369
intro 12370
gen 12371
mp 7734 7875 12372
intro 12373
dne 12374
intro 12375
= 1165 4589
imp 12377 89
imp 1149 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 1145 12383
imp 12384 89
imp 1163 12385
imp 12386 89
= 412 51
imp 1181 12388
imp 1184 11443
imp 12390 89
imp 12389 12391
imp 12392 89
imp 12393 89
imp 12387 12394
imp 12395 89
imp 12396 89
imp 2861 12397
imp 12398 89
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
subst 12405 412 1060 5698 5698
mp 7682 12376 12406
intro 12407
= 5206 7685
imp 12409 89
all 12410
imp 12411 89
+ 7690 593
= 17 12413
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
imp 12412 12418
imp 12419 89
imp 6926 1858
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
imp 12425 440
imp 12426 89
imp 12427 89
imp 351 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 7702 12436
all 12437
imp 12438 89
imp 12420 12439
imp 12440 89
imp 12441 89
imp 387 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
subst 12450 412 1060 5698 5698
mp 7652 12408 12451
intro 12452
imp 4586 1084
imp 4600 1182
imp 4602 1185
imp 12456 89
imp 12455 12457
imp 12458 89
imp 4588 12459
imp 12460 89
imp 12454 12461
imp 12462 89
= 254 6958
imp 12464 89
all 12465
imp 12466 89
+ 6963 142
= 695 12468
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
imp 12467 12473
imp 12474 89
= 184 7120
imp 12476 89
all 12477
imp 12478 89
+ 7125 17
= 3358 12480
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
imp 12479 12485
imp 12486 89
imp 7133 119
imp 12487 12488
* 5401 3358
s 12490
= 184 12491
imp 12492 89
all 12493
imp 12494 89
* 1 12491
+ 12496 17
= 4582 12497
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
imp 12495 12502
imp 12503 89
= 7 12491
imp 12505 89
all 12506
imp 12507 89
+ 12496 5
= 4582 12509
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
imp 12508 12514
imp 12515 89
imp 12516 119
imp 12504 12517
all 12518
= 184 5250
imp 12520 89
all 12521
imp 12522 89
+ 5255 17
= 4845 12524
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
imp 12523 12529
imp 12530 89
imp 5263 119
imp 12531 12532
all 12533
all 12534
= 4589 344
imp 12536 89
all 12537
imp 12538 89
imp 12539 89
imp 342 12540
imp 12541 89
= 4589 356
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
imp 355 12547
imp 12548 89
imp 12549 119
imp 12542 12550
all 12551
all 12552
all 12553
spec 369 1778 5698
spec 12554 600 12555
spec 12535 477 12556
spec 12519 1 12557
spec 12489 127 12558
mp 6971 12559 5698
mp 12475 12560 5698
subst 12463 1 127 12561 5698
mp 7573 12453 12562
intro 12563
mp 5936 5698 5698
intro 12565
intro 12566
mp 6972 5698 12567
intro 12568
dne 12569
mp 5936 12564 12570
intro 12571
mp 6971 5698 5698
intro 12573
intro 12574
mp 6972 5698 12575
intro 12576
dne 12577
mp 6971 12572 12578
intro 12579
mp 6973 12580 5698
mp 7545 5698 12581
intro 12582
gen 12583
mp 6975 5698 12584
intro 12585
dne 12586
intro 12587
mp 6612 5698 5698
intro 12589
intro 12590
mp 6977 5698 12591
intro 12592
dne 12593
mp 6612 12588 12594
intro 12595
mp 6976 5698 5698
intro 12597
intro 12598
mp 6977 5698 12599
intro 12600
dne 12601
mp 6976 12596 12602
intro 12603
mp 6978 5698 5698
intro 12605
intro 12606
mp 6980 5698 12607
intro 12608
dne 12609
mp 6978 12604 12610
intro 12611
mp 6956 5698 5698
intro 12613
intro 12614
mp 6980 5698 12615
intro 12616
dne 12617
mp 6956 12612 12618
intro 12619
mp 6981 12620 5698
mp 7535 5698 12621
intro 12622
gen 12623
mp 6983 5698 12624
intro 12625
dne 12626
mp 7525 5698 12627
intro 12628
gen 12629
mp 6986 7515 12630
intro 12631
dne 12632
intro 12633
mp 847 5698 5698
intro 12635
intro 12636
mp 849 5698 12637
intro 12638
dne 12639
mp 847 12634 12640
intro 12641
mp 845 5698 5698
intro 12643
intro 12644
mp 849 5698 12645
intro 12646
dne 12647
mp 845 12642 12648
intro 12649
= 8437 4211
imp 12651 89
all 12652
imp 12653 89
= 4402 4401
imp 12655 89
all 12656
imp 12657 89
imp 6705 850
imp 12658 12659
= 184 4698
imp 12661 89
all 12662
imp 12663 89
imp 12664 5013
all 12665
spec 12666 653 5698
spec 12660 1 12667
spec 107 654 5698
mp 12654 12668 12669
mp 6611 12670 5698
mp 850 12650 12671
intro 12672
mp 6614 5698 12591
intro 12674
dne 12675
mp 6612 12673 12676
intro 12677
mp 6611 5698 5698
intro 12679
intro 12680
mp 6614 5698 12681
intro 12682
dne 12683
mp 6611 12678 12684
intro 12685
mp 6615 5698 5698
intro 12687
intro 12688
mp 6617 5698 12689
intro 12690
dne 12691
mp 6615 12686 12692
intro 12693
mp 6596 5698 5698
intro 12695
intro 12696
mp 6617 5698 12697
intro 12698
dne 12699
mp 6596 12694 12700
intro 12701
mp 6618 12702 5698
mp 6892 5698 12703
intro 12704
gen 12705
mp 6620 5698 12706
intro 12707
dne 12708
mp 6882 5698 12709
intro 12710
gen 12711
mp 6623 6874 12712
intro 12713
dne 12714
intro 12715
intro 12716
intro 12717
intro 12718
intro 12719
gen 12720
gen 12721
gen 12722
gen 12723
intro 12724
gen 12725
mp 5796 6563 12726
intro 12727
intro 12728
intro 12729
intro 12730
gen 12731
gen 12732
gen 12733
gen 12734
gen 12735
gen 12736
mp 4694 5719 12737
intro 12738
= 184 253
imp 12740 89
all 12741
imp 12742 89
imp 12743 973
all 12744
all 12745
imp 1244 3671
imp 12746 12747
all 12748
imp 4202 12749
all 12750
imp 2444 851
all 12752
all 12753
imp 465 3671
imp 12754 12755
all 12756
ind 4202
imp 404 1230
all 12759
imp 12760 89
imp 400 12761
imp 12762 89
imp 12763 89
imp 387 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
imp 12772 466
imp 404 4983
all 12774
imp 12775 89
imp 400 12776
imp 12777 89
imp 12778 89
imp 387 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
all 12785
imp 12786 89
imp 12787 466
all 12788
spec 469 17 5698
spec 12789 5 12790
spec 12773 1 12791
mp 465 12792 5698
subst 839 1 51 12793 6333
+ 51 1164
+ 51 3488
= 12795 12796
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
+ 51 69
+ 51 70
= 12804 12805
imp 12806 89
all 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
imp 492 466
= 2119 51
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
imp 249 12818
imp 12819 89
imp 1458 12820
imp 12821 89
imp 12813 12822
imp 12823 89
imp 12824 466
all 12825
imp 833 12826
imp 12812 12827
= 12804 3634
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 12824 913
all 12836
imp 201 12837
imp 12835 12838
all 12839
spec 3659 51 5698
spec 12840 51 12841
spec 12828 371 12842
+ 17 1164
= 12844 3679
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
spec 3524 371 5698
spec 12851 51 12852
mp 12803 12843 12853
+ 371 0
= 12855 371
spec 4166 0 5698
= 12855 1
refl 371
law 12859
subst 846 371 6359 6409 12860
+ 1 0
= 12855 12862
refl 12855
law 12864
subst 12863 371 6359 6409 12865
subst 12858 6382 6359 6386 12866
subst 12858 6359 371 12861 12867
mp 12856 12857 12868
intro 12869
mp 4168 12854 12870
subst 3671 51 1 12794 12871
intro 12872
intro 12873
gen 12874
mp 12757 12758 12875
= 388 1868
imp 12877 89
all 12878
imp 12879 89
+ 1873 127
= 17 12881
imp 12882 89
all 12883
imp 12884 89
imp 12885 89
imp 12880 12886
imp 12887 89
* 276 477
s 12889
= 7 12890
imp 12891 89
all 12892
imp 12893 89
* 1 12890
+ 12895 5
= 487 12896
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
imp 12894 12901
imp 12902 89
imp 12903 440
imp 12904 89
imp 12905 89
imp 351 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
imp 1885 12914
all 12915
imp 12916 89
imp 12888 12917
imp 12918 89
imp 12919 89
imp 387 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
imp 4566 4259
imp 12929 89
imp 12930 89
imp 387 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
all 12937
imp 12938 89
imp 762 797
imp 12940 89
imp 12941 89
imp 12939 12942
imp 12943 89
imp 12944 89
all 12945
imp 12946 89
imp 12947 89
all 12948
imp 12949 89
imp 12928 12950
imp 577 1270
all 12952
imp 12953 89
imp 573 12954
imp 12955 89
imp 12956 89
imp 387 12957
imp 12958 89
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
* 276 497
s 12966
= 7 12967
imp 12968 89
all 12969
imp 12970 89
* 1 12967
+ 12972 5
= 600 12973
imp 12974 89
all 12975
imp 12976 89
imp 12977 89
imp 12971 12978
imp 12979 89
imp 12980 440
imp 12981 89
imp 12982 89
imp 351 12983
imp 12984 89
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 673 12991
all 12992
imp 12993 89
imp 669 12994
imp 12995 89
imp 12996 89
imp 387 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
imp 1330 797
imp 13006 89
imp 13007 89
imp 13005 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
imp 12965 13016
all 13017
= 497 1212
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
imp 1210 13023
imp 13024 89
imp 13025 440
imp 13026 89
imp 13027 89
imp 351 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
imp 577 13036
all 13037
imp 13038 89
imp 573 13039
imp 13040 89
imp 13041 89
imp 387 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
= 1778 1252
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
imp 1250 13055
imp 13056 89
imp 13057 440
imp 13058 89
imp 13059 89
imp 351 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
imp 673 13068
all 13069
imp 13070 89
imp 669 13071
imp 13072 89
imp 13073 89
imp 387 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
imp 13079 89
all 13080
imp 13081 89
= 477 1292
imp 13083 89
all 13084
imp 13085 89
imp 13086 89
imp 1290 13087
imp 13088 89
imp 13089 797
imp 13090 89
imp 13091 89
imp 13082 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
imp 13050 13100
all 13101
all 13102
spec 1314 127 5698
spec 13103 17 13104
spec 13018 5 13105
spec 12951 1 13106
mp 1244 13107 5698
imp 1140 2099
= 3500 142
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
imp 1149 13114
imp 13115 89
imp 1145 13116
imp 13117 89
imp 13109 13118
imp 13119 89
imp 13120 466
all 13121
subst 2099 17 59 5698 6205
= 1 163
imp 1140 13124
= 3500 161
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
imp 1149 13130
imp 13131 89
imp 1145 13132
imp 13133 89
imp 13125 13134
imp 13135 89
imp 13136 466
all 13137
imp 3671 13138
imp 13122 13139
spec 3946 5 5698
spec 13140 1 13141
= 388 4213
imp 13143 89
all 13144
imp 13145 89
+ 4218 127
= 17 13147
imp 13148 89
all 13149
imp 13150 89
imp 13151 89
imp 13146 13152
imp 13153 89
imp 13154 4259
imp 13155 89
imp 13156 89
imp 387 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
imp 13165 3671
imp 4209 13166
spec 13167 5 5698
imp 2544 3335
all 13169
all 13170
imp 280 4206
all 13172
all 13173
imp 858 4206
all 13175
all 13176
imp 13174 13177
= 487 822
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
imp 820 13183
imp 13184 89
imp 13185 850
imp 280 13186
all 13187
all 13188
imp 858 13186
all 13190
all 13191
imp 13189 13192
all 13193
spec 864 255 5698
spec 13194 142 13195
spec 13178 127 13196
mp 13171 13197 5698
mp 3338 13168 13198
mp 1284 13199 5698
mp 3712 13142 13200
spec 4184 1 5698
mp 845 13202 5698
mp 4180 5698 5698
intro 13204
intro 13205
mp 4182 13203 13206
intro 13207
dne 13208
mp 847 13209 5698
mp 3671 13201 13210
subst 3671 59 17 13123 13211
intro 13212
mp 847 13213 12640
intro 13214
mp 845 13215 12648
intro 13216
= 254 253
imp 13218 89
all 13219
imp 13220 89
= 3339 256
imp 13222 89
all 13223
imp 13224 89
imp 762 850
imp 13225 13226
spec 13170 127 5698
spec 13227 1 13228
spec 107 276 5698
mp 13221 13229 13230
mp 1299 13231 5698
mp 850 13217 13232
intro 13233
mp 796 5698 5698
intro 13235
intro 13236
mp 1300 5698 13237
intro 13238
dne 13239
mp 796 13234 13240
intro 13241
mp 1299 5698 5698
intro 13243
intro 13244
mp 1300 5698 13245
intro 13246
dne 13247
mp 1299 13242 13248
intro 13249
mp 1301 5698 5698
intro 13251
intro 13252
mp 1303 5698 13253
intro 13254
dne 13255
mp 1301 13250 13256
intro 13257
mp 1284 5698 5698
intro 13259
intro 13260
mp 1303 5698 13261
intro 13262
dne 13263
mp 1284 13258 13264
intro 13265
mp 1304 13266 5698
mp 13122 5698 13267
intro 13268
gen 13269
mp 1306 5698 13270
intro 13271
dne 13272
mp 3712 5698 13273
intro 13274
gen 13275
mp 1309 13108 13276
intro 13277
dne 13278
intro 13279
intro 13280
gen 13281
intro 13282
gen 13283
mp 12751 12876 13284
gen 13285
gen 13286
mp 4205 12739 13287
intro 13288
spec 3979 1 5698
spec 3978 1 13290
mp 3966 13291 5698
spec 92 1 5698
mp 92 13292 13293
intro 13294
spec 3971 1 5698
mp 3967 5698 5698
intro 13297
intro 13298
mp 3970 13296 13299
intro 13300
dne 13301
spec 3676 1 5698
mp 3673 5698 5698
intro 13304
intro 13305
mp 3675 13303 13306
intro 13307
dne 13308
mp 3671 13309 5698
mp 3669 13302 13310
mp 3966 13295 13311
intro 13312
mp 4179 5698 13313
mp 3672 5698 5698
intro 13315
intro 13316
mp 3675 13303 13317
intro 13318
dne 13319
mp 3968 5698 5698
intro 13321
intro 13322
mp 3970 13296 13323
intro 13324
dne 13325
= 371 51
imp 13327 89
mp 842 5698 5698
intro 13329
intro 13330
mp 844 5698 13331
intro 13332
dne 13333
spec 841 371 13334
spec 3497 1 5698
mp 3493 5698 5698
intro 13337
intro 13338
mp 3496 13336 13339
intro 13340
dne 13341
mp 3487 13342 5698
mp 3492 13335 13343
= 51 371
= 51 1
imp 13346 89
imp 833 13347
spec 204 51 5698
spec 13348 371 13349
mp 4168 5698 5698
intro 13351
intro 13352
mp 4177 5698 13353
intro 13354
dne 13355
mp 4168 13350 13356
subst 846 371 51 5698 12860
mp 13345 13357 13358
intro 13359
mp 13328 13344 13360
subst 846 371 1 13361 12860
mp 846 5698 13362
intro 13363
mp 3669 13302 13364
mp 3966 13326 13365
mp 3669 13320 13366
intro 13367
mp 4180 13314 13368
intro 13369
intro 13370
gen 13371
mp 4185 13289 13372
intro 13373
= 8 51
imp 13375 89
all 13376
imp 13377 89
imp 4172 89
imp 13378 13379
imp 833 13380
all 13381
+ 3311 1
* 371 371
= 13383 13384
imp 13385 89
all 13386
imp 13387 89
= 13383 4001
imp 13389 89
all 13390
imp 13391 89
imp 219 13379
imp 833 13393
all 13394
imp 13395 4178
imp 13392 13396
imp 4168 13397
spec 4163 371 5698
spec 13398 51 13399
mp 4168 13400 12870
+ 3311 51
= 13402 13384
spec 13386 51 5698
= 13402 1
+ 51 6360
= 1 13384
= 13384 1
* 6359 6359
= 13409 1
+ 6359 6359
spec 6370 6359 6377
* 51 6359
+ 13413 13413
= 13414 1
+ 6359 13413
= 13416 6368
= 13413 1
+ 3987 3987
= 13419 1
+ 51 3987
= 13421 866
refl 13421
law 13423
subst 13422 3987 51 6424 13424
+ 1 3987
= 13419 13426
refl 13419
law 13428
subst 13427 3987 51 6424 13429
subst 13420 13421 6359 13425 13430
* 51 866
+ 3987 55
= 13432 13433
* 51 8
+ 373 55
= 13435 13436
all 13437
spec 74 51 5698
spec 13438 51 13439
spec 13434 51 13440
subst 13418 13419 6359 13431 13441
refl 13416
law 13443
subst 13417 13413 6359 13442 13444
+ 1 13413
= 13414 13446
refl 13414
law 13448
subst 13447 13413 6359 13442 13449
subst 13415 13416 13411 13445 13450
* 6359 1
+ 55 55
= 13452 13453
* 6371 1
+ 55 59
= 13455 13456
all 13457
spec 80 51 5698
spec 13458 51 13459
spec 13454 6359 13460
subst 13410 13414 13411 13451 13461
subst 13410 13411 13406 13412 13462
* 6359 371
= 13464 13452
refl 13464
law 13466
subst 13465 371 6359 6409 13467
* 1 371
= 13384 13469
refl 13384
law 13471
subst 13470 371 6359 6409 13472
subst 13408 13464 13409 13468 13473
subst 13408 13409 13406 13463 13474
subst 13407 13384 13406 13475 13472
+ 6360 51
= 13477 1
+ 51 6367
= 13479 866
refl 13479
law 13481
subst 13480 6367 6360 6378 13482
+ 6360 1
+ 51 6368
= 13484 13485
spec 6375 6359 6376
spec 13486 51 13487
subst 13478 13479 13406 13483 13488
+ 1 51
= 13402 13490
refl 13402
law 13492
subst 13491 3311 6360 6414 13493
subst 13405 13477 13406 13489 13494
subst 13405 13406 13384 13476 13495
mp 13403 13404 13496
intro 13497
mp 13388 13401 13498
= 372 51
imp 13500 89
all 13501
imp 13502 89
spec 196 51 5698
imp 123 833
imp 908 13505
all 13506
spec 140 371 5698
spec 13507 1 13508
spec 13506 51 13509
mp 833 13510 5698
mp 13378 13511 5698
mp 13503 13504 13512
intro 13513
intro 13514
intro 13515
gen 13516
mp 13382 13499 13517
mp 4178 13374 13518
intro 13519
= 4007 142
imp 13521 89
all 13522
imp 13523 89
= 254 4001
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
imp 13524 13529
imp 13530 89
imp 13531 123
all 13532
imp 13533 4156
imp 833 13534
all 13535
imp 13536 89
imp 908 13537
imp 13538 89
imp 919 13539
imp 13539 919
imp 13541 89
imp 13540 13542
spec 4154 5 5698
mp 13541 5698 5698
intro 13545
intro 13546
mp 13543 13544 13547
intro 13548
dne 13549
mp 908 5698 5698
imp 1618 89
imp 1481 13552
imp 833 13553
spec 13554 1 5698
mp 833 13555 5698
= 388 5
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
imp 13561 1481
spec 3997 5 5698
spec 13562 1 13563
imp 13531 89
all 13565
spec 4047 17 5698
= 254 142
imp 13568 89
all 13569
imp 13570 89
spec 196 127 5698
* 276 276
+ 13573 1
= 13574 142
imp 13575 89
all 13576
imp 13577 89
= 254 13573
imp 13579 89
all 13580
imp 13581 89
* 253 253
= 3339 13583
imp 13584 89
all 13585
imp 13586 89
+ 13583 1
= 13588 5
imp 13589 89
all 13590
imp 13591 89
= 3339 5
imp 13593 89
all 13594
imp 13595 89
imp 13592 13596
imp 13587 13597
= 4210 17
imp 13599 89
all 13600
imp 13601 89
= 4210 5
imp 13603 89
all 13604
imp 13605 89
imp 123 13606
imp 13602 13607
all 13608
* 183 183
spec 140 276 5698
spec 13609 13610 13611
spec 13598 127 13612
mp 13582 13613 5698
= 13574 1496
imp 13615 89
all 13616
imp 13617 89
= 13588 495
imp 13619 89
all 13620
imp 13621 89
= 4121 5
imp 13623 89
all 13624
imp 13625 89
imp 13626 13592
imp 13622 13627
* 256 256
+ 13629 1
= 13630 17
imp 13631 89
all 13632
imp 13633 89
= 13630 5
imp 13635 89
all 13636
imp 13637 89
imp 123 13638
imp 13634 13639
all 13640
* 1 1
spec 140 13610 5698
spec 13641 13642 13643
spec 13628 127 13644
= 254 17
imp 13646 89
all 13647
imp 13648 89
= 254 5
imp 13650 89
all 13651
imp 13652 89
= 13588 69
imp 13654 89
all 13655
imp 13656 89
imp 13653 13657
imp 13649 13658
= 3339 127
imp 13660 89
all 13661
imp 13662 89
* 256 17
+ 13664 1
= 13665 163
imp 13666 89
all 13667
imp 13668 89
imp 123 13669
imp 13663 13670
all 13671
= 4210 127
imp 13673 89
all 13674
imp 13675 89
* 654 17
+ 13677 1
= 13678 163
imp 13679 89
all 13680
imp 13681 89
imp 123 13682
imp 13676 13683
all 13684
all 13685
spec 172 183 5698
spec 13686 1 13687
spec 13672 183 13688
spec 13659 1 13689
= 388 17
imp 13691 89
all 13692
imp 13693 89
imp 136 13653
imp 4064 13695
= 3339 17
imp 13697 89
all 13698
imp 13699 89
imp 123 13596
imp 13700 13701
all 13702
spec 140 183 5698
spec 13703 5 13704
spec 13696 1 13705
mp 13694 13706 5698
= 4007 255
imp 13708 89
all 13709
imp 13710 89
= 3339 4001
imp 13712 89
all 13713
imp 13714 89
imp 13715 89
imp 13711 13716
imp 13717 89
imp 13718 136
spec 13719 1 5698
mp 13531 13720 5698
mp 123 13707 13721
mp 13560 13690 13722
mp 13560 13723 13722
mp 13618 13645 13724
mp 13524 5698 5698
intro 13726
intro 13727
mp 13530 5698 13728
intro 13729
dne 13730
mp 13524 13725 13731
mp 13578 13614 13732
mp 13571 13572 13733
mp 89 5698 13734
intro 13735
gen 13736
mp 13566 13567 13737
intro 13738
dne 13739
intro 13740
mp 3995 13564 13741
mp 219 13556 13742
mp 912 13743 5698
intro 13744
intro 13745
intro 13746
gen 13747
mp 13536 13551 13748
intro 13749
mp 13539 13550 13750
intro 13751
intro 13752
intro 13753
gen 13754
gen 13755
mp 4164 13520 13756
intro 13757
mp 833 5698 5698
intro 13759
intro 13760
mp 844 5698 13761
intro 13762
dne 13763
mp 833 5698 13764
imp 4136 89
all 13766
spec 4047 5 5698
imp 13560 4050
imp 2424 13769
imp 2165 13770
spec 4059 5 5698
spec 13771 17 13772
mp 3623 13773 5698
mp 908 13774 5698
= 388 183
imp 13776 89
all 13777
imp 13778 89
imp 201 13560
imp 13779 13780
imp 123 13653
imp 13649 13782
all 13783
spec 140 6 5698
spec 13784 208 13785
spec 13781 17 13786
= 388 6
imp 13788 89
all 13789
imp 13790 89
imp 136 13791
spec 190 5 5698
spec 13792 1 13793
imp 13531 136
spec 13795 1 5698
mp 4136 13796 5698
mp 123 13794 13797
mp 188 13787 13798
imp 13531 1093
spec 4089 17 5698
mp 2424 5698 5698
intro 13802
intro 13803
mp 2429 5698 13804
intro 13805
dne 13806
mp 2424 13801 13807
spec 13800 1 13808
mp 4136 13809 5698
mp 1129 13799 13810
mp 858 13775 13811
mp 2430 13812 5698
mp 89 5698 13813
intro 13814
gen 13815
mp 13767 13768 13816
intro 13817
dne 13818
intro 13819
intro 13820
intro 13821
gen 13822
mp 4146 13765 13823
intro 13824
intro 13825
mp 4150 5698 13826
spec 4119 1 5698
mp 833 13828 5698
mp 4050 13829 5698
imp 13718 123
all 13831
imp 13832 13552
imp 833 13833
spec 13834 1 5698
imp 13347 833
imp 870 13836
spec 225 51 5698
spec 13837 1 13838
= 0 1
imp 13840 89
imp 13841 870
imp 112 13842
spec 225 0 5698
spec 13843 1 13844
spec 112 1 5698
mp 112 13845 13846
spec 4107 1 5698
spec 4106 17 13848
= 64 17
spec 910 5 5698
= 9669 1
refl 59
law 13853
subst 3929 59 64 9691 13854
subst 13852 59 17 5698 13855
mp 13850 13851 13856
intro 13857
mp 912 13849 13858
= 0 17
imp 870 13841
spec 204 0 5698
spec 13861 17 13862
imp 833 870
imp 1145 13864
imp 123 870
imp 1458 13866
all 13867
spec 140 51 5698
spec 13868 371 13869
spec 13865 17 13870
spec 117 51 5698
mp 1145 13871 13872
mp 2424 13873 5698
mp 1089 13863 13874
subst 2099 17 0 5698 6205
mp 13860 13875 13876
intro 13877
mp 2323 13859 13878
refl 0
law 13880
subst 206 0 1 5698 13881
mp 206 13879 13882
intro 13883
mp 13841 13847 13884
mp 870 13839 13885
imp 13560 1073
spec 204 5 5698
spec 13887 17 13888
mp 858 13889 5698
= 70 17
subst 839 1 51 5698 6333
spec 53 5 5698
subst 13891 51 1 13892 13893
subst 3929 59 5 13894 13854
subst 1072 59 17 5698 13895
mp 2272 13890 13896
intro 13897
refl 51
law 13899
subst 466 51 1 5698 13900
mp 466 13898 13901
intro 13902
mp 13347 13886 13903
mp 833 13835 13904
= 4121 142
imp 13906 89
all 13907
imp 13908 89
* 127 127
+ 13910 1
= 13911 255
imp 13912 89
all 13913
imp 13914 89
imp 13915 13719
= 4121 653
imp 13917 89
all 13918
imp 13919 89
= 4007 653
imp 13921 89
all 13922
imp 13923 89
= 4210 4001
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 13924 13929
imp 13930 89
imp 13931 123
imp 13920 13932
all 13933
spec 4140 127 5698
spec 13934 5 13935
spec 13916 1 13936
all 1097
imp 13938 89
= 4121 1094
imp 13940 89
all 13941
imp 13942 89
= 13911 1060
imp 13944 89
all 13945
imp 13946 89
+ 1060 1
= 13948 5
imp 13949 89
all 13950
imp 13951 89
= 13911 5
imp 13953 89
all 13954
imp 13955 89
imp 13952 13956
imp 13947 13957
* 142 142
+ 13959 1
= 13960 17
imp 13961 89
all 13962
imp 13963 89
= 13960 5
imp 13965 89
all 13966
imp 13967 89
imp 123 13968
imp 13964 13969
all 13970
spec 140 1496 5698
spec 13971 69 13972
spec 13958 127 13973
= 25 17
imp 13975 89
all 13976
imp 13977 89
= 128 142
imp 13979 89
all 13980
imp 13981 89
= 13911 926
imp 13983 89
all 13984
imp 13985 89
imp 136 13986
imp 13982 13987
= 143 255
imp 13989 89
all 13990
imp 13991 89
= 162 1426
imp 13993 89
all 13994
imp 13995 89
imp 123 13996
imp 13992 13997
all 13998
+ 255 1
= 14000 127
imp 14001 89
all 14002
imp 14003 89
* 255 17
+ 14005 1
= 14006 163
imp 14007 89
all 14008
imp 14009 89
imp 123 14010
imp 14004 14011
all 14012
all 14013
spec 172 5 5698
spec 14014 17 14015
spec 13999 5 14016
spec 13988 5 14017
imp 132 89
imp 1680 89
imp 14020 1519
spec 221 17 5698
spec 14021 5 14022
mp 14019 14023 5698
mp 1530 14018 14024
spec 107 5 5698
mp 13978 14025 14026
mp 13943 13974 14027
= 69 127
= 1094 1
imp 14030 13952
spec 125 69 5698
spec 14031 127 14032
mp 14029 14033 5698
mp 13939 14028 14034
mp 13909 13937 14035
mp 13531 14036 5698
intro 14037
gen 14038
mp 13533 13905 14039
mp 912 14040 13858
mp 89 5698 14041
intro 14042
all 13795
spec 13834 5 5698
mp 908 14045 5698
= 13911 142
imp 14047 89
all 14048
imp 14049 89
= 13960 255
imp 14051 89
all 14052
imp 14053 89
imp 13718 1680
imp 14054 14055
spec 13934 17 13935
spec 14056 1 14057
= 13911 1094
imp 14059 89
all 14060
imp 14061 89
= 13960 1060
imp 14063 89
all 14064
imp 14065 89
imp 13952 13968
imp 14066 14067
* 255 255
+ 14069 1
= 14070 17
imp 14071 89
all 14072
imp 14073 89
= 14070 5
imp 14075 89
all 14076
imp 14077 89
imp 123 14078
imp 14074 14079
all 14080
spec 140 495 5698
spec 14081 69 14082
spec 14068 127 14083
= 128 127
imp 14085 89
all 14086
imp 14087 89
= 143 142
imp 14089 89
all 14090
imp 14091 89
= 13960 926
imp 14093 89
all 14094
imp 14095 89
imp 1680 14096
imp 14092 14097
= 14000 255
imp 14099 89
all 14100
imp 14101 89
= 14006 1426
imp 14103 89
all 14104
imp 14105 89
imp 123 14106
imp 14102 14107
all 14108
+ 653 1
= 14110 127
imp 14111 89
all 14112
imp 14113 89
* 653 17
+ 14115 1
= 14116 163
imp 14117 89
all 14118
imp 14119 89
imp 123 14120
imp 14114 14121
all 14122
all 14123
spec 172 17 5698
spec 14124 17 14125
spec 14109 17 14126
spec 14098 5 14127
spec 107 17 5698
mp 14088 14128 14129
mp 132 14130 5698
mp 14062 14084 14131
mp 13939 14132 14034
mp 14050 14058 14133
mp 13531 14134 5698
intro 14135
gen 14136
mp 14044 14046 14137
mp 3623 14138 5698
mp 89 5698 14139
intro 14140
mp 215 14043 14141
intro 14142
dne 14143
mp 89 5698 14144
intro 14145
gen 14146
mp 836 5698 14147
intro 14148
dne 14149
intro 14150
mp 249 5698 5698
intro 14152
intro 14153
mp 4110 5698 14154
intro 14155
dne 14156
mp 249 14151 14157
intro 14158
mp 4110 5698 13761
intro 14160
dne 14161
mp 833 14159 14162
intro 14163
mp 4111 5698 5698
intro 14165
intro 14166
mp 4113 5698 14167
intro 14168
dne 14169
mp 4111 14164 14170
intro 14171
mp 837 5698 5698
intro 14173
intro 14174
mp 4113 5698 14175
intro 14176
dne 14177
mp 837 14172 14178
intro 14179
mp 4114 14180 5698
mp 89 5698 14181
intro 14182
gen 14183
mp 4116 13830 14184
intro 14185
dne 14186
intro 14187
dne 14188
intro 14189
mp 4146 5698 5698
intro 14191
intro 14192
mp 4148 5698 14193
intro 14194
dne 14195
mp 4146 14190 14196
intro 14197
mp 4148 5698 13761
intro 14199
dne 14200
mp 833 14198 14201
intro 14202
mp 4149 14203 5698
intro 14204
mp 4151 13827 14205
intro 14206
gen 14207
mp 4155 13758 14208
intro 14209
spec 3997 1 5698
spec 3996 5 14211
= 388 127
imp 14213 89
all 14214
imp 14215 89
spec 196 17 5698
+ 4001 1
= 14218 127
imp 14219 89
all 14220
imp 14221 89
= 254 13610
imp 14223 89
all 14224
imp 14225 89
+ 13610 1
= 14227 5
imp 14228 89
all 14229
imp 14230 89
imp 14231 13653
imp 14226 14232
* 208 208
spec 13703 14234 13704
spec 14233 17 14235
mp 4133 5698 5698
intro 14237
intro 14238
mp 4135 5698 14239
intro 14240
dne 14241
mp 4133 14236 14242
= 14218 495
imp 14244 89
all 14245
imp 14246 89
= 14227 13910
imp 14248 89
all 14249
imp 14250 89
imp 13956 14231
imp 14251 14252
= 13574 17
imp 14254 89
all 14255
imp 14256 89
= 13574 5
imp 14258 89
all 14259
imp 14260 89
imp 123 14261
imp 14257 14262
all 14263
spec 140 14234 5698
spec 14264 1496 14265
spec 14253 17 14266
= 14227 163
imp 14268 89
all 14269
imp 14270 89
imp 201 14271
imp 858 14272
= 388 142
imp 14274 89
all 14275
imp 14276 89
* 276 17
+ 14278 1
= 14279 926
imp 14280 89
all 14281
imp 14282 89
imp 123 14283
imp 14277 14284
all 14285
* 253 17
+ 14287 1
= 14288 163
imp 14289 89
all 14290
imp 14291 89
imp 123 14292
imp 4064 14293
all 14294
all 14295
spec 172 208 5698
spec 14296 5 14297
spec 14286 208 14298
spec 14273 5 14299
mp 249 14300 5698
mp 249 14301 5698
mp 14247 14267 14302
mp 4125 14303 5698
mp 14222 14243 14304
mp 14216 14217 14305
intro 14306
mp 4109 14212 14307
intro 14308
intro 14309
gen 14310
gen 14311
gen 14312
mp 4141 14210 14313
intro 14314
spec 4102 1 5698
mp 833 14316 5698
mp 4050 14317 5698
imp 1129 89
imp 833 14319
imp 14320 89
imp 14321 89
imp 912 14322
imp 14323 89
imp 14324 89
all 14325
imp 14326 89
spec 14325 1 5698
spec 4106 5 13848
mp 837 14329 5698
= 0 5
spec 13861 5 13862
spec 13865 5 13870
mp 1145 14333 13872
mp 908 14334 5698
mp 1458 14332 14335
subst 913 5 0 5698 6309
mp 14331 14336 14337
intro 14338
mp 4104 14330 14339
mp 206 14340 13882
intro 14341
mp 13841 13847 14342
mp 870 13839 14343
mp 466 5698 13901
intro 14345
mp 13347 14344 14346
mp 833 5698 14347
spec 225 1 5698
spec 224 5 14349
spec 884 1 5698
spec 883 5 14351
mp 837 14352 5698
mp 4104 14353 14339
mp 219 14350 14354
mp 4091 14355 5698
mp 249 14348 14356
intro 14357
mp 4111 14173 14358
intro 14359
mp 4114 14328 14360
intro 14361
intro 14362
mp 4091 5698 5698
intro 14364
intro 14365
mp 4093 5698 14366
intro 14367
dne 14368
mp 4091 14363 14369
intro 14370
mp 838 5698 5698
intro 14372
intro 14373
mp 4093 5698 14374
intro 14375
dne 14376
mp 838 14371 14377
intro 14378
mp 4094 5698 5698
intro 14380
intro 14381
mp 4096 5698 14382
intro 14383
dne 14384
mp 4094 14379 14385
intro 14386
mp 4096 5698 14175
intro 14388
dne 14389
mp 837 14387 14390
intro 14391
mp 4097 14392 5698
mp 14327 5698 14393
intro 14394
gen 14395
mp 4099 14318 14396
intro 14397
dne 14398
intro 14399
intro 14400
gen 14401
mp 4120 14315 14402
intro 14403
spec 890 1 5698
subst 837 5 0 5698 5698
mp 889 14405 14406
mp 206 5698 14407
intro 14408
intro 14409
intro 14410
gen 14411
gen 14412
mp 4108 14404 14413
intro 14414
imp 913 89
imp 14416 89
imp 838 14417
imp 14418 89
imp 14419 89
imp 912 14420
imp 14421 89
imp 14422 89
all 14423
imp 14424 89
spec 14423 1 5698
mp 4091 14372 5698
intro 14427
mp 4094 14173 14428
intro 14429
mp 4097 14426 14430
intro 14431
mp 14425 5698 14432
intro 14433
dne 14434
intro 14435
intro 14436
gen 14437
mp 842 13759 14438
intro 14439
mp 845 5698 14440
intro 14441
dne 14442
intro 14443
intro 14444
gen 14445
mp 4103 14415 14446
intro 14447
imp 4136 1129
imp 2424 14449
spec 4086 5 5698
spec 14450 1 14451
mp 908 14452 5698
mp 4026 14453 5698
intro 14454
gen 14455
intro 14456
gen 14457
mp 4090 14448 14458
intro 14459
imp 1485 1129
spec 251 5 5698
spec 14461 1 14462
= 184 17
imp 14464 89
all 14465
imp 14466 89
spec 196 5 5698
= 4121 17
imp 14469 89
all 14470
imp 14471 89
= 184 495
imp 14473 89
all 14474
imp 14475 89
= 388 13910
imp 14477 89
all 14478
imp 14479 89
imp 13956 13560
imp 14480 14481
spec 13784 1496 13785
spec 14482 5 14483
spec 4082 5 5698
mp 908 14485 5698
mp 14476 14484 14486
= 4121 1496
imp 14488 89
all 14489
imp 14490 89
= 13911 495
imp 14492 89
all 14493
imp 14494 89
imp 13626 13956
imp 14495 14496
spec 13971 13642 13972
spec 14497 5 14498
= 13911 69
imp 14500 89
all 14501
imp 14502 89
imp 136 14503
imp 132 14504
spec 14014 1 14015
spec 170 5 14506
spec 14505 1 14507
mp 123 14508 5698
mp 123 14509 5698
mp 14491 14499 14510
mp 4019 5698 5698
intro 14512
intro 14513
mp 4025 5698 14514
intro 14515
dne 14516
mp 4019 14511 14517
mp 14472 14487 14518
mp 14467 14468 14519
intro 14520
mp 215 14463 14521
intro 14522
intro 14523
gen 14524
gen 14525
mp 4087 14460 14526
intro 14527
+ 374 1
= 14529 1496
imp 14530 89
all 14531
imp 14532 89
= 7 374
imp 14534 89
all 14535
imp 14536 89
* 51 17
s 14538
= 184 14539
imp 14540 89
all 14541
imp 14542 89
+ 14539 1
= 14544 5
imp 14545 89
all 14546
imp 14547 89
imp 14548 201
imp 14543 14549
imp 123 13560
imp 13694 14551
all 14552
s 55
spec 140 208 5698
spec 14553 14554 14555
spec 14550 13642 14556
= 208 14554
= 6 1
imp 14559 201
spec 125 208 5698
spec 14560 14554 14561
= 1 374
= 374 1
spec 15 1 5698
spec 14 51 14565
+ 5 51
= 1 14567
= 14567 1
s 12862
+ 5 0
s 14571
= 14572 208
add0 1
law 14574
refl 14570
law 14576
subst 14573 12862 1 14575 14577
addS 1 0
law 14579
subst 14569 14570 208 14578 14580
refl 13490
law 14582
subst 14568 13490 208 14581 14583
= 374 208
spec 56 1 5698
refl 14554
law 14587
subst 14585 55 1 14586 14588
subst 14564 208 13490 14584 14589
subst 14564 13490 866 14566 14590
subst 14563 14554 866 14591 14588
subst 14559 13490 866 14566 14584
subst 14559 866 14554 14592 14593
mp 14558 14562 14594
mp 14537 14557 14595
= 14544 495
imp 14597 89
all 14598
imp 14599 89
imp 13626 14548
imp 14600 14601
* 51 127
s 14603
+ 14604 1
= 14605 17
imp 14606 89
all 14607
imp 14608 89
= 14605 5
imp 14610 89
all 14611
imp 14612 89
imp 123 14613
imp 14609 14614
all 14615
spec 140 14554 5698
spec 14616 13642 14617
spec 14602 13642 14618
= 14544 69
imp 14620 89
all 14621
imp 14622 89
imp 123 14623
imp 1458 14624
imp 908 14625
= 14544 163
imp 14627 89
all 14628
imp 14629 89
imp 123 14630
imp 1458 14631
imp 2424 14632
all 14633
all 14634
spec 4076 51 5698
spec 14635 1 14636
spec 14634 1 14637
spec 14626 1 14638
mp 833 14639 5698
spec 13865 1 13870
mp 1145 14641 13872
mp 833 14642 5698
mp 870 14640 14643
spec 107 1 5698
mp 107 14644 14645
mp 14533 14619 14646
= 13642 13642
= 1496 1
imp 14649 13626
spec 125 13642 5698
spec 14650 13642 14651
refl 13642
law 14653
mp 14648 14652 14654
mp 4011 14647 14655
mp 14533 14596 14656
intro 14657
gen 14658
mp 4083 14528 14659
intro 14660
= 4066 14287
imp 14662 89
all 14663
imp 14664 89
s 2067
+ 14666 1
* 256 127
= 14667 14668
imp 14669 89
all 14670
imp 14671 89
+ 14668 1
= 14673 5
imp 14674 89
all 14675
imp 14676 89
= 14667 5
imp 14678 89
all 14679
imp 14680 89
imp 14677 14681
imp 14672 14682
* 653 142
s 14684
+ 14685 1
= 14686 17
imp 14687 89
all 14688
imp 14689 89
= 14686 5
imp 14691 89
all 14692
imp 14693 89
imp 123 14694
imp 14690 14695
all 14696
s 163
spec 140 14698 5698
spec 14697 4403 14699
spec 14683 70 14700
+ 161 51
+ 14702 1
= 14703 14287
imp 14704 89
all 14705
imp 14706 89
= 4066 14702
imp 14708 89
all 14709
imp 14710 89
+ 2067 51
= 14667 14712
imp 14713 89
all 14714
imp 14715 89
+ 14712 1
= 14717 5
imp 14718 89
all 14719
imp 14720 89
imp 14721 14681
imp 14716 14722
+ 163 51
spec 14697 14724 14699
spec 14723 4403 14725
= 14698 14724
= 4065 1
imp 14728 14681
spec 125 14698 5698
spec 14729 14724 14730
* 5 127
+ 51 14732
= 1 14702
= 14702 1
+ 14732 51
+ 2031 1
+ 1 2031
= 14737 14738
spec 15 14732 5698
spec 14739 51 14740
= 14702 13490
* 1 142
= 928 14743
spec 66 127 5698
spec 14744 5 14745
refl 14724
law 14747
subst 14742 163 14732 14746 14748
subst 14735 14736 14733 14741 14749
subst 14734 14724 14733 14750 14748
s 14732
+ 2031 51
= 1 14753
= 14753 1
+ 14732 0
s 14756
+ 2031 0
s 14758
= 14759 208
add0 14732
law 14761
refl 14757
law 14763
subst 14760 14756 14732 14762 14764
addS 14732 0
law 14766
subst 14755 14757 14752 14765 14767
refl 14736
law 14769
subst 14754 14736 14752 14768 14770
= 4065 208
refl 14698
law 14773
subst 14772 163 14732 14746 14774
subst 14728 14752 14736 14771 14775
subst 14728 14736 14733 14741 14776
subst 14728 14733 14724 14751 14777
mp 14727 14731 14778
mp 14711 14726 14779
+ 161 17
+ 14781 1
= 14782 14287
imp 14783 89
all 14784
imp 14785 89
= 14703 14781
imp 14787 89
all 14788
imp 14789 89
+ 2067 127
= 14717 14791
imp 14792 89
all 14793
imp 14794 89
+ 14791 1
= 14796 5
imp 14797 89
all 14798
imp 14799 89
imp 14800 14721
imp 14795 14801
+ 14684 51
+ 14803 1
= 14804 17
imp 14805 89
all 14806
imp 14807 89
= 14804 5
imp 14809 89
all 14810
imp 14811 89
imp 123 14812
imp 14808 14813
all 14814
+ 163 5
spec 140 14724 5698
spec 14815 14816 14817
spec 14802 4403 14818
= 162 161
imp 14820 89
all 14821
imp 14822 89
+ 2067 1
= 14824 2067
imp 14825 89
all 14826
imp 14827 89
+ 2067 5
= 14717 14829
imp 14830 89
all 14831
imp 14832 89
imp 870 14833
imp 14828 14834
+ 14684 1
= 14836 14684
imp 14837 89
all 14838
imp 14839 89
+ 14684 17
+ 14841 1
+ 14684 5
= 14842 14843
imp 14844 89
all 14845
imp 14846 89
imp 123 14847
imp 14840 14848
all 14849
* 405 255
+ 14851 1
= 14852 127
imp 14853 89
all 14854
imp 14855 89
+ 14851 17
+ 14857 1
= 14858 150
imp 14859 89
all 14860
imp 14861 89
imp 123 14862
imp 14856 14863
all 14864
all 14865
spec 159 163 5698
spec 14866 163 14867
spec 14850 51 14868
spec 14835 5 14869
spec 107 163 5698
mp 14823 14870 14871
mp 1458 14872 5698
mp 14790 14819 14873
= 14816 4403
= 14781 1
imp 14876 14800
spec 125 14816 5698
spec 14877 4403 14878
+ 5 14732
= 1 14287
= 14287 1
+ 51 127
* 14883 5
+ 51 142
* 14885 17
= 14886 1
+ 373 163
+ 14538 161
= 14889 1
+ 5 163
+ 17 161
= 14892 25
refl 14891
law 14894
subst 14893 163 14732 14746 14895
+ 1 161
= 14889 14897
spec 56 5 5698
refl 14888
law 14900
subst 14898 373 5 14899 14901
subst 14890 14891 14880 14896 14902
* 14885 1
+ 55 928
= 14904 14905
spec 13458 127 13459
spec 14906 5 14907
subst 14887 14888 14880 14903 14908
= 14287 9688
= 253 1
+ 127 51
+ 1 142
= 143 14913
spec 15 127 5698
spec 14914 51 14915
+ 142 51
= 1 14917
= 14917 1
+ 127 0
s 14920
+ 142 0
s 14922
= 14923 208
add0 127
law 14925
refl 14921
law 14927
subst 14924 14920 127 14926 14928
addS 127 0
law 14930
subst 14919 14921 276 14929 14931
refl 14912
law 14933
subst 14918 14912 276 14932 14934
subst 14911 14912 14883 14916 14935
refl 4403
law 14937
subst 14910 276 14883 14936 14938
subst 14882 14884 14880 14909 14939
subst 14881 4403 14880 14940 14938
+ 14732 5
spec 14739 5 14740
= 14781 42
refl 14816
law 14945
subst 14944 163 14732 14746 14946
subst 14876 14942 14880 14943 14947
subst 14876 14880 4403 14941 14948
mp 14875 14879 14949
mp 14786 14874 14950
mp 14707 14780 14951
mp 14665 14701 14952
= 3339 142
imp 14954 89
all 14955
imp 14956 89
= 14673 926
imp 14958 89
all 14959
imp 14960 89
imp 136 14961
imp 14957 14962
= 4210 255
imp 14964 89
all 14965
imp 14966 89
= 13678 1426
imp 14968 89
all 14969
imp 14970 89
imp 123 14971
imp 14967 14972
all 14973
= 8437 127
imp 14975 89
all 14976
imp 14977 89
* 4211 17
+ 14979 1
= 14980 163
imp 14981 89
all 14982
imp 14983 89
imp 123 14984
imp 14978 14985
all 14986
all 14987
spec 172 276 5698
spec 14988 17 14989
spec 14974 5 14990
spec 14963 1 14991
mp 4064 14992 5698
mp 123 14993 5698
mp 14292 14953 14994
intro 14995
intro 14996
intro 14997
gen 14998
gen 14999
gen 15000
gen 15001
mp 4077 14661 15002
intro 15003
imp 1182 89
imp 1073 4050
imp 15005 15006
imp 2165 15007
spec 4054 5 5698
spec 15008 1 15009
mp 881 15010 5698
= 51 5
spec 13348 5 13349
mp 908 15013 5698
subst 913 5 51 5698 6309
mp 15012 15014 15015
intro 15016
mp 4049 15011 15017
spec 13887 1 13888
mp 201 15019 5698
mp 202 15018 15020
intro 15021
intro 15022
intro 15023
gen 15024
gen 15025
mp 4060 15004 15026
intro 15027
spec 841 5 13334
mp 881 15029 5698
mp 4049 15030 5698
mp 119 5698 15031
intro 15032
intro 15033
intro 15034
intro 15035
gen 15036
gen 15037
mp 4055 15028 15038
intro 15039
= 4007 183
imp 15041 89
all 15042
imp 15043 89
+ 2448 1
= 15045 4001
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
imp 15044 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 4047 15055
all 15056
= 4007 0
imp 15058 89
all 15059
imp 15060 89
= 866 4001
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
imp 15061 15066
imp 15067 89
imp 15068 89
all 15069
imp 15070 89
ind 4047
spec 15069 0 5698
mp 3994 15073 5698
intro 15074
mp 15071 15072 15075
= 4007 253
imp 15077 89
all 15078
imp 15079 89
+ 558 1
= 15081 4001
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
imp 15080 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
imp 4136 15091
spec 4043 5 5698
spec 15092 1 15093
mp 4026 15094 5698
mp 4041 5698 15095
intro 15096
gen 15097
mp 4046 5698 15098
intro 15099
dne 15100
intro 15101
gen 15102
mp 15057 15076 15103
mp 4048 15040 15104
intro 15105
= 14218 183
imp 15107 89
all 15108
imp 15109 89
s 6
* 15111 15111
= 15045 15112
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
imp 15110 15117
imp 15118 89
spec 4039 208 5698
* 2448 2448
= 7 15121
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
imp 14231 15126
imp 15127 89
= 8 13610
imp 15129 89
all 15130
imp 15131 89
= 4001 1
imp 15132 15133
imp 14231 15134
spec 229 14234 5698
spec 15135 6 15136
= 4031 5
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
= 8 276
imp 15143 89
all 15144
imp 15145 89
imp 15142 15146
spec 3997 6 5698
spec 15147 14234 15148
mp 15050 15149 5698
mp 15110 15137 15150
mp 4023 5698 5698
intro 15152
intro 15153
mp 4025 5698 15154
intro 15155
dne 15156
mp 4023 15151 15157
spec 4014 208 5698
subst 15128 14234 6 15158 15159
mp 15119 15120 15160
intro 15161
mp 4041 5698 15162
intro 15163
spec 4039 1 5698
= 25 183
imp 15166 89
all 15167
imp 15168 89
imp 136 13626
imp 4125 15170
= 13911 17
imp 15172 89
all 15173
imp 15174 89
imp 123 13956
imp 15175 15176
all 15177
spec 140 13642 5698
spec 15178 5 15179
spec 15171 6 15180
mp 4019 15181 14517
spec 117 5 5698
mp 15169 15182 15183
mp 15044 5698 15184
mp 15049 15185 5698
intro 15186
mp 15052 15165 15187
intro 15188
mp 4041 5698 15189
intro 15190
mp 15050 15164 15191
intro 15192
dne 15193
intro 15194
gen 15195
gen 15196
mp 4044 15106 15197
intro 15198
spec 107 13642 5698
mp 4011 5698 15200
spec 4005 1 5698
mp 4005 15201 15202
intro 15203
gen 15204
mp 4015 15199 15205
intro 15206
s 13642
+ 15208 1177
= 15209 14234
spec 4003 1177 5698
+ 5 5
+ 3999 15212
= 15213 1
+ 1 13642
+ 1 15215
+ 51 15216
= 1 4001
* 866 866
* 6371 6371
= 15220 1
+ 866 15215
spec 6375 1 6376
spec 6374 15215 15223
* 1 866
+ 13432 15225
* 51 6371
* 5 6371
+ 15227 15228
= 15229 1
+ 866 15225
+ 6371 15228
= 15232 6372
= 15228 1
+ 52 13642
* 5 51
+ 15236 1496
+ 1 1496
= 15237 15238
spec 53 1 5698
refl 15235
law 15241
subst 15239 52 1 15240 15242
* 5 866
+ 15236 59
= 15244 15245
spec 74 1 5698
spec 73 51 15247
spec 15246 1 15248
subst 15234 15235 15215 15243 15249
refl 15231
law 15251
subst 15233 15225 15215 15250 15252
+ 1 15228
= 15229 15254
= 15227 1
+ 3987 373
= 15257 1
+ 51 55
+ 51 373
= 15260 866
refl 15259
law 15262
subst 15261 55 1 14586 15263
+ 1 373
= 15257 15265
refl 13433
law 15267
subst 15266 3987 51 6424 15268
subst 15258 15259 866 15264 15269
spec 13434 1 13440
subst 15256 13433 866 15270 15271
refl 15226
law 15273
subst 15255 13432 866 15272 15274
subst 15230 15231 15222 15253 15275
spec 13458 1 13459
spec 13457 866 15277
subst 15221 15226 15222 15276 15278
subst 15221 15222 15217 15224 15279
* 866 208
* 6371 6
= 15282 13455
refl 15281
law 15284
subst 15283 208 866 14593 15285
* 1 6
= 4001 15287
refl 14234
law 15289
subst 15288 208 866 14593 15290
subst 15133 15281 15219 15286 15291
subst 15133 15219 15217 15280 15292
subst 15218 14234 15217 15293 15290
+ 51 13642
+ 15295 1177
+ 51 1496
+ 15297 15212
= 15298 1
+ 13642 1177
+ 51 15300
+ 1496 15212
+ 51 15302
= 15303 866
= 15302 1
+ 13642 1
+ 1 15306
+ 1496 5
+ 5 15308
= 15309 8
= 4007 15238
spec 15 13642 5698
spec 15311 1 15312
refl 15307
law 15314
subst 15310 15306 15215 15313 15315
+ 1496 8
+ 5 4007
= 15317 15318
+ 495 8
+ 5 4121
= 15320 15321
all 15322
spec 34 13642 5698
spec 15323 1 15324
spec 15319 1 15325
subst 15305 15307 15216 15316 15326
refl 15301
law 15328
subst 15304 15300 15216 15327 15329
+ 15297 1
+ 51 4007
= 15331 15332
spec 6375 13642 6376
spec 15333 1177 15334
subst 15299 15301 15217 15330 15335
+ 1 15212
= 15213 15337
= 3999 1
+ 13642 51
spec 15311 51 15312
+ 1496 51
= 1 15342
= 15342 1
+ 13642 0
s 15345
+ 1496 0
s 15347
= 15348 208
add0 13642
law 15350
refl 15346
law 15352
subst 15349 15345 13642 15351 15353
addS 13642 0
law 15355
subst 15344 15346 15208 15354 15356
refl 15340
law 15358
subst 15343 15340 15208 15357 15359
subst 15339 15340 15295 15341 15360
refl 15209
law 15362
subst 15338 15208 15295 15361 15363
subst 15214 15296 15217 15336 15364
subst 15214 15217 14234 15294 15365
mp 15210 15211 15366
intro 15367
gen 15368
mp 4006 15207 15369
intro 15370
imp 219 89
spec 251 1 5698
spec 250 5 15373
mp 15372 15374 5698
mp 201 5698 15375
intro 15376
dne 15377
intro 15378
gen 15379
gen 15380
mp 3998 15371 15381
intro 15382
+ 3981 0
= 15384 0
spec 3984 0 5698
= 15384 1
+ 0 0
add0 0
law 15389
= 15384 12862
mul0 0
law 15392
refl 15384
law 15394
subst 15391 3981 0 15393 15395
subst 15387 15388 0 15390 15396
mp 15385 15386 15397
intro 15398
mp 3986 5698 15399
= 6354 3987
spec 3989 0 5698
= 6354 1
= 1 3987
refl 3987
law 15405
subst 15404 3987 51 6424 15406
subst 15403 51 3987 15407 6356
mp 15401 15402 15408
intro 15409
mp 3991 15400 15410
intro 15411
mp 3994 15383 15412
intro 15413
spec 3974 1 5698
mp 3966 15415 5698
subst 837 5 371 5698 5698
mp 3492 15416 15417
intro 15418
intro 15419
intro 15420
gen 15421
gen 15422
mp 3980 15414 15423
intro 15424
mp 3966 13326 5698
mp 3494 5698 5698
intro 15427
intro 15428
mp 3496 13336 15429
intro 15430
dne 15431
mp 3492 15432 5698
mp 3487 15426 15433
intro 15434
intro 15435
gen 15436
mp 3975 15425 15437
intro 15438
= 1165 17
imp 15440 89
imp 1149 15441
imp 15442 89
imp 15443 89
all 15444
imp 15445 89
imp 1145 15446
imp 15447 89
imp 1163 15448
imp 15449 89
imp 15450 89
all 15451
spec 1946 1 5698
spec 1945 371 15453
= 17 3962
imp 15455 89
all 15456
imp 15457 89
imp 3710 89
all 15459
imp 3653 89
all 15461
imp 15462 89
spec 2134 5 5698
spec 15463 371 15464
= 127 3962
imp 15466 89
all 15467
imp 15468 89
= 17 3948
spec 15467 5 5698
+ 1150 51
= 1 15472
= 15472 1
= 3715 142
imp 15475 89
imp 1149 15476
imp 15477 89
imp 15478 89
all 15479
imp 15480 89
imp 1145 15481
imp 15482 89
imp 3713 15483
imp 15484 89
imp 13120 2851
imp 15485 15486
imp 1140 2911
= 3500 255
imp 15489 89
all 15490
imp 15491 89
imp 15492 89
imp 1149 15493
imp 15494 89
imp 1145 15495
imp 15496 89
imp 15488 15497
imp 15498 89
imp 15499 1166
imp 1972 15500
all 15501
= 1095 653
imp 15503 89
imp 1093 15504
imp 15505 89
imp 15506 89
all 15507
imp 15508 89
imp 1089 15509
imp 15510 89
imp 1085 15511
imp 15512 89
imp 1084 3810
= 2101 653
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
imp 1129 15519
imp 15520 89
imp 1089 15521
imp 15522 89
imp 15514 15523
imp 15524 89
= 1130 255
imp 15525 15526
imp 15513 15527
all 15528
all 15529
spec 2257 17 5698
spec 15530 371 15531
spec 15502 5 15532
spec 15487 1 15533
mp 2861 15534 5698
mp 3710 15535 5698
= 15472 1151
= 127 1177
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
imp 15542 13122
imp 13122 15542
imp 15544 89
imp 15543 15545
spec 3676 17 5698
mp 15543 5698 5698
intro 15548
intro 15549
mp 15546 15547 15550
intro 15551
dne 15552
mp 15542 15553 5698
spec 13121 1 15554
mp 3710 15555 5698
subst 839 1 51 15556 6333
refl 3948
law 15558
subst 15537 51 1 15557 15559
subst 15474 1165 17 15536 15560
subst 15473 3948 17 15561 15559
mp 15470 15471 15562
intro 15563
mp 15469 5698 15564
intro 15565
gen 15566
mp 15460 15465 15567
intro 15568
dne 15569
mp 15458 5698 15570
intro 15571
gen 15572
mp 15452 15454 15573
intro 15574
dne 15575
intro 15576
mp 3967 5698 15577
subst 913 5 3962 5698 6309
spec 3960 1 5698
subst 3669 3962 5 15579 15580
mp 1953 5698 15581
intro 15582
gen 15583
mp 3965 5698 15584
intro 15585
dne 15586
intro 15587
mp 3968 15578 15588
intro 15589
gen 15590
mp 3972 15439 15591
intro 15592
spec 3954 1 5698
imp 3959 3953
imp 3953 3959
imp 15596 89
imp 15595 15597
spec 3497 3962 5698
mp 15595 5698 5698
intro 15600
intro 15601
mp 15598 15599 15602
intro 15603
dne 15604
mp 3959 15605 5698
mp 3953 15594 15606
intro 15607
gen 15608
mp 3961 15593 15609
intro 15610
= 3488 15472
imp 15612 89
spec 3951 5 5698
spec 15613 1 15614
mp 3949 15615 5698
mp 89 5698 15616
intro 15617
gen 15618
mp 3951 5698 15619
intro 15620
dne 15621
intro 15622
gen 15623
mp 3955 15611 15624
intro 15625
s 15472
+ 15627 1
= 15628 15472
imp 15629 89
all 15630
imp 15631 89
spec 196 3948 5698
+ 15472 1
= 15634 15472
imp 15635 89
all 15636
imp 15637 89
+ 3714 51
s 15639
+ 15640 1
= 15641 15639
imp 15642 89
all 15643
imp 15644 89
+ 15639 1
= 15646 5
imp 15647 89
all 15648
imp 15649 89
= 15641 5
imp 15651 89
all 15652
imp 15653 89
imp 15650 15654
imp 15645 15655
+ 3023 51
s 15657
+ 15658 1
= 15659 17
imp 15660 89
all 15661
imp 15662 89
= 15659 5
imp 15664 89
all 15665
imp 15666 89
imp 123 15667
imp 15663 15668
all 15669
s 3948
spec 140 15671 5698
spec 15670 3948 15672
spec 15656 3948 15673
* 371 183
+ 15675 1
= 15676 15472
imp 15677 89
all 15678
imp 15679 89
= 15628 15675
imp 15681 89
all 15682
imp 15683 89
* 371 276
= 15641 15685
imp 15686 89
all 15687
imp 15688 89
+ 15685 1
= 15690 5
imp 15691 89
all 15692
imp 15693 89
imp 15694 15654
imp 15689 15695
* 371 6
spec 15670 15697 15672
spec 15696 3948 15698
= 15671 15697
= 15627 1
imp 15701 15654
spec 125 15671 5698
spec 15702 15697 15703
+ 51 15212
+ 51 15705
= 1 15675
= 15675 1
* 6359 6371
* 6359 2928
= 15710 1
+ 6371 6371
+ 2928 2928
= 15713 1
+ 5 6371
+ 51 15715
+ 17 2928
+ 51 15717
= 15718 866
+ 17 866
+ 51 25
= 15720 15721
+ 127 8
+ 5 128
= 15723 15724
all 15725
spec 34 5 5698
spec 15726 51 15727
spec 15722 5 15728
refl 15716
law 15730
subst 15719 15715 15705 15729 15731
+ 2928 1
= 15733 15721
spec 6375 5 6376
spec 15734 6371 15735
subst 15714 15716 15706 15732 15736
+ 15227 15227
* 51 2928
+ 15739 15739
= 15740 1
+ 6371 15227
+ 2928 15739
= 15743 15733
= 15739 1
+ 3987 14538
= 15746 1
+ 51 14538
= 15748 866
refl 15260
law 15750
subst 15749 373 5 14899 15751
+ 1 14538
= 15746 15753
refl 15257
law 15755
subst 15754 3987 51 6424 15756
subst 15747 15260 6371 15752 15757
spec 13434 5 13440
subst 15745 15257 6371 15758 15759
refl 15742
law 15761
subst 15744 15227 6371 15760 15762
+ 1 15739
= 15740 15764
refl 15738
law 15766
subst 15765 15227 6371 15760 15767
subst 15741 15742 15712 15763 15768
spec 13454 6371 13460
subst 15711 15738 15712 15769 15770
subst 15711 15712 15706 15737 15771
* 6359 6
* 6359 183
= 15774 13452
= 183 1
= 25 42
spec 15 5 5698
spec 15777 51 15778
+ 17 51
= 1 15780
= 15780 1
+ 17 0
s 15783
= 15784 208
add0 5
law 15786
refl 14572
law 15788
subst 15785 14571 5 15787 15789
addS 5 0
law 15791
subst 15782 14572 6 15790 15792
refl 14567
law 15794
subst 15781 14567 6 15793 15795
subst 15776 14567 6371 15779 15796
refl 15773
law 15798
subst 15775 6 6371 15797 15799
* 1 183
= 15675 15801
refl 15697
law 15803
subst 15802 371 6359 6409 15804
subst 15708 15773 15709 15800 15805
subst 15708 15709 15706 15772 15806
subst 15707 15697 15706 15807 15804
+ 15705 51
+ 17 17
+ 51 15810
+ 15811 51
= 15812 1
+ 15212 51
+ 51 15814
+ 15810 51
+ 51 15816
= 15817 866
= 15816 1
+ 5 14567
+ 17 15780
= 15821 25
refl 15820
law 15823
subst 15822 14567 6371 15779 15824
+ 15810 1
+ 17 25
= 15826 15827
= 174 15723
all 15829
spec 23 5 5698
spec 15830 5 15831
spec 15828 51 15832
subst 15819 15820 15715 15825 15833
subst 15819 15715 15705 15729 15834
refl 15815
law 15836
subst 15818 15814 15705 15835 15837
+ 15811 1
+ 51 15826
= 15839 15840
spec 6375 15212 6376
spec 15841 51 15842
subst 15813 15815 15706 15838 15843
s 15705
= 1 15812
+ 15705 0
s 15847
+ 15811 0
s 15849
= 15850 208
add0 15705
law 15852
refl 15848
law 15854
subst 15851 15847 15705 15853 15855
addS 15705 0
law 15857
subst 15813 15848 15845 15856 15858
refl 15809
law 15860
subst 15846 15809 15845 15859 15861
= 15627 208
= 15472 13490
= 1150 1
* 6359 5
* 6359 17
= 15867 1
+ 373 373
+ 14538 14538
= 15870 1
+ 5 373
+ 17 14538
= 15873 25
refl 15872
law 15875
subst 15874 373 5 14899 15876
= 15870 15753
refl 15869
law 15879
subst 15878 373 5 14899 15880
subst 15871 15872 15212 15877 15881
spec 13454 5 13460
subst 15868 15869 15212 15882 15883
= 1150 9688
refl 1164
law 15886
subst 15885 371 6359 6409 15887
subst 15865 15866 15212 15884 15888
subst 15864 1164 15212 15889 15559
subst 15474 15814 15705 15835 15890
refl 15671
law 15892
subst 15863 3948 15705 15891 15893
subst 15701 15845 15809 15862 15894
subst 15701 15809 15706 15844 15895
subst 15701 15706 15697 15808 15896
mp 15700 15704 15897
mp 15684 15699 15898
= 1165 15472
imp 15900 89
all 15901
imp 15902 89
= 15676 1164
imp 15904 89
all 15905
imp 15906 89
= 15690 1150
imp 15908 89
all 15909
imp 15910 89
= 1151 5
imp 15912 89
all 15913
imp 15914 89
imp 15915 15694
imp 15911 15916
* 371 253
+ 15918 1
= 15919 17
imp 15920 89
all 15921
imp 15922 89
= 15919 5
imp 15924 89
all 15925
imp 15926 89
imp 123 15927
imp 15923 15928
all 15929
spec 140 15697 5698
spec 15930 3488 15931
spec 15917 3948 15932
= 15690 1164
imp 15934 89
all 15935
imp 15936 89
imp 13560 15937
imp 4168 15938
= 1151 1164
imp 15940 89
all 15941
imp 15942 89
imp 123 15943
imp 4168 15944
all 15945
= 1151 163
imp 15947 89
all 15948
imp 15949 89
imp 123 15950
imp 2424 15951
all 15952
all 15953
spec 172 371 5698
spec 15954 371 15955
spec 15946 6 15956
spec 15939 1 15957
spec 107 371 5698
mp 4168 15958 15959
mp 201 15960 15375
mp 15907 15933 15961
= 1164 1
imp 15963 15915
spec 125 3488 5698
spec 15964 3948 15965
mp 3949 15966 5698
mp 15903 15962 15967
mp 15680 15899 15968
mp 15632 15674 15969
spec 107 3948 5698
mp 15638 15970 15971
mp 15632 15633 15972
mp 89 5698 15973
intro 15974
s 1150
+ 15976 1
= 15977 1150
imp 15978 89
all 15979
imp 15980 89
spec 196 1164 5698
= 1151 1150
imp 15983 89
all 15984
imp 15985 89
s 3714
+ 15987 1
= 15988 3714
imp 15989 89
all 15990
imp 15991 89
= 3715 5
imp 15993 89
all 15994
imp 15995 89
= 15988 5
imp 15997 89
all 15998
imp 15999 89
imp 15996 16000
imp 15992 16001
s 3023
+ 16003 1
= 16004 17
imp 16005 89
all 16006
imp 16007 89
= 16004 5
imp 16009 89
all 16010
imp 16011 89
imp 123 16012
imp 16008 16013
all 16014
s 1164
spec 140 16016 5698
spec 16015 1164 16017
spec 16002 1164 16018
= 1165 1150
imp 16020 89
all 16021
imp 16022 89
= 15977 1164
imp 16024 89
all 16025
imp 16026 89
= 15988 1150
imp 16028 89
all 16029
imp 16030 89
imp 15915 16000
imp 16031 16032
spec 16015 3488 16017
spec 16033 1164 16034
= 16016 3488
= 15976 1
imp 16037 16000
spec 125 16016 5698
spec 16038 3488 16039
= 1 1164
refl 3488
law 16042
subst 16041 3488 3948 5698 16043
subst 15473 3948 15705 15891 15559
s 15212
= 1 15816
+ 15212 0
s 16048
+ 15810 0
s 16050
= 16051 208
add0 15212
law 16053
refl 16049
law 16055
subst 16052 16048 15212 16054 16056
addS 15212 0
law 16058
subst 15819 16049 16046 16057 16059
refl 15814
law 16061
subst 16047 15814 16046 16060 16062
= 15976 208
refl 16016
law 16065
subst 16064 1164 15212 15889 16066
subst 16037 16046 15814 16063 16067
subst 16037 15814 15705 15835 16068
subst 16037 15705 3948 16045 16069
subst 16037 3948 3488 16044 16070
mp 16036 16040 16071
mp 16027 16035 16072
spec 15946 1 15956
spec 15945 5 16074
mp 4168 16075 15959
mp 219 16076 5698
mp 16023 16073 16077
mp 15981 16019 16078
spec 107 1164 5698
mp 15986 16079 16080
mp 15981 15982 16081
mp 89 5698 16082
intro 16083
mp 15372 15975 16084
intro 16085
dne 16086
intro 16087
gen 16088
gen 16089
mp 3952 15626 16090
intro 16091
+ 1094 1164
= 16093 12796
imp 16094 89
all 16095
imp 16096 89
imp 16097 89
all 16098
imp 16099 89
+ 1060 69
= 16101 12805
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
all 16106
imp 16107 89
= 1 1094
imp 492 16109
= 2119 1060
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
imp 249 16115
imp 16116 89
imp 1458 16117
imp 16118 89
imp 16110 16119
imp 16120 89
imp 16121 466
all 16122
imp 833 16123
imp 16108 16124
+ 3282 69
= 16126 3634
imp 16127 89
all 16128
imp 16129 89
imp 16130 89
all 16131
imp 16132 89
= 1 1060
imp 492 16134
= 2119 3282
imp 16136 89
all 16137
imp 16138 89
imp 16139 89
imp 249 16140
imp 16141 89
imp 1458 16142
imp 16143 89
imp 16135 16144
imp 16145 89
imp 16146 913
all 16147
imp 201 16148
imp 16133 16149
all 16150
spec 3659 59 5698
spec 16151 51 16152
spec 16125 371 16153
+ 1060 1164
= 16155 3679
imp 16156 89
all 16157
imp 16158 89
imp 16159 89
all 16160
imp 16161 89
+ 3987 3488
= 12844 16163
imp 16164 89
all 16165
imp 16166 89
imp 16167 89
all 16168
imp 16169 89
= 12844 12796
imp 16171 89
all 16172
imp 16173 89
imp 16174 89
all 16175
imp 16176 89
= 3678 12796
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
+ 142 1164
= 16185 12796
imp 16186 89
all 16187
imp 16188 89
imp 16189 89
all 16190
imp 16191 89
+ 14538 3488
= 16155 16193
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
imp 3686 16200
imp 16192 16201
+ 255 1164
= 16203 12796
imp 16204 89
all 16205
imp 16206 89
imp 16207 89
all 16208
imp 16209 89
+ 2067 1164
= 16211 16193
imp 16212 89
all 16213
imp 16214 89
imp 16215 89
all 16216
imp 16217 89
imp 3686 16218
imp 16210 16219
all 16220
+ 653 1164
+ 142 3488
= 16222 16223
imp 16224 89
all 16225
imp 16226 89
imp 16227 89
all 16228
imp 16229 89
* 653 127
+ 16231 1164
+ 161 3488
= 16232 16233
imp 16234 89
all 16235
imp 16236 89
imp 16237 89
all 16238
imp 16239 89
imp 3686 16240
imp 16230 16241
all 16242
all 16243
= 16203 16223
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
= 16211 16233
imp 16252 89
all 16253
imp 16254 89
imp 16255 89
all 16256
imp 16257 89
imp 3686 16258
imp 16251 16259
all 16260
all 16261
all 16262
spec 2082 371 5698
spec 16263 5 16264
spec 16244 51 16265
spec 16221 1 16266
spec 16202 51 16267
= 16203 3679
imp 16269 89
all 16270
imp 16271 89
imp 16272 89
all 16273
imp 16274 89
spec 13121 1 5698
mp 3710 16276 5698
= 12844 16223
imp 16278 89
all 16279
imp 16280 89
imp 16281 89
all 16282
imp 16283 89
+ 127 3488
= 12844 16285
imp 16286 89
all 16287
imp 16288 89
imp 16289 89
all 16290
imp 16291 89
imp 3686 16292
all 16293
spec 2208 371 5698
spec 16294 1 16295
spec 16293 17 16296
+ 255 3488
= 12844 16298
imp 16299 89
all 16300
imp 16301 89
imp 16302 89
all 16303
imp 16304 89
imp 13120 16305
imp 492 2911
= 2119 255
imp 16308 89
all 16309
imp 16310 89
imp 16311 89
imp 249 16312
imp 16313 89
imp 1458 16314
imp 16315 89
imp 16307 16316
imp 16317 89
+ 653 498
= 2176 16319
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
all 16324
imp 16325 89
imp 16318 16326
all 16327
spec 2269 17 5698
spec 16328 371 16329
spec 16306 1 16330
mp 3710 16331 5698
mp 16284 16297 16332
subst 16275 1 51 16277 16333
mp 16192 5698 16334
intro 16335
gen 16336
mp 15460 15465 16337
intro 16338
dne 16339
mp 16184 16268 16340
imp 3511 89
all 16342
spec 2134 1 5698
spec 2133 371 16344
= 16185 3679
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
all 16350
imp 16351 89
spec 3711 1 5698
mp 3511 16353 5698
spec 16293 5 16296
imp 3710 16284
+ 255 498
= 2176 16357
imp 16358 89
all 16359
imp 16360 89
imp 16361 89
all 16362
imp 16363 89
imp 3653 16364
all 16365
spec 2269 5 5698
spec 16366 371 16367
spec 16356 1 16368
mp 3511 16369 5698
mp 16292 16355 16370
subst 16352 1 51 16354 16371
mp 16184 5698 16372
intro 16373
gen 16374
mp 16343 16345 16375
intro 16376
dne 16377
mp 16177 16341 16378
subst 16170 59 59 13854 16379
subst 16162 3987 51 6424 16380
mp 16100 16154 16381
mp 4168 16382 12870
intro 16383
intro 16384
gen 16385
gen 16386
mp 3947 16092 16387
intro 16388
= 8171 8126
imp 16390 89
all 16391
imp 16392 89
imp 16393 89
all 16394
imp 16395 89
= 4377 8136
imp 16397 89
all 16398
imp 16399 89
imp 16400 89
all 16401
imp 16402 89
= 1151 477
imp 16404 89
imp 1149 16405
imp 16406 89
imp 16407 89
all 16408
imp 16409 89
imp 1145 16410
imp 16411 89
imp 1141 16412
imp 16413 89
= 1165 412
imp 16415 89
imp 1149 16416
imp 16417 89
imp 16418 89
all 16419
imp 16420 89
imp 1145 16421
imp 16422 89
imp 1163 16423
imp 16424 89
imp 16425 11985
imp 16426 89
imp 16427 89
imp 16414 16428
imp 16429 89
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
all 16434
+ 3289 3314
= 6875 16436
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
all 16441
imp 16442 89
= 6883 11766
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
all 16448
imp 16449 89
= 1165 487
imp 16451 89
imp 1149 16452
imp 16453 89
imp 16454 89
all 16455
imp 16456 89
imp 1145 16457
imp 16458 89
imp 1163 16459
imp 16460 89
imp 1181 11003
imp 1184 3009
imp 16463 89
imp 16462 16464
imp 16465 89
imp 16466 89
imp 16461 16467
imp 16468 89
imp 16469 89
imp 11952 16470
imp 16471 89
imp 16472 89
all 16473
imp 16474 89
imp 16475 89
all 16476
+ 2720 3314
= 7516 16478
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
all 16483
imp 16484 89
* 487 477
+ 16486 3314
= 7526 16487
imp 16488 89
all 16489
imp 16490 89
imp 16491 89
all 16492
imp 16493 89
= 6884 1177
imp 16495 89
all 16496
imp 16497 89
imp 16498 7664
imp 16498 89
imp 16500 7666
imp 16501 89
imp 16499 16502
imp 16503 89
= 2350 1177
imp 16505 89
all 16506
imp 16507 89
imp 16508 11003
imp 16508 89
imp 16510 3009
imp 16511 89
imp 16509 16512
imp 16513 89
= 8135 1177
imp 16515 89
all 16516
imp 16517 89
imp 16518 89
+ 7593 3314
= 3313 16520
imp 16521 89
all 16522
imp 16523 89
imp 16524 89
all 16525
imp 16526 89
mp 16509 5698 5698
intro 16528
intro 16529
mp 16513 5698 16530
intro 16531
dne 16532
mp 16508 16533 5698
refl 653
law 16535
subst 3002 653 51 16534 16536
* 17 487
+ 16538 3314
= 6207 16539
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
all 16544
imp 16545 89
imp 16518 12388
imp 16519 11443
imp 16548 89
imp 16547 16549
mp 16548 5698 5698
intro 16551
intro 16552
mp 16550 5698 16553
intro 16554
dne 16555
mp 16519 16556 5698
refl 412
law 16558
subst 11436 412 371 16557 16559
+ 1150 3314
= 6207 16561
imp 16562 89
all 16563
imp 16564 89
imp 16565 89
all 16566
imp 16567 89
mp 16501 5698 5698
intro 16569
intro 16570
mp 16503 5698 16571
intro 16572
dne 16573
mp 16500 16574 5698
refl 405
law 16576
subst 11425 405 371 16575 16577
* 3311 51
+ 51 16579
+ 13384 3314
= 16580 16581
imp 16582 89
all 16583
imp 16584 89
= 6207 16581
imp 16586 89
all 16587
imp 16588 89
imp 16589 89
spec 16590 51 5698
+ 13384 6335
= 16580 16592
spec 16583 0 5698
= 16580 1
= 1 16592
= 16592 1
+ 13406 0
add0 13406
law 16599
+ 13406 6335
+ 13406 1
= 16601 16602
refl 16601
law 16604
subst 16603 6335 0 6418 16605
= 16592 6422
refl 16592
law 16608
subst 16607 13384 13406 13475 16609
subst 16597 16601 16598 16606 16610
subst 16597 16598 13406 16600 16611
subst 16596 16592 13406 16612 16609
= 16580 866
= 16579 1
* 6360 51
= 16616 1
* 6359 51
+ 3987 16618
= 16619 1
+ 51 16618
= 16621 866
= 16618 1
spec 13454 51 13460
subst 16623 13419 6359 13431 16624
refl 16621
law 16626
subst 16622 16618 6359 16625 16627
+ 1 16618
= 16619 16629
refl 16619
law 16631
subst 16630 3987 51 6424 16632
subst 16620 16621 6360 16628 16633
* 6360 1
+ 55 13452
= 16635 16636
spec 13458 6359 13459
spec 16637 51 16638
subst 16617 16619 6360 16634 16639
= 16579 52
refl 16579
law 16642
subst 16641 3311 6360 6414 16643
subst 16615 16616 6360 16640 16644
refl 16580
law 16646
subst 16614 16579 6360 16645 16647
subst 16595 13406 16592 16613 16648
mp 16593 16594 16649
intro 16650
mp 16585 16591 16651
intro 16652
subst 16568 371 405 16578 16653
subst 16546 371 412 16560 16654
subst 16527 51 653 16537 16655
intro 16656
+ 8135 6884
= 16658 1177
imp 16659 89
all 16660
imp 16661 89
imp 16508 16662
imp 16662 16508
imp 16664 89
imp 16663 16665
* 127 653
+ 16667 1164
+ 3289 7517
+ 16669 3488
= 16668 16670
imp 16671 89
all 16672
imp 16673 89
imp 16674 89
all 16675
imp 16676 89
imp 16666 89
imp 16677 16678
imp 16678 16677
imp 16680 89
imp 16679 16681
* 142 405
+ 16683 1164
= 16684 3679
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
all 16689
imp 16690 89
= 16667 1177
imp 16692 89
all 16693
imp 16694 89
imp 16695 3487
imp 3487 16695
imp 16697 89
imp 16696 16698
imp 16699 89
imp 16691 16700
imp 16700 16691
imp 16702 89
imp 16701 16703
imp 16704 89
+ 3282 6038
* 5 142
spec 3697 16707 5698
spec 16705 16706 16708
mp 16679 5698 5698
intro 16710
intro 16711
mp 16682 16709 16712
intro 16713
dne 16714
+ 127 255
* 16716 142
+ 142 653
* 16718 255
= 16719 1
+ 6038 6884
= 1 16658
= 16658 1
+ 6884 6038
+ 7517 1
+ 1 7517
= 16725 16726
spec 15 6884 5698
spec 16727 6038 16728
+ 1 6884
= 16658 16730
= 2049 9733
spec 66 255 5698
spec 16732 142 16733
refl 16706
law 16735
subst 16731 3282 6884 16734 16736
subst 16723 16724 16721 16729 16737
subst 16722 16706 16721 16738 16736
+ 6038 3282
+ 6884 8135
+ 6884 1
= 16741 16742
refl 16740
law 16744
subst 16743 3282 6884 16734 16745
* 16718 1
+ 928 2049
= 16747 16748
* 1600 1
+ 1428 59
= 16750 16751
all 16752
spec 80 127 5698
spec 16753 255 16754
spec 16749 142 16755
subst 16720 16740 16721 16746 16756
subst 16720 16721 16706 16739 16757
+ 653 412
* 16759 405
+ 16760 3488
= 12844 16761
imp 16762 89
all 16763
imp 16764 89
imp 16765 89
all 16766
imp 16767 89
* 593 127
+ 16769 255
* 16770 142
* 497 142
+ 16772 653
* 16773 255
= 16774 9658
imp 1140 10849
* 371 653
+ 16777 1
= 16778 497
imp 16779 89
imp 1149 16780
imp 16781 89
imp 16782 89
all 16783
imp 16784 89
imp 1145 16785
imp 16786 89
imp 16776 16787
imp 16788 89
= 3024 593
imp 16790 89
imp 1149 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
imp 1145 16796
imp 16797 89
imp 3022 16798
imp 16799 89
= 3715 7600
imp 16801 89
imp 1149 16802
imp 16803 89
imp 16804 89
all 16805
imp 16806 89
imp 1145 16807
imp 16808 89
imp 3713 16809
imp 16810 89
imp 1140 3543
* 371 255
+ 16813 1
= 16814 497
imp 16815 89
imp 1149 16816
imp 16817 89
imp 16818 89
all 16819
imp 16820 89
imp 1145 16821
imp 16822 89
imp 16812 16823
imp 16824 89
+ 16772 1
= 17 16826
imp 4663 16827
imp 16825 16828
imp 16811 16829
= 3024 3411
imp 16831 89
imp 1149 16832
imp 16833 89
imp 16834 89
all 16835
imp 16836 89
imp 1145 16837
imp 16838 89
imp 3022 16839
imp 16840 89
+ 11183 1
= 127 16842
imp 4915 16843
imp 10355 16844
imp 16841 16845
all 16846
= 3715 8247
imp 16848 89
imp 1149 16849
imp 16850 89
imp 16851 89
all 16852
imp 16853 89
imp 1145 16854
imp 16855 89
imp 3713 16856
imp 16857 89
+ 11275 1
= 17 16859
imp 5178 16860
imp 10546 16861
imp 16858 16862
all 16863
all 16864
* 3358 142
= 3715 16866
imp 16867 89
imp 1149 16868
imp 16869 89
imp 16870 89
all 16871
imp 16872 89
imp 1145 16873
imp 16874 89
imp 3713 16875
imp 16876 89
+ 11368 1
= 17 16878
imp 5373 16879
imp 2949 16880
imp 16877 16881
all 16882
all 16883
all 16884
imp 3671 16885
imp 12118 16886
spec 3747 593 5698
spec 16887 487 16888
mp 12055 16889 5698
mp 11979 16890 5698
spec 16865 5 16891
spec 16847 127 16892
spec 16830 255 16893
mp 11952 16894 5698
mp 16800 16895 5698
mp 16789 16896 5698
subst 913 5 16770 16897 6309
refl 16771
law 16899
subst 16775 16770 5 16898 16900
+ 653 3488
= 16222 16902
imp 16903 89
all 16904
imp 16905 89
imp 16906 89
all 16907
imp 16908 89
* 600 255
+ 16910 405
+ 16911 1164
+ 255 405
+ 16913 3488
= 16912 16914
imp 16915 89
all 16916
imp 16917 89
imp 16918 89
all 16919
imp 16920 89
* 1778 653
+ 16922 412
+ 16923 1164
+ 16759 3488
= 16924 16925
imp 16926 89
all 16927
imp 16928 89
imp 16929 89
all 16930
imp 16931 89
+ 405 1164
= 16933 3679
imp 16934 89
all 16935
imp 16936 89
imp 16937 89
all 16938
imp 16939 89
* 16923 405
+ 16941 1164
* 16759 17
+ 16943 3488
= 16942 16944
imp 16945 89
all 16946
imp 16947 89
imp 16948 89
all 16949
imp 16950 89
imp 16940 16951
imp 16932 16952
* 695 405
+ 16954 477
+ 16955 1164
+ 405 477
+ 16957 3488
= 16956 16958
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
all 16963
imp 16964 89
* 16955 127
+ 16966 1164
* 16957 17
+ 16968 3488
= 16967 16969
imp 16970 89
all 16971
imp 16972 89
imp 16973 89
all 16974
imp 16975 89
imp 3686 16976
imp 16965 16977
all 16978
* 3358 412
+ 16980 487
+ 16981 1164
= 16982 16223
imp 16983 89
all 16984
imp 16985 89
imp 16986 89
all 16987
imp 16988 89
* 16981 127
+ 16990 1164
= 16991 16233
imp 16992 89
all 16993
imp 16994 89
imp 16995 89
all 16996
imp 16997 89
imp 3686 16998
imp 16989 16999
all 17000
all 17001
spec 16263 16770 16264
spec 17002 16716 17003
spec 16979 142 17004
spec 16953 142 17005
+ 405 3488
= 16933 17007
imp 17008 89
all 17009
imp 17010 89
imp 17011 89
all 17012
imp 17013 89
+ 16910 1164
= 17015 16298
imp 17016 89
all 17017
imp 17018 89
imp 17019 89
all 17020
imp 17021 89
+ 16922 1164
= 17023 16902
imp 17024 89
all 17025
imp 17026 89
imp 17027 89
all 17028
imp 17029 89
+ 412 1164
= 17031 3679
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
all 17036
imp 17037 89
+ 653 17
+ 17039 3488
= 16924 17040
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
all 17045
imp 17046 89
imp 17038 17047
imp 17030 17048
+ 16954 1164
= 17050 17007
imp 17051 89
all 17052
imp 17053 89
imp 17054 89
all 17055
imp 17056 89
+ 16954 127
+ 17058 1164
+ 405 17
+ 17060 3488
= 17059 17061
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
all 17066
imp 17067 89
imp 3686 17068
imp 17057 17069
all 17070
+ 16980 1164
= 17072 16223
imp 17073 89
all 17074
imp 17075 89
imp 17076 89
all 17077
imp 17078 89
+ 16980 127
+ 17080 1164
+ 148 3488
= 17081 17082
imp 17083 89
all 17084
imp 17085 89
imp 17086 89
all 17087
imp 17088 89
imp 3686 17089
imp 17079 17090
all 17091
all 17092
+ 3763 1164
= 17094 17082
imp 17095 89
all 17096
imp 17097 89
imp 17098 89
all 17099
imp 17100 89
imp 3686 17101
imp 16251 17102
all 17103
all 17104
all 17105
spec 3778 371 5698
spec 17106 16769 17107
spec 17093 127 17108
spec 17071 255 17109
spec 17049 255 17110
= 17023 3679
imp 17112 89
all 17113
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
spec 56 127 5698
* 51 653
+ 17120 3488
= 12844 17121
imp 17122 89
all 17123
imp 17124 89
imp 17125 89
all 17126
imp 17127 89
refl 16769
law 17129
= 16203 16298
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
all 17135
imp 17136 89
+ 600 1164
= 17138 12796
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
+ 1778 1164
= 17146 12796
imp 17147 89
all 17148
imp 17149 89
imp 17150 89
all 17151
imp 17152 89
= 16222 3679
imp 17154 89
all 17155
imp 17156 89
imp 17157 89
all 17158
imp 17159 89
= 17023 16193
imp 17161 89
all 17162
imp 17163 89
imp 17164 89
all 17165
imp 17166 89
imp 17160 17167
imp 17153 17168
+ 695 1164
= 17170 12796
imp 17171 89
all 17172
imp 17173 89
imp 17174 89
all 17175
imp 17176 89
* 695 127
+ 17178 1164
= 17179 16193
imp 17180 89
all 17181
imp 17182 89
imp 17183 89
all 17184
imp 17185 89
imp 3686 17186
imp 17177 17187
all 17188
+ 3358 1164
= 17190 16223
imp 17191 89
all 17192
imp 17193 89
imp 17194 89
all 17195
imp 17196 89
* 3358 127
+ 17198 1164
= 17199 16233
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
all 17204
imp 17205 89
imp 3686 17206
imp 17197 17207
all 17208
all 17209
spec 16263 593 16264
spec 17210 51 17211
spec 17189 127 17212
spec 17169 127 17213
imp 12053 89
all 17215
imp 492 12104
= 2119 1778
imp 17218 89
all 17219
imp 17220 89
imp 17221 89
imp 249 17222
imp 17223 89
imp 1458 17224
imp 17225 89
imp 17217 17226
imp 17227 89
imp 17228 89
all 17229
imp 17230 89
spec 2134 593 5698
spec 17231 371 17232
= 17170 3679
imp 17234 89
all 17235
imp 17236 89
imp 17237 89
all 17238
imp 17239 89
spec 12117 1 5698
mp 12053 17241 5698
+ 1778 3488
= 12844 17243
imp 17244 89
all 17245
imp 17246 89
imp 17247 89
all 17248
imp 17249 89
spec 16293 497 16296
+ 695 3488
= 12844 17252
imp 17253 89
all 17254
imp 17255 89
imp 17256 89
all 17257
imp 17258 89
imp 12116 17259
imp 492 12162
= 2119 695
imp 17262 89
all 17263
imp 17264 89
imp 17265 89
imp 249 17266
imp 17267 89
imp 1458 17268
imp 17269 89
imp 17261 17270
imp 17271 89
= 2176 3359
imp 17273 89
all 17274
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 17272 17279
all 17280
spec 2269 497 5698
spec 17281 371 17282
spec 17260 1 17283
mp 12053 17284 5698
mp 17250 17251 17285
subst 17240 1 51 17242 17286
mp 17153 5698 17287
intro 17288
gen 17289
mp 17216 17233 17290
intro 17291
dne 17292
mp 17145 17214 17293
spec 12851 127 12852
mp 17137 17294 17295
subst 17128 16769 16769 17130 17296
subst 17118 14603 127 17119 17297
mp 17022 17111 17298
spec 12851 255 12852
mp 17014 17299 17300
mp 16921 17006 17301
spec 12851 142 12852
mp 16909 17302 17303
subst 16768 16771 16707 16901 17304
subst 16691 16717 16706 16758 17305
mp 16677 16715 17306
mp 16664 5698 5698
intro 17308
intro 17309
mp 16666 17307 17310
intro 17311
dne 17312
imp 16518 16498
imp 16498 16518
imp 17315 89
imp 17314 17316
imp 17317 89
imp 16662 17318
imp 17318 16662
imp 17320 89
imp 17319 17321
+ 3289 5
= 17323 1177
imp 17324 89
all 17325
imp 17326 89
= 3289 1177
imp 17328 89
all 17329
imp 17330 89
imp 17331 3487
imp 3487 17331
imp 17333 89
imp 17332 17334
imp 17335 89
imp 17327 17336
imp 17336 17327
imp 17338 89
imp 17337 17339
imp 17340 89
spec 3794 3282 5698
spec 17341 6038 17342
mp 17320 5698 5698
intro 17344
intro 17345
mp 17322 17343 17346
intro 17347
dne 17348
mp 16518 5698 5698
intro 17350
dne 17351
intro 17352
mp 17314 5698 17353
mp 16498 5698 5698
intro 17355
dne 17356
intro 17357
mp 17315 17354 17358
intro 17359
mp 17318 17349 17360
mp 16662 17313 17361
mp 16508 16657 17362
mp 16494 5698 17363
intro 17364
mp 16511 5698 5698
intro 17366
intro 17367
mp 16513 5698 17368
intro 17369
dne 17370
mp 16510 17371 5698
subst 3002 653 371 17372 16536
+ 371 3312
= 17374 16539
imp 17375 89
all 17376
imp 17377 89
imp 17378 89
all 17379
imp 17380 89
= 17374 16561
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
all 17386
imp 17387 89
mp 16499 5698 5698
intro 17389
intro 17390
mp 16503 5698 17391
intro 17392
dne 17393
mp 16498 17394 5698
subst 11425 405 51 17395 16577
+ 371 6335
* 371 51
+ 17398 3314
= 17397 17399
imp 17400 89
all 17401
imp 17402 89
= 17374 17399
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
spec 17408 0 5698
+ 17398 6335
= 17397 17410
spec 17401 0 5698
= 17397 1
= 1 17410
= 17410 1
+ 6359 6335
= 17416 6368
refl 17416
law 17418
subst 17417 6335 0 6418 17419
= 17410 6422
= 17398 1
= 17398 52
refl 17398
law 17424
subst 17423 371 6359 6409 17425
subst 17422 16618 6359 16625 17426
refl 17410
law 17428
subst 17421 17398 6359 17427 17429
subst 17415 17416 6382 17420 17430
subst 17415 6382 6359 6386 17431
subst 17414 17410 6359 17432 17429
= 17397 6422
refl 17397
law 17435
subst 17434 371 6359 6409 17436
subst 17413 17416 6382 17420 17437
subst 17413 6382 6359 6386 17438
subst 17413 6359 17410 17433 17439
mp 17411 17412 17440
intro 17441
mp 17403 17409 17442
intro 17443
subst 17388 51 405 17396 17444
subst 17381 371 412 16560 17445
subst 16527 371 653 17373 17446
intro 17447
mp 17315 5698 5698
intro 17449
intro 17450
mp 17317 5698 17451
intro 17452
dne 17453
mp 16498 17454 5698
mp 16518 5698 17455
intro 17456
mp 17319 5698 5698
intro 17458
intro 17459
mp 17322 17343 17460
intro 17461
dne 17462
mp 16663 5698 5698
intro 17464
intro 17465
mp 16666 17307 17466
intro 17467
dne 17468
mp 16508 17469 5698
mp 16662 17463 17470
mp 17318 17457 17471
intro 17472
mp 16510 17448 17473
mp 16494 5698 17474
intro 17475
mp 16500 17365 17476
intro 17477
dne 17478
mp 16494 5698 17479
intro 17480
mp 16547 5698 5698
intro 17482
intro 17483
mp 16550 5698 17484
intro 17485
dne 17486
mp 16518 17487 5698
subst 11436 412 51 17488 16559
+ 14538 3314
= 17374 17490
imp 17491 89
all 17492
imp 17493 89
imp 17494 89
all 17495
imp 17496 89
* 51 371
+ 17498 3314
= 17397 17499
imp 17500 89
all 17501
imp 17502 89
= 17374 17499
imp 17504 89
all 17505
imp 17506 89
imp 17507 89
spec 17508 0 5698
+ 17498 6335
= 17397 17510
spec 17501 0 5698
= 1 17510
= 17510 1
= 17510 6422
= 17498 1
= 17498 55
refl 17498
law 17518
subst 17517 371 6359 6409 17519
subst 17516 13413 6359 13442 17520
refl 17510
law 17522
subst 17515 17498 6359 17521 17523
subst 17514 17416 6382 17420 17524
subst 17514 6382 6359 6386 17525
subst 17513 17510 6359 17526 17523
subst 17413 6359 17510 17527 17439
mp 17511 17512 17528
intro 17529
mp 17503 17509 17530
intro 17531
subst 17497 371 405 16578 17532
subst 17381 51 412 17489 17533
subst 16527 371 653 17373 17534
intro 17535
mp 17314 5698 5698
intro 17537
intro 17538
mp 17317 5698 17539
intro 17540
dne 17541
mp 16518 17542 5698
mp 16498 5698 17543
intro 17544
mp 17318 17545 17471
intro 17546
mp 16510 17536 17547
mp 16494 5698 17548
intro 17549
= 6207 17490
imp 17551 89
all 17552
imp 17553 89
imp 17554 89
all 17555
imp 17556 89
subst 17557 51 405 17396 6436
subst 16546 51 412 17489 17558
subst 16527 51 653 16537 17559
intro 17560
intro 5698
mp 17314 5698 17562
mp 17315 17563 17562
intro 17564
mp 17318 17349 17565
mp 16662 17313 17566
mp 16508 17561 17567
mp 16494 5698 17568
intro 17569
mp 16500 17550 17570
intro 17571
dne 17572
mp 16494 5698 17573
intro 17574
mp 16519 17481 17575
intro 17576
dne 17577
intro 17578
= 163 1177
imp 17580 89
all 17581
imp 17582 89
imp 17583 7664
imp 17583 89
imp 17585 7666
imp 17586 89
imp 17584 17587
imp 17588 89
= 16814 487
imp 17590 89
imp 1149 17591
imp 17592 89
imp 17593 89
all 17594
imp 17595 89
imp 1145 17596
imp 17597 89
imp 16812 17598
imp 17599 89
= 1165 593
imp 17601 89
imp 1149 17602
imp 17603 89
imp 17604 89
all 17605
imp 17606 89
imp 1145 17607
imp 17608 89
imp 1163 17609
imp 17610 89
imp 17611 119
imp 8059 17612
imp 5978 119
imp 10182 17614
all 17615
= 1095 600
imp 17617 89
imp 1093 17618
imp 17619 89
imp 17620 89
all 17621
imp 17622 89
imp 1089 17623
imp 17624 89
imp 1085 17625
imp 17626 89
= 1108 600
imp 17628 89
imp 1093 17629
imp 17630 89
imp 17631 89
all 17632
imp 17633 89
imp 1089 17634
imp 17635 89
imp 1107 17636
imp 17637 89
imp 17638 119
imp 17627 17639
all 17640
all 17641
spec 1124 477 5698
spec 17642 371 17643
spec 17616 1 17644
spec 17613 142 17645
mp 16461 17646 5698
mp 17600 17647 5698
subst 17589 1 142 17648 5698
mp 16514 17579 17649
intro 17650
= 1426 1177
imp 17652 89
all 17653
imp 17654 89
imp 17655 12388
imp 17655 89
imp 17657 11443
imp 17658 89
imp 17656 17659
imp 17660 89
= 3715 487
imp 17662 89
imp 1149 17663
imp 17664 89
imp 17665 89
all 17666
imp 17667 89
imp 1145 17668
imp 17669 89
imp 3713 17670
imp 17671 89
= 127 1
imp 17611 17673
imp 16800 17674
spec 17616 17 17644
spec 17675 142 17676
mp 17672 17677 5698
mp 17600 17678 5698
subst 17661 17 142 17679 5698
mp 16504 17651 17680
intro 17681
mp 16466 5698 5698
intro 17683
intro 17684
mp 16468 5698 17685
intro 17686
dne 17687
mp 16466 17682 17688
intro 17689
mp 16461 5698 5698
intro 17691
intro 17692
mp 16468 5698 17693
intro 17694
dne 17695
mp 16461 17690 17696
intro 17697
mp 16469 5698 5698
intro 17699
intro 17700
mp 16471 5698 17701
intro 17702
dne 17703
mp 16469 17698 17704
intro 17705
mp 11952 5698 5698
intro 17707
intro 17708
mp 16471 5698 17709
intro 17710
dne 17711
mp 11952 17706 17712
intro 17713
mp 16472 17714 5698
mp 16494 5698 17715
intro 17716
gen 17717
mp 16474 5698 17718
intro 17719
dne 17720
mp 16485 5698 17721
intro 17722
gen 17723
mp 16477 5698 17724
intro 17725
dne 17726
intro 17727
mp 11984 5698 5698
intro 17729
intro 17730
mp 16426 5698 17731
intro 17732
dne 17733
mp 11984 17728 17734
intro 17735
mp 16425 5698 5698
intro 17737
intro 17738
mp 16426 5698 17739
intro 17740
dne 17741
mp 16425 17736 17742
intro 17743
mp 16427 5698 5698
intro 17745
intro 17746
mp 16429 5698 17747
intro 17748
dne 17749
mp 16427 17744 17750
intro 17751
mp 16414 5698 5698
intro 17753
intro 17754
mp 16429 5698 17755
intro 17756
dne 17757
mp 16414 17752 17758
intro 17759
mp 16430 17760 5698
mp 16450 5698 17761
intro 17762
gen 17763
mp 16432 5698 17764
intro 17765
dne 17766
mp 16443 5698 17767
intro 17768
gen 17769
mp 16435 5698 17770
intro 17771
dne 17772
intro 17773
mp 3853 5698 5698
intro 17775
intro 17776
mp 3855 5698 17777
intro 17778
dne 17779
mp 3853 17774 17780
intro 17781
mp 3846 5698 5698
intro 17783
intro 17784
mp 3855 5698 17785
intro 17786
dne 17787
mp 3846 17782 17788
intro 17789
mp 3856 5698 5698
intro 17791
intro 17792
mp 3858 5698 17793
intro 17794
dne 17795
mp 3856 17790 17796
intro 17797
mp 3835 5698 5698
intro 17799
intro 17800
mp 3858 5698 17801
intro 17802
dne 17803
mp 3835 17798 17804
intro 17805
mp 3859 17806 5698
mp 16403 5698 17807
intro 17808
gen 17809
mp 3861 5698 17810
intro 17811
dne 17812
mp 16396 5698 17813
intro 17814
gen 17815
mp 3864 5698 17816
intro 17817
dne 17818
intro 17819
intro 17820
intro 17821
intro 17822
intro 17823
gen 17824
gen 17825
gen 17826
gen 17827
gen 17828
gen 17829
mp 3928 16389 17830
intro 17831
imp 15541 3487
imp 3487 15541
imp 17834 89
imp 17833 17835
imp 17836 89
imp 16352 17837
imp 17837 16352
imp 17839 89
imp 17838 17840
imp 17841 89
spec 3697 5 5698
spec 17842 1 17843
mp 3692 5698 5698
intro 17845
intro 17846
mp 3695 17844 17847
intro 17848
dne 17849
+ 2798 1164
+ 15810 3488
= 17851 17852
imp 17853 89
all 17854
imp 17855 89
imp 17856 89
all 17857
imp 17858 89
+ 148 1164
+ 2798 3488
= 17860 17861
imp 17862 89
all 17863
imp 17864 89
imp 17865 89
all 17866
imp 17867 89
= 16185 16285
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
imp 17868 17875
+ 255 17
+ 17877 1164
= 17878 17861
imp 17879 89
all 17880
imp 17881 89
imp 17882 89
all 17883
imp 17884 89
= 16203 16285
imp 17886 89
all 17887
imp 17888 89
imp 17889 89
all 17890
imp 17891 89
imp 17885 17892
all 17893
all 17876
all 17895
spec 3783 371 5698
spec 17896 5 17897
spec 17894 1 17898
spec 17876 1 17899
+ 0 1164
= 17901 17852
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
all 17906
imp 17907 89
+ 0 3488
= 17851 17909
imp 17910 89
all 17911
imp 17912 89
imp 17913 89
all 17914
imp 17915 89
+ 142 127
+ 17917 1164
= 17918 17909
imp 17919 89
all 17920
imp 17921 89
imp 17922 89
all 17923
imp 17924 89
= 17901 3679
imp 17926 89
all 17927
imp 17928 89
imp 17929 89
all 17930
imp 17931 89
= 17918 3679
imp 17933 89
all 17934
imp 17935 89
imp 17936 89
all 17937
imp 17938 89
imp 17932 17939
imp 17925 17940
+ 255 142
+ 17942 1164
= 17943 16285
imp 17944 89
all 17945
imp 17946 89
imp 17947 89
all 17948
imp 17949 89
= 17943 3679
imp 17951 89
all 17952
imp 17953 89
imp 17954 89
all 17955
imp 17956 89
imp 3686 17957
imp 17950 17958
all 17959
imp 3686 16352
imp 17875 17961
all 17962
all 17963
spec 2015 371 5698
spec 17964 8 17965
spec 17960 0 17966
spec 17941 1177 17967
= 3488 18
imp 17969 89
all 17970
imp 17971 89
= 12844 17909
imp 17973 89
all 17974
imp 17975 89
imp 17976 89
all 17977
imp 17978 89
imp 3492 17979
spec 2221 371 5698
spec 17980 8 17981
imp 3788 17972
imp 17972 3788
imp 17984 89
imp 17983 17985
spec 3497 8 5698
mp 17983 5698 5698
intro 17988
intro 17989
mp 17986 17987 17990
intro 17991
dne 17992
mp 3788 17993 5698
mp 17972 17982 17994
mp 17916 17968 17995
+ 15810 1164
= 17997 17909
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
+ 127 127
+ 18005 1164
= 18006 3679
imp 18007 89
all 18008
imp 18009 89
imp 18010 89
all 18011
imp 18012 89
+ 18005 3488
= 12844 18014
imp 18015 89
all 18016
imp 18017 89
imp 18018 89
all 18019
imp 18020 89
imp 18013 18021
spec 16294 1177 16295
spec 18022 0 18023
= 3488 15212
imp 18025 89
all 18026
imp 18027 89
spec 17980 1177 17981
= 15212 1177
imp 18030 89
all 18031
imp 18032 89
imp 18033 18028
imp 18028 18033
imp 18035 89
imp 18034 18036
spec 3497 1177 5698
mp 18034 5698 5698
intro 18039
intro 18040
mp 18037 18038 18041
intro 18042
dne 18043
= 1177 1177
spec 18031 1 5698
refl 1177
law 18047
mp 18045 18046 18048
intro 18049
mp 18033 18044 18050
mp 18028 18029 18051
mp 18004 18024 18052
mp 17908 17996 18053
mp 17859 17900 18054
mp 3686 17850 18055
intro 18056
mp 3789 5698 18057
mp 17984 5698 5698
intro 18059
intro 18060
mp 17986 17987 18061
intro 18062
dne 18063
imp 17979 3492
spec 2186 371 5698
spec 18065 8 18066
= 17918 18014
imp 18068 89
all 18069
imp 18070 89
imp 18071 89
all 18072
imp 18073 89
imp 18013 17939
imp 18074 18075
spec 17960 1177 17966
spec 18076 0 18077
imp 17875 17868
imp 17892 17885
all 18080
all 18079
all 18082
spec 3761 371 5698
spec 18083 5 18084
spec 18081 1 18085
spec 18079 1 18086
mp 3693 5698 5698
intro 18088
intro 18089
mp 3695 17844 18090
intro 18091
dne 18092
mp 3691 18093 5698
mp 3686 18087 18094
mp 17859 18078 18095
mp 18004 18096 18052
mp 17916 18067 18097
mp 17972 18064 18098
intro 18099
mp 3790 18058 18100
intro 18101
gen 18102
gen 18103
mp 3795 17832 18104
intro 18105
+ 653 9741
+ 255 3011
= 18107 18108
imp 18109 89
all 18110
imp 18111 89
imp 18112 89
all 18113
imp 18114 89
+ 255 14115
= 18116 2050
imp 18117 89
all 18118
imp 18119 89
spec 18113 5 5698
spec 18118 1 5698
+ 17 1986
+ 17 1987
= 18123 18124
+ 1 18116
+ 142 2047
+ 1 18127
= 18126 18128
= 18116 18127
imp 18129 18130
+ 653 8828
+ 1 18132
= 18133 13
= 18132 5
imp 18134 18135
all 18136
spec 46 1986 5698
spec 18137 1987 18138
spec 18131 17 18139
+ 127 18116
= 18141 1
+ 3763 14115
= 18143 1
+ 17917 2047
= 18145 1
+ 9658 2779
+ 127 18127
= 1 18148
= 18148 1
+ 9658 127
+ 17 18151
+ 2584 1
+ 127 18153
+ 2584 128
= 18154 18155
+ 142 8
+ 5 143
= 18157 18158
all 18159
spec 34 17 5698
spec 18160 9658 18161
spec 18156 127 18162
= 18148 128
= 18127 1
+ 127 9658
spec 14914 9658 14915
= 18127 143
spec 16732 1 16733
refl 1987
law 18170
subst 18168 1428 9658 18169 18171
subst 18165 18166 18151 18167 18172
refl 18124
law 18174
subst 18164 1987 18151 18173 18175
subst 18150 18152 18147 18163 18176
subst 18149 18124 18147 18177 18175
+ 2779 9658
+ 127 142
+ 18180 2584
= 18181 1
+ 17 18166
+ 142 2584
+ 127 18184
= 18185 128
refl 18183
law 18187
subst 18186 18166 18151 18167 18188
+ 18180 1
+ 127 143
= 18190 18191
+ 142 5
+ 18193 1
= 18194 18157
all 18195
spec 23 17 5698
spec 18196 127 18197
spec 18192 9658 18198
subst 18182 18183 18152 18189 18199
subst 18182 18152 18147 18163 18200
+ 18180 2047
= 18202 18190
refl 2780
law 18204
subst 18203 1428 9658 18169 18205
+ 1 2047
= 18145 18207
spec 14914 17 14915
refl 3750
law 18210
subst 18208 2798 2779 18209 18211
subst 18146 2780 18179 18206 18212
subst 18146 18179 18147 18201 18213
subst 18146 18147 18124 18178 18214
subst 18144 3750 18124 18215 5698
+ 2445 2777
= 1 18143
+ 2777 2445
* 17 653
+ 16716 18220
= 18221 1
+ 2445 142
+ 17 18223
+ 18220 1
+ 127 18225
+ 18220 128
= 18226 18227
spec 18160 2445 18161
spec 18228 142 18229
+ 142 2445
+ 17 18231
+ 255 18220
+ 127 18233
= 18234 128
+ 1 255
= 14000 18236
spec 15 142 5698
spec 18237 2445 18238
refl 18232
law 18240
subst 18235 18231 18223 18239 18241
+ 16716 1
+ 127 14000
= 18243 18244
spec 18196 142 18197
spec 18245 2445 18246
subst 18222 18232 18224 18242 18247
subst 18222 18224 18217 18230 18248
+ 16716 14115
= 18250 18243
spec 16732 5 16733
refl 2778
law 18253
subst 18251 1426 2445 18252 18254
+ 1 14115
= 18143 18256
spec 18237 17 18238
refl 3749
law 18259
subst 18257 148 2777 18258 18260
subst 18144 2778 18219 18255 18261
subst 18144 18219 18217 18249 18262
subst 18218 3749 18217 18263 18260
= 18141 128
= 18116 1
= 18116 14000
refl 1986
law 18268
subst 18267 1426 2445 18252 18269
subst 18266 18231 18223 18239 18270
refl 18123
law 18272
subst 18265 1986 18223 18271 18273
subst 18142 18224 18217 18230 18274
subst 18142 18217 3749 18264 18275
subst 18142 3749 18124 18216 18276
mp 18125 18140 18277
mp 1988 18122 18278
intro 18279
mp 18120 18121 18280
intro 18281
mp 18115 5698 18282
intro 18283
gen 18284
mp 3753 5698 18285
intro 18286
dne 18287
mp 2057 5698 18288
intro 18289
gen 18290
mp 3756 5698 18291
intro 18292
dne 18293
intro 18294
gen 18295
gen 18296
gen 18297
gen 18298
mp 3784 18106 18299
intro 18300
= 18145 3765
imp 18302 89
all 18303
imp 18304 89
imp 18305 89
all 18306
imp 18307 89
+ 17917 2049
= 3764 18309
imp 18310 89
all 18311
imp 18312 89
imp 18313 89
all 18314
imp 18315 89
+ 653 142
+ 18317 9741
+ 17942 3011
= 18318 18319
imp 18320 89
all 18321
imp 18322 89
imp 18323 89
all 18324
imp 18325 89
+ 17942 9741
+ 17 3011
= 18327 18328
imp 18329 89
all 18330
imp 18331 89
imp 18332 89
all 18333
imp 18334 89
= 18318 18328
imp 18336 89
all 18337
imp 18338 89
imp 18339 89
all 18340
imp 18341 89
imp 18335 18342
imp 18326 18343
+ 405 255
+ 18345 3231
+ 127 3233
= 18346 18347
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
all 18352
imp 18353 89
+ 127 3231
+ 17 3233
= 18355 18356
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
all 18361
imp 18362 89
= 18346 18356
imp 18364 89
all 18365
imp 18366 89
imp 18367 89
all 18368
imp 18369 89
imp 18363 18370
imp 18354 18371
all 18372
+ 142 3099
+ 127 3102
= 18374 18375
imp 18376 89
all 18377
imp 18378 89
imp 18379 89
all 18380
imp 18381 89
+ 127 3099
+ 17 3102
= 18383 18384
imp 18385 89
all 18386
imp 18387 89
imp 18388 89
all 18389
imp 18390 89
= 18374 18384
imp 18392 89
all 18393
imp 18394 89
imp 18395 89
all 18396
imp 18397 89
imp 18391 18398
imp 18382 18399
all 18400
all 18401
spec 2015 142 5698
spec 18402 150 18403
spec 18373 18 18404
spec 18344 25 18405
+ 17039 9741
+ 17877 3011
= 18407 18408
imp 18409 89
all 18410
imp 18411 89
imp 18412 89
all 18413
imp 18414 89
imp 18115 18415
+ 405 3231
= 18417 18347
imp 18418 89
all 18419
imp 18420 89
imp 18421 89
all 18422
imp 18423 89
+ 17060 3231
+ 2798 3233
= 18425 18426
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
all 18431
imp 18432 89
imp 18424 18433
all 18434
+ 148 3099
+ 2798 3102
= 18436 18437
imp 18438 89
all 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
imp 18382 18444
all 18445
all 18446
spec 3761 142 5698
spec 18447 127 18448
spec 18435 17 18449
spec 18416 5 18450
mp 2057 18451 5698
mp 18316 18406 18452
+ 142 9741
+ 127 3011
= 18454 18455
imp 18456 89
all 18457
imp 18458 89
imp 18459 89
all 18460
imp 18461 89
+ 2777 9741
+ 2779 3011
= 18463 18464
imp 18465 89
all 18466
imp 18467 89
imp 18468 89
all 18469
imp 18470 89
imp 18462 18471
+ 255 3231
= 18473 18347
imp 18474 89
all 18475
imp 18476 89
imp 18477 89
all 18478
imp 18479 89
+ 17 255
+ 18481 3231
+ 2779 3233
= 18482 18483
imp 18484 89
all 18485
imp 18486 89
imp 18487 89
all 18488
imp 18489 89
imp 18480 18490
all 18491
+ 2777 3099
+ 2779 3102
= 18493 18494
imp 18495 89
all 18496
imp 18497 89
imp 18498 89
all 18499
imp 18500 89
imp 18382 18501
all 18502
all 18503
spec 2796 142 5698
spec 18504 5 18505
spec 18492 1 18506
spec 18472 17 18507
mp 2066 18508 5698
mp 18308 18453 18509
intro 18510
intro 18511
gen 18512
gen 18513
gen 18514
gen 18515
gen 18516
mp 3779 18301 18517
intro 18518
= 18143 18309
imp 18520 89
all 18521
imp 18522 89
spec 18324 5 5698
spec 18521 1 5698
+ 1986 17
+ 18116 127
= 18527 1
+ 1987 17
+ 18127 127
= 18530 1
= 1 18145
subst 18532 3750 18147 18214 18211
+ 18151 17
+ 2584 142
+ 18535 127
= 18536 1
+ 9658 2798
+ 2584 17917
= 18539 18153
refl 18538
law 18541
subst 18540 2798 2779 18209 18542
+ 18535 1
+ 2584 143
= 18544 18545
+ 9660 5
+ 18547 1
+ 9660 8
= 18548 18549
all 18550
spec 23 9658 5698
spec 18551 127 18552
spec 18546 17 18553
subst 18537 18538 18147 18543 18554
+ 1 127
= 18530 18556
refl 18529
law 18558
subst 18557 1987 18151 18173 18559
subst 18531 18534 18147 18555 18560
subst 18531 18147 3750 18533 18561
= 18527 18556
refl 18526
law 18564
subst 18563 1986 1987 5698 18565
subst 18528 18529 3750 18562 18566
= 1 18527
+ 18223 17
+ 18220 255
+ 18570 127
= 18571 1
+ 2445 148
+ 18220 3763
= 18574 18225
refl 18573
law 18576
subst 18575 148 2777 18258 18577
+ 18570 1
+ 18220 14000
= 18579 18580
* 127 405
+ 18582 5
+ 18583 1
+ 18582 8
= 18584 18585
all 18586
spec 23 2445 5698
spec 18587 142 18588
spec 18581 17 18589
subst 18572 18573 18217 18578 18590
subst 18563 1986 18223 18271 18565
subst 18528 18569 18217 18591 18592
subst 18568 18526 18217 18593 18565
subst 18144 18217 18526 18594 18263
subst 18144 18526 3750 18567 18595
mp 3751 18525 18596
intro 18597
mp 18523 18524 18598
intro 18599
mp 18326 5698 18600
intro 18601
gen 18602
mp 1990 5698 18603
intro 18604
dne 18605
mp 18316 5698 18606
intro 18607
gen 18608
mp 1993 5698 18609
intro 18610
dne 18611
intro 18612
gen 18613
gen 18614
gen 18615
gen 18616
mp 3762 18519 18617
intro 18618
= 1066 0
imp 1140 18620
+ 14005 5
* 371 18622
+ 18623 1
= 18624 3282
imp 18625 89
imp 1149 18626
imp 18627 89
imp 18628 89
all 18629
imp 18630 89
imp 1145 18631
imp 18632 89
imp 18621 18633
imp 18634 89
= 3024 8135
imp 18636 89
imp 1149 18637
imp 18638 89
imp 18639 89
all 18640
imp 18641 89
imp 1145 18642
imp 18643 89
imp 3022 18644
imp 18645 89
= 1165 8135
imp 18647 89
imp 1149 18648
imp 18649 89
imp 18650 89
all 18651
imp 18652 89
imp 1145 18653
imp 18654 89
imp 1163 18655
imp 18656 89
imp 18657 17673
imp 18646 18658
= 1165 3289
imp 18660 89
imp 1149 18661
imp 18662 89
imp 18663 89
all 18664
imp 18665 89
imp 1145 18666
imp 18667 89
imp 1163 18668
imp 18669 89
imp 18670 119
imp 7663 18671
all 18672
= 1095 3101
imp 18674 89
imp 1093 18675
imp 18676 89
imp 18677 89
all 18678
imp 18679 89
imp 1089 18680
imp 18681 89
imp 1085 18682
imp 18683 89
= 1108 3101
imp 18685 89
imp 1093 18686
imp 18687 89
imp 18688 89
all 18689
imp 18690 89
imp 1089 18691
imp 18692 89
imp 1107 18693
imp 18694 89
imp 18695 119
imp 18684 18696
all 18697
all 18698
spec 1124 1060 5698
spec 18699 371 18700
spec 18673 17 18701
spec 18659 1066 18702
mp 3726 18703 5698
* 371 1066
+ 18705 51
= 18706 1060
imp 18707 89
imp 4168 18708
imp 18709 89
= 18622 0
imp 1140 18711
+ 16231 17
* 371 18713
+ 18714 1
= 18715 8135
imp 18716 89
imp 1149 18717
imp 18718 89
imp 18719 89
all 18720
imp 18721 89
imp 1145 18722
imp 18723 89
imp 18712 18724
imp 18725 89
imp 18628 18726
imp 18650 7663
all 18728
= 1130 3289
imp 18730 89
imp 1129 18731
imp 18732 89
imp 18733 18684
all 18734
all 18735
spec 1138 1060 5698
spec 18736 371 18737
spec 18729 1066 18738
spec 18727 51 18739
mp 4168 5698 12870
+ 18623 51
= 18742 1
* 142 1164
+ 18744 3962
* 255 1150
+ 18746 3948
= 18747 1
+ 18744 142
+ 18746 255
= 18750 1
* 142 3948
* 255 15472
= 18753 1428
imp 15499 89
all 18755
imp 492 3810
= 2119 653
imp 18758 89
all 18759
imp 18760 89
imp 18761 89
imp 249 18762
imp 18763 89
imp 1458 18764
imp 18765 89
imp 18757 18766
imp 18767 89
imp 18768 89
all 18769
imp 18770 89
spec 2134 127 5698
spec 18771 371 18772
= 15472 142
= 15639 1
= 3715 255
imp 18776 89
imp 1149 18777
imp 18778 89
imp 18779 89
all 18780
imp 18781 89
imp 1145 18782
imp 18783 89
imp 3713 18784
imp 18785 89
= 3024 653
imp 18787 89
imp 1149 18788
imp 18789 89
imp 18790 89
all 18791
imp 18792 89
imp 1145 18793
imp 18794 89
imp 3022 18795
imp 18796 89
imp 3822 18776
imp 18797 18798
imp 3807 3836
imp 3876 18800
all 18801
= 1095 412
imp 18803 89
imp 1093 18804
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
imp 1089 18809
imp 18810 89
imp 1085 18811
imp 18812 89
imp 1084 3002
= 2101 412
imp 18815 89
all 18816
imp 18817 89
imp 18818 89
imp 1129 18819
imp 18820 89
imp 1089 18821
imp 18822 89
imp 18814 18823
imp 18824 89
= 1130 405
imp 18825 18826
imp 18813 18827
all 18828
all 18829
spec 2257 142 5698
spec 18830 371 18831
spec 18802 17 18832
spec 18799 1 18833
mp 18786 18834 5698
mp 15499 18835 5698
= 15639 3715
spec 3823 1 5698
mp 15499 18838 5698
subst 839 1 51 18839 6333
refl 15472
law 18841
subst 18837 51 1 18840 18842
subst 18775 1151 142 18836 18843
mp 18774 5698 18844
intro 18845
gen 18846
mp 18756 18773 18847
intro 18848
dne 18849
refl 18752
law 18851
subst 18754 3948 127 18850 18852
+ 16707 142
+ 16707 18854
= 1 18753
= 18753 1
* 142 15705
* 255 15811
= 18859 1
+ 16707 16707
+ 142 18861
+ 2350 2350
+ 255 18863
= 18864 1
+ 142 16707
+ 16707 18866
+ 255 2350
+ 2350 18868
+ 2350 1
= 18869 18870
spec 18237 16707 18238
refl 18867
law 18873
subst 18871 18866 18854 18872 18874
+ 255 18870
+ 2350 14000
= 18876 18877
+ 653 8
+ 5 14110
= 18879 18880
all 18881
spec 34 142 5698
spec 18882 16707 18883
spec 18878 16707 18884
subst 18865 18867 18855 18875 18885
* 142 51
* 142 15212
+ 18887 18888
* 255 51
* 255 15810
+ 18890 18891
= 18892 1
+ 142 18888
+ 255 18891
= 18895 14000
= 18891 1
+ 926 926
+ 14005 14005
= 18899 1
+ 16707 926
+ 2350 14005
= 18902 18870
= 1428 9658
spec 66 142 5698
spec 18904 5 18905
refl 18901
law 18907
subst 18903 926 16707 18906 18908
+ 1 14005
= 18899 18910
refl 18898
law 18912
subst 18911 926 16707 18906 18913
subst 18900 18901 18861 18909 18914
* 255 25
+ 14005 1428
= 18916 18917
* 653 8
+ 2047 2049
= 18919 18920
all 18921
spec 74 142 5698
spec 18922 5 18923
spec 18918 5 18924
subst 18897 18898 18861 18915 18925
refl 18894
law 18927
subst 18896 18888 18861 18926 18928
+ 1 18891
= 18892 18930
spec 53 142 5698
refl 18889
law 18933
subst 18931 18887 142 18932 18934
subst 18893 18894 18862 18929 18935
* 255 866
+ 18890 1428
= 18937 18938
spec 18922 51 18923
spec 18939 15212 18940
subst 18860 18889 18862 18936 18941
subst 18860 18862 18855 18886 18942
subst 18754 3948 15705 15891 18852
subst 18857 18858 18855 18943 18944
subst 18856 18752 18855 18945 18852
+ 18861 142
+ 18863 1
+ 2350 18870
= 18948 18949
+ 16667 5
+ 18951 1
+ 16667 8
= 18952 18953
all 18954
spec 23 16707 5698
spec 18955 16707 18956
spec 18950 142 18957
= 18750 18236
= 18746 1
= 18746 1428
refl 18744
law 18962
subst 18961 1164 15212 15889 18963
subst 18960 18888 18861 18926 18964
refl 18749
law 18966
subst 18959 18744 18861 18965 18967
subst 18751 18947 18855 18958 18968
subst 18751 18855 18752 18946 18969
subst 18751 18752 1060 18853 18970
+ 18746 1
= 18747 18972
imp 3822 89
all 18974
imp 492 3216
= 2119 405
imp 18977 89
all 18978
imp 18979 89
imp 18980 89
imp 249 18981
imp 18982 89
imp 1458 18983
imp 18984 89
imp 18976 18985
imp 18986 89
imp 18987 89
all 18988
imp 18989 89
spec 2134 142 5698
spec 18990 371 18991
= 3948 255
= 3715 405
imp 18994 89
imp 1149 18995
imp 18996 89
imp 18997 89
all 18998
imp 18999 89
imp 1145 19000
imp 19001 89
imp 3713 19002
imp 19003 89
imp 3807 4642
imp 19004 19005
imp 1140 3002
= 3500 412
imp 19008 89
all 19009
imp 19010 89
imp 19011 89
imp 1149 19012
imp 19013 89
imp 1145 19014
imp 19015 89
imp 19007 19016
imp 19017 89
= 1165 405
imp 19018 19019
imp 3835 19020
all 19021
= 1095 477
imp 19023 89
imp 1093 19024
imp 19025 89
imp 19026 89
all 19027
imp 19028 89
imp 1089 19029
imp 19030 89
imp 1085 19031
imp 19032 89
imp 1084 11425
= 2101 477
imp 19035 89
all 19036
imp 19037 89
imp 19038 89
imp 1129 19039
imp 19040 89
imp 1089 19041
imp 19042 89
imp 19034 19043
imp 19044 89
= 1130 412
imp 19045 19046
imp 19033 19047
all 19048
all 19049
spec 2257 255 5698
spec 19050 371 19051
spec 19022 5 19052
spec 19006 1 19053
mp 4652 19054 5698
mp 3822 19055 5698
spec 3808 1 5698
mp 3822 19057 5698
subst 839 1 51 19058 6333
subst 15537 51 1 19059 15559
subst 15474 1165 255 19056 19060
mp 18993 5698 19061
intro 19062
gen 19063
mp 18975 18992 19064
intro 19065
dne 19066
refl 18745
law 19068
subst 18973 3962 142 19067 19069
subst 18748 18749 1060 18971 19070
+ 1 18861
+ 1 19072
+ 51 19073
= 1 18747
+ 51 1177
+ 18861 19076
+ 18863 15705
= 19078 1
+ 1 16707
+ 1 19080
+ 51 19081
+ 16707 19082
+ 5 2350
+ 5 19084
+ 51 19085
+ 2350 19086
= 19087 1
+ 16707 19081
+ 51 19089
+ 2350 19085
+ 51 19091
= 19092 866
= 19091 1
+ 16707 19080
+ 1 19095
+ 2350 19084
+ 5 19097
= 19098 8
+ 2350 8
+ 5 18870
= 19100 19101
+ 16667 1
+ 5 19103
= 18953 19104
all 19105
spec 34 16707 5698
spec 19106 1 19107
spec 19102 16707 19108
refl 19096
law 19110
subst 19099 19095 19072 19109 19111
spec 19102 19080 19108
subst 19094 19096 19073 19112 19113
refl 19090
law 19115
subst 19093 19089 19073 19114 19116
+ 2350 866
+ 51 18870
= 19118 19119
spec 19106 51 19107
spec 19120 19081 19121
subst 19088 19090 19074 19117 19122
+ 16707 19076
+ 16707 19124
+ 2350 15705
+ 2350 19126
= 19127 18870
= 19126 1
+ 16707 1177
+ 51 19130
+ 2350 15212
+ 51 19132
= 19133 866
= 19132 1
+ 16707 1
+ 1 19136
+ 2350 5
+ 5 19138
= 19139 8
+ 1 2350
= 18870 19141
spec 15 16707 5698
spec 19142 1 19143
refl 19137
law 19145
subst 19140 19136 19080 19144 19146
spec 19102 1 19108
subst 19135 19137 19081 19147 19148
refl 19131
law 19150
subst 19134 19130 19081 19149 19151
spec 19120 1177 19121
subst 19129 19131 19082 19152 19153
refl 19125
law 19155
subst 19128 19124 19082 19154 19156
spec 18950 19076 18957
subst 19079 19125 19083 19157 19158
subst 19079 19083 19074 19123 19159
+ 18861 3962
+ 18863 3948
= 19162 18948
= 3948 1
+ 1177 51
= 15814 1
+ 1 866
+ 5 866
= 19168 6373
spec 34 1 5698
spec 33 51 19170
spec 19169 1 19171
+ 1 13490
= 15820 8
refl 19173
law 19175
subst 19174 13490 866 14566 19176
+ 15212 1
+ 5 8
= 19178 19179
spec 23 1 5698
spec 22 1 19181
spec 19180 51 19182
subst 19166 19173 19167 19177 19183
subst 19166 19167 19076 19172 19184
= 3948 13490
= 15866 1
= 15869 1
+ 1 55
= 15872 8
refl 19189
law 19191
subst 19190 55 1 14586 19192
= 15869 15265
refl 13453
law 19195
subst 19194 55 1 14586 19196
subst 19188 19189 1177 19193 19197
spec 13454 1 13460
subst 19187 13453 1177 19198 19199
= 1164 64
subst 19201 371 6359 6409 16043
subst 15963 13452 1177 19200 19202
refl 3962
law 19204
subst 19186 3488 1177 19203 19205
subst 19164 19165 19076 19185 19206
refl 19161
law 19208
subst 19163 3962 19076 19207 19209
+ 1 3948
= 18747 19211
subst 19212 18744 18861 18965 19069
subst 18748 19161 19077 19210 19213
subst 18748 19077 19074 19160 19214
subst 19075 18745 19074 19215 19069
+ 19073 51
+ 5 18863
+ 5 19218
+ 19219 51
= 19220 1
+ 51 19072
+ 1 19222
spec 19169 19072 19171
+ 19072 51
+ 1 19225
+ 19218 51
+ 5 19227
= 19228 8
= 19227 1
+ 51 18861
+ 1 19231
spec 19169 18861 19171
+ 18861 51
+ 1 19234
+ 18863 51
+ 5 19236
= 19237 8
= 19236 1
+ 51 16707
+ 16707 19240
spec 19120 16707 19121
+ 16707 51
+ 16707 19243
+ 2350 51
+ 2350 19245
= 19246 18870
spec 19142 51 19143
refl 19244
law 19249
subst 19247 19243 19240 19248 19250
spec 18950 51 18957
subst 19239 19244 19241 19251 19252
subst 19239 19241 19231 19242 19253
refl 19235
law 19255
subst 19238 19234 19231 19254 19256
+ 19218 1
+ 5 18948
= 19258 19259
spec 22 18861 19181
spec 19260 51 19261
subst 19230 19235 19232 19257 19262
subst 19230 19232 19222 19233 19263
refl 19226
law 19265
subst 19229 19225 19222 19264 19266
+ 19219 1
+ 5 19258
= 19268 19269
spec 22 19072 19181
spec 19270 51 19271
subst 19221 19226 19223 19267 19272
subst 19221 19223 19074 19224 19273
= 18742 13490
= 18623 1
* 6359 19080
* 6359 19084
= 19278 1
+ 19080 19080
+ 19084 19084
= 19281 1
+ 19084 1
= 19283 19101
spec 22 16707 19181
spec 19284 19080 19285
subst 19282 19096 19073 19112 19286
* 51 19080
+ 19288 19288
* 51 19084
+ 19290 19290
= 19291 1
+ 19080 19288
+ 19084 19290
= 19294 19283
= 19290 1
* 51 16707
+ 55 19297
* 51 2350
+ 373 19299
= 19300 1
+ 1 19297
+ 5 19299
= 19303 8
spec 56 16707 5698
refl 19302
law 19306
subst 19304 19297 16707 19305 19307
+ 1 19299
= 19300 19309
refl 19298
law 19311
subst 19310 55 1 14586 19312
subst 19301 19302 19080 19308 19313
spec 13438 1 13439
spec 13437 16707 19315
subst 19296 19298 19080 19314 19316
refl 19293
law 19318
subst 19295 19288 19080 19317 19319
+ 1 19290
= 19291 19321
refl 19289
law 19323
subst 19322 19288 19080 19317 19324
subst 19292 19293 19280 19320 19325
spec 13454 19080 13460
subst 19279 19289 19280 19326 19327
subst 19279 19280 19073 19287 19328
* 6359 1066
* 6359 18622
= 19331 13452
= 18622 1
= 18622 13
refl 1066
law 19335
subst 19334 926 16707 18906 19336
subst 19333 19136 19080 19144 19337
refl 19330
law 19339
subst 19332 1066 19080 19338 19340
* 1 18622
= 18623 19342
refl 18705
law 19344
subst 19343 371 6359 6409 19345
subst 19276 19330 19277 19341 19346
subst 19276 19277 19073 19329 19347
refl 18706
law 19349
subst 19275 18705 19073 19348 19350
subst 18743 19217 19074 19274 19351
subst 18743 19074 18745 19216 19352
subst 18743 18745 1060 19071 19353
mp 18707 18741 19354
intro 19355
mp 18710 18740 19356
mp 18635 18704 19357
intro 19358
intro 19359
intro 19360
gen 19361
gen 19362
gen 19363
intro 19364
intro 19365
gen 19366
gen 19367
mp 3748 18619 19368
intro 19369
spec 18065 1 18066
= 3678 17909
imp 19372 89
all 19373
imp 19374 89
imp 19375 89
all 19376
imp 19377 89
= 3678 16223
imp 19379 89
all 19380
imp 19381 89
imp 19382 89
all 19383
imp 19384 89
imp 16352 3686
imp 19385 19386
spec 17964 1 17965
spec 17963 5 19388
spec 19387 0 19389
imp 16352 16284
spec 16294 5 16295
spec 19391 1 19392
mp 3686 19393 5698
mp 16292 19390 19394
= 3488 17
imp 19396 89
all 19397
imp 19398 89
spec 17980 5 17981
imp 1951 19399
imp 19399 1951
imp 19402 89
imp 19401 19403
spec 3497 5 5698
mp 19401 5698 5698
intro 19406
intro 19407
mp 19404 19405 19408
intro 19409
dne 19410
mp 1951 19411 5698
mp 19399 19400 19412
mp 19378 19395 19413
mp 17979 19371 19414
mp 3492 15432 19415
intro 19416
mp 3687 5698 19417
mp 19402 5698 5698
intro 19419
intro 19420
mp 19404 19405 19421
intro 19422
dne 19423
spec 18065 5 18066
imp 3686 16275
imp 17892 19426
all 19427
spec 17964 5 17965
spec 19428 1 19429
spec 17962 0 19430
mp 16292 16355 19394
mp 3686 19431 19432
spec 17980 1 17981
mp 3492 19434 13343
mp 17979 19433 19435
mp 19378 19425 19436
mp 19399 19424 19437
intro 19438
mp 3688 19418 19439
intro 19440
intro 19441
mp 3692 5698 19442
= 12795 3679
imp 19444 89
all 19445
imp 19446 89
imp 19447 89
all 19448
imp 19449 89
imp 19450 16352
imp 16192 19451
spec 19428 51 19429
spec 19452 1 19453
subst 16275 1 51 15556 16333
mp 16192 5698 19455
intro 19456
gen 19457
mp 15460 15465 19458
intro 19459
dne 19460
mp 16184 19454 19461
spec 16293 51 16296
imp 1953 3712
imp 3712 1953
imp 19465 89
imp 19464 19466
spec 3676 5 5698
mp 19464 5698 5698
intro 19469
intro 19470
mp 19467 19468 19471
intro 19472
dne 19473
imp 15541 1951
imp 1951 15541
imp 19476 89
imp 19475 19477
mp 19476 5698 5698
intro 19479
intro 19480
mp 19478 5698 19481
intro 19482
dne 19483
mp 1951 19484 5698
mp 15541 5698 19485
intro 19486
mp 1953 19474 19487
spec 3711 1 19488
mp 3511 19489 5698
subst 16352 1 51 19490 16371
mp 16184 5698 19491
intro 19492
gen 19493
mp 16343 16345 19494
intro 19495
dne 19496
mp 16177 19463 19497
mp 19450 19462 19498
mp 3686 5698 19499
intro 19500
= 16185 17909
imp 19502 89
all 19503
imp 19504 89
imp 19505 89
all 19506
imp 19507 89
imp 17932 16352
imp 19508 19509
spec 19428 0 19429
spec 19510 1 19511
mp 19378 19512 19413
spec 16293 0 16296
mp 3687 5698 5698
intro 19515
intro 19516
mp 3690 5698 19517
intro 19518
dne 19519
mp 1951 19520 5698
mp 3487 13342 19521
mp 3492 19434 19522
mp 17979 19514 19523
mp 17932 19513 19524
mp 3686 5698 19525
intro 19526
mp 1953 19501 19527
intro 19528
dne 19529
intro 19530
mp 3693 19443 19531
intro 19532
gen 19533
gen 19534
mp 3698 19370 19535
intro 19536
imp 3710 3512
spec 3514 5 5698
spec 19538 1 19539
mp 3511 19540 5698
imp 206 19399
imp 19399 206
imp 19543 89
imp 19542 19544
= 3488 127
imp 19546 89
all 19547
imp 19548 89
imp 206 19549
imp 19549 206
imp 19551 89
imp 19550 19552
imp 19553 89
imp 3710 19554
= 70 142
imp 19556 89
all 19557
imp 19558 89
imp 206 19559
imp 19559 206
imp 19561 89
imp 19560 19562
imp 19563 89
imp 3653 19564
all 19565
spec 3631 5 5698
spec 19566 371 19567
spec 19555 1 19568
mp 3511 19569 5698
mp 19542 5698 5698
intro 19571
intro 19572
mp 19545 19570 19573
intro 19574
dne 19575
mp 206 19576 5698
mp 19399 19424 19577
mp 1951 5698 19578
intro 19579
mp 207 19541 19580
intro 19581
gen 19582
intro 19583
mp 3672 5698 19584
= 0 51
= 866 51
imp 19587 89
all 19588
imp 19589 89
spec 13861 51 13862
spec 1395 0 5698
mp 19590 19591 19592
imp 3710 206
all 19594
imp 1951 19595
imp 19595 1951
imp 19597 89
imp 19596 19598
spec 3667 5 5698
mp 19596 5698 5698
intro 19601
intro 19602
mp 19599 19600 19603
intro 19604
dne 19605
mp 1951 19606 5698
spec 19594 1 19607
mp 3511 19608 5698
subst 839 1 0 19609 6333
subst 13840 1 51 16354 19610
mp 19586 19593 19611
mp 89 5698 19612
intro 19613
gen 19614
mp 16343 16345 19615
intro 19616
dne 19617
intro 19618
intro 19619
mp 3673 19585 19620
intro 19621
gen 19622
mp 3677 19537 19623
intro 19624
+ 127 69
+ 0 70
= 19626 19627
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
all 19632
imp 19633 89
imp 2130 206
all 19635
imp 870 19636
imp 19634 19637
spec 3659 1 5698
spec 3658 0 19639
spec 19638 371 19640
mp 17979 19641 19435
= 6359 371
spec 1143 51 5698
mp 19643 19644 12861
intro 19645
mp 1145 19642 19646
intro 19647
mp 3663 5698 19648
spec 19594 1 5698
mp 3511 19650 5698
subst 16352 1 0 19651 16371
mp 19378 5698 19652
intro 19653
gen 19654
mp 16343 16345 19655
intro 19656
dne 19657
mp 17979 19371 19658
mp 3492 15432 19659
intro 19660
mp 3664 19649 19661
intro 19662
gen 19663
mp 3668 19625 19664
intro 19665
imp 1093 119
imp 957 19667
imp 2003 19668
all 19669
spec 2839 5 5698
spec 19670 1 19671
spec 2837 17 19672
+ 255 163
= 19674 2259
imp 19675 89
all 19676
imp 19677 89
imp 19678 89
all 19679
imp 19680 89
+ 653 928
= 2188 19682
imp 19683 89
all 19684
imp 19685 89
imp 19686 89
all 19687
imp 19688 89
+ 653 926
= 19690 2189
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
all 19695
imp 19696 89
imp 19697 2196
imp 19689 19698
+ 127 2049
= 18127 19700
imp 19701 89
all 19702
imp 19703 89
imp 19704 89
all 19705
imp 19706 89
= 18127 2059
imp 19708 89
all 19709
imp 19710 89
imp 19711 89
all 19712
imp 19713 89
imp 2066 19714
imp 19707 19715
all 19716
all 19717
spec 2015 5 5698
spec 19718 1 19719
spec 2013 127 19720
spec 19699 17 19721
imp 1084 2911
= 2101 255
imp 19724 89
all 19725
imp 19726 89
imp 19727 89
imp 1129 19728
imp 19729 89
imp 1089 19730
imp 19731 89
imp 19723 19732
imp 19733 89
= 2197 19682
imp 19735 89
all 19736
imp 19737 89
imp 19738 89
all 19739
imp 19740 89
imp 19734 19741
+ 405 498
= 2176 19743
imp 19744 89
all 19745
imp 19746 89
imp 19747 89
all 19748
imp 19749 89
imp 18768 19750
all 19751
spec 2269 127 5698
spec 19752 5 19753
spec 19742 1 19754
mp 3653 19755 5698
mp 16364 19722 19756
mp 19681 19757 5698
mp 2266 19673 19758
mp 3650 5698 5698
intro 19760
intro 19761
mp 3652 5698 19762
intro 19763
dne 19764
= 866 276
imp 19766 89
all 19767
imp 19768 89
= 866 253
imp 19770 89
all 19771
imp 19772 89
imp 13653 870
imp 19773 19774
spec 13868 183 13869
spec 19775 5 19776
= 2 127
imp 19778 89
all 19779
imp 19780 89
imp 112 1395
spec 190 0 5698
spec 19782 17 19783
spec 112 17 5698
mp 19781 19784 19785
mp 19769 19777 19786
mp 13694 19787 5698
mp 1458 19765 19788
mp 3648 19789 14154
intro 19790
dne 19791
mp 249 19759 19792
mp 13694 19793 5698
intro 19794
gen 19795
intro 19796
intro 19797
gen 19798
gen 19799
gen 19800
mp 3660 19666 19801
intro 19802
+ 142 163
= 19804 2177
imp 19805 89
all 19806
imp 19807 89
imp 19808 89
all 19809
imp 19810 89
= 2197 2842
imp 19812 89
all 19813
imp 19814 89
imp 19815 89
all 19816
imp 19817 89
imp 19818 2165
spec 2186 5 5698
spec 19819 17 19820
= 2841 2189
imp 19822 89
all 19823
imp 19824 89
imp 19825 89
all 19826
imp 19827 89
= 2964 1987
imp 19829 89
all 19830
imp 19831 89
imp 19832 89
all 19833
imp 19834 89
imp 2003 19835
all 19836
spec 2208 5 5698
spec 19837 1 19838
spec 2206 17 19839
+ 255 928
= 2197 19841
imp 19842 89
all 19843
imp 19844 89
imp 19845 89
all 19846
imp 19847 89
imp 2112 19848
spec 16328 5 16329
spec 19849 1 19850
mp 2130 19851 5698
mp 2266 19840 19852
subst 19828 1 0 5698 19853
mp 19811 19821 19854
intro 19855
mp 3624 5698 19856
= 2101 0
imp 19858 89
all 19859
imp 19860 89
imp 19861 89
imp 1129 19862
imp 19863 89
imp 1089 19864
imp 19865 89
imp 1107 19866
imp 19867 89
imp 19868 89
all 19869
imp 3616 89
all 19871
imp 19872 89
spec 2134 0 5698
spec 19873 5 19874
imp 2271 206
+ 928 5
= 19877 0
imp 19878 89
all 19879
imp 19880 89
imp 19881 89
imp 1093 19882
imp 19883 89
imp 1515 19884
imp 19885 89
imp 19876 19886
imp 19887 89
imp 19888 206
spec 3618 17 5698
spec 19889 1 19890
mp 19868 19891 5698
imp 2849 119
imp 119 2849
imp 19894 89
imp 19893 19895
= 17 142
imp 2271 19897
+ 928 127
= 19899 255
imp 19900 89
all 19901
imp 19902 89
imp 19903 89
imp 14277 19904
imp 19905 89
imp 1515 19906
imp 19907 89
imp 19898 19908
imp 19909 89
imp 2926 1072
imp 1072 2926
imp 19912 89
imp 19911 19913
imp 19914 89
imp 19888 19915
imp 19910 19916
= 5 255
imp 3543 19918
= 3550 653
imp 19920 89
all 19921
imp 19922 89
imp 19923 89
imp 1632 19924
imp 19925 89
imp 3549 19926
imp 19927 89
imp 19919 19928
imp 19929 89
imp 3543 206
= 3563 0
imp 19932 89
all 19933
imp 19934 89
imp 19935 89
imp 994 19936
imp 19937 89
imp 3549 19938
imp 19939 89
imp 19931 19940
imp 19941 89
+ 405 2047
+ 0 2049
= 19943 19944
imp 19945 89
all 19946
imp 19947 89
imp 19948 89
all 19949
imp 19950 89
imp 19951 119
imp 119 19951
imp 19953 89
imp 19952 19954
imp 19955 89
imp 19942 19956
imp 19930 19957
all 19958
= 5 653
imp 10849 19960
= 866 653
imp 19962 89
all 19963
imp 19964 89
+ 2049 17
= 19966 405
imp 19967 89
all 19968
imp 19969 89
imp 19970 89
imp 1705 19971
imp 19972 89
imp 19965 19973
imp 19974 89
imp 19961 19975
imp 19976 89
imp 10849 913
+ 2049 5
= 19979 127
imp 19980 89
all 19981
imp 19982 89
imp 19983 89
imp 1756 19984
imp 19985 89
imp 19965 19986
imp 19987 89
imp 19978 19988
imp 19989 89
+ 412 9741
+ 142 3011
= 19991 19992
imp 19993 89
all 19994
imp 19995 89
imp 19996 89
all 19997
imp 19998 89
imp 19999 119
imp 119 19999
imp 20001 89
imp 20000 20002
imp 20003 89
imp 19990 20004
imp 19977 20005
all 20006
all 20007
imp 10986 3544
= 866 405
imp 20010 89
all 20011
imp 20012 89
+ 3011 17
= 20014 142
imp 20015 89
all 20016
imp 20017 89
imp 20018 89
imp 2633 20019
imp 20020 89
imp 20013 20021
imp 20022 89
imp 20009 20023
imp 20024 89
imp 10986 913
+ 3011 5
= 20027 127
imp 20028 89
all 20029
imp 20030 89
imp 20031 89
imp 673 20032
imp 20033 89
imp 20013 20034
imp 20035 89
imp 20026 20036
imp 20037 89
+ 142 3233
= 18473 20039
imp 20040 89
all 20041
imp 20042 89
imp 20043 89
all 20044
imp 20045 89
imp 20046 119
imp 119 20046
imp 20048 89
imp 20047 20049
imp 20050 89
imp 20038 20051
imp 20025 20052
all 20053
all 20054
all 20055
spec 3585 17 5698
spec 20056 127 20057
spec 20008 0 20058
spec 19959 5 20059
spec 19917 1 20060
mp 3599 20061 5698
mp 19868 20062 5698
mp 19893 5698 5698
intro 20064
intro 20065
mp 19896 20063 20066
intro 20067
dne 20068
= 928 5
imp 20070 89
all 20071
imp 20072 89
= 2964 2919
imp 20074 89
all 20075
imp 20076 89
imp 20077 89
all 20078
imp 20079 89
imp 20073 20080
spec 2221 17 5698
spec 20081 127 20082
mp 2336 20083 5698
mp 2849 20069 20084
subst 1072 1 0 19892 20085
mp 492 5698 20086
intro 20087
gen 20088
mp 19870 19875 20089
intro 20090
dne 20091
intro 20092
mp 3625 19857 20093
intro 20094
intro 20095
gen 20096
gen 20097
gen 20098
mp 3632 19803 20099
intro 20100
= 0 0
imp 492 20102
+ 70 0
= 20104 0
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
imp 1458 20109
imp 20110 89
imp 1458 20111
imp 20112 89
imp 20103 20113
imp 20114 89
= 3588 0
imp 20116 89
all 20117
imp 20118 89
imp 20119 89
imp 858 20120
imp 20121 89
imp 1089 20122
imp 20123 89
imp 1085 20124
imp 20125 89
imp 19868 119
imp 20126 20127
imp 2271 492
= 2274 0
imp 20130 89
all 20131
imp 20132 89
imp 20133 89
imp 957 20134
imp 20135 89
imp 1515 20136
imp 20137 89
imp 20129 20138
imp 20139 89
imp 19888 119
imp 20140 20141
all 20142
all 20128
all 20144
spec 3604 0 5698
spec 20145 5 20146
spec 20143 1 20147
spec 20128 0 20148
mp 3616 20149 5698
intro 13881
mp 20103 5698 20151
mp 1458 5698 5698
* 5 0
+ 20154 0
= 20155 0
spec 20106 0 5698
* 17 0
+ 20158 0
= 20159 1
= 20159 12862
mul0 5
law 20162
refl 20155
law 20164
subst 20161 20154 0 20163 20165
subst 20160 15388 0 15390 20166
mp 20156 20157 20167
intro 20168
mp 20108 20153 20169
intro 20170
intro 20171
mp 20112 20152 20172
intro 20173
mp 20115 20150 20174
intro 20175
gen 20176
gen 20177
mp 3619 20101 20178
intro 20179
imp 14277 3590
imp 20181 89
= 2274 255
imp 20183 89
all 20184
imp 20185 89
imp 20186 89
imp 957 20187
imp 20188 89
= 127 17
imp 1059 20184
imp 20191 89
imp 20190 89
imp 119 20193
= 254 255
imp 20195 89
all 20196
imp 20197 89
+ 926 127
= 20199 255
imp 20200 89
imp 20198 20201
imp 20202 89
= 3339 653
imp 20204 89
all 20205
imp 20206 89
+ 14005 142
= 20208 653
imp 20209 89
imp 20207 20210
imp 20211 89
+ 1426 1
= 20213 653
imp 20214 89
imp 1756 20215
imp 20216 89
= 142 1
imp 20218 89
imp 37 20219
imp 20220 89
imp 20217 20221
imp 20212 20222
= 4210 405
imp 20224 89
all 20225
imp 20226 89
+ 16231 255
= 20228 405
imp 20229 89
imp 20227 20230
imp 20231 89
+ 2047 1
= 20233 405
imp 20234 89
imp 673 20235
imp 20236 89
= 255 1
imp 20238 89
imp 1071 20239
imp 20240 89
imp 20237 20241
imp 20232 20242
all 20243
= 388 412
imp 20245 89
all 20246
imp 20247 89
* 405 142
+ 20249 17
= 20250 412
imp 20251 89
imp 20248 20252
imp 20253 89
+ 9741 1
= 20255 412
imp 20256 89
imp 4230 20257
imp 20258 89
= 142 5
imp 20260 1073
imp 20261 89
imp 20259 20262
imp 20254 20263
all 20264
all 20265
= 388 477
imp 20267 89
all 20268
imp 20269 89
+ 9859 17
= 20271 477
imp 20272 89
imp 20270 20273
imp 20274 89
+ 3231 1
= 20276 477
imp 20277 89
imp 4509 20278
imp 20279 89
imp 20280 1075
imp 20275 20281
all 20282
all 20283
all 20284
= 1061 487
imp 20286 89
imp 1059 20287
imp 20288 89
= 1066 487
imp 20290 89
imp 994 20291
imp 20292 89
imp 20293 1075
imp 20289 20294
all 20295
all 20296
all 20297
all 20298
spec 1082 255 5698
spec 20299 142 20300
spec 20285 5 20301
spec 20266 127 20302
spec 20244 1 20303
spec 20223 17 20304
mp 20203 20305 5698
mp 20192 20306 5698
mp 20190 5698 5698
intro 20308
intro 20309
mp 20194 20307 20310
intro 20311
dne 20312
intro 20313
mp 1059 5698 5698
mp 20183 20315 5698
intro 20316
mp 20192 20314 20317
mp 20190 5698 20318
intro 20319
gen 20320
mp 20185 5698 20321
intro 20322
dne 20323
intro 20324
mp 20186 5698 5698
intro 20326
intro 20327
mp 20188 5698 20328
intro 20329
dne 20330
mp 20186 20325 20331
intro 20332
mp 957 5698 5698
intro 20334
intro 20335
mp 20188 5698 20336
intro 20337
dne 20338
mp 957 20333 20339
intro 20340
= 5 142
imp 2271 20342
imp 1515 20189
imp 20344 89
imp 20343 20345
mp 20344 5698 5698
intro 20347
intro 20348
mp 20346 5698 20349
intro 20350
dne 20351
= 0 127
imp 20353 89
= 2 142
imp 20355 89
all 20356
imp 20357 89
spec 13843 127 13844
spec 112 127 5698
mp 20358 20359 20360
subst 206 0 127 5698 13881
mp 2271 5698 20362
intro 20363
mp 20354 20361 20364
mp 1515 20352 20365
mp 20189 20341 20366
intro 20367
mp 14277 5698 5698
mp 3589 20369 5698
intro 20370
mp 20182 20368 20371
mp 37 5698 20372
intro 20373
gen 20374
mp 3591 5698 20375
intro 20376
dne 20377
intro 20378
mp 3592 5698 5698
intro 20380
intro 20381
mp 3594 5698 20382
intro 20383
dne 20384
mp 3592 20379 20385
intro 20386
mp 858 5698 5698
intro 20388
intro 20389
mp 3594 5698 20390
intro 20391
dne 20392
mp 858 20387 20393
intro 20394
mp 3596 5698 5698
intro 20396
intro 20397
mp 3598 5698 20398
intro 20399
dne 20400
imp 13860 89
spec 13843 17 13844
mp 19781 20403 19785
subst 206 0 17 5698 13881
mp 1084 5698 20405
intro 20406
mp 20402 20404 20407
mp 1089 20401 20408
mp 3595 20395 20409
mp 119 5698 20410
intro 20411
mp 2100 5698 5698
intro 20413
intro 20414
mp 2111 5698 20415
intro 20416
dne 20417
mp 1084 20418 5698
subst 839 1 127 20419 6333
mp 3587 5698 5698
intro 20421
intro 20422
mp 3598 5698 20423
intro 20424
dne 20425
mp 1084 20426 5698
subst 1072 127 1 20420 20427
mp 119 5698 20428
intro 20429
mp 2323 20412 20430
intro 20431
dne 20432
intro 20433
intro 20434
gen 20435
gen 20436
gen 20437
gen 20438
mp 3605 20180 20439
intro 20440
imp 3543 89
= 18454 18328
imp 20443 89
all 20444
imp 20445 89
imp 20446 89
all 20447
imp 20448 89
= 388 653
imp 20450 89
all 20451
imp 20452 89
imp 1756 1072
imp 20453 20454
imp 20449 20455
imp 673 119
imp 2633 20457
imp 18363 20458
all 20459
spec 2839 142 5698
spec 20460 5 20461
spec 20456 1 20462
= 2048 2059
imp 20464 89
all 20465
imp 20466 89
imp 20467 89
all 20468
imp 20469 89
+ 255 2049
= 2058 20471
imp 20472 89
all 20473
imp 20474 89
imp 20475 89
all 20476
imp 20477 89
+ 653 3011
= 18454 20479
imp 20480 89
all 20481
imp 20482 89
imp 20483 89
all 20484
imp 20485 89
= 18107 18328
imp 20487 89
all 20488
imp 20489 89
imp 20490 89
all 20491
imp 20492 89
imp 20493 20449
imp 20486 20494
= 18473 18356
imp 20496 89
all 20497
imp 20498 89
imp 20499 89
all 20500
imp 20501 89
imp 18363 20502
imp 18480 20503
all 20504
spec 18402 5 18403
spec 20505 127 20506
spec 20495 1 20507
imp 10849 2911
= 19979 255
imp 20510 89
all 20511
imp 20512 89
imp 20513 89
imp 1756 20514
imp 20515 89
imp 19965 20516
imp 20517 89
imp 20509 20518
imp 20519 89
+ 17 9741
= 20521 20479
imp 20522 89
all 20523
imp 20524 89
imp 20525 89
all 20526
imp 20527 89
imp 20520 20528
spec 19752 142 19753
spec 20529 5 20530
mp 3561 20531 5698
mp 20478 20508 20532
+ 255 9741
= 20534 18328
imp 20535 89
all 20536
imp 20537 89
imp 20538 89
all 20539
imp 20540 89
imp 20541 20493
imp 18115 20542
= 18417 18356
imp 20544 89
all 20545
imp 20546 89
imp 20547 89
all 20548
imp 20549 89
imp 18363 20550
imp 18424 20551
all 20552
spec 18402 127 18403
spec 20553 17 20554
spec 20543 1 20555
mp 2057 20556 5698
+ 17 2047
= 20558 2050
imp 20559 89
all 20560
imp 20561 89
imp 20562 89
all 20563
imp 20564 89
+ 127 9741
= 20566 18328
imp 20567 89
all 20568
imp 20569 89
imp 20570 89
all 20571
imp 20572 89
= 20521 18455
imp 20574 89
all 20575
imp 20576 89
imp 20577 89
all 20578
imp 20579 89
imp 20573 20580
+ 17 3231
= 20582 18347
imp 20583 89
all 20584
imp 20585 89
imp 20586 89
all 20587
imp 20588 89
imp 18363 20589
all 20590
spec 2208 142 5698
spec 20591 1 20592
spec 20581 17 20593
imp 10849 2099
= 19979 142
imp 20596 89
all 20597
imp 20598 89
imp 20599 89
imp 1756 20600
imp 20601 89
imp 19965 20602
imp 20603 89
imp 20595 20604
imp 20605 89
= 20521 18108
imp 20607 89
all 20608
imp 20609 89
imp 20610 89
all 20611
imp 20612 89
imp 20606 20613
spec 16328 142 16329
spec 20614 1 20615
mp 3574 20616 5698
mp 20565 20594 20617
mp 19714 20557 20618
mp 20470 20533 20619
mp 2066 20463 20620
mp 3558 5698 5698
intro 20622
intro 20623
mp 3560 5698 20624
intro 20625
dne 20626
= 0 142
imp 20628 89
= 2 255
imp 20630 89
all 20631
imp 20632 89
spec 13843 142 13844
spec 112 142 5698
mp 20633 20634 20635
subst 206 0 142 5698 13881
mp 3543 5698 20637
intro 20638
mp 20629 20636 20639
mp 3549 20627 20640
mp 1632 5698 5698
intro 20642
intro 20643
mp 3556 20641 20644
intro 20645
dne 20646
mp 1632 20621 20647
mp 3571 5698 5698
intro 20649
intro 20650
mp 3573 5698 20651
intro 20652
dne 20653
mp 3549 20654 20640
mp 994 5698 5698
intro 20656
intro 20657
mp 3569 20655 20658
intro 20659
dne 20660
mp 994 20648 20661
mp 119 5698 20662
intro 20663
mp 3562 5698 5698
intro 20665
intro 20666
mp 3573 5698 20667
intro 20668
dne 20669
mp 3543 20670 5698
subst 839 1 17 20671 6333
+ 255 3526
+ 142 48
= 20673 20674
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
imp 20681 20190
imp 20190 20681
imp 20683 89
imp 20682 20684
+ 653 3526
= 20686 3528
imp 20687 89
all 20688
imp 20689 89
imp 20690 89
all 20691
imp 20692 89
imp 20693 20218
imp 20218 20693
imp 20695 89
imp 20694 20696
imp 20697 89
spec 3541 127 5698
spec 20698 17 20699
mp 20682 5698 5698
intro 20701
intro 20702
mp 20685 20700 20703
intro 20704
dne 20705
+ 653 69
+ 255 70
= 20707 20708
imp 20709 89
all 20710
imp 20711 89
imp 20712 89
all 20713
imp 20714 89
subst 20715 142 0 5698 5698
mp 20681 20706 20716
subst 20218 17 1 20672 20717
mp 3545 5698 5698
intro 20719
intro 20720
mp 3560 5698 20721
intro 20722
dne 20723
mp 3543 20724 5698
subst 1072 127 1 20718 20725
mp 119 5698 20726
intro 20727
mp 20442 20664 20728
intro 20729
dne 20730
intro 20731
mp 3575 5698 20732
= 2058 2050
imp 20734 89
all 20735
imp 20736 89
imp 20737 89
all 20738
imp 20739 89
= 2048 19700
imp 20741 89
all 20742
imp 20743 89
imp 20744 89
all 20745
imp 20746 89
= 18107 19992
imp 20748 89
all 20749
imp 20750 89
imp 20751 89
all 20752
imp 20753 89
imp 20449 20493
imp 20754 20755
spec 20553 5 20554
spec 20756 17 20757
= 20521 19992
imp 20759 89
all 20760
imp 20761 89
imp 20762 89
all 20763
imp 20764 89
imp 20449 20765
spec 20591 5 20592
spec 20766 127 20767
mp 20478 20768 20532
mp 20747 20758 20769
subst 913 5 1 5698 6309
subst 20613 1 5 20771 20617
mp 20740 20770 20772
intro 20773
mp 3576 20733 20774
intro 20775
intro 20776
intro 20777
gen 20778
gen 20779
gen 20780
gen 20781
gen 20782
mp 3586 20441 20783
intro 20784
* 0 17
+ 142 20786
= 20787 1
= 3527 1
add0 17
law 20790
= 3527 128
spec 49 1 5698
refl 3528
law 20794
subst 20792 48 0 20793 20795
subst 20789 15783 17 20791 20796
subst 20788 3528 17 20797 5698
= 1 20787
= 20787 143
spec 49 5 5698
refl 3527
law 20802
subst 20800 3526 0 20801 20803
subst 20788 14920 127 14926 20804
subst 20799 3527 127 20805 20803
subst 20218 3527 17 20798 20806
mp 20190 5698 20807
intro 20808
gen 20809
mp 3531 5698 20810
intro 20811
dne 20812
mp 37 5698 20813
intro 20814
gen 20815
mp 3534 5698 20816
intro 20817
dne 20818
intro 20819
mp 3536 5698 20820
+ 142 3526
= 20822 3528
imp 20823 89
all 20824
imp 20825 89
imp 20826 89
all 20827
imp 20828 89
+ 17 3526
= 20830 3528
imp 20831 89
all 20832
imp 20833 89
imp 20834 89
all 20835
imp 20836 89
spec 3524 0 5698
spec 20837 5 20838
subst 20829 5 1 5698 20839
intro 20840
mp 3537 20821 20841
intro 20842
gen 20843
gen 20844
mp 3542 20785 20845
intro 20846
+ 5 20158
+ 5 70
= 20848 20849
imp 20850 89
all 20851
imp 20852 89
spec 3521 0 5698
+ 1 20154
= 20855 20855
spec 20851 0 5698
refl 20855
law 20858
mp 20856 20857 20859
intro 20860
mp 20853 20854 20861
intro 20862
gen 20863
gen 20864
mp 3525 20847 20865
intro 20866
spec 229 1 5698
spec 228 51 20868
spec 1476 1 5698
spec 1475 51 20870
mp 3508 5698 5698
intro 20872
intro 20873
mp 3510 5698 20874
intro 20875
dne 20876
spec 1395 51 5698
mp 1145 20877 20878
mp 1149 5698 5698
intro 20880
intro 20881
mp 3506 20879 20882
intro 20883
dne 20884
mp 1149 20871 20885
mp 13378 20869 20886
mp 206 5698 13882
intro 20888
mp 13841 13847 20889
mp 870 20887 20890
intro 20891
intro 20892
gen 20893
gen 20894
mp 3515 20867 20895
intro 20896
spec 19397 1 5698
subst 913 5 1177 5698 6309
subst 15963 1177 5 20899 19203
mp 3489 20898 20900
intro 20901
mp 19399 5698 20902
intro 20903
gen 20904
mp 3486 5698 20905
intro 20906
dne 20907
intro 20908
mp 3493 5698 20909
spec 1949 1 5698
subst 16041 3488 5 5698 16043
subst 1072 3488 1177 19203 20912
mp 3484 20911 20913
intro 20914
mp 1951 5698 20915
intro 20916
gen 20917
mp 3491 5698 20918
intro 20919
dne 20920
intro 20921
mp 3494 20910 20922
intro 20923
gen 20924
mp 3498 20897 20925
intro 20926
s 654
* 20928 5
s 20929
= 3339 20930
imp 20931 89
all 20932
imp 20933 89
* 1 20930
+ 20935 255
= 17 20936
imp 20937 89
all 20938
imp 20939 89
imp 20940 89
imp 20934 20941
imp 20942 89
= 7 4211
imp 20944 89
all 20945
imp 20946 89
imp 20947 3396
all 20948
imp 20949 89
imp 20943 20950
imp 20951 89
imp 20952 89
imp 387 20953
imp 20954 89
imp 20955 89
all 20956
imp 20957 89
imp 20958 89
all 20959
imp 20960 89
= 254 20930
imp 20962 89
all 20963
imp 20964 89
+ 20935 142
= 17 20966
imp 20967 89
all 20968
imp 20969 89
imp 20970 89
imp 20965 20971
imp 20972 89
imp 20947 733
all 20974
imp 20975 89
imp 20973 20976
imp 20977 89
imp 20978 89
imp 387 20979
imp 20980 89
imp 20981 89
all 20982
imp 20983 89
imp 20984 89
all 20985
imp 20986 89
= 388 20930
imp 20988 89
all 20989
imp 20990 89
+ 20935 127
= 17 20992
imp 20993 89
all 20994
imp 20995 89
imp 20996 89
imp 20991 20997
imp 20998 89
imp 20947 3456
all 21000
imp 21001 89
imp 20999 21002
imp 21003 89
imp 21004 89
imp 387 21005
imp 21006 89
imp 21007 89
all 21008
imp 21009 89
imp 21010 89
all 21011
imp 21012 89
imp 21013 3322
imp 20987 21014
imp 20961 21015
imp 13171 21016
all 21017
all 21018
all 21019
imp 3477 21020
all 21021
imp 1647 850
imp 2444 21023
all 21024
all 21025
= 3339 374
imp 21027 89
all 21028
imp 21029 89
+ 379 255
= 17 21031
imp 21032 89
all 21033
imp 21034 89
imp 21035 89
imp 21030 21036
imp 21037 89
imp 1771 717
imp 21039 89
imp 21040 89
all 21041
imp 21042 89
imp 21043 440
imp 21044 89
imp 21045 89
imp 351 21046
imp 21047 89
imp 21048 89
all 21049
imp 21050 89
imp 21051 89
all 21052
imp 21053 89
imp 404 21054
all 21055
imp 21056 89
imp 21038 21057
imp 21058 89
imp 21059 89
imp 387 21060
imp 21061 89
imp 21062 89
all 21063
imp 21064 89
imp 21065 89
all 21066
imp 21067 89
imp 404 1816
all 21069
imp 21070 89
imp 5909 21071
imp 21072 89
imp 21073 89
imp 387 21074
imp 21075 89
imp 21076 89
all 21077
imp 21078 89
imp 21079 89
all 21080
imp 21081 89
= 59 7600
imp 21083 89
all 21084
imp 21085 89
imp 21086 492
imp 21086 89
+ 8247 498
= 496 21089
imp 21090 89
all 21091
imp 21092 89
imp 21093 89
all 21094
imp 21095 89
imp 21096 89
all 21097
imp 21098 89
imp 21099 510
imp 21099 89
imp 21101 513
imp 21102 89
imp 21100 21103
imp 21104 89
imp 21088 21105
imp 21106 89
imp 21087 21107
imp 21108 89
imp 21109 89
imp 1771 21110
imp 21111 89
imp 21112 89
all 21113
imp 21114 89
imp 21115 440
imp 21116 89
imp 21117 89
imp 351 21118
imp 21119 89
imp 21120 89
all 21121
imp 21122 89
imp 21123 89
all 21124
imp 21125 89
imp 404 21126
all 21127
imp 21128 89
imp 400 21129
imp 21130 89
imp 21131 89
imp 387 21132
imp 21133 89
imp 21134 89
all 21135
imp 21136 89
imp 21137 89
all 21138
imp 21139 89
imp 21140 3322
imp 21082 21141
imp 21068 21142
imp 21026 21143
all 21144
all 21145
all 21146
ind 3477
+ 2031 3314
= 8171 21149
imp 21150 89
all 21151
imp 21152 89
imp 21153 89
all 21154
imp 21155 89
imp 404 3396
all 21157
imp 21158 89
imp 400 21159
imp 21160 89
imp 21161 89
imp 387 21162
imp 21163 89
imp 21164 89
all 21165
imp 21166 89
imp 21167 89
all 21168
imp 21169 89
imp 21170 466
= 600 479
imp 21172 89
all 21173
imp 21174 89
imp 21175 89
imp 476 21176
imp 21177 89
imp 21178 7836
imp 21179 89
imp 21180 89
all 21181
imp 21182 89
imp 21183 440
imp 21184 89
imp 21185 89
imp 351 21186
imp 21187 89
imp 21188 89
all 21189
imp 21190 89
imp 21191 89
all 21192
imp 21193 89
imp 404 21194
all 21195
imp 21196 89
imp 400 21197
imp 21198 89
imp 21199 89
imp 387 21200
imp 21201 89
imp 21202 89
all 21203
imp 21204 89
imp 21205 89
all 21206
imp 21207 89
imp 21208 466
all 21209
imp 486 5937
imp 21211 89
imp 21212 89
all 21213
imp 21214 89
imp 21215 440
imp 21216 89
imp 21217 89
imp 351 21218
imp 21219 89
imp 21220 89
all 21221
imp 21222 89
imp 21223 89
all 21224
imp 21225 89
imp 404 21226
all 21227
imp 21228 89
imp 400 21229
imp 21230 89
imp 21231 89
imp 387 21232
imp 21233 89
imp 21234 89
all 21235
imp 21236 89
imp 21237 89
all 21238
imp 21239 89
imp 21240 466
all 21241
all 21242
spec 556 653 5698
spec 21243 142 21244
spec 21210 127 21245
spec 21171 17 21246
mp 21068 21247 5698
subst 2099 17 51 21248 6205
= 8171 17490
imp 21250 89
all 21251
imp 21252 89
imp 21253 89
all 21254
imp 21255 89
imp 404 733
all 21257
imp 21258 89
imp 400 21259
imp 21260 89
imp 21261 89
imp 387 21262
imp 21263 89
imp 21264 89
all 21265
imp 21266 89
imp 21267 89
all 21268
imp 21269 89
imp 21270 466
imp 21178 3380
imp 21272 89
imp 21273 89
all 21274
imp 21275 89
imp 21276 440
imp 21277 89
imp 21278 89
imp 351 21279
imp 21280 89
imp 21281 89
all 21282
imp 21283 89
imp 21284 89
all 21285
imp 21286 89
imp 404 21287
all 21288
imp 21289 89
imp 400 21290
imp 21291 89
imp 21292 89
imp 387 21293
imp 21294 89
imp 21295 89
all 21296
imp 21297 89
imp 21298 89
all 21299
imp 21300 89
imp 21301 466
all 21302
imp 486 7836
imp 21304 89
imp 21305 89
all 21306
imp 21307 89
imp 21308 440
imp 21309 89
imp 21310 89
imp 351 21311
imp 21312 89
imp 21313 89
all 21314
imp 21315 89
imp 21316 89
all 21317
imp 21318 89
imp 404 21319
all 21320
imp 21321 89
imp 400 21322
imp 21323 89
imp 21324 89
imp 387 21325
imp 21326 89
imp 21327 89
all 21328
imp 21329 89
imp 21330 89
all 21331
imp 21332 89
imp 21333 466
all 21334
all 21335
spec 556 255 5698
spec 21336 142 21337
spec 21303 127 21338
spec 21271 5 21339
mp 21082 21340 5698
subst 913 5 51 21341 6309
= 3313 6337
imp 21343 89
all 21344
imp 21345 89
imp 21346 89
all 21347
imp 21348 89
imp 404 3456
all 21350
imp 21351 89
imp 400 21352
imp 21353 89
imp 21354 89
imp 387 21355
imp 21356 89
imp 21357 89
all 21358
imp 21359 89
imp 21360 89
all 21361
imp 21362 89
imp 21363 466
imp 21178 8276
imp 21365 89
imp 21366 89
all 21367
imp 21368 89
imp 21369 440
imp 21370 89
imp 21371 89
imp 351 21372
imp 21373 89
imp 21374 89
all 21375
imp 21376 89
imp 21377 89
all 21378
imp 21379 89
imp 404 21380
all 21381
imp 21382 89
imp 400 21383
imp 21384 89
imp 21385 89
imp 387 21386
imp 21387 89
imp 21388 89
all 21389
imp 21390 89
imp 21391 89
all 21392
imp 21393 89
imp 21394 466
all 21395
imp 486 8585
imp 21397 89
imp 21398 89
all 21399
imp 21400 89
imp 21401 440
imp 21402 89
imp 21403 89
imp 351 21404
imp 21405 89
imp 21406 89
all 21407
imp 21408 89
imp 21409 89
all 21410
imp 21411 89
imp 404 21412
all 21413
imp 21414 89
imp 400 21415
imp 21416 89
imp 21417 89
imp 387 21418
imp 21419 89
imp 21420 89
all 21421
imp 21422 89
imp 21423 89
all 21424
imp 21425 89
imp 21426 466
all 21427
all 21428
spec 556 8135 5698
spec 21429 142 21430
spec 21396 127 21431
spec 21364 1 21432
mp 21140 21433 5698
subst 839 1 51 21434 6333
subst 21349 51 1 21435 6436
subst 21256 51 5 21342 21436
subst 21156 51 17 21249 21437
intro 21438
intro 21439
intro 21440
intro 21441
gen 21442
gen 21443
gen 21444
mp 21147 21148 21445
= 254 4492
imp 21447 89
all 21448
imp 21449 89
+ 4497 142
= 17 21451
imp 21452 89
all 21453
imp 21454 89
imp 21455 89
imp 21450 21456
imp 21457 89
imp 4524 5937
imp 21459 89
imp 21460 89
all 21461
imp 21462 89
imp 21463 440
imp 21464 89
imp 21465 89
imp 351 21466
imp 21467 89
imp 21468 89
all 21469
imp 21470 89
imp 21471 89
all 21472
imp 21473 89
imp 4509 21474
all 21475
imp 21476 89
imp 21458 21477
imp 21478 89
imp 21479 89
imp 387 21480
imp 21481 89
imp 21482 89
all 21483
imp 21484 89
imp 21485 89
all 21486
imp 21487 89
* 4211 412
s 21489
= 7 21490
imp 21491 89
all 21492
imp 21493 89
* 1 21490
+ 21495 5
= 477 21496
imp 21497 89
all 21498
imp 21499 89
imp 21500 89
imp 21494 21501
imp 21502 89
imp 21503 622
imp 21504 89
imp 21505 89
all 21506
imp 21507 89
= 142 59
imp 21509 89
imp 21508 21510
imp 21511 89
imp 21512 89
imp 21488 21513
imp 21514 89
imp 21515 89
all 21516
imp 21517 89
imp 21518 89
all 21519
= 388 5729
imp 21521 89
all 21522
imp 21523 89
+ 5734 127
= 17 21525
imp 21526 89
all 21527
imp 21528 89
imp 21529 89
imp 21524 21530
imp 21531 89
imp 4297 7836
imp 21533 89
imp 21534 89
all 21535
imp 21536 89
imp 21537 440
imp 21538 89
imp 21539 89
imp 351 21540
imp 21541 89
imp 21542 89
all 21543
imp 21544 89
imp 21545 89
all 21546
imp 21547 89
imp 5746 21548
all 21549
imp 21550 89
imp 21532 21551
imp 21552 89
imp 21553 89
imp 387 21554
imp 21555 89
imp 21556 89
all 21557
imp 21558 89
imp 21559 89
all 21560
imp 21561 89
imp 4799 4611
imp 21563 89
imp 21564 89
all 21565
imp 21566 89
imp 21567 440
imp 21568 89
imp 21569 89
imp 351 21570
imp 21571 89
imp 21572 89
all 21573
imp 21574 89
imp 21575 89
all 21576
imp 21577 89
imp 6582 21578
all 21579
imp 21580 89
imp 6578 21581
imp 21582 89
imp 21583 89
imp 387 21584
imp 21585 89
imp 21586 89
all 21587
imp 21588 89
imp 21589 89
all 21590
imp 21591 89
* 4401 477
s 21593
= 7 21594
imp 21595 89
all 21596
imp 21597 89
* 1 21594
+ 21599 5
= 487 21600
imp 21601 89
all 21602
imp 21603 89
imp 21604 89
imp 21598 21605
imp 21606 89
imp 21607 1800
imp 21608 89
imp 21609 89
all 21610
imp 21611 89
imp 21612 797
imp 21613 89
imp 21614 89
imp 21592 21615
imp 21616 89
imp 21617 89
all 21618
imp 21619 89
imp 21620 89
all 21621
imp 21622 89
imp 21562 21623
imp 577 21474
all 21625
imp 21626 89
imp 573 21627
imp 21628 89
imp 21629 89
imp 387 21630
imp 21631 89
imp 21632 89
all 21633
imp 21634 89
imp 21635 89
all 21636
imp 21637 89
imp 4581 4874
imp 21639 89
imp 21640 89
all 21641
imp 21642 89
imp 21643 440
imp 21644 89
imp 21645 89
imp 351 21646
imp 21647 89
imp 21648 89
all 21649
imp 21650 89
imp 21651 89
all 21652
imp 21653 89
imp 673 21654
all 21655
imp 21656 89
imp 669 21657
imp 21658 89
imp 21659 89
imp 387 21660
imp 21661 89
imp 21662 89
all 21663
imp 21664 89
imp 21665 89
all 21666
imp 21667 89
* 256 487
s 21669
= 7 21670
imp 21671 89
all 21672
imp 21673 89
* 1 21670
+ 21675 5
= 593 21676
imp 21677 89
all 21678
imp 21679 89
imp 21680 89
imp 21674 21681
imp 21682 89
imp 21683 717
imp 21684 89
imp 21685 89
all 21686
imp 21687 89
imp 21688 797
imp 21689 89
imp 21690 89
imp 21668 21691
imp 21692 89
imp 21693 89
all 21694
imp 21695 89
imp 21696 89
all 21697
imp 21698 89
imp 21638 21699
all 21700
= 695 585
imp 21702 89
all 21703
imp 21704 89
imp 21705 89
imp 583 21706
imp 21707 89
imp 21708 4611
imp 21709 89
imp 21710 89
all 21711
imp 21712 89
imp 21713 440
imp 21714 89
imp 21715 89
imp 351 21716
imp 21717 89
imp 21718 89
all 21719
imp 21720 89
imp 21721 89
all 21722
imp 21723 89
imp 577 21724
all 21725
imp 21726 89
imp 573 21727
imp 21728 89
imp 21729 89
imp 387 21730
imp 21731 89
imp 21732 89
all 21733
imp 21734 89
imp 21735 89
all 21736
imp 21737 89
= 4582 681
imp 21739 89
all 21740
imp 21741 89
imp 21742 89
imp 679 21743
imp 21744 89
imp 21745 5137
imp 21746 89
imp 21747 89
all 21748
imp 21749 89
imp 21750 440
imp 21751 89
imp 21752 89
imp 351 21753
imp 21754 89
imp 21755 89
all 21756
imp 21757 89
imp 21758 89
all 21759
imp 21760 89
imp 673 21761
all 21762
imp 21763 89
imp 669 21764
imp 21765 89
imp 21766 89
imp 387 21767
imp 21768 89
imp 21769 89
all 21770
imp 21771 89
imp 21772 89
all 21773
imp 21774 89
= 497 755
imp 21776 89
all 21777
imp 21778 89
imp 21779 89
imp 753 21780
imp 21781 89
imp 21782 3380
imp 21783 89
imp 21784 89
all 21785
imp 21786 89
imp 21787 797
imp 21788 89
imp 21789 89
imp 21775 21790
imp 21791 89
imp 21792 89
all 21793
imp 21794 89
imp 21795 89
all 21796
imp 21797 89
imp 21738 21798
all 21799
all 21800
imp 592 4874
imp 21802 89
imp 21803 89
all 21804
imp 21805 89
imp 21806 440
imp 21807 89
imp 21808 89
imp 351 21809
imp 21810 89
imp 21811 89
all 21812
imp 21813 89
imp 21814 89
all 21815
imp 21816 89
imp 577 21817
all 21818
imp 21819 89
imp 573 21820
imp 21821 89
imp 21822 89
imp 387 21823
imp 21824 89
imp 21825 89
all 21826
imp 21827 89
imp 21828 89
all 21829
imp 21830 89
imp 762 7836
imp 21832 89
imp 21833 89
all 21834
imp 21835 89
imp 21836 797
imp 21837 89
imp 21838 89
imp 9415 21839
imp 21840 89
imp 21841 89
all 21842
imp 21843 89
imp 21844 89
all 21845
imp 21846 89
imp 21831 21847
all 21848
all 21849
all 21850
spec 813 405 5698
spec 21851 255 21852
spec 21801 142 21853
spec 21701 127 21854
spec 21624 17 21855
mp 20961 21856 5698
imp 6676 4627
all 21858
imp 21859 89
imp 6672 21860
imp 21861 89
imp 21862 89
imp 387 21863
imp 21864 89
imp 21865 89
all 21866
imp 21867 89
imp 21868 89
all 21869
imp 21870 89
* 4698 487
s 21872
= 7 21873
imp 21874 89
all 21875
imp 21876 89
* 1 21873
+ 21878 5
= 593 21879
imp 21880 89
all 21881
imp 21882 89
imp 21883 89
imp 21877 21884
imp 21885 89
imp 21886 1800
imp 21887 89
imp 21888 89
all 21889
imp 21890 89
imp 21891 6613
imp 21892 89
imp 21893 89
imp 21871 21894
imp 21895 89
imp 21896 89
all 21897
imp 21898 89
imp 21899 89
all 21900
= 4210 6626
imp 21902 89
all 21903
imp 21904 89
+ 6631 653
= 17 21906
imp 21907 89
all 21908
imp 21909 89
imp 21910 89
imp 21905 21911
imp 21912 89
imp 4524 7836
imp 21914 89
imp 21915 89
all 21916
imp 21917 89
imp 21918 440
imp 21919 89
imp 21920 89
imp 351 21921
imp 21922 89
imp 21923 89
all 21924
imp 21925 89
imp 21926 89
all 21927
imp 21928 89
imp 6643 21929
all 21930
imp 21931 89
imp 21913 21932
imp 21933 89
imp 21934 89
imp 387 21935
imp 21936 89
imp 21937 89
all 21938
imp 21939 89
imp 21940 89
all 21941
imp 21942 89
= 388 6989
imp 21944 89
all 21945
imp 21946 89
+ 6994 127
= 17 21948
imp 21949 89
all 21950
imp 21951 89
imp 21952 89
imp 21947 21953
imp 21954 89
imp 7006 5953
all 21956
imp 21957 89
imp 21955 21958
imp 21959 89
imp 21960 89
imp 387 21961
imp 21962 89
imp 21963 89
all 21964
imp 21965 89
imp 21966 89
all 21967
imp 21968 89
imp 6911 4890
all 21970
imp 21971 89
imp 6907 21972
imp 21973 89
imp 21974 89
imp 387 21975
imp 21976 89
imp 21977 89
all 21978
imp 21979 89
imp 21980 89
all 21981
imp 21982 89
* 4952 593
s 21984
= 7 21985
imp 21986 89
all 21987
imp 21988 89
* 1 21985
+ 21990 5
= 497 21991
imp 21992 89
all 21993
imp 21994 89
imp 21995 89
imp 21989 21996
imp 21997 89
imp 21998 717
imp 21999 89
imp 22000 89
all 22001
imp 22002 89
imp 22003 797
imp 22004 89
imp 22005 89
imp 21983 22006
imp 22007 89
imp 22008 89
all 22009
imp 22010 89
imp 22011 89
all 22012
imp 22013 89
imp 21969 22014
imp 577 4627
all 22016
imp 22017 89
imp 573 22018
imp 22019 89
imp 22020 89
imp 387 22021
imp 22022 89
imp 22023 89
all 22024
imp 22025 89
imp 22026 89
all 22027
imp 22028 89
imp 673 5153
all 22030
imp 22031 89
imp 669 22032
imp 22033 89
imp 22034 89
imp 387 22035
imp 22036 89
imp 22037 89
all 22038
imp 22039 89
imp 22040 89
all 22041
imp 22042 89
* 256 497
s 22044
= 7 22045
imp 22046 89
all 22047
imp 22048 89
* 1 22045
+ 22050 5
= 600 22051
imp 22052 89
all 22053
imp 22054 89
imp 22055 89
imp 22049 22056
imp 22057 89
imp 22058 3380
imp 22059 89
imp 22060 89
all 22061
imp 22062 89
imp 22063 797
imp 22064 89
imp 22065 89
imp 22043 22066
imp 22067 89
imp 22068 89
all 22069
imp 22070 89
imp 22071 89
all 22072
imp 22073 89
imp 22029 22074
all 22075
= 4582 585
imp 22077 89
all 22078
imp 22079 89
imp 22080 89
imp 583 22081
imp 22082 89
imp 22083 4874
imp 22084 89
imp 22085 89
all 22086
imp 22087 89
imp 22088 440
imp 22089 89
imp 22090 89
imp 351 22091
imp 22092 89
imp 22093 89
all 22094
imp 22095 89
imp 22096 89
all 22097
imp 22098 89
imp 577 22099
all 22100
imp 22101 89
imp 573 22102
imp 22103 89
imp 22104 89
imp 387 22105
imp 22106 89
imp 22107 89
all 22108
imp 22109 89
imp 22110 89
all 22111
imp 22112 89
= 4589 681
imp 22114 89
all 22115
imp 22116 89
imp 22117 89
imp 679 22118
imp 22119 89
imp 22120 5332
imp 22121 89
imp 22122 89
all 22123
imp 22124 89
imp 22125 440
imp 22126 89
imp 22127 89
imp 351 22128
imp 22129 89
imp 22130 89
all 22131
imp 22132 89
imp 22133 89
all 22134
imp 22135 89
imp 673 22136
all 22137
imp 22138 89
imp 669 22139
imp 22140 89
imp 22141 89
imp 387 22142
imp 22143 89
imp 22144 89
all 22145
imp 22146 89
imp 22147 89
all 22148
imp 22149 89
= 1778 755
imp 22151 89
all 22152
imp 22153 89
imp 22154 89
imp 753 22155
imp 22156 89
imp 22157 7836
imp 22158 89
imp 22159 89
all 22160
imp 22161 89
imp 22162 797
imp 22163 89
imp 22164 89
imp 22150 22165
imp 22166 89
imp 22167 89
all 22168
imp 22169 89
imp 22170 89
all 22171
imp 22172 89
imp 22113 22173
all 22174
all 22175
imp 592 5137
imp 22177 89
imp 22178 89
all 22179
imp 22180 89
imp 22181 440
imp 22182 89
imp 22183 89
imp 351 22184
imp 22185 89
imp 22186 89
all 22187
imp 22188 89
imp 22189 89
all 22190
imp 22191 89
imp 577 22192
all 22193
imp 22194 89
imp 573 22195
imp 22196 89
imp 22197 89
imp 387 22198
imp 22199 89
imp 22200 89
all 22201
imp 22202 89
imp 22203 89
all 22204
imp 22205 89
imp 669 9374
imp 22207 89
imp 22208 89
imp 387 22209
imp 22210 89
imp 22211 89
all 22212
imp 22213 89
imp 22214 89
all 22215
imp 22216 89
imp 762 5937
imp 22218 89
imp 22219 89
all 22220
imp 22221 89
imp 22222 797
imp 22223 89
imp 22224 89
imp 22217 22225
imp 22226 89
imp 22227 89
all 22228
imp 22229 89
imp 22230 89
all 22231
imp 22232 89
imp 22206 22233
all 22234
all 22235
all 22236
spec 813 412 5698
spec 22237 405 22238
spec 22176 653 22239
spec 22076 255 22240
spec 22015 127 22241
mp 21943 22242 5698
imp 5108 9316
imp 22244 89
imp 22245 89
all 22246
imp 22247 89
imp 22248 440
imp 22249 89
imp 22250 89
imp 351 22251
imp 22252 89
imp 22253 89
all 22254
imp 22255 89
imp 22256 89
all 22257
imp 22258 89
imp 7073 22259
all 22260
imp 22261 89
imp 7069 22262
imp 22263 89
imp 22264 89
imp 387 22265
imp 22266 89
imp 22267 89
all 22268
imp 22269 89
imp 22270 89
all 22271
imp 22272 89
* 5205 497
s 22274
= 7 22275
imp 22276 89
all 22277
imp 22278 89
* 1 22275
+ 22280 5
= 600 22281
imp 22282 89
all 22283
imp 22284 89
imp 22285 89
imp 22279 22286
imp 22287 89
imp 22288 8276
imp 22289 89
imp 22290 89
all 22291
imp 22292 89
= 653 59
imp 22294 89
imp 22293 22295
imp 22296 89
imp 22297 89
imp 22273 22298
imp 22299 89
imp 22300 89
all 22301
imp 22302 89
imp 22303 89
all 22304
= 8437 7023
imp 22306 89
all 22307
imp 22308 89
+ 7028 405
= 17 22310
imp 22311 89
all 22312
imp 22313 89
imp 22314 89
imp 22309 22315
imp 22316 89
imp 4581 9012
imp 22318 89
imp 22319 89
all 22320
imp 22321 89
imp 22322 440
imp 22323 89
imp 22324 89
imp 351 22325
imp 22326 89
imp 22327 89
all 22328
imp 22329 89
imp 22330 89
all 22331
imp 22332 89
imp 7040 22333
all 22334
imp 22335 89
imp 22317 22336
imp 22337 89
imp 22338 89
imp 387 22339
imp 22340 89
imp 22341 89
all 22342
imp 22343 89
imp 22344 89
all 22345
imp 22346 89
s 5205
* 22348 5
s 22349
= 388 22350
imp 22351 89
all 22352
imp 22353 89
* 1 22350
+ 22355 127
= 17 22356
imp 22357 89
all 22358
imp 22359 89
imp 22360 89
imp 22354 22361
imp 22362 89
= 7 5401
imp 22364 89
all 22365
imp 22366 89
imp 4844 9171
imp 22368 89
imp 22369 89
all 22370
imp 22371 89
imp 22372 440
imp 22373 89
imp 22374 89
imp 351 22375
imp 22376 89
imp 22377 89
all 22378
imp 22379 89
imp 22380 89
all 22381
imp 22382 89
imp 22367 22383
all 22384
imp 22385 89
imp 22363 22386
imp 22387 89
imp 22388 89
imp 387 22389
imp 22390 89
imp 22391 89
all 22392
imp 22393 89
imp 22394 89
all 22395
imp 22396 89
= 254 7575
imp 22398 89
all 22399
imp 22400 89
+ 7580 142
= 17 22402
imp 22403 89
all 22404
imp 22405 89
imp 22406 89
imp 22401 22407
imp 22408 89
imp 5303 9444
imp 22410 89
imp 22411 89
all 22412
imp 22413 89
imp 22414 440
imp 22415 89
imp 22416 89
imp 351 22417
imp 22418 89
imp 22419 89
all 22420
imp 22421 89
imp 22422 89
all 22423
imp 22424 89
imp 7592 22425
all 22426
imp 22427 89
imp 22409 22428
imp 22429 89
imp 22430 89
imp 387 22431
imp 22432 89
imp 22433 89
all 22434
imp 22435 89
imp 22436 89
all 22437
imp 22438 89
* 5401 600
s 22440
= 7 22441
imp 22442 89
all 22443
imp 22444 89
* 1 22441
+ 22446 5
= 1778 22447
imp 22448 89
all 22449
imp 22450 89
imp 22451 89
imp 22445 22452
imp 22453 89
imp 22454 8585
imp 22455 89
imp 22456 89
all 22457
imp 22458 89
imp 22459 797
imp 22460 89
imp 22461 89
imp 22439 22462
imp 22463 89
imp 22464 89
all 22465
imp 22466 89
imp 22467 89
all 22468
imp 22469 89
imp 22397 22470
imp 577 22259
all 22472
imp 22473 89
imp 573 22474
imp 22475 89
imp 22476 89
imp 387 22477
imp 22478 89
imp 22479 89
all 22480
imp 22481 89
imp 22482 89
all 22483
imp 22484 89
= 59 9294
imp 22486 89
all 22487
imp 22488 89
imp 22489 492
imp 22489 89
* 5605 5482
+ 22492 498
= 496 22493
imp 22494 89
all 22495
imp 22496 89
imp 22497 89
all 22498
imp 22499 89
imp 22500 89
all 22501
imp 22502 89
imp 22503 510
imp 22503 89
imp 22505 513
imp 22506 89
imp 22504 22507
imp 22508 89
imp 22491 22509
imp 22510 89
imp 22490 22511
imp 22512 89
imp 22513 89
imp 6926 22514
imp 22515 89
imp 22516 89
all 22517
imp 22518 89
imp 22519 440
imp 22520 89
imp 22521 89
imp 351 22522
imp 22523 89
imp 22524 89
all 22525
imp 22526 89
imp 22527 89
all 22528
imp 22529 89
imp 673 22530
all 22531
imp 22532 89
imp 669 22533
imp 22534 89
imp 22535 89
imp 387 22536
imp 22537 89
imp 22538 89
all 22539
imp 22540 89
imp 22541 89
all 22542
imp 22543 89
* 256 1778
s 22545
= 7 22546
imp 22547 89
all 22548
imp 22549 89
* 1 22546
+ 22551 5
= 695 22552
imp 22553 89
all 22554
imp 22555 89
imp 22556 89
imp 22550 22557
imp 22558 89
imp 22559 8797
imp 22560 89
imp 22561 89
all 22562
imp 22563 89
imp 22564 797
imp 22565 89
imp 22566 89
imp 22544 22567
imp 22568 89
imp 22569 89
all 22570
imp 22571 89
imp 22572 89
all 22573
imp 22574 89
imp 22485 22575
all 22576
= 4589 585
imp 22578 89
all 22579
imp 22580 89
imp 22581 89
imp 583 22582
imp 22583 89
imp 22584 9444
imp 22585 89
imp 22586 89
all 22587
imp 22588 89
imp 22589 440
imp 22590 89
imp 22591 89
imp 351 22592
imp 22593 89
imp 22594 89
all 22595
imp 22596 89
imp 22597 89
all 22598
imp 22599 89
imp 577 22600
all 22601
imp 22602 89
imp 573 22603
imp 22604 89
imp 22605 89
imp 387 22606
imp 22607 89
imp 22608 89
all 22609
imp 22610 89
imp 22611 89
all 22612
imp 22613 89
= 5115 681
imp 22615 89
all 22616
imp 22617 89
imp 22618 89
imp 679 22619
imp 22620 89
= 59 9422
imp 22622 89
all 22623
imp 22624 89
imp 22625 492
imp 22625 89
* 7186 5605
+ 22628 498
= 496 22629
imp 22630 89
all 22631
imp 22632 89
imp 22633 89
all 22634
imp 22635 89
imp 22636 89
all 22637
imp 22638 89
imp 22639 510
imp 22639 89
imp 22641 513
imp 22642 89
imp 22640 22643
imp 22644 89
imp 22627 22645
imp 22646 89
imp 22626 22647
imp 22648 89
imp 22649 89
imp 22621 22650
imp 22651 89
imp 22652 89
all 22653
imp 22654 89
imp 22655 440
imp 22656 89
imp 22657 89
imp 351 22658
imp 22659 89
imp 22660 89
all 22661
imp 22662 89
imp 22663 89
all 22664
imp 22665 89
imp 673 22666
all 22667
imp 22668 89
imp 669 22669
imp 22670 89
imp 22671 89
imp 387 22672
imp 22673 89
imp 22674 89
all 22675
imp 22676 89
imp 22677 89
all 22678
imp 22679 89
= 3358 755
imp 22681 89
all 22682
imp 22683 89
imp 22684 89
imp 753 22685
imp 22686 89
imp 22687 9012
imp 22688 89
imp 22689 89
all 22690
imp 22691 89
imp 22692 797
imp 22693 89
imp 22694 89
imp 22680 22695
imp 22696 89
imp 22697 89
all 22698
imp 22699 89
imp 22700 89
all 22701
imp 22702 89
imp 22614 22703
all 22704
all 22705
imp 592 22514
imp 22707 89
imp 22708 89
all 22709
imp 22710 89
imp 22711 440
imp 22712 89
imp 22713 89
imp 351 22714
imp 22715 89
imp 22716 89
all 22717
imp 22718 89
imp 22719 89
all 22720
imp 22721 89
imp 577 22722
all 22723
imp 22724 89
imp 573 22725
imp 22726 89
imp 22727 89
imp 387 22728
imp 22729 89
imp 22730 89
all 22731
imp 22732 89
imp 22733 89
all 22734
imp 22735 89
= 59 22492
imp 22737 89
all 22738
imp 22739 89
imp 22740 492
imp 22740 89
* 7322 7186
+ 22743 498
= 496 22744
imp 22745 89
all 22746
imp 22747 89
imp 22748 89
all 22749
imp 22750 89
imp 22751 89
all 22752
imp 22753 89
imp 22754 510
imp 22754 89
imp 22756 513
imp 22757 89
imp 22755 22758
imp 22759 89
imp 22742 22760
imp 22761 89
imp 22741 22762
imp 22763 89
imp 22764 89
imp 688 22765
imp 22766 89
imp 22767 89
all 22768
imp 22769 89
imp 22770 440
imp 22771 89
imp 22772 89
imp 351 22773
imp 22774 89
imp 22775 89
all 22776
imp 22777 89
imp 22778 89
all 22779
imp 22780 89
imp 673 22781
all 22782
imp 22783 89
imp 669 22784
imp 22785 89
imp 22786 89
imp 387 22787
imp 22788 89
imp 22789 89
all 22790
imp 22791 89
imp 22792 89
all 22793
imp 22794 89
imp 762 9171
imp 22796 89
imp 22797 89
all 22798
imp 22799 89
imp 22800 797
imp 22801 89
imp 22802 89
imp 22795 22803
imp 22804 89
imp 22805 89
all 22806
imp 22807 89
imp 22808 89
all 22809
imp 22810 89
imp 22736 22811
all 22812
all 22813
all 22814
spec 813 7593 5698
spec 22815 477 22816
spec 22706 412 22817
spec 22577 405 22818
spec 22471 142 22819
mp 22347 22820 5698
imp 7812 10849
imp 7825 10863
imp 7827 3223
imp 22824 89
imp 22823 22825
imp 22826 89
imp 7814 22827
imp 22828 89
imp 22822 22829
imp 22830 89
imp 22831 89
imp 22288 22832
imp 22833 89
imp 22834 89
all 22835
= 7536 16520
imp 22837 89
all 22838
imp 22839 89
imp 22840 89
all 22841
imp 22842 89
imp 7812 3543
imp 7825 3847
imp 7827 3849
imp 22846 89
imp 22845 22847
imp 22848 89
imp 7814 22849
imp 22850 89
imp 22844 22851
imp 22852 89
imp 22853 89
imp 22454 22854
imp 22855 89
imp 22856 89
all 22857
+ 11941 3314
= 7876 22859
imp 22860 89
all 22861
imp 22862 89
imp 22863 89
all 22864
imp 22865 89
* 5574 1778
s 22867
= 7 22868
imp 22869 89
all 22870
imp 22871 89
* 1 22868
+ 22873 5
= 695 22874
imp 22875 89
all 22876
imp 22877 89
imp 22878 89
imp 22872 22879
imp 22880 89
imp 8772 2271
imp 8786 3877
imp 8788 3879
imp 22884 89
imp 22883 22885
imp 22886 89
imp 8774 22887
imp 22888 89
imp 22882 22889
imp 22890 89
imp 22891 89
imp 22881 22892
imp 22893 89
imp 22894 89
all 22895
+ 7600 3314
= 8015 22897
imp 22898 89
all 22899
imp 22900 89
imp 22901 89
all 22902
imp 22903 89
= 498 3358
imp 22905 89
all 22906
imp 22907 89
imp 22908 10849
imp 22908 89
+ 4845 1428
= 1427 22911
imp 22912 89
all 22913
imp 22914 89
imp 22915 89
all 22916
imp 22917 89
imp 22918 89
all 22919
imp 22920 89
imp 22921 10863
imp 22921 89
imp 22923 3223
imp 22924 89
imp 22922 22925
imp 22926 89
imp 22910 22927
imp 22928 89
imp 22909 22929
imp 22930 89
= 498 8254
imp 22932 89
all 22933
imp 22934 89
imp 22935 2271
imp 22935 89
+ 8775 1428
= 1427 22938
imp 22939 89
all 22940
imp 22941 89
imp 22942 89
all 22943
imp 22944 89
imp 22945 89
all 22946
imp 22947 89
imp 22948 3877
imp 22948 89
imp 22950 3879
imp 22951 89
imp 22949 22952
imp 22953 89
imp 22937 22954
imp 22955 89
imp 22936 22956
imp 22957 89
= 8073 8145
imp 22959 89
all 22960
imp 22961 89
imp 22962 89
all 22963
imp 22964 89
* 412 653
* 22966 14851
* 477 405
* 22968 22966
* 1 593
= 22969 22970
refl 593
law 22972
subst 12041 593 3101 5698 22973
* 2720 1
= 22969 22975
= 22969 1
* 653 7537
* 255 22978
* 3101 8135
* 2720 3289
= 1 22981
= 22981 1
* 7537 7517
* 7877 7527
= 22985 1
* 653 412
* 255 22987
* 405 22988
* 405 477
* 653 22990
* 412 22991
= 22992 1
* 405 22987
* 255 22994
* 412 22990
* 653 22996
= 22997 2049
= 22996 1
* 7527 412
* 7537 1
* 405 3233
= 23001 23002
spec 9755 405 9756
spec 23003 412 23004
* 3289 412
* 3101 477
* 1 477
= 23007 23008
* 1 412
= 3233 23010
spec 66 405 5698
spec 23011 653 23012
refl 23006
law 23014
subst 23009 3289 7527 23013 23015
= 1 23007
* 3101 1
* 412 3011
= 23018 23019
* 3099 1
* 477 59
= 23021 23022
all 23023
spec 86 405 5698
spec 23024 653 23025
spec 23020 412 23026
subst 23017 23006 22994 23027 23015
subst 22999 23006 23000 23016 23028
subst 22999 23000 22978 23005 23029
refl 22995
law 23031
subst 22998 22994 22978 23030 23032
* 255 405
* 23034 22987
* 22987 1
* 653 3233
= 23036 23037
all 9751
spec 86 255 5698
spec 23039 405 23040
spec 23038 22987 23041
* 14851 22987
* 22966 22990
* 1 22990
= 23044 23045
spec 23011 255 23012
refl 23043
law 23048
subst 23046 14851 23034 23047 23049
= 1 23044
* 22966 1
* 412 2049
= 23052 23053
spec 23024 255 23025
spec 23054 22987 23055
subst 23051 23043 22989 23056 23049
subst 22993 23043 23035 23050 23057
subst 22993 23035 22995 23042 23058
subst 22993 22995 22979 23033 23059
* 412 7517
* 405 23061
* 477 7527
* 412 23063
= 23064 3233
= 23063 1
* 255 22966
* 653 22968
= 23068 2049
= 3102 23008
spec 66 412 5698
spec 23070 653 23071
refl 23067
law 23073
subst 23069 22966 22987 23072 23074
* 255 412
* 23076 653
* 653 477
* 23078 1
* 653 3102
= 23079 23080
spec 23039 412 23040
spec 23081 653 23082
* 412 255
* 23084 653
* 477 653
* 23086 405
= 23087 9679
spec 23070 255 23071
refl 23085
law 23090
subst 23088 23084 23076 23089 23091
= 1 23087
* 23086 1
* 477 2049
= 23094 23095
* 4334 1
* 487 59
= 23097 23098
all 23099
spec 86 412 5698
spec 23100 255 23101
spec 23096 653 23102
subst 23093 23085 23061 23103 23091
subst 23066 23085 23077 23092 23104
subst 23066 23077 23067 23083 23105
subst 23066 23067 22988 23075 23106
refl 23062
law 23108
subst 23065 23061 22988 23107 23109
* 7877 1
* 412 3102
= 23111 23112
spec 23024 412 23025
spec 23113 7517 23114
subst 22986 23062 22989 23110 23115
subst 22986 22989 22979 23060 23116
* 7537 8135
* 7877 3289
= 23119 23111
refl 23118
law 23121
subst 23120 8135 7517 9682 23122
= 22981 9686
spec 23070 405 23071
refl 22980
law 23126
subst 23124 3101 7537 23125 23127
subst 22983 23118 22984 23123 23128
subst 22983 22984 22979 23117 23129
subst 22982 22980 22979 23130 23127
* 22987 23034
* 22990 22987
= 23133 1
* 255 7537
* 653 23135
* 653 7877
* 405 23137
= 23138 1
* 7517 7537
* 7527 1
* 653 3011
= 23141 23142
spec 23039 653 23040
spec 23143 7537 23144
* 8135 7537
* 3289 7877
* 1 7877
= 23147 23148
refl 23146
law 23150
subst 23149 8135 7517 9682 23151
= 1 23147
* 3289 1
* 405 2049
= 23154 23155
spec 9755 255 9756
spec 23156 7537 23157
subst 23153 23146 23136 23158 23151
subst 23139 23146 23140 23152 23159
subst 23139 23140 22979 23145 23160
* 412 23034
* 653 23162
* 477 22987
* 405 23164
= 23165 3011
= 23164 1
* 255 3101
* 653 2720
= 23169 2049
refl 23168
law 23171
subst 23170 3101 7537 23125 23172
* 23076 405
spec 23081 405 23082
* 23084 405
* 23086 412
= 23177 23010
refl 23176
law 23179
subst 23178 23084 23076 23089 23180
= 1 23177
spec 23096 405 23102
subst 23182 23176 23162 23183 23180
subst 23167 23176 23174 23181 23184
subst 23167 23174 23168 23175 23185
subst 23167 23168 23135 23173 23186
refl 23163
law 23188
subst 23166 23162 23135 23187 23189
* 22990 1
* 405 3102
= 23191 23192
spec 9755 412 9756
spec 23193 23034 23194
subst 23134 23163 23136 23190 23195
subst 23134 23136 22979 23161 23196
* 22987 14851
* 22990 22966
= 23199 23191
refl 23198
law 23201
subst 23200 14851 23034 23047 23202
* 1 22966
= 22969 23204
refl 22967
law 23206
subst 23205 22966 22987 23072 23207
subst 22977 23198 23132 23203 23208
subst 22977 23132 22979 23197 23209
subst 22977 22979 22980 23131 23210
subst 22976 8135 487 11761 23211
subst 22971 3101 593 22974 23212
* 593 477
* 487 412
* 23214 23215
+ 23216 3314
= 3313 23217
imp 23218 89
all 23219
imp 23220 89
imp 23221 89
all 23222
imp 23223 89
refl 477
law 23225
subst 11590 477 1060 5698 23226
+ 22968 3314
= 6875 23228
imp 23229 89
all 23230
imp 23231 89
imp 23232 89
all 23233
imp 23234 89
+ 23215 3314
= 6883 23236
imp 23237 89
all 23238
imp 23239 89
imp 23240 89
all 23241
imp 23242 89
+ 23214 3314
= 7516 23244
imp 23245 89
all 23246
imp 23247 89
imp 23248 89
all 23249
imp 23250 89
= 6883 8145
imp 23252 89
all 23253
imp 23254 89
imp 23255 89
all 23256
imp 23257 89
* 23214 17
+ 23259 3314
= 9636 23260
imp 23261 89
all 23262
imp 23263 89
imp 23264 89
all 23265
imp 23266 89
imp 23258 23267
imp 23251 23268
* 497 487
+ 23270 3314
= 7526 23271
imp 23272 89
all 23273
imp 23274 89
imp 23275 89
all 23276
imp 23277 89
* 23270 17
+ 23279 3314
= 9860 23280
imp 23281 89
all 23282
imp 23283 89
imp 23284 89
all 23285
imp 23286 89
imp 8178 23287
imp 23278 23288
all 23289
= 7536 9851
imp 23291 89
all 23292
imp 23293 89
imp 23294 89
all 23295
imp 23296 89
* 477 127
+ 23298 3312
= 23299 9861
imp 23300 89
all 23301
imp 23302 89
imp 23303 89
all 23304
imp 23305 89
imp 8178 23306
imp 23297 23307
all 23308
all 23309
spec 9892 142 9893
spec 23310 22966 23311
spec 23290 127 23312
spec 23269 14851 23313
= 8437 7888
imp 23315 89
all 23316
imp 23317 89
+ 7893 405
= 17 23319
imp 23320 89
all 23321
imp 23322 89
imp 23323 89
imp 23318 23324
imp 23325 89
imp 7088 22650
imp 23327 89
imp 23328 89
all 23329
imp 23330 89
imp 23331 440
imp 23332 89
imp 23333 89
imp 351 23334
imp 23335 89
imp 23336 89
all 23337
imp 23338 89
imp 23339 89
all 23340
imp 23341 89
imp 7905 23342
all 23343
imp 23344 89
imp 23326 23345
imp 23346 89
imp 23347 89
imp 387 23348
imp 23349 89
imp 23350 89
all 23351
imp 23352 89
imp 23353 89
all 23354
imp 23355 89
= 4699 7888
imp 23357 89
all 23358
imp 23359 89
+ 7893 477
= 17 23361
imp 23362 89
all 23363
imp 23364 89
imp 23365 89
imp 23360 23366
imp 23367 89
imp 7905 7104
all 23369
imp 23370 89
imp 23368 23371
imp 23372 89
imp 23373 89
imp 387 23374
imp 23375 89
imp 23376 89
all 23377
imp 23378 89
imp 23379 89
all 23380
imp 23381 89
= 5206 7888
imp 23383 89
all 23384
imp 23385 89
+ 7893 593
= 17 23387
imp 23388 89
all 23389
imp 23390 89
imp 23391 89
imp 23386 23392
imp 23393 89
imp 7088 7208
imp 23395 89
imp 23396 89
all 23397
imp 23398 89
imp 23399 440
imp 23400 89
imp 23401 89
imp 351 23402
imp 23403 89
imp 23404 89
all 23405
imp 23406 89
imp 23407 89
all 23408
imp 23409 89
imp 7905 23410
all 23411
imp 23412 89
imp 23394 23413
imp 23414 89
imp 23415 89
imp 387 23416
imp 23417 89
imp 23418 89
all 23419
imp 23420 89
imp 23421 89
all 23422
imp 23423 89
= 184 695
imp 23425 89
all 23426
imp 23427 89
* 183 3358
s 23429
= 7 23430
imp 23431 89
all 23432
imp 23433 89
* 1 23430
+ 23435 5
= 4582 23436
imp 23437 89
all 23438
imp 23439 89
imp 23440 89
imp 23434 23441
imp 23442 89
imp 23443 850
imp 23428 23444
all 23445
all 23446
* 183 4582
s 23448
= 7 23449
imp 23450 89
all 23451
imp 23452 89
* 1 23449
+ 23454 5
= 4845 23455
imp 23456 89
all 23457
imp 23458 89
imp 23459 89
imp 23453 23460
imp 23461 89
imp 23462 850
imp 10042 23463
all 23464
all 23465
= 5402 9911
imp 23467 89
all 23468
imp 23469 89
+ 9916 497
= 17 23471
imp 23472 89
all 23473
imp 23474 89
imp 23475 89
imp 23470 23476
imp 23477 89
imp 7179 7344
imp 23479 89
imp 23480 89
all 23481
imp 23482 89
imp 23483 440
imp 23484 89
imp 23485 89
imp 351 23486
imp 23487 89
imp 23488 89
all 23489
imp 23490 89
imp 23491 89
all 23492
imp 23493 89
imp 9928 23494
all 23495
imp 23496 89
imp 23478 23497
imp 23498 89
imp 23499 89
imp 387 23500
imp 23501 89
imp 23502 89
all 23503
imp 23504 89
imp 23505 89
all 23506
imp 23507 89
= 4953 9911
imp 23509 89
all 23510
imp 23511 89
+ 9916 487
= 17 23513
imp 23514 89
all 23515
imp 23516 89
imp 23517 89
imp 23512 23518
imp 23519 89
imp 9928 7224
all 23521
imp 23522 89
imp 23520 23523
imp 23524 89
imp 23525 89
imp 387 23526
imp 23527 89
imp 23528 89
all 23529
imp 23530 89
imp 23531 89
all 23532
imp 23533 89
= 388 9911
imp 23535 89
all 23536
imp 23537 89
+ 9916 127
= 17 23539
imp 23540 89
all 23541
imp 23542 89
imp 23543 89
imp 23538 23544
imp 23545 89
imp 7179 22765
imp 23547 89
imp 23548 89
all 23549
imp 23550 89
imp 23551 440
imp 23552 89
imp 23553 89
imp 351 23554
imp 23555 89
imp 23556 89
all 23557
imp 23558 89
imp 23559 89
all 23560
imp 23561 89
imp 9928 23562
all 23563
imp 23564 89
imp 23546 23565
imp 23566 89
imp 23567 89
imp 387 23568
imp 23569 89
imp 23570 89
all 23571
imp 23572 89
imp 23573 89
all 23574
imp 23575 89
= 3313 23244
imp 23577 89
all 23578
imp 23579 89
imp 23580 89
all 23581
imp 23582 89
imp 23576 23583
imp 23534 23584
imp 23508 23585
imp 23466 23586
= 5575 8214
imp 23588 89
all 23589
imp 23590 89
+ 8219 600
= 17 23592
imp 23593 89
all 23594
imp 23595 89
imp 23596 89
imp 23591 23597
imp 23598 89
imp 8246 7459
imp 23600 89
imp 23601 89
all 23602
imp 23603 89
imp 23604 440
imp 23605 89
imp 23606 89
imp 351 23607
imp 23608 89
imp 23609 89
all 23610
imp 23611 89
imp 23612 89
all 23613
imp 23614 89
imp 8231 23615
all 23616
imp 23617 89
imp 23599 23618
imp 23619 89
imp 23620 89
imp 387 23621
imp 23622 89
imp 23623 89
all 23624
imp 23625 89
imp 23626 89
all 23627
imp 23628 89
= 254 8214
imp 23630 89
all 23631
imp 23632 89
+ 8219 142
= 17 23634
imp 23635 89
all 23636
imp 23637 89
imp 23638 89
imp 23633 23639
imp 23640 89
imp 8246 7344
imp 23642 89
imp 23643 89
all 23644
imp 23645 89
imp 23646 440
imp 23647 89
imp 23648 89
imp 351 23649
imp 23650 89
imp 23651 89
all 23652
imp 23653 89
imp 23654 89
all 23655
imp 23656 89
imp 8231 23657
all 23658
imp 23659 89
imp 23641 23660
imp 23661 89
imp 23662 89
imp 387 23663
imp 23664 89
imp 23665 89
all 23666
imp 23667 89
imp 23668 89
all 23669
imp 23670 89
= 59 22628
imp 23672 89
all 23673
imp 23674 89
imp 23675 492
imp 23675 89
* 7437 7322
+ 23678 498
= 496 23679
imp 23680 89
all 23681
imp 23682 89
imp 23683 89
all 23684
imp 23685 89
imp 23686 89
all 23687
imp 23688 89
imp 23689 510
imp 23689 89
imp 23691 513
imp 23692 89
imp 23690 23693
imp 23694 89
imp 23677 23695
imp 23696 89
imp 23676 23697
imp 23698 89
imp 23699 89
imp 8246 23700
imp 23701 89
imp 23702 89
all 23703
imp 23704 89
imp 23705 440
imp 23706 89
imp 23707 89
imp 351 23708
imp 23709 89
imp 23710 89
all 23711
imp 23712 89
imp 23713 89
all 23714
imp 23715 89
imp 8231 23716
all 23717
imp 23718 89
imp 12231 23719
imp 23720 89
imp 23721 89
imp 387 23722
imp 23723 89
imp 23724 89
all 23725
imp 23726 89
imp 23727 89
all 23728
imp 23729 89
* 497 127
+ 23731 3314
= 3313 23732
imp 23733 89
all 23734
imp 23735 89
imp 23736 89
all 23737
imp 23738 89
imp 23730 23739
imp 23671 23740
imp 23629 23741
imp 8413 23742
all 23743
= 3339 8440
imp 23745 89
all 23746
imp 23747 89
+ 8445 255
= 17 23749
imp 23750 89
all 23751
imp 23752 89
imp 23753 89
imp 23748 23754
imp 23755 89
imp 8472 9956
imp 23757 89
imp 23758 89
all 23759
imp 23760 89
imp 23761 440
imp 23762 89
imp 23763 89
imp 351 23764
imp 23765 89
imp 23766 89
all 23767
imp 23768 89
imp 23769 89
all 23770
imp 23771 89
imp 8457 23772
all 23773
imp 23774 89
imp 23756 23775
imp 23776 89
imp 23777 89
imp 387 23778
imp 23779 89
imp 23780 89
all 23781
imp 23782 89
imp 23783 89
all 23784
imp 23785 89
imp 8472 7459
imp 23787 89
imp 23788 89
all 23789
imp 23790 89
imp 23791 440
imp 23792 89
imp 23793 89
imp 351 23794
imp 23795 89
imp 23796 89
all 23797
imp 23798 89
imp 23799 89
all 23800
imp 23801 89
imp 8457 23802
all 23803
imp 23804 89
imp 10285 23805
imp 23806 89
imp 23807 89
imp 387 23808
imp 23809 89
imp 23810 89
all 23811
imp 23812 89
imp 23813 89
all 23814
imp 23815 89
= 59 22743
imp 23817 89
all 23818
imp 23819 89
imp 23820 492
imp 23820 89
* 9220 7437
+ 23823 498
= 496 23824
imp 23825 89
all 23826
imp 23827 89
imp 23828 89
all 23829
imp 23830 89
imp 23831 89
all 23832
imp 23833 89
imp 23834 510
imp 23834 89
imp 23836 513
imp 23837 89
imp 23835 23838
imp 23839 89
imp 23822 23840
imp 23841 89
imp 23821 23842
imp 23843 89
imp 23844 89
imp 8472 23845
imp 23846 89
imp 23847 89
all 23848
imp 23849 89
imp 23850 440
imp 23851 89
imp 23852 89
imp 351 23853
imp 23854 89
imp 23855 89
all 23856
imp 23857 89
imp 23858 89
all 23859
imp 23860 89
imp 8457 23861
all 23862
imp 23863 89
imp 8556 23864
imp 23865 89
imp 23866 89
imp 387 23867
imp 23868 89
imp 23869 89
all 23870
imp 23871 89
imp 23872 89
all 23873
imp 23874 89
imp 23875 3322
imp 23816 23876
imp 23786 23877
imp 8436 23878
all 23879
all 23880
spec 23881 412 5698
spec 23744 653 23882
spec 23587 142 23883
= 184 7886
imp 23885 89
all 23886
imp 23887 89
imp 23888 23444
all 23889
all 23890
imp 280 23463
all 23892
all 23893
imp 858 23463
all 23895
all 23896
imp 23894 23897
= 4589 822
imp 23899 89
all 23900
imp 23901 89
imp 23902 89
imp 820 23903
imp 23904 89
imp 23905 850
imp 280 23906
all 23907
all 23908
imp 858 23906
all 23910
all 23911
imp 23909 23912
all 23913
spec 864 1778 5698
spec 23914 600 23915
spec 23898 497 23916
mp 23891 23917 5698
mp 23447 23884 23918
mp 23424 23919 5698
mp 23382 23920 5698
mp 23356 23921 5698
mp 23243 23314 23922
= 498 4582
imp 23924 89
all 23925
imp 23926 89
= 405 0
imp 23927 23928
imp 23927 89
+ 4589 1428
= 1427 23931
imp 23932 89
all 23933
imp 23934 89
imp 23935 89
all 23936
imp 23937 89
imp 23938 89
all 23939
imp 23940 89
imp 23941 7664
imp 23941 89
imp 23943 7666
imp 23944 89
imp 23942 23945
imp 23946 89
imp 23930 23947
imp 23948 89
imp 23929 23949
imp 23950 89
imp 3879 89
= 928 4845
imp 23953 89
all 23954
imp 23955 89
= 412 0
imp 23956 23957
imp 23956 89
+ 4852 2049
= 7552 23960
imp 23961 89
all 23962
imp 23963 89
imp 23964 89
all 23965
imp 23966 89
imp 23967 89
all 23968
imp 23969 89
imp 23970 12388
imp 23970 89
imp 23972 11443
imp 23973 89
imp 23971 23974
imp 23975 89
imp 23959 23976
imp 23977 89
imp 23958 23978
imp 23979 89
= 928 4582
imp 23981 89
all 23982
imp 23983 89
imp 23984 10986
imp 23984 89
+ 4589 2049
= 7552 23987
imp 23988 89
all 23989
imp 23990 89
imp 23991 89
all 23992
imp 23993 89
imp 23994 89
all 23995
imp 23996 89
imp 23997 11003
imp 23997 89
imp 23999 3009
imp 24000 89
imp 23998 24001
imp 24002 89
imp 23986 24003
imp 24004 89
imp 23985 24005
imp 24006 89
= 928 8563
imp 24008 89
all 24009
imp 24010 89
imp 24011 206
imp 24011 89
+ 8990 2049
= 7552 24014
imp 24015 89
all 24016
imp 24017 89
imp 24018 89
all 24019
imp 24020 89
imp 24021 89
all 24022
imp 24023 89
imp 24024 466
imp 24024 89
imp 24026 846
imp 24027 89
imp 24025 24028
imp 24029 89
imp 24013 24030
imp 24031 89
imp 24012 24032
imp 24033 89
= 3313 23236
imp 24035 89
all 24036
imp 24037 89
imp 24038 89
all 24039
imp 24040 89
imp 24034 24041
imp 24007 24042
imp 23980 24043
imp 23952 24044
imp 2917 24045
imp 2997 24046
= 372 255
imp 24048 89
all 24049
imp 24050 89
imp 838 3810
imp 2340 24052
all 24053
imp 24054 89
imp 24051 24055
imp 24056 89
imp 3849 89
= 1428 4589
imp 24059 89
all 24060
imp 24061 89
= 477 0
imp 24062 24063
imp 24062 89
+ 495 9741
+ 5115 3011
= 24066 24067
imp 24068 89
all 24069
imp 24070 89
imp 24071 89
all 24072
imp 24073 89
imp 24074 89
all 24075
imp 24076 89
= 477 51
imp 24077 24078
imp 24077 89
imp 24080 11597
imp 24081 89
imp 24079 24082
imp 24083 89
imp 24065 24084
imp 24085 89
imp 24064 24086
imp 24087 89
= 1428 4845
imp 24089 89
all 24090
imp 24091 89
imp 24092 492
imp 24092 89
+ 4852 3011
= 24066 24095
imp 24096 89
all 24097
imp 24098 89
imp 24099 89
all 24100
imp 24101 89
imp 24102 89
all 24103
imp 24104 89
imp 24105 510
imp 24105 89
imp 24107 513
imp 24108 89
imp 24106 24109
imp 24110 89
imp 24094 24111
imp 24112 89
imp 24093 24113
imp 24114 89
= 1428 8775
imp 24116 89
all 24117
imp 24118 89
imp 24119 206
imp 24119 89
+ 9149 3011
= 24066 24122
imp 24123 89
all 24124
imp 24125 89
imp 24126 89
all 24127
imp 24128 89
imp 24129 89
all 24130
imp 24131 89
imp 24132 466
imp 24132 89
imp 24134 846
imp 24135 89
imp 24133 24136
imp 24137 89
imp 24121 24138
imp 24139 89
imp 24120 24140
imp 24141 89
+ 16769 3314
= 3313 24143
imp 24144 89
all 24145
imp 24146 89
imp 24147 89
all 24148
imp 24149 89
imp 24142 24150
imp 24115 24151
imp 24088 24152
imp 24058 24153
imp 24057 24154
imp 2997 24155
all 24156
= 2049 4852
imp 24158 89
all 24159
imp 24160 89
imp 24161 1084
imp 24161 89
+ 5310 3233
= 3232 24164
imp 24165 89
all 24166
imp 24167 89
imp 24168 89
all 24169
imp 24170 89
imp 24171 89
all 24172
imp 24173 89
imp 24174 1182
imp 24174 89
imp 24176 1185
imp 24177 89
imp 24175 24178
imp 24179 89
imp 24163 24180
imp 24181 89
imp 24162 24182
imp 24183 89
= 2049 4589
imp 24185 89
all 24186
imp 24187 89
imp 24188 492
imp 24188 89
+ 5115 3233
= 3232 24191
imp 24192 89
all 24193
imp 24194 89
imp 24195 89
all 24196
imp 24197 89
imp 24198 89
all 24199
imp 24200 89
imp 24201 510
imp 24201 89
imp 24203 513
imp 24204 89
imp 24202 24205
imp 24206 89
imp 24190 24207
imp 24208 89
imp 24189 24209
imp 24210 89
= 2049 8990
imp 24212 89
all 24213
imp 24214 89
imp 24215 206
imp 24215 89
+ 9294 3233
= 3232 24218
imp 24219 89
all 24220
imp 24221 89
imp 24222 89
all 24223
imp 24224 89
imp 24225 89
all 24226
imp 24227 89
imp 24228 466
imp 24228 89
imp 24230 846
imp 24231 89
imp 24229 24232
imp 24233 89
imp 24217 24234
imp 24235 89
imp 24216 24236
imp 24237 89
imp 24238 3322
imp 24211 24239
imp 24184 24240
imp 3224 24241
imp 3222 24242
imp 2997 24243
all 24244
all 24245
= 3011 5115
imp 24247 89
all 24248
imp 24249 89
imp 24250 1084
imp 24250 89
+ 5482 3102
= 3100 24253
imp 24254 89
all 24255
imp 24256 89
imp 24257 89
all 24258
imp 24259 89
imp 24260 89
all 24261
imp 24262 89
imp 24263 1182
imp 24263 89
imp 24265 1185
imp 24266 89
imp 24264 24267
imp 24268 89
imp 24252 24269
imp 24270 89
imp 24251 24271
imp 24272 89
= 3011 142
imp 24274 89
all 24275
imp 24276 89
imp 24277 492
imp 24277 89
+ 653 3102
= 3100 24280
imp 24281 89
all 24282
imp 24283 89
imp 24284 89
all 24285
imp 24286 89
imp 24287 89
all 24288
imp 24289 89
imp 24290 510
imp 24290 89
imp 24292 513
imp 24293 89
imp 24291 24294
imp 24295 89
imp 24279 24296
imp 24297 89
imp 24278 24298
imp 24299 89
* 5115 142
= 3011 24301
imp 24302 89
all 24303
imp 24304 89
imp 24305 206
imp 24305 89
* 5482 653
+ 24308 3102
= 3100 24309
imp 24310 89
all 24311
imp 24312 89
imp 24313 89
all 24314
imp 24315 89
imp 24316 89
all 24317
imp 24318 89
imp 24319 466
imp 24319 89
imp 24321 846
imp 24322 89
imp 24320 24323
imp 24324 89
imp 24307 24325
imp 24326 89
imp 24306 24327
imp 24328 89
imp 24329 3322
imp 24300 24330
imp 24273 24331
imp 3010 24332
imp 3008 24333
imp 2997 24334
all 24335
all 24336
all 24337
= 3233 255
imp 24339 89
all 24340
imp 24341 89
imp 24342 1084
imp 24342 89
+ 405 4336
= 4335 24345
imp 24346 89
all 24347
imp 24348 89
imp 24349 89
all 24350
imp 24351 89
imp 24352 89
all 24353
imp 24354 89
imp 24355 1182
imp 24355 89
imp 24357 1185
imp 24358 89
imp 24356 24359
imp 24360 89
imp 24344 24361
imp 24362 89
imp 24343 24363
imp 24364 89
= 3233 3282
imp 24366 89
all 24367
imp 24368 89
imp 24369 206
imp 24369 89
+ 3289 4336
= 4335 24372
imp 24373 89
all 24374
imp 24375 89
imp 24376 89
all 24377
imp 24378 89
imp 24379 89
all 24380
imp 24381 89
imp 24382 466
imp 24382 89
imp 24384 846
imp 24385 89
imp 24383 24386
imp 24387 89
imp 24371 24388
imp 24389 89
imp 24370 24390
imp 24391 89
imp 24392 3322
imp 4357 24393
imp 24365 24394
imp 11420 24395
imp 11431 24396
imp 2997 24397
all 24398
all 24399
all 24400
all 24401
spec 3333 17 5698
spec 24402 3358 24403
spec 24338 695 24404
spec 24246 405 24405
spec 24157 255 24406
spec 24047 127 24407
mp 2997 24408 5698
mp 2430 24409 5698
mp 3162 24410 5698
mp 23951 24411 5698
mp 22931 24412 5698
mp 22958 24413 5698
mp 23235 23923 24414
subst 23224 1060 477 23227 24415
subst 22965 22967 7593 23213 24416
intro 24417
imp 8987 3543
imp 9001 3847
imp 9003 3849
imp 24421 89
imp 24420 24422
imp 24423 89
imp 8989 24424
imp 24425 89
imp 24419 24426
imp 24427 89
= 388 22868
imp 24429 89
all 24430
imp 24431 89
+ 22873 127
= 695 24433
imp 24434 89
all 24435
imp 24436 89
imp 24437 89
imp 24432 24438
imp 24439 89
* 7683 695
s 24441
= 184 24442
imp 24443 89
all 24444
imp 24445 89
* 1 24442
+ 24447 17
= 3358 24448
imp 24449 89
all 24450
imp 24451 89
imp 24452 89
imp 24446 24453
imp 24454 89
= 7 24442
imp 24456 89
all 24457
imp 24458 89
+ 24447 5
= 3358 24460
imp 24461 89
all 24462
imp 24463 89
imp 24464 89
imp 24459 24465
imp 24466 89
imp 24467 119
imp 24455 24468
* 7886 3358
s 24470
= 184 24471
imp 24472 89
all 24473
imp 24474 89
* 1 24471
+ 24476 17
= 4582 24477
imp 24478 89
all 24479
imp 24480 89
imp 24481 89
imp 24475 24482
imp 24483 89
= 7 24471
imp 24485 89
all 24486
imp 24487 89
+ 24476 5
= 4582 24489
imp 24490 89
all 24491
imp 24492 89
imp 24493 89
imp 24488 24494
imp 24495 89
imp 24496 119
imp 24484 24497
all 24498
spec 12535 497 12556
spec 24499 1 24500
spec 24469 17 24501
mp 22881 24502 5698
mp 24440 24503 5698
subst 24428 1 17 24504 5698
mp 22958 24418 24505
intro 24506
imp 4586 10986
imp 4600 11003
imp 4602 3009
imp 24510 89
imp 24509 24511
imp 24512 89
imp 4588 24513
imp 24514 89
imp 24508 24515
imp 24516 89
= 184 22868
imp 24518 89
all 24519
imp 24520 89
+ 22873 17
= 695 24522
imp 24523 89
all 24524
imp 24525 89
imp 24526 89
imp 24521 24527
imp 24528 89
= 388 24442
imp 24530 89
all 24531
imp 24532 89
+ 24447 127
= 3358 24534
imp 24535 89
all 24536
imp 24537 89
imp 24538 89
imp 24533 24539
imp 24540 89
imp 24467 1072
imp 24541 24542
spec 24499 5 24500
spec 24543 17 24544
mp 24529 24545 5698
mp 24440 24546 5698
subst 24517 5 17 24547 5698
mp 22931 24507 24548
intro 24549
mp 22891 5698 5698
intro 24551
intro 24552
mp 22893 5698 24553
intro 24554
dne 24555
mp 22891 24550 24556
intro 24557
mp 22881 5698 5698
intro 24559
intro 24560
mp 22893 5698 24561
intro 24562
dne 24563
mp 22881 24558 24564
intro 24565
mp 22894 24566 5698
mp 22904 5698 24567
intro 24568
gen 24569
mp 22896 5698 24570
intro 24571
dne 24572
intro 24573
mp 22853 5698 5698
intro 24575
intro 24576
mp 22855 5698 24577
intro 24578
dne 24579
mp 22853 24574 24580
intro 24581
mp 22454 5698 5698
intro 24583
intro 24584
mp 22855 5698 24585
intro 24586
dne 24587
mp 22454 24582 24588
intro 24589
mp 22856 24590 5698
mp 22866 5698 24591
intro 24592
gen 24593
mp 22858 5698 24594
intro 24595
dne 24596
intro 24597
mp 847 24598 12640
intro 24599
mp 845 24600 12648
intro 24601
= 5206 5205
imp 24603 89
all 24604
imp 24605 89
= 5402 5401
imp 24607 89
all 24608
imp 24609 89
imp 22454 850
imp 24610 24611
= 184 5574
imp 24613 89
all 24614
imp 24615 89
imp 24616 5245
all 24617
spec 24618 487 5698
spec 24612 1 24619
spec 107 4952 5698
mp 24606 24620 24621
mp 22288 24622 5698
mp 850 24602 24623
intro 24624
mp 22831 5698 5698
intro 24626
intro 24627
mp 22833 5698 24628
intro 24629
dne 24630
mp 22831 24625 24631
intro 24632
mp 22288 5698 5698
intro 24634
intro 24635
mp 22833 5698 24636
intro 24637
dne 24638
mp 22288 24633 24639
intro 24640
mp 22834 24641 5698
mp 22843 5698 24642
intro 24643
gen 24644
mp 22836 5698 24645
intro 24646
dne 24647
intro 24648
mp 22294 5698 5698
intro 24650
intro 24651
mp 22296 5698 24652
intro 24653
dne 24654
mp 22294 24649 24655
intro 24656
mp 22293 5698 5698
intro 24658
intro 24659
mp 22296 5698 24660
intro 24661
dne 24662
mp 22293 24657 24663
intro 24664
mp 22297 5698 5698
intro 24666
intro 24667
mp 22299 5698 24668
intro 24669
dne 24670
mp 22297 24665 24671
intro 24672
mp 22273 5698 5698
intro 24674
intro 24675
mp 22299 5698 24676
intro 24677
dne 24678
mp 22273 24673 24679
intro 24680
mp 22300 24681 5698
mp 16494 5698 24682
intro 24683
gen 24684
mp 22302 5698 24685
intro 24686
dne 24687
mp 16485 5698 24688
intro 24689
gen 24690
mp 22305 22821 24691
intro 24692
dne 24693
intro 24694
mp 21892 5698 12591
intro 24696
dne 24697
mp 6612 24695 24698
intro 24699
mp 21891 5698 5698
intro 24701
intro 24702
mp 21892 5698 24703
intro 24704
dne 24705
mp 21891 24700 24706
intro 24707
mp 21893 5698 5698
intro 24709
intro 24710
mp 21895 5698 24711
intro 24712
dne 24713
mp 21893 24708 24714
intro 24715
mp 21871 5698 5698
intro 24717
intro 24718
mp 21895 5698 24719
intro 24720
dne 24721
mp 21871 24716 24722
intro 24723
mp 21896 24724 5698
mp 16450 5698 24725
intro 24726
gen 24727
mp 21898 5698 24728
intro 24729
dne 24730
mp 16443 5698 24731
intro 24732
gen 24733
mp 21901 22243 24734
intro 24735
dne 24736
intro 24737
mp 21509 5698 5698
intro 24739
intro 24740
mp 21511 5698 24741
intro 24742
dne 24743
mp 21509 24738 24744
intro 24745
mp 21508 5698 5698
intro 24747
intro 24748
mp 21511 5698 24749
intro 24750
dne 24751
mp 21508 24746 24752
intro 24753
mp 21512 5698 5698
intro 24755
intro 24756
mp 21514 5698 24757
intro 24758
dne 24759
mp 21512 24754 24760
intro 24761
mp 21488 5698 5698
intro 24763
intro 24764
mp 21514 5698 24765
intro 24766
dne 24767
mp 21488 24762 24768
intro 24769
mp 21515 24770 5698
mp 16403 5698 24771
intro 24772
gen 24773
mp 21517 5698 24774
intro 24775
dne 24776
mp 16396 5698 24777
intro 24778
gen 24779
mp 21520 21857 24780
intro 24781
dne 24782
intro 24783
intro 24784
intro 24785
intro 24786
gen 24787
gen 24788
gen 24789
intro 24790
gen 24791
mp 21022 21446 24792
intro 24793
gen 24794
gen 24795
gen 24796
gen 24797
mp 3483 20927 24798
intro 24799
= 3313 8126
imp 24801 89
all 24802
imp 24803 89
imp 24804 89
all 24805
imp 24806 89
mp 3307 5698 5698
intro 24808
intro 24809
mp 3309 5698 24810
intro 24811
dne 24812
mp 3288 24813 5698
mp 3301 5698 5698
intro 24815
intro 24816
mp 3305 24814 24817
intro 24818
dne 24819
mp 3300 24820 5698
subst 839 1 51 24821 6333
= 6207 21149
imp 24823 89
all 24824
imp 24825 89
imp 24826 89
all 24827
imp 24828 89
mp 3251 5698 5698
intro 24830
intro 24831
mp 3253 5698 24832
intro 24833
dne 24834
mp 3230 24835 5698
mp 3247 5698 5698
intro 24837
intro 24838
mp 3249 24836 24839
intro 24840
dne 24841
mp 3246 24842 5698
subst 2099 17 371 24843 6205
mp 3278 5698 5698
intro 24845
intro 24846
mp 3280 5698 24847
intro 24848
dne 24849
mp 3260 24850 5698
mp 3274 5698 5698
intro 24852
intro 24853
mp 3276 24851 24854
intro 24855
dne 24856
mp 3273 24857 5698
subst 913 5 371 24858 6309
subst 16568 371 5 24859 16653
subst 24829 371 17 24844 24860
subst 24807 51 1 24822 24861
intro 24862
imp 3244 3271
imp 3271 3244
imp 24865 89
imp 24864 24866
imp 24867 89
imp 3300 24868
imp 24868 3300
imp 24870 89
imp 24869 24871
= 3011 5
imp 24873 89
all 24874
imp 24875 89
imp 24876 89
+ 9859 3102
= 3100 24878
imp 24879 89
all 24880
imp 24881 89
imp 24882 89
all 24883
imp 24884 89
imp 24885 89
all 24886
imp 24887 89
= 3100 18375
imp 24889 89
all 24890
imp 24891 89
imp 24892 89
all 24893
imp 24894 89
imp 24895 89
all 24896
imp 24897 89
imp 3124 24898
imp 24898 3124
imp 24900 89
imp 24899 24901
imp 24902 89
imp 24888 24903
imp 24903 24888
imp 24905 89
imp 24904 24906
imp 24907 89
imp 24877 24908
imp 3016 24909
imp 3010 24910
imp 3008 24911
imp 2997 24912
= 3233 17
imp 24914 89
all 24915
imp 24916 89
imp 24917 89
= 3233 5
imp 24919 89
all 24920
imp 24921 89
imp 24922 89
+ 1060 4336
= 4335 24924
imp 24925 89
all 24926
imp 24927 89
imp 24928 89
all 24929
imp 24930 89
imp 24931 89
all 24932
imp 24933 89
+ 142 4336
= 4335 24935
imp 24936 89
all 24937
imp 24938 89
imp 24939 89
all 24940
imp 24941 89
imp 24942 89
all 24943
imp 24944 89
+ 127 4336
= 4335 24946
imp 24947 89
all 24948
imp 24949 89
imp 24950 89
all 24951
imp 24952 89
imp 24953 89
all 24954
imp 24955 89
imp 24945 24956
imp 24956 24945
imp 24958 89
imp 24957 24959
imp 24960 89
imp 24934 24961
imp 24961 24934
imp 24963 89
imp 24962 24964
imp 24965 89
imp 24923 24966
imp 24918 24967
imp 11420 24968
imp 11431 24969
imp 2997 24970
all 24971
spec 3200 255 5698
spec 24972 142 24973
spec 24913 127 24974
mp 2997 24975 5698
mp 3222 24976 5698
mp 3224 24977 5698
mp 3230 24978 5698
mp 3260 24979 5698
mp 24870 5698 5698
intro 24981
intro 24982
mp 24872 24980 24983
intro 24984
dne 24985
mp 3244 5698 5698
intro 24987
dne 24988
intro 24989
mp 24864 5698 24990
mp 3271 5698 5698
intro 24992
dne 24993
intro 24994
mp 24865 24991 24995
intro 24996
mp 24868 24986 24997
mp 3300 24863 24998
mp 3322 5698 24999
intro 25000
mp 3303 5698 5698
intro 25002
intro 25003
mp 3305 24814 25004
intro 25005
dne 25006
mp 3302 25007 5698
subst 839 1 371 25008 6333
= 17374 21149
imp 25010 89
all 25011
imp 25012 89
imp 25013 89
all 25014
imp 25015 89
mp 3272 5698 5698
intro 25017
intro 25018
mp 3276 24851 25019
intro 25020
dne 25021
mp 3271 25022 5698
subst 913 5 51 25023 6309
subst 17388 51 5 25024 17444
subst 25016 371 17 24844 25025
subst 24807 371 1 25009 25026
intro 25027
mp 24865 5698 5698
intro 25029
intro 25030
mp 24867 5698 25031
intro 25032
dne 25033
mp 3271 25034 5698
mp 3244 5698 25035
intro 25036
mp 24869 5698 5698
intro 25038
intro 25039
mp 24872 24980 25040
intro 25041
dne 25042
mp 3300 25043 5698
mp 24868 25037 25044
intro 25045
mp 3302 25028 25046
mp 3322 5698 25047
intro 25048
mp 3273 25001 25049
intro 25050
dne 25051
mp 3322 5698 25052
intro 25053
mp 3245 5698 5698
intro 25055
intro 25056
mp 3249 24836 25057
intro 25058
dne 25059
mp 3244 25060 5698
subst 2099 17 51 25061 6205
subst 17497 371 5 24859 17532
subst 25016 51 17 25062 25063
subst 24807 371 1 25009 25064
intro 25065
mp 24864 5698 5698
intro 25067
intro 25068
mp 24867 5698 25069
intro 25070
dne 25071
mp 3244 25072 5698
mp 3271 5698 25073
intro 25074
mp 24868 25075 25044
intro 25076
mp 3302 25066 25077
mp 3322 5698 25078
intro 25079
subst 17557 51 5 25024 6436
subst 24829 51 17 25062 25081
subst 24807 51 1 24822 25082
intro 25083
mp 24864 5698 17562
mp 24865 25085 17562
intro 25086
mp 24868 24986 25087
mp 3300 25084 25088
mp 3322 5698 25089
intro 25090
mp 3273 25080 25091
intro 25092
dne 25093
mp 3322 5698 25094
intro 25095
mp 3246 25054 25096
intro 25097
dne 25098
intro 25099
= 3011 2047
imp 25101 89
all 25102
imp 25103 89
imp 25104 89
imp 24877 25105
imp 3016 25106
imp 3008 25107
= 3233 69
imp 25109 89
all 25110
imp 25111 89
imp 25112 89
imp 24923 25113
imp 24918 25114
imp 11431 25115
all 25116
spec 2437 255 5698
spec 25117 142 25118
spec 25108 127 25119
mp 3222 25120 5698
mp 3230 25121 5698
mp 3260 25122 5698
mp 3288 25100 25123
mp 3322 5698 25124
intro 25125
mp 3287 5698 5698
intro 25127
intro 25128
mp 3309 5698 25129
intro 25130
dne 25131
mp 3286 25132 5698
subst 839 1 0 25133 6333
+ 0 3312
+ 14005 3314
= 25135 25136
imp 25137 89
all 25138
imp 25139 89
imp 25140 89
all 25141
imp 25142 89
mp 3259 5698 5698
intro 25144
intro 25145
mp 3280 5698 25146
intro 25147
dne 25148
mp 3258 25149 5698
subst 913 5 0 25150 6309
+ 0 6335
* 127 0
+ 25153 3314
= 25152 25154
imp 25155 89
all 25156
imp 25157 89
* 142 0
+ 25159 3314
= 25135 25160
imp 25161 89
all 25162
imp 25163 89
imp 25164 89
spec 25165 0 5698
+ 20158 6335
= 25152 25167
spec 25156 0 5698
= 25152 1
+ 25153 6335
= 1 25171
= 25171 1
= 25152 2
refl 25152
law 25175
subst 25174 6335 0 6418 25176
= 25171 6422
mul0 17
law 25179
refl 25167
law 25181
subst 25178 20158 0 25180 25182
subst 25173 25152 15388 25177 25183
subst 25173 15388 0 15390 25184
subst 25172 25167 0 25185 25182
subst 25170 15388 0 15390 25177
subst 25170 0 25167 25186 25187
mp 25168 25169 25188
intro 25189
mp 25158 25166 25190
intro 25191
subst 25143 0 5 25151 25192
subst 24807 0 1 25134 25193
intro 25194
imp 3230 3258
imp 3286 25196
imp 25196 3286
imp 25198 89
imp 25197 25199
imp 3016 24876
imp 25104 25201
imp 25201 25104
imp 25203 89
imp 25202 25204
imp 25205 89
imp 3008 25206
imp 24918 24922
imp 25112 25208
imp 25208 25112
imp 25210 89
imp 25209 25211
imp 25212 89
imp 11431 25213
all 25214
spec 3210 255 5698
spec 25215 142 25216
spec 25207 127 25217
mp 3222 25218 5698
mp 25198 5698 5698
intro 25220
intro 25221
mp 25200 25219 25222
intro 25223
dne 25224
mp 25196 25225 17562
mp 3286 25195 25226
mp 3322 5698 25227
intro 25228
mp 3260 25126 25229
intro 25230
dne 25231
mp 3322 5698 25232
intro 25233
= 25135 21149
imp 25235 89
all 25236
imp 25237 89
imp 25238 89
all 25239
imp 25240 89
mp 3229 5698 5698
intro 25242
intro 25243
mp 3253 5698 25244
intro 25245
dne 25246
mp 3228 25247 5698
subst 2099 17 0 25248 6205
+ 20786 3314
= 25152 25250
imp 25251 89
all 25252
imp 25253 89
* 0 127
+ 25255 3314
= 25135 25256
imp 25257 89
all 25258
imp 25259 89
imp 25260 89
spec 25261 0 5698
+ 3526 6335
= 25152 25263
spec 25252 0 5698
+ 20786 6335
= 1 25266
= 25266 1
= 25266 6422
refl 25263
law 25270
subst 25269 3526 0 20801 25271
subst 25268 25152 15388 25177 25272
subst 25268 15388 0 15390 25273
subst 25267 25263 0 25274 25271
subst 25170 0 25263 25275 25187
mp 25264 25265 25276
intro 25277
mp 25254 25262 25278
intro 25279
subst 25241 0 17 25249 25280
subst 24807 0 1 25134 25281
intro 25282
mp 3228 5698 5698
intro 25284
dne 25285
intro 25286
mp 25196 25225 25287
mp 3286 25283 25288
mp 3322 5698 25289
intro 25290
mp 3230 25234 25291
intro 25292
dne 25293
intro 25294
intro 25295
intro 25296
intro 25297
intro 25298
intro 25299
gen 25300
gen 25301
gen 25302
gen 25303
gen 25304
gen 25305
mp 3334 24800 25306
intro 25307
imp 1470 2165
imp 2165 1470
imp 25310 89
imp 25309 25311
imp 1618 2393
all 25313
imp 1523 466
imp 837 25315
all 25316
= 59 161
imp 25318 89
all 25319
imp 25320 89
imp 25321 837
imp 837 25321
imp 25323 89
imp 25322 25324
imp 25325 89
imp 25317 25326
all 25327
spec 2419 5 5698
spec 25328 1 25329
spec 2417 17 25330
mp 2914 5698 5698
intro 25332
intro 25333
mp 2916 5698 25334
intro 25335
dne 25336
spec 2913 1 25337
mp 1618 25338 5698
mp 838 25339 5698
subst 1618 1 127 25340 5698
mp 2213 5698 25341
intro 25342
dne 25343
intro 25344
intro 25345
gen 25346
mp 25314 25331 25347
mp 25309 5698 5698
intro 25349
intro 25350
mp 25312 25348 25351
intro 25352
dne 25353
mp 1470 25354 5698
intro 25355
intro 25356
mp 3203 5698 25357
= 928 17
imp 25359 89
all 25360
imp 25361 89
= 928 69
imp 25363 89
all 25364
imp 25365 89
imp 25362 25366
= 1428 17
imp 25368 89
all 25369
imp 25370 89
= 1428 69
imp 25372 89
all 25373
imp 25374 89
imp 25371 25375
all 25376
spec 1473 17 5698
spec 25377 1 25378
spec 25367 5 25379
mp 1425 5698 5698
mp 2165 25380 25381
subst 20073 64 59 13855 25382
mp 1470 5698 25383
intro 25384
= 928 163
imp 25386 89
all 25387
imp 25388 89
imp 2213 25389
spec 25377 5 25378
spec 25390 1 25391
mp 1423 25392 5698
mp 1470 5698 25393
intro 25394
mp 1425 25385 25395
intro 25396
dne 25397
intro 25398
mp 3204 25358 25399
intro 25400
intro 25401
gen 25402
gen 25403
gen 25404
mp 3211 25308 25405
intro 25406
imp 1176 89
all 25408
imp 15526 89
imp 1129 25410
imp 25411 89
imp 25412 89
all 25413
imp 25414 89
imp 1458 25415
imp 25416 89
imp 1938 25417
imp 25418 89
imp 25419 89
all 25420
imp 25421 89
spec 1946 17 5698
spec 25422 371 25423
+ 3282 2049
= 7552 25425
imp 25426 89
all 25427
imp 25428 89
imp 25429 89
all 25430
imp 25431 89
imp 25432 89
all 25433
imp 25434 89
= 7552 20471
imp 25436 89
all 25437
imp 25438 89
imp 25439 89
all 25440
imp 25441 89
imp 25442 89
all 25443
imp 25444 89
= 7552 2050
imp 25446 89
all 25447
imp 25448 89
imp 25449 89
all 25450
imp 25451 89
imp 25452 89
all 25453
imp 25454 89
imp 25445 25455
imp 25455 25445
imp 25457 89
imp 25456 25458
imp 25459 89
imp 25435 25460
imp 25460 25435
imp 25462 89
imp 25461 25463
imp 25464 89
= 142 208
imp 25466 89
all 25467
spec 1054 127 5698
imp 870 870
imp 19590 25470
spec 13868 51 13869
spec 25471 127 25472
mp 19590 25473 19592
spec 13865 127 13870
mp 1145 25475 13872
spec 2439 127 5698
mp 2917 25477 5698
mp 2910 25476 25478
mp 1515 25474 25479
mp 1515 25469 25480
+ 8135 3011
= 24066 25482
imp 25483 89
all 25484
imp 25485 89
imp 25486 89
all 25487
imp 25488 89
imp 25489 89
all 25490
imp 25491 89
= 24066 20479
imp 25493 89
all 25494
imp 25495 89
imp 25496 89
all 25497
imp 25498 89
imp 25499 89
all 25500
imp 25501 89
= 24066 18108
imp 25503 89
all 25504
imp 25505 89
imp 25506 89
all 25507
imp 25508 89
imp 25509 89
all 25510
imp 25511 89
imp 25502 25512
imp 25512 25502
imp 25514 89
imp 25513 25515
imp 25516 89
imp 25492 25517
imp 25517 25492
imp 25519 89
imp 25518 25520
imp 25521 89
imp 2707 2665
imp 25523 89
imp 25524 89
imp 387 25525
imp 25526 89
imp 25527 89
all 25528
imp 25529 89
imp 25530 89
all 25531
imp 25532 89
imp 25533 89
all 25534
imp 1705 3056
all 25536
all 25537
imp 25538 2529
imp 25539 89
imp 25540 89
imp 387 25541
imp 25542 89
imp 25543 89
all 25544
imp 25545 89
imp 25546 89
all 25547
imp 25548 89
imp 25549 89
all 25550
imp 25551 89
spec 2582 127 5698
spec 25552 5 25553
imp 24872 89
imp 3098 89
all 25556
spec 25552 17 25553
= 3233 405
imp 25559 89
all 25560
imp 25561 89
imp 25562 89
= 3233 653
imp 25564 89
all 25565
imp 25566 89
imp 25567 89
= 16814 412
imp 25569 89
imp 1149 25570
imp 25571 89
imp 25572 89
all 25573
imp 25574 89
imp 1145 25575
imp 25576 89
imp 16812 25577
imp 25578 89
= 405 276
= 184 477
imp 25581 89
all 25582
imp 25583 89
* 5 593
s 25585
+ 25586 1
= 25587 2450
imp 25588 89
all 25589
imp 25590 89
+ 2455 25585
= 142 25592
imp 25593 89
all 25594
imp 25595 89
imp 25596 89
imp 25591 25597
imp 25598 89
imp 322 25599
imp 25584 25600
all 25601
all 25602
imp 4282 89
imp 25603 25604
imp 25605 89
imp 25606 89
imp 387 25607
imp 25608 89
imp 25609 89
all 25610
imp 25611 89
imp 25612 89
all 25613
imp 25614 89
imp 25584 3056
all 25616
all 25617
imp 13154 89
imp 25618 25619
imp 25620 89
imp 25621 89
imp 387 25622
imp 25623 89
imp 25624 89
all 25625
imp 25626 89
imp 25627 89
all 25628
imp 25629 89
+ 2720 4336
= 4335 25631
imp 25632 89
all 25633
imp 25634 89
imp 25635 89
all 25636
imp 25637 89
imp 25638 89
all 25639
imp 25640 89
+ 477 4336
= 4335 25642
imp 25643 89
all 25644
imp 25645 89
imp 25646 89
all 25647
imp 25648 89
imp 25649 89
all 25650
imp 25651 89
+ 412 4336
= 4335 25653
imp 25654 89
all 25655
imp 25656 89
imp 25657 89
all 25658
imp 25659 89
imp 25660 89
all 25661
imp 25662 89
imp 25652 25663
imp 25663 25652
imp 25665 89
imp 25664 25666
imp 25667 89
imp 25641 25668
imp 25668 25641
imp 25670 89
imp 25669 25671
imp 25672 89
imp 25630 25673
imp 25615 25674
imp 25580 25675
imp 25579 25676
imp 25568 25677
imp 25563 25678
imp 11420 25679
imp 11431 25680
imp 2997 25681
= 3102 412
imp 25683 89
all 25684
imp 25685 89
imp 25686 89
= 3102 405
imp 25688 89
all 25689
imp 25690 89
imp 25691 89
= 16778 477
imp 25693 89
imp 1149 25694
imp 25695 89
imp 25696 89
all 25697
imp 25698 89
imp 1145 25699
imp 25700 89
imp 16776 25701
imp 25702 89
= 412 253
= 184 487
imp 25705 89
all 25706
imp 25707 89
* 5 497
s 25709
+ 25710 1
= 25711 2450
imp 25712 89
all 25713
imp 25714 89
+ 2455 25709
= 142 25716
imp 25717 89
all 25718
imp 25719 89
imp 25720 89
imp 25715 25721
imp 25722 89
imp 322 25723
imp 25708 25724
all 25725
all 25726
imp 21458 89
imp 25727 25728
imp 25729 89
imp 25730 89
imp 387 25731
imp 25732 89
imp 25733 89
all 25734
imp 25735 89
imp 25736 89
all 25737
imp 25738 89
imp 25708 25600
all 25740
all 25741
imp 6077 89
imp 25742 25743
imp 25744 89
imp 25745 89
imp 387 25746
imp 25747 89
imp 25748 89
all 25749
imp 25750 89
imp 25751 89
all 25752
imp 25753 89
+ 16486 10991
= 10990 25755
imp 25756 89
all 25757
imp 25758 89
imp 25759 89
all 25760
imp 25761 89
imp 25762 89
all 25763
imp 25764 89
+ 487 10991
= 10990 25766
imp 25767 89
all 25768
imp 25769 89
imp 25770 89
all 25771
imp 25772 89
imp 25773 89
all 25774
imp 25775 89
+ 477 10991
= 10990 25777
imp 25778 89
all 25779
imp 25780 89
imp 25781 89
all 25782
imp 25783 89
imp 25784 89
all 25785
imp 25786 89
imp 25776 25787
imp 25787 25776
imp 25789 89
imp 25788 25790
imp 25791 89
imp 25765 25792
imp 25792 25765
imp 25794 89
imp 25793 25795
imp 25796 89
imp 25754 25797
imp 25739 25798
imp 25704 25799
imp 25703 25800
imp 25692 25801
imp 25687 25802
imp 11444 25803
imp 11442 25804
imp 2997 25805
all 25806
= 4336 477
imp 25808 89
all 25809
imp 25810 89
imp 25811 89
= 4336 412
imp 25813 89
all 25814
imp 25815 89
imp 25816 89
imp 1140 10986
* 371 405
+ 25819 1
= 25820 487
imp 25821 89
imp 1149 25822
imp 25823 89
imp 25824 89
all 25825
imp 25826 89
imp 1145 25827
imp 25828 89
imp 25818 25829
imp 25830 89
= 477 183
= 184 593
imp 25833 89
all 25834
imp 25835 89
* 5 600
s 25837
+ 25838 1
= 25839 2450
imp 25840 89
all 25841
imp 25842 89
+ 2455 25837
= 142 25844
imp 25845 89
all 25846
imp 25847 89
imp 25848 89
imp 25843 25849
imp 25850 89
imp 322 25851
imp 25836 25852
all 25853
all 25854
imp 6578 89
imp 25855 25856
imp 25857 89
imp 25858 89
imp 387 25859
imp 25860 89
imp 25861 89
all 25862
imp 25863 89
imp 25864 89
all 25865
imp 25866 89
imp 25836 25724
all 25868
all 25869
= 388 6565
imp 25871 89
all 25872
imp 25873 89
+ 6570 127
= 17 25875
imp 25876 89
all 25877
imp 25878 89
imp 25879 89
imp 25874 25880
imp 25881 89
imp 25882 89
imp 25870 25883
imp 25884 89
imp 25885 89
imp 387 25886
imp 25887 89
imp 25888 89
all 25889
imp 25890 89
imp 25891 89
all 25892
imp 25893 89
+ 7593 11095
= 11094 25895
imp 25896 89
all 25897
imp 25898 89
imp 25899 89
all 25900
imp 25901 89
imp 25902 89
all 25903
imp 25904 89
+ 593 11095
= 11094 25906
imp 25907 89
all 25908
imp 25909 89
imp 25910 89
all 25911
imp 25912 89
imp 25913 89
all 25914
imp 25915 89
+ 487 11095
= 11094 25917
imp 25918 89
all 25919
imp 25920 89
imp 25921 89
all 25922
imp 25923 89
imp 25924 89
all 25925
imp 25926 89
imp 25916 25927
imp 25927 25916
imp 25929 89
imp 25928 25930
imp 25931 89
imp 25905 25932
imp 25932 25905
imp 25934 89
imp 25933 25935
imp 25936 89
imp 25894 25937
imp 25867 25938
imp 25832 25939
imp 25831 25940
imp 25817 25941
imp 25812 25942
imp 11598 25943
imp 11596 25944
imp 2997 25945
all 25946
all 25947
= 372 593
imp 25949 89
all 25950
imp 25951 89
imp 838 11758
imp 1775 25953
all 25954
imp 25955 89
imp 25952 25956
imp 25957 89
= 487 371
imp 25959 89
= 10991 487
imp 25961 89
all 25962
imp 25963 89
imp 25964 89
= 10991 477
imp 25966 89
all 25967
imp 25968 89
imp 25969 89
= 487 183
* 5 1778
s 25972
+ 25973 1
= 25974 2450
imp 25975 89
all 25976
imp 25977 89
+ 2455 25972
= 142 25979
imp 25980 89
all 25981
imp 25982 89
imp 25983 89
imp 25978 25984
imp 25985 89
imp 322 25986
imp 3040 25987
all 25988
all 25989
imp 25990 3060
imp 25991 89
imp 25992 89
imp 387 25993
imp 25994 89
imp 25995 89
all 25996
imp 25997 89
imp 25998 89
all 25999
imp 26000 89
imp 3040 25852
all 26002
all 26003
imp 26004 3087
imp 26005 89
imp 26006 89
imp 387 26007
imp 26008 89
imp 26009 89
all 26010
imp 26011 89
imp 26012 89
all 26013
imp 26014 89
+ 11941 11185
= 11184 26016
imp 26017 89
all 26018
imp 26019 89
imp 26020 89
all 26021
imp 26022 89
imp 26023 89
all 26024
imp 26025 89
+ 497 11185
= 11184 26027
imp 26028 89
all 26029
imp 26030 89
imp 26031 89
all 26032
imp 26033 89
imp 26034 89
all 26035
imp 26036 89
+ 593 11185
= 11184 26038
imp 26039 89
all 26040
imp 26041 89
imp 26042 89
all 26043
imp 26044 89
imp 26045 89
all 26046
imp 26047 89
imp 26037 26048
imp 26048 26037
imp 26050 89
imp 26049 26051
imp 26052 89
imp 26026 26053
imp 26053 26026
imp 26055 89
imp 26054 26056
imp 26057 89
imp 26015 26058
imp 26001 26059
imp 25971 26060
imp 16800 26061
imp 25970 26062
imp 25965 26063
imp 25960 26064
imp 25958 26065
imp 2997 26066
all 26067
all 26068
all 26069
= 372 497
imp 26071 89
all 26072
imp 26073 89
imp 838 12041
imp 692 26075
all 26076
imp 26077 89
imp 26074 26078
imp 26079 89
imp 11860 89
= 11095 593
imp 26082 89
all 26083
imp 26084 89
imp 26085 89
= 11095 255
imp 26087 89
all 26088
imp 26089 89
imp 26090 89
= 3024 497
imp 26092 89
imp 1149 26093
imp 26094 89
imp 26095 89
all 26096
imp 26097 89
imp 1145 26098
imp 26099 89
imp 3022 26100
imp 26101 89
= 593 183
* 5 695
s 26104
+ 26105 1
= 26106 2450
imp 26107 89
all 26108
imp 26109 89
+ 2455 26104
= 142 26111
imp 26112 89
all 26113
imp 26114 89
imp 26115 89
imp 26110 26116
imp 26117 89
imp 322 26118
imp 3040 26119
all 26120
all 26121
imp 26122 3060
imp 26123 89
imp 26124 89
imp 387 26125
imp 26126 89
imp 26127 89
all 26128
imp 26129 89
imp 26130 89
all 26131
imp 26132 89
* 600 405
+ 26134 11277
= 11276 26135
imp 26136 89
all 26137
imp 26138 89
imp 26139 89
all 26140
imp 26141 89
imp 26142 89
all 26143
imp 26144 89
+ 600 11277
= 11276 26146
imp 26147 89
all 26148
imp 26149 89
imp 26150 89
all 26151
imp 26152 89
imp 26153 89
all 26154
imp 26155 89
+ 405 11277
= 11276 26157
imp 26158 89
all 26159
imp 26160 89
imp 26161 89
all 26162
imp 26163 89
imp 26164 89
all 26165
imp 26166 89
imp 26156 26167
imp 26167 26156
imp 26169 89
imp 26168 26170
imp 26171 89
imp 26145 26172
imp 26172 26145
imp 26174 89
imp 26173 26175
imp 26176 89
imp 3098 26177
imp 26133 26178
imp 26103 26179
imp 26102 26180
imp 26091 26181
imp 26086 26182
imp 26081 26183
imp 26080 26184
imp 2997 26185
all 26186
all 26187
all 26188
all 26189
= 372 600
imp 26191 89
all 26192
imp 26193 89
imp 838 12104
imp 3355 26195
all 26196
imp 26197 89
imp 26194 26198
imp 26199 89
= 497 371
imp 26201 89
= 11185 653
imp 26203 89
all 26204
imp 26205 89
imp 26206 89
= 11185 255
imp 26208 89
all 26209
imp 26210 89
imp 26211 89
= 3024 600
imp 26213 89
imp 1149 26214
imp 26215 89
imp 26216 89
all 26217
imp 26218 89
imp 1145 26219
imp 26220 89
imp 3022 26221
imp 26222 89
= 497 183
+ 3101 11370
= 11369 26225
imp 26226 89
all 26227
imp 26228 89
imp 26229 89
all 26230
imp 26231 89
imp 26232 89
all 26233
imp 26234 89
+ 412 11370
= 11369 26236
imp 26237 89
all 26238
imp 26239 89
imp 26240 89
all 26241
imp 26242 89
imp 26243 89
all 26244
imp 26245 89
+ 405 11370
= 11369 26247
imp 26248 89
all 26249
imp 26250 89
imp 26251 89
all 26252
imp 26253 89
imp 26254 89
all 26255
imp 26256 89
imp 26246 26257
imp 26257 26246
imp 26259 89
imp 26258 26260
imp 26261 89
imp 26235 26262
imp 26262 26235
imp 26264 89
imp 26263 26265
imp 26266 89
imp 3098 26267
imp 3071 26268
imp 26224 26269
imp 26223 26270
imp 26212 26271
imp 26207 26272
imp 26202 26273
imp 26200 26274
imp 2997 26275
all 26276
all 26277
all 26278
all 26279
all 26280
spec 3160 653 5698
spec 26281 255 26282
spec 26190 142 26283
spec 26070 127 26284
spec 25948 17 26285
spec 25807 5 26286
spec 25682 1 26287
mp 2997 26288 5698
mp 3008 26289 5698
mp 3010 26290 5698
mp 3016 26291 5698
mp 3021 26292 5698
mp 3035 26293 5698
mp 3036 26294 5698
mp 3071 26295 5698
mp 3098 26296 5698
mp 3145 5698 26297
intro 26298
gen 26299
mp 25557 25558 26300
intro 26301
dne 26302
mp 25555 5698 26303
intro 26304
gen 26305
mp 25535 25554 26306
intro 26307
dne 26308
mp 25522 5698 26309
intro 26310
gen 26311
mp 25468 25481 26312
intro 26313
dne 26314
mp 25465 5698 26315
intro 26316
gen 26317
mp 25409 25424 26318
intro 26319
dne 26320
intro 26321
intro 26322
intro 26323
intro 26324
intro 26325
gen 26326
gen 26327
gen 26328
mp 3201 25407 26329
intro 26330
= 3011 8135
imp 26332 89
all 26333
imp 26334 89
imp 26335 89
* 5 16486
s 26337
+ 26338 1
= 26339 2450
imp 26340 89
all 26341
imp 26342 89
+ 2455 26337
= 142 26344
imp 26345 89
all 26346
imp 26347 89
imp 26348 89
imp 26343 26349
imp 26350 89
imp 322 26351
imp 3040 26352
all 26353
all 26354
= 1865 656
imp 26356 89
all 26357
imp 26358 89
+ 661 1060
= 17 26360
imp 26361 89
all 26362
imp 26363 89
imp 26364 89
imp 26359 26365
imp 26366 89
imp 26367 89
imp 26355 26368
imp 26369 89
imp 26370 89
imp 387 26371
imp 26372 89
imp 26373 89
all 26374
imp 26375 89
imp 26376 89
all 26377
imp 26378 89
imp 3124 89
imp 3135 89
mp 3124 5698 5698
intro 26382
dne 26383
intro 26384
mp 3136 5698 26385
mp 3135 5698 5698
intro 26387
dne 26388
intro 26389
mp 3137 26386 26390
intro 26391
intro 26392
mp 3141 5698 26393
+ 1094 3231
+ 51 3233
= 26395 26396
imp 26397 89
all 26398
imp 26399 89
imp 26400 89
all 26401
imp 26402 89
imp 3113 26403
imp 26403 3113
imp 26405 89
imp 26404 26406
+ 3289 3231
+ 0 3233
= 26408 26409
imp 26410 89
all 26411
imp 26412 89
imp 26413 89
all 26414
imp 26415 89
imp 26416 89
+ 3101 3099
+ 0 3102
= 26418 26419
imp 26420 89
all 26421
imp 26422 89
imp 26423 89
all 26424
imp 26425 89
imp 26426 89
* 5 7593
s 26428
+ 26429 1
= 26430 2450
imp 26431 89
all 26432
imp 26433 89
+ 2455 26428
= 142 26435
imp 26436 89
all 26437
imp 26438 89
imp 26439 89
imp 26434 26440
imp 26441 89
imp 322 26442
imp 25584 26443
all 26444
all 26445
imp 26446 25619
imp 26447 89
imp 26448 89
imp 387 26449
imp 26450 89
imp 26451 89
all 26452
imp 26453 89
imp 26454 89
all 26455
imp 26456 89
+ 17 3099
+ 51 3102
= 26458 26459
imp 26460 89
all 26461
imp 26462 89
imp 26463 89
all 26464
imp 26465 89
imp 25641 26466
imp 26466 25641
imp 26468 89
imp 26467 26469
imp 26470 89
imp 26457 26471
imp 25579 26472
imp 26427 26473
imp 11431 26474
+ 2720 4334
+ 0 4336
= 26476 26477
imp 26478 89
all 26479
imp 26480 89
imp 26481 89
all 26482
imp 26483 89
imp 26484 89
* 5 11941
s 26486
+ 26487 1
= 26488 2450
imp 26489 89
all 26490
imp 26491 89
+ 2455 26486
= 142 26493
imp 26494 89
all 26495
imp 26496 89
imp 26497 89
imp 26492 26498
imp 26499 89
imp 322 26500
imp 1705 26501
all 26502
all 26503
imp 26504 2529
imp 26505 89
imp 26506 89
imp 387 26507
imp 26508 89
imp 26509 89
all 26510
imp 26511 89
imp 26512 89
all 26513
imp 26514 89
+ 17 4334
+ 51 4336
= 26516 26517
imp 26518 89
all 26519
imp 26520 89
imp 26521 89
all 26522
imp 26523 89
imp 25765 26524
imp 26524 25765
imp 26526 89
imp 26525 26527
imp 26528 89
imp 26515 26529
imp 16414 26530
imp 26485 26531
imp 11442 26532
all 26533
+ 16486 926
= 26535 2842
imp 26536 89
all 26537
imp 26538 89
imp 26539 89
all 26540
imp 26541 89
imp 26542 89
* 5 7600
s 26544
+ 26545 1
= 26546 2450
imp 26547 89
all 26548
imp 26549 89
+ 2455 26544
= 142 26551
imp 26552 89
all 26553
imp 26554 89
imp 26555 89
imp 26550 26556
imp 26557 89
imp 322 26558
imp 1705 26559
all 26560
all 26561
imp 26562 2529
imp 26563 89
imp 26564 89
imp 387 26565
imp 26566 89
imp 26567 89
all 26568
imp 26569 89
imp 26570 89
all 26571
imp 26572 89
+ 7593 1428
= 1427 26574
imp 26575 89
all 26576
imp 26577 89
imp 26578 89
all 26579
imp 26580 89
imp 26581 89
all 26582
imp 26583 89
imp 26584 2893
imp 2893 26584
imp 26586 89
imp 26585 26587
imp 26588 89
imp 26573 26589
imp 2861 26590
imp 26543 26591
imp 2430 26592
all 26593
all 26594
mp 2994 5698 5698
intro 26596
intro 26597
mp 2996 5698 26598
intro 26599
dne 26600
mp 2906 5698 5698
intro 26602
intro 26603
mp 2993 26601 26604
intro 26605
dne 26606
spec 2905 3282 26607
spec 26595 653 26608
spec 26534 127 26609
spec 26475 59 26610
mp 3008 26611 5698
= 26458 26419
imp 26613 89
all 26614
imp 26615 89
imp 26616 89
all 26617
imp 26618 89
imp 26619 24922
spec 2186 653 5698
spec 26620 3282 26621
mp 26416 26622 5698
mp 26335 5698 26623
intro 26624
mp 26417 26612 26625
mp 3035 26626 5698
mp 26379 26627 5698
mp 26405 5698 5698
intro 26629
intro 26630
mp 26407 26628 26631
intro 26632
dne 26633
+ 13959 3231
= 26635 26396
imp 26636 89
all 26637
imp 26638 89
imp 26639 89
all 26640
imp 26641 89
+ 13959 3233
= 26395 26643
imp 26644 89
all 26645
imp 26646 89
imp 26647 89
all 26648
imp 26649 89
+ 1060 3099
+ 14069 3102
= 26651 26652
imp 26653 89
all 26654
imp 26655 89
imp 26656 89
all 26657
imp 26658 89
+ 14069 3099
= 26660 18384
imp 26661 89
all 26662
imp 26663 89
imp 26664 89
all 26665
imp 26666 89
= 26651 18384
imp 26668 89
all 26669
imp 26670 89
imp 26671 89
all 26672
imp 26673 89
imp 26667 26674
imp 26659 26675
+ 3282 4334
= 26677 24946
imp 26678 89
all 26679
imp 26680 89
imp 26681 89
all 26682
imp 26683 89
+ 127 4334
+ 17 4336
= 26685 26686
imp 26687 89
all 26688
imp 26689 89
imp 26690 89
all 26691
imp 26692 89
= 26677 26686
imp 26694 89
all 26695
imp 26696 89
imp 26697 89
all 26698
imp 26699 89
imp 26693 26700
imp 26684 26701
all 26702
+ 142 10989
+ 127 10991
= 26704 26705
imp 26706 89
all 26707
imp 26708 89
imp 26709 89
all 26710
imp 26711 89
+ 127 10989
+ 17 10991
= 26713 26714
imp 26715 89
all 26716
imp 26717 89
imp 26718 89
all 26719
imp 26720 89
= 26704 26714
imp 26722 89
all 26723
imp 26724 89
imp 26725 89
all 26726
imp 26727 89
imp 26721 26728
imp 26712 26729
all 26730
all 26731
spec 2015 653 5698
spec 26732 59 26733
spec 26703 495 26734
spec 26676 51 26735
= 20582 20039
imp 26737 89
all 26738
imp 26739 89
imp 26740 89
all 26741
imp 26742 89
= 18355 20039
imp 26744 89
all 26745
imp 26746 89
imp 26747 89
all 26748
imp 26749 89
+ 255 3102
= 18374 26751
imp 26752 89
all 26753
imp 26754 89
imp 26755 89
all 26756
imp 26757 89
+ 14005 3102
= 26651 26759
imp 26760 89
all 26761
imp 26762 89
imp 26763 89
all 26764
imp 26765 89
imp 18391 26766
imp 26758 26767
+ 255 4334
= 26769 4337
imp 26770 89
all 26771
imp 26772 89
imp 26773 89
all 26774
imp 26775 89
+ 2067 4334
+ 14115 4336
= 26777 26778
imp 26779 89
all 26780
imp 26781 89
imp 26782 89
all 26783
imp 26784 89
imp 26693 26785
imp 26776 26786
all 26787
+ 653 10989
+ 142 10991
= 26789 26790
imp 26791 89
all 26792
imp 26793 89
imp 26794 89
all 26795
imp 26796 89
+ 16231 10989
+ 161 10991
= 26798 26799
imp 26800 89
all 26801
imp 26802 89
imp 26803 89
all 26804
imp 26805 89
imp 26721 26806
imp 26797 26807
all 26808
all 26809
+ 255 11093
+ 142 11095
= 26811 26812
imp 26813 89
all 26814
imp 26815 89
imp 26816 89
all 26817
imp 26818 89
+ 127 11093
+ 17 11095
= 26820 26821
imp 26822 89
all 26823
imp 26824 89
imp 26825 89
all 26826
imp 26827 89
+ 2067 11093
+ 161 11095
= 26829 26830
imp 26831 89
all 26832
imp 26833 89
imp 26834 89
all 26835
imp 26836 89
imp 26828 26837
imp 26819 26838
all 26839
all 26840
all 26841
spec 2082 653 5698
spec 26842 5 26843
spec 26810 17 26844
spec 26788 1 26845
spec 26768 17 26846
= 18355 26396
imp 26848 89
all 26849
imp 26850 89
imp 26851 89
all 26852
imp 26853 89
imp 3124 26854
imp 26854 3124
imp 26856 89
imp 26855 26857
= 18417 26409
imp 26859 89
all 26860
imp 26861 89
imp 26862 89
all 26863
imp 26864 89
imp 26865 89
+ 412 3099
= 26867 26419
imp 26868 89
all 26869
imp 26870 89
imp 26871 89
all 26872
imp 26873 89
imp 26874 89
imp 25603 25619
imp 26876 89
imp 26877 89
imp 387 26878
imp 26879 89
imp 26880 89
all 26881
imp 26882 89
imp 26883 89
all 26884
imp 26885 89
imp 25652 26466
imp 26466 25652
imp 26888 89
imp 26887 26889
imp 26890 89
imp 26886 26891
imp 25579 26892
imp 26875 26893
imp 11431 26894
+ 477 4334
= 26896 26477
imp 26897 89
all 26898
imp 26899 89
imp 26900 89
all 26901
imp 26902 89
imp 26903 89
imp 1705 25724
all 26905
all 26906
imp 26907 2529
imp 26908 89
imp 26909 89
imp 387 26910
imp 26911 89
imp 26912 89
all 26913
imp 26914 89
imp 26915 89
all 26916
imp 26917 89
imp 25776 26524
imp 26524 25776
imp 26920 89
imp 26919 26921
imp 26922 89
imp 26918 26923
imp 16414 26924
imp 26904 26925
imp 11442 26926
all 26927
+ 487 926
= 26929 2842
imp 26930 89
all 26931
imp 26932 89
imp 26933 89
all 26934
imp 26935 89
imp 26936 89
imp 1705 25852
all 26938
all 26939
imp 26940 2529
imp 26941 89
imp 26942 89
imp 387 26943
imp 26944 89
imp 26945 89
all 26946
imp 26947 89
imp 26948 89
all 26949
imp 26950 89
+ 593 1428
= 1427 26952
imp 26953 89
all 26954
imp 26955 89
imp 26956 89
all 26957
imp 26958 89
imp 26959 89
all 26960
imp 26961 89
imp 26962 2893
imp 2893 26962
imp 26964 89
imp 26963 26965
imp 26966 89
imp 26951 26967
imp 2861 26968
imp 26937 26969
imp 2430 26970
all 26971
all 26972
spec 2905 255 26607
spec 26973 653 26974
spec 26928 127 26975
spec 26895 5 26976
mp 3008 26977 5698
spec 26620 255 26621
mp 26865 26979 5698
mp 3015 5698 26980
intro 26981
mp 26866 26978 26982
mp 3035 26983 5698
mp 3071 26984 5698
mp 26856 5698 5698
intro 26986
intro 26987
mp 26858 26985 26988
intro 26989
dne 26990
imp 26750 89
= 2928 653
imp 20013 26993
+ 405 1
= 26995 51
imp 26996 89
all 26997
imp 26998 89
imp 26999 1084
imp 27000 89
imp 26994 27001
imp 27002 89
= 866 412
imp 27004 89
all 27005
imp 27006 89
= 14883 405
imp 27007 27008
+ 412 1
= 27010 51
imp 27011 89
all 27012
imp 27013 89
imp 27014 2271
imp 27015 89
imp 27009 27016
imp 27017 89
= 26458 26751
imp 27019 89
all 27020
imp 27021 89
imp 27022 89
all 27023
imp 27024 89
imp 27025 89
imp 27026 26466
imp 26886 27027
imp 25579 27028
imp 27018 27029
imp 26875 27030
imp 11431 27031
= 866 477
imp 27033 89
all 27034
imp 27035 89
= 14885 412
imp 27036 27037
+ 477 1
= 27039 51
imp 27040 89
all 27041
imp 27042 89
imp 27043 3543
imp 27044 89
imp 27038 27045
imp 27046 89
= 26516 4337
imp 27048 89
all 27049
imp 27050 89
imp 27051 89
all 27052
imp 27053 89
imp 27054 89
imp 27055 26524
imp 26918 27056
imp 16414 27057
imp 27047 27058
imp 26904 27059
imp 11442 27060
all 27061
+ 487 10989
+ 0 10991
= 27063 27064
imp 27065 89
all 27066
imp 27067 89
imp 27068 89
all 27069
imp 27070 89
imp 27071 89
= 866 487
imp 27073 89
all 27074
imp 27075 89
= 2928 477
imp 27076 27077
+ 487 1
= 27079 51
imp 27080 89
all 27081
imp 27082 89
imp 27083 1084
imp 27084 89
imp 27078 27085
imp 27086 89
+ 17 10989
= 27088 26790
imp 27089 89
all 27090
imp 27091 89
imp 27092 89
all 27093
imp 27094 89
imp 27095 89
+ 51 10991
= 27088 27097
imp 27098 89
all 27099
imp 27100 89
imp 27101 89
all 27102
imp 27103 89
imp 27096 27104
imp 26951 27105
imp 4368 27106
imp 27087 27107
imp 27072 27108
imp 11596 27109
all 27110
all 27111
+ 593 1426
= 27113 2919
imp 27114 89
all 27115
imp 27116 89
imp 27117 89
all 27118
imp 27119 89
imp 27120 89
imp 1705 25987
all 27122
all 27123
imp 27124 2529
imp 27125 89
imp 27126 89
imp 387 27127
imp 27128 89
imp 27129 89
all 27130
imp 27131 89
imp 27132 89
all 27133
imp 27134 89
imp 27135 2981
imp 2949 27136
imp 2938 27137
imp 27121 27138
imp 2917 27139
all 27140
all 27141
all 27142
mp 2991 5698 5698
intro 27144
intro 27145
mp 2993 26601 27146
intro 27147
dne 27148
spec 2990 255 27149
spec 27143 653 27150
spec 27112 17 27151
spec 27062 127 27152
spec 27032 5 27153
mp 3008 27154 5698
mp 26866 27155 26982
= 14883 1
subst 3002 653 183 5698 16536
= 1 276
= 276 1
= 128 18556
spec 15 17 5698
spec 27161 51 27162
= 1 14912
= 14912 1
= 14921 208
refl 15784
law 27167
subst 27166 15783 17 20791 27168
addS 17 0
law 27170
subst 27165 15784 183 27169 27171
refl 15780
law 27173
subst 27164 15780 183 27172 27174
subst 27160 15780 2928 27163 27175
refl 183
law 27177
subst 27159 183 2928 27176 27178
subst 27157 183 653 27158 27179
intro 27180
mp 26994 5698 27181
= 27010 5
imp 27183 89
all 27184
imp 27185 89
imp 27186 833
imp 11424 27187
spec 13507 653 13508
spec 27188 51 27189
spec 2439 653 5698
mp 3008 27191 5698
mp 3001 27190 27192
mp 26999 27193 5698
mp 13503 13504 27194
intro 27195
dne 27196
intro 27197
mp 27000 27182 27198
intro 27199
mp 27003 27156 27200
mp 3035 27201 5698
mp 3071 27202 5698
mp 26992 27203 5698
mp 26854 26991 27204
mp 3124 5698 27205
intro 27206
dne 27207
mp 26750 26847 27208
= 20582 26396
imp 27210 89
all 27211
imp 27212 89
imp 27213 89
all 27214
imp 27215 89
imp 3135 27216
imp 27216 3135
imp 27218 89
imp 27217 27219
+ 653 3231
= 27221 26409
imp 27222 89
all 27223
imp 27224 89
imp 27225 89
all 27226
imp 27227 89
imp 27228 89
+ 405 3099
= 27230 26419
imp 27231 89
all 27232
imp 27233 89
imp 27234 89
all 27235
imp 27236 89
imp 27237 89
imp 25663 26466
imp 26466 25663
imp 27240 89
imp 27239 27241
imp 27242 89
imp 25630 27243
imp 25579 27244
imp 27238 27245
imp 11431 27246
+ 412 4334
= 27248 26477
imp 27249 89
all 27250
imp 27251 89
imp 27252 89
all 27253
imp 27254 89
imp 27255 89
imp 1705 25600
all 27257
all 27258
imp 27259 2529
imp 27260 89
imp 27261 89
imp 387 27262
imp 27263 89
imp 27264 89
all 27265
imp 27266 89
imp 27267 89
all 27268
imp 27269 89
imp 25787 26524
imp 26524 25787
imp 27272 89
imp 27271 27273
imp 27274 89
imp 27270 27275
imp 16414 27276
imp 27256 27277
imp 11442 27278
all 27279
+ 477 926
= 27281 2842
imp 27282 89
all 27283
imp 27284 89
imp 27285 89
all 27286
imp 27287 89
imp 27288 89
+ 487 1428
= 1427 27290
imp 27291 89
all 27292
imp 27293 89
imp 27294 89
all 27295
imp 27296 89
imp 27297 89
all 27298
imp 27299 89
imp 27300 2893
imp 2893 27300
imp 27302 89
imp 27301 27303
imp 27304 89
imp 26918 27305
imp 2861 27306
imp 27289 27307
imp 2430 27308
all 27309
all 27310
spec 2905 142 26607
spec 27311 653 27312
spec 27280 127 27313
spec 27247 1 27314
mp 3008 27315 5698
spec 26620 142 26621
mp 27228 27317 5698
mp 3020 5698 27318
intro 27319
mp 27229 27316 27320
mp 3035 27321 5698
mp 3098 27322 5698
mp 27218 5698 5698
intro 27324
intro 27325
mp 27220 27323 27326
intro 27327
dne 27328
imp 26743 89
imp 25630 27027
imp 25579 27331
imp 27018 27332
imp 27238 27333
imp 11431 27334
imp 27270 27056
imp 16414 27336
imp 27047 27337
imp 27256 27338
imp 11442 27339
all 27340
+ 477 10989
= 27342 27064
imp 27343 89
all 27344
imp 27345 89
imp 27346 89
all 27347
imp 27348 89
imp 27349 89
imp 26918 27105
imp 4368 27351
imp 27087 27352
imp 27350 27353
imp 11596 27354
all 27355
all 27356
+ 487 1426
= 27358 2919
imp 27359 89
all 27360
imp 27361 89
imp 27362 89
all 27363
imp 27364 89
imp 27365 89
imp 26951 2981
imp 2949 27367
imp 2938 27368
imp 27366 27369
imp 2917 27370
all 27371
all 27372
all 27373
spec 2990 142 27149
spec 27374 653 27375
spec 27357 17 27376
spec 27341 127 27377
spec 27335 1 27378
mp 3008 27379 5698
mp 27229 27380 27320
mp 27003 27381 27200
mp 3035 27382 5698
mp 3098 27383 5698
mp 27330 27384 5698
mp 27216 27329 27385
mp 3135 5698 27386
intro 27387
dne 27388
mp 26743 27209 27389
mp 26650 26736 27390
= 405 208
= 3100 26459
imp 27393 89
all 27394
imp 27395 89
imp 27396 89
all 27397
imp 27398 89
imp 870 27399
imp 27392 27400
spec 2773 653 5698
spec 27401 17 27402
mp 3036 27403 5698
spec 2775 653 5698
mp 3008 27405 5698
= 405 1
= 208 51
subst 27408 0 17 13876 13900
subst 27407 183 51 27409 5698
mp 11003 27406 27410
intro 27411
mp 1084 27412 20405
intro 27413
mp 20402 20404 27414
mp 1089 27404 27415
mp 26642 27391 27416
mp 26403 26634 27417
intro 27418
mp 3142 26394 27419
intro 27420
mp 3145 5698 27421
intro 27422
+ 142 3231
= 27424 26396
imp 27425 89
all 27426
imp 27427 89
imp 27428 89
all 27429
imp 27430 89
= 208 371
subst 2099 17 51 5698 6205
subst 27432 51 17 27433 12860
subst 27407 183 371 27434 5698
mp 3009 5698 27435
intro 27436
= 388 405
imp 27438 89
all 27439
imp 27440 89
+ 255 3099
= 27442 18384
imp 27443 89
all 27444
imp 27445 89
imp 27446 89
all 27447
imp 27448 89
= 254 412
imp 27450 89
all 27451
imp 27452 89
imp 4230 17673
imp 27453 27454
imp 27449 27455
imp 4509 119
imp 25584 27457
imp 26693 27458
all 27459
spec 2839 653 5698
spec 27460 17 27461
spec 27456 51 27462
mp 27431 27463 5698
= 183 653
imp 27160 13653
spec 125 183 5698
spec 27466 653 27467
mp 27465 27468 27158
mp 27441 27464 27469
mp 3001 27470 27192
mp 1182 27437 27471
intro 27472
+ 1094 3233
= 27424 27474
imp 27475 89
all 27476
imp 27477 89
imp 27478 89
all 27479
imp 27480 89
+ 1060 3102
= 27442 27482
imp 27483 89
all 27484
imp 27485 89
imp 27486 89
all 27487
imp 27488 89
imp 26674 27449
imp 27489 27490
+ 653 4334
= 27492 24946
imp 27493 89
all 27494
imp 27495 89
imp 27496 89
all 27497
imp 27498 89
= 27492 26686
imp 27500 89
all 27501
imp 27502 89
imp 27503 89
all 27504
imp 27505 89
imp 26693 27506
imp 27499 27507
all 27508
spec 26732 17 26733
spec 27509 59 27510
spec 27491 51 27511
= 26395 20039
imp 27513 89
all 27514
imp 27515 89
imp 27516 89
all 27517
imp 27518 89
= 26458 27482
imp 27520 89
all 27521
imp 27522 89
imp 27523 89
all 27524
imp 27525 89
imp 26674 27526
= 26516 24946
imp 27528 89
all 27529
imp 27530 89
imp 27531 89
all 27532
imp 27533 89
imp 26693 27534
all 27535
spec 2208 653 5698
spec 27536 59 27537
spec 27527 17 27538
spec 53 17 5698
+ 18890 3102
= 26458 27541
imp 27542 89
all 27543
imp 27544 89
imp 27545 89
all 27546
imp 27547 89
spec 26768 51 26846
mp 26750 27549 27208
mp 27217 5698 5698
intro 27551
intro 27552
mp 27220 27323 27553
intro 27554
dne 27555
mp 3135 27556 5698
mp 27216 27550 27557
subst 27548 59 59 13854 27558
subst 26674 6311 17 27540 27559
mp 27519 27539 27560
mp 27481 27512 27561
mp 26404 5698 5698
intro 27563
intro 27564
mp 26407 26628 27565
intro 27566
dne 27567
mp 3113 27568 5698
mp 26403 27562 27569
mp 27431 27473 27570
intro 27571
mp 3113 27572 5698
intro 27573
dne 27574
intro 27575
mp 3141 5698 27576
mp 3137 5698 5698
intro 27578
intro 27579
mp 3139 5698 27580
intro 27581
dne 27582
mp 3135 27583 5698
mp 3124 5698 27584
intro 27585
mp 3140 27586 5698
intro 27587
dne 27588
intro 27589
mp 3142 27577 27590
intro 27591
mp 3145 5698 27592
intro 27593
mp 26381 27423 27594
intro 27595
dne 27596
mp 3145 5698 27597
intro 27598
spec 56 17 5698
* 51 255
+ 27601 3102
= 26458 27602
imp 27603 89
all 27604
imp 27605 89
imp 27606 89
all 27607
imp 27608 89
= 18374 26459
imp 27610 89
all 27611
imp 27612 89
imp 27613 89
all 27614
imp 27615 89
+ 14538 3102
= 26651 27617
imp 27618 89
all 27619
imp 27620 89
imp 27621 89
all 27622
imp 27623 89
imp 18391 27624
imp 27616 27625
= 26769 26517
imp 27627 89
all 27628
imp 27629 89
imp 27630 89
all 27631
imp 27632 89
+ 14538 4336
= 26777 27634
imp 27635 89
all 27636
imp 27637 89
imp 27638 89
all 27639
imp 27640 89
imp 26693 27641
imp 27633 27642
all 27643
spec 26810 51 26844
spec 27644 1 27645
spec 27626 17 27646
mp 26855 5698 5698
intro 27648
intro 27649
mp 26858 26985 27650
intro 27651
dne 27652
mp 3124 27653 5698
mp 26854 27647 27654
mp 26743 27655 27389
subst 27609 59 59 13854 27656
subst 26674 14538 17 27600 27657
mp 27519 27539 27658
mp 27481 27512 27659
mp 26403 27660 27569
mp 27431 27473 27661
intro 27662
mp 3113 27663 5698
intro 27664
dne 27665
intro 27666
mp 3141 5698 27667
mp 3136 5698 5698
intro 27669
intro 27670
mp 3139 5698 27671
intro 27672
dne 27673
mp 3124 27674 5698
mp 3135 5698 27675
intro 27676
mp 3140 27677 5698
intro 27678
dne 27679
intro 27680
mp 3142 27668 27681
intro 27682
mp 3145 5698 27683
intro 27684
mp 3136 5698 17562
mp 3137 27686 17562
intro 27687
intro 27688
mp 3141 5698 27689
+ 3987 3102
= 26458 27691
imp 27692 89
all 27693
imp 27694 89
imp 27695 89
all 27696
imp 27697 89
spec 27626 51 27646
mp 26854 27699 27654
mp 27216 27700 27557
subst 27698 59 59 13854 27701
subst 26674 3987 51 6424 27702
mp 26403 26634 27703
intro 27704
mp 3142 27690 27705
intro 27706
mp 3145 5698 27707
intro 27708
mp 26381 27685 27709
intro 27710
dne 27711
mp 3145 5698 27712
intro 27713
mp 26380 27599 27714
intro 27715
dne 27716
intro 27717
= 14667 4213
imp 27719 89
all 27720
imp 27721 89
+ 4218 2067
= 17 27723
imp 27724 89
all 27725
imp 27726 89
imp 27727 89
imp 27722 27728
imp 27729 89
imp 27730 89
imp 26446 27731
imp 27732 89
imp 27733 89
imp 387 27734
imp 27735 89
imp 27736 89
all 27737
imp 27738 89
imp 27739 89
all 27740
imp 27741 89
imp 25630 27742
imp 25615 27743
imp 25708 26501
all 27745
all 27746
= 1865 4492
imp 27748 89
all 27749
imp 27750 89
+ 4497 1060
= 17 27752
imp 27753 89
all 27754
imp 27755 89
imp 27756 89
imp 27751 27757
imp 27758 89
imp 27759 89
imp 27747 27760
imp 27761 89
imp 27762 89
imp 387 27763
imp 27764 89
imp 27765 89
all 27766
imp 27767 89
imp 27768 89
all 27769
imp 27770 89
imp 25754 27771
imp 25739 27772
all 27773
imp 2633 25852
all 27775
all 27776
imp 27777 2708
imp 27778 89
imp 27779 89
imp 387 27780
imp 27781 89
imp 27782 89
all 27783
imp 27784 89
imp 27785 89
all 27786
imp 27787 89
imp 2633 25724
all 27789
all 27790
imp 27791 2665
imp 27792 89
imp 27793 89
imp 387 27794
imp 27795 89
imp 27796 89
all 27797
imp 27798 89
imp 27799 89
all 27800
imp 27801 89
imp 2633 26559
all 27803
all 27804
imp 27805 2752
imp 27806 89
imp 27807 89
imp 387 27808
imp 27809 89
imp 27810 89
all 27811
imp 27812 89
imp 27813 89
all 27814
imp 27815 89
imp 27802 27816
imp 27788 27817
all 27818
all 27819
imp 2633 25987
all 27821
all 27822
imp 27823 2708
imp 27824 89
imp 27825 89
imp 387 27826
imp 27827 89
imp 27828 89
all 27829
imp 27830 89
imp 27831 89
all 27832
imp 27833 89
* 1778 412
* 5 27835
s 27836
+ 27837 1
= 27838 2450
imp 27839 89
all 27840
imp 27841 89
+ 2455 27836
= 142 27843
imp 27844 89
all 27845
imp 27846 89
imp 27847 89
imp 27842 27848
imp 27849 89
imp 322 27850
imp 2633 27851
all 27852
all 27853
imp 27854 2752
imp 27855 89
imp 27856 89
imp 387 27857
imp 27858 89
imp 27859 89
all 27860
imp 27861 89
imp 27862 89
all 27863
imp 27864 89
imp 2676 27865
imp 27834 27866
all 27867
all 27868
all 27869
spec 2769 255 5698
spec 27870 142 27871
spec 27820 127 27872
spec 27774 5 27873
spec 27744 1 27874
mp 3071 27875 5698
mp 3098 27876 5698
mp 26379 27718 27877
intro 27878
= 3233 9741
imp 27880 89
all 27881
imp 27882 89
imp 27883 89
imp 24923 27884
imp 25563 27885
imp 11431 27886
= 3102 17
imp 27888 89
all 27889
imp 27890 89
imp 27891 89
= 3102 5
imp 27893 89
all 27894
imp 27895 89
imp 27896 89
= 3102 69
imp 27898 89
all 27899
imp 27900 89
imp 27901 89
imp 27897 27902
imp 27892 27903
imp 11442 27904
all 27905
spec 2437 653 5698
spec 27906 255 27907
spec 27887 142 27908
mp 3008 27909 5698
mp 3016 27910 5698
mp 3021 27911 5698
mp 26336 27879 27912
intro 27913
intro 27914
intro 27915
intro 27916
intro 27917
intro 27918
intro 27919
intro 27920
intro 27921
gen 27922
gen 27923
gen 27924
gen 27925
gen 27926
gen 27927
gen 27928
mp 3161 26331 27929
intro 27930
imp 1481 1072
imp 136 27932
spec 229 5 5698
spec 27933 1 27934
+ 5 142
= 388 27936
imp 27937 89
all 27938
imp 27939 89
imp 27940 136
imp 2010 27941
+ 5 255
= 184 27943
imp 27944 89
all 27945
imp 27946 89
imp 27947 123
imp 2066 27948
all 27949
spec 2833 17 5698
spec 27950 5 27951
spec 27942 1 27952
mp 2196 27953 5698
= 128 2825
imp 27955 89
all 27956
imp 27957 89
imp 1680 13560
imp 14277 27959
spec 13784 17 13785
spec 27960 42 27961
mp 858 27962 5698
spec 27956 1 5698
spec 27161 1 27162
mp 15777 27964 27965
intro 27966
mp 27958 27963 27967
mp 2829 27954 27968
mp 123 27935 27969
= 7 2779
imp 27971 89
all 27972
imp 27973 89
= 184 27936
imp 27975 89
all 27976
imp 27977 89
imp 27978 123
imp 2003 27979
spec 27950 1 27951
spec 27980 5 27981
imp 2010 2971
= 20558 19700
imp 27984 89
all 27985
imp 27986 89
imp 27987 89
all 27988
imp 27989 89
imp 2066 27990
all 27991
spec 2208 17 5698
spec 27992 5 27993
spec 27983 1 27994
mp 2196 27995 5698
mp 2205 27982 27996
= 128 2779
imp 27998 89
all 27999
imp 28000 89
imp 1680 201
imp 957 28002
+ 5 17
spec 14553 17 14555
spec 28003 28004 28005
mp 1129 28006 5698
= 18 28004
spec 27999 5 5698
spec 27161 5 27162
mp 28008 28009 28010
intro 28011
mp 28001 28007 28012
mp 27974 27997 28013
mp 219 27970 28014
intro 28015
intro 28016
intro 28017
gen 28018
gen 28019
gen 28020
mp 2840 27931 28021
intro 28022
+ 2825 1
= 28024 17
imp 28025 89
all 28026
imp 28027 89
= 388 2777
imp 28029 89
all 28030
imp 28031 89
+ 2777 1
= 28033 5
imp 28034 89
all 28035
imp 28036 89
imp 28037 13560
imp 28032 28038
spec 13784 42 13785
spec 28039 5 28040
mp 2829 28041 5698
imp 201 28037
imp 2003 28043
+ 18481 1
= 28045 5
imp 28046 89
all 28047
imp 28048 89
imp 201 28049
imp 2066 28050
all 28051
spec 2823 17 5698
spec 28052 1 28053
spec 28044 5 28054
mp 2205 28055 27996
mp 215 14463 5698
mp 249 28056 28057
mp 28028 28042 28058
mp 14467 14468 28059
intro 28060
dne 28061
intro 28062
intro 28063
gen 28064
gen 28065
gen 28066
mp 2834 28023 28067
intro 28068
= 128 276
imp 28070 89
all 28071
imp 28072 89
imp 13560 136
imp 28073 28074
= 143 17
imp 28076 89
all 28077
imp 28078 89
imp 123 1680
imp 28079 28080
all 28081
spec 140 5 5698
spec 28082 6 28083
spec 28075 1 28084
mp 15169 28085 15183
mp 201 28086 5698
= 18190 17
imp 28088 89
all 28089
imp 28090 89
= 174 17
imp 28092 89
all 28093
imp 28094 89
= 18190 150
imp 28096 89
all 28097
imp 28098 89
+ 142 255
+ 28100 1
= 28101 148
imp 28102 89
all 28103
imp 28104 89
= 149 5
imp 28106 89
all 28107
imp 28108 89
= 28101 5
imp 28110 89
all 28111
imp 28112 89
imp 28109 28113
imp 28105 28114
+ 255 653
+ 28116 1
= 28117 17
imp 28118 89
all 28119
imp 28120 89
= 28117 5
imp 28122 89
all 28123
imp 28124 89
imp 123 28125
imp 28121 28126
all 28127
spec 140 2779 5698
spec 28128 25 28129
spec 28115 5 28130
= 14000 5
imp 28132 89
all 28133
imp 28134 89
= 28101 18193
imp 28136 89
all 28137
imp 28138 89
imp 28135 28139
imp 14092 28140
+ 17877 1
= 28142 1600
imp 28143 89
all 28144
imp 28145 89
imp 123 28146
imp 14102 28147
all 28148
+ 17039 1
= 28150 150
imp 28151 89
all 28152
imp 28153 89
imp 123 28154
imp 14114 28155
all 28156
all 28157
spec 159 17 5698
spec 28158 17 28159
spec 28149 127 28160
spec 28141 1 28161
mp 14088 28162 14129
= 1428 5
imp 28164 89
all 28165
imp 28166 89
imp 207 28135
imp 28167 28168
spec 884 127 5698
spec 28169 1 28170
+ 148 1428
= 1986 28172
imp 28173 89
all 28174
imp 28175 89
imp 28176 89
all 28177
imp 28178 89
imp 28179 20073
imp 20073 28179
imp 28181 89
imp 28180 28182
+ 17877 2049
= 2048 28184
imp 28185 89
all 28186
imp 28187 89
imp 28188 89
all 28189
imp 28190 89
imp 28191 28167
imp 28167 28191
imp 28193 89
imp 28192 28194
imp 28195 89
+ 2798 3011
= 20566 28197
imp 28198 89
all 28199
imp 28200 89
imp 28201 89
all 28202
imp 28203 89
= 2049 5
imp 28205 89
all 28206
imp 28207 89
imp 28204 28208
imp 28208 28204
imp 28210 89
imp 28209 28211
imp 28212 89
all 28213
spec 2813 127 5698
spec 28214 17 28215
spec 28196 1 28216
mp 28180 5698 5698
intro 28218
intro 28219
mp 28183 28217 28220
intro 28221
dne 28222
= 1 150
refl 25
law 28225
subst 28224 25 5 5698 28226
subst 20470 5 25 28227 5698
mp 28179 28223 28228
mp 20073 28171 28229
mp 207 28230 5698
mp 1680 28163 28231
mp 28099 28131 28232
= 150 1
imp 28234 28109
spec 125 25 5698
spec 28235 5 28236
mp 120 28237 5698
mp 28095 28233 28238
intro 28239
imp 17673 89
imp 13653 28241
spec 204 17 5698
spec 28242 5 28243
mp 13694 28244 5698
= 14920 1
= 14920 128
subst 839 1 0 5698 6333
refl 15783
law 28249
subst 28247 0 1 28248 28250
subst 28246 25 5 5698 28251
= 1 14920
subst 28253 15783 17 20791 28250
subst 17673 15783 5 28252 28254
mp 37 28245 28255
intro 28256
mp 207 28240 28257
mp 28091 5698 28258
intro 28259
gen 28260
mp 122 28087 28261
intro 28262
dne 28263
intro 28264
intro 28265
gen 28266
gen 28267
gen 28268
mp 2824 28069 28269
intro 28270
imp 20080 20073
spec 2186 17 5698
spec 28272 1 28273
+ 2798 926
+ 14920 928
= 28275 28276
imp 28277 89
all 28278
imp 28279 89
imp 28280 89
all 28281
imp 28282 89
+ 2779 1426
+ 15783 1428
= 28284 28285
imp 28286 89
all 28287
imp 28288 89
imp 28289 89
all 28290
imp 28291 89
= 1995 2919
imp 28293 89
all 28294
imp 28295 89
imp 28296 89
all 28297
imp 28298 89
imp 28292 28299
+ 2777 2047
+ 2779 2049
= 28301 28302
imp 28303 89
all 28304
imp 28305 89
imp 28306 89
all 28307
imp 28308 89
imp 28309 19707
all 28310
imp 18471 18462
all 28312
all 28313
spec 2791 17 5698
spec 28314 1 28315
spec 28311 0 28316
spec 28300 5 28317
+ 17917 1426
= 28319 1996
imp 28320 89
all 28321
imp 28322 89
imp 28323 89
all 28324
imp 28325 89
= 1 15783
refl 14571
law 28328
subst 28327 14571 5 15787 28329
refl 8
law 28331
spec 27983 8 27994
mp 2806 28333 5698
subst 2971 8 8 28332 28334
subst 28326 5 14571 28330 28335
mp 28283 28318 28336
mp 19818 28274 28337
intro 28338
mp 2807 5698 28339
= 28275 2198
imp 28341 89
all 28342
imp 28343 89
imp 28344 89
all 28345
imp 28346 89
+ 17917 1428
= 2964 28348
imp 28349 89
all 28350
imp 28351 89
imp 28352 89
all 28353
imp 28354 89
imp 28326 28355
spec 27992 8 27993
spec 28356 5 28357
+ 14922 1428
= 2964 28359
imp 28360 89
all 28361
imp 28362 89
imp 28363 89
all 28364
imp 28365 89
imp 28299 28292
imp 19707 28309
all 28368
all 18472
all 28370
spec 2796 17 5698
spec 28371 1 28372
spec 28369 0 28373
spec 28367 5 28374
spec 20081 1 20082
mp 2165 28376 5698
mp 19818 28375 28377
subst 28366 8 8 28332 28378
subst 28326 14571 5 15787 28379
mp 28347 28358 28380
intro 28381
mp 2808 28340 28382
intro 28383
gen 28384
gen 28385
gen 28386
mp 2814 28271 28387
intro 28388
+ 16716 2047
+ 18180 2049
= 28390 28391
imp 28392 89
all 28393
imp 28394 89
imp 28395 89
all 28396
imp 28397 89
+ 16718 9741
+ 28100 3011
= 28399 28400
imp 28401 89
all 28402
imp 28403 89
imp 28404 89
all 28405
imp 28406 89
= 18250 28391
imp 28408 89
all 28409
imp 28410 89
spec 28405 5 5698
spec 28409 1 5698
= 18250 1
= 1 18202
= 18202 1
subst 28416 18179 18147 18201 18206
subst 28415 2780 18147 28417 18205
subst 18150 18147 2780 28418 18177
subst 18265 1986 1987 5698 18273
subst 18142 18124 2780 28419 28420
= 1 18141
subst 28422 18123 18217 18275 18273
subst 28414 18219 18217 18249 18255
subst 28414 18217 18123 28423 28424
subst 28414 18123 2780 28421 28425
mp 2781 28413 28426
intro 28427
mp 28411 28412 28428
intro 28429
mp 28407 5698 28430
intro 28431
gen 28432
mp 1990 5698 28433
intro 28434
dne 28435
mp 28398 5698 28436
intro 28437
gen 28438
mp 1993 5698 28439
intro 28440
dne 28441
intro 28442
gen 28443
gen 28444
gen 28445
gen 28446
mp 2797 28389 28447
intro 28448
subst 28416 18147 18124 18178 28417
subst 28414 2780 18124 28450 5698
= 1 18250
subst 28452 2778 18217 28424 18254
subst 18142 18217 2778 28453 18275
subst 18142 2778 18124 28451 28454
mp 18125 18140 28455
mp 1988 18122 28456
intro 28457
mp 18120 18121 28458
intro 28459
mp 18115 5698 28460
intro 28461
gen 28462
mp 2783 5698 28463
intro 28464
dne 28465
mp 2057 5698 28466
intro 28467
gen 28468
mp 2786 5698 28469
intro 28470
dne 28471
intro 28472
gen 28473
gen 28474
gen 28475
gen 28476
mp 2792 28449 28477
intro 28478
spec 13348 1 13349
mp 833 28480 13764
mp 13346 28481 13892
intro 28482
intro 28483
gen 28484
mp 2776 28479 28485
intro 28486
spec 1054 1 5698
mp 870 28488 5698
+ 13910 926
= 28490 929
imp 28491 89
all 28492
imp 28493 89
imp 28494 89
all 28495
imp 28496 89
+ 495 25153
= 28498 996
imp 28499 89
all 28500
imp 28501 89
spec 28495 0 5698
+ 1496 20158
= 28504 12805
spec 28500 1 5698
+ 495 6364
+ 51 64
= 28507 28508
subst 2099 17 6 5698 6205
* 208 0
+ 13642 28511
* 208 5
+ 51 28513
= 28512 28514
subst 913 5 208 5698 6309
* 15111 0
+ 4001 28517
= 28518 1
s 208
* 28520 1
+ 51 28521
* 15111 5
+ 51 28523
= 1 28524
= 28524 866
= 28523 1
* 6369 1
+ 51 6371
* 28529 5
= 28530 1
* 866 1
+ 55 28532
* 6371 5
+ 373 28534
= 28535 1
+ 1 28532
+ 5 28534
= 28538 8
= 28534 1
+ 55 13642
+ 373 1496
= 28542 15238
refl 28541
law 28544
subst 28543 55 1 14586 28545
spec 13457 1 15277
subst 28540 28541 15215 28546 28547
refl 28537
law 28549
subst 28539 28532 15215 28548 28550
+ 1 28534
= 28535 28552
refl 28533
law 28554
subst 28553 55 1 14586 28555
subst 28536 28537 15216 28551 28556
* 28529 1
+ 55 13455
= 28558 28559
spec 13458 866 13459
spec 28560 1 28561
subst 28531 28533 15216 28557 28562
= 28523 64
= 15111 1
+ 866 51
+ 6371 51
= 28567 1
+ 51 13490
+ 51 14567
= 28570 866
refl 28569
law 28572
subst 28571 13490 866 14566 28573
spec 6374 51 15223
subst 28568 28569 6369 28574 28575
s 866
= 1 28567
+ 866 0
s 28579
+ 6371 0
s 28581
= 28582 208
add0 866
law 28584
refl 28580
law 28586
subst 28583 28579 866 28585 28587
addS 866 0
law 28589
subst 28568 28580 28577 28588 28590
refl 28566
law 28592
subst 28578 28566 28577 28591 28593
= 15111 208
refl 28520
law 28596
subst 28595 208 866 14593 28597
subst 28565 28577 28566 28594 28598
subst 28565 28566 6369 28576 28599
refl 28521
law 28601
subst 28564 28520 6369 28600 28602
subst 28527 28528 15216 28563 28603
refl 28522
law 28605
subst 28526 28521 15216 28604 28606
subst 28525 28522 15217 28607 28606
+ 15217 0
add0 15217
law 28610
* 28520 0
+ 15217 28612
+ 5 1496
+ 5 28614
+ 51 28615
+ 28616 28517
+ 28616 1
= 28617 28618
= 28517 1
* 6369 0
mul0 6369
law 28622
= 28517 6364
refl 28612
law 28625
subst 28624 28520 6369 28600 28626
subst 28620 28621 0 28623 28627
refl 28613
law 28629
subst 28619 28612 0 28628 28630
+ 1 28517
= 28518 28632
+ 14234 28612
refl 28634
law 28635
subst 28633 14234 15217 15293 28636
subst 28519 28613 28609 28631 28637
subst 28519 28609 15217 28611 28638
subst 28519 15217 28522 28608 28639
subst 28515 208 5 28516 28640
subst 28509 6 17 28510 28641
mp 28505 28506 28642
intro 28643
mp 28502 28503 28644
intro 28645
mp 28497 5698 28646
intro 28647
gen 28648
mp 211 28489 28649
intro 28650
dne 28651
intro 28652
intro 28653
gen 28654
gen 28655
mp 2774 28487 28656
intro 28657
imp 5723 2704
all 28659
all 28660
= 254 1868
imp 28662 89
all 28663
imp 28664 89
+ 1873 142
= 17 28666
imp 28667 89
all 28668
imp 28669 89
imp 28670 89
imp 28665 28671
imp 28672 89
imp 28673 89
imp 28661 28674
imp 28675 89
imp 28676 89
imp 387 28677
imp 28678 89
imp 28679 89
all 28680
imp 28681 89
imp 28682 89
all 28683
imp 28684 89
imp 5723 2649
all 28686
all 28687
imp 12888 89
imp 28688 28689
imp 28690 89
imp 28691 89
imp 387 28692
imp 28693 89
imp 28694 89
all 28695
imp 28696 89
imp 28697 89
all 28698
imp 28699 89
imp 5723 2736
all 28701
all 28702
imp 1881 89
imp 28703 28704
imp 28705 89
imp 28706 89
imp 387 28707
imp 28708 89
imp 28709 89
all 28710
imp 28711 89
imp 28712 89
all 28713
imp 28714 89
imp 28700 28715
imp 28685 28716
all 28717
all 28718
imp 2767 28719
all 28720
imp 2444 2649
all 28722
all 28723
imp 5909 89
imp 28724 28725
imp 28726 89
imp 28727 89
imp 387 28728
imp 28729 89
imp 28730 89
all 28731
imp 28732 89
imp 28733 89
all 28734
imp 28735 89
imp 2444 2525
all 28737
all 28738
imp 28739 2603
imp 28740 89
imp 28741 89
imp 387 28742
imp 28743 89
imp 28744 89
all 28745
imp 28746 89
imp 28747 89
all 28748
imp 28749 89
* 5 3101
s 28751
+ 28752 1
= 28753 2450
imp 28754 89
all 28755
imp 28756 89
+ 2455 28751
= 142 28758
imp 28759 89
all 28760
imp 28761 89
imp 28762 89
imp 28757 28763
imp 28764 89
imp 322 28765
imp 2444 28766
all 28767
all 28768
= 1865 374
imp 28770 89
all 28771
imp 28772 89
+ 379 1060
= 17 28774
imp 28775 89
all 28776
imp 28777 89
imp 28778 89
imp 28773 28779
imp 28780 89
imp 28781 89
imp 28769 28782
imp 28783 89
imp 28784 89
imp 387 28785
imp 28786 89
imp 28787 89
all 28788
imp 28789 89
imp 28790 89
all 28791
imp 28792 89
imp 28750 28793
imp 28736 28794
all 28795
all 28796
ind 2767
imp 2444 2736
all 28799
all 28800
imp 28801 2603
imp 28802 89
imp 28803 89
imp 387 28804
imp 28805 89
imp 28806 89
all 28807
imp 28808 89
imp 28809 89
all 28810
imp 28811 89
= 64 51
imp 2444 2704
all 28814
all 28815
imp 28816 2603
imp 28817 89
imp 28818 89
imp 387 28819
imp 28820 89
imp 28821 89
all 28822
imp 28823 89
imp 28824 89
all 28825
imp 28826 89
imp 28827 466
spec 2616 127 5698
spec 28828 5 28829
mp 28736 28830 5698
subst 913 5 51 28831 6309
= 55 51
imp 28724 2603
imp 28834 89
imp 28835 89
imp 387 28836
imp 28837 89
imp 28838 89
all 28839
imp 28840 89
imp 28841 89
all 28842
imp 28843 89
imp 28844 466
spec 2616 17 5698
spec 28845 1 28846
mp 28750 28847 5698
subst 839 1 51 28848 6333
subst 28833 51 1 28849 6424
subst 28813 51 5 28832 28850
subst 3929 59 51 28851 13854
spec 2479 1094 5698
subst 28812 51 59 28852 28853
intro 28854
intro 28855
gen 28856
gen 28857
mp 28797 28798 28858
imp 3059 3087
imp 28860 89
imp 28861 89
imp 387 28862
imp 28863 89
imp 28864 89
all 28865
imp 28866 89
imp 28867 89
all 28868
imp 28869 89
= 17 9658
imp 28871 89
imp 28870 28872
imp 28873 89
imp 28874 89
all 28875
= 184 4401
imp 28877 89
all 28878
imp 28879 89
imp 28880 3056
all 28881
all 28882
imp 20999 89
imp 28883 28884
imp 28885 89
imp 28886 89
imp 387 28887
imp 28888 89
imp 28889 89
all 28890
imp 28891 89
imp 28892 89
all 28893
imp 28894 89
= 5 9733
imp 28896 89
imp 26886 28897
imp 28898 89
imp 28899 89
all 28900
imp 28901 89
imp 28895 28902
imp 2544 25600
all 28904
all 28905
imp 28906 2618
imp 28907 89
imp 28908 89
imp 387 28909
imp 28910 89
imp 28911 89
all 28912
imp 28913 89
imp 28914 89
all 28915
imp 28916 89
= 5 9679
imp 28918 89
imp 27802 28919
imp 28920 89
imp 28921 89
all 28922
imp 28923 89
imp 28917 28924
all 28925
spec 2687 142 5698
spec 28926 17 28927
spec 28903 5 28928
mp 28685 28929 5698
imp 28880 26352
all 28931
all 28932
s 3282
+ 28934 1
= 28935 20930
imp 28936 89
all 28937
imp 28938 89
+ 20935 3282
= 17 28940
imp 28941 89
all 28942
imp 28943 89
imp 28944 89
imp 28939 28945
imp 28946 89
imp 28947 89
imp 28933 28948
imp 28949 89
imp 28950 89
imp 387 28951
imp 28952 89
imp 28953 89
all 28954
imp 28955 89
imp 28956 89
all 28957
imp 28958 89
imp 25630 28872
imp 28960 89
imp 28961 89
all 28962
imp 28880 2704
all 28964
all 28965
imp 20973 89
imp 28966 28967
imp 28968 89
imp 28969 89
imp 387 28970
imp 28971 89
imp 28972 89
all 28973
imp 28974 89
imp 28975 89
all 28976
imp 28977 89
imp 12664 3056
all 28979
all 28980
imp 21532 89
imp 28981 28982
imp 28983 89
imp 28984 89
imp 387 28985
imp 28986 89
imp 28987 89
all 28988
imp 28989 89
imp 28990 89
all 28991
imp 28992 89
imp 25754 28897
imp 28994 89
imp 28995 89
all 28996
imp 28997 89
imp 28993 28998
spec 28926 127 28927
spec 28999 5 29000
mp 28978 29001 5698
imp 12664 26443
all 29003
all 29004
s 8135
+ 29006 1
= 29007 5729
imp 29008 89
all 29009
imp 29010 89
+ 5734 8135
= 17 29012
imp 29013 89
all 29014
imp 29015 89
imp 29016 89
imp 29011 29017
imp 29018 89
imp 29019 89
imp 29005 29020
imp 29021 89
imp 29022 89
imp 387 29023
imp 29024 89
imp 29025 89
all 29026
imp 29027 89
imp 29028 89
all 29029
imp 29030 89
= 184 4952
imp 29032 89
all 29033
imp 29034 89
imp 29035 26501
all 29036
all 29037
imp 6639 89
imp 29038 29039
imp 29040 89
imp 29041 89
imp 387 29042
imp 29043 89
imp 29044 89
all 29045
imp 29046 89
imp 29047 89
all 29048
imp 29049 89
= 2677 9665
refl 127
law 29052
subst 2911 127 2584 5698 29053
= 9766 9665
subst 2099 17 9658 5698 6205
subst 29055 9658 17 29056 9773
subst 29051 2584 127 29054 29057
subst 16134 1094 9654 29058 9786
= 1865 4213
imp 29060 89
all 29061
imp 29062 89
+ 4218 1060
= 17 29064
imp 29065 89
all 29066
imp 29067 89
imp 29068 89
imp 29063 29069
imp 29070 89
imp 29071 89
imp 26446 29072
imp 29073 89
imp 29074 89
imp 387 29075
imp 29076 89
imp 29077 89
all 29078
imp 29079 89
imp 29080 89
all 29081
imp 29082 89
imp 27747 25743
imp 29084 89
imp 29085 89
imp 387 29086
imp 29087 89
imp 29088 89
all 29089
imp 29090 89
imp 29091 89
all 29092
imp 29093 89
* 127 16486
s 29095
+ 29096 1
= 29097 6626
imp 29098 89
all 29099
imp 29100 89
+ 6631 29095
= 17 29102
imp 29103 89
all 29104
imp 29105 89
imp 29106 89
imp 29101 29107
imp 29108 89
imp 29109 89
imp 29038 29110
imp 29111 89
imp 29112 89
imp 387 29113
imp 29114 89
imp 29115 89
all 29116
imp 29117 89
imp 29118 89
all 29119
imp 29120 89
imp 29094 29121
imp 2544 26559
all 29123
all 29124
* 127 7593
s 29126
+ 29127 1
= 29128 560
imp 29129 89
all 29130
imp 29131 89
+ 565 29126
= 17 29133
imp 29134 89
all 29135
imp 29136 89
imp 29137 89
imp 29132 29138
imp 29139 89
imp 29140 89
imp 29125 29141
imp 29142 89
imp 29143 89
imp 387 29144
imp 29145 89
imp 29146 89
all 29147
imp 29148 89
imp 29149 89
all 29150
imp 29151 89
imp 26573 29152
all 29153
spec 2577 8135 5698
spec 29154 142 29155
spec 29122 59 29156
imp 4566 89
imp 25603 29158
imp 29159 89
imp 29160 89
imp 387 29161
imp 29162 89
imp 29163 89
all 29164
imp 29165 89
imp 29166 89
all 29167
imp 29168 89
imp 4505 89
imp 25727 29170
imp 29171 89
imp 29172 89
imp 387 29173
imp 29174 89
imp 29175 89
all 29176
imp 29177 89
imp 29178 89
all 29179
imp 29180 89
= 14667 4492
imp 29182 89
all 29183
imp 29184 89
+ 4497 2067
= 17 29186
imp 29187 89
all 29188
imp 29189 89
imp 29190 89
imp 29185 29191
imp 29192 89
imp 29193 89
imp 27747 29194
imp 29195 89
imp 29196 89
imp 387 29197
imp 29198 89
imp 29199 89
all 29200
imp 29201 89
imp 29202 89
all 29203
imp 29204 89
imp 25754 29205
imp 29181 29206
imp 25836 26559
all 29208
all 29209
= 1865 6565
imp 29211 89
all 29212
imp 29213 89
+ 6570 1060
= 17 29215
imp 29216 89
all 29217
imp 29218 89
imp 29219 89
imp 29214 29220
imp 29221 89
imp 29222 89
imp 29210 29223
imp 29224 89
imp 29225 89
imp 387 29226
imp 29227 89
imp 29228 89
all 29229
imp 29230 89
imp 29231 89
all 29232
imp 29233 89
imp 25894 29234
imp 25867 29235
all 29236
spec 29237 5 5698
spec 29207 1 29238
mp 29169 29239 5698
mp 25630 29240 5698
mp 29083 29157 29241
subst 29050 9654 1094 29059 29242
intro 29243
mp 28871 5698 5698
intro 29245
intro 29246
mp 28960 5698 29247
intro 29248
dne 29249
mp 28871 29244 29250
intro 29251
mp 25630 5698 5698
intro 29253
intro 29254
mp 28960 5698 29255
intro 29256
dne 29257
mp 25630 29252 29258
intro 29259
mp 28961 29260 5698
mp 29031 5698 29261
intro 29262
gen 29263
mp 28963 29002 29264
intro 29265
dne 29266
intro 29267
mp 28873 5698 29247
intro 29269
dne 29270
mp 28871 29268 29271
intro 29272
mp 28870 5698 5698
intro 29274
intro 29275
mp 28873 5698 29276
intro 29277
dne 29278
mp 28870 29273 29279
intro 29280
mp 28874 29281 5698
mp 28959 5698 29282
intro 29283
gen 29284
mp 28876 28930 29285
intro 29286
dne 29287
intro 29288
intro 29289
gen 29290
gen 29291
intro 29292
gen 29293
mp 28721 28859 29294
gen 29295
gen 29296
mp 2770 28658 29297
intro 29298
= 17 14743
imp 29300 89
imp 3098 29301
imp 29302 89
imp 29303 89
all 29304
imp 29305 89
= 127 9658
imp 29307 89
imp 25630 29308
imp 29309 89
imp 29310 89
all 29311
imp 29312 89
s 13664
= 7 29314
imp 29315 89
all 29316
imp 29317 89
* 1 29314
+ 29319 5
= 127 29320
imp 29321 89
all 29322
imp 29323 89
imp 29324 89
imp 29318 29325
imp 29326 89
imp 29327 89
all 29328
= 255 315
imp 29330 89
all 29331
imp 29332 89
imp 29333 89
imp 313 29334
imp 29335 89
imp 29336 89
all 29337
imp 29338 89
all 29339
spec 1418 5 5698
spec 29340 1 29341
spec 1416 127 29342
= 142 9733
imp 29344 89
imp 25754 29345
imp 29346 89
imp 29347 89
all 29348
imp 29349 89
spec 29348 1 5698
= 142 380
imp 29352 89
all 29353
imp 29354 89
imp 29355 89
imp 378 29356
imp 29357 89
= 653 315
imp 29359 89
all 29360
imp 29361 89
imp 29362 89
imp 313 29363
imp 29364 89
= 653 2696
imp 29366 89
all 29367
imp 29368 89
imp 29369 89
imp 2695 29370
imp 29371 89
imp 29365 29372
imp 3040 29373
all 29374
all 29375
= 184 656
imp 29377 89
all 29378
imp 29379 89
+ 661 17
= 142 29381
imp 29382 89
all 29383
imp 29384 89
imp 29385 89
imp 29380 29386
imp 29387 89
imp 29388 89
imp 29376 29389
imp 29390 89
imp 29391 89
imp 29358 29392
imp 29393 89
imp 29394 89
all 29395
imp 29396 89
spec 25628 17 5698
= 372 14539
imp 29399 89
all 29400
imp 29401 89
* 1 14539
+ 29403 51
= 127 29404
imp 29405 89
all 29406
imp 29407 89
imp 29408 89
imp 29402 29409
imp 29410 89
* 2448 142
s 29412
= 2636 29413
imp 29414 89
all 29415
imp 29416 89
* 1 29413
+ 29418 2634
= 255 29419
imp 29420 89
all 29421
imp 29422 89
imp 29423 89
imp 29417 29424
imp 29425 89
imp 829 29426
imp 2633 29427
all 29428
all 29429
imp 29430 29328
imp 29431 89
imp 29432 89
imp 29411 29433
imp 29434 89
spec 29395 5 5698
mp 29411 5698 5698
= 388 4401
imp 29438 89
all 29439
imp 29440 89
= 7 1533
imp 29442 89
all 29443
imp 29444 89
* 1 1533
+ 29446 5
= 653 29447
imp 29448 89
all 29449
imp 29450 89
imp 29451 89
imp 29445 29452
imp 29453 89
* 424 255
s 29455
= 2691 29456
imp 29457 89
all 29458
imp 29459 89
* 1 29456
+ 29461 2689
= 653 29462
imp 29463 89
all 29464
imp 29465 89
imp 29466 89
imp 29460 29467
imp 29468 89
imp 29454 29469
imp 29441 29470
* 2448 653
s 29472
= 3043 29473
imp 29474 89
all 29475
imp 29476 89
* 1 29473
+ 29478 3041
= 405 29479
imp 29480 89
all 29481
imp 29482 89
imp 29483 89
imp 29477 29484
imp 29485 89
imp 1647 29486
imp 12664 29487
all 29488
spec 29489 5 5698
spec 29471 1 29490
= 26995 4211
imp 29492 89
all 29493
imp 29494 89
imp 27186 13560
imp 20248 29496
spec 13784 653 13785
spec 29497 654 29498
mp 2633 29499 5698
spec 117 653 5698
mp 29495 29500 29501
mp 5723 29491 29502
mp 829 29503 5698
intro 29504
intro 29505
gen 29506
gen 29507
mp 29430 5698 29508
mp 29327 29509 5698
intro 29510
mp 29432 29437 29511
intro 29512
mp 29435 29436 29513
intro 29514
mp 29397 29398 29515
intro 29516
mp 25630 5698 29517
* 1866 17
s 29519
= 2586 29520
imp 29521 89
all 29522
imp 29523 89
* 1 29520
+ 29525 2584
= 127 29526
imp 29527 89
all 29528
imp 29529 89
imp 29530 89
imp 29524 29531
imp 29532 89
= 254 29520
imp 29534 89
all 29535
imp 29536 89
+ 29525 142
= 127 29538
imp 29539 89
all 29540
imp 29541 89
imp 29542 89
imp 29537 29543
imp 29544 89
* 20928 127
s 29546
= 3339 29547
imp 29548 89
all 29549
imp 29550 89
* 1 29547
+ 29552 255
= 142 29553
imp 29554 89
all 29555
imp 29556 89
imp 29557 89
imp 29551 29558
imp 29559 89
= 7 29547
imp 29561 89
all 29562
imp 29563 89
+ 29552 5
= 142 29565
imp 29566 89
all 29567
imp 29568 89
imp 29569 89
imp 29564 29570
imp 29571 89
imp 29572 20218
imp 29560 29573
* 5727 142
s 29575
= 184 29576
imp 29577 89
all 29578
imp 29579 89
* 1 29576
+ 29581 17
= 255 29582
imp 29583 89
all 29584
imp 29585 89
imp 29586 89
imp 29580 29587
imp 29588 89
= 7 29576
imp 29590 89
all 29591
imp 29592 89
+ 29581 5
= 255 29594
imp 29595 89
all 29596
imp 29597 89
imp 29598 89
imp 29593 29599
imp 29600 89
imp 29601 119
imp 29589 29602
all 29603
= 184 1533
imp 29605 89
all 29606
imp 29607 89
+ 29446 17
= 653 29609
imp 29610 89
all 29611
imp 29612 89
imp 29613 89
imp 29608 29614
imp 29615 89
imp 29454 119
imp 29616 29617
all 29618
all 29619
= 405 344
imp 29621 89
all 29622
imp 29623 89
imp 29624 89
imp 342 29625
imp 29626 89
= 405 356
imp 29628 89
all 29629
imp 29630 89
imp 29631 89
imp 355 29632
imp 29633 89
imp 29634 119
imp 29627 29635
all 29636
all 29637
all 29638
spec 369 17 5698
spec 29639 5 29640
spec 29620 253 29641
spec 29604 127 29642
spec 29574 9658 29643
mp 29545 29644 5698
= 4210 654
imp 29646 89
all 29647
imp 29648 89
* 654 127
s 29650
= 7 29651
imp 29652 89
all 29653
imp 29654 89
* 1 29651
+ 29656 5
= 142 29657
imp 29658 89
all 29659
imp 29660 89
imp 29661 89
imp 29655 29662
imp 29663 89
= 2512 29547
imp 29665 89
all 29666
imp 29667 89
+ 29552 2510
= 142 29669
imp 29670 89
all 29671
imp 29672 89
imp 29673 89
imp 29668 29674
imp 29675 89
imp 29664 29676
imp 29649 29677
imp 5723 29427
all 29679
spec 29680 142 5698
spec 29678 1 29681
spec 107 253 5698
mp 13225 29682 29683
mp 29327 29684 5698
mp 29533 29645 29685
mp 29307 29518 29686
intro 29687
mp 29310 29351 29688
intro 29689
mp 29350 5698 29690
intro 29691
gen 29692
mp 29329 29343 29693
intro 29694
dne 29695
intro 29696
mp 573 5698 5698
intro 29698
intro 29699
mp 2619 5698 29700
intro 29701
dne 29702
mp 573 29697 29703
intro 29704
mp 2547 5698 5698
intro 29706
intro 29707
mp 2619 5698 29708
intro 29709
dne 29710
mp 2547 29705 29711
intro 29712
mp 2620 5698 5698
intro 29714
intro 29715
mp 2622 5698 29716
intro 29717
dne 29718
mp 2620 29713 29719
intro 29720
mp 387 5698 5698
intro 29722
intro 29723
mp 2622 5698 29724
intro 29725
dne 29726
mp 387 29721 29727
intro 29728
mp 2623 29729 5698
mp 29313 5698 29730
intro 29731
gen 29732
mp 2625 5698 29733
intro 29734
dne 29735
mp 29306 5698 29736
intro 29737
gen 29738
mp 2628 5698 29739
intro 29740
dne 29741
intro 29742
gen 29743
gen 29744
gen 29745
mp 2688 29299 29746
intro 29747
= 254 14539
imp 29749 89
all 29750
imp 29751 89
+ 29403 142
= 127 29753
imp 29754 89
all 29755
imp 29756 89
imp 29757 89
imp 29752 29758
imp 29759 89
= 7 14539
imp 29761 89
all 29762
imp 29763 89
+ 29403 5
= 127 29765
imp 29766 89
all 29767
imp 29768 89
imp 29769 89
imp 29764 29770
imp 29771 89
imp 29772 17673
imp 29760 29773
= 184 14604
imp 29775 89
all 29776
imp 29777 89
* 1 14604
+ 29779 17
= 142 29780
imp 29781 89
all 29782
imp 29783 89
imp 29784 89
imp 29778 29785
imp 29786 89
= 7 14604
imp 29788 89
all 29789
imp 29790 89
+ 29779 5
= 142 29792
imp 29793 89
all 29794
imp 29795 89
imp 29796 89
imp 29791 29797
imp 29798 89
imp 29799 119
imp 29787 29800
all 29801
= 653 344
imp 29803 89
all 29804
imp 29805 89
imp 29806 89
imp 342 29807
imp 29808 89
= 653 356
imp 29810 89
all 29811
imp 29812 89
imp 29813 89
imp 355 29814
imp 29815 89
imp 29816 119
imp 29809 29817
all 29818
all 29819
all 29820
spec 369 5 5698
spec 29821 1 29822
spec 367 0 29823
spec 29802 17 29824
spec 29774 51 29825
mp 400 29826 5698
mp 387 29827 5698
intro 29828
mp 400 5698 5698
intro 29830
intro 29831
mp 2604 5698 29832
intro 29833
dne 29834
mp 400 29829 29835
intro 29836
mp 2602 5698 5698
intro 29838
intro 29839
mp 2604 5698 29840
intro 29841
dne 29842
mp 2602 29837 29843
intro 29844
mp 2605 5698 5698
intro 29846
intro 29847
mp 2607 5698 29848
intro 29849
dne 29850
mp 2605 29845 29851
intro 29852
mp 2607 5698 29724
intro 29854
dne 29855
mp 387 29853 29856
intro 29857
mp 2608 29858 5698
mp 1182 5698 29859
intro 29860
gen 29861
mp 2610 5698 29862
intro 29863
dne 29864
mp 510 5698 29865
intro 29866
gen 29867
mp 2613 5698 29868
intro 29869
dne 29870
intro 29871
gen 29872
gen 29873
mp 2617 29748 29874
intro 29875
imp 2629 89
all 29877
imp 29878 89
imp 2581 29879
all 29880
imp 2614 89
all 29882
imp 29883 89
ind 2581
spec 29882 51 5698
spec 2479 1 5698
mp 2479 29886 29887
intro 29888
mp 29884 29885 29889
imp 28700 89
all 29891
imp 29892 89
spec 29891 9688 5698
s 16667
+ 29895 1
= 29896 1868
imp 29897 89
all 29898
imp 29899 89
+ 1873 16667
= 17 29901
imp 29902 89
all 29903
imp 29904 89
imp 29905 89
imp 29900 29906
imp 29907 89
imp 29908 89
imp 28688 29909
imp 29910 89
imp 29911 89
imp 387 29912
imp 29913 89
imp 29914 89
all 29915
imp 29916 89
imp 29917 89
all 29918
imp 29919 89
imp 2676 29920
imp 2544 2704
all 29922
all 29923
s 18582
+ 29925 1
= 29926 560
imp 29927 89
all 29928
imp 29929 89
+ 565 18582
= 17 29931
imp 29932 89
all 29933
imp 29934 89
imp 29935 89
imp 29930 29936
imp 29937 89
imp 29938 89
imp 29924 29939
imp 29940 89
imp 29941 89
imp 387 29942
imp 29943 89
imp 29944 89
all 29945
imp 29946 89
imp 29947 89
all 29948
imp 29949 89
imp 2963 29950
all 29951
spec 2577 17 5698
spec 29952 5 29953
spec 29921 1 29954
mp 2540 29955 5698
mp 2574 29894 29956
intro 29957
mp 29893 5698 29958
intro 29959
gen 29960
mp 2580 5698 29961
intro 29962
dne 29963
intro 29964
gen 29965
mp 29881 29890 29966
gen 29967
mp 2583 29876 29968
intro 29969
* 142 653
s 29971
+ 29972 1
= 29973 1868
imp 29974 89
all 29975
imp 29976 89
+ 1873 29971
= 17 29978
imp 29979 89
all 29980
imp 29981 89
imp 29982 89
imp 29977 29983
imp 29984 89
imp 29985 89
imp 28688 29986
imp 29987 89
imp 29988 89
imp 387 29989
imp 29990 89
imp 29991 89
all 29992
imp 29993 89
imp 29994 89
all 29995
imp 29996 89
s 23034
+ 29998 1
= 29999 20930
imp 30000 89
all 30001
imp 30002 89
+ 20935 23034
= 17 30004
imp 30005 89
all 30006
imp 30007 89
imp 30008 89
imp 30003 30009
imp 30010 89
imp 30011 89
imp 28966 30012
imp 30013 89
imp 30014 89
imp 387 30015
imp 30016 89
imp 30017 89
all 30018
imp 30019 89
imp 30020 89
all 30021
imp 30022 89
imp 972 322
imp 28880 30024
all 30025
all 30026
imp 30027 89
imp 30011 30028
imp 30029 89
imp 30030 89
all 30031
imp 30032 89
imp 30033 89
all 30034
imp 1647 322
imp 12664 30036
all 30037
all 30038
imp 30039 89
imp 21532 30040
imp 30041 89
imp 30042 89
all 30043
imp 30044 89
imp 30045 89
all 30046
imp 30047 89
= 477 1713
imp 30049 89
all 30050
imp 30051 89
imp 30052 89
imp 1711 30053
imp 30054 89
imp 30055 322
imp 1705 30056
all 30057
all 30058
imp 30059 89
imp 990 30060
imp 30061 89
imp 30062 89
all 30063
imp 30064 89
imp 30065 89
all 30066
imp 30067 89
all 30068
all 30069
spec 1736 5 5698
spec 30070 1 30071
spec 1734 276 30072
spec 30048 2031 30073
s 22987
+ 30075 1
= 30076 5729
imp 30077 89
all 30078
imp 30079 89
+ 5734 22987
= 17 30081
imp 30082 89
all 30083
imp 30084 89
imp 30085 89
imp 30080 30086
imp 30087 89
imp 30088 89
imp 28981 30089
imp 30090 89
imp 30091 89
imp 387 30092
imp 30093 89
imp 30094 89
all 30095
imp 30096 89
imp 30097 89
all 30098
imp 30099 89
imp 29035 25600
all 30101
all 30102
s 22990
+ 30104 1
= 30105 6626
imp 30106 89
all 30107
imp 30108 89
+ 6631 22990
= 17 30110
imp 30111 89
all 30112
imp 30113 89
imp 30114 89
imp 30109 30115
imp 30116 89
imp 30117 89
imp 30103 30118
imp 30119 89
imp 30120 89
imp 387 30121
imp 30122 89
imp 30123 89
all 30124
imp 30125 89
imp 30126 89
all 30127
imp 30128 89
= 127 380
imp 30130 89
all 30131
imp 30132 89
imp 30133 89
imp 378 30134
imp 30135 89
= 255 3048
imp 30137 89
all 30138
imp 30139 89
imp 30140 89
imp 3047 30141
imp 30142 89
imp 29336 30143
imp 12664 30144
all 30145
all 30146
= 127 30081
imp 30148 89
all 30149
imp 30150 89
imp 30151 89
imp 30080 30152
imp 30153 89
imp 30154 89
imp 30147 30155
imp 30156 89
imp 30157 89
imp 30136 30158
imp 30159 89
imp 30160 89
all 30161
imp 30162 89
spec 30127 5 5698
spec 30161 1 5698
= 372 14604
imp 30166 89
all 30167
imp 30168 89
+ 29779 51
= 142 30170
imp 30171 89
all 30172
imp 30173 89
imp 30174 89
imp 30169 30175
imp 30176 89
= 866 654
imp 30178 89
all 30179
imp 30180 89
= 866 4211
imp 30182 89
all 30183
imp 30184 89
* 51 142
s 30186
= 7 30187
imp 30188 89
all 30189
imp 30190 89
* 1 30187
+ 30192 5
= 255 30193
imp 30194 89
all 30195
imp 30196 89
imp 30197 89
imp 30191 30198
imp 30199 89
imp 30200 29772
imp 30185 30201
spec 30026 0 5698
spec 30202 51 30203
spec 1395 255 5698
mp 30181 30204 30205
mp 30177 30206 5698
mp 387 5698 30207
= 5 405
imp 30209 89
* 2448 255
s 30211
= 2691 30212
imp 30213 89
all 30214
imp 30215 89
* 1 30212
+ 30217 2689
= 653 30218
imp 30219 89
all 30220
imp 30221 89
imp 30222 89
imp 30216 30223
imp 30224 89
= 15045 4401
imp 30226 89
all 30227
imp 30228 89
= 4031 4698
imp 30230 89
all 30231
imp 30232 89
* 424 653
s 30234
= 7 30235
imp 30236 89
all 30237
imp 30238 89
* 1 30235
+ 30240 5
= 405 30241
imp 30242 89
all 30243
imp 30244 89
imp 30245 89
imp 30239 30246
imp 30247 89
= 7 426
imp 30249 89
all 30250
imp 30251 89
+ 431 5
= 255 30253
imp 30254 89
all 30255
imp 30256 89
imp 30257 89
imp 30252 30258
imp 30259 89
imp 30248 30260
imp 30233 30261
imp 1720 972
imp 29035 30263
all 30264
spec 30265 6 5698
spec 30262 23010 30266
= 4031 6
imp 30268 89
all 30269
imp 30270 89
imp 13560 30271
spec 190 6 5698
spec 30272 405 30273
mp 3040 30274 5698
mp 30229 30267 30275
* 276 653
s 30277
= 7 30278
imp 30279 89
all 30280
imp 30281 89
* 1 30278
+ 30283 5
= 405 30284
imp 30285 89
all 30286
imp 30287 89
imp 30288 89
imp 30282 30289
imp 30290 89
= 3043 30235
imp 30292 89
all 30293
imp 30294 89
+ 30240 3041
= 405 30296
imp 30297 89
all 30298
imp 30299 89
imp 30300 89
imp 30295 30301
imp 30302 89
imp 30291 30303
imp 20270 30304
* 2448 405
s 30306
= 25587 30307
imp 30308 89
all 30309
imp 30310 89
* 1 30307
+ 30312 25585
= 412 30313
imp 30314 89
all 30315
imp 30316 89
imp 30317 89
imp 30311 30318
imp 30319 89
imp 1720 30320
imp 25708 30321
all 30322
spec 30323 5 5698
spec 30305 1 30324
mp 3040 30325 5698
all 30265
= 184 5205
imp 30328 89
all 30329
imp 30330 89
imp 30331 2496
all 30332
all 30333
= 388 4698
imp 30335 89
all 30336
imp 30337 89
imp 363 30291
imp 30338 30339
imp 30334 30340
= 184 5401
imp 30342 89
all 30343
imp 30344 89
imp 6061 1720
imp 30345 30346
all 30347
all 30348
imp 972 1720
imp 29035 30350
imp 30349 30351
all 30352
imp 5811 2495
imp 1632 30354
all 30355
all 30356
imp 1647 2495
imp 858 30358
imp 30357 30359
all 30360
all 30361
= 487 1640
imp 30363 89
all 30364
imp 30365 89
imp 30366 89
imp 1638 30367
imp 30368 89
imp 4446 30369
imp 1632 30370
all 30371
all 30372
= 412 822
imp 30374 89
all 30375
imp 30376 89
imp 30377 89
imp 820 30378
imp 30379 89
imp 30380 6061
imp 858 30381
imp 30373 30382
all 30383
all 30384
all 30385
imp 4740 1647
imp 1632 30387
all 30388
all 30389
imp 829 5811
imp 858 30391
imp 30390 30392
all 30393
all 30394
all 30395
all 30396
= 1778 2488
imp 30398 89
all 30399
imp 30400 89
imp 30401 89
imp 2486 30402
imp 30403 89
imp 30404 1647
imp 1632 30405
all 30406
all 30407
= 497 1640
imp 30409 89
all 30410
imp 30411 89
imp 30412 89
imp 1638 30413
imp 30414 89
imp 829 30415
imp 858 30416
imp 30408 30417
all 30418
all 30419
all 30420
all 30421
all 30422
spec 2508 255 5698
spec 30423 142 30424
spec 30397 127 30425
spec 30386 17 30426
spec 30362 4211 30427
spec 30353 5 30428
spec 30341 1 30429
mp 30327 30430 5698
mp 28880 30431 5698
mp 322 30432 5698
mp 972 30326 30433
mp 30225 30276 30434
intro 30435
= 25 412
imp 30437 89
all 30438
imp 30439 89
imp 1073 13560
imp 136 30441
spec 225 5 5698
spec 30442 405 30443
imp 13791 136
spec 1476 5 5698
spec 30445 405 30446
mp 28880 30447 5698
mp 30440 30444 30448
mp 30210 30449 5698
mp 3040 30436 30450
mp 2703 5698 30451
intro 30452
s 16538
+ 30454 1
* 15111 142
s 30456
= 30455 30457
imp 30458 89
all 30459
imp 30460 89
* 1 30457
+ 30462 16538
= 255 30463
imp 30464 89
all 30465
imp 30466 89
imp 30467 89
imp 30461 30468
imp 30469 89
subst 913 5 405 5698 6309
* 6987 142
s 30472
= 3043 30473
imp 30474 89
all 30475
imp 30476 89
* 1 30473
+ 30478 3041
= 255 30479
imp 30480 89
all 30481
imp 30482 89
imp 30483 89
imp 30477 30484
imp 30485 89
* 4401 127
s 30487
= 7 30488
imp 30489 89
all 30490
imp 30491 89
* 1 30488
+ 30493 5
= 142 30494
imp 30495 89
all 30496
imp 30497 89
imp 30498 89
imp 30492 30499
imp 30500 89
= 8437 30488
imp 30502 89
all 30503
imp 30504 89
+ 30493 405
= 142 30506
imp 30507 89
all 30508
imp 30509 89
imp 30510 89
imp 30505 30511
imp 30512 89
* 4698 142
s 30514
= 4402 30515
imp 30516 89
all 30517
imp 30518 89
* 1 30515
+ 30520 412
= 255 30521
imp 30522 89
all 30523
imp 30524 89
imp 30525 89
imp 30519 30526
imp 30527 89
= 7 30515
imp 30529 89
all 30530
imp 30531 89
+ 30520 5
= 255 30533
imp 30534 89
all 30535
imp 30536 89
imp 30537 89
imp 30532 30538
imp 30539 89
imp 30540 27407
imp 30528 30541
* 4952 255
s 30543
= 184 30544
imp 30545 89
all 30546
imp 30547 89
* 1 30544
+ 30549 17
= 653 30550
imp 30551 89
all 30552
imp 30553 89
imp 30554 89
imp 30548 30555
imp 30556 89
= 7 30544
imp 30558 89
all 30559
imp 30560 89
+ 30549 5
= 653 30562
imp 30563 89
all 30564
imp 30565 89
imp 30566 89
imp 30561 30567
imp 30568 89
imp 30569 119
imp 30557 30570
all 30571
= 184 30278
imp 30573 89
all 30574
imp 30575 89
+ 30283 17
= 405 30577
imp 30578 89
all 30579
imp 30580 89
imp 30581 89
imp 30576 30582
imp 30583 89
imp 30291 119
imp 30584 30585
all 30586
all 30587
= 412 344
imp 30589 89
all 30590
imp 30591 89
imp 30592 89
imp 342 30593
imp 30594 89
= 412 356
imp 30596 89
all 30597
imp 30598 89
imp 30599 89
imp 355 30600
imp 30601 89
imp 30602 119
imp 30595 30603
all 30604
all 30605
all 30606
spec 369 127 5698
spec 30607 17 30608
spec 30588 405 30609
spec 30572 653 30610
spec 30542 1 30611
* 4401 255
s 30613
= 8437 30614
imp 30615 89
all 30616
imp 30617 89
* 1 30614
+ 30619 405
= 653 30620
imp 30621 89
all 30622
imp 30623 89
imp 30624 89
imp 30618 30625
imp 30626 89
= 4699 4698
imp 30628 89
all 30629
imp 30630 89
* 4698 653
s 30632
= 7 30633
imp 30634 89
all 30635
imp 30636 89
* 1 30633
+ 30638 5
= 405 30639
imp 30640 89
all 30641
imp 30642 89
imp 30643 89
imp 30637 30644
imp 30645 89
imp 30646 30540
imp 30631 30647
spec 30265 405 5698
spec 30648 653 30649
spec 107 4211 5698
mp 12658 30650 30651
mp 30627 30652 5698
mp 30513 30612 30653
= 184 1565
imp 30655 89
all 30656
imp 30657 89
* 1 1565
+ 30659 17
= 255 30660
imp 30661 89
all 30662
imp 30663 89
imp 30664 89
imp 30658 30665
imp 30666 89
subst 30667 5 405 5698 5698
mp 30501 30654 30668
subst 30486 653 1 30669 5698
subst 30470 405 5 30471 30670
mp 2703 5698 30671
intro 30672
mp 30210 30453 30673
intro 30674
dne 30675
intro 30676
intro 30677
gen 30678
gen 30679
mp 28966 5698 30680
mp 30011 30681 5698
intro 30682
mp 30014 30208 30683
intro 30684
mp 30017 30165 30685
intro 30686
mp 30163 30164 30687
intro 30688
intro 30689
mp 30027 5698 5698
intro 30691
intro 30692
mp 30029 5698 30693
intro 30694
dne 30695
mp 30027 30690 30696
intro 30697
mp 30011 5698 5698
intro 30699
intro 30700
mp 30029 5698 30701
intro 30702
dne 30703
mp 30011 30698 30704
intro 30705
mp 30030 30706 5698
mp 30129 5698 30707
intro 30708
gen 30709
mp 30032 5698 30710
intro 30711
dne 30712
mp 30100 5698 30713
intro 30714
gen 30715
mp 30035 30074 30716
intro 30717
dne 30718
intro 30719
mp 990 5698 5698
intro 30721
intro 30722
mp 2530 5698 30723
intro 30724
dne 30725
mp 990 30720 30726
intro 30727
mp 2528 5698 5698
intro 30729
intro 30730
mp 2530 5698 30731
intro 30732
dne 30733
mp 2528 30728 30734
intro 30735
mp 2531 5698 5698
intro 30737
intro 30738
mp 2533 5698 30739
intro 30740
dne 30741
mp 2531 30736 30742
intro 30743
mp 2533 5698 29724
intro 30745
dne 30746
mp 387 30744 30747
intro 30748
mp 2534 30749 5698
mp 30023 5698 30750
intro 30751
gen 30752
mp 2536 5698 30753
intro 30754
dne 30755
mp 29997 5698 30756
intro 30757
gen 30758
mp 2539 5698 30759
intro 30760
dne 30761
intro 30762
gen 30763
gen 30764
gen 30765
mp 2578 29970 30766
intro 30767
imp 421 89
all 30769
imp 2495 89
all 30771
imp 30772 89
= 487 315
imp 30774 89
all 30775
imp 30776 89
imp 30777 89
imp 313 30778
imp 30779 89
imp 30780 89
all 30781
imp 30782 89
all 30783
spec 1418 653 5698
spec 30784 255 30785
spec 30773 5 30786
= 184 407
imp 30788 89
all 30789
imp 30790 89
+ 413 17
= 412 30792
imp 30793 89
all 30794
imp 30795 89
imp 30796 89
imp 30791 30797
imp 30798 89
* 253 653
s 30800
= 184 30801
imp 30802 89
all 30803
imp 30804 89
* 1 30801
+ 30806 17
= 405 30807
imp 30808 89
all 30809
imp 30810 89
imp 30811 89
imp 30805 30812
imp 30813 89
= 7 30801
imp 30815 89
all 30816
imp 30817 89
+ 30806 5
= 405 30819
imp 30820 89
all 30821
imp 30822 89
imp 30823 89
imp 30818 30824
imp 30825 89
imp 30826 119
imp 30814 30827
* 256 405
s 30829
= 184 30830
imp 30831 89
all 30832
imp 30833 89
* 1 30830
+ 30835 17
= 412 30836
imp 30837 89
all 30838
imp 30839 89
imp 30840 89
imp 30834 30841
imp 30842 89
= 7 30830
imp 30844 89
all 30845
imp 30846 89
+ 30835 5
= 412 30848
imp 30849 89
all 30850
imp 30851 89
imp 30852 89
imp 30847 30853
imp 30854 89
imp 30855 119
imp 30843 30856
all 30857
= 184 1206
imp 30859 89
all 30860
imp 30861 89
+ 1211 17
= 477 30863
imp 30864 89
all 30865
imp 30866 89
imp 30867 89
imp 30862 30868
imp 30869 89
imp 1219 119
imp 30870 30871
all 30872
all 30873
= 487 344
imp 30875 89
all 30876
imp 30877 89
imp 30878 89
imp 342 30879
imp 30880 89
= 487 356
imp 30882 89
all 30883
imp 30884 89
imp 30885 89
imp 355 30886
imp 30887 89
imp 30888 119
imp 30881 30889
all 30890
all 30891
all 30892
spec 369 255 5698
spec 30893 142 30894
spec 30874 17 30895
spec 30858 1 30896
spec 30828 5 30897
imp 486 30826
imp 20198 30899
imp 1705 30346
all 30901
spec 30902 17 5698
spec 30900 1 30903
mp 14277 30904 5698
mp 421 30905 5698
mp 29454 30898 30906
mp 29616 30907 5698
subst 486 1 5 30908 5698
mp 30799 5698 30909
intro 30910
gen 30911
mp 30770 30787 30912
intro 30913
dne 30914
intro 30915
intro 30916
intro 30917
gen 30918
gen 30919
gen 30920
gen 30921
gen 30922
gen 30923
gen 30924
mp 2509 30768 30925
intro 30926
= 51 380
imp 30928 89
all 30929
imp 30930 89
imp 30931 89
imp 378 30932
imp 30933 89
= 51 315
imp 30935 89
all 30936
imp 30937 89
imp 30938 89
imp 313 30939
imp 30940 89
s 16707
+ 30942 1
= 30943 2450
imp 30944 89
all 30945
imp 30946 89
+ 2455 16707
= 51 30948
imp 30949 89
all 30950
imp 30951 89
imp 30952 89
imp 30947 30953
imp 30954 89
imp 30941 30955
imp 2444 30956
all 30957
all 30958
imp 30934 89
imp 30959 30960
imp 30961 89
imp 30962 89
imp 30934 30963
imp 30964 89
imp 30965 89
all 30966
imp 30967 89
spec 2477 51 5698
s 3987
= 372 30970
imp 30971 89
all 30972
imp 30973 89
* 1 30970
+ 30975 51
= 51 30976
imp 30977 89
all 30978
imp 30979 89
imp 30980 89
imp 30974 30981
imp 30982 89
* 183 51
s 30984
= 7 30985
imp 30986 89
all 30987
imp 30988 89
* 1 30985
+ 30990 5
= 51 30991
imp 30992 89
all 30993
imp 30994 89
imp 30995 89
imp 30989 30996
imp 30997 89
+ 14752 1
* 2448 51
s 31000
= 30999 31001
imp 31002 89
all 31003
imp 31004 89
* 1 31001
+ 31006 14732
= 51 31007
imp 31008 89
all 31009
imp 31010 89
imp 31011 89
imp 31005 31012
imp 31013 89
imp 30998 31014
imp 2444 31015
all 31016
all 31017
imp 30983 89
imp 31018 31019
imp 31020 89
imp 31021 89
imp 30983 31022
imp 31023 89
spec 30966 51 5698
= 12855 30970
spec 30972 0 5698
= 1 30970
= 30970 1
= 30970 208
refl 30970
law 31031
subst 31030 3987 51 6424 31032
subst 31029 371 6359 6409 31033
subst 31028 30970 6359 31034 31032
subst 12858 6359 30970 31035 12867
mp 31026 31027 31036
intro 31037
mp 30974 5698 31038
* 0 30970
+ 31040 51
= 51 31041
spec 30978 0 5698
= 1 31041
= 31041 1
+ 0 51
spec 3 51 5698
= 31041 13490
= 31040 1
* 0 6359
spec 49 6359 5698
= 31040 48
refl 31040
law 31053
subst 31052 30970 6359 31034 31054
subst 31049 31050 0 31051 31055
refl 31041
law 31057
subst 31048 31040 0 31056 31058
subst 31045 31046 51 31047 31059
subst 31044 31041 51 31060 31058
mp 31042 31043 31061
intro 31062
mp 30980 31039 31063
intro 31064
mp 30983 5698 31065
= 2 17
imp 31067 89
all 31068
imp 31069 89
= 388 0
imp 31071 89
all 31072
imp 31073 89
imp 112 13560
imp 31074 31075
spec 13784 0 13785
spec 31076 5 31077
mp 2444 31078 5698
spec 112 5 5698
mp 31070 31079 31080
mp 14467 14468 31081
intro 31082
dne 31083
intro 31084
intro 31085
gen 31086
gen 31087
mp 31018 5698 31088
mp 30983 31089 31065
intro 31090
mp 31021 31066 31091
intro 31092
mp 31024 31025 31093
intro 31094
mp 30968 30969 31095
intro 31096
gen 31097
mp 2480 30927 31098
intro 31099
intro 13764
gen 31101
mp 2440 31100 31102
intro 31103
mp 2165 5698 25355
intro 31105
intro 31106
intro 31107
intro 31108
gen 31109
gen 31110
gen 31111
mp 2438 31104 31112
intro 31113
imp 2362 837
imp 837 2362
imp 31116 89
imp 31115 31117
= 59 6038
imp 31119 89
all 31120
imp 31121 89
imp 31122 912
imp 912 31122
imp 31124 89
imp 31123 31125
imp 31126 89
imp 25317 31127
imp 25321 1618
imp 1618 25321
imp 31130 89
imp 31129 31131
imp 31132 89
imp 2395 31133
all 31134
spec 2407 5 5698
spec 31135 17 31136
spec 31128 1 31137
mp 2411 31138 5698
mp 31115 5698 5698
intro 31140
intro 31141
mp 31118 31139 31142
intro 31143
dne 31144
= 498 2677
spec 66 17 5698
spec 31146 5 31147
subst 881 69 9669 31148 5698
mp 2362 31145 31149
intro 31150
mp 2412 5698 31151
refl 69
law 31153
subst 16109 69 9669 31148 31154
= 70 163
imp 31156 89
all 31157
imp 31158 89
imp 3623 31159
spec 1473 1 5698
spec 1472 5 31161
spec 31160 17 31162
mp 837 31163 5698
subst 881 9669 69 31155 31164
intro 31165
mp 2413 31152 31166
intro 31167
intro 31168
gen 31169
gen 31170
gen 31171
mp 2420 31114 31172
intro 31173
= 59 163
imp 31175 89
all 31176
imp 31177 89
imp 912 899
imp 837 31179
all 31180
imp 31181 89
imp 2380 31182
imp 31183 89
imp 31184 89
imp 97 31185
imp 31186 89
= 55 127
imp 31188 89
all 31189
imp 31190 89
imp 1618 899
imp 912 31192
all 31193
imp 31194 89
imp 31191 31195
imp 31196 89
imp 31197 89
imp 2380 31198
imp 31199 89
= 59 1060
imp 31201 89
all 31202
imp 31203 89
= 59 18887
imp 31205 89
all 31206
imp 31207 89
imp 31204 31208
imp 25321 31209
imp 31200 31210
= 55 142
imp 31212 89
all 31213
imp 31214 89
imp 1523 899
imp 1618 31216
all 31217
imp 31218 89
imp 31215 31219
imp 31220 89
imp 31221 89
imp 31191 31222
imp 31223 89
= 59 6311
imp 31225 89
all 31226
imp 31227 89
imp 2358 31228
imp 2362 31229
imp 31224 31230
all 31231
imp 2340 1618
imp 1523 31233
all 31234
imp 31235 89
imp 2332 31236
imp 31237 89
imp 31238 89
imp 2336 31239
imp 31240 89
imp 2354 2362
imp 2358 31242
imp 31241 31243
all 31244
all 31245
spec 2369 1 5698
spec 2368 5 31247
spec 31246 51 31248
spec 31232 17 31249
spec 31211 1 31250
spec 2391 1 5698
spec 2390 5 31252
mp 2395 31253 5698
mp 31187 31251 31254
= 9688 70
spec 31176 17 5698
spec 31146 1 31147
refl 70
law 31259
subst 13124 70 9688 31258 31260
mp 31256 31257 31261
intro 31262
mp 31178 31255 31263
mp 2399 31264 5698
subst 881 6311 17 27540 31265
intro 31266
mp 2400 5698 31267
= 70 926
imp 31269 89
all 31270
imp 31271 89
imp 19559 31272
spec 1472 17 31161
spec 31273 5 31274
mp 912 31275 5698
intro 31276
mp 2401 31268 31277
intro 31278
intro 31279
gen 31280
gen 31281
gen 31282
mp 2408 31174 31283
intro 31284
spec 97 5 5698
mp 2380 5698 31286
spec 97 1 5698
mp 97 5698 31288
spec 2372 1 5698
spec 2371 51 31290
spec 25313 1 5698
mp 912 31292 5698
mp 837 31293 5698
mp 466 31291 31294
intro 31295
intro 31296
gen 31297
mp 2383 31289 31298
intro 31299
mp 2386 31287 31300
intro 31301
intro 31302
gen 31303
gen 31304
mp 2392 31285 31305
intro 31306
spec 92 5 5698
subst 2165 5 1 5698 31308
intro 31309
gen 31310
gen 31311
mp 2373 31307 31312
intro 31313
= 59 16667
imp 31315 89
all 31316
imp 31317 89
= 59 2548
imp 31319 89
all 31320
imp 31321 89
= 59 16683
imp 31323 89
all 31324
imp 31325 89
= 59 29971
imp 31327 89
all 31328
imp 31329 89
imp 31330 837
imp 31326 31331
all 31332
imp 31333 89
imp 31322 31334
imp 31335 89
imp 31336 89
imp 31318 31337
imp 31338 89
imp 31339 89
all 31340
= 59 23076
imp 31342 89
all 31343
imp 31344 89
imp 31345 2136
all 31346
imp 31347 89
imp 837 31348
imp 31349 89
imp 31350 89
imp 31326 31351
imp 31352 89
imp 31353 89
all 31354
imp 31355 89
spec 2307 16707 5698
spec 31356 14732 31357
= 70 6038
imp 31359 89
all 31360
imp 31361 89
= 498 2548
imp 31363 89
all 31364
imp 31365 89
= 498 16667
imp 31367 89
all 31368
imp 31369 89
mp 31336 5698 5698
intro 31371
intro 31372
mp 31338 5698 31373
intro 31374
dne 31375
mp 31333 5698 5698
intro 31377
intro 31378
mp 31335 31376 31379
intro 31380
dne 31381
spec 31332 17 31382
= 2350 2350
spec 31368 255 5698
refl 2350
law 31386
mp 31384 31385 31387
intro 31388
mp 31370 31383 31389
= 2031 2031
spec 31364 142 5698
refl 2031
law 31393
mp 31391 31392 31394
intro 31395
mp 31366 31390 31396
= 498 6884
imp 31398 89
all 31399
imp 31400 89
= 70 6884
imp 31402 89
all 31403
imp 31404 89
imp 2165 20073
imp 2213 31406
imp 881 28167
imp 25371 31408
all 31409
spec 2312 17 5698
spec 31410 5 31411
spec 31407 6038 31412
= 498 29971
imp 31414 89
all 31415
imp 31416 89
= 498 16683
imp 31418 89
all 31419
imp 31420 89
= 59 23034
imp 31422 89
all 31423
imp 31424 89
imp 31425 912
imp 31345 31426
= 70 29971
imp 31428 89
all 31429
imp 31430 89
all 31427
imp 31432 89
imp 31431 31433
= 70 16683
imp 31435 89
all 31436
imp 31437 89
imp 31434 89
imp 31439 89
imp 31438 31440
mp 31439 5698 5698
intro 31442
intro 31443
mp 31441 5698 31444
intro 31445
dne 31446
mp 31432 5698 5698
intro 31448
intro 31449
mp 31434 31447 31450
intro 31451
dne 31452
spec 31427 17 31453
mp 31421 31454 5698
mp 31417 31455 5698
mp 1423 31413 31456
= 59 7517
imp 31458 89
all 31459
imp 31460 89
* 14005 1
= 31462 1426
imp 31463 89
all 31464
imp 31465 89
imp 881 31466
* 14115 1
= 31468 2047
imp 31469 89
all 31470
imp 31471 89
imp 881 31472
all 31473
spec 2321 127 5698
spec 31474 1 31475
spec 31467 142 31476
imp 1834 2340
imp 766 31478
= 1428 653
imp 31480 89
all 31481
imp 31482 89
all 31479
imp 31484 89
imp 31483 31485
= 1428 405
imp 31487 89
all 31488
imp 31489 89
imp 31486 89
imp 31491 89
imp 31490 31492
mp 31491 5698 5698
intro 31494
intro 31495
mp 31493 5698 31496
intro 31497
dne 31498
mp 31484 5698 5698
intro 31500
intro 31501
mp 31486 31499 31502
intro 31503
dne 31504
spec 31479 1 31505
* 926 1
= 31507 16683
imp 31508 89
all 31509
imp 31510 89
imp 2271 89
imp 31466 881
imp 20442 31513
imp 10849 89
imp 31472 881
imp 31515 31516
all 31517
spec 2327 127 5698
spec 31518 1 31519
spec 31514 653 31520
mp 31512 31521 5698
= 1 926
refl 498
law 31524
subst 31523 498 5 5698 31525
mp 31438 5698 5698
intro 31527
intro 31528
mp 31441 5698 31529
intro 31530
dne 31531
subst 31345 5 498 31526 31532
mp 31511 31522 31533
mp 1834 31506 31534
= 31507 29971
imp 31536 89
all 31537
imp 31538 89
spec 31514 255 31520
mp 31512 31540 5698
mp 31431 5698 5698
intro 31542
intro 31543
mp 31434 31447 31544
intro 31545
dne 31546
subst 31425 5 498 31526 31547
mp 31539 31541 31548
mp 2340 31535 31549
mp 1523 31477 31550
subst 31461 498 5 5698 31551
mp 31405 31457 31552
mp 31401 5698 31553
intro 31554
gen 31555
mp 2164 31397 31556
intro 31557
dne 31558
mp 31362 5698 31559
intro 31560
gen 31561
mp 31341 31358 31562
intro 31563
dne 31564
mp 2362 5698 31565
intro 31566
= 1 2033
= 2677 0
spec 49 17 5698
subst 31569 0 5 14337 31570
refl 9669
law 31572
subst 31568 9669 0 31571 31573
spec 102 1 5698
subst 881 0 9669 31574 31575
mp 2362 5698 31576
intro 31577
mp 4104 31567 31578
intro 31579
dne 31580
intro 31581
intro 31582
intro 31583
gen 31584
gen 31585
gen 31586
gen 31587
gen 31588
mp 2370 31314 31589
intro 31590
spec 1421 1 5698
spec 213 127 5698
mp 31512 31593 5698
= 163 17
* 163 208
= 31596 235
* 161 208
* 127 208
= 31598 31599
= 161 127
imp 31600 31601
* 2067 208
= 31603 236
= 2067 5
imp 31604 31605
all 31606
spec 244 163 5698
spec 31607 17 31608
spec 31602 1 31609
* 161 1
= 31611 498
* 161 255
= 31613 1
* 1060 5
= 11811 1
spec 18904 17 18905
subst 31616 161 2031 31617 5698
* 5 6038
= 1 11811
* 6038 5
* 6884 17
= 31622 1
* 127 16707
* 142 2350
= 31625 1
* 14732 142
* 2031 1
* 17 928
= 31628 31629
spec 9714 127 9715
spec 31630 142 31631
* 163 142
= 31613 9658
refl 31633
law 31635
subst 31634 163 14732 14746 31636
= 1 31613
* 142 70
= 31611 31639
* 1426 1
* 255 59
= 31641 31642
all 31643
spec 86 127 5698
spec 31644 5 31645
spec 31640 142 31646
subst 31638 31633 31624 31647 31636
subst 31626 31633 31627 31637 31648
subst 31626 31627 31619 31632 31649
* 127 926
* 142 14005
= 31652 928
refl 31651
law 31654
subst 31653 926 16707 18906 31655
* 6884 1
* 142 1428
= 31657 31658
spec 31644 142 31645
spec 31659 5 31660
subst 31623 31651 31624 31656 31661
subst 31623 31624 31619 31650 31662
= 11811 9688
spec 18904 127 18905
refl 31615
law 31666
subst 31664 1060 6038 31665 31667
subst 31616 31621 31619 31663 31668
subst 31620 31615 31619 31669 31667
subst 31614 31627 31619 31632 31637
subst 31614 31619 31615 31670 31671
subst 31614 31615 2031 31618 31672
subst 31612 142 208 5698 31673
mp 31597 31610 31674
mp 31595 5698 31675
intro 31676
gen 31677
mp 25468 31594 31678
intro 31679
dne 31680
mp 878 31592 31681
intro 31682
mp 1423 5698 31683
intro 31684
gen 31685
mp 2317 5698 31686
intro 31687
dne 31688
intro 31689
intro 31690
gen 31691
gen 31692
gen 31693
mp 2328 31591 31694
intro 31695
* 1060 1
= 31697 161
imp 31698 89
all 31699
imp 31700 89
spec 31699 1 5698
= 31615 1
* 127 70
* 142 163
= 31705 928
refl 31704
law 31707
subst 31706 70 5 5698 31708
* 1 2033
= 1 31705
= 31705 1
* 127 9688
* 142 14732
= 31714 1
* 1 1094
* 5 1060
= 31717 59
spec 14744 17 14745
refl 31716
law 31720
subst 31718 1094 2033 31719 31721
* 2677 17
* 16707 1
* 5 928
= 31724 31725
spec 85 127 9673
spec 31726 17 31727
* 498 17
* 926 127
= 31730 2677
spec 14744 1 14745
refl 31729
law 31733
subst 31731 498 2677 31732 31734
= 1 31730
* 142 59
= 31507 31737
spec 31644 1 31645
spec 31738 17 31739
subst 31736 31729 31713 31740 31734
subst 31715 31729 31723 31735 31741
subst 31715 31723 31716 31728 31742
subst 31715 31716 31710 31722 31743
subst 31706 70 9688 31258 31708
subst 31712 31713 31710 31744 31745
subst 31711 31704 31710 31746 31708
* 2033 1
= 31621 1
* 17 2677
= 31624 1
* 9688 127
* 14732 1
* 5 498
= 31753 31754
spec 85 17 9673
spec 31755 127 31756
* 70 127
= 31633 14743
refl 31758
law 31760
subst 31759 70 9688 31258 31761
= 1 31633
all 31738
spec 86 17 5698
spec 31764 1 31765
spec 9713 127 31766
subst 31763 31758 31750 31767 31761
subst 31751 31758 31752 31762 31768
subst 31751 31752 31710 31757 31769
* 17 498
= 31651 498
refl 31771
law 31773
subst 31772 498 2677 31732 31774
* 6038 1
* 127 928
= 31776 31777
spec 31764 127 31765
spec 31778 1 31779
subst 31749 31771 31750 31775 31780
subst 31749 31750 31710 31770 31781
= 31615 64
refl 2314
law 31784
subst 31783 1094 2033 31719 31785
subst 31703 31748 31710 31782 31786
subst 31703 31710 31704 31747 31787
subst 31703 31704 163 31709 31788
mp 2315 31702 31789
intro 31790
mp 31701 5698 31791
intro 31792
gen 31793
mp 880 5698 31794
intro 31795
dne 31796
intro 31797
gen 31798
gen 31799
gen 31800
mp 2322 31696 31801
intro 31802
= 1428 127
imp 31804 89
all 31805
imp 31806 89
= 31737 17
spec 31805 59 5698
* 255 69
= 31810 1
* 14005 5
= 31812 1
= 31812 64
refl 31507
law 31815
subst 31814 926 127 5698 31816
subst 31813 498 17 5698 31817
= 1 31812
* 255 70
= 31462 31820
* 2047 1
* 653 59
= 31822 31823
all 31824
spec 86 142 5698
spec 31825 5 31826
spec 31821 1 31827
subst 31819 31507 31737 31828 31816
subst 31811 31507 17 31818 31829
mp 31808 31809 31830
intro 31831
mp 31807 5698 31832
intro 31833
gen 31834
mp 1422 5698 31835
intro 31836
dne 31837
mp 25362 5698 31838
intro 31839
gen 31840
mp 1422 5698 31841
intro 31842
dne 31843
intro 31844
intro 31845
gen 31846
gen 31847
gen 31848
mp 2313 31803 31849
intro 31850
imp 1523 2136
all 31852
imp 31853 89
imp 837 31854
imp 31855 89
imp 31856 89
imp 1618 31857
imp 31858 89
imp 31859 89
all 31860
imp 31861 89
imp 14088 31862
= 25 142
imp 31864 89
all 31865
imp 31866 89
imp 31867 2302
all 31868
spec 2305 5 5698
spec 31869 5 31870
spec 31863 1 31871
mp 13978 31872 14026
gen 31873
gen 31874
mp 2308 31851 31875
intro 31876
= 25 276
imp 31878 89
all 31879
imp 31880 89
imp 31881 2302
all 31882
all 31883
imp 2305 31884
all 31885
= 25 0
imp 31887 89
all 31888
imp 31889 89
imp 31890 2302
all 31891
all 31892
ind 2305
imp 912 2089
all 31895
imp 31896 89
imp 92 31897
imp 31898 89
imp 31899 89
imp 837 31900
imp 31901 89
spec 2300 1 5698
imp 13891 89
all 31904
imp 31905 89
imp 912 912
imp 837 31907
all 31908
imp 31909 89
imp 31906 31910
imp 31911 89
imp 31912 89
imp 881 31913
imp 31914 89
spec 2087 5 5698
mp 31890 31916 5698
subst 913 5 0 31917 6309
spec 2097 1 5698
subst 31915 0 5 31918 31919
mp 31902 31903 31920
intro 31921
intro 31922
gen 31923
gen 31924
mp 31893 31894 31925
imp 1084 839
= 2101 17
imp 31928 89
all 31929
imp 31930 89
imp 31931 89
imp 1129 31932
imp 31933 89
imp 1089 31934
imp 31935 89
imp 31927 31936
imp 31937 89
imp 31938 89
all 31939
spec 2133 5 16344
imp 2293 89
all 31942
imp 31943 89
imp 2239 89
all 31945
= 25 255
imp 31947 89
all 31948
imp 31949 89
imp 31950 2302
= 25 653
imp 31952 89
all 31953
imp 31954 89
imp 31955 2302
all 31956
spec 31957 1 5698
spec 31951 17 31958
= 7 253
imp 31960 89
all 31961
imp 31962 89
spec 1475 127 20870
= 128 253
imp 31965 89
all 31966
imp 31967 89
spec 28003 276 28005
mp 31935 5698 5698
intro 31970
intro 31971
mp 31937 5698 31972
intro 31973
dne 31974
mp 1089 31975 20408
mp 1129 5698 5698
intro 31977
intro 31978
mp 31933 31976 31979
intro 31980
dne 31981
mp 1129 31969 31982
mp 31968 31983 5698
mp 31963 31964 31984
mp 1519 31959 31985
imp 2340 2223
all 31987
imp 31988 89
imp 1618 31989
imp 31990 89
imp 31991 89
imp 1523 31992
imp 31993 89
imp 31994 89
all 31995
imp 31996 89
spec 31995 1 5698
= 17 127
imp 3543 31999
+ 1428 127
= 32001 142
imp 32002 89
all 32003
imp 32004 89
imp 32005 89
imp 1059 32006
imp 32007 89
imp 3549 32008
imp 32009 89
imp 32000 32010
imp 32011 89
imp 2340 837
imp 1618 32013
all 32014
imp 32015 89
imp 1523 32016
imp 32017 89
imp 32018 89
imp 912 32019
imp 32020 89
imp 32021 31994
imp 32012 32022
imp 10849 20342
= 19966 255
imp 32025 89
all 32026
imp 32027 89
imp 32028 89
imp 1705 32029
imp 32030 89
imp 19965 32031
imp 32032 89
imp 32024 32033
imp 32034 89
imp 1834 837
imp 912 32036
all 32037
imp 32038 89
imp 2340 32039
imp 32040 89
imp 32041 89
imp 837 32042
imp 32043 89
imp 1834 32013
all 32045
imp 32046 89
imp 1523 32047
imp 32048 89
imp 32049 89
imp 2340 32050
imp 32051 89
imp 32044 32052
imp 32035 32053
all 32054
imp 10986 2272
= 20014 127
imp 32057 89
all 32058
imp 32059 89
imp 32060 89
imp 2633 32061
imp 32062 89
imp 20013 32063
imp 32064 89
imp 32056 32065
imp 32066 89
imp 766 837
imp 912 32068
all 32069
imp 32070 89
imp 1834 32071
imp 32072 89
imp 32073 89
imp 837 32074
imp 32075 89
imp 766 2145
all 32077
imp 32078 89
imp 912 32079
imp 32080 89
imp 32081 89
imp 1834 32082
imp 32083 89
imp 32076 32084
imp 32067 32085
all 32086
all 32087
spec 2298 127 5698
spec 32088 17 32089
spec 32055 5 32090
spec 32023 1 32091
mp 2285 32092 5698
mp 2239 32093 5698
mp 2293 31998 32094
intro 32095
mp 31997 5698 32096
intro 32097
gen 32098
mp 31946 31986 32099
intro 32100
dne 32101
mp 31944 5698 32102
intro 32103
gen 32104
mp 31940 31941 32105
intro 32106
dne 32107
mp 2302 5698 32108
intro 32109
subst 31915 0 5 14337 31919
mp 31902 31903 32111
intro 32112
mp 2302 5698 32113
intro 32114
mp 4104 32110 32115
intro 32116
dne 32117
intro 32118
gen 32119
gen 32120
intro 32121
gen 32122
mp 31886 31926 32123
mp 2306 31877 32124
intro 32125
imp 1523 32013
all 32127
imp 32128 89
imp 1523 32129
imp 32130 89
imp 32131 89
imp 1618 32132
imp 32133 89
imp 32134 31994
imp 2340 2136
all 32136
imp 32137 89
imp 837 32138
imp 32139 89
imp 32140 89
imp 1523 32141
imp 32142 89
imp 912 32013
all 32144
imp 32145 89
imp 1523 32146
imp 32147 89
imp 32148 89
imp 837 32149
imp 32150 89
imp 32143 32151
all 32152
spec 2156 17 5698
spec 32153 127 32154
spec 32135 1 32155
= 1995 1429
imp 32157 89
all 32158
imp 32159 89
imp 32160 89
all 32161
imp 32162 89
= 18127 20471
imp 32164 89
all 32165
imp 32166 89
imp 32167 89
all 32168
imp 32169 89
imp 32021 32134
imp 32170 32171
= 20534 18455
imp 32173 89
all 32174
imp 32175 89
imp 32176 89
all 32177
imp 32178 89
imp 1523 32036
all 32180
imp 32181 89
imp 2340 32182
imp 32183 89
imp 32184 89
imp 1618 32185
imp 32186 89
imp 32187 32044
imp 32179 32188
all 32189
= 27424 18347
imp 32191 89
all 32192
imp 32193 89
imp 32194 89
all 32195
imp 32196 89
imp 1618 32068
all 32198
imp 32199 89
imp 1834 32200
imp 32201 89
imp 32202 89
imp 912 32203
imp 32204 89
imp 32205 32076
imp 32197 32206
all 32207
all 32208
spec 2244 127 5698
spec 32209 5 32210
spec 32190 17 32211
spec 32172 1 32212
imp 3543 2099
= 3563 142
imp 32215 89
all 32216
imp 32217 89
imp 32218 89
imp 994 32219
imp 32220 89
imp 3549 32221
imp 32222 89
imp 32214 32223
imp 32224 89
= 20558 20471
imp 32226 89
all 32227
imp 32228 89
imp 32229 89
all 32230
imp 32231 89
imp 32225 32232
spec 16328 127 16329
spec 32233 5 32234
mp 2285 32235 5698
mp 32163 32213 32236
mp 2239 32237 5698
mp 2231 32156 32238
intro 32239
intro 32240
gen 32241
gen 32242
gen 32243
gen 32244
mp 2299 32126 32245
intro 32246
imp 1119 89
all 32248
spec 25422 5 25423
= 2188 19841
imp 32251 89
all 32252
imp 32253 89
imp 32254 89
all 32255
imp 32256 89
spec 32255 1 5698
+ 127 20158
= 20849 32259
spec 2261 0 5698
= 2176 1
+ 163 17
= 32263 1
+ 142 25153
= 1 32265
= 32265 1
= 32265 143
refl 32259
law 32269
subst 32268 20158 0 25180 32270
subst 32267 14920 127 14926 32271
subst 32266 32259 127 32272 32270
= 162 255
imp 32274 89
imp 994 32275
imp 32276 89
imp 32277 89
all 32278
imp 32279 89
imp 1515 32280
imp 32281 89
imp 20129 32282
imp 32283 89
imp 2271 2911
= 19877 255
imp 32286 89
all 32287
imp 32288 89
imp 32289 89
imp 1093 32290
imp 32291 89
imp 1515 32292
imp 32293 89
imp 32285 32294
imp 32295 89
imp 32296 1109
imp 32284 32297
imp 3543 492
= 14006 653
imp 32300 89
imp 1756 32301
imp 32302 89
imp 32303 89
all 32304
imp 32305 89
imp 3549 32306
imp 32307 89
imp 32299 32308
imp 32309 89
imp 3543 3810
= 3563 653
imp 32312 89
all 32313
imp 32314 89
imp 32315 89
imp 994 32316
imp 32317 89
imp 3549 32318
imp 32319 89
imp 32311 32320
imp 32321 89
imp 32322 1067
imp 32310 32323
all 32324
= 1095 405
imp 32326 89
imp 1093 32327
imp 32328 89
imp 32329 89
all 32330
imp 32331 89
imp 1089 32332
imp 32333 89
imp 1085 32334
imp 32335 89
imp 1084 3216
= 2101 405
imp 32338 89
all 32339
imp 32340 89
imp 32341 89
imp 1129 32342
imp 32343 89
imp 1089 32344
imp 32345 89
imp 32337 32346
imp 32347 89
= 1130 653
imp 32348 32349
imp 32336 32350
all 32351
all 32352
spec 2257 127 5698
spec 32353 17 32354
spec 32325 1 32355
spec 32298 5 32356
mp 1119 32357 5698
mp 3599 32358 5698
subst 32264 127 32259 32273 32359
+ 9688 5
= 1 32263
= 32263 42
refl 2119
law 32364
subst 32363 70 9688 31258 32365
subst 32362 2119 32361 32366 32365
+ 5 9688
spec 15777 9688 15778
= 2176 25
refl 20849
law 32371
subst 32370 70 9688 31258 32372
subst 32262 32368 32361 32369 32373
subst 32262 32361 2119 32367 32374
subst 32262 2119 32259 32360 32375
mp 32260 32261 32376
intro 32377
mp 2263 32258 32378
intro 32379
mp 32257 5698 32380
intro 32381
gen 32382
mp 32249 32250 32383
intro 32384
dne 32385
intro 32386
gen 32387
gen 32388
gen 32389
mp 2270 32247 32390
intro 32391
imp 2271 1084
= 13948 255
imp 32394 89
imp 994 32395
imp 32396 89
imp 32397 89
all 32398
imp 32399 89
imp 1515 32400
imp 32401 89
imp 32393 32402
imp 32403 89
imp 32296 1099
imp 32404 32405
imp 1515 32406
imp 32322 1070
imp 32310 32408
imp 3549 32409
all 32410
imp 32349 89
imp 1129 32412
imp 32413 89
imp 32348 32414
imp 32336 32415
imp 1089 32416
all 32417
all 32418
spec 2251 127 5698
spec 32419 17 32420
spec 32411 5 32421
spec 32407 1 32422
mp 1089 32423 20408
mp 1106 32424 5698
mp 2112 32425 5698
mp 1131 5698 5698
intro 32427
intro 32428
mp 1133 32426 32429
intro 32430
dne 32431
mp 1131 5698 32432
intro 32433
= 1583 1
spec 3 1 5698
= 1583 13
= 1094 9688
subst 32438 17 0 5698 31154
subst 14030 3526 0 20801 32439
refl 1130
law 32441
subst 32437 69 0 32440 32442
subst 32435 2 1 32436 32443
subst 32435 1 127 20419 32444
mp 1131 5698 32445
intro 32446
mp 2323 32434 32447
intro 32448
dne 32449
intro 32450
intro 32451
gen 32452
gen 32453
gen 32454
gen 32455
mp 2258 32392 32456
intro 32457
mp 1103 5698 5698
intro 32459
intro 32460
mp 1105 5698 32461
intro 32462
dne 32463
mp 1089 32464 5698
= 1583 142
imp 32466 89
imp 957 32467
imp 32468 89
+ 3282 1
= 32470 653
imp 32471 89
imp 1756 32472
imp 32473 89
imp 2272 89
imp 17673 32475
+ 1060 5
= 32477 255
imp 32478 89
imp 1632 32479
imp 32480 89
+ 3282 17
= 32482 653
imp 32483 89
imp 20453 32484
imp 32485 89
imp 20217 20262
imp 32486 32487
= 254 405
imp 32489 89
all 32490
imp 32491 89
+ 8135 127
= 32493 405
imp 32494 89
imp 32492 32495
imp 32496 89
= 255 5
imp 32498 28241
imp 32499 89
imp 20237 32500
imp 32497 32501
all 32502
+ 3289 17
= 32504 412
imp 32505 89
imp 20248 32506
imp 32507 89
= 653 5
imp 32509 1073
imp 32510 89
imp 20259 32511
imp 32508 32512
all 32513
all 32514
spec 20285 127 20301
spec 32515 5 32516
spec 32503 1 32517
spec 32488 17 32518
mp 32481 32519 5698
mp 20192 32520 5698
mp 2272 5698 5698
intro 32522
intro 32523
mp 32476 32521 32524
intro 32525
dne 32526
subst 32474 5 17 32527 5698
intro 32528
mp 20192 32529 20317
mp 1065 5698 32530
intro 32531
gen 32532
mp 20185 5698 32533
intro 32534
dne 32535
intro 32536
mp 20186 32537 20331
intro 32538
mp 957 32539 20339
intro 32540
mp 1515 20352 5698
mp 20189 32541 32542
intro 32543
mp 1096 5698 5698
intro 32545
intro 32546
mp 1098 5698 32547
intro 32548
dne 32549
mp 1096 32544 32550
intro 32551
mp 1093 5698 5698
intro 32553
intro 32554
mp 1098 5698 32555
intro 32556
dne 32557
mp 1093 32552 32558
intro 32559
mp 1099 32560 5698
mp 32469 5698 32561
intro 32562
gen 32563
mp 1101 32465 32564
intro 32565
dne 32566
intro 32567
intro 32568
intro 32569
gen 32570
gen 32571
gen 32572
gen 32573
mp 2252 32458 32574
intro 32575
spec 2186 1 5698
spec 2185 5 32577
= 3633 19627
imp 32579 89
all 32580
imp 32581 89
imp 32582 89
all 32583
imp 32584 89
+ 142 70
= 19626 32586
imp 32587 89
all 32588
imp 32589 89
imp 32590 89
all 32591
imp 32592 89
= 19804 16357
imp 32594 89
all 32595
imp 32596 89
imp 32597 89
all 32598
imp 32599 89
= 19674 3516
imp 32601 89
all 32602
imp 32603 89
imp 32604 89
all 32605
imp 32606 89
= 19804 3516
imp 32608 89
all 32609
imp 32610 89
imp 32611 89
all 32612
imp 32613 89
imp 32607 32614
imp 32600 32615
= 2841 2198
imp 32617 89
all 32618
imp 32619 89
imp 32620 89
all 32621
imp 32622 89
imp 2196 19828
imp 32623 32624
all 32625
spec 2015 1 5698
spec 2014 5 32627
spec 32626 17 32628
spec 32616 0 32629
imp 32607 16364
spec 2208 1 5698
spec 2207 17 32632
spec 32631 5 32633
= 70 255
imp 32635 89
all 32636
imp 32637 89
imp 20470 32607
imp 32638 32639
= 498 653
imp 32641 89
all 32642
imp 32643 89
imp 20573 2196
imp 32644 32645
all 32646
spec 2218 1 5698
spec 2217 127 32648
spec 32647 17 32649
spec 32640 5 32650
mp 2228 5698 5698
intro 32652
intro 32653
mp 2230 5698 32654
intro 32655
dne 32656
mp 1618 5698 5698
intro 32658
intro 32659
mp 2227 32657 32660
intro 32661
dne 32662
mp 1618 32651 32663
mp 1994 32664 5698
mp 3641 32634 32665
mp 32593 32630 32666
spec 2221 1 5698
spec 2220 17 32668
mp 912 5698 5698
intro 32670
intro 32671
mp 2230 5698 32672
intro 32673
dne 32674
mp 912 32669 32675
mp 32585 32667 32676
mp 19634 32578 32677
mp 837 5698 32678
mp 1618 5698 32663
imp 2340 912
imp 1523 32681
all 32682
imp 32683 89
imp 32638 32684
imp 32685 89
imp 32686 89
imp 19559 32687
mp 32686 5698 5698
intro 32689
intro 32690
mp 32688 5698 32691
intro 32692
dne 32693
mp 32683 5698 5698
intro 32695
intro 32696
mp 32685 32694 32697
intro 32698
dne 32699
spec 32682 1 32700
+ 255 69
= 32702 19627
imp 32703 89
all 32704
imp 32705 89
imp 32706 89
all 32707
imp 32708 89
spec 2185 127 32577
= 32702 32586
imp 32711 89
all 32712
imp 32713 89
imp 32714 89
all 32715
imp 32716 89
+ 653 163
= 32718 16357
imp 32719 89
all 32720
imp 32721 89
imp 32722 89
all 32723
imp 32724 89
= 32718 3516
imp 32726 89
all 32727
imp 32728 89
imp 32729 89
all 32730
imp 32731 89
imp 32607 32732
imp 32725 32733
+ 405 926
= 32735 2198
imp 32736 89
all 32737
imp 32738 89
imp 32739 89
all 32740
imp 32741 89
= 32735 2189
imp 32743 89
all 32744
imp 32745 89
imp 32746 89
all 32747
imp 32748 89
imp 2196 32749
imp 32742 32750
all 32751
spec 2014 127 32627
spec 32752 17 32753
spec 32734 0 32754
= 3633 20708
imp 32756 89
all 32757
imp 32758 89
imp 32759 89
all 32760
imp 32761 89
spec 32631 127 32633
= 70 653
imp 32764 89
all 32765
imp 32766 89
imp 20541 32607
imp 32767 32768
= 498 405
imp 32770 89
all 32771
imp 32772 89
imp 18363 2196
imp 32773 32774
all 32775
spec 2217 142 32648
spec 32776 17 32777
spec 32769 127 32778
mp 1523 32779 5698
imp 20493 20528
spec 20591 127 20592
spec 32781 17 32782
mp 2057 32783 5698
mp 32170 32780 32784
mp 32762 32763 32785
mp 32717 32755 32786
mp 912 32669 5698
mp 32585 32787 32788
mp 32709 32710 32789
mp 1618 32701 32790
mp 1523 32791 5698
intro 32792
intro 32793
gen 32794
mp 2233 32680 32795
intro 32796
mp 2236 32679 32797
intro 32798
intro 32799
intro 32800
gen 32801
gen 32802
gen 32803
gen 32804
mp 2245 32576 32805
intro 32806
= 2188 2842
imp 32808 89
all 32809
imp 32810 89
imp 32811 89
all 32812
imp 32813 89
+ 17 25153
= 32815 2177
imp 32816 89
all 32817
imp 32818 89
spec 32812 0 5698
= 20848 19627
spec 32817 1 5698
= 32815 1
= 163 1
+ 0 163
= 1 32825
= 32825 1
+ 0 9688
spec 3 9688 5698
= 32825 2
refl 19627
law 32831
subst 32830 70 9688 31258 32832
subst 32827 32828 9688 32829 32833
subst 32826 19627 9688 32834 32832
subst 32824 9688 19627 32835 31258
subst 13124 70 5 5698 31260
subst 1072 70 19627 32836 32837
= 32815 25
refl 20848
law 32840
subst 32839 20158 0 25180 32841
subst 32823 14571 5 15787 32842
subst 32823 5 19627 32838 32843
mp 32821 32822 32844
intro 32845
mp 32819 32820 32846
intro 32847
mp 32814 5698 32848
intro 32849
gen 32850
mp 880 5698 32851
intro 32852
dne 32853
intro 32854
gen 32855
gen 32856
mp 2222 32807 32857
intro 32858
= 20534 19992
imp 32860 89
all 32861
imp 32862 89
imp 32863 89
all 32864
imp 32865 89
+ 255 3233
= 27221 32867
imp 32868 89
all 32869
imp 32870 89
imp 32871 89
all 32872
imp 32873 89
* 405 1094
+ 255 32875
= 32876 19992
imp 32877 89
all 32878
imp 32879 89
spec 32872 69 5698
* 653 69
+ 142 32882
* 653 70
+ 127 32884
= 32883 32885
spec 32878 70 5698
= 32876 1
* 14115 5
+ 142 32889
* 8828 17
+ 255 32891
= 32892 1
+ 127 31468
* 8828 5
+ 142 32895
= 32896 1
* 1 18220
+ 32898 127
* 405 163
+ 142 32900
= 1 32901
= 32901 1
+ 127 32898
spec 14914 32898 14915
= 32901 143
= 32900 1
* 653 9688
* 405 14732
= 32909 1
* 1 14115
* 5 8828
= 32912 59
spec 9680 17 9681
refl 32911
law 32915
subst 32913 14115 18220 32914 32916
* 9733 17
spec 9737 17 9738
* 2049 17
* 9741 127
= 32921 2677
refl 32920
law 32923
subst 32922 2049 9733 9744 32924
= 1 32921
spec 9751 17 9757
subst 32926 32920 32908 32927 32924
subst 32910 32920 32918 32925 32928
subst 32910 32918 32911 32919 32929
subst 32910 32911 32898 32917 32930
= 32900 3011
refl 32884
law 32933
subst 32932 70 9688 31258 32934
subst 32907 32908 32898 32931 32935
refl 32885
law 32937
subst 32906 32884 32898 32936 32938
subst 32903 32904 32899 32905 32939
subst 32902 32885 32899 32940 32938
= 32896 143
= 32895 1
* 18220 1
* 18582 5
= 32945 1
* 17 9733
* 127 2510
= 32948 1
* 9688 653
spec 31755 653 31756
* 70 653
* 163 405
= 32953 9679
refl 32952
law 32955
subst 32954 70 9688 31258 32956
= 1 32953
spec 9713 653 31766
subst 32958 32952 32947 32959 32956
subst 32949 32952 32950 32957 32960
subst 32949 32950 32898 32951 32961
* 17 2049
* 127 9741
= 32964 498
refl 32963
law 32966
subst 32965 2049 9733 9744 32967
* 18582 1
* 127 3011
= 32969 32970
spec 31764 653 31765
spec 32971 1 32972
subst 32946 32963 32947 32968 32973
subst 32946 32947 32898 32962 32974
= 32895 64
refl 31468
law 32977
subst 32976 14115 18220 32914 32978
subst 32943 32944 32898 32975 32979
refl 32894
law 32981
subst 32942 31468 32898 32980 32982
subst 32897 32904 32899 32905 32983
subst 32897 32899 32885 32941 32984
+ 142 64
= 18127 32986
= 1 8828
refl 14115
law 32989
subst 32988 14115 255 5698 32990
subst 32987 255 14115 32991 18171
subst 18165 32894 32885 32985 32992
subst 18266 1987 32885 32993 5698
+ 255 9688
= 32892 32995
refl 32890
law 32997
subst 32996 14115 255 5698 32998
subst 32893 1986 32885 32994 32999
* 5 18220
+ 33001 142
= 1 32892
+ 142 33001
spec 18237 33001 18238
= 32892 14000
= 32891 1
* 18220 5
* 18582 17
= 33009 1
* 17 2584
* 127 9660
= 33012 1
* 9669 653
= 31748 31771
spec 9714 17 9715
spec 33015 653 33016
* 69 653
* 1094 405
= 33019 9679
refl 33018
law 33021
subst 33020 69 9669 31148 33022
= 1 33019
= 2314 31704
spec 31764 5 31765
spec 33025 653 33026
subst 33024 33018 33011 33027 33022
subst 33013 33018 33014 33023 33028
subst 33013 33014 33001 33017 33029
* 17 2047
* 405 17
* 127 33032
= 33033 498
spec 9680 5 9681
refl 33031
law 33036
subst 33034 2047 2584 33035 33037
spec 32971 5 32972
subst 33010 33031 33011 33038 33039
subst 33010 33011 33001 33030 33040
= 32891 9688
refl 32889
law 33043
subst 33042 14115 18220 32914 33044
subst 33007 33008 33001 33041 33045
subst 33006 32889 33001 33046 32998
subst 32893 33004 33002 33005 33047
subst 33003 32890 33002 33048 32998
= 32876 14000
= 32875 1
* 653 9669
* 405 2033
= 33053 1
* 5 14115
* 17 8828
= 33056 70
refl 33055
law 33058
subst 33057 14115 18220 32914 33059
* 2584 17
spec 9768 17 9769
* 2047 17
* 33032 127
= 33064 2677
refl 33063
law 33066
subst 33065 2047 2584 33035 33067
= 1 33064
* 33032 1
* 405 70
= 33070 33071
spec 9755 5 9756
spec 33072 17 33073
subst 33069 33063 33052 33074 33067
subst 33054 33063 33061 33068 33075
subst 33054 33061 33055 33062 33076
subst 33054 33055 33001 33060 33077
= 32875 3011
refl 32882
law 33080
subst 33079 69 9669 31148 33081
subst 33051 33052 33001 33078 33082
refl 32883
law 33084
subst 33050 32882 33001 33083 33085
subst 32888 33004 33002 33005 33086
subst 32888 33002 32890 33049 33087
subst 32888 32890 32885 33000 33088
mp 32886 32887 33089
intro 33090
mp 32880 32881 33091
intro 33092
mp 32874 5698 33093
intro 33094
gen 33095
mp 1990 5698 33096
intro 33097
dne 33098
mp 32866 5698 33099
intro 33100
gen 33101
mp 1993 5698 33102
intro 33103
dne 33104
mp 19707 5698 33105
intro 33106
gen 33107
mp 2212 5698 33108
intro 33109
dne 33110
intro 33111
intro 33112
gen 33113
gen 33114
gen 33115
gen 33116
mp 2219 32859 33117
intro 33118
spec 32168 1 5698
= 2189 2188
spec 32158 5 5698
+ 142 14005
= 1 33123
refl 2188
law 33125
subst 33124 2188 2189 5698 33126
mp 33121 33122 33127
intro 33128
mp 32160 33120 33129
intro 33130
mp 32170 5698 33131
intro 33132
gen 33133
mp 2192 5698 33134
intro 33135
dne 33136
mp 32163 5698 33137
intro 33138
gen 33139
mp 2195 5698 33140
intro 33141
dne 33142
intro 33143
gen 33144
gen 33145
gen 33146
mp 2209 33119 33147
intro 33148
+ 127 161
= 928 33150
imp 33151 89
all 33152
imp 33153 89
= 928 161
imp 33155 89
all 33156
imp 33157 89
= 1428 18193
imp 33159 89
all 33160
imp 33161 89
= 1428 142
imp 33163 89
all 33164
imp 33165 89
imp 33162 33166
imp 28167 33167
= 2049 18
imp 33169 89
all 33170
imp 33171 89
= 2049 17
imp 33173 89
all 33174
imp 33175 89
imp 33172 33176
imp 28208 33177
all 33178
spec 2174 127 5698
spec 33179 17 33180
spec 33168 163 33181
= 163 163
spec 33156 5 5698
refl 163
law 33185
mp 33183 33184 33186
intro 33187
mp 33158 33182 33188
= 498 2176
spec 33152 1 5698
= 926 1
= 1 33150
refl 2176
law 33194
subst 33193 2176 2177 5698 33195
+ 0 926
= 1 33197
= 33197 1
+ 0 2677
spec 3 2677 5698
= 33197 2
refl 2177
law 33203
subst 33202 498 2677 31732 33204
subst 33199 33200 2677 33201 33205
subst 33198 2177 2677 33206 33204
subst 33192 2677 2177 33207 31732
subst 33192 2177 2176 33196 33208
mp 33190 33191 33209
intro 33210
mp 33154 33189 33211
mp 2213 5698 33212
intro 33213
gen 33214
mp 2180 5698 33215
intro 33216
dne 33217
mp 1423 5698 33218
intro 33219
gen 33220
mp 2183 5698 33221
intro 33222
dne 33223
intro 33224
gen 33225
gen 33226
mp 2187 33149 33227
intro 33228
= 498 28004
imp 33230 89
all 33231
imp 33232 89
= 928 18
imp 33234 89
all 33235
imp 33236 89
imp 33237 20073
imp 25362 33238
= 1428 18
imp 33240 89
all 33241
imp 33242 89
imp 33243 28167
imp 25371 33244
all 33245
spec 2169 17 5698
spec 33246 1 33247
spec 33239 5 33248
mp 2165 33249 5698
spec 15777 1 15778
subst 20073 8 13 33251 5698
mp 33233 33250 33252
intro 33253
intro 33254
gen 33255
gen 33256
gen 33257
mp 2175 33229 33258
intro 33259
= 928 2798
imp 33261 89
all 33262
+ 17917 1
= 33264 142
imp 33265 89
all 33266
imp 33267 89
spec 102 142 5698
subst 28208 0 17 13876 33269
intro 33270
= 128 0
imp 33272 89
all 33273
imp 33274 89
spec 2087 17 5698
+ 0 142
= 18190 33277
imp 33278 89
all 33279
imp 33280 89
+ 0 5
= 18194 33282
imp 33283 89
all 33284
imp 33285 89
= 143 0
imp 33287 89
all 33288
imp 33289 89
imp 33286 33290
+ 1600 1
= 33292 18
imp 33293 89
all 33294
imp 33295 89
= 14000 17
imp 33297 89
all 33298
imp 33299 89
imp 33296 33300
all 33301
spec 181 17 5698
spec 33302 0 33303
spec 33291 127 33304
= 33264 33277
imp 33306 89
all 33307
imp 33308 89
= 18190 17917
imp 33310 89
all 33311
imp 33312 89
= 28101 17942
imp 33314 89
all 33315
imp 33316 89
+ 17942 1
= 33318 5
imp 33319 89
all 33320
imp 33321 89
imp 33322 28113
imp 33317 33323
+ 0 127
spec 28128 2798 28129
spec 33324 33325 33326
= 2779 2798
= 18180 1
imp 33329 28113
spec 125 2779 5698
spec 33330 2798 33331
= 1 17917
refl 2798
law 33334
subst 33333 2798 2779 18209 33335
mp 33328 33332 33336
mp 33313 33327 33337
= 143 33277
imp 33339 89
all 33340
imp 33341 89
= 33318 255
imp 33343 89
all 33344
imp 33345 89
imp 28135 33322
imp 33346 33347
+ 653 255
+ 33349 1
= 33350 17
imp 33351 89
all 33352
imp 33353 89
= 33350 5
imp 33355 89
all 33356
imp 33357 89
imp 123 33358
imp 33354 33359
all 33360
spec 140 2798 5698
spec 33361 127 33362
spec 33348 33325 33363
mp 33268 33364 5698
= 127 33325
imp 20218 28135
spec 125 127 5698
spec 33367 33325 33368
= 1 33277
spec 3 127 5698
refl 33325
law 33372
subst 33370 33325 127 33371 33373
mp 33366 33369 33374
mp 33342 33365 33375
mp 33309 33338 33376
mp 33281 33305 33377
mp 33275 33276 33378
mp 1084 33271 33379
intro 33380
= 20213 142
imp 33382 89
all 33383
imp 33384 89
= 33264 1426
imp 33386 89
all 33387
imp 33388 89
= 33318 14115
imp 33390 89
all 33391
imp 33392 89
= 14116 5
imp 33394 89
all 33395
imp 33396 89
imp 33397 33322
imp 33393 33398
spec 33361 928 33362
spec 33399 127 33400
= 2798 928
= 17917 1
imp 33403 33322
spec 125 2798 5698
spec 33404 928 33405
= 1 1426
refl 928
law 33408
subst 33407 928 2798 5698 33409
mp 33402 33406 33410
mp 33389 33401 33411
= 14006 142
imp 33413 89
all 33414
imp 33415 89
= 20213 14005
imp 33417 89
all 33418
imp 33419 89
= 14116 16231
imp 33421 89
all 33422
imp 33423 89
+ 16231 1
= 33425 5
imp 33426 89
all 33427
imp 33428 89
imp 33429 33397
imp 33424 33430
+ 8828 1
= 33432 17
imp 33433 89
all 33434
imp 33435 89
= 33432 5
imp 33437 89
all 33438
imp 33439 89
imp 123 33440
imp 33436 33441
all 33442
spec 140 928 5698
spec 33443 926 33444
spec 33431 127 33445
= 14110 653
imp 33447 89
all 33448
imp 33449 89
= 14116 2047
imp 33451 89
all 33452
imp 33453 89
imp 123 33454
imp 33450 33455
= 26995 405
imp 33457 89
all 33458
imp 33459 89
+ 33032 1
= 33461 9741
imp 33462 89
all 33463
imp 33464 89
imp 123 33465
imp 33460 33466
all 33467
= 27010 127
imp 33469 89
all 33470
imp 33471 89
* 412 17
+ 33473 1
= 33474 163
imp 33475 89
all 33476
imp 33477 89
imp 123 33478
imp 33472 33479
all 33480
all 33481
spec 172 142 5698
spec 33482 142 33483
spec 33468 1 33484
spec 33456 5 33485
spec 107 142 5698
mp 14102 33486 33487
imp 1485 1481
spec 221 5 5698
spec 33489 1 33490
mp 215 33491 5698
mp 219 33488 33492
mp 33420 33446 33493
= 926 127
= 14005 1
imp 33496 33429
spec 125 926 5698
spec 33497 127 33498
mp 33495 33499 5698
mp 33416 33494 33500
mp 33385 33412 33501
mp 33268 33381 33502
mp 31807 5698 33503
intro 33504
spec 3256 1 5698
= 1429 17917
= 18207 14913
= 2047 142
imp 33508 33509
+ 1 33032
= 33511 13
= 33032 5
imp 33512 33513
all 33514
spec 46 1428 5698
spec 33515 127 33516
spec 33510 142 33517
= 2048 1
+ 16231 2047
= 33520 1
* 653 150
= 33522 1
= 33522 2049
refl 18916
law 33525
subst 33524 25 5 5698 33526
subst 33523 1426 17917 5698 33527
= 1 33522
* 653 128
+ 16231 2049
= 33530 33531
* 405 8
+ 9741 3011
= 33533 33534
all 33535
spec 74 255 5698
spec 33536 17 33537
spec 33532 1 33538
subst 33529 18916 18917 33539 33526
subst 33521 18916 17917 33528 33540
= 2048 18207
= 1 16231
refl 14005
law 33544
subst 33543 14005 142 5698 33545
refl 1429
law 33547
subst 33542 142 14005 33546 33548
subst 33519 18917 17917 33541 33549
mp 33507 33518 33550
mp 31804 33506 33551
intro 33552
mp 3258 5698 33553
intro 33554
gen 33555
mp 122 5698 33556
intro 33557
dne 33558
mp 31807 5698 33559
intro 33560
mp 215 33505 33561
intro 33562
dne 33563
mp 31807 5698 33564
intro 33565
gen 33566
mp 33263 5698 33567
intro 33568
dne 33569
mp 25362 5698 33570
intro 33571
gen 33572
mp 1422 5698 33573
intro 33574
dne 33575
intro 33576
intro 33577
gen 33578
gen 33579
gen 33580
mp 2170 33260 33581
intro 33582
mp 2141 5698 5698
intro 33584
intro 33585
mp 2143 5698 33586
intro 33587
dne 33588
mp 2140 33589 14175
intro 33590
dne 33591
mp 837 5698 33592
mp 2143 5698 32672
intro 33594
dne 33595
mp 912 5698 33596
imp 1618 912
imp 1523 33598
all 33599
imp 33600 89
imp 3623 33601
imp 33602 89
imp 33603 89
imp 19559 33604
mp 33603 5698 5698
intro 33606
intro 33607
mp 33605 5698 33608
intro 33609
dne 33610
mp 33600 5698 5698
intro 33612
intro 33613
mp 33602 33611 33614
intro 33615
dne 33616
spec 33599 1 33617
mp 1618 33618 5698
mp 912 33619 5698
intro 33620
intro 33621
gen 33622
mp 2147 33597 33623
intro 33624
mp 2150 33593 33625
intro 33626
intro 33627
gen 33628
gen 33629
gen 33630
mp 2157 33583 33631
intro 33632
= 1130 142
imp 33634 89
imp 1129 33635
imp 33636 89
imp 33637 89
all 33638
imp 33639 89
imp 33640 89
all 33641
imp 33642 89
imp 870 33643
spec 1936 5 5698
spec 33644 1 33645
mp 870 33646 20890
imp 2112 89
all 33648
imp 33649 89
imp 32296 89
all 33651
imp 33652 89
spec 33651 1 5698
imp 1099 32296
imp 1070 32322
all 33656
imp 32414 32348
all 33658
all 33659
spec 2116 127 5698
spec 33660 17 33661
spec 33657 5 33662
spec 33655 1 33663
mp 1134 33664 5698
mp 2112 33654 33665
intro 33666
mp 33653 5698 33667
intro 33668
gen 33669
mp 1930 5698 33670
intro 33671
dne 33672
mp 33650 5698 33673
intro 33674
gen 33675
mp 1933 33647 33676
intro 33677
dne 33678
mp 2133 5698 33679
intro 33680
= 5 5
imp 206 33682
+ 59 17
= 33684 17
imp 33685 89
all 33686
imp 33687 89
imp 33688 89
imp 201 33689
imp 33690 89
imp 870 33691
imp 33692 89
imp 33683 33693
imp 33694 89
spec 2131 5 5698
intro 6309
mp 33683 5698 33697
spec 13861 1 13862
mp 870 33699 5698
mp 13840 33700 28248
intro 33701
dne 33702
intro 33703
mp 33692 33698 33704
intro 33705
mp 33695 33696 33706
intro 33707
mp 2133 5698 33708
intro 33709
mp 207 33681 33710
intro 33711
dne 33712
gen 33713
gen 33714
mp 2135 33633 33715
intro 33716
= 866 183
imp 33718 89
all 33719
imp 33720 89
imp 201 870
imp 33721 33722
spec 13868 208 13869
spec 33723 17 33724
spec 19782 1 19783
mp 112 33726 13846
mp 1395 33725 33727
mp 1133 5698 31979
intro 33729
dne 33730
mp 1129 33728 33731
mp 1089 13863 33732
mp 13860 33733 13876
intro 33734
dne 33735
intro 33736
mp 2100 5698 33737
mp 1129 5698 33731
spec 2103 5 5698
mp 1133 5698 32429
intro 33741
dne 33742
mp 1131 33740 33743
intro 33744
mp 2105 33739 33745
intro 33746
intro 33747
mp 2109 33738 33748
intro 33749
intro 33750
gen 33751
gen 33752
gen 33753
gen 33754
mp 2117 33717 33755
intro 33756
mp 102 5698 31575
mp 92 5698 13293
intro 17562
gen 33760
mp 2091 33759 33761
intro 33762
mp 2094 33758 33763
intro 33764
gen 33765
mp 2098 33757 33766
intro 33767
spec 228 0 20868
mp 2086 33769 5698
mp 112 33770 13846
intro 33771
gen 33772
mp 2088 33768 33773
intro 33774
+ 1060 2047
= 33776 2069
imp 33777 89
all 33778
imp 33779 89
imp 33780 89
all 33781
imp 33782 89
+ 1060 2049
= 2068 33784
imp 33785 89
all 33786
imp 33787 89
imp 33788 89
all 33789
imp 33790 89
+ 14684 9741
+ 3282 3011
= 33792 33793
imp 33794 89
all 33795
imp 33796 89
imp 33797 89
all 33798
imp 33799 89
+ 3282 9741
= 33801 18328
imp 33802 89
all 33803
imp 33804 89
imp 33805 89
all 33806
imp 33807 89
= 33792 18328
imp 33809 89
all 33810
imp 33811 89
imp 33812 89
all 33813
imp 33814 89
imp 33808 33815
imp 33800 33816
+ 14851 3231
= 33818 18347
imp 33819 89
all 33820
imp 33821 89
imp 33822 89
all 33823
imp 33824 89
= 33818 18356
imp 33826 89
all 33827
imp 33828 89
imp 33829 89
all 33830
imp 33831 89
imp 18363 33832
imp 33825 33833
all 33834
spec 18402 163 18403
spec 33835 69 33836
spec 33817 70 33837
+ 14115 9741
+ 14005 3011
= 33839 33840
imp 33841 89
all 33842
imp 33843 89
imp 33844 89
all 33845
imp 33846 89
imp 18115 33847
+ 33032 3231
= 33849 27474
imp 33850 89
all 33851
imp 33852 89
imp 33853 89
all 33854
imp 33855 89
imp 18424 33856
all 33857
+ 161 3099
+ 1094 3102
= 33859 33860
imp 33861 89
all 33862
imp 33863 89
imp 33864 89
all 33865
imp 33866 89
imp 18382 33867
all 33868
all 33869
spec 2029 142 5698
spec 33870 127 33871
spec 33858 17 33872
spec 33848 5 33873
mp 2057 33874 5698
mp 33791 33838 33875
+ 2031 9741
+ 2033 3011
= 33877 33878
imp 33879 89
all 33880
imp 33881 89
imp 33882 89
all 33883
imp 33884 89
imp 18462 33885
+ 2350 3231
+ 2033 3233
= 33887 33888
imp 33889 89
all 33890
imp 33891 89
imp 33892 89
all 33893
imp 33894 89
imp 18480 33895
all 33896
+ 2031 3099
+ 2033 3102
= 33898 33899
imp 33900 89
all 33901
imp 33902 89
imp 33903 89
all 33904
imp 33905 89
imp 18382 33906
all 33907
all 33908
spec 2045 142 5698
spec 33909 5 33910
spec 33897 1 33911
spec 33886 17 33912
mp 2066 33913 5698
mp 33783 33876 33914
intro 33915
intro 33916
gen 33917
gen 33918
gen 33919
gen 33920
gen 33921
mp 2083 33775 33922
intro 33923
+ 2548 2047
+ 6038 2049
= 33925 33926
imp 33927 89
all 33928
imp 33929 89
imp 33930 89
all 33931
imp 33932 89
+ 29971 9741
+ 6884 3011
= 33934 33935
imp 33936 89
all 33937
imp 33938 89
imp 33939 89
all 33940
imp 33941 89
* 653 1094
+ 2548 33943
= 33944 33926
imp 33945 89
all 33946
imp 33947 89
spec 33940 69 5698
+ 2031 31810
+ 2033 31820
= 33950 33951
spec 33946 70 5698
= 33944 1
* 17 1986
* 127 18116
= 33956 1
* 17 1987
* 127 18127
= 33959 1
* 1 2350
+ 33961 2033
* 653 163
+ 6038 33963
= 1 33964
= 33964 1
+ 2033 33961
+ 6038 1
+ 1 6038
= 33968 33969
spec 15 2033 5698
spec 33970 33961 33971
= 33964 33968
= 33963 1
* 255 9688
* 653 14732
= 33976 1
* 1 14005
* 5 16231
= 33979 59
spec 16732 17 16733
refl 33978
law 33982
subst 33980 14005 2350 33981 33983
* 9658 17
* 2584 1
* 5 2049
= 33986 33987
spec 85 255 9673
spec 33988 17 33989
* 1428 17
* 2047 127
= 33992 2677
refl 33991
law 33994
subst 33993 1428 9658 18169 33995
= 1 33992
spec 23039 1 23040
spec 31824 17 33998
subst 33997 33991 33975 33999 33995
subst 33977 33991 33985 33996 34000
subst 33977 33985 33978 33990 34001
subst 33977 33978 33961 33984 34002
= 33963 2049
refl 31820
law 34005
subst 34004 70 9688 31258 34006
subst 33974 33975 33961 34003 34007
refl 33951
law 34009
subst 33973 31820 33961 34008 34010
subst 33966 33967 33962 33972 34011
subst 33965 33951 33962 34012 34010
* 17 18151
* 127 18535
= 34015 1
* 17 9658
+ 34017 2033
* 127 2584
+ 34019 6038
= 34020 33969
= 34019 1
* 9688 255
spec 31755 255 31756
* 70 255
* 163 653
= 34026 9733
refl 34025
law 34028
subst 34027 70 9688 31258 34029
= 1 34026
spec 9713 255 31766
subst 34031 34025 34017 34032 34029
subst 34022 34025 34023 34030 34033
subst 34022 34023 33961 34024 34034
refl 34018
law 34036
subst 34021 34017 33961 34035 34037
* 127 18153
+ 34019 498
= 34039 34040
* 142 8
+ 926 928
= 34042 34043
all 34044
spec 74 17 5698
spec 34045 9658 34046
spec 34041 127 34047
subst 34016 34018 33962 34038 34048
= 33959 498
refl 33958
law 34051
subst 34050 1987 18151 18173 34052
subst 33960 34014 33962 34049 34053
subst 33960 33962 33951 34013 34054
= 33956 498
refl 33955
law 34057
subst 34056 1986 1987 5698 34058
subst 33957 33958 33951 34055 34059
* 5 2350
+ 34061 2031
= 1 33956
* 17 18223
* 127 18570
= 34065 1
* 17 2445
+ 34067 2031
* 127 18220
+ 34069 2548
+ 1 2548
= 34070 34071
= 34069 1
* 9669 255
spec 33015 255 33016
* 69 255
* 1094 653
= 34077 9733
refl 34076
law 34079
subst 34078 69 9669 31148 34080
= 1 34077
spec 33025 255 33026
subst 34082 34076 34067 34083 34080
subst 34073 34076 34074 34081 34084
subst 34073 34074 34061 34075 34085
refl 34068
law 34087
subst 34072 34067 34061 34086 34088
* 127 18225
+ 34069 498
= 34090 34091
spec 34045 2445 34046
spec 34092 142 34093
subst 34066 34068 34062 34089 34094
subst 34056 1986 18223 18271 34058
subst 33957 34064 34062 34095 34096
subst 34063 33955 34062 34097 34058
+ 2031 34061
+ 2548 1
= 34100 34071
spec 15 2031 5698
spec 34101 34061 34102
= 33944 34100
= 33943 1
* 255 9669
* 653 2033
= 34107 1
* 5 14005
* 17 16231
= 34110 70
refl 34109
law 34112
subst 34111 14005 2350 33981 34113
* 2445 17
= 32944 32963
spec 9714 255 9715
spec 34116 17 34117
* 1426 17
* 14115 127
= 34120 2677
refl 34119
law 34122
subst 34121 1426 2445 18252 34123
= 1 34120
= 31468 32884
spec 23039 5 23040
spec 34126 17 34127
subst 34125 34119 34106 34128 34123
subst 34108 34119 34115 34124 34129
subst 34108 34115 34109 34118 34130
subst 34108 34109 34061 34114 34131
= 33943 2049
refl 31810
law 34134
subst 34133 69 9669 31148 34135
subst 34105 34106 34061 34132 34136
refl 33950
law 34138
subst 34104 31810 34061 34137 34139
subst 33954 34099 34062 34103 34140
subst 33954 34062 33955 34098 34141
subst 33954 33955 33951 34060 34142
mp 33952 33953 34143
intro 34144
mp 33948 33949 34145
intro 34146
mp 33942 5698 34147
intro 34148
gen 34149
mp 1990 5698 34150
intro 34151
dne 34152
mp 33933 5698 34153
intro 34154
gen 34155
mp 1993 5698 34156
intro 34157
dne 34158
intro 34159
gen 34160
gen 34161
gen 34162
gen 34163
mp 2046 33924 34164
intro 34165
+ 2067 33943
= 34167 33784
imp 34168 89
all 34169
imp 34170 89
spec 33798 69 5698
+ 161 31810
+ 1094 31820
= 34173 34174
spec 34169 70 5698
= 34167 1
* 1986 17
* 18116 127
= 34179 1
* 1987 17
* 18127 127
= 34182 1
+ 1060 33963
= 1 34184
= 34184 1
+ 1 33963
= 34184 34187
refl 34174
law 34189
subst 34188 1094 2033 31719 34190
subst 34186 33951 33967 34011 34191
subst 34186 33967 33962 33972 34192
subst 34185 34174 33962 34193 34190
* 18151 17
* 18535 127
= 34196 1
+ 33985 1094
* 2584 127
+ 34199 1060
= 34200 1
+ 33961 1094
* 5 16667
+ 34203 1060
+ 34203 1
= 34204 34205
refl 34202
law 34207
subst 34206 1094 2033 31719 34208
+ 1 1060
= 34200 34210
= 34199 1
subst 34212 33978 33961 33984 33990
refl 34198
law 34214
subst 34211 33985 33961 34213 34215
subst 34201 34202 33962 34209 34216
* 18535 1
+ 33986 928
= 34218 34219
* 18547 1
+ 9766 59
= 34221 34222
all 34223
spec 80 9658 5698
spec 34224 127 34225
spec 34220 17 34226
subst 34197 34198 33962 34217 34227
= 34182 2677
refl 34181
law 34230
subst 34229 1987 18151 18173 34231
subst 34183 34195 33962 34228 34232
subst 34183 33962 34174 34194 34233
= 34179 2677
refl 34178
law 34236
subst 34235 1986 1987 5698 34237
subst 34180 34181 34174 34234 34238
= 1 34179
* 18223 17
* 18570 127
= 34242 1
+ 34115 161
* 18220 127
+ 34245 2067
= 34246 1
+ 34061 161
* 17 16667
+ 34249 2067
+ 34249 1
= 34250 34251
refl 34248
law 34253
subst 34252 161 2031 31617 34254
+ 1 2067
= 34246 34256
= 34245 1
subst 34258 34109 34061 34114 34118
refl 34244
law 34260
subst 34257 34115 34061 34259 34261
subst 34247 34248 34062 34255 34262
* 18570 1
+ 32944 1428
= 34264 34265
* 18583 1
+ 32969 59
= 34267 34268
all 34269
spec 80 2445 5698
spec 34270 142 34271
spec 34266 17 34272
subst 34243 34244 34062 34263 34273
subst 34235 1986 18223 18271 34237
subst 34180 34241 34062 34274 34275
subst 34240 34178 34062 34276 34237
+ 1 33943
= 34167 34278
refl 34173
law 34280
subst 34279 161 2031 31617 34281
subst 34177 33950 34099 34140 34282
subst 34177 34099 34062 34103 34283
subst 34177 34062 34178 34277 34284
subst 34177 34178 34174 34239 34285
mp 34175 34176 34286
intro 34287
mp 34171 34172 34288
intro 34289
mp 33800 5698 34290
intro 34291
gen 34292
mp 1990 5698 34293
intro 34294
dne 34295
mp 33791 5698 34296
intro 34297
gen 34298
mp 1993 5698 34299
intro 34300
dne 34301
intro 34302
gen 34303
gen 34304
gen 34305
gen 34306
mp 2030 34166 34307
intro 34308
= 18417 32867
imp 34310 89
all 34311
imp 34312 89
imp 34313 89
all 34314
imp 34315 89
= 26867 24280
imp 34317 89
all 34318
imp 34319 89
imp 34320 89
all 34321
imp 34322 89
* 412 148
+ 405 34324
= 34325 32867
imp 34326 89
all 34327
imp 34328 89
spec 34321 150 5698
* 405 150
+ 653 34331
* 405 25
+ 142 34333
= 34332 34334
spec 34327 25 5698
= 34325 1
+ 18132 9741
* 412 142
+ 405 34339
+ 34340 33473
= 34341 1
+ 255 33032
+ 34343 9741
+ 653 9859
+ 34345 33473
= 34346 1
+ 20534 33032
+ 653 33473
+ 34349 9859
= 34350 1
+ 19992 33032
+ 18473 9859
= 34353 1
+ 9660 142
+ 9679 34355
* 412 150
+ 255 34357
= 1 34358
= 34358 1
+ 9679 9660
+ 142 34361
+ 2634 9775
+ 255 34363
= 34364 1
+ 142 9660
+ 9679 34366
+ 255 9775
+ 2634 34368
+ 2634 1
= 34369 34370
spec 18237 9660 18238
refl 34367
law 34373
subst 34371 34366 34355 34372 34374
+ 255 34370
+ 2634 14000
= 34376 34377
spec 18882 9679 18883
spec 34378 9660 34379
subst 34365 34367 34356 34375 34380
= 34358 14000
= 34357 1
* 405 42
* 412 2825
= 34385 1
+ 3011 33032
+ 3231 9859
= 34388 1
+ 9679 33032
+ 2634 9859
= 34391 34370
spec 23011 17 23012
refl 34390
law 34394
subst 34392 33032 9660 34393 34395
+ 1 9859
= 34388 34397
spec 23011 1 23012
refl 34387
law 34400
subst 34398 3011 9679 34399 34401
subst 34389 34390 34361 34396 34402
* 412 8
+ 3231 3233
= 34404 34405
* 477 8
+ 3099 3102
= 34407 34408
all 34409
spec 74 405 5698
spec 34410 1 34411
spec 34406 17 34412
subst 34386 34387 34361 34403 34413
= 34357 3233
refl 34333
law 34416
subst 34415 25 42 27965 34417
subst 34383 34384 34361 34414 34418
refl 34334
law 34420
subst 34382 34333 34361 34419 34421
subst 34360 34362 34356 34381 34422
subst 34359 34334 34356 34423 34421
+ 9679 142
+ 34425 9660
+ 2634 255
+ 34427 9775
= 34428 1
+ 34427 1
= 34430 34377
+ 10205 5
+ 34432 1
+ 10205 8
= 34433 34434
all 34435
spec 23 9679 5698
spec 34436 142 34437
spec 34431 9660 34438
subst 34429 34367 34356 34375 34439
+ 34425 33032
+ 34427 9859
= 34442 34430
refl 34441
law 34444
subst 34443 33032 9660 34393 34445
= 34353 34397
= 18473 1
+ 142 9679
spec 18237 9679 18238
= 18473 14000
refl 19992
law 34452
subst 34451 3011 9679 34399 34453
subst 34448 34449 34425 34450 34454
refl 34352
law 34456
subst 34447 19992 34425 34455 34457
subst 34354 34441 34426 34446 34458
subst 34354 34426 34356 34440 34459
subst 34354 34356 34334 34424 34460
= 34350 34397
refl 34348
law 34463
subst 34462 20534 19992 5698 34464
subst 34351 34352 34334 34461 34465
+ 9660 255
+ 2510 34467
= 1 34350
+ 2510 255
+ 34470 9660
+ 11022 653
+ 34472 9775
= 34473 1
+ 255 9660
+ 2510 34475
+ 653 9775
+ 11022 34477
+ 11022 1
= 34478 34479
+ 1 653
= 14110 34481
spec 15 255 5698
spec 34482 9660 34483
refl 34476
law 34485
subst 34480 34475 34467 34484 34486
+ 34472 1
+ 11022 14110
= 34488 34489
* 127 477
+ 34491 5
+ 34492 1
+ 34491 8
= 34493 34494
all 34495
spec 23 2510 5698
spec 34496 255 34497
spec 34490 9660 34498
subst 34474 34476 34468 34487 34499
+ 34470 33032
+ 34472 9859
= 34502 34488
refl 34501
law 34504
subst 34503 33032 9660 34393 34505
= 34349 1
+ 255 2510
spec 34482 2510 34483
= 34349 14110
spec 23011 5 23012
refl 20534
law 34512
subst 34510 9741 2510 34511 34513
subst 34507 34508 34470 34509 34514
subst 34462 20534 34470 34515 34464
subst 34351 34501 34471 34506 34516
subst 34351 34471 34468 34500 34517
subst 34469 34348 34468 34518 34464
+ 34467 2510
+ 9775 653
+ 34521 11022
= 34522 1
+ 9660 34470
+ 9775 34479
+ 9775 1
+ 11022 34526
= 34525 34527
+ 9774 8
+ 9774 1
+ 5 34530
= 34529 34531
all 34532
spec 34 9660 5698
spec 34533 2510 34534
spec 34528 255 34535
+ 9660 34508
+ 653 11022
+ 9775 34538
= 34539 34526
refl 34537
law 34541
subst 34540 34508 34470 34509 34542
+ 34521 1
+ 9775 14110
= 34544 34545
+ 9774 5
+ 34547 1
= 34548 34529
all 34549
spec 23 9660 5698
spec 34550 255 34551
spec 34546 2510 34552
subst 34523 34537 34524 34543 34553
subst 34523 34524 34468 34536 34554
+ 34467 9741
+ 34521 33473
= 34557 34544
refl 34556
law 34559
subst 34558 9741 2510 34511 34560
+ 1 33473
= 34346 34562
= 34345 1
= 34345 14110
refl 34343
law 34566
subst 34565 33032 9660 34393 34567
subst 34564 34475 34467 34484 34568
refl 34344
law 34570
subst 34563 34343 34467 34569 34571
subst 34347 34556 34520 34561 34572
subst 34347 34520 34468 34555 34573
subst 34347 34468 34348 34519 34574
subst 34347 34348 34334 34466 34575
= 34341 34562
refl 34338
law 34578
subst 34577 18132 34343 5698 34579
subst 34342 34344 34334 34576 34580
+ 18582 653
+ 2510 34582
= 1 34341
+ 34582 2510
* 142 412
+ 34586 405
+ 34587 11022
= 34588 1
+ 2510 653
+ 18582 34590
+ 34586 34479
+ 34586 1
+ 11022 34593
= 34592 34594
* 255 477
+ 34596 8
+ 34596 1
+ 5 34598
= 34597 34599
all 34600
spec 34 18582 5698
spec 34601 2510 34602
spec 34595 653 34603
+ 653 2510
+ 18582 34605
+ 405 11022
+ 34586 34607
= 34608 34593
+ 1 405
= 26995 34610
spec 15 653 5698
spec 34611 2510 34612
refl 34606
law 34614
subst 34609 34605 34590 34613 34615
+ 34587 1
+ 34586 26995
= 34617 34618
+ 34596 5
+ 34620 1
= 34621 34597
all 34622
spec 23 18582 5698
spec 34623 653 34624
spec 34619 2510 34625
subst 34589 34606 34591 34616 34626
subst 34589 34591 34583 34604 34627
+ 34582 9741
+ 34587 33473
= 34630 34617
refl 34629
law 34632
subst 34631 9741 2510 34511 34633
= 34340 1
+ 653 18582
spec 34611 18582 34612
= 34340 26995
spec 23011 127 23012
refl 18132
law 34640
subst 34638 8828 18582 34639 34641
subst 34635 34636 34582 34637 34642
subst 34577 18132 34582 34643 34579
subst 34342 34629 34585 34634 34644
subst 34342 34585 34583 34628 34645
subst 34584 34338 34583 34646 34579
+ 2510 18582
+ 653 34648
+ 11022 34586
+ 405 34650
= 34651 1
+ 2510 34636
+ 405 34586
+ 11022 34654
= 34655 34479
refl 34653
law 34657
subst 34656 34636 34582 34637 34658
+ 405 34479
+ 11022 26995
= 34660 34661
+ 412 8
+ 5 27010
= 34663 34664
all 34665
spec 34 653 5698
spec 34666 2510 34667
spec 34662 18582 34668
subst 34652 34653 34583 34659 34669
= 34325 26995
= 34324 1
* 405 2825
* 412 2777
= 34674 1
+ 9741 8828
+ 33473 34339
= 34677 1
+ 2510 8828
+ 11022 34339
= 34680 34479
refl 34679
law 34682
subst 34681 8828 18582 34639 34683
+ 1 34339
= 34677 34685
refl 34676
law 34687
subst 34686 9741 2510 34511 34688
subst 34678 34679 34648 34684 34689
* 412 25
+ 33473 3233
= 34691 34692
spec 34410 5 34411
spec 34693 127 34694
subst 34675 34676 34648 34690 34695
= 34324 3233
spec 14914 5 14915
refl 34331
law 34699
subst 34697 150 2825 34698 34700
subst 34672 34673 34648 34696 34701
refl 34332
law 34703
subst 34671 34331 34648 34702 34704
subst 34337 34649 34583 34670 34705
subst 34337 34583 34338 34647 34706
subst 34337 34338 34334 34581 34707
mp 34335 34336 34708
intro 34709
mp 34329 34330 34710
intro 34711
mp 34323 5698 34712
intro 34713
gen 34714
mp 32862 5698 34715
intro 34716
dne 34717
mp 34316 5698 34718
intro 34719
gen 34720
mp 32865 5698 34721
intro 34722
dne 34723
mp 20754 5698 34724
intro 34725
gen 34726
mp 1990 5698 34727
intro 34728
dne 34729
mp 20747 5698 34730
intro 34731
gen 34732
mp 1993 5698 34733
intro 34734
dne 34735
intro 34736
intro 34737
gen 34738
gen 34739
gen 34740
gen 34741
mp 2016 34309 34742
intro 34743
= 1165 127
imp 34745 89
imp 1149 34746
imp 34747 89
imp 34748 89
all 34749
imp 34750 89
imp 1145 34751
imp 34752 89
imp 1163 34753
imp 34754 89
imp 34755 89
all 34756
imp 1458 33640
imp 34758 89
imp 1938 34759
imp 34760 89
imp 34761 89
all 34762
imp 34763 89
spec 1946 5 5698
spec 34764 371 34765
imp 3737 1190
imp 34767 89
imp 34768 89
imp 4652 34769
imp 34770 89
imp 34771 89
all 34772
imp 34773 89
imp 34774 89
all 34775
imp 34776 89
imp 34777 89
all 34778
imp 34779 89
imp 3876 3909
imp 34781 89
imp 34782 89
all 34783
imp 34784 89
imp 34785 89
all 34786
imp 34787 89
imp 34788 89
all 34789
imp 34790 89
= 1094 1177
imp 34792 89
all 34793
imp 34794 89
imp 34795 466
imp 34795 89
imp 34797 846
imp 34798 89
imp 34796 34799
imp 34800 89
imp 34801 89
all 34802
spec 1960 59 5698
imp 19019 89
imp 1149 34805
imp 34806 89
imp 34807 89
all 34808
imp 34809 89
imp 1145 34810
imp 34811 89
imp 1163 34812
imp 34813 89
imp 34814 1190
imp 34815 89
imp 34816 89
imp 3835 34817
imp 34818 89
imp 34819 89
all 34820
imp 34821 89
imp 34822 89
all 34823
imp 34824 89
imp 34825 89
all 34826
imp 34827 89
spec 34826 1 5698
= 926 1177
imp 34830 89
all 34831
imp 34832 89
imp 34833 510
imp 34833 89
imp 34835 513
imp 34836 89
imp 34834 34837
imp 34838 89
imp 34839 89
imp 3737 34840
imp 34841 89
imp 34842 89
imp 18797 34843
imp 34844 89
imp 34845 89
all 34846
imp 34847 89
spec 34786 17 5698
imp 2949 34802
imp 34850 89
imp 34851 89
imp 18786 34852
imp 34853 89
spec 34846 5 5698
mp 18786 5698 5698
mp 2949 5698 5698
mp 34801 34857 5698
intro 34858
mp 34851 34856 34859
intro 34860
mp 34854 34855 34861
intro 34862
mp 34848 34849 34863
intro 34864
mp 34788 34829 34865
intro 34866
mp 34828 5698 34867
intro 34868
gen 34869
mp 34803 34804 34870
intro 34871
dne 34872
mp 34791 5698 34873
intro 34874
gen 34875
mp 34757 34766 34876
intro 34877
dne 34878
mp 34780 5698 34879
intro 34880
gen 34881
mp 34757 34766 34882
intro 34883
dne 34884
gen 34885
gen 34886
mp 1985 34744 34887
intro 34888
imp 3487 13327
= 371 371
imp 3669 34891
imp 34892 89
imp 34890 34893
imp 34894 89
spec 1958 371 5698
mp 3487 5698 5698
intro 34897
dne 34898
intro 34899
mp 34890 5698 34900
intro 12860
mp 34892 34901 34902
intro 34903
mp 34895 34896 34904
intro 34905
mp 1960 5698 34906
intro 34907
= 51 51
imp 3487 34909
imp 3669 13345
imp 34911 89
imp 34910 34912
imp 34913 89
spec 1958 51 5698
intro 13900
mp 34910 5698 34916
mp 34911 34917 34900
intro 34918
mp 34914 34915 34919
intro 34920
mp 1960 5698 34921
intro 34922
mp 3669 34908 34923
intro 34924
dne 34925
gen 34926
mp 1961 34889 34927
intro 34928
imp 32249 89
imp 1070 89
all 34931
imp 34932 89
imp 1515 34933
imp 34934 89
imp 19876 34935
imp 34936 89
imp 34937 89
all 34938
imp 34939 89
spec 34938 5 5698
imp 1099 32404
imp 1070 32310
all 34943
imp 32414 32336
all 34945
all 34946
spec 1138 127 5698
spec 34947 17 34948
spec 34944 5 34949
spec 34942 1 34950
mp 1134 34951 5698
mp 1106 34941 34952
intro 34953
mp 34940 5698 34954
intro 34955
gen 34956
mp 1930 5698 34957
intro 34958
dne 34959
mp 34930 5698 34960
intro 34961
gen 34962
mp 1933 33647 34963
intro 34964
dne 34965
mp 1945 5698 34966
intro 34967
imp 206 20102
+ 20154 1
= 34970 17
imp 34971 89
imp 249 34972
imp 34973 89
imp 34974 89
all 34975
imp 34976 89
imp 870 34977
imp 34978 89
imp 34969 34979
imp 34980 89
spec 1943 0 5698
mp 34969 5698 20151
mp 34978 34983 33704
intro 34984
mp 34981 34982 34985
intro 34986
mp 1945 5698 34987
intro 34988
mp 207 34968 34989
intro 34990
dne 34991
gen 34992
gen 34993
mp 1947 34929 34994
intro 34995
imp 1115 89
all 34997
imp 34998 89
imp 25415 89
all 35000
imp 35001 89
= 7 183
imp 35003 89
all 35004
imp 35005 89
* 183 1
+ 35007 5
= 35008 142
imp 35009 89
all 35010
imp 35011 89
imp 35012 89
imp 35006 35013
imp 35014 89
imp 35015 89
all 35016
spec 1407 1 5698
spec 1406 17 35018
+ 4403 1
= 35020 255
imp 35021 89
imp 31963 35022
imp 35023 89
imp 35024 89
all 35025
imp 35026 89
imp 35027 89
all 35028
imp 35029 89
+ 261 1
= 35031 653
imp 35032 89
imp 577 35033
imp 35034 89
imp 35035 89
all 35036
imp 35037 89
imp 35038 89
all 35039
imp 35040 89
spec 35039 1 5698
imp 280 35010
imp 35043 89
spec 35025 5 5698
mp 280 5698 5698
mp 35009 35046 5698
intro 35047
mp 35044 35045 35048
intro 35049
mp 35027 35042 35050
intro 35051
mp 35041 5698 35052
intro 35053
gen 35054
mp 35011 5698 35055
intro 35056
dne 35057
intro 35058
mp 35012 5698 5698
intro 35060
intro 35061
mp 35014 5698 35062
intro 35063
dne 35064
mp 35012 35059 35065
intro 35066
mp 35006 5698 5698
intro 35068
intro 35069
mp 35014 5698 35070
intro 35071
dne 35072
mp 35006 35067 35073
intro 35074
mp 35015 35075 5698
mp 35030 5698 35076
intro 35077
gen 35078
mp 35017 35019 35079
intro 35080
dne 35081
subst 35002 208 5 28516 35082
mp 34999 5698 35083
intro 35084
gen 35085
mp 211 28489 35086
intro 35087
dne 35088
intro 35089
gen 35090
gen 35091
mp 1937 34996 35092
intro 35093
imp 652 89
all 35095
imp 35096 89
imp 1924 35097
all 35098
imp 552 89
all 35100
imp 35101 89
ind 1924
spec 35100 51 5698
= 477 1323
imp 35105 89
all 35106
imp 35107 89
imp 35108 89
imp 1321 35109
imp 35110 89
imp 35111 522
imp 35112 89
imp 35113 89
all 35114
imp 35115 89
imp 35116 440
imp 35117 89
imp 35118 89
imp 351 35119
imp 35120 89
imp 35121 89
all 35122
imp 35123 89
imp 35124 89
all 35125
imp 35126 89
imp 404 35127
all 35128
imp 35129 89
imp 387 35130
imp 35131 89
imp 35132 89
imp 387 35133
imp 35134 89
imp 35135 89
all 35136
imp 35137 89
imp 35138 89
all 35139
imp 35140 89
imp 1330 622
imp 35142 89
imp 35143 89
all 35144
imp 35145 89
imp 35146 440
imp 35147 89
imp 35148 89
imp 351 35149
imp 35150 89
imp 35151 89
all 35152
imp 35153 89
imp 35154 89
all 35155
imp 35156 89
imp 404 35157
all 35158
imp 35159 89
imp 387 35160
imp 35161 89
imp 35162 89
imp 387 35163
imp 35164 89
imp 35165 89
all 35166
imp 35167 89
imp 35168 89
all 35169
imp 35170 89
all 35171
spec 1390 17 5698
spec 35172 5 35173
spec 35141 1 35174
mp 1388 35104 35175
intro 35176
mp 35102 35103 35177
imp 12888 1888
imp 35179 89
imp 35180 89
imp 387 35181
imp 35182 89
imp 35183 89
all 35184
imp 35185 89
imp 35186 89
all 35187
imp 35188 89
imp 35189 89
all 35190
imp 35191 89
imp 1863 89
all 35193
imp 363 89
all 35195
imp 972 89
all 35197
imp 35198 89
= 405 315
imp 35200 89
all 35201
imp 35202 89
imp 35203 89
imp 313 35204
imp 35205 89
imp 35206 89
all 35207
imp 35208 89
all 35209
spec 1418 127 5698
spec 35210 17 35211
spec 35199 5 35212
imp 795 89
all 35214
imp 35215 89
= 70 405
imp 35217 89
all 35218
imp 35219 89
imp 35220 206
imp 35220 89
+ 477 928
= 927 35223
imp 35224 89
all 35225
imp 35226 89
imp 35227 89
all 35228
imp 35229 89
imp 35230 89
all 35231
imp 35232 89
imp 35233 466
imp 35233 89
imp 35235 846
imp 35236 89
imp 35234 35237
imp 35238 89
imp 35222 35239
imp 35240 89
imp 35221 35241
imp 35242 89
imp 35243 89
all 35244
spec 1453 1 5698
spec 1452 255 35246
* 654 405
s 35248
= 7 35249
imp 35250 89
all 35251
imp 35252 89
* 1 35249
+ 35254 5
= 412 35255
imp 35256 89
all 35257
imp 35258 89
imp 35259 89
imp 35253 35260
imp 35261 89
imp 35262 1358
imp 35263 89
imp 35264 89
all 35265
imp 35266 89
imp 35267 89
all 35268
imp 35269 89
spec 35268 1 5698
= 184 1286
imp 35272 89
all 35273
imp 35274 89
+ 1291 17
= 653 35276
imp 35277 89
all 35278
imp 35279 89
imp 35280 89
imp 35275 35281
imp 35282 89
imp 35283 35244
imp 35284 89
spec 793 5 5698
mp 35283 5698 5698
mp 35243 35287 5698
intro 35288
mp 35285 35286 35289
intro 35290
mp 795 35271 35291
intro 35292
mp 35270 5698 35293
intro 35294
gen 35295
mp 35245 35247 35296
intro 35297
dne 35298
mp 35216 5698 35299
intro 35300
gen 35301
mp 35196 35213 35302
intro 35303
dne 35304
imp 20999 20976
imp 35306 89
imp 35307 89
imp 387 35308
imp 35309 89
imp 35310 89
all 35311
imp 35312 89
imp 35313 89
all 35314
imp 35315 89
imp 35316 89
all 35317
imp 35318 89
spec 35317 59 5698
imp 3351 736
imp 35321 89
imp 35322 89
imp 387 35323
imp 35324 89
imp 35325 89
all 35326
imp 35327 89
imp 35328 89
all 35329
imp 35330 89
= 14667 20930
imp 35332 89
all 35333
imp 35334 89
+ 20935 2067
= 17 35336
imp 35337 89
all 35338
imp 35339 89
imp 35340 89
imp 35335 35341
imp 35342 89
imp 35343 20976
imp 35344 89
imp 35345 89
imp 387 35346
imp 35347 89
imp 35348 89
all 35349
imp 35350 89
imp 35351 89
all 35352
imp 35353 89
imp 795 35354
imp 35331 35355
imp 4566 4316
imp 35357 89
imp 35358 89
imp 387 35359
imp 35360 89
imp 35361 89
all 35362
imp 35363 89
imp 35364 89
all 35365
imp 35366 89
= 1865 5729
imp 35368 89
all 35369
imp 35370 89
+ 5734 1060
= 17 35372
imp 35373 89
all 35374
imp 35375 89
imp 35376 89
imp 35371 35377
imp 35378 89
imp 5746 4313
all 35380
imp 35381 89
imp 35379 35382
imp 35383 89
imp 35384 89
imp 387 35385
imp 35386 89
imp 35387 89
all 35388
imp 35389 89
imp 35390 89
all 35391
imp 35392 89
imp 35267 35393
imp 35367 35394
all 35395
imp 1756 21929
all 35397
imp 35398 89
imp 1752 35399
imp 35400 89
imp 35401 89
imp 387 35402
imp 35403 89
imp 35404 89
all 35405
imp 35406 89
imp 35407 89
all 35408
imp 35409 89
imp 1885 21929
all 35411
imp 35412 89
imp 1881 35413
imp 35414 89
imp 35415 89
imp 387 35416
imp 35417 89
imp 35418 89
all 35419
imp 35420 89
imp 35421 89
all 35422
imp 35423 89
imp 527 35424
imp 35410 35425
all 35426
all 35427
= 695 1764
imp 35429 89
all 35430
imp 35431 89
imp 35432 89
imp 1762 35433
imp 35434 89
imp 35435 5937
imp 35436 89
imp 35437 89
all 35438
imp 35439 89
imp 35440 440
imp 35441 89
imp 35442 89
imp 351 35443
imp 35444 89
imp 35445 89
all 35446
imp 35447 89
imp 35448 89
all 35449
imp 35450 89
imp 1756 35451
all 35452
imp 35453 89
imp 1752 35454
imp 35455 89
imp 35456 89
imp 387 35457
imp 35458 89
imp 35459 89
all 35460
imp 35461 89
imp 35462 89
all 35463
imp 35464 89
= 487 1292
imp 35466 89
all 35467
imp 35468 89
imp 35469 89
imp 1290 35470
imp 35471 89
imp 35472 622
imp 35473 89
imp 35474 89
all 35475
imp 35476 89
imp 1885 35451
all 35478
imp 35479 89
imp 1881 35480
imp 35481 89
imp 35482 89
imp 387 35483
imp 35484 89
imp 35485 89
all 35486
imp 35487 89
imp 35488 89
all 35489
imp 35490 89
imp 35477 35491
imp 35465 35492
all 35493
all 35494
all 35495
imp 1771 4611
imp 35497 89
imp 35498 89
all 35499
imp 35500 89
imp 35501 440
imp 35502 89
imp 35503 89
imp 351 35504
imp 35505 89
imp 35506 89
all 35507
imp 35508 89
imp 35509 89
all 35510
imp 35511 89
imp 1756 35512
all 35513
imp 35514 89
imp 1752 35515
imp 35516 89
imp 35517 89
imp 387 35518
imp 35519 89
imp 35520 89
all 35521
imp 35522 89
imp 35523 89
all 35524
imp 35525 89
imp 1299 1800
imp 35527 89
imp 35528 89
all 35529
imp 35530 89
imp 1885 35512
all 35532
imp 35533 89
imp 1881 35534
imp 35535 89
imp 35536 89
imp 387 35537
imp 35538 89
imp 35539 89
all 35540
imp 35541 89
imp 35542 89
all 35543
imp 35544 89
imp 35531 35545
imp 35526 35546
all 35547
all 35548
all 35549
all 35550
spec 1906 255 5698
spec 35551 142 35552
spec 35496 127 35553
spec 35428 17 35554
spec 35396 5 35555
spec 35356 1 35556
mp 1830 35557 5698
mp 1863 35558 5698
mp 1899 35320 35559
intro 35560
mp 35319 5698 35561
intro 35562
gen 35563
mp 35194 35305 35564
intro 35565
dne 35566
mp 35192 5698 35567
intro 35568
gen 35569
mp 1923 5698 35570
intro 35571
dne 35572
intro 35573
gen 35574
mp 35099 35178 35575
gen 35576
gen 35577
gen 35578
mp 1928 35094 35579
intro 35580
imp 28947 20976
imp 35582 89
imp 35583 89
imp 387 35584
imp 35585 89
imp 35586 89
all 35587
imp 35588 89
imp 35589 89
all 35590
imp 35591 89
imp 29019 35382
imp 35593 89
imp 35594 89
imp 387 35595
imp 35596 89
imp 35597 89
all 35598
imp 35599 89
imp 35600 89
all 35601
imp 35602 89
imp 12664 30024
all 35604
all 35605
imp 35606 89
imp 29019 35607
imp 35608 89
imp 35609 89
all 35610
imp 35611 89
imp 35612 89
all 35613
imp 29035 30036
all 35615
all 35616
imp 35617 89
imp 6639 35618
imp 35619 89
imp 35620 89
all 35621
imp 35622 89
imp 35623 89
all 35624
imp 35625 89
spec 1734 253 30072
spec 35626 1094 35627
s 3289
+ 35629 1
= 35630 6626
imp 35631 89
all 35632
imp 35633 89
+ 6631 3289
= 17 35635
imp 35636 89
all 35637
imp 35638 89
imp 35639 89
imp 35634 35640
imp 35641 89
imp 35642 21932
imp 35643 89
imp 35644 89
imp 387 35645
imp 35646 89
imp 35647 89
all 35648
imp 35649 89
imp 35650 89
all 35651
imp 35652 89
s 3101
+ 35654 1
= 35655 6989
imp 35656 89
all 35657
imp 35658 89
+ 6994 3101
= 17 35660
imp 35661 89
all 35662
imp 35663 89
imp 35664 89
imp 35659 35665
imp 35666 89
imp 35667 21958
imp 35668 89
imp 35669 89
imp 387 35670
imp 35671 89
imp 35672 89
all 35673
imp 35674 89
imp 35675 89
all 35676
imp 35677 89
= 127 35635
imp 35679 89
all 35680
imp 35681 89
imp 35682 89
imp 35634 35683
imp 35684 89
= 653 432
imp 35686 89
all 35687
imp 35688 89
imp 35689 89
imp 430 35690
imp 35691 89
imp 35692 89
imp 21918 35693
imp 35694 89
imp 35695 89
imp 29809 35696
imp 35697 89
imp 35698 89
all 35699
imp 35700 89
imp 35701 89
all 35702
imp 35703 89
imp 6643 35704
all 35705
imp 35706 89
imp 35685 35707
imp 35708 89
imp 35709 89
imp 30136 35710
imp 35711 89
imp 35712 89
all 35713
imp 35714 89
spec 35676 5 5698
spec 35713 1 5698
= 866 4401
imp 35718 89
all 35719
imp 35720 89
imp 35721 30201
spec 35605 0 5698
spec 35722 51 35723
spec 1395 653 5698
mp 30185 35724 35725
mp 30177 35726 5698
mp 387 5698 35727
mp 29019 5698 5698
imp 3002 89
= 423 30235
imp 35731 89
all 35732
imp 35733 89
+ 30240 69
= 405 35735
imp 35736 89
all 35737
imp 35738 89
imp 35739 89
imp 35734 35740
imp 35741 89
imp 35742 89
imp 4302 35743
imp 35744 89
imp 35745 89
imp 30584 35746
imp 35747 89
imp 35748 89
all 35749
imp 35750 89
imp 35751 89
all 35752
* 424 405
s 35754
= 423 35755
imp 35756 89
all 35757
imp 35758 89
* 1 35755
+ 35760 69
= 412 35761
imp 35762 89
all 35763
imp 35764 89
imp 35765 89
imp 35759 35766
imp 35767 89
imp 35768 89
imp 21918 35769
imp 35770 89
imp 35771 89
imp 30799 35772
imp 35773 89
imp 35774 89
all 35775
imp 35776 89
imp 35777 89
all 35778
imp 35779 89
imp 4509 35780
spec 35781 1 5698
mp 4230 35782 5698
* 256 600
s 35784
= 7 35785
imp 35786 89
all 35787
imp 35788 89
* 1 35785
+ 35790 5
= 1778 35791
imp 35792 89
all 35793
imp 35794 89
imp 35795 89
imp 35789 35796
imp 35797 89
imp 35798 7836
imp 35799 89
imp 35800 89
all 35801
imp 35802 89
* 558 255
s 35804
= 423 35805
imp 35806 89
all 35807
imp 35808 89
* 1 35805
+ 35810 69
= 653 35811
imp 35812 89
all 35813
imp 35814 89
imp 35815 89
imp 35809 35816
imp 35817 89
imp 35818 89
imp 35803 35819
imp 35820 89
imp 35821 89
imp 35283 35822
imp 35823 89
imp 35824 89
all 35825
imp 35826 89
imp 35827 89
all 35828
imp 35829 89
= 184 749
imp 35831 89
all 35832
imp 35833 89
+ 754 17
= 405 35835
imp 35836 89
all 35837
imp 35838 89
imp 35839 89
imp 35834 35840
imp 35841 89
* 654 1778
s 35843
= 7 35844
imp 35845 89
all 35846
imp 35847 89
* 1 35844
+ 35849 5
= 695 35850
imp 35851 89
all 35852
imp 35853 89
imp 35854 89
imp 35848 35855
imp 35856 89
imp 35857 5937
imp 35858 89
imp 35859 89
all 35860
imp 35861 89
* 1866 653
s 35863
= 423 35864
imp 35865 89
all 35866
imp 35867 89
* 1 35864
+ 35869 69
= 405 35870
imp 35871 89
all 35872
imp 35873 89
imp 35874 89
imp 35868 35875
imp 35876 89
imp 35877 89
imp 35862 35878
imp 35879 89
imp 35880 89
imp 35842 35881
imp 35882 89
imp 35883 89
all 35884
imp 35885 89
imp 35886 89
all 35887
imp 35888 89
= 388 1286
imp 35890 89
all 35891
imp 35892 89
+ 1291 127
= 653 35894
imp 35895 89
all 35896
imp 35897 89
imp 35898 89
imp 35893 35899
imp 35900 89
+ 14698 1
= 35902 35805
imp 35903 89
all 35904
imp 35905 89
+ 35810 163
= 653 35907
imp 35908 89
all 35909
imp 35910 89
imp 35911 89
imp 35906 35912
imp 35913 89
imp 35914 89
imp 35803 35915
imp 35916 89
imp 35917 89
imp 35901 35918
imp 35919 89
imp 35920 89
all 35921
imp 35922 89
spec 35887 5 5698
spec 35921 1 5698
= 388 4952
imp 35926 89
all 35927
imp 35928 89
= 254 5205
imp 35930 89
all 35931
imp 35932 89
imp 1330 1299
imp 35933 35934
imp 30345 2496
all 35936
spec 35937 17 5698
spec 35935 5 35938
mp 35929 35939 5698
mp 30584 35940 5698
mp 351 5698 35941
mp 4302 5698 5698
= 4031 4952
imp 35944 89
all 35945
imp 35946 89
= 15081 5205
imp 35948 89
all 35949
imp 35950 89
* 558 405
s 35952
= 7 35953
imp 35954 89
all 35955
imp 35956 89
* 1 35953
+ 35958 5
= 412 35959
imp 35960 89
all 35961
imp 35962 89
imp 35963 89
imp 35957 35964
imp 35965 89
= 7 35805
imp 35967 89
all 35968
imp 35969 89
+ 35810 5
= 653 35971
imp 35972 89
all 35973
imp 35974 89
imp 35975 89
imp 35970 35976
imp 35977 89
imp 35966 35978
imp 35951 35979
spec 35937 183 5698
spec 35980 59 35981
= 388 487
imp 35983 89
all 35984
imp 35985 89
= 15081 6
imp 35987 89
all 35988
imp 35989 89
imp 13653 35990
spec 190 183 5698
spec 35991 477 35992
mp 35986 35993 5698
mp 35947 35982 35994
mp 35742 35995 5698
mp 439 35943 35996
intro 35997
mp 4304 35942 35998
intro 35999
mp 4307 35925 36000
intro 36001
mp 35923 35924 36002
intro 36003
intro 36004
mp 35742 5698 5698
intro 36006
intro 36007
mp 35744 5698 36008
intro 36009
dne 36010
mp 35742 36005 36011
intro 36012
intro 35943
intro 36014
mp 35744 5698 36015
intro 36016
dne 36017
mp 4302 36013 36018
intro 36019
mp 35745 5698 5698
intro 36021
intro 36022
mp 35747 5698 36023
intro 36024
dne 36025
mp 35745 36020 36026
intro 36027
mp 30584 5698 5698
intro 36029
intro 36030
mp 35747 5698 36031
intro 36032
dne 36033
mp 30584 36028 36034
intro 36035
mp 35748 36036 5698
mp 35889 5698 36037
intro 36038
gen 36039
mp 35750 5698 36040
intro 36041
dne 36042
mp 35830 5698 36043
intro 36044
gen 36045
mp 35753 35783 36046
intro 36047
dne 36048
intro 36049
= 8 412
imp 36051 89
all 36052
imp 36053 89
spec 224 405 14349
spec 1475 405 20870
mp 5746 36056 5698
mp 36054 36055 36057
mp 35730 36058 5698
mp 4230 36050 36059
mp 4313 5698 36060
intro 36061
= 423 29456
imp 36063 89
all 36064
imp 36065 89
+ 29461 69
= 653 36067
imp 36068 89
all 36069
imp 36070 89
imp 36071 89
imp 36066 36072
imp 36073 89
imp 36074 89
imp 21918 36075
imp 36076 89
imp 36077 89
imp 29616 36078
imp 36079 89
imp 36080 89
all 36081
imp 36082 89
imp 36083 89
all 36084
imp 36085 89
subst 839 1 405 5698 6333
* 4698 127
s 36088
= 4402 36089
imp 36090 89
all 36091
imp 36092 89
* 1 36089
+ 36094 412
= 142 36095
imp 36096 89
all 36097
imp 36098 89
imp 36099 89
imp 36093 36100
imp 36101 89
s 3231
+ 36103 1
* 6987 127
s 36105
= 36104 36106
imp 36107 89
all 36108
imp 36109 89
* 1 36106
+ 36111 3231
= 142 36112
imp 36113 89
all 36114
imp 36115 89
imp 36116 89
imp 36110 36117
imp 36118 89
imp 36119 89
imp 22003 36120
imp 36121 89
imp 36122 89
imp 36102 36123
imp 36124 89
imp 36125 89
all 36126
imp 36127 89
* 4952 142
s 36129
= 184 36130
imp 36131 89
all 36132
imp 36133 89
* 1 36130
+ 36135 17
= 255 36136
imp 36137 89
all 36138
imp 36139 89
imp 36140 89
imp 36134 36141
imp 36142 89
imp 22288 3380
imp 36144 89
imp 36145 89
all 36146
imp 36147 89
* 7021 142
s 36149
= 423 36150
imp 36151 89
all 36152
imp 36153 89
* 1 36150
+ 36155 69
= 255 36156
imp 36157 89
all 36158
imp 36159 89
imp 36160 89
imp 36154 36161
imp 36162 89
imp 36163 89
imp 36148 36164
imp 36165 89
imp 36166 89
imp 36143 36167
imp 36168 89
imp 36169 89
all 36170
imp 36171 89
imp 36172 89
spec 36173 653 5698
* 4401 17
s 36175
= 8437 36176
imp 36177 89
all 36178
imp 36179 89
* 1 36176
+ 36181 405
= 127 36182
imp 36183 89
all 36184
imp 36185 89
imp 36186 89
imp 36180 36187
imp 36188 89
imp 1775 10986
imp 1789 11003
imp 1791 3009
imp 36192 89
imp 36191 36193
imp 36194 89
imp 1777 36195
imp 36196 89
imp 36190 36197
imp 36198 89
imp 36199 89
imp 21886 36200
imp 36201 89
imp 36202 89
all 36203
imp 36204 89
* 6624 17
s 36206
= 35630 36207
imp 36208 89
all 36209
imp 36210 89
* 1 36207
+ 36212 3289
= 127 36213
imp 36214 89
all 36215
imp 36216 89
imp 36217 89
imp 36211 36218
imp 36219 89
imp 36220 89
imp 36205 36221
imp 36222 89
imp 36223 89
imp 36189 36224
imp 36225 89
spec 36126 255 5698
* 4401 142
s 36228
= 8437 36229
imp 36230 89
all 36231
imp 36232 89
* 1 36229
+ 36234 405
= 255 36235
imp 36236 89
all 36237
imp 36238 89
imp 36239 89
imp 36233 36240
imp 36241 89
* 4698 255
s 36243
= 7 36244
imp 36245 89
all 36246
imp 36247 89
* 1 36244
+ 36249 5
= 653 36250
imp 36251 89
all 36252
imp 36253 89
imp 36254 89
imp 36248 36255
imp 36256 89
= 7 36089
imp 36258 89
all 36259
imp 36260 89
+ 36094 5
= 142 36262
imp 36263 89
all 36264
imp 36265 89
imp 36266 89
imp 36261 36267
imp 36268 89
imp 36257 36269
imp 30631 36270
imp 1647 829
imp 29035 36272
all 36273
spec 36274 405 5698
spec 36271 653 36275
mp 12658 36276 30651
mp 36242 36277 5698
mp 36189 5698 36278
mp 36205 5698 5698
mp 36220 36280 5698
intro 36281
mp 36223 36279 36282
intro 36283
mp 36226 36227 36284
intro 36285
mp 36128 36174 36286
intro 36287
subst 36086 405 1 36087 36288
mp 4313 5698 36289
intro 36290
mp 35730 36062 36291
intro 36292
dne 36293
intro 36294
gen 36295
mp 35381 35729 36296
intro 36297
mp 35594 35728 36298
intro 36299
mp 35597 35717 36300
intro 36301
mp 35715 35716 36302
intro 36303
intro 36304
mp 35606 5698 5698
intro 36306
intro 36307
mp 35608 5698 36308
intro 36309
dne 36310
mp 35606 36305 36311
intro 36312
intro 35729
intro 36314
mp 35608 5698 36315
intro 36316
dne 36317
mp 29019 36313 36318
intro 36319
mp 35609 36320 5698
mp 35678 5698 36321
intro 36322
gen 36323
mp 35611 5698 36324
intro 36325
dne 36326
mp 35653 5698 36327
intro 36328
gen 36329
mp 35614 35628 36330
intro 36331
dne 36332
intro 36333
mp 1818 5698 5698
intro 36335
intro 36336
mp 1820 5698 36337
intro 36338
dne 36339
mp 1818 36334 36340
intro 36341
mp 1752 5698 5698
intro 36343
intro 36344
mp 1820 5698 36345
intro 36346
dne 36347
mp 1752 36342 36348
intro 36349
mp 1821 5698 5698
intro 36351
intro 36352
mp 1823 5698 36353
intro 36354
dne 36355
mp 1821 36350 36356
intro 36357
mp 1823 5698 29724
intro 36359
dne 36360
mp 387 36358 36361
intro 36362
mp 1824 36363 5698
mp 35603 5698 36364
intro 36365
gen 36366
mp 1826 5698 36367
intro 36368
dne 36369
mp 35592 5698 36370
intro 36371
gen 36372
mp 1829 5698 36373
intro 36374
dne 36375
intro 36376
intro 36377
gen 36378
gen 36379
gen 36380
gen 36381
gen 36382
gen 36383
mp 1907 35581 36384
intro 36385
imp 1519 837
imp 870 36387
all 36388
= 28142 5
imp 36390 89
all 36391
imp 36392 89
imp 36393 89
imp 36389 36394
imp 36395 89
imp 36396 89
imp 870 36397
imp 36398 89
imp 36399 89
all 36400
+ 653 127
+ 36402 1
= 36403 5
imp 36404 89
all 36405
imp 36406 89
imp 36407 89
imp 1484 36408
imp 36409 89
imp 36410 89
imp 870 36411
imp 36412 89
imp 36413 89
all 36414
imp 36415 89
spec 1494 128 5698
spec 36416 5 36417
imp 2495 322
imp 2633 36419
all 36420
all 36421
imp 36422 89
imp 1752 36423
imp 36424 89
imp 36425 89
all 36426
imp 36427 89
imp 36428 89
all 36429
imp 36430 89
imp 1720 1687
imp 1705 36432
all 36433
all 36434
imp 36435 89
all 36436
= 8 255
imp 36438 89
all 36439
imp 36440 89
imp 36441 837
imp 870 36442
all 36443
= 14110 5
imp 36445 89
all 36446
imp 36447 89
imp 2495 1687
imp 2633 36449
all 36450
all 36451
imp 36452 89
all 36453
imp 36454 89
imp 36448 36455
imp 36444 36456
imp 870 36457
= 26995 5
imp 36459 89
all 36460
imp 36461 89
imp 6061 1687
imp 1632 36463
all 36464
all 36465
imp 36466 89
all 36467
imp 36468 89
imp 36462 36469
imp 1484 36470
imp 870 36471
all 36472
= 593 1640
imp 36474 89
all 36475
imp 36476 89
imp 36477 89
imp 1638 36478
imp 36479 89
imp 36480 1687
imp 1632 36481
all 36482
all 36483
imp 36484 89
all 36485
imp 36486 89
imp 27186 36487
imp 1484 36488
imp 870 36489
all 36490
all 36491
spec 1700 142 5698
spec 36492 127 36493
spec 36473 17 36494
spec 36458 1 36495
mp 870 36496 5698
mp 36389 36497 5698
= 14000 17877
imp 36499 89
all 36500
imp 36501 89
= 14110 36402
imp 36503 89
all 36504
imp 36505 89
imp 36407 36448
imp 36506 36507
= 26995 17
imp 36509 89
all 36510
imp 36511 89
imp 123 36462
imp 36512 36513
all 36514
spec 140 142 5698
spec 36515 18193 36516
spec 36508 1 36517
= 18193 18193
spec 36500 5 5698
refl 18193
law 36521
mp 36519 36520 36522
intro 36523
mp 36502 36518 36524
mp 36393 36525 5698
mp 28135 36498 36526
imp 6061 322
imp 3040 36528
all 36529
all 36530
imp 36531 89
imp 3351 36532
imp 36533 89
imp 36534 89
all 36535
imp 36536 89
imp 36537 89
all 36538
imp 36539 89
s 14668
= 254 36541
imp 36542 89
all 36543
imp 36544 89
* 1 36541
+ 36546 142
= 5 36547
imp 36548 89
all 36549
imp 36550 89
imp 36551 89
imp 36545 36552
imp 36553 89
= 142 965
imp 36555 89
all 36556
imp 36557 89
imp 36558 89
imp 963 36559
imp 36560 89
= 127 965
imp 36562 89
all 36563
imp 36564 89
imp 36565 89
imp 963 36566
imp 36567 89
imp 36561 36568
imp 2633 36569
all 36570
all 36571
imp 36572 89
imp 36554 36573
imp 36574 89
imp 36575 89
all 36576
imp 36441 912
imp 870 36578
all 36579
= 8 653
imp 36581 89
all 36582
imp 36583 89
imp 36584 1618
imp 870 36585
all 36586
* 654 142
s 36588
= 184 36589
imp 36590 89
all 36591
imp 36592 89
* 1 36589
+ 36594 17
= 5 36595
imp 36596 89
all 36597
imp 36598 89
imp 36599 89
imp 36593 36600
imp 36601 89
= 255 1640
imp 36603 89
all 36604
imp 36605 89
imp 36606 89
imp 1638 36607
imp 36608 89
imp 36609 1654
imp 3040 36610
all 36611
all 36612
imp 36613 89
imp 36602 36614
imp 36615 89
imp 36616 89
all 36617
imp 36618 89
imp 1481 36619
imp 36587 36620
imp 1089 36621
imp 1481 1523
imp 870 36623
all 36624
= 5 29609
imp 36626 89
all 36627
imp 36628 89
imp 36629 89
imp 29608 36630
imp 36631 89
= 653 1713
imp 36633 89
all 36634
imp 36635 89
imp 36636 89
imp 1711 36637
imp 36638 89
= 127 1713
imp 36640 89
all 36641
imp 36642 89
imp 36643 89
imp 1711 36644
imp 36645 89
imp 36639 36646
imp 1632 36647
all 36648
all 36649
imp 36650 89
imp 36632 36651
imp 36652 89
imp 36653 89
all 36654
imp 36655 89
imp 1519 36656
imp 36625 36657
imp 1515 36658
all 36659
spec 1670 1 5698
spec 1669 5 36661
spec 36660 127 36662
spec 36622 17 36663
mp 1458 36664 5698
mp 36580 36665 5698
= 36403 17
imp 36667 89
all 36668
imp 36669 89
= 128 36402
imp 36671 89
all 36672
imp 36673 89
+ 405 142
= 143 36675
imp 36676 89
all 36677
imp 36678 89
+ 36675 1
= 36680 5
imp 36681 89
all 36682
imp 36683 89
imp 36684 1680
imp 36679 36685
imp 123 28135
imp 33300 36687
all 36688
spec 140 17 5698
spec 36689 17877 36690
spec 36686 5 36691
= 18481 17877
spec 36672 255 5698
spec 27161 255 27162
mp 36693 36694 36695
intro 36696
mp 36674 36692 36697
mp 36670 36698 5698
mp 132 36666 36699
imp 5811 322
imp 25584 36701
all 36702
all 36703
imp 36704 89
imp 4226 36705
imp 36706 89
imp 36707 89
all 36708
imp 36709 89
imp 36710 89
all 36711
imp 36712 89
spec 36711 1 5698
imp 2495 36568
imp 2633 36715
all 36716
all 36717
imp 36718 89
imp 36554 36719
imp 36720 89
spec 36535 17 5698
mp 36554 5698 5698
= 255 30284
imp 36724 89
all 36725
imp 36726 89
imp 36727 89
imp 30282 36728
imp 36729 89
= 142 30284
imp 36731 89
all 36732
imp 36733 89
imp 36734 89
imp 30282 36735
imp 36736 89
imp 36730 36737
imp 20248 36738
= 255 1713
imp 36740 89
all 36741
imp 36742 89
imp 36743 89
imp 1711 36744
imp 36745 89
imp 36639 36746
imp 25584 36747
all 36748
spec 36749 5 5698
spec 36739 1 36750
mp 2633 36751 5698
imp 12903 36730
imp 20248 36753
imp 5811 36639
imp 25584 36755
all 36756
spec 36757 5 5698
spec 36754 1 36758
mp 2633 36759 5698
mp 2495 36760 5698
mp 36561 36752 36761
intro 36762
intro 36763
gen 36764
gen 36765
mp 36718 36723 36766
intro 36767
mp 36721 36722 36768
intro 36769
mp 36537 36714 36770
intro 36771
intro 36772
mp 36572 5698 5698
intro 36774
intro 36775
mp 36574 5698 36776
intro 36777
dne 36778
mp 36572 36773 36779
intro 36780
intro 36723
intro 36782
mp 36574 5698 36783
intro 36784
dne 36785
mp 36554 36781 36786
intro 36787
mp 36575 36788 5698
mp 36713 5698 36789
intro 36790
gen 36791
mp 36577 36700 36792
intro 36793
dne 36794
mp 36540 5698 36795
intro 36796
gen 36797
mp 36437 36527 36798
intro 36799
dne 36800
intro 36801
mp 36393 5698 5698
intro 36803
intro 36804
mp 36395 5698 36805
intro 36806
dne 36807
mp 36393 36802 36808
intro 36809
mp 36389 5698 5698
intro 36811
intro 36812
mp 36395 5698 36813
intro 36814
dne 36815
mp 36389 36810 36816
intro 36817
mp 36396 5698 5698
intro 36819
intro 36820
mp 36398 5698 36821
intro 36822
dne 36823
mp 36396 36818 36824
intro 36825
mp 870 5698 5698
intro 36827
intro 36828
mp 36398 5698 36829
intro 36830
dne 36831
mp 870 36826 36832
intro 36833
mp 36399 36834 5698
mp 36431 5698 36835
intro 36836
gen 36837
mp 36401 36418 36838
intro 36839
dne 36840
gen 36841
gen 36842
gen 36843
gen 36844
mp 1737 36386 36845
intro 36846
imp 1720 36568
imp 957 36848
all 36849
all 36850
imp 36851 89
all 36852
imp 36853 89
imp 1481 36854
all 36855
spec 36855 5 5698
mp 13978 36857 14026
intro 36858
imp 12743 36848
all 36860
all 36861
imp 36862 89
all 36863
imp 36864 89
imp 1129 36865
imp 36855 36866
all 36867
imp 2444 1688
all 36869
all 36870
imp 36871 89
all 36872
imp 36873 89
imp 31070 36874
ind 36855
= 0 315
imp 36877 89
all 36878
imp 36879 89
imp 36880 89
imp 313 36881
imp 36882 89
imp 972 36883
imp 2444 36884
all 36885
all 36886
spec 36872 0 5698
mp 36887 36888 31088
intro 36889
intro 36890
mp 36875 36876 36891
mp 1481 5698 5698
= 184 256
imp 36894 89
all 36895
imp 36896 89
imp 2495 1654
imp 36897 36898
all 36899
all 36900
imp 36901 89
all 36902
imp 36903 89
imp 30291 89
all 36905
imp 1720 89
all 36907
imp 36908 89
= 477 315
imp 36910 89
all 36911
imp 36912 89
imp 36913 89
imp 313 36914
imp 36915 89
imp 36916 89
all 36917
imp 36918 89
all 36919
spec 1418 255 5698
spec 36920 142 36921
spec 36909 5 36922
imp 6061 36646
imp 2544 36924
all 36925
all 36926
imp 36927 89
all 36928
imp 36929 89
= 5 35276
imp 36931 89
all 36932
imp 36933 89
imp 36934 89
imp 35275 36935
imp 36936 89
imp 36746 36646
imp 1705 36938
all 36939
all 36940
imp 36941 89
imp 36937 36942
imp 36943 89
imp 36944 89
all 36945
imp 36441 2340
imp 870 36947
all 36948
= 5 35835
imp 36950 89
all 36951
imp 36952 89
imp 36953 89
imp 35834 36954
imp 36955 89
= 653 2488
imp 36957 89
all 36958
imp 36959 89
imp 36960 89
imp 2486 36961
imp 36962 89
= 127 2488
imp 36964 89
all 36965
imp 36966 89
imp 36967 89
imp 2486 36968
imp 36969 89
imp 36963 36970
imp 2633 36971
all 36972
all 36973
imp 36974 89
imp 36956 36975
imp 36976 89
imp 36977 89
all 36978
imp 36979 89
imp 36441 36980
imp 36949 36981
imp 3549 36982
imp 1481 1834
imp 870 36984
all 36985
= 5 30792
imp 36987 89
all 36988
imp 36989 89
imp 36990 89
imp 30791 36991
imp 36992 89
= 405 6054
imp 36994 89
all 36995
imp 36996 89
imp 36997 89
imp 6052 36998
imp 36999 89
= 127 6054
imp 37001 89
all 37002
imp 37003 89
imp 37004 89
imp 6052 37005
imp 37006 89
imp 37000 37007
imp 1632 37008
all 37009
all 37010
imp 37011 89
imp 36993 37012
imp 37013 89
imp 37014 89
all 37015
imp 37016 89
imp 36584 37017
imp 36986 37018
imp 19965 37019
all 37020
= 412 1640
imp 37022 89
all 37023
imp 37024 89
imp 37025 89
imp 1638 37026
imp 37027 89
imp 37028 1654
imp 1632 37029
all 37030
all 37031
imp 37032 89
imp 1628 37033
imp 37034 89
imp 37035 89
all 37036
imp 37037 89
imp 1481 37038
imp 1621 37039
imp 1089 37040
all 37041
all 37042
spec 1670 5 5698
spec 37043 127 37044
spec 37021 17 37045
spec 36983 1 37046
mp 1515 37047 5698
= 8 405
imp 37049 89
all 37050
imp 37051 89
imp 37052 2340
imp 870 37053
spec 37054 1 5698
mp 870 37055 5698
= 143 653
imp 37057 89
all 37058
imp 37059 89
imp 28135 123
imp 31950 37061
spec 140 1 5698
spec 139 127 37063
spec 37062 255 37064
mp 1519 37065 5698
mp 37060 37066 5698
mp 36584 37056 37067
intro 37068
intro 37069
gen 37070
mp 1526 37048 37071
= 26995 142
imp 37073 89
all 37074
imp 37075 89
imp 27186 123
imp 30440 37077
spec 139 653 37063
spec 37078 127 37079
imp 1330 36054
= 8 477
imp 37082 89
all 37083
imp 37084 89
imp 2495 37085
all 37086
= 8 487
imp 37088 89
all 37089
imp 37090 89
imp 30780 37091
all 37092
all 37093
spec 1675 653 5698
spec 37094 255 37095
spec 37087 17 37096
spec 37081 1 37097
mp 30291 37098 5698
mp 37052 37080 37099
mp 37076 37100 5698
mp 1519 37072 37101
imp 5811 36970
imp 5723 37103
all 37104
all 37105
imp 37106 89
all 37107
imp 37108 89
spec 37107 1 5698
imp 19918 89
= 653 1212
imp 37112 89
all 37113
imp 37114 89
imp 37115 89
imp 1210 37116
imp 37117 89
= 142 1212
imp 37119 89
all 37120
imp 37121 89
imp 37122 89
imp 1210 37123
imp 37124 89
imp 37118 37125
imp 27441 37126
= 255 6054
imp 37128 89
all 37129
imp 37130 89
imp 37131 89
imp 6052 37132
imp 37133 89
imp 37000 37134
imp 3040 37135
all 37136
spec 37137 5 5698
spec 37127 1 37138
mp 1705 37139 5698
imp 1259 37118
imp 27441 37141
imp 4446 37000
imp 3040 37143
all 37144
spec 37145 5 5698
spec 37142 1 37146
mp 1705 37147 5698
mp 6061 37148 5698
mp 36746 37140 37149
intro 37150
spec 30442 255 30443
spec 30445 255 30446
mp 2544 37153 5698
mp 31955 37152 37154
mp 37111 37155 5698
mp 1705 37151 37156
mp 36646 5698 37157
intro 37158
* 6 412
s 37160
= 184 37161
imp 37162 89
all 37163
imp 37164 89
* 1 37161
+ 37166 17
= 142 37167
imp 37168 89
all 37169
imp 37170 89
imp 37171 89
imp 37165 37172
imp 37173 89
subst 913 5 255 5698 6309
* 654 477
s 37176
= 7 37177
imp 37178 89
all 37179
imp 37180 89
* 1 37177
+ 37182 5
= 487 37183
imp 37184 89
all 37185
imp 37186 89
imp 37187 89
imp 37181 37188
imp 37189 89
= 142 21496
imp 37191 89
all 37192
imp 37193 89
imp 37194 89
imp 21494 37195
imp 37196 89
= 254 37177
imp 37198 89
all 37199
imp 37200 89
+ 37182 142
= 487 37202
imp 37203 89
all 37204
imp 37205 89
imp 37206 89
imp 37201 37207
imp 37208 89
* 4211 487
s 37210
= 3339 37211
imp 37212 89
all 37213
imp 37214 89
* 1 37211
+ 37216 255
= 593 37217
imp 37218 89
all 37219
imp 37220 89
imp 37221 89
imp 37215 37222
imp 37223 89
= 7 37211
imp 37225 89
all 37226
imp 37227 89
+ 37216 5
= 593 37229
imp 37230 89
all 37231
imp 37232 89
imp 37233 89
imp 37228 37234
imp 37235 89
imp 37236 20218
imp 37224 37237
* 4401 593
s 37239
= 184 37240
imp 37241 89
all 37242
imp 37243 89
* 1 37240
+ 37245 17
= 497 37246
imp 37247 89
all 37248
imp 37249 89
imp 37250 89
imp 37244 37251
imp 37252 89
= 7 37240
imp 37254 89
all 37255
imp 37256 89
+ 37245 5
= 497 37258
imp 37259 89
all 37260
imp 37261 89
imp 37262 89
imp 37257 37263
imp 37264 89
imp 37265 119
imp 37253 37266
all 37267
= 184 12967
imp 37269 89
all 37270
imp 37271 89
+ 12972 17
= 600 37273
imp 37274 89
all 37275
imp 37276 89
imp 37277 89
imp 37272 37278
imp 37279 89
imp 12980 119
imp 37280 37281
all 37282
all 37283
= 1778 344
imp 37285 89
all 37286
imp 37287 89
imp 37288 89
imp 342 37289
imp 37290 89
= 1778 356
imp 37292 89
all 37293
imp 37294 89
imp 37295 89
imp 355 37296
imp 37297 89
imp 37298 119
imp 37291 37299
all 37300
all 37301
all 37302
spec 369 477 5698
spec 37303 412 37304
spec 37284 255 37305
spec 37268 127 37306
spec 37238 1 37307
mp 37209 37308 5698
mp 37190 37309 5698
subst 37197 127 1 37310 5698
intro 37311
* 6 487
s 37313
= 184 37314
imp 37315 89
all 37316
imp 37317 89
* 1 37314
+ 37319 17
= 593 37320
imp 37321 89
all 37322
imp 37323 89
imp 37324 89
imp 37318 37325
imp 37326 89
refl 255
law 37328
subst 3216 255 5 37175 37329
subst 37327 5 255 37330 5698
mp 37190 37312 37331
subst 37174 255 5 37175 37332
mp 36646 5698 37333
intro 37334
mp 37111 37159 37335
intro 37336
dne 37337
intro 37338
intro 37339
gen 37340
gen 37341
mp 36927 37110 37342
intro 37343
intro 37344
mp 36941 5698 5698
intro 37346
intro 37347
mp 36943 5698 37348
intro 37349
dne 37350
mp 36941 37345 37351
intro 37352
mp 36937 5698 5698
intro 37354
intro 37355
mp 36943 5698 37356
intro 37357
dne 37358
mp 36937 37353 37359
intro 37360
mp 36944 37361 5698
mp 37109 5698 37362
intro 37363
gen 37364
mp 36946 37102 37365
intro 37366
dne 37367
mp 36930 5698 37368
intro 37369
gen 37370
mp 36906 36923 37371
intro 37372
dne 37373
mp 36904 5698 37374
intro 37375
gen 37376
mp 36853 36893 37377
intro 37378
dne 37379
intro 37380
imp 201 123
imp 15169 37382
spec 139 208 37063
spec 37383 17 37384
spec 117 1 5698
mp 117 37385 37386
mp 1129 37387 5698
mp 1481 37381 37388
intro 37389
intro 37390
gen 37391
mp 36868 36892 37392
mp 36856 36859 37393
intro 37394
intro 37395
intro 37396
gen 37397
gen 37398
gen 37399
gen 37400
mp 1701 36847 37401
intro 37402
mp 319 5698 5698
intro 37404
intro 37405
mp 321 5698 37406
intro 37407
dne 37408
+ 5 314
= 37410 142
spec 31948 314 5698
* 5 338
+ 17 37413
= 37414 1
refl 142
law 37416
subst 3810 142 315 5698 37417
spec 15777 314 15778
subst 37415 315 142 37418 37419
mp 37411 37412 37420
intro 37421
mp 31950 5698 37422
intro 37423
gen 37424
mp 318 37409 37425
intro 37426
dne 37427
intro 37428
gen 37429
gen 37430
gen 37431
gen 37432
mp 1676 37403 37433
intro 37434
* 6 255
s 37436
* 37437 1
* 1286 17
s 37439
= 37438 37440
imp 37441 89
all 37442
imp 37443 89
imp 1093 37444
all 37445
imp 37446 89
all 37447
imp 219 1523
imp 870 37449
all 37450
* 6 653
s 37452
* 37453 1
* 30278 17
s 37455
= 37454 37456
imp 37457 89
all 37458
imp 37459 89
imp 1129 37460
all 37461
imp 37462 89
all 37463
imp 37464 89
imp 37451 37465
imp 1515 37466
spec 1580 17 5698
spec 37467 5 37468
mp 1089 37469 5698
mp 1621 37470 5698
= 5 35894
imp 37472 89
all 37473
imp 37474 89
imp 37475 89
imp 35893 37476
imp 37477 89
imp 1720 36646
imp 1705 37479
all 37480
all 37481
imp 37482 89
imp 37478 37483
imp 37484 89
imp 37485 89
all 37486
imp 37487 89
* 338 5
s 37489
* 337 255
+ 37491 17
* 37490 37492
+ 255 37493
= 37494 344
imp 37495 89
all 37496
imp 37497 89
imp 37498 89
imp 342 37499
imp 37500 89
* 749 127
s 37502
* 748 405
+ 37504 142
* 37503 37505
+ 405 37506
= 37507 1640
imp 37508 89
all 37509
imp 37510 89
imp 37511 89
imp 1638 37512
imp 37513 89
imp 1647 37514
imp 1632 37515
all 37516
all 37517
imp 37518 89
imp 37501 37519
imp 37520 89
s 323
* 308 142
+ 37523 5
* 37522 37524
+ 142 37525
spec 37486 37526 5698
= 25 337
imp 37528 89
all 37529
imp 37530 89
spec 13792 308 13793
= 143 337
imp 37533 89
all 37534
imp 37535 89
= 128 255
imp 37537 89
all 37538
imp 37539 89
imp 28135 136
imp 37540 37541
spec 28082 127 28083
spec 37542 308 37543
mp 31867 37544 5698
+ 30186 1
= 37546 337
imp 37547 89
all 37548
imp 37549 89
= 143 30186
imp 37551 89
all 37552
imp 37553 89
= 14000 27601
imp 37555 89
all 37556
imp 37557 89
+ 27601 1
= 37559 5
imp 37560 89
all 37561
imp 37562 89
imp 37563 28135
imp 37558 37564
= 14110 17
imp 37566 89
all 37567
imp 37568 89
imp 123 36448
imp 37569 37570
all 37571
spec 140 127 5698
spec 37572 14603 37573
spec 37565 308 37574
= 127 14603
spec 33367 14603 33368
= 1 30186
refl 14603
law 37579
subst 37578 14603 127 17119 37580
mp 37576 37577 37581
mp 37554 37575 37582
= 37559 261
imp 37584 89
all 37585
imp 37586 89
imp 28135 37587
imp 19773 37588
= 866 256
imp 37590 89
all 37591
imp 37592 89
+ 14538 1
= 37594 1738
imp 37595 89
all 37596
imp 37597 89
imp 123 37598
imp 37593 37599
all 37600
= 37594 163
imp 37602 89
all 37603
imp 37604 89
imp 123 37605
imp 1089 37606
all 37607
all 37608
spec 172 51 5698
spec 37609 183 37610
spec 37601 127 37611
spec 37589 127 37612
spec 1395 17 5698
mp 19769 37613 37614
spec 107 127 5698
mp 14092 37615 37616
mp 37550 37583 37617
mp 37536 37545 37618
mp 37531 37532 37619
mp 342 5698 37620
* 1 37524
+ 37622 142
* 37623 309
+ 37624 5
= 37526 37625
spec 37496 37623 5698
s 1595
* 37628 37492
+ 255 37629
* 1 37492
+ 37631 255
* 37632 338
+ 37633 17
= 37630 37634
* 1286 1
s 37636
* 1285 653
+ 37638 5
* 37637 37639
+ 653 37640
* 1 37639
+ 37642 653
* 37643 1286
+ 37644 5
= 37641 37645
all 37646
* 749 1
s 37648
* 748 17
+ 37650 5
* 37649 37651
+ 17 37652
* 1 37651
+ 37654 17
* 37655 749
+ 37656 5
= 37653 37657
all 37658
all 37659
spec 1593 308 5698
spec 37660 142 37661
spec 37647 5 37662
spec 37635 1 37663
mp 37626 37627 37664
intro 37665
mp 37498 37621 37666
intro 37667
mp 37501 5698 37668
* 1634 1
= 37670 37506
imp 37671 89
all 37672
imp 37673 89
* 407 1
= 37675 5
imp 37676 89
all 37677
imp 37678 89
+ 412 5
= 37680 30792
imp 37681 89
all 37682
imp 37683 89
imp 37684 89
imp 30791 37685
imp 37686 89
imp 37679 37687
imp 30799 37688
+ 37638 127
* 37440 37690
= 184 472
imp 37692 89
all 37693
imp 37694 89
+ 478 17
= 477 37696
imp 37697 89
all 37698
imp 37699 89
imp 37700 89
imp 37695 37701
imp 37702 89
* 472 1
= 37704 5
imp 37705 89
all 37706
imp 37707 89
+ 477 5
= 37709 37696
imp 37710 89
all 37711
imp 37712 89
imp 37713 89
imp 37695 37714
imp 37715 89
imp 37708 37716
imp 37703 37717
all 37718
= 184 12890
imp 37720 89
all 37721
imp 37722 89
+ 12895 17
= 487 37724
imp 37725 89
all 37726
imp 37727 89
imp 37728 89
imp 37723 37729
imp 37730 89
* 12890 1
= 37732 5
imp 37733 89
all 37734
imp 37735 89
+ 487 5
= 37737 37724
imp 37738 89
all 37739
imp 37740 89
imp 37741 89
imp 37723 37742
imp 37743 89
imp 37736 37744
imp 37731 37745
all 37746
all 37747
= 593 344
imp 37749 89
all 37750
imp 37751 89
imp 37752 89
imp 342 37753
imp 37754 89
+ 593 5
= 37756 344
imp 37757 89
all 37758
imp 37759 89
imp 37760 89
imp 342 37761
imp 37762 89
imp 1599 37763
imp 37755 37764
all 37765
all 37766
all 37767
spec 1613 653 5698
spec 37768 255 37769
spec 37748 5 37770
spec 37719 1 37771
spec 37689 37691 37772
mp 1647 37773 5698
= 37670 37503
imp 37775 89
all 37776
imp 37777 89
* 35249 142
s 37779
= 37675 37780
imp 37781 89
all 37782
imp 37783 89
* 37780 5
= 37675 37785
imp 37786 89
all 37787
imp 37788 89
imp 37784 37789
= 37704 17
imp 37791 89
all 37792
imp 37793 89
= 37704 69
imp 37795 89
all 37796
imp 37797 89
imp 37794 37798
all 37799
spec 1473 37437 5698
spec 37800 37440 37801
spec 37790 37690 37802
* 6 405
s 37804
* 37805 1
= 37806 37780
imp 37807 89
all 37808
imp 37809 89
imp 1756 37810
spec 37811 5 5698
mp 1632 37812 5698
mp 37778 37803 37813
mp 37674 37774 37814
intro 37815
intro 37816
gen 37817
gen 37818
mp 37518 37669 37819
intro 37820
mp 37521 37527 37821
intro 37822
mp 37488 5698 37823
intro 37824
gen 37825
mp 37448 37471 37826
intro 37827
dne 37828
intro 37829
intro 37830
intro 37831
gen 37832
gen 37833
gen 37834
gen 37835
mp 1671 37435 37836
intro 37837
mp 342 5698 5698
intro 37839
intro 37840
mp 350 5698 37841
intro 37842
dne 37843
mp 342 5698 37844
mp 348 5698 5698
intro 37846
intro 37847
mp 350 5698 37848
intro 37849
dne 37850
= 17039 35894
imp 37852 89
all 37853
imp 37854 89
= 37636 17
imp 37856 89
all 37857
+ 405 127
+ 754 142
= 37859 37860
imp 37861 89
all 37862
imp 37863 89
* 8 1286
+ 37865 127
= 17039 37866
spec 37862 8 5698
* 18 749
+ 37869 142
= 18556 37870
* 5 1286
+ 37872 127
subst 3002 653 37873 5698 16536
* 17 749
+ 37875 142
+ 37876 1
= 37877 37870
* 749 5
= 1 37879
refl 37636
law 37881
subst 37880 37636 17 5698 37882
subst 2099 17 37636 37883 6205
+ 37876 37879
= 37885 1
* 1 6884
* 5 6884
+ 2445 127
+ 37888 37889
+ 5 37890
+ 9658 37891
+ 37887 37892
+ 1 37893
= 1 37870
= 37870 1
+ 37888 2445
+ 5 37897
+ 9658 37898
+ 37887 37899
+ 1 37900
+ 37901 127
* 17 7517
+ 37903 18220
+ 17 37904
+ 2584 37905
+ 9663 37906
+ 5 37907
+ 37908 142
= 37909 1
+ 37900 127
+ 1 37911
+ 37907 142
+ 5 37913
= 37914 8
= 37913 1
+ 37899 127
+ 37887 37917
+ 37906 142
+ 9663 37919
+ 9663 1
= 37920 37921
= 37919 1
+ 37898 127
+ 9658 37924
+ 37905 142
+ 2584 37926
= 37927 18153
= 37926 1
+ 37897 127
+ 5 37930
+ 37904 142
+ 17 37932
= 37933 25
+ 37904 1
+ 37903 18225
= 37935 37936
* 127 7527
+ 37938 5
+ 37939 1
+ 37938 8
= 37940 37941
all 37942
spec 23 37888 5698
spec 37943 2445 37944
spec 37937 127 37945
refl 37931
law 37947
subst 37934 37930 37890 37946 37948
+ 37905 1
+ 17 37935
= 37950 37951
spec 15830 37897 15831
spec 37952 127 37953
subst 37929 37931 37891 37949 37954
refl 37925
law 37956
subst 37928 37924 37891 37955 37957
+ 37906 1
+ 2584 37950
= 37959 37960
spec 18551 37898 18552
spec 37961 127 37962
subst 37923 37925 37892 37958 37963
refl 37918
law 37965
subst 37922 37917 37892 37964 37966
+ 37907 1
+ 9663 37959
= 37968 37969
* 17 7527
+ 37971 5
+ 37972 1
+ 37971 8
= 37973 37974
all 37975
spec 23 37887 5698
spec 37976 37899 37977
spec 37970 127 37978
subst 37916 37918 37893 37967 37979
refl 37912
law 37981
subst 37915 37911 37893 37980 37982
+ 37908 1
+ 5 37968
= 37984 37985
spec 22 37900 19181
spec 37986 127 37987
subst 37910 37912 37894 37983 37988
= 37870 14913
= 37869 1
+ 6884 255
+ 51 37992
* 13 37993
+ 7517 653
+ 51 37995
* 28004 37996
= 37997 1
+ 37887 9658
+ 1 37999
+ 38000 37898
+ 9663 2584
+ 5 38002
+ 38003 37905
= 38004 1
+ 37999 37898
+ 1 38006
+ 38002 37905
+ 5 38008
= 38009 8
+ 38002 1
+ 9663 18153
= 38011 38012
spec 37976 9658 37977
spec 38013 37898 38014
refl 38007
law 38016
subst 38010 38006 37900 38015 38017
+ 38003 1
+ 5 38011
= 38019 38020
spec 22 37999 19181
spec 38021 37898 38022
subst 38005 38007 37901 38018 38023
* 1 37993
* 5 37993
+ 38025 38026
* 5 37996
* 17 37996
+ 38028 38029
= 38030 1
+ 38000 38026
+ 38003 38029
= 38033 38019
= 38029 1
* 5 37992
+ 15236 38036
* 17 37995
+ 6311 38038
= 38039 1
+ 5 38036
+ 17 38038
= 38042 25
* 17 16725
+ 37903 70
= 38044 38045
* 127 8
+ 163 498
= 38047 38048
all 38049
spec 74 5 5698
spec 38050 6884 38051
spec 38046 255 38052
refl 38041
law 38054
subst 38043 38036 37897 38053 38055
+ 1 38038
= 38039 38057
refl 38037
law 38059
subst 38058 15236 5 13893 38060
subst 38040 38041 37898 38056 38061
* 17 866
+ 6311 70
= 38063 38064
spec 38050 51 38051
spec 38065 37992 38066
subst 38035 38037 37898 38062 38067
refl 38032
law 38069
subst 38034 38026 37898 38068 38070
+ 1 38029
= 38030 38072
= 38028 1
* 1 37992
+ 52 38075
* 5 37995
+ 15236 38077
= 38078 1
+ 1 38075
+ 5 38077
= 38081 8
* 5 16725
+ 9663 59
= 38083 38084
spec 73 6884 15247
spec 38085 255 38086
refl 38080
law 38088
subst 38082 38075 37999 38087 38089
+ 1 38077
= 38078 38091
refl 38076
law 38093
subst 38092 52 1 15240 38094
subst 38079 38080 38000 38090 38095
spec 15246 37992 15248
subst 38074 38076 38000 38096 38097
refl 38027
law 38099
subst 38073 38025 38000 38098 38100
subst 38031 38032 38001 38071 38101
* 28004 1
+ 59 70
= 38103 38104
spec 80 1 5698
spec 79 5 38106
spec 38105 37993 38107
subst 37998 38027 38001 38102 38108
subst 37998 38001 37901 38024 38109
* 13 1286
* 28004 749
= 38112 38103
= 749 1
+ 37992 51
+ 37995 51
= 38116 1
+ 51 255
+ 6884 38118
+ 7517 866
+ 51 16725
= 38120 38121
+ 7527 8
+ 7527 1
+ 5 38124
= 38123 38125
all 38126
spec 34 6884 5698
spec 38127 51 38128
spec 38122 255 38129
+ 255 51
+ 6884 38131
+ 653 51
+ 7517 38133
= 38134 16725
spec 34482 51 34483
refl 38132
law 38137
subst 38135 38131 38118 38136 38138
+ 37995 1
+ 7517 14110
= 38140 38141
+ 7527 5
+ 38143 1
= 38144 38123
all 38145
spec 23 6884 5698
spec 38146 255 38147
spec 38142 51 38148
subst 38117 38132 38119 38139 38149
subst 38117 38119 37993 38130 38150
s 37992
= 1 38116
+ 37992 0
s 38154
+ 37995 0
s 38156
= 38157 208
add0 37992
law 38159
refl 38155
law 38161
subst 38158 38154 37992 38160 38162
addS 37992 0
law 38164
subst 38117 38155 38152 38163 38165
refl 38115
law 38167
subst 38153 38115 38152 38166 38168
= 749 208
= 748 1
* 14885 255
* 38118 653
= 38173 1
+ 255 6884
spec 34482 6884 34483
+ 27601 6884
+ 17120 7517
= 38178 16726
spec 56 255 5698
refl 38177
law 38181
subst 38179 27601 255 38180 38182
* 38118 1
+ 55 1428
= 38184 38185
spec 13458 142 13459
spec 38186 255 38187
subst 38174 38177 38175 38183 38188
subst 38174 38175 37992 38176 38189
= 748 9733
= 256 1
spec 18237 51 18238
= 1 38131
= 38131 1
+ 255 0
s 38196
= 38197 208
add0 142
law 38199
refl 14923
law 38201
subst 38198 14922 142 38200 38202
addS 142 0
law 38204
subst 38195 14923 253 38203 38205
refl 14917
law 38207
subst 38194 14917 253 38206 38208
subst 38192 14917 14885 38193 38209
refl 1285
law 38211
subst 38191 253 14885 38210 38212
subst 38171 38172 37992 38190 38213
refl 1286
law 38215
subst 38170 1285 37992 38214 38216
subst 38114 38152 38115 38169 38217
subst 38114 38115 37993 38151 38218
refl 38111
law 38220
subst 38113 1286 37993 38219 38221
= 37869 754
refl 37865
law 38224
subst 38223 8 13 33251 38225
subst 37991 38111 37994 38222 38226
subst 37991 37994 37901 38110 38227
refl 37866
law 38229
subst 37990 37865 37901 38228 38230
subst 37896 37902 37894 37989 38231
subst 37895 37866 37894 38232 38230
+ 37891 38000
+ 18220 142
+ 37903 38235
+ 17 38236
+ 38237 38003
= 38238 1
+ 9658 37890
+ 37887 38240
+ 1 38241
+ 5 38242
+ 2584 38236
+ 9663 38244
+ 5 38245
+ 17 38246
= 38247 1
+ 5 38241
+ 1 38249
+ 17 38245
+ 5 38251
= 38252 8
= 38251 1
+ 5 38240
+ 37887 38255
+ 17 38244
+ 9663 38257
= 38258 37921
+ 17 18153
+ 2584 25
= 38260 38261
spec 15726 9658 15727
spec 38262 37890 38263
refl 38256
law 38265
subst 38259 38255 37892 38264 38266
+ 17 37921
+ 9663 25
= 38268 38269
spec 15726 37887 15727
spec 38270 38240 38271
subst 38254 38256 37893 38267 38272
refl 38250
law 38274
subst 38253 38249 37893 38273 38275
spec 15726 1 15727
spec 32 38241 38277
subst 38248 38250 37894 38276 38278
+ 37890 38000
+ 5 38280
+ 38236 38003
+ 17 38282
= 38283 25
= 38282 1
+ 9658 37889
+ 37887 38286
+ 1 38287
+ 37888 38288
+ 2584 38235
+ 9663 38290
+ 5 38291
+ 37903 38292
= 38293 1
+ 37888 38287
+ 1 38295
+ 37903 38291
+ 5 38297
= 38298 8
= 38297 1
+ 37888 38286
+ 37887 38301
+ 37903 38290
+ 9663 38303
= 38304 37921
+ 37903 18153
+ 37903 1
+ 2584 38307
= 38306 38308
+ 37938 1
+ 5 38310
= 37941 38311
all 38312
spec 34 37888 5698
spec 38313 9658 38314
spec 38309 37889 38315
refl 38302
law 38317
subst 38305 38301 38240 38316 38318
+ 37903 37921
+ 9663 38307
= 38320 38321
spec 38313 37887 38314
spec 38322 38286 38323
subst 38300 38302 38241 38319 38324
refl 38296
law 38326
subst 38299 38295 38241 38325 38327
+ 37903 8
+ 5 38307
= 38329 38330
spec 38313 1 38314
spec 38331 38287 38332
subst 38294 38296 38242 38328 38333
+ 37889 38000
+ 37888 38335
+ 38235 38003
+ 37903 38337
= 38338 38307
= 38337 1
+ 37887 18151
+ 1 38341
+ 2445 38342
+ 9663 18535
+ 5 38344
+ 18220 38345
= 38346 1
+ 2445 38341
+ 1 38348
+ 18220 38344
+ 5 38350
= 38351 8
= 38350 1
+ 2445 18151
+ 37887 38354
+ 18220 18535
+ 9663 38356
= 38357 37921
+ 18220 18153
+ 2584 18225
= 38359 38360
+ 18582 1
+ 5 38362
= 18585 38363
all 38364
spec 34 2445 5698
spec 38365 9658 38366
spec 38361 127 38367
refl 38355
law 38369
subst 38358 38354 38286 38368 38370
+ 18220 37921
+ 9663 18225
= 38372 38373
spec 38365 37887 38366
spec 38374 18151 38375
subst 38353 38355 38287 38371 38376
refl 38349
law 38378
subst 38352 38348 38287 38377 38379
+ 18220 8
+ 5 18225
= 38381 38382
spec 38365 1 38366
spec 38383 38341 38384
subst 38347 38349 38288 38380 38385
+ 127 38000
+ 2445 38387
+ 142 38003
+ 18220 38389
= 38390 18225
= 38389 1
+ 127 37999
+ 1 38393
+ 142 38002
+ 5 38395
= 38396 8
= 38395 1
+ 37887 18166
+ 9663 18184
= 38400 37921
refl 38399
law 38402
subst 38401 18166 18151 18167 38403
+ 142 37921
+ 9663 143
= 38405 38406
+ 255 8
+ 5 14000
= 38408 38409
all 38410
spec 34 127 5698
spec 38411 37887 38412
spec 38407 9658 38413
subst 38398 38399 38341 38404 38414
refl 38394
law 38416
subst 38397 38393 38341 38415 38417
spec 38411 1 38412
spec 18159 37999 38419
subst 38392 38394 38342 38418 38420
refl 38388
law 38422
subst 38391 38387 38342 38421 38423
+ 38235 1
+ 18220 143
= 38425 38426
spec 18587 127 18588
spec 38427 38000 38428
subst 38340 38388 38343 38424 38429
subst 38340 38343 38288 38386 38430
refl 38336
law 38432
subst 38339 38335 38288 38431 38433
+ 38236 1
+ 37903 38425
= 38435 38436
spec 37943 37889 37944
spec 38437 38000 38438
subst 38285 38336 38289 38434 38439
subst 38285 38289 38242 38334 38440
refl 38281
law 38442
subst 38284 38280 38242 38441 38443
+ 38237 1
+ 17 38435
= 38445 38446
spec 15830 37890 15831
spec 38447 38000 38448
subst 38239 38281 38243 38444 38449
subst 38239 38243 37894 38279 38450
+ 37891 37636
+ 38237 37879
= 38453 38445
= 37879 1
* 37993 1
* 37996 5
= 38457 1
* 37992 1
+ 55 38459
* 37995 5
+ 373 38461
= 38462 1
+ 1 38459
+ 5 38461
= 38465 8
= 38461 1
+ 31657 1428
* 7517 5
+ 38469 2047
= 38470 1
+ 37887 1428
+ 9663 2047
= 38473 37921
refl 38472
law 38475
subst 38474 1428 9658 18169 38476
= 38470 18207
= 38469 1
* 142 9658
* 255 2584
= 38481 1
* 14743 255
* 2445 1
* 5 1428
= 38484 38485
spec 85 142 9673
spec 38486 255 38487
* 928 255
* 1426 653
= 38490 9733
spec 18904 1 18905
refl 38489
law 38493
subst 38491 928 14743 38492 38494
= 1 38490
spec 31825 1 31826
spec 31643 255 38497
subst 38496 38489 38480 38498 38494
subst 38482 38489 38483 38495 38499
subst 38482 38483 37887 38488 38500
* 255 2047
= 38502 1428
refl 31658
law 38504
subst 38503 1428 9658 18169 38505
* 7517 1
* 255 2049
= 38507 38508
spec 31825 255 31826
spec 38509 1 38510
subst 38479 31658 38480 38506 38511
subst 38479 38480 37887 38501 38512
refl 38468
law 38514
subst 38478 31657 37887 38513 38515
subst 38471 38472 37999 38477 38516
* 37995 1
+ 38507 2049
= 38518 38519
* 38143 1
+ 23141 59
= 38521 38522
all 38523
spec 80 6884 5698
spec 38524 255 38525
spec 38520 1 38526
subst 38467 38468 37999 38517 38527
refl 38464
law 38529
subst 38466 38459 37999 38528 38530
+ 1 38461
= 38462 38532
refl 38460
law 38534
subst 38533 55 1 14586 38535
subst 38463 38464 38000 38531 38536
* 37996 1
+ 55 38518
= 38538 38539
spec 13458 37992 13459
spec 38540 1 38541
subst 38458 38460 38000 38537 38542
= 37879 64
subst 38544 1286 37993 38219 37882
subst 38455 38456 38000 38543 38545
refl 38452
law 38547
subst 38454 37636 38000 38546 38548
+ 1 37879
= 37885 38550
= 37876 1
= 37876 14913
= 37875 1
= 37875 70
refl 37872
law 38556
subst 38555 1286 37993 38219 38557
subst 38554 38026 37898 38068 38558
refl 37873
law 38560
subst 38553 37872 37898 38559 38561
subst 38552 37924 37891 37955 38562
+ 37873 37636
refl 38564
law 38565
subst 38551 37873 37891 38563 38566
subst 37886 38452 38234 38549 38567
subst 37886 38234 37894 38451 38568
subst 37886 37894 37866 38233 38569
subst 37878 37636 17 37884 38570
subst 37871 37873 653 37874 38571
mp 37867 37868 38572
intro 38573
mp 37864 5698 38574
intro 38575
gen 38576
mp 37858 5698 38577
intro 38578
dne 38579
mp 37855 5698 38580
intro 38581
gen 38582
mp 347 37851 38583
intro 38584
dne 38585
mp 1604 37845 38586
intro 38587
intro 38588
intro 38589
gen 38590
gen 38591
gen 38592
gen 38593
gen 38594
mp 1614 37838 38595
intro 38596
* 977 1061
+ 127 38598
= 38599 1
* 1 14732
* 17 13910
* 1 38602
+ 17 2033
+ 5 38604
+ 38603 38605
+ 31710 38606
+ 38601 38607
+ 64 38608
* 5 1061
+ 38610 127
* 38611 253
+ 38612 17
= 1 38613
= 38613 1
+ 38603 38604
+ 31710 38616
+ 38601 38617
+ 64 38618
+ 38619 5
* 5 2031
* 127 13959
* 5 38622
+ 127 6038
+ 38623 38624
+ 31619 38625
+ 38621 38626
+ 9669 38627
+ 38628 17
= 38629 1
+ 38618 5
+ 64 38631
+ 38627 17
+ 9669 38633
+ 9669 1
= 38634 38635
= 38633 1
+ 38617 5
+ 38601 38638
+ 38626 17
+ 38621 38640
+ 38621 1
= 38641 38642
= 38640 1
+ 38616 5
+ 31710 38645
+ 38625 17
+ 31619 38647
+ 31619 1
= 38648 38649
= 38647 1
+ 38604 5
+ 38603 38652
+ 38624 17
+ 38623 38654
+ 38623 1
= 38655 38656
= 38654 1
+ 5 2033
+ 17 38659
+ 127 25
+ 17 128
= 38661 38662
spec 18160 5 18161
spec 38663 2033 38664
+ 2033 5
+ 17 38666
+ 6038 17
+ 127 38668
= 38669 128
spec 33970 5 33971
refl 38667
law 38672
subst 38670 38666 38659 38671 38673
+ 38624 1
+ 127 33968
= 38675 38676
spec 18196 2033 18197
spec 38677 5 38678
subst 38658 38667 38660 38674 38679
subst 38658 38660 38605 38665 38680
refl 38653
law 38682
subst 38657 38652 38605 38681 38683
+ 38625 1
+ 38623 38675
= 38685 38686
* 142 14069
* 17 38688
+ 38689 5
+ 38690 1
+ 38689 8
= 38691 38692
all 38693
spec 23 38603 5698
spec 38694 38604 38695
spec 38687 5 38696
subst 38651 38653 38606 38684 38697
refl 38646
law 38699
subst 38650 38645 38606 38698 38700
+ 38626 1
+ 31619 38685
= 38702 38703
* 17 6884
+ 38705 5
+ 38706 1
+ 38705 8
= 38707 38708
all 38709
spec 23 31710 5698
spec 38710 38616 38711
spec 38704 5 38712
subst 38644 38646 38607 38701 38713
refl 38639
law 38715
subst 38643 38638 38607 38714 38716
+ 38627 1
+ 38621 38702
= 38718 38719
* 17 2548
+ 38721 5
+ 38722 1
+ 38721 8
= 38723 38724
all 38725
spec 23 38601 5698
spec 38726 38617 38727
spec 38720 5 38728
subst 38637 38639 38608 38717 38729
refl 38632
law 38731
subst 38636 38631 38608 38730 38732
+ 38628 1
+ 9669 38718
= 38734 38735
+ 38666 1
+ 2033 8
= 38737 38738
all 38739
spec 23 64 5698
spec 38740 38618 38741
spec 38736 5 38742
subst 38630 38632 38609 38733 38743
= 38613 42
= 38612 1
+ 31710 17
+ 64 38747
* 38748 14883
+ 31619 127
+ 9669 38750
* 38751 14885
= 38752 1
+ 64 38601
+ 38754 38617
+ 9669 38621
+ 38756 1
+ 9669 38642
= 38757 38758
spec 38740 38601 38741
spec 38759 38617 38760
* 64 14883
* 38747 14883
+ 38762 38763
* 9669 14885
* 38750 14885
+ 38765 38766
= 38767 1
+ 38754 38763
+ 38756 38766
= 38770 38757
= 38766 1
+ 31710 38603
+ 38773 38604
+ 31619 38623
+ 38775 1
+ 31619 38656
= 38776 38777
spec 38710 38603 38711
spec 38778 38604 38779
* 31710 14883
* 17 14883
+ 38781 38782
* 31619 14885
* 127 14885
+ 38784 38785
= 38786 1
+ 38773 38782
+ 38775 38785
= 38789 38776
= 38785 1
+ 6311 2033
* 127 51
+ 38793 6038
= 38794 33969
refl 38792
law 38796
subst 38795 6311 17 27540 38797
* 127 866
+ 38793 498
= 38799 38800
spec 34045 51 34046
spec 38801 127 38802
subst 38791 38792 38604 38798 38803
refl 38788
law 38805
subst 38790 38782 38604 38804 38806
+ 1 38785
= 38786 38808
= 38784 1
* 31710 51
* 31710 127
+ 38811 38812
* 31619 51
* 31619 142
+ 38814 38815
= 38816 1
+ 31710 38812
+ 31619 38815
= 38819 38649
= 38815 1
* 2033 127
* 1 38822
* 6038 142
* 5 38824
= 38825 59
spec 31778 127 31779
refl 38823
law 38828
subst 38826 38822 38602 38827 38829
* 31619 1
* 5 31776
= 38831 38832
spec 85 2033 9673
spec 38833 127 38834
subst 38821 38823 38603 38830 38835
refl 38818
law 38837
subst 38820 38812 38603 38836 38838
+ 1 38815
= 38816 38840
spec 53 31710 5698
refl 38813
law 38843
subst 38841 38811 31710 38842 38844
subst 38817 38818 38773 38839 38845
* 31619 866
+ 38814 38831
= 38847 38848
* 38705 8
* 38705 5
* 38705 1
+ 38851 38852
= 38850 38853
all 38854
spec 74 31710 5698
spec 38855 51 38856
spec 38849 127 38857
subst 38810 38813 38773 38846 38858
refl 38783
law 38860
subst 38809 38781 38773 38859 38861
subst 38787 38788 38774 38807 38862
* 38750 1
+ 38831 498
= 38864 38865
* 38706 1
+ 38852 59
= 38867 38868
all 38869
spec 80 31710 5698
spec 38870 17 38871
spec 38866 14883 38872
subst 38772 38783 38774 38863 38873
subst 38772 38774 38617 38780 38874
refl 38769
law 38876
subst 38771 38763 38617 38875 38877
+ 1 38766
= 38767 38879
= 38765 1
* 64 51
* 64 127
+ 38882 38883
* 9669 51
* 9669 142
+ 38885 38886
= 38887 1
+ 64 38883
+ 9669 38886
= 38890 38635
spec 9672 127 9674
refl 38889
law 38893
subst 38891 38883 38601 38892 38894
+ 1 38886
= 38887 38896
spec 53 64 5698
refl 38884
law 38899
subst 38897 38882 64 38898 38900
subst 38888 38889 38754 38895 38901
* 9669 866
+ 38885 9670
= 38903 38904
* 2033 8
* 2033 5
+ 38907 31748
= 38906 38908
all 38909
spec 74 64 5698
spec 38910 51 38911
spec 38905 127 38912
subst 38881 38884 38754 38902 38913
refl 38764
law 38915
subst 38880 38762 38754 38914 38916
subst 38768 38769 38755 38878 38917
* 38751 1
+ 9670 38864
= 38919 38920
* 38666 1
+ 31748 59
= 38922 38923
all 38924
spec 80 64 5698
spec 38925 38747 38926
spec 38921 14883 38927
subst 38753 38764 38755 38918 38928
subst 38753 38755 38619 38761 38929
* 38748 276
* 38751 253
= 38932 38919
refl 38931
law 38934
subst 38933 276 14883 14936 38935
* 1 253
= 38612 38937
= 38611 1
+ 64 31710
+ 38940 17
+ 9669 31619
+ 38942 1
+ 9669 38649
= 38943 38944
spec 38740 31710 38741
spec 38945 17 38946
= 38611 18556
= 38610 1
* 1 38659
* 5 25
+ 9669 59
= 38951 38952
spec 73 5 15247
spec 38953 2033 38954
= 38610 59
= 1061 1
= 1061 42
refl 1583
law 38959
subst 38958 1094 2033 31719 38960
subst 38957 38666 38659 38671 38961
refl 1586
law 38963
subst 38956 1583 38659 38962 38964
subst 38949 38950 38940 38955 38965
refl 1587
law 38967
subst 38948 1586 38940 38966 38968
subst 38939 38941 38748 38947 38969
refl 1588
law 38971
subst 38938 1587 38748 38970 38972
subst 38746 38931 38749 38936 38973
subst 38746 38749 38619 38930 38974
refl 1589
law 38976
subst 38745 1588 38619 38975 38977
subst 38615 38620 38609 38744 38978
subst 38614 1589 38609 38979 38977
+ 38603 38659
+ 31710 38981
+ 38601 38982
+ 64 38983
+ 17 38984
+ 17 6038
+ 38623 38986
+ 31619 38987
+ 38621 38988
+ 9669 38989
+ 127 38990
= 38991 1
+ 17 38983
+ 64 38993
+ 127 38989
+ 9669 38995
= 38996 38635
= 38995 1
+ 17 38982
+ 38601 38999
+ 127 38988
+ 38621 39001
= 39002 38642
= 39001 1
+ 17 38981
+ 31710 39005
+ 127 38987
+ 31619 39007
= 39008 38649
= 39007 1
+ 38603 38660
+ 127 38986
+ 38623 39012
= 39013 38656
refl 39011
law 39015
subst 39014 38660 38605 38665 39016
+ 127 38656
+ 38623 128
= 39018 39019
spec 18160 38603 18161
spec 39020 38659 39021
subst 39010 39011 38606 39017 39022
refl 39006
law 39024
subst 39009 39005 38606 39023 39025
+ 127 38649
+ 31619 128
= 39027 39028
spec 18160 31710 18161
spec 39029 38981 39030
subst 39004 39006 38607 39026 39031
refl 39000
law 39033
subst 39003 38999 38607 39032 39034
+ 127 38642
+ 38621 128
= 39036 39037
spec 18160 38601 18161
spec 39038 38982 39039
subst 38998 39000 38608 39035 39040
refl 38994
law 39042
subst 38997 38993 38608 39041 39043
+ 127 38635
+ 9669 128
= 39045 39046
spec 18160 64 18161
spec 39047 38983 39048
subst 38992 38994 38609 39044 39049
= 38599 128
= 38598 1
+ 1 2677
+ 51 39053
* 39054 38659
+ 5 16707
+ 51 39056
* 39057 38986
= 39058 1
+ 38601 38773
+ 64 39060
+ 38659 39061
+ 38621 38775
+ 9669 39063
+ 38986 39064
= 39065 1
+ 38603 2033
+ 31710 39067
+ 38601 39068
+ 64 39069
+ 5 39070
+ 38623 6038
+ 31619 39072
+ 38621 39073
+ 9669 39074
+ 17 39075
= 39076 1
+ 5 39069
+ 64 39078
+ 17 39074
+ 9669 39080
= 39081 38635
= 39080 1
+ 5 39068
+ 38601 39084
+ 17 39073
+ 38621 39086
= 39087 38642
= 39086 1
+ 5 39067
+ 31710 39090
+ 17 39072
+ 31619 39092
= 39093 38649
+ 17 38656
+ 38623 25
= 39095 39096
spec 15726 38603 15727
spec 39097 2033 39098
refl 39091
law 39100
subst 39094 39090 38981 39099 39101
+ 17 38649
+ 31619 25
= 39103 39104
spec 15726 31710 15727
spec 39105 39067 39106
subst 39089 39091 38982 39102 39107
refl 39085
law 39109
subst 39088 39084 38982 39108 39110
+ 17 38642
+ 38621 25
= 39112 39113
spec 15726 38601 15727
spec 39114 39068 39115
subst 39083 39085 38983 39111 39116
refl 39079
law 39118
subst 39082 39078 38983 39117 39119
+ 17 38635
+ 9669 25
= 39121 39122
spec 15726 64 15727
spec 39123 39069 39124
subst 39077 39079 38984 39120 39125
+ 2033 39061
+ 5 39127
+ 6038 39064
+ 17 39129
= 39130 25
= 39129 1
+ 2033 39060
+ 64 39133
+ 6038 39063
+ 9669 39135
= 39136 38635
= 39135 1
+ 2033 38773
+ 38601 39139
+ 6038 38775
+ 38621 39141
= 39142 38642
= 39141 1
+ 2033 38603
+ 31710 39145
+ 6038 38623
+ 31619 39147
= 39148 38649
spec 33970 38603 33971
refl 39146
law 39151
subst 39149 39145 39067 39150 39152
+ 6038 38649
+ 31619 33968
= 39154 39155
+ 6884 8
+ 5 16742
= 39157 39158
all 39159
spec 34 2033 5698
spec 39160 31710 39161
spec 39156 38603 39162
subst 39144 39146 39068 39153 39163
refl 39140
law 39165
subst 39143 39139 39068 39164 39166
+ 6038 38642
+ 38621 33968
= 39168 39169
spec 39160 38601 39161
spec 39170 38773 39171
subst 39138 39140 39069 39167 39172
refl 39134
law 39174
subst 39137 39133 39069 39173 39175
+ 6038 38635
+ 9669 33968
= 39177 39178
spec 39160 64 39161
spec 39179 39060 39180
subst 39132 39134 39070 39176 39181
refl 39128
law 39183
subst 39131 39127 39070 39182 39184
+ 38986 1
+ 17 33968
= 39186 39187
spec 15830 2033 15831
spec 39188 39061 39189
subst 39066 39128 39071 39185 39190
subst 39066 39071 38984 39126 39191
* 51 38659
* 39053 38659
+ 39193 39194
* 51 38986
* 39056 38986
+ 39196 39197
= 39198 1
+ 38659 39194
+ 38986 39197
= 39201 39186
= 39197 1
+ 38601 38603
+ 38940 39204
+ 38621 38623
+ 38942 39206
= 39207 1
+ 31710 39204
+ 64 39209
+ 31619 39206
+ 9669 39211
= 39212 38635
+ 31619 38642
+ 38621 38649
= 39214 39215
+ 38705 1
+ 5 39217
= 38708 39218
all 39219
spec 34 31710 5698
spec 39220 38601 39221
spec 39216 38603 39222
refl 39210
law 39224
subst 39213 39209 39060 39223 39225
spec 38945 39204 38946
subst 39208 39210 39061 39226 39227
* 2677 38659
+ 38950 39229
* 5 38986
* 16707 38986
+ 39231 39232
= 39233 1
+ 38940 39229
+ 38942 39232
= 39236 38943
= 39232 1
* 2677 5
* 2677 2033
+ 39239 39240
* 16707 17
* 16707 6038
+ 39242 39243
= 39244 1
+ 38601 39240
+ 38621 39243
= 39247 38642
= 39243 1
* 127 2033
* 1 39250
* 142 6038
* 5 39252
= 39253 59
= 39252 1
* 1094 127
* 1060 142
= 39257 14743
refl 39256
law 39259
subst 39258 1094 2033 31719 39260
= 1 39257
* 142 498
= 31697 39263
spec 31644 17 31645
spec 39264 127 39265
subst 39262 39256 39250 39266 39260
subst 39255 39256 38822 39261 39267
subst 39255 38822 38602 38827 39268
refl 39251
law 39270
subst 39254 39250 38602 39269 39271
spec 31726 2033 31727
subst 39249 39251 38603 39272 39273
refl 39246
law 39275
subst 39248 39240 38603 39274 39276
+ 1 39243
= 39244 39278
= 39242 1
* 1 163
* 5 161
= 39282 59
refl 39281
law 39284
subst 39283 163 14732 14746 39285
spec 31726 5 31727
subst 39280 39281 38601 39286 39287
refl 39241
law 39289
subst 39279 39239 38601 39288 39290
subst 39245 39246 39204 39277 39291
* 16707 25
+ 39242 31724
= 39293 39294
* 2350 8
* 2350 5
* 2350 1
+ 39297 39298
= 39296 39299
all 39300
spec 74 2677 5698
spec 39301 5 39302
spec 39295 2033 39303
subst 39238 39241 39204 39292 39304
refl 39235
law 39306
subst 39237 39229 39204 39305 39307
+ 1 39232
= 39233 39309
refl 39230
law 39311
subst 39310 38950 38940 38955 39312
subst 39234 39235 39205 39308 39313
* 39056 1
+ 59 31724
= 39315 39316
spec 79 2677 38106
spec 39317 38659 39318
subst 39203 39230 39205 39314 39319
subst 39203 39205 39061 39228 39320
refl 39200
law 39322
subst 39202 39194 39061 39321 39323
+ 1 39197
= 39198 39325
= 39196 1
* 51 2033
+ 373 39328
* 51 6038
+ 14538 39330
= 39331 1
+ 5 39328
+ 17 39330
= 39334 25
spec 56 2033 5698
refl 39333
law 39337
subst 39335 39328 2033 39336 39338
+ 1 39330
= 39331 39340
refl 39329
law 39342
subst 39341 373 5 14899 39343
subst 39332 39333 38659 39339 39344
* 51 25
+ 14538 55
= 39346 39347
spec 13438 5 13439
spec 39348 2033 39349
subst 39327 39329 38659 39345 39350
refl 39195
law 39352
subst 39326 39193 38659 39351 39353
subst 39199 39200 39062 39324 39354
* 39057 1
+ 55 39315
= 39356 39357
spec 13458 39053 13459
spec 39358 38659 39359
subst 39059 39195 39062 39355 39360
subst 39059 39062 38984 39192 39361
* 39054 1583
* 39057 1061
= 39364 39356
refl 39363
law 39366
subst 39365 1583 38659 38962 39367
* 1 1061
= 38598 39369
= 977 1
+ 39053 51
+ 39056 51
= 39373 1
+ 51 2677
+ 1 39375
spec 19169 2677 19171
+ 2677 51
+ 1 39378
+ 5 19243
= 39380 8
= 19136 19080
spec 15 2677 5698
spec 39382 51 39383
refl 39379
law 39385
subst 39381 39378 39375 39384 39386
+ 39056 1
+ 5 19136
= 39388 39389
spec 22 2677 19181
spec 39390 51 39391
subst 39374 39379 39376 39387 39392
subst 39374 39376 39054 39377 39393
s 39053
= 1 39373
+ 39053 0
s 39397
+ 39056 0
s 39399
= 39400 208
add0 39053
law 39402
refl 39398
law 39404
subst 39401 39397 39053 39403 39405
addS 39053 0
law 39407
subst 39374 39398 39395 39406 39408
refl 39372
law 39410
subst 39396 39372 39395 39409 39411
= 977 208
= 261 1
* 14883 1
* 14885 5
= 39416 1
+ 55 498
+ 373 926
= 39419 1
+ 1 498
+ 5 926
= 39422 8
refl 39421
law 39424
subst 39423 498 2677 31732 39425
+ 1 926
= 39419 39427
refl 39418
law 39429
subst 39428 55 1 14586 39430
subst 39420 39421 39053 39426 39431
spec 14906 1 14907
subst 39417 39418 39053 39432 39433
= 261 64
refl 281
law 39436
subst 39435 276 14883 14936 39437
subst 39414 39415 39053 39434 39438
refl 1582
law 39440
subst 39413 281 39053 39439 39441
subst 39371 39395 39372 39412 39442
subst 39371 39372 39054 39394 39443
refl 1584
law 39445
subst 39370 1582 39054 39444 39446
subst 39052 39363 39055 39368 39447
subst 39052 39055 38984 39362 39448
refl 1585
law 39450
subst 39051 1584 38984 39449 39451
subst 38600 38985 38609 39050 39452
subst 38600 38609 1589 38980 39453
gen 39454
gen 39455
gen 39456
gen 39457
mp 1594 38597 39458
intro 39459
imp 1129 37444
all 39461
imp 39462 89
all 39463
imp 39464 89
imp 219 39465
all 39466
spec 39466 1 5698
mp 107 39468 14645
intro 39469
imp 293 37444
all 39471
imp 39472 89
all 39473
imp 39474 89
imp 249 39475
imp 39466 39476
all 39477
imp 404 1572
all 39479
imp 39480 89
all 39481
imp 39482 89
imp 112 39483
ind 39466
* 6 127
s 39486
* 39487 1
* 309 0
s 39489
= 39488 39490
imp 39491 89
all 39492
imp 39493 89
imp 404 39494
all 39495
spec 39481 0 5698
spec 196 1 5698
imp 112 201
imp 2444 39499
spec 14553 0 14555
spec 39500 1 39501
mp 404 39502 5698
mp 112 39503 13846
mp 195 39498 39504
intro 39505
dne 39506
intro 39507
gen 39508
mp 39496 39497 39509
intro 39510
intro 39511
mp 39484 39485 39512
spec 37383 5 37384
mp 117 39514 37386
mp 249 39515 5698
mp 219 5698 39516
* 749 17
s 39518
= 37454 39519
imp 39520 89
all 39521
imp 39522 89
imp 31963 39523
all 39524
imp 39525 89
all 39526
imp 39527 89
* 1533 5
= 39529 37637
imp 39530 89
all 39531
imp 39532 89
imp 39533 89
all 39534
* 1634 5
= 39536 37649
imp 39537 89
all 39538
imp 39539 89
imp 39540 89
all 39541
imp 39542 89
imp 1093 39543
imp 14092 39544
imp 36949 39545
imp 3549 39546
imp 36584 1834
imp 870 39548
all 39549
* 1707 5
s 37675
= 39551 39552
imp 39553 89
all 39554
imp 39555 89
imp 39556 89
all 39557
imp 39558 89
imp 249 39559
imp 31950 39560
imp 39550 39561
imp 19965 39562
all 39563
imp 1519 766
imp 870 39565
all 39566
* 2482 5
* 1206 1
s 39569
= 39568 39570
imp 39571 89
all 39572
imp 39573 89
imp 39574 89
all 39575
imp 39576 89
imp 249 39577
imp 1530 39578
imp 39567 39579
imp 20013 39580
all 39581
all 39582
spec 1549 127 5698
spec 39583 17 39584
spec 39564 17 39585
spec 39547 5 39586
mp 1515 39587 5698
mp 1526 39588 5698
mp 14088 39589 14129
mp 858 39590 5698
* 35249 17
s 39592
= 37806 39593
imp 39594 89
all 39595
imp 39596 89
imp 577 39597
all 39598
imp 39599 89
all 39600
imp 39601 89
* 37161 1
* 21490 17
s 39604
= 39603 39605
imp 39606 89
all 39607
imp 39608 89
imp 1885 39609
all 39610
imp 39611 89
all 39612
imp 39613 89
* 142 39593
+ 39615 17
* 35249 39616
s 39617
= 37806 39618
imp 39619 89
all 39620
imp 39621 89
imp 577 39622
all 39623
* 17 37637
+ 39625 1
spec 39612 39626 5698
* 2482 1
= 39628 5
imp 39629 89
all 39630
imp 39631 89
s 37879
* 37503 39633
* 127 39633
+ 39635 5
* 749 39636
s 39637
= 1 39618
* 35249 1
s 39640
* 142 39641
+ 39642 1
* 35249 39643
s 39644
* 37780 39641
= 39645 39646
* 21490 1
s 39648
* 5 39649
+ 39650 1
* 21490 39651
s 39652
* 21490 5
s 39654
* 39655 39649
= 39653 39656
all 39657
spec 1559 749 5698
spec 39658 127 39659
spec 39647 5 39660
refl 39638
law 39662
subst 39639 39638 39634 39661 39663
imp 2911 89
* 37780 39593
= 37806 39666
imp 39667 89
all 39668
imp 39669 89
* 21490 255
s 39671
= 39628 39672
imp 39673 89
all 39674
imp 39675 89
* 39672 5
= 39628 39677
imp 39678 89
all 39679
imp 39680 89
imp 39676 39681
= 37732 17
imp 39683 89
all 39684
imp 39685 89
= 37732 69
imp 39687 89
all 39688
imp 39689 89
imp 39686 39690
all 39691
* 208 653
s 39693
spec 1473 39694 5698
spec 39692 37503 39695
spec 39682 39633 39696
= 39603 39672
imp 39698 89
all 39699
imp 39700 89
imp 1756 39701
spec 39702 1 5698
spec 224 142 14349
spec 1475 142 20870
mp 577 39705 5698
mp 36441 39704 39706
mp 39665 39707 5698
mp 994 39703 39708
mp 37810 39697 39709
mp 39670 5698 39710
intro 39711
* 21490 127
s 39713
* 39672 39714
= 39603 39715
imp 39716 89
all 39717
imp 39718 89
subst 839 1 142 5698 6333
* 654 412
s 39721
* 39722 1
= 39723 5
imp 39724 89
all 39725
imp 39726 89
* 39633 37503
= 1 39666
* 37780 1
* 1 37780
= 39730 39731
spec 66 37503 5698
spec 39732 39633 39733
refl 39634
law 39735
subst 39729 39634 39728 39734 39736
* 30830 1
= 39738 39593
imp 39739 89
all 39740
imp 39741 89
= 39723 39714
imp 39743 89
all 39744
imp 39745 89
* 39714 5
= 39723 39747
imp 39748 89
all 39749
imp 39750 89
imp 39746 39751
* 4211 477
s 39753
* 39754 1
= 39755 17
imp 39756 89
all 39757
imp 39758 89
= 39755 69
imp 39760 89
all 39761
imp 39762 89
imp 39759 39763
all 39764
spec 1473 30801 5698
spec 39765 39633 39766
spec 39752 37503 39767
* 30801 17
= 39769 39633
spec 39740 17 5698
mp 39770 39771 5698
intro 39772
mp 39742 39768 39773
subst 39727 39728 39634 39737 39774
subst 39719 142 1 39720 39775
mp 39670 5698 39776
intro 39777
mp 39665 39712 39778
intro 39779
dne 39780
subst 39632 39634 39638 39664 39781
intro 39782
gen 39783
mp 39624 39627 39784
intro 39785
mp 39614 5698 39786
intro 39787
gen 39788
mp 39532 5698 39789
intro 39790
dne 39791
mp 39602 5698 39792
intro 39793
gen 39794
mp 39535 39591 39795
intro 39796
dne 39797
mp 39528 5698 39798
intro 39799
gen 39800
mp 39464 39517 39801
intro 39802
dne 39803
intro 39804
intro 39805
gen 39806
mp 39478 39513 39807
mp 39467 39470 39808
intro 39809
intro 39810
gen 39811
gen 39812
mp 1581 39460 39813
intro 39814
* 17 14698
+ 39816 5
* 127 39817
s 39818
= 39819 1
* 5 495
* 1 39821
+ 9688 9669
+ 39822 39823
+ 51 39824
s 1094
* 39826 14698
= 1 39827
= 39827 1
+ 51 9669
+ 51 9688
* 39830 39831
+ 51 2033
* 39833 14733
= 39834 1
+ 39822 9669
+ 39831 39836
* 5 38602
+ 39838 2033
+ 14733 39839
= 39840 1
+ 9688 39836
+ 51 39842
+ 14732 39839
+ 51 39844
= 39845 866
+ 39838 1
+ 14732 39847
+ 14732 1
+ 39838 39849
= 39848 39850
+ 2031 8
+ 5 14737
= 39852 39853
all 39854
spec 34 9688 5698
spec 39855 39822 39856
spec 39851 9669 39857
refl 39843
law 39859
subst 39846 39842 39824 39858 39860
+ 14733 1
+ 51 39849
= 39862 39863
spec 6375 9688 6376
spec 39864 39836 39865
subst 39841 39843 39825 39861 39866
* 51 39831
* 9669 39831
+ 39868 39869
* 51 14733
* 2033 14733
+ 39871 39872
= 39873 1
+ 39831 39869
+ 14733 39872
= 39876 39862
= 39872 1
+ 9669 39822
+ 2033 1
+ 1 2033
= 39880 39881
spec 15 9669 5698
spec 39882 39822 39883
* 9669 9688
+ 38885 39885
* 2033 51
* 2033 14732
+ 39887 39888
= 39889 1
+ 9669 39885
+ 2033 39888
= 39892 39880
= 39888 1
* 1 495
* 5 39895
* 5 13910
* 17 39897
= 39898 1
* 64 495
spec 9672 495 9674
* 59 495
* 69 13910
* 1 13910
= 39903 39904
refl 39902
law 39906
subst 39905 59 64 9691 39907
= 1 39903
spec 84 495 9716
subst 39909 39902 39896 39910 39907
subst 39899 39902 39900 39908 39911
subst 39899 39900 39822 39901 39912
* 17 9688
* 5 39914
* 127 14732
* 17 39916
= 39917 70
= 39916 1
* 9688 17
spec 31755 17 31756
* 70 17
* 163 127
= 39923 2677
refl 39922
law 39925
subst 39924 70 9688 31258 39926
= 1 39923
spec 9713 17 31766
subst 39928 39922 39914 39929 39926
subst 39919 39922 39920 39927 39930
subst 39919 39920 39895 39921 39931
refl 39915
law 39933
subst 39918 39914 39895 39932 39934
spec 33015 9688 33016
subst 39894 39915 39896 39935 39936
subst 39894 39896 39822 39913 39937
refl 39891
law 39939
subst 39893 39885 39822 39938 39940
+ 1 39888
= 39889 39942
spec 53 9669 5698
refl 39886
law 39945
subst 39943 38885 9669 39944 39946
subst 39890 39891 39879 39941 39947
* 2033 866
+ 39887 31748
= 39949 39950
* 6038 8
+ 31621 31776
= 39952 39953
all 39954
spec 74 9669 5698
spec 39955 51 39956
spec 39951 9688 39957
subst 39878 39886 39879 39948 39958
subst 39878 39879 39836 39884 39959
refl 39875
law 39961
subst 39877 39869 39836 39960 39962
+ 1 39872
= 39873 39964
= 39871 1
* 51 9688
+ 3987 39967
* 51 14732
+ 3987 39969
= 39970 1
+ 51 39967
+ 51 39969
= 39973 866
spec 56 9688 5698
refl 39972
law 39976
subst 39974 39967 9688 39975 39977
+ 1 39969
= 39970 39979
refl 39968
law 39981
subst 39980 3987 51 6424 39982
subst 39971 39972 39831 39978 39983
spec 13434 9688 13440
subst 39966 39968 39831 39984 39985
refl 39870
law 39987
subst 39965 39868 39831 39986 39988
subst 39874 39875 39837 39963 39989
* 39833 1
+ 55 31748
= 39991 39992
spec 13458 9669 13459
spec 39993 39831 39994
subst 39835 39870 39837 39990 39995
subst 39835 39837 39825 39867 39996
* 39830 1551
* 39833 14698
= 39999 39991
= 14698 1
+ 9688 51
+ 1 14732
= 39849 40003
spec 15 9688 5698
spec 40004 51 40005
s 9688
= 1 14736
= 14736 1
+ 9688 0
s 40010
= 14757 208
add0 9688
law 40013
refl 40011
law 40015
subst 40012 40010 9688 40014 40016
addS 9688 0
law 40018
subst 40009 40011 40007 40017 40019
refl 40002
law 40021
subst 40008 40002 40007 40020 40022
= 14698 208
refl 1551
law 40025
subst 40024 70 9688 31258 40026
subst 40001 40007 40002 40023 40027
subst 40001 40002 39831 40006 40028
refl 39998
law 40030
subst 40000 1551 39831 40029 40031
* 1 14698
= 39827 40033
= 39826 1
+ 9669 51
spec 39882 51 39883
s 9669
+ 2033 51
= 1 40039
= 40039 1
+ 9669 0
s 40042
+ 2033 0
s 40044
= 40045 208
add0 9669
law 40047
refl 40043
law 40049
subst 40046 40042 9669 40048 40050
addS 9669 0
law 40052
subst 40041 40043 40038 40051 40053
refl 40036
law 40055
subst 40040 40036 40038 40054 40056
= 39826 208
refl 422
law 40059
subst 40058 69 9669 31148 40060
subst 40035 40038 40036 40057 40061
subst 40035 40036 39830 40037 40062
refl 1556
law 40064
subst 40034 422 39830 40063 40065
subst 39829 39998 39832 40032 40066
subst 39829 39832 39825 39997 40067
subst 39828 1556 39825 40068 40065
+ 39824 51
+ 14732 2033
+ 39838 40071
+ 40072 51
= 40073 1
+ 51 39823
+ 39822 40075
+ 39838 866
+ 51 39847
= 40077 40078
* 17 38622
+ 40080 8
+ 40080 1
+ 5 40082
= 40081 40083
all 40084
spec 34 39822 5698
spec 40085 51 40086
spec 40079 39823 40087
+ 39823 51
+ 39822 40089
+ 40071 51
+ 39838 40091
= 40092 39847
= 40091 1
+ 9688 39830
+ 14732 866
= 40096 39863
spec 39855 51 39856
spec 40097 9669 40098
+ 9688 40036
+ 14732 40039
= 40101 39849
refl 40100
law 40103
subst 40102 40036 39830 40037 40104
+ 40071 1
+ 14732 39880
= 40106 40107
+ 2031 5
+ 40109 1
= 40110 39852
all 40111
spec 23 9688 5698
spec 40112 9669 40113
spec 40108 51 40114
subst 40094 40100 40095 40105 40115
subst 40094 40095 40075 40099 40116
refl 40090
law 40118
subst 40093 40089 40075 40117 40119
+ 40072 1
+ 39838 40106
= 40121 40122
+ 40080 5
+ 40124 1
= 40125 40081
all 40126
spec 23 39822 5698
spec 40127 39823 40128
spec 40123 51 40129
subst 40074 40090 40076 40120 40130
subst 40074 40076 39825 40088 40131
s 39824
= 1 40073
+ 39824 0
s 40135
+ 40072 0
s 40137
= 40138 208
add0 39824
law 40140
refl 40136
law 40142
subst 40139 40135 39824 40141 40143
addS 39824 0
law 40145
subst 40074 40136 40133 40144 40146
refl 40070
law 40148
subst 40134 40070 40133 40147 40149
= 39819 208
= 39818 1
* 1 9669
+ 40153 5
+ 1 40154
* 17 40155
* 5 2033
+ 40157 17
+ 5 40158
* 127 40159
= 40160 1
* 17 40154
+ 70 40162
* 127 40158
+ 163 40164
= 40165 1
+ 9688 40162
+ 14732 40164
= 40168 39849
= 40164 1
* 17 40153
+ 40171 69
* 127 40157
+ 40173 1094
= 40174 1
+ 39822 69
+ 39838 1094
= 40177 39847
refl 40176
law 40179
subst 40178 69 9669 31148 40180
+ 1 1094
= 40174 40182
= 40173 1
* 17 9669
* 1 40185
* 5 39250
= 40187 59
= 39250 1
* 9669 17
spec 33015 17 33016
* 69 17
= 39256 2677
refl 40192
law 40194
subst 40193 69 9669 31148 40195
= 1 39256
spec 33025 17 33026
subst 40197 40192 40185 40198 40195
subst 40189 40192 40190 40196 40199
subst 40189 40190 39821 40191 40200
refl 40186
law 40202
subst 40188 40185 39821 40201 40203
* 9688 9669
spec 31755 9669 31756
* 70 9669
* 163 2033
= 40208 31710
refl 40207
law 40210
subst 40209 70 9688 31258 40211
= 1 40208
spec 9713 9669 31766
subst 40213 40207 40171 40214 40211
subst 40184 40207 40205 40212 40215
subst 40184 40205 40186 40206 40216
subst 40184 40186 39822 40204 40217
refl 40172
law 40219
subst 40183 40171 39822 40218 40220
subst 40175 40176 39836 40181 40221
+ 40157 1
* 127 40223
+ 40173 498
= 40224 40225
spec 34045 40153 34046
spec 40226 5 40227
subst 40170 40172 39836 40222 40228
refl 40167
law 40230
subst 40169 40162 39836 40229 40231
+ 1 40164
= 40165 40233
refl 40163
law 40235
subst 40234 70 9688 31258 40236
subst 40166 40167 39842 40232 40237
spec 34045 1 34046
spec 38049 40154 40239
subst 40161 40163 39842 40238 40240
subst 40161 39842 39824 39858 40241
= 39818 498
= 39817 1
+ 40154 1
+ 40158 5
= 40246 1
+ 40153 13
+ 40157 8
+ 5 40223
= 40249 40250
* 17 6038
+ 40252 8
+ 40252 1
+ 5 40254
= 40253 40255
all 40256
spec 34 40153 5698
spec 40257 1 40258
spec 40251 5 40259
+ 40153 8
+ 40157 18
= 40262 40223
refl 40261
law 40264
subst 40263 8 13 33251 40265
+ 40158 1
+ 40157 25
= 40267 40268
+ 40252 5
+ 40270 1
= 40271 40253
all 40272
spec 23 40153 5698
spec 40273 5 40274
spec 40269 1 40275
subst 40247 40261 40248 40266 40276
subst 40247 40248 40155 40260 40277
= 39817 13
= 39816 1
* 5 39831
* 17 14733
= 40282 1
+ 5 40153
spec 15777 40153 15778
* 5 9688
+ 15236 40286
* 17 14732
+ 6311 40288
= 40289 1
+ 5 40286
+ 17 40288
= 40292 25
= 40288 1
* 64 17
spec 9672 17 9674
* 59 17
* 69 127
= 40298 2677
refl 40297
law 40300
subst 40299 59 64 9691 40301
= 1 40298
spec 84 17 9716
subst 40303 40297 40286 40304 40301
subst 40294 40297 40295 40302 40305
subst 40294 40295 40153 40296 40306
refl 40291
law 40308
subst 40293 40286 40153 40307 40309
+ 1 40288
= 40289 40311
refl 40287
law 40313
subst 40312 15236 5 13893 40314
subst 40290 40291 40284 40310 40315
spec 38065 9688 38066
subst 40283 40287 40284 40316 40317
subst 40283 40284 40154 40285 40318
= 39816 70
refl 1552
law 40321
subst 40320 1551 39831 40029 40322
subst 40280 40281 40154 40319 40323
refl 1553
law 40325
subst 40279 1552 40154 40324 40326
subst 40244 40245 40155 40278 40327
refl 1554
law 40329
subst 40243 1553 40155 40328 40330
subst 40152 40156 39824 40242 40331
refl 1555
law 40333
subst 40151 1554 39824 40332 40334
subst 39820 40133 40070 40150 40335
subst 39820 40070 39825 40132 40336
subst 39820 39825 1556 40069 40337
gen 40338
gen 40339
gen 40340
mp 1560 39815 40341
intro 40342
* 30278 5
* 30801 1
s 40345
= 40344 40346
imp 40347 89
all 40348
imp 40349 89
imp 40350 89
all 40351
imp 40352 89
= 58 255
imp 40354 89
all 40355
spec 36948 208 5698
spec 1395 1 5698
mp 1395 40357 40358
spec 28003 127 28005
+ 208 5
= 40361 17
spec 1127 5 5698
+ 6 17
= 40364 1
+ 51 13
+ 183 5
= 1 40367
= 40367 1
+ 2928 5
= 40370 1
+ 51 18
= 40372 866
refl 6373
law 40374
subst 40373 8 13 33251 40375
spec 15734 1 15735
subst 40371 6373 40366 40376 40377
= 40367 13
refl 7
law 40380
subst 40379 6 6371 15797 40381
subst 40369 6372 40366 40378 40382
subst 40368 7 40366 40383 40381
+ 866 5
spec 6374 5 15223
= 40364 42
refl 40361
law 40388
subst 40387 208 866 14593 40389
subst 40365 40385 40366 40386 40390
subst 40365 40366 7 40384 40391
subst 40365 7 17 5698 40392
mp 40362 40363 40393
intro 40394
mp 1129 40360 40395
mp 13982 40396 5698
mp 1093 40359 40397
* 1317 5
s 39738
= 40399 40400
imp 40401 89
all 40402
imp 40403 89
imp 40404 89
all 40405
imp 40406 89
* 30278 1
* 30277 30277
* 30277 40409
s 40410
= 40408 40411
imp 40412 89
all 40413
= 866 30277
imp 40415 89
all 40416
imp 40417 89
spec 1503 958 5698
= 866 261
imp 40420 89
all 40421
imp 40422 89
imp 870 40423
imp 19773 40424
spec 1465 183 5698
spec 40425 255 40426
mp 19769 40427 37614
mp 19965 40428 5698
mp 40418 40419 40429
* 256 412
s 40431
* 40432 5
s 39723
= 40433 40434
imp 40435 89
all 40436
imp 40437 89
imp 40438 89
all 40439
imp 40440 89
* 253 1316
* 14287 40442
+ 40443 5
* 1317 40444
= 40445 40400
imp 40446 89
all 40447
imp 40448 89
* 276 30277
* 4403 40450
+ 40451 1
spec 40439 40452 5698
* 30278 40452
* 30801 40451
s 40455
= 40454 40456
spec 40447 40451 5698
= 40445 1
* 30278 40451
+ 40460 40408
* 1317 40443
+ 40462 40399
= 40463 1
+ 40460 40411
* 1316 1316
* 1316 40466
s 40467
+ 40462 40468
= 40469 1
* 1633 40451
s 40471
+ 40460 40472
* 406 40443
s 40474
+ 40462 40475
= 40476 1
+ 30278 1633
* 40478 40451
s 40479
+ 1317 406
* 40481 40443
s 40482
* 1 40443
s 40484
= 40483 40485
= 1 30830
= 30830 1
+ 276 183
* 40489 653
s 40490
+ 253 276
* 40492 405
s 40493
= 40494 1
+ 30277 1633
s 40496
= 1 40481
+ 1317 1
+ 1316 1
s 40500
= 40499 40501
spec 11 30277 5698
spec 40502 1633 40503
refl 40478
law 40505
subst 40498 40478 40497 40504 40506
= 40494 208
* 40492 1
+ 264 281
= 40509 40510
+ 256 5
* 40512 1
* 256 1
+ 40514 59
= 40513 40515
all 40516
spec 80 276 5698
spec 40517 183 40518
spec 40511 653 40519
refl 40491
law 40521
subst 40508 40490 40496 40520 40522
subst 40495 40497 40478 40507 40523
s 9679
= 30830 40525
+ 276 17
s 40527
= 1 40492
addS 276 17
law 40530
refl 40489
law 40532
subst 40529 40489 40528 40531 40533
= 256 208
+ 253 127
= 1 40536
refl 40527
law 40538
subst 40537 40527 142 5698 40539
refl 253
law 40541
subst 40535 142 40527 40540 40542
subst 38192 40528 40489 40534 40543
refl 30801
law 40545
subst 40526 253 40489 40544 40546
subst 40488 40491 40478 40524 40547
subst 40487 30801 40478 40548 40546
refl 40480
law 40550
subst 40486 40478 30801 40549 40551
+ 40460 40471
s 40553
+ 40462 40474
s 40555
= 40556 208
= 1 40482
* 40481 1
* 1317 1
* 406 1
+ 40560 40561
= 40559 40562
+ 40432 5
* 40564 1
* 40432 1
+ 40566 59
= 40565 40567
all 40568
spec 80 30278 5698
spec 40569 1633 40570
spec 40563 40451 40571
refl 40479
law 40573
subst 40558 40479 40553 40572 40574
refl 40554
law 40576
subst 40557 40553 40479 40575 40577
addS 40460 40471
law 40579
subst 40477 40554 40480 40578 40580
subst 40477 40480 40456 40552 40581
+ 40462 208
= 40469 40583
= 1 40474
= 40474 1
* 183 4403
* 653 40450
* 40587 40588
* 405 40442
* 1 40590
= 40591 40467
* 276 14287
= 1 40593
= 40593 1
* 183 5
* 276 40596
* 253 14278
= 40598 264
refl 40597
law 40600
subst 40599 40596 653 5698 40601
+ 40157 14732
+ 9669 40603
+ 5 40604
= 1 40598
= 40598 1
+ 5 9669
* 14883 40608
* 14885 38604
= 40610 1
+ 40608 40603
+ 38604 1
+ 17 39880
= 40613 40614
spec 15830 9669 15831
spec 40615 40603 40616
* 51 40608
* 127 40608
+ 40618 40619
* 51 38604
* 142 38604
+ 40621 40622
= 40623 1
+ 40608 40619
+ 38604 40622
= 40626 40613
= 40622 1
+ 14732 40157
spec 14739 40157 14740
* 127 9669
+ 163 40631
* 142 2033
+ 161 40633
= 40634 1
+ 14732 40631
+ 2031 40633
= 40637 14737
= 40633 1
* 5 1094
* 17 1060
= 40641 70
refl 40640
law 40643
subst 40642 1094 2033 31719 40644
* 14732 17
spec 31630 17 31631
* 163 17
* 161 127
= 40649 2677
refl 40648
law 40651
subst 40650 163 14732 14746 40652
= 1 40649
spec 31640 17 31646
subst 40654 40648 40631 40655 40652
subst 40639 40648 40646 40653 40656
subst 40639 40646 40640 40647 40657
subst 40639 40640 40157 40645 40658
refl 40636
law 40660
subst 40638 40631 40157 40659 40661
+ 1 40633
= 40634 40663
refl 40632
law 40665
subst 40664 163 14732 14746 40666
subst 40635 40636 40629 40662 40667
* 142 25
+ 161 928
= 40669 40670
* 255 8
+ 1426 1428
= 40672 40673
all 40674
spec 74 127 5698
spec 40675 5 40676
spec 40671 9669 40677
subst 40628 40632 40629 40668 40678
subst 40628 40629 40603 40630 40679
refl 40625
law 40681
subst 40627 40619 40603 40680 40682
+ 1 40622
= 40623 40684
= 40621 1
* 51 9669
+ 373 40687
+ 14538 39328
= 40689 1
+ 5 40687
+ 17 39328
= 40692 25
spec 56 9669 5698
refl 40691
law 40695
subst 40693 40687 9669 40694 40696
+ 1 39328
= 40689 40698
refl 40688
law 40700
subst 40699 373 5 14899 40701
subst 40690 40691 40608 40697 40702
spec 39348 9669 39349
subst 40686 40688 40608 40703 40704
refl 40620
law 40706
subst 40685 40618 40608 40705 40707
subst 40624 40625 40612 40683 40708
spec 14906 40608 14907
subst 40611 40620 40612 40709 40710
subst 40611 40612 40605 40617 40711
* 14883 40596
* 14885 14278
= 40714 14904
= 14278 1
* 2928 5
* 14883 17
= 40718 1
+ 373 69
+ 14538 1094
= 40721 1
+ 5 69
+ 17 1094
= 40724 25
refl 40723
law 40726
subst 40725 69 9669 31148 40727
= 40721 40182
refl 40720
law 40730
subst 40729 373 5 14899 40731
subst 40722 40723 40608 40728 40732
= 39415 39418
spec 13458 17 13459
spec 40734 5 40735
subst 40719 40720 40608 40733 40736
= 14278 9688
refl 40596
law 40739
subst 40738 183 2928 27176 40740
subst 40716 40717 40608 40737 40741
refl 40713
law 40743
subst 40715 40596 40608 40742 40744
* 1 14278
= 40598 40746
subst 40747 276 14883 14936 40601
subst 40607 40713 40609 40745 40748
subst 40607 40609 40605 40712 40749
subst 40606 40597 40605 40750 40601
* 2928 14880
+ 17 2031
* 14883 40753
= 40754 1
+ 9669 40157
+ 14880 40756
+ 2033 40252
+ 40753 40758
= 40759 1
+ 14732 40756
+ 5 40761
+ 2031 40758
+ 17 40763
= 40764 25
= 40763 1
+ 9669 40629
+ 2031 40252
+ 2033 40768
= 40769 39880
refl 40767
law 40771
subst 40770 40629 40603 40630 40772
+ 2031 39880
+ 2033 14737
= 40774 40775
+ 2548 8
+ 5 34100
= 40777 40778
all 40779
spec 34 14732 5698
spec 40780 9669 40781
spec 40776 40157 40782
subst 40766 40767 40604 40773 40783
refl 40762
law 40785
subst 40765 40761 40604 40784 40786
+ 40753 1
+ 17 14737
= 40788 40789
spec 15830 14732 15831
spec 40790 40756 40791
subst 40760 40762 40605 40787 40792
* 51 14880
* 17 14880
+ 40794 40795
* 51 40753
* 127 40753
+ 40797 40798
= 40799 1
+ 14880 40795
+ 40753 40798
= 40802 40788
= 40798 1
+ 69 40288
* 127 2031
+ 1094 40806
= 40807 1
+ 9669 40288
+ 2033 40806
= 40810 39880
= 40806 1
* 9669 127
spec 33015 127 33016
* 1094 142
= 40815 14743
refl 40298
law 40817
subst 40816 69 9669 31148 40818
= 1 40815
spec 33025 127 33026
subst 40820 40298 40288 40821 40818
subst 40812 40298 40813 40819 40822
subst 40812 40813 40157 40814 40823
refl 40809
law 40825
subst 40811 40288 40157 40824 40826
+ 1 40806
= 40807 40828
refl 40805
law 40830
subst 40829 69 9669 31148 40831
subst 40808 40809 40756 40827 40832
* 127 25
+ 1094 498
= 40834 40835
spec 34045 5 34046
spec 40836 14732 40837
subst 40804 40805 40756 40833 40838
refl 40801
law 40840
subst 40803 40795 40756 40839 40841
+ 1 40798
= 40799 40843
= 40797 1
+ 373 39969
* 51 2031
+ 14538 40847
= 40848 1
+ 5 39969
+ 17 40847
= 40851 25
spec 56 14732 5698
refl 40850
law 40854
subst 40852 39969 14732 40853 40855
+ 1 40847
= 40848 40857
refl 40846
law 40859
subst 40858 373 5 14899 40860
subst 40849 40850 14880 40856 40861
spec 39348 14732 39349
subst 40845 40846 14880 40862 40863
refl 40796
law 40865
subst 40844 40794 14880 40864 40866
subst 40800 40801 40757 40842 40867
spec 40734 14880 40735
subst 40755 40796 40757 40868 40869
subst 40755 40757 40605 40793 40870
* 2928 4403
* 14883 14287
= 40873 39415
refl 40872
law 40875
subst 40874 4403 14880 14940 40876
* 1 14287
= 40593 40878
refl 40587
law 40880
subst 40879 183 2928 27176 40881
subst 40595 40872 40752 40877 40882
subst 40595 40752 40605 40871 40883
subst 40595 40605 40597 40751 40884
subst 40595 40597 30277 40602 40885
subst 40594 40587 30277 40886 40881
* 1316 1
= 40888 40467
= 1 40590
= 40590 1
* 653 276
* 40892 30277
* 405 253
* 40894 1316
* 1 1316
= 40895 40896
spec 9680 276 9681
refl 40893
law 40899
subst 40897 40892 30277 40898 40900
= 1 40895
* 40894 1
* 405 264
= 40903 40904
spec 9755 276 9756
spec 40905 30277 40906
subst 40902 40893 40588 40907 40900
subst 40891 40893 40409 40901 40908
refl 40588
law 40910
subst 40890 40588 40409 40909 40911
refl 40410
law 40913
subst 40889 40409 40588 40912 40914
subst 40592 30277 40587 40887 40915
* 14287 1
* 406 40917
* 40593 3011
= 40918 40919
* 471 59
* 261 3233
= 40921 40922
all 40923
* 13664 59
* 1738 70
= 40925 40926
all 40927
all 40928
spec 1510 183 5698
spec 40929 653 40930
spec 40924 4403 40931
spec 40920 40450 40932
subst 40586 40589 40410 40916 40933
refl 40471
law 40935
subst 40585 40471 40410 40934 40936
refl 40465
law 40938
subst 40584 40410 40471 40937 40939
subst 40470 40473 40456 40582 40940
+ 40462 1
= 40463 40942
refl 40461
law 40944
subst 40943 40408 40411 5698 40945
subst 40464 40465 40456 40941 40946
+ 40443 1
* 1317 40948
+ 40462 40560
= 40949 40950
* 40432 8
+ 40433 40566
= 40952 40953
all 40954
spec 74 30278 5698
spec 40955 40451 40956
spec 40951 1 40957
subst 40459 40461 40456 40947 40958
mp 40457 40458 40959
intro 40960
mp 40449 40453 40961
intro 40962
mp 40441 5698 40963
intro 40964
gen 40965
mp 40414 40430 40966
intro 40967
dne 40968
mp 40407 5698 40969
intro 40970
gen 40971
mp 40356 40398 40972
intro 40973
dne 40974
mp 40353 5698 40975
intro 40976
gen 40977
mp 248 5698 40978
intro 40979
dne 40980
intro 40981
intro 40982
intro 40983
intro 40984
gen 40985
gen 40986
gen 40987
gen 40988
mp 1550 40343 40989
intro 40990
* 1060 69
= 40992 1
* 127 83
* 127 69
* 142 40995
= 40996 1
* 127 9671
* 161 163
= 1 40999
spec 31640 70 31646
refl 1506
law 41002
subst 41000 1506 40998 41001 41003
= 40996 928
= 40995 1
* 17 163
= 1 41007
= 41007 1
= 41007 70
refl 9671
law 41011
subst 41010 70 9688 31258 41012
subst 41009 40286 40153 40307 41013
subst 41008 9671 40153 41014 41012
* 17 64
= 40631 1
* 1 69
= 40640 59
refl 41018
law 41020
subst 41019 69 9669 31148 41021
* 9688 5
spec 31755 5 31756
* 70 5
= 40648 9688
refl 41025
law 41027
subst 41026 70 9688 31258 41028
= 1 40648
spec 9713 5 31766
subst 41030 41025 41016 41031 41028
subst 41017 41025 41023 41029 41032
subst 41017 41023 41018 41024 41033
subst 41017 41018 40153 41022 41034
= 40995 498
refl 83
law 41037
subst 41036 59 64 9691 41038
subst 41006 41016 40153 41035 41039
subst 41006 40153 9671 41015 41040
refl 40994
law 41042
subst 41005 83 9671 41041 41043
subst 40997 40998 1506 41004 41044
spec 39264 59 39265
subst 40993 40994 1506 41045 41046
gen 41047
gen 41048
gen 41049
gen 41050
mp 1511 40991 41051
intro 41052
* 17 495
s 41054
= 35007 41055
imp 41056 89
all 41057
imp 41058 89
s 59
* 6 41060
= 41061 1498
spec 41057 41060 5698
s 64
* 208 41064
* 1 13642
s 41066
= 41065 41067
* 6 5
s 41069
* 15111 41070
= 41071 1
+ 13642 41066
+ 13642 41073
+ 13642 41074
+ 1 41075
+ 1 41076
+ 1 41077
+ 51 41078
+ 51 41079
* 208 14234
s 41081
* 6 4001
s 41083
= 1 41084
= 41084 1
+ 41079 51
+ 1496 1497
+ 1496 41088
+ 1496 41089
+ 5 41090
+ 5 41091
+ 5 41092
+ 51 41093
+ 41094 51
= 41095 1
+ 41078 51
+ 51 41097
+ 41093 51
+ 51 41099
= 41100 866
= 41099 1
+ 51 41077
+ 1 41103
spec 19169 41077 19171
+ 41077 51
+ 1 41106
+ 41092 51
+ 5 41108
= 41109 8
= 41108 1
+ 51 41076
+ 1 41112
spec 19169 41076 19171
+ 41076 51
+ 1 41115
+ 41091 51
+ 5 41117
= 41118 8
= 41117 1
+ 51 41075
+ 1 41121
spec 19169 41075 19171
+ 41075 51
+ 1 41124
+ 41090 51
+ 5 41126
= 41127 8
= 41126 1
+ 51 41074
+ 13642 41130
+ 1496 866
= 41132 15332
spec 15323 51 15324
spec 41133 41074 41134
+ 41074 51
+ 13642 41136
+ 41089 51
+ 1496 41138
= 41139 4007
= 41138 1
+ 51 41073
+ 13642 41142
spec 41133 41073 41134
+ 41073 51
+ 13642 41145
+ 41088 51
+ 1496 41147
= 41148 4007
= 41147 1
+ 51 41066
+ 13642 41151
spec 41133 41066 41134
+ 41066 51
+ 13642 41154
+ 1497 51
+ 1496 41156
= 41157 4007
+ 1497 1
+ 1 1497
= 41159 41160
spec 15 41066 5698
spec 41161 51 41162
refl 41155
law 41164
subst 41158 41154 41151 41163 41165
+ 41088 1
+ 1496 41159
= 41167 41168
+ 495 5
+ 41170 1
= 41171 15320
all 41172
spec 23 13642 5698
spec 41173 41066 41174
spec 41169 51 41175
subst 41150 41155 41152 41166 41176
subst 41150 41152 41142 41153 41177
refl 41146
law 41179
subst 41149 41145 41142 41178 41180
+ 41089 1
+ 1496 41167
= 41182 41183
spec 41173 41073 41174
spec 41184 51 41185
subst 41141 41146 41143 41181 41186
subst 41141 41143 41130 41144 41187
refl 41137
law 41189
subst 41140 41136 41130 41188 41190
+ 41090 1
+ 1496 41182
= 41192 41193
spec 41173 41074 41174
spec 41194 51 41195
subst 41129 41137 41131 41191 41196
subst 41129 41131 41121 41135 41197
refl 41125
law 41199
subst 41128 41124 41121 41198 41200
+ 41091 1
+ 5 41192
= 41202 41203
spec 22 41075 19181
spec 41204 51 41205
subst 41120 41125 41122 41201 41206
subst 41120 41122 41112 41123 41207
refl 41116
law 41209
subst 41119 41115 41112 41208 41210
+ 41092 1
+ 5 41202
= 41212 41213
spec 22 41076 19181
spec 41214 51 41215
subst 41111 41116 41113 41211 41216
subst 41111 41113 41103 41114 41217
refl 41107
law 41219
subst 41110 41106 41103 41218 41220
+ 41093 1
+ 5 41212
= 41222 41223
spec 22 41077 19181
spec 41224 51 41225
subst 41102 41107 41104 41221 41226
subst 41102 41104 41079 41105 41227
refl 41098
law 41229
subst 41101 41097 41079 41228 41230
+ 41094 1
+ 51 41222
= 41232 41233
spec 6375 41078 6376
spec 41234 51 41235
subst 41096 41098 41080 41231 41236
s 41079
= 1 41095
+ 41079 0
s 41240
+ 41094 0
s 41242
= 41243 208
add0 41079
law 41245
refl 41241
law 41247
subst 41244 41240 41079 41246 41248
addS 41079 0
law 41250
subst 41096 41241 41238 41249 41251
refl 41087
law 41253
subst 41239 41087 41238 41252 41254
= 41084 208
= 41083 1
* 866 15217
* 6371 28616
= 41259 1
+ 1 41074
+ 15217 41261
+ 5 41089
+ 28616 41263
= 41264 1
+ 15216 41261
+ 51 41266
+ 28615 41263
+ 51 41268
= 41269 866
= 41268 1
+ 15215 41261
+ 1 41272
+ 28614 41263
+ 5 41274
= 41275 8
= 41274 1
+ 13642 41261
+ 1 41278
+ 1496 41263
+ 5 41280
= 41281 8
spec 15319 41074 15325
refl 41279
law 41284
subst 41282 41278 41076 41283 41285
+ 28614 1
= 41287 15318
spec 22 13642 19181
spec 41288 41261 41289
subst 41277 41279 41077 41286 41290
refl 41273
law 41292
subst 41276 41272 41077 41291 41293
+ 28615 1
+ 5 41287
= 41295 41296
spec 22 15215 19181
spec 41297 41261 41298
subst 41271 41273 41078 41294 41299
refl 41267
law 41301
subst 41270 41266 41078 41300 41302
+ 51 41295
= 28618 41304
spec 6375 15216 6376
spec 41305 41261 41306
subst 41265 41267 41079 41303 41307
* 51 15217
* 1 15217
+ 41309 41310
* 51 28616
* 5 28616
+ 41312 41313
= 41314 1
+ 15217 41310
+ 28616 41313
= 41317 28618
= 41313 1
* 1 15216
+ 52 41320
* 5 28615
+ 15236 41322
= 41323 1
+ 1 41320
+ 5 41322
= 41326 8
= 41322 1
* 1 15215
+ 13642 41329
* 5 28614
+ 1496 41331
= 41332 4007
* 5 8
+ 1496 59
= 41334 41335
spec 73 1 15247
spec 41336 13642 41337
refl 41330
law 41339
subst 41333 41329 41073 41338 41340
spec 41336 15215 41337
subst 41328 41330 41074 41341 41342
refl 41325
law 41344
subst 41327 41320 41074 41343 41345
+ 1 41322
= 41323 41347
refl 41321
law 41349
subst 41348 52 1 15240 41350
subst 41324 41325 41261 41346 41351
spec 15246 15216 15248
subst 41319 41321 41261 41352 41353
refl 41316
law 41355
subst 41318 41310 41261 41354 41356
+ 1 41313
= 41314 41358
= 41312 1
* 51 15216
+ 3987 41361
* 51 28615
+ 3987 41363
= 41364 1
+ 51 41361
+ 51 41363
= 41367 866
= 41363 1
* 51 15215
+ 55 41370
* 51 28614
+ 373 41372
= 41373 1
+ 1 41370
+ 5 41372
= 41376 8
= 41372 1
* 51 13642
+ 55 41379
* 51 1496
+ 373 41381
= 41382 1
+ 1 41379
+ 5 41381
= 41385 8
spec 56 13642 5698
refl 41384
law 41388
subst 41386 41379 13642 41387 41389
+ 1 41381
= 41382 41391
refl 41380
law 41393
subst 41392 55 1 14586 41394
subst 41383 41384 15215 41390 41395
spec 13437 13642 19315
subst 41378 41380 15215 41396 41397
refl 41375
law 41399
subst 41377 41370 15215 41398 41400
+ 1 41372
= 41373 41402
refl 41371
law 41404
subst 41403 55 1 14586 41405
subst 41374 41375 15216 41401 41406
spec 13437 15215 19315
subst 41369 41371 15216 41407 41408
refl 41366
law 41410
subst 41368 41361 15216 41409 41411
+ 1 41363
= 41364 41413
refl 41362
law 41415
subst 41414 3987 51 6424 41416
subst 41365 41366 15217 41412 41417
spec 13434 15216 13440
subst 41360 41362 15217 41418 41419
refl 41311
law 41421
subst 41359 41309 15217 41420 41422
subst 41315 41316 41262 41357 41423
spec 13457 15217 15277
subst 41260 41311 41262 41424 41425
subst 41260 41262 41079 41308 41426
* 866 14234
* 6371 4001
= 41429 13455
refl 41428
law 41431
subst 41430 14234 15217 15293 41432
* 1 4001
= 41083 41434
refl 41081
law 41436
subst 41435 208 866 14593 41437
subst 41257 41428 41258 41433 41438
subst 41257 41258 41079 41427 41439
refl 41082
law 41441
subst 41256 41081 41079 41440 41442
subst 41086 41238 41087 41255 41443
subst 41086 41087 41080 41237 41444
subst 41085 41082 41080 41445 41442
+ 51 15215
* 6369 41447
+ 51 28614
* 28529 41449
= 41450 1
+ 1 41261
+ 51 41452
+ 41447 41453
+ 5 41263
+ 51 41455
+ 41449 41456
= 41457 1
+ 15215 41453
+ 51 41459
+ 28614 41456
+ 51 41461
= 41462 866
= 41461 1
+ 13642 41453
+ 1 41465
+ 1496 41456
+ 5 41467
= 41468 8
= 41467 1
+ 13642 41452
+ 51 41471
+ 1496 41455
+ 51 41473
= 41474 866
= 41473 1
spec 15319 41261 15325
subst 41476 41279 41077 41286 41477
refl 41472
law 41479
subst 41475 41471 41077 41478 41480
spec 41133 41452 41134
subst 41470 41472 41103 41481 41482
refl 41466
law 41484
subst 41469 41465 41103 41483 41485
spec 41288 41453 41289
subst 41464 41466 41104 41486 41487
subst 41464 41104 41079 41105 41488
refl 41460
law 41490
subst 41463 41459 41079 41489 41491
+ 41449 1
+ 51 41287
= 41493 41494
spec 6375 15215 6376
spec 41495 41453 41496
subst 41458 41460 41080 41492 41497
* 51 41447
* 866 41447
+ 41499 41500
* 51 41449
* 6371 41449
+ 41502 41503
= 41504 1
+ 41447 41500
+ 41449 41503
= 41507 41493
= 41503 1
+ 1 41073
+ 41447 41510
+ 5 41088
+ 41449 41512
= 41513 1
+ 15215 41510
+ 51 41515
+ 28614 41512
+ 51 41517
= 41518 866
= 41517 1
+ 13642 41510
+ 1 41521
+ 1496 41512
+ 5 41523
= 41524 8
spec 15319 41073 15325
refl 41522
law 41527
subst 41525 41521 41261 41526 41528
spec 41288 41510 41289
subst 41520 41522 41452 41529 41530
refl 41516
law 41532
subst 41519 41515 41452 41531 41533
spec 41495 41510 41496
subst 41514 41516 41453 41534 41535
* 1 41447
+ 41499 41537
* 5 41449
+ 41502 41539
= 41540 1
+ 41447 41537
+ 41449 41539
= 41543 41493
= 41539 1
+ 52 41329
+ 15236 41331
= 41547 1
+ 1 41329
+ 5 41331
= 41550 8
refl 41549
law 41552
subst 41551 41329 41073 41338 41553
+ 1 41331
= 41547 41555
refl 41546
law 41557
subst 41556 52 1 15240 41558
subst 41548 41549 41510 41554 41559
spec 15246 15215 15248
subst 41545 41546 41510 41560 41561
refl 41542
law 41563
subst 41544 41537 41510 41562 41564
+ 1 41539
= 41540 41566
= 41502 1
+ 3987 41370
+ 3987 41372
= 41570 1
+ 51 41370
+ 51 41372
= 41573 866
refl 41572
law 41575
subst 41574 41370 15215 41398 41576
= 41570 41402
refl 41569
law 41579
subst 41578 3987 51 6424 41580
subst 41571 41572 41447 41577 41581
spec 13434 15215 13440
subst 41568 41569 41447 41582 41583
refl 41538
law 41585
subst 41567 41499 41447 41584 41586
subst 41541 41542 41511 41565 41587
spec 13457 41447 15277
subst 41509 41538 41511 41588 41589
subst 41509 41511 41453 41536 41590
refl 41506
law 41592
subst 41508 41500 41453 41591 41593
+ 1 41503
= 41504 41595
refl 41501
law 41597
subst 41596 41499 41447 41584 41598
subst 41505 41506 41454 41594 41599
spec 28560 41447 28561
subst 41451 41501 41454 41600 41601
subst 41451 41454 41080 41498 41602
* 208 1
s 41604
* 6369 41605
* 28529 41070
= 41607 28558
= 41070 1
+ 15215 51
+ 28614 51
= 41611 1
+ 1 15295
spec 19169 13642 19171
+ 1 15340
+ 5 15342
= 41616 8
refl 41615
law 41618
subst 41617 15340 15295 15341 41619
spec 41288 51 41289
subst 41612 41615 41613 41620 41621
subst 41612 41613 41447 41614 41622
s 15215
= 1 41611
+ 15215 0
s 41626
+ 28614 0
s 41628
= 41629 208
add0 15215
law 41631
refl 41627
law 41633
subst 41630 41626 15215 41632 41634
addS 15215 0
law 41636
subst 41612 41627 41624 41635 41637
refl 41610
law 41639
subst 41625 41610 41624 41638 41640
= 41070 208
= 41069 1
= 41069 64
refl 41604
law 41645
subst 41644 208 866 14593 41646
subst 41643 28532 15215 28548 41647
refl 41605
law 41649
subst 41642 41604 15215 41648 41650
subst 41609 41624 41610 41641 41651
subst 41609 41610 41447 41623 41652
refl 41606
law 41654
subst 41608 41605 41447 41653 41655
* 1 41070
= 41071 41657
* 28520 41605
refl 41659
law 41660
subst 41658 28520 6369 28600 41661
subst 41072 41606 41448 41656 41662
subst 41072 41448 41080 41603 41663
subst 41072 41080 41082 41446 41664
subst 41068 208 5 28516 41665
mp 41062 41063 41666
intro 41667
mp 41059 5698 41668
intro 41669
gen 41670
mp 211 28489 41671
intro 41672
dne 41673
intro 41674
gen 41675
mp 1504 41053 41676
intro 41677
imp 15146 837
imp 870 41679
all 41680
imp 41681 1485
imp 41682 89
imp 41683 89
imp 870 41684
imp 41685 89
imp 41686 89
all 41687
imp 41688 89
imp 1493 41689
all 41690
imp 2086 837
imp 870 41692
all 41693
imp 41694 215
imp 41695 89
imp 41696 89
imp 870 41697
imp 41698 89
imp 41699 89
all 41700
imp 41701 89
ind 1493
= 59 183
imp 41704 89
all 41705
imp 41706 89
imp 2086 41707
imp 870 41708
all 41709
imp 117 89
imp 41710 41711
imp 41712 89
imp 41713 89
imp 1395 41714
imp 41715 89
spec 41700 208 5698
mp 1395 5698 40358
= 866 0
imp 41719 89
all 41720
imp 41721 89
spec 196 0 5698
spec 13868 1 13869
spec 13867 0 41724
mp 870 41725 5698
mp 2086 41726 5698
mp 41722 41723 41727
intro 41728
dne 41729
intro 41730
intro 41731
gen 41732
mp 41710 5698 41733
mp 117 41734 37386
intro 41735
mp 41713 41718 41736
intro 41737
mp 41716 41717 41738
intro 41739
mp 41702 41703 41740
= 8 253
imp 41742 89
all 41743
imp 41744 89
imp 41745 837
imp 870 41746
all 41747
imp 41748 14020
imp 41749 89
imp 41750 89
imp 870 41751
imp 41752 89
imp 41753 89
all 41754
imp 41755 89
* 5 183
= 866 41757
imp 41758 89
all 41759
imp 41760 89
* 17 276
= 59 41762
imp 41763 89
all 41764
imp 41765 89
imp 15146 41766
imp 870 41767
all 41768
= 128 41757
imp 41770 89
all 41771
imp 41772 89
imp 41773 89
imp 41769 41774
imp 41775 89
imp 41776 89
imp 41761 41777
imp 41778 89
spec 41754 15287 5698
spec 1465 1 5698
spec 1464 6 41781
mp 870 41782 5698
spec 1395 5 5698
mp 33721 41783 41784
mp 41761 5698 41785
= 1 183
imp 41787 89
spec 31160 183 31162
imp 1519 912
imp 870 41790
spec 41791 1 5698
mp 870 41792 5698
spec 1475 17 20870
spec 224 183 14349
mp 15146 41795 5698
mp 41788 41796 5698
mp 293 41794 41797
mp 1481 41793 41798
mp 837 41789 41799
mp 41766 5698 41800
intro 41801
= 64 41757
spec 41764 5 5698
= 9688 41762
subst 839 1 183 5698 6333
* 1 276
= 281 41807
spec 66 183 5698
spec 41808 5 41809
subst 41805 183 1 41806 41810
mp 41803 41804 41811
intro 41812
mp 41766 5698 41813
intro 41814
mp 41788 41802 41815
intro 41816
dne 41817
intro 41818
intro 41819
gen 41820
mp 41769 5698 41821
= 8 41757
imp 41823 89
all 41824
imp 41825 89
spec 36689 1 36690
spec 28081 15287 41827
mp 136 41828 5698
spec 876 1 5698
spec 875 6 41830
mp 33721 41831 41784
mp 41826 41829 41832
mp 41773 41822 41833
intro 41834
mp 41776 41786 41835
intro 41836
mp 41779 41780 41837
intro 41838
intro 41839
mp 136 5698 5698
intro 41841
intro 41842
mp 1486 5698 41843
intro 41844
dne 41845
mp 136 41840 41846
intro 41847
mp 1484 5698 5698
intro 41849
intro 41850
mp 1486 5698 41851
intro 41852
dne 41853
mp 1484 41848 41854
intro 41855
mp 1487 5698 5698
intro 41857
intro 41858
mp 1489 5698 41859
intro 41860
dne 41861
mp 1487 41856 41862
intro 41863
mp 1489 5698 36829
intro 41865
dne 41866
mp 870 41864 41867
intro 41868
mp 1490 41869 5698
mp 41756 5698 41870
intro 41871
gen 41872
mp 1492 5698 41873
intro 41874
dne 41875
intro 41876
gen 41877
mp 41691 41741 41878
gen 41879
mp 1495 41678 41880
intro 41881
+ 15780 1
= 41883 14567
imp 41884 89
all 41885
imp 41886 89
= 18194 18
imp 41888 89
all 41889
imp 41890 89
imp 41891 28079
all 41892
spec 181 5 5698
spec 41893 1 41894
spec 179 51 41895
= 184 14567
imp 41897 89
all 41898
imp 41899 89
= 41883 183
imp 41901 89
all 41902
imp 41903 89
+ 14912 1
= 41905 276
imp 41906 89
all 41907
imp 41908 89
= 41905 5
imp 41910 89
all 41911
imp 41912 89
imp 13560 41913
imp 41909 41914
+ 14917 1
= 41916 17
imp 41917 89
all 41918
imp 41919 89
= 41916 5
imp 41921 89
all 41922
imp 41923 89
imp 123 41924
imp 41920 41925
all 41926
spec 140 14567 5698
spec 41927 6 41928
spec 41915 13490 41929
= 14567 6
imp 15782 41913
spec 125 14567 5698
spec 41932 6 41933
refl 6
law 41935
subst 41787 6 6371 15797 41936
subst 15782 6371 6 41937 15779
mp 41931 41934 41938
mp 41904 41930 41939
= 7 14567
imp 41941 89
all 41942
imp 41943 89
spec 13781 13490 13786
mp 188 41945 5698
= 208 13490
spec 14560 13490 14561
subst 14568 13490 866 14566 14583
subst 14559 866 13490 41949 14593
mp 41947 41948 41950
mp 41944 41946 41951
mp 41900 41940 41952
mp 41887 41896 41953
intro 41954
gen 41955
gen 41956
mp 1477 41882 41957
intro 41958
= 928 1094
imp 41960 89
all 41961
imp 41962 89
* 127 64
= 41964 69
spec 41961 64 5698
* 142 9669
= 41967 1
* 498 5
* 926 17
= 41970 9688
refl 41969
law 41972
subst 41971 498 17 5698 41973
= 1 41970
spec 31738 5 31739
subst 41975 41969 41964 41976 41973
subst 41968 41969 69 41974 41977
mp 41965 41966 41978
intro 41979
mp 41963 5698 41980
intro 41981
gen 41982
mp 1422 5698 41983
intro 41984
dne 41985
intro 41986
gen 41987
gen 41988
gen 41989
mp 1474 41959 41990
intro 41991
+ 3987 1
= 41993 69
imp 41994 89
all 41995
imp 41996 89
= 41993 5
imp 41998 89
all 41999
imp 42000 89
imp 42001 870
imp 3991 42002
spec 13868 3987 13869
spec 42003 59 42004
= 51 3987
imp 13346 870
spec 125 51 5698
spec 42007 3987 42008
mp 42006 42009 15407
mp 3991 42005 42010
= 41993 163
imp 42012 89
all 42013
imp 42014 89
imp 870 42015
imp 1089 42016
= 37594 926
imp 42018 89
all 42019
imp 42020 89
imp 123 42021
imp 1515 42022
all 42023
spec 37609 5 37610
spec 42024 51 42025
spec 42017 1 42026
mp 1458 42027 5698
mp 870 42028 5698
mp 41997 42011 42029
intro 42030
intro 42031
gen 42032
gen 42033
mp 1466 41992 42034
intro 42035
imp 881 89
= 927 2198
imp 42038 89
all 42039
imp 42040 89
imp 42041 89
all 42042
imp 42043 89
imp 42044 89
all 42045
imp 42046 89
imp 42047 89
imp 881 1140
imp 42047 13327
imp 42048 34891
imp 42051 89
imp 42050 42052
imp 42053 89
imp 42037 42054
imp 42055 89
imp 42049 42056
imp 42057 89
spec 1450 371 5698
mp 881 5698 5698
intro 42060
dne 42061
intro 42062
mp 42049 5698 42063
mp 42047 5698 5698
intro 42065
dne 42066
intro 42067
mp 42050 5698 42068
mp 42051 42069 34902
intro 42070
intro 42071
mp 42055 42064 42072
intro 42073
mp 42058 42059 42074
intro 42075
mp 1452 5698 42076
intro 42077
= 51 0
imp 881 42079
imp 42047 34909
imp 42048 13345
imp 42082 89
imp 42081 42083
imp 42084 89
imp 42037 42085
imp 42086 89
imp 42080 42087
imp 42088 89
spec 1450 51 5698
mp 42080 5698 42063
mp 42081 5698 34916
mp 42082 42092 42068
intro 42093
intro 42094
mp 42086 42091 42095
intro 42096
mp 42089 42090 42097
intro 42098
mp 1452 5698 42099
intro 42100
mp 42048 42078 42101
intro 42102
dne 42103
mp 1452 5698 42104
intro 42105
imp 881 20102
imp 42047 19586
= 0 371
imp 42048 42109
imp 42110 89
imp 42108 42111
imp 42112 89
imp 42037 42113
imp 42114 89
imp 42107 42115
imp 42116 89
spec 1450 0 5698
mp 42107 5698 20151
mp 42114 42119 42063
intro 42120
mp 42117 42118 42121
intro 42122
mp 1452 5698 42123
intro 42124
mp 42037 42106 42125
intro 42126
dne 42127
gen 42128
gen 42129
mp 1454 42036 42130
intro 42131
imp 331 89
all 42133
+ 1595 5
= 42135 17
imp 42136 89
all 42137
imp 42138 89
imp 42139 89
imp 355 42140
imp 42141 89
imp 42142 89
all 42143
imp 42144 89
spec 1407 28513 5698
spec 42145 17 42146
imp 35196 89
spec 35195 1 5698
= 42135 255
imp 42150 89
all 42151
imp 42152 89
imp 42153 89
imp 355 42154
imp 42155 89
imp 42156 363
* 959 1
+ 42158 5
= 42159 653
imp 42160 89
all 42161
imp 42162 89
imp 42163 89
imp 963 42164
imp 42165 89
imp 42166 972
all 42167
= 324 405
imp 42169 89
all 42170
imp 42171 89
imp 42172 89
imp 313 42173
imp 42174 89
imp 42175 35206
all 42176
all 42177
spec 1412 127 5698
spec 42178 17 42179
spec 42168 5 42180
spec 42157 1 42181
mp 331 42182 5698
mp 322 42149 42183
intro 42184
mp 42148 5698 42185
intro 42186
gen 42187
mp 42134 42147 42188
intro 42189
dne 42190
gen 42191
gen 42192
gen 42193
mp 1419 42132 42194
intro 42195
mp 313 5698 5698
intro 42197
intro 42198
mp 330 5698 42199
intro 42200
dne 42201
mp 313 5698 42202
mp 328 5698 5698
intro 42204
intro 42205
mp 330 5698 42206
intro 42207
dne 42208
spec 346 1 5698
+ 37489 17
= 42211 42
= 1595 343
spec 66 309 5698
spec 42213 1 42214
refl 324
law 42216
subst 42212 323 314 42215 42217
= 1 42211
subst 42219 324 142 5698 42217
subst 20238 324 315 42218 42220
mp 316 42210 42221
intro 42222
mp 348 5698 42223
intro 42224
gen 42225
mp 327 42209 42226
intro 42227
dne 42228
mp 319 42203 42229
intro 42230
intro 42231
gen 42232
gen 42233
gen 42234
gen 42235
mp 1413 42196 42236
intro 42237
= 294 183
imp 42239 89
all 42240
imp 42241 89
imp 42242 89
imp 293 42243
imp 42244 89
imp 42245 89
all 42246
imp 42247 89
imp 1406 42248
all 42249
= 35008 0
imp 42251 89
all 42252
imp 42253 89
imp 42254 89
imp 35006 42255
imp 42256 89
imp 42257 89
all 42258
imp 42259 89
ind 1406
+ 58 0
= 42262 0
imp 42263 89
all 42264
imp 42265 89
imp 42266 89
imp 1395 42267
imp 42268 89
spec 42258 0 5698
+ 28511 0
= 42271 0
spec 42264 0 5698
* 6 0
+ 42274 0
= 42275 1
mul0 208
law 42277
add0 28511
law 42279
subst 42276 28511 0 42278 42280
mp 42272 42273 42281
intro 42282
mp 42266 41718 42283
intro 42284
mp 42269 42270 42285
intro 42286
mp 42260 42261 42287
+ 264 5
= 42289 276
imp 42290 89
all 42291
imp 42292 89
imp 42293 89
imp 31963 42294
imp 42295 89
imp 42296 89
all 42297
imp 42298 89
mp 1400 5698 5698
intro 42300
intro 42301
mp 1402 5698 42302
intro 42303
dne 42304
+ 40514 5
= 42306 253
imp 42307 89
all 42308
imp 42309 89
imp 42310 89
imp 577 42311
imp 42312 89
imp 42313 89
all 42314
imp 42315 89
= 6 276
imp 42317 89
= 15045 253
imp 42319 89
all 42320
imp 42321 89
+ 264 183
= 42323 276
imp 42324 89
all 42325
imp 42326 89
imp 42327 89
imp 42322 42328
imp 42329 89
spec 42314 6 5698
imp 15776 89
imp 42332 15141
imp 13560 42333
spec 225 6 5698
spec 42334 276 42335
mp 12743 42336 5698
mp 42318 42337 5698
mp 42322 5698 42338
+ 281 6
= 42340 183
spec 42325 1 5698
+ 261 183
= 42343 1
s 294
+ 261 17
s 42346
= 42347 208
refl 42345
law 42349
subst 42348 294 17 5698 42350
addS 281 5
law 42352
subst 42344 42345 183 42351 42353
mp 42341 42342 42354
intro 42355
mp 42327 42339 42356
intro 42357
mp 42330 42331 42358
intro 42359
mp 42316 5698 42360
intro 42361
+ 264 0
= 42363 276
imp 42364 89
all 42365
imp 42366 89
imp 42367 89
imp 19773 42368
imp 42369 89
spec 42314 0 5698
spec 1395 127 5698
mp 19773 5698 42372
* 276 208
+ 42374 0
= 42375 183
spec 42365 208 5698
* 253 6
+ 42378 0
= 42379 1
+ 281 276
+ 261 253
= 42382 1
+ 64 1
+ 64 183
= 42384 42385
= 1 253
subst 41787 6 276 5698 41936
refl 276
law 42389
subst 42387 276 6 42388 42390
+ 58 6
refl 42392
law 42393
subst 42386 6 276 42391 42394
subst 42383 42340 183 42354 42395
mulS 276 1
law 42397
add0 42374
law 42399
subst 42380 42374 42381 42398 42400
subst 42380 42381 183 42396 42401
mp 42376 42377 42402
intro 42403
mp 42367 42373 42404
intro 42405
mp 42370 42371 42406
intro 42407
mp 42316 5698 42408
intro 42409
mp 42318 42362 42410
intro 42411
dne 42412
mp 42316 5698 42413
intro 42414
gen 42415
mp 1399 42305 42416
intro 42417
dne 42418
intro 42419
mp 293 5698 5698
intro 42421
intro 42422
mp 1402 5698 42423
intro 42424
dne 42425
mp 293 42420 42426
mp 42299 5698 42427
intro 42428
gen 42429
mp 1405 5698 42430
intro 42431
dne 42432
intro 42433
gen 42434
mp 42250 42288 42435
gen 42436
mp 1408 42238 42437
intro 42438
gen 33727
mp 1396 42439 42440
intro 42441
= 51 344
imp 42443 89
all 42444
imp 42445 89
imp 42446 89
imp 342 42447
imp 42448 89
imp 30826 790
imp 42450 89
imp 42451 89
all 42452
imp 42453 89
= 51 432
imp 42455 89
all 42456
imp 42457 89
imp 42458 89
imp 430 42459
imp 42460 89
imp 42461 89
imp 42454 42462
imp 42463 89
imp 42464 89
imp 42449 42465
imp 42466 89
imp 42467 89
all 42468
imp 42469 89
imp 42470 89
all 42471
imp 42472 89
imp 404 42473
all 42474
imp 42475 89
imp 30934 42476
imp 42477 89
imp 42478 89
imp 30934 42479
imp 42480 89
imp 42481 89
all 42482
imp 42483 89
spec 1386 51 5698
* 276 51
s 42486
= 184 42487
imp 42488 89
all 42489
imp 42490 89
* 1 42487
+ 42492 17
= 51 42493
imp 42494 89
all 42495
imp 42496 89
imp 42497 89
imp 42491 42498
imp 42499 89
* 424 51
s 42501
= 423 42502
imp 42503 89
all 42504
imp 42505 89
* 1 42502
+ 42507 69
= 51 42508
imp 42509 89
all 42510
imp 42511 89
imp 42512 89
imp 42506 42513
imp 42514 89
imp 42515 89
imp 1863 42516
imp 42517 89
imp 42518 89
imp 42500 42519
imp 42520 89
imp 42521 89
all 42522
imp 42523 89
imp 42524 89
all 42525
imp 42526 89
imp 404 42527
all 42528
imp 42529 89
imp 30983 42530
imp 42531 89
imp 42532 89
imp 30983 42533
imp 42534 89
spec 42482 51 5698
= 371 30970
= 371 1
imp 42538 833
spec 125 371 5698
spec 42539 30970 42540
subst 42538 6359 30970 31035 6409
mp 42537 42541 42542
mp 30974 5698 42543
mp 30980 42544 31063
intro 42545
mp 30983 5698 42546
mp 42529 42547 39509
intro 42548
mp 42532 42547 42549
intro 42550
mp 42535 42536 42551
intro 42552
mp 42484 42485 42553
intro 42554
gen 42555
gen 42556
gen 42557
mp 1391 42442 42558
intro 42559
= 127 59
imp 42561 89
imp 762 42562
imp 42563 89
imp 42564 89
imp 12939 42565
imp 42566 89
imp 42567 89
all 42568
imp 42569 89
imp 42570 89
all 42571
imp 42572 89
imp 4509 12991
all 42574
imp 42575 89
imp 21458 42576
imp 42577 89
imp 42578 89
imp 387 42579
imp 42580 89
imp 42581 89
all 42582
imp 42583 89
imp 42584 89
all 42585
imp 42586 89
imp 35262 21510
imp 42588 89
imp 42589 89
imp 42587 42590
imp 42591 89
imp 42592 89
all 42593
imp 42594 89
imp 42595 89
all 42596
imp 42597 89
= 184 29651
imp 42599 89
all 42600
imp 42601 89
+ 29656 17
= 142 42603
imp 42604 89
all 42605
imp 42606 89
imp 42607 89
imp 42602 42608
imp 42609 89
= 423 29547
imp 42611 89
all 42612
imp 42613 89
+ 29552 69
= 142 42615
imp 42616 89
all 42617
imp 42618 89
imp 42619 89
imp 42614 42620
imp 42621 89
imp 42622 89
imp 35262 42623
imp 42624 89
imp 42625 89
imp 42610 42626
imp 42627 89
imp 42628 89
all 42629
imp 42630 89
imp 42631 89
all 42632
spec 1231 127 5698
mp 13221 42634 13230
imp 6582 5853
all 42636
imp 42637 89
imp 6578 42638
imp 42639 89
imp 42640 89
imp 387 42641
imp 42642 89
imp 42643 89
all 42644
imp 42645 89
imp 42646 89
all 42647
imp 42648 89
imp 21503 6613
imp 42650 89
imp 42651 89
imp 42649 42652
imp 42653 89
imp 42654 89
all 42655
imp 42656 89
imp 42657 89
all 42658
imp 42659 89
imp 6676 4476
all 42661
imp 42662 89
imp 6672 42663
imp 42664 89
imp 42665 89
imp 387 42666
imp 42667 89
imp 42668 89
all 42669
imp 42670 89
imp 42671 89
all 42672
imp 42673 89
imp 21607 22295
imp 42675 89
imp 42676 89
imp 42674 42677
imp 42678 89
imp 42679 89
all 42680
imp 42681 89
imp 42682 89
all 42683
imp 42684 89
= 3339 6565
imp 42686 89
all 42687
imp 42688 89
+ 6570 255
= 17 42690
imp 42691 89
all 42692
imp 42693 89
imp 42694 89
imp 42689 42695
imp 42696 89
imp 42697 42638
imp 42698 89
imp 42699 89
imp 387 42700
imp 42701 89
imp 42702 89
all 42703
imp 42704 89
imp 42705 89
all 42706
imp 42707 89
= 255 70
imp 42709 89
imp 21503 42710
imp 42711 89
imp 42712 89
imp 42708 42713
imp 42714 89
imp 42715 89
all 42716
imp 42717 89
spec 42683 5 5698
spec 42716 1 5698
= 255 380
imp 42721 89
all 42722
imp 42723 89
imp 42724 89
imp 378 42725
imp 42726 89
= 255 13147
imp 42728 89
all 42729
imp 42730 89
imp 42731 89
imp 13146 42732
imp 42733 89
= 412 432
imp 42735 89
all 42736
imp 42737 89
imp 42738 89
imp 430 42739
imp 42740 89
imp 42741 89
imp 4245 42742
imp 42743 89
imp 42744 89
imp 30595 42745
imp 42746 89
imp 42747 89
all 42748
imp 42749 89
imp 42750 89
all 42751
imp 42752 89
imp 4230 42753
all 42754
imp 42755 89
imp 42734 42756
imp 42757 89
imp 42758 89
imp 42727 42759
imp 42760 89
imp 42761 89
all 42762
imp 42763 89
spec 42585 127 5698
imp 1259 35743
imp 42766 89
imp 42767 89
imp 30584 42768
imp 42769 89
imp 42770 89
all 42771
imp 42772 89
imp 42773 89
all 42774
imp 42775 89
imp 673 42776
all 42777
imp 42778 89
imp 42610 42779
imp 42780 89
imp 42781 89
imp 30177 42782
imp 42783 89
spec 42762 17 5698
mp 30177 5698 5698
mp 42610 5698 5698
imp 4245 35769
imp 42788 89
imp 42789 89
imp 30799 42790
imp 42791 89
imp 42792 89
all 42793
imp 42794 89
imp 42795 89
all 42796
imp 42797 89
imp 5746 42798
spec 42799 1 5698
imp 27186 201
imp 3040 42801
spec 14553 653 14555
spec 42802 654 42803
mp 673 42804 5698
mp 29495 42805 29501
mp 20947 42800 42806
intro 42807
gen 42808
mp 42778 42787 42809
intro 42810
mp 42781 42786 42811
intro 42812
mp 42784 42785 42813
intro 42814
mp 42764 42765 42815
intro 42816
mp 42587 5698 42817
mp 35262 5698 5698
= 4210 29576
imp 42820 89
all 42821
imp 42822 89
+ 29581 653
= 255 42824
imp 42825 89
all 42826
imp 42827 89
imp 42828 89
imp 42823 42829
imp 42830 89
imp 29601 20238
imp 42831 42832
* 6624 255
s 42834
= 184 42835
imp 42836 89
all 42837
imp 42838 89
* 1 42835
+ 42840 17
= 653 42841
imp 42842 89
all 42843
imp 42844 89
imp 42845 89
imp 42839 42846
imp 42847 89
= 7 42835
imp 42849 89
all 42850
imp 42851 89
+ 42840 5
= 653 42853
imp 42854 89
all 42855
imp 42856 89
imp 42857 89
imp 42852 42858
imp 42859 89
imp 42860 119
imp 42848 42861
all 42862
spec 30588 256 30609
spec 42863 142 42864
spec 42833 59 42865
mp 29560 42866 5698
mp 42622 42867 5698
mp 21509 42819 42868
intro 42869
mp 42589 42818 42870
intro 42871
mp 42592 42720 42872
intro 42873
mp 42718 42719 42874
intro 42875
intro 42876
mp 42622 5698 5698
intro 42878
intro 42879
mp 42624 5698 42880
intro 42881
dne 42882
mp 42622 42877 42883
intro 42884
intro 42819
intro 42886
mp 42624 5698 42887
intro 42888
dne 42889
mp 35262 42885 42890
intro 42891
mp 42625 5698 5698
intro 42893
intro 42894
mp 42627 5698 42895
intro 42896
dne 42897
mp 42625 42892 42898
intro 42899
intro 42787
intro 42901
mp 42627 5698 42902
intro 42903
dne 42904
mp 42610 42900 42905
intro 42906
mp 42628 42907 5698
mp 42685 5698 42908
intro 42909
gen 42910
mp 42630 5698 42911
intro 42912
dne 42913
mp 42660 5698 42914
intro 42915
gen 42916
mp 42633 42635 42917
intro 42918
dne 42919
intro 42920
mp 1232 5698 5698
intro 42922
intro 42923
mp 1234 5698 42924
intro 42925
dne 42926
mp 1232 42921 42927
intro 42928
mp 1234 5698 29700
intro 42930
dne 42931
mp 573 42929 42932
intro 42933
mp 1235 5698 5698
intro 42935
intro 42936
mp 1237 5698 42937
intro 42938
dne 42939
mp 1235 42934 42940
intro 42941
mp 1237 5698 29724
intro 42943
dne 42944
mp 387 42942 42945
intro 42946
mp 1238 42947 5698
mp 42598 5698 42948
intro 42949
gen 42950
mp 1240 5698 42951
intro 42952
dne 42953
mp 42573 5698 42954
intro 42955
gen 42956
mp 1243 5698 42957
intro 42958
dne 42959
intro 42960
gen 42961
gen 42962
gen 42963
gen 42964
mp 1315 42560 42965
intro 42966
mp 1183 5698 5698
intro 42968
intro 42969
mp 1188 5698 42970
intro 42971
dne 42972
mp 1181 42973 5698
intro 42974
= 59 15388
spec 1179 0 5698
= 64 15388
imp 1140 20102
* 371 0
+ 42980 1
= 42981 51
imp 42982 89
imp 1149 42983
imp 42984 89
imp 42985 89
all 42986
imp 42987 89
imp 1145 42988
imp 42989 89
imp 42979 42990
imp 42991 89
= 3715 51
imp 42993 89
imp 1149 42994
imp 42995 89
imp 42996 89
all 42997
imp 42998 89
imp 1145 42999
imp 43000 89
imp 3713 43001
imp 43002 89
= 1165 51
imp 43004 89
imp 1149 43005
imp 43006 89
imp 43007 89
all 43008
imp 43009 89
imp 1145 43010
imp 43011 89
imp 1163 43012
imp 43013 89
imp 43014 1072
imp 43003 43015
imp 43014 119
imp 1162 43017
all 43018
= 1095 51
imp 43020 89
imp 1093 43021
imp 43022 89
imp 43023 89
all 43024
imp 43025 89
imp 1089 43026
imp 43027 89
imp 1085 43028
imp 43029 89
= 1108 51
imp 43031 89
imp 1093 43032
imp 43033 89
imp 43034 89
all 43035
imp 43036 89
imp 1089 43037
imp 43038 89
imp 1107 43039
imp 43040 89
imp 43041 119
imp 43030 43042
all 43043
all 43044
spec 1124 51 5698
spec 43045 371 43046
spec 43019 5 43047
spec 43016 0 43048
mp 1162 43049 5698
+ 42980 51
= 43051 51
imp 43052 89
imp 4168 43053
imp 43054 89
imp 42985 42992
imp 43007 1162
all 43057
= 1130 51
imp 43059 89
imp 1129 43060
imp 43061 89
imp 43062 43030
all 43063
all 43064
spec 1138 51 5698
spec 43065 371 43066
spec 43058 0 43067
spec 43056 51 43068
= 43051 1
= 43051 13490
= 42980 1
* 6359 0
mul0 6359
law 43074
= 42980 6364
refl 42980
law 43077
subst 43076 371 6359 6409 43078
subst 43072 43073 0 43075 43079
refl 43051
law 43081
subst 43071 42980 0 43080 43082
subst 43070 31046 51 31047 43083
mp 43052 18741 43084
intro 43085
mp 43055 43069 43086
mp 42992 43050 43087
subst 913 5 0 43088 6309
= 3526 1
= 1 15388
refl 15388
law 43092
subst 43091 15388 0 15390 43093
subst 43090 0 15388 43094 20793
subst 42978 0 5 43089 43095
mp 42976 42977 43096
intro 43097
mp 1181 42975 43098
intro 43099
mp 1189 5698 5698
intro 43101
intro 43102
mp 1191 5698 43103
intro 43104
dne 43105
mp 1189 43100 43106
intro 43107
mp 1176 5698 5698
intro 43109
intro 43110
mp 1191 5698 43111
intro 43112
dne 43113
mp 1176 43108 43114
intro 43115
mp 1192 5698 5698
intro 43117
intro 43118
mp 1194 5698 43119
intro 43120
dne 43121
mp 1192 43116 43122
intro 43123
mp 1162 5698 5698
intro 43125
intro 43126
mp 1194 5698 43127
intro 43128
dne 43129
mp 1162 43124 43130
intro 43131
mp 1195 43132 5698
mp 1182 5698 43133
intro 43134
gen 43135
mp 1197 5698 43136
intro 43137
dne 43138
mp 510 5698 43139
intro 43140
gen 43141
mp 1200 5698 43142
intro 43143
dne 43144
intro 43145
gen 43146
gen 43147
mp 1204 42967 43148
intro 43149
mp 1085 5698 33737
spec 1100 1 5698
mp 1134 43152 5698
intro 43153
intro 43154
mp 1103 43151 43155
intro 43156
intro 43157
gen 43158
gen 43159
gen 43160
gen 43161
mp 1139 43150 43162
intro 43163
mp 1089 32464 20408
mp 32281 5698 5698
intro 43166
intro 43167
mp 32283 5698 43168
intro 43169
dne 43170
mp 1515 43171 20365
imp 20190 202
= 14824 653
imp 43174 89
imp 1756 43175
imp 43176 89
= 142 127
imp 43178 1073
imp 43179 89
imp 43177 43180
imp 32486 43181
spec 32503 17 32517
spec 43182 1 43183
mp 32481 43184 5698
mp 32277 43185 5698
mp 43173 43186 20310
intro 43187
dne 43188
intro 43189
mp 32274 5698 5698
intro 43191
intro 43192
mp 32276 5698 43193
intro 43194
dne 43195
mp 32274 43190 43196
intro 43197
mp 32276 5698 20658
intro 43199
dne 43200
mp 994 43198 43201
intro 43202
mp 32277 43203 5698
mp 20190 5698 43204
intro 43205
gen 43206
mp 32279 43172 43207
intro 43208
dne 43209
intro 43210
mp 1096 43211 32550
intro 43212
mp 1093 43213 32558
intro 43214
mp 1099 43215 5698
mp 37 5698 43216
intro 43217
gen 43218
mp 1101 43165 43219
intro 43220
dne 43221
mp 119 5698 43222
intro 43223
mp 1107 5698 5698
intro 43225
intro 43226
mp 1118 5698 43227
intro 43228
dne 43229
mp 1084 43230 5698
subst 839 1 0 43231 6333
mp 1085 5698 5698
intro 43233
intro 43234
mp 1105 5698 43235
intro 43236
dne 43237
mp 1084 43238 5698
subst 1072 0 1 43232 43239
mp 119 5698 43240
intro 43241
mp 2323 43224 43242
intro 43243
dne 43244
intro 43245
intro 43246
gen 43247
gen 43248
gen 43249
gen 43250
mp 1125 43164 43251
intro 43252
= 255 208
imp 43254 89
all 43255
spec 1054 142 5698
spec 19775 142 19776
mp 19769 43258 19786
intro 20315
intro 43260
mp 1064 5698 43261
intro 43262
dne 43263
mp 1059 43259 43264
mp 3549 43257 43265
= 142 17
imp 1071 89
imp 43267 43268
imp 43269 89
= 254 6
imp 43271 89
all 43272
imp 43273 89
* 208 142
+ 43275 127
= 43276 653
imp 43277 89
imp 43274 43278
imp 43279 89
* 208 17
+ 43281 5
= 43282 653
imp 43283 89
imp 188 43284
imp 43285 89
imp 36584 20238
imp 36448 43287
spec 229 142 5698
spec 43288 17 43289
+ 39486 17
= 43291 405
+ 58 142
= 43293 405
imp 43294 1519
imp 43292 43295
imp 13779 43296
= 254 276
imp 43298 89
all 43299
imp 43300 89
+ 40596 127
= 43302 412
+ 35007 255
= 43304 412
imp 43305 219
imp 43303 43306
imp 43301 43307
all 43308
= 3339 253
imp 43310 89
all 43311
imp 43312 89
+ 4403 142
= 43314 477
= 282 477
imp 43316 219
imp 43315 43317
imp 43313 43318
all 43319
all 43320
= 262 487
= 265 487
imp 43323 219
imp 43322 43324
imp 260 43325
all 43326
all 43327
all 43328
= 262 593
= 265 593
imp 43331 219
imp 43330 43332
imp 260 43333
all 43334
all 43335
all 43336
all 43337
spec 274 653 5698
spec 43338 1 43339
spec 43329 5 43340
spec 43321 127 43341
spec 43309 17 43342
spec 43297 142 43343
mp 188 43344 5698
mp 43283 43345 5698
mp 43277 43346 5698
mp 14004 43290 43347
= 3339 183
imp 43349 89
all 43350
imp 43351 89
+ 37436 142
= 43353 405
+ 58 17
= 43355 405
imp 43356 36584
imp 43354 43357
imp 43352 43358
= 4210 276
imp 43360 89
all 43361
imp 43362 89
+ 40596 255
= 43364 412
+ 35007 127
= 43366 412
imp 43367 219
imp 43365 43368
imp 43363 43369
all 43370
= 8437 253
imp 43372 89
all 43373
imp 43374 89
+ 4403 653
= 43376 477
imp 43377 43317
imp 43375 43378
all 43379
all 43380
spec 43329 127 43340
spec 43381 5 43382
spec 43371 142 43383
spec 43359 17 43384
mp 43274 43385 5698
mp 43277 43386 5698
mp 43283 43387 5698
mp 37540 43348 43388
mp 43267 5698 43389
+ 43275 5
= 43276 43391
= 14913 42
imp 43393 43267
= 18236 13
imp 43395 32498
all 43396
spec 46 127 5698
spec 43397 5 43398
spec 43394 43275 43399
= 43353 1
= 43291 43355
subst 3810 142 17 43389 37417
refl 43282
law 43404
subst 43402 17 142 43403 43405
= 1 43291
subst 43407 43282 653 5698 43405
subst 27407 43282 43391 43406 43408
subst 43401 653 43391 43409 5698
mp 43392 43400 43410
mp 1071 43390 43411
intro 43412
intro 43413
mp 43283 5698 5698
intro 43415
intro 43416
mp 43285 5698 43417
intro 43418
dne 43419
mp 43283 43414 43420
intro 43421
mp 188 5698 5698
intro 43423
intro 43424
mp 43285 5698 43425
intro 43426
dne 43427
mp 188 43422 43428
intro 43429
+ 2677 17
= 43431 405
imp 43432 89
imp 13560 43433
imp 43434 89
subst 43435 255 208 5698 5698
mp 43286 43430 43436
intro 43437
mp 43277 5698 5698
intro 43439
intro 43440
mp 43279 5698 43441
intro 43442
dne 43443
mp 43277 43438 43444
intro 43445
mp 43274 5698 5698
intro 43447
intro 43448
mp 43279 5698 43449
intro 43450
dne 43451
mp 43274 43446 43452
intro 43453
+ 9658 142
= 43455 405
imp 43456 89
imp 13596 43457
imp 43458 89
subst 43459 255 208 5698 5698
mp 43280 43454 43460
mp 43270 5698 43461
intro 43462
gen 43463
mp 43256 43266 43464
intro 43465
dne 43466
intro 43467
intro 43468
gen 43469
gen 43470
gen 43471
gen 43472
gen 43473
gen 43474
mp 1083 43253 43475
intro 43476
spec 213 1 5698
mp 207 43478 33702
intro 43479
gen 43480
mp 1055 43477 43481
intro 43482
imp 577 1033
all 43484
imp 43485 89
imp 573 43486
imp 43487 89
imp 43488 89
imp 387 43489
imp 43490 89
imp 43491 89
all 43492
imp 43493 89
imp 43494 89
all 43495
imp 43496 89
imp 43497 466
imp 12746 43498
all 43499
imp 1050 43500
all 43501
imp 486 1017
imp 43503 89
imp 43504 89
all 43505
imp 43506 89
imp 43507 440
imp 43508 89
imp 43509 89
imp 351 43510
imp 43511 89
imp 43512 89
all 43513
imp 43514 89
imp 43515 89
all 43516
imp 43517 89
imp 404 43518
all 43519
imp 43520 89
imp 400 43521
imp 43522 89
imp 43523 89
imp 387 43524
imp 43525 89
imp 43526 89
all 43527
imp 43528 89
imp 43529 89
all 43530
imp 43531 89
imp 43532 466
imp 12754 43533
all 43534
ind 1050
imp 404 1033
all 43537
imp 43538 89
imp 400 43539
imp 43540 89
imp 43541 89
imp 387 43542
imp 43543 89
imp 43544 89
all 43545
imp 43546 89
imp 43547 89
all 43548
imp 43549 89
imp 43550 466
= 593 479
imp 43552 89
all 43553
imp 43554 89
imp 43555 89
imp 476 43556
imp 43557 89
imp 43558 1017
imp 43559 89
imp 43560 89
all 43561
imp 43562 89
imp 43563 440
imp 43564 89
imp 43565 89
imp 351 43566
imp 43567 89
imp 43568 89
all 43569
imp 43570 89
imp 43571 89
all 43572
imp 43573 89
imp 404 43574
all 43575
imp 43576 89
imp 400 43577
imp 43578 89
imp 43579 89
imp 387 43580
imp 43581 89
imp 43582 89
all 43583
imp 43584 89
imp 43585 89
all 43586
imp 43587 89
imp 43588 466
all 43589
all 43533
all 43591
spec 556 51 5698
spec 43592 17 43593
spec 43590 5 43594
spec 43551 1 43595
mp 43532 43596 5698
intro 43597
intro 43598
gen 43599
mp 43535 43536 43600
imp 688 1017
imp 43602 89
imp 43603 89
all 43604
imp 43605 89
imp 43606 440
imp 43607 89
imp 43608 89
imp 351 43609
imp 43610 89
imp 43611 89
all 43612
imp 43613 89
imp 43614 89
all 43615
imp 43616 89
imp 673 43617
all 43618
imp 43619 89
imp 669 43620
imp 43621 89
imp 43622 89
imp 387 43623
imp 43624 89
imp 43625 89
all 43626
imp 43627 89
imp 43628 89
all 43629
imp 43630 89
imp 762 1017
imp 43632 89
imp 43633 89
all 43634
imp 43635 89
imp 43636 797
imp 43637 89
imp 43638 89
imp 43631 43639
imp 43640 89
imp 43641 89
all 43642
imp 43643 89
imp 43644 89
all 43645
imp 1771 1017
imp 43647 89
imp 43648 89
all 43649
imp 43650 89
imp 43651 440
imp 43652 89
imp 43653 89
imp 351 43654
imp 43655 89
imp 43656 89
all 43657
imp 43658 89
imp 43659 89
all 43660
imp 43661 89
imp 1885 43662
all 43663
imp 43664 89
imp 12888 43665
imp 43666 89
imp 43667 89
imp 387 43668
imp 43669 89
imp 43670 89
all 43671
imp 43672 89
imp 43673 89
all 43674
imp 43675 89
imp 4566 6018
imp 43677 89
imp 43678 89
imp 387 43679
imp 43680 89
imp 43681 89
all 43682
imp 43683 89
imp 43684 89
all 43685
imp 43686 89
imp 35262 1017
imp 43688 89
imp 43689 89
all 43690
imp 43691 89
imp 43692 797
imp 43693 89
imp 43694 89
imp 43687 43695
imp 43696 89
imp 43697 89
all 43698
imp 43699 89
imp 43700 89
all 43701
imp 43702 89
imp 43676 43703
imp 577 43617
all 43705
imp 43706 89
imp 573 43707
imp 43708 89
imp 43709 89
imp 387 43710
imp 43711 89
imp 43712 89
all 43713
imp 43714 89
imp 43715 89
all 43716
imp 43717 89
imp 673 6093
all 43719
imp 43720 89
imp 669 43721
imp 43722 89
imp 43723 89
imp 387 43724
imp 43725 89
imp 43726 89
all 43727
imp 43728 89
imp 43729 89
all 43730
imp 43731 89
= 7 40432
imp 43733 89
all 43734
imp 43735 89
* 1 40432
+ 43737 5
= 477 43738
imp 43739 89
all 43740
imp 43741 89
imp 43742 89
imp 43736 43743
imp 43744 89
imp 43745 1017
imp 43746 89
imp 43747 89
all 43748
imp 43749 89
imp 43750 797
imp 43751 89
imp 43752 89
imp 43732 43753
imp 43754 89
imp 43755 89
all 43756
imp 43757 89
imp 43758 89
all 43759
imp 43760 89
imp 43718 43761
all 43762
= 600 585
imp 43764 89
all 43765
imp 43766 89
imp 43767 89
imp 583 43768
imp 43769 89
imp 43770 1017
imp 43771 89
imp 43772 89
all 43773
imp 43774 89
imp 43775 440
imp 43776 89
imp 43777 89
imp 351 43778
imp 43779 89
imp 43780 89
all 43781
imp 43782 89
imp 43783 89
all 43784
imp 43785 89
imp 577 43786
all 43787
imp 43788 89
imp 573 43789
imp 43790 89
imp 43791 89
imp 387 43792
imp 43793 89
imp 43794 89
all 43795
imp 43796 89
imp 43797 89
all 43798
imp 43799 89
= 695 681
imp 43801 89
all 43802
imp 43803 89
imp 43804 89
imp 679 43805
imp 43806 89
imp 43807 1017
imp 43808 89
imp 43809 89
all 43810
imp 43811 89
imp 43812 440
imp 43813 89
imp 43814 89
imp 351 43815
imp 43816 89
imp 43817 89
all 43818
imp 43819 89
imp 43820 89
all 43821
imp 43822 89
imp 673 43823
all 43824
imp 43825 89
imp 669 43826
imp 43827 89
imp 43828 89
imp 387 43829
imp 43830 89
imp 43831 89
all 43832
imp 43833 89
imp 43834 89
all 43835
imp 43836 89
= 487 755
imp 43838 89
all 43839
imp 43840 89
imp 43841 89
imp 753 43842
imp 43843 89
imp 43844 1017
imp 43845 89
imp 43846 89
all 43847
imp 43848 89
imp 43849 797
imp 43850 89
imp 43851 89
imp 43837 43852
imp 43853 89
imp 43854 89
all 43855
imp 43856 89
imp 43857 89
all 43858
imp 43859 89
imp 43800 43860
all 43861
all 43862
imp 43646 89
imp 43497 43864
all 43865
all 43866
all 43867
spec 813 51 5698
spec 43868 127 43869
spec 43863 17 43870
spec 43763 5 43871
spec 43704 1 43872
mp 43497 43873 5698
= 9688 51
spec 6109 17 5698
imp 5723 4206
all 43877
all 43878
imp 280 6062
all 43880
all 43881
imp 858 6062
all 43883
all 43884
imp 43882 43885
= 593 822
imp 43887 89
all 43888
imp 43889 89
imp 43890 89
imp 820 43891
imp 43892 89
imp 43893 850
imp 280 43894
all 43895
all 43896
imp 858 43894
all 43898
all 43899
imp 43897 43900
all 43901
spec 864 653 5698
spec 43902 255 43903
spec 43886 142 43904
mp 43879 43905 5698
mp 4209 43876 43906
mp 6029 43907 5698
subst 2099 17 51 43908 6205
spec 952 1 5698
spec 951 5 43910
mp 845 43911 5698
mp 1016 43912 5698
subst 913 5 51 43913 6309
subst 28833 51 5 43914 6424
subst 43875 51 17 43909 43915
subst 20218 69 51 43916 5698
intro 43917
mp 847 43918 12640
intro 43919
mp 845 43920 12648
intro 43921
imp 35262 850
imp 29649 43923
spec 43878 142 5698
spec 43924 1 43925
mp 13225 43926 29683
mp 762 43927 5698
mp 850 43922 43928
intro 43929
mp 1016 5698 5698
intro 43931
intro 43932
mp 43632 5698 43933
intro 43934
dne 43935
mp 1016 43930 43936
intro 43937
mp 762 5698 5698
intro 43939
intro 43940
mp 43632 5698 43941
intro 43942
dne 43943
mp 762 43938 43944
intro 43945
mp 43633 43946 5698
mp 3877 5698 43947
intro 43948
gen 43949
mp 43635 5698 43950
intro 43951
dne 43952
intro 43953
mp 43637 5698 13237
intro 43955
dne 43956
mp 796 43954 43957
intro 43958
mp 43636 5698 5698
intro 43960
intro 43961
mp 43637 5698 43962
intro 43963
dne 43964
mp 43636 43959 43965
intro 43966
mp 43638 5698 5698
intro 43968
intro 43969
mp 43640 5698 43970
intro 43971
dne 43972
mp 43638 43967 43973
intro 43974
mp 43631 5698 5698
intro 43976
intro 43977
mp 43640 5698 43978
intro 43979
dne 43980
mp 43631 43975 43981
intro 43982
mp 43641 43983 5698
mp 1182 5698 43984
intro 43985
gen 43986
mp 43643 5698 43987
intro 43988
dne 43989
mp 510 5698 43990
intro 43991
gen 43992
mp 43646 43874 43993
intro 43994
dne 43995
intro 43996
intro 43997
gen 43998
intro 43999
gen 44000
mp 43502 43601 44001
gen 44002
gen 44003
mp 1053 43483 44004
intro 44005
mp 946 5698 5698
intro 44007
intro 44008
mp 948 5698 44009
intro 44010
dne 44011
mp 925 44012 5698
mp 940 5698 5698
intro 44014
intro 44015
mp 944 44013 44016
intro 44017
dne 44018
mp 939 44019 5698
intro 44020
+ 3987 163
= 44022 996
imp 44023 89
all 44024
imp 44025 89
imp 44026 89
all 44027
imp 44028 89
spec 937 51 5698
+ 3987 20158
= 44031 12805
imp 44032 89
all 44033
imp 44034 89
spec 44027 0 5698
+ 3987 20154
+ 51 20154
= 44037 44038
spec 44033 0 5698
= 44031 1
+ 51 20158
= 1 44042
= 44042 1
= 44042 866
refl 44038
law 44046
subst 44045 20154 0 20163 44047
subst 44044 6354 51 6356 44048
subst 44043 44038 51 44049 44047
+ 1 20158
= 44031 44051
refl 44037
law 44053
subst 44052 3987 51 6424 44054
subst 44041 44038 6354 44048 44055
subst 44041 6354 51 6356 44056
subst 44041 51 44038 44050 44057
mp 44039 44040 44058
intro 44059
mp 44035 44036 44060
intro 44061
mp 44029 44030 44062
intro 44063
mp 939 44021 44064
intro 44065
spec 903 5 5698
mp 919 44067 5698
mp 925 44066 44068
intro 44069
intro 44070
gen 44071
gen 44072
mp 953 44006 44073
intro 44074
spec 900 1 5698
mp 899 44076 5698
mp 466 28483 44077
intro 44078
intro 44079
gen 44080
mp 904 44075 44081
intro 44082
spec 894 1 5698
spec 893 51 44084
mp 899 44085 5698
mp 97 44086 31288
intro 44087
gen 44088
mp 901 44083 44089
intro 44090
imp 207 136
imp 2165 44092
spec 884 5 5698
spec 44093 1 44094
mp 881 44095 5698
mp 207 44096 5698
mp 123 27935 44097
mp 4104 14353 5698
mp 219 44098 44099
mp 119 5698 44100
intro 44101
subst 119 0 5 14337 5698
intro 44103
= 48 17
imp 44105 89
all 44106
imp 44107 89
spec 890 5 5698
subst 912 1 0 5698 5698
mp 44108 44109 44110
mp 492 44104 44111
subst 839 1 5 44112 6333
mp 119 5698 44113
intro 44114
mp 207 44102 44115
intro 44116
dne 44117
mp 119 5698 44118
intro 44119
subst 1072 0 1 28248 5698
intro 44121
mp 206 44122 14407
mp 119 5698 44123
intro 44124
mp 4104 44120 44125
intro 44126
dne 44127
intro 44128
intro 44129
gen 44130
gen 44131
mp 895 44091 44132
intro 44133
= 1 3526
refl 48
law 44136
subst 44135 48 5 5698 44137
subst 1072 48 0 20793 44138
mp 492 5698 44139
intro 44140
gen 44141
mp 888 5698 44142
intro 44143
dne 44144
intro 44145
gen 44146
mp 891 44134 44147
intro 44148
= 1108 17
imp 44150 89
all 44151
imp 44152 89
= 128 163
imp 44154 89
all 44155
imp 44156 89
= 143 161
imp 44158 89
all 44159
imp 44160 89
= 162 5
imp 44162 89
all 44163
imp 44164 89
imp 44165 1680
imp 44161 44166
spec 36689 70 36690
spec 44167 5 44168
= 143 926
imp 44170 89
all 44171
imp 44172 89
imp 870 44173
spec 876 17 5698
spec 44174 1 44175
mp 870 44176 20890
mp 44157 44169 44177
imp 32824 44165
spec 125 70 5698
spec 44179 5 44180
mp 878 44181 5698
mp 44153 44178 44182
intro 44183
= 163 498
subst 44185 1 0 5698 31260
subst 32824 20158 0 25180 44186
subst 1072 70 0 44187 32837
mp 492 5698 44188
intro 44189
mp 207 44184 44190
mp 132 5698 44191
intro 44192
gen 44193
mp 880 5698 44194
intro 44195
dne 44196
intro 44197
intro 44198
gen 44199
gen 44200
mp 885 44149 44201
intro 44202
+ 6311 1
= 44204 69
imp 44205 89
all 44206
imp 44207 89
= 25 6311
imp 44209 89
all 44210
imp 44211 89
= 128 38793
imp 44213 89
all 44214
imp 44215 89
+ 38793 1
= 44217 5
imp 44218 89
all 44219
imp 44220 89
imp 44221 136
imp 44216 44222
spec 28082 15236 28083
spec 44223 59 44224
= 5 15236
imp 1072 136
spec 125 5 5698
spec 44227 15236 44228
= 1 6311
refl 15236
law 44231
subst 44230 15236 5 13893 44232
mp 44226 44229 44233
mp 44212 44225 44234
= 44217 163
imp 44236 89
all 44237
imp 44238 89
imp 870 44239
imp 14088 44240
= 162 926
imp 44242 89
all 44243
imp 44244 89
imp 123 44245
imp 14092 44246
all 44247
spec 14014 5 14015
spec 44248 51 44249
spec 44241 1 44250
mp 13978 44251 14026
mp 870 44252 5698
mp 44208 44235 44253
intro 44254
gen 44255
gen 44256
mp 877 44203 44257
intro 44258
= 388 253
imp 44260 89
all 44261
imp 44262 89
imp 29454 850
imp 44263 44264
imp 36897 21023
all 44266
spec 44267 5 5698
spec 44265 1 44268
spec 27960 183 27961
mp 858 44270 5698
spec 117 17 5698
mp 28073 44271 44272
mp 280 44269 44273
mp 829 44274 5698
intro 44275
intro 44276
gen 44277
gen 44278
intro 44279
gen 44280
gen 44281
gen 44282
mp 865 44259 44283
intro 44284
imp 35267 42562
imp 44286 89
imp 44287 89
imp 35367 44288
imp 44289 89
imp 44290 89
all 44291
imp 44292 89
imp 44293 89
all 44294
imp 44295 89
imp 4509 21929
all 44297
imp 44298 89
imp 21458 44299
imp 44300 89
imp 44301 89
imp 387 44302
imp 44303 89
imp 44304 89
all 44305
imp 44306 89
imp 44307 89
all 44308
imp 44309 89
imp 21503 522
imp 44311 89
imp 44312 89
all 44313
imp 44314 89
imp 44315 21510
imp 44316 89
imp 44317 89
imp 44310 44318
imp 44319 89
imp 44320 89
all 44321
imp 44322 89
imp 44323 89
all 44324
imp 44325 89
imp 44315 42623
imp 44327 89
imp 44328 89
imp 42610 44329
imp 44330 89
imp 44331 89
all 44332
imp 44333 89
imp 44334 89
all 44335
spec 639 127 5698
mp 13221 44337 13230
imp 6582 5953
all 44339
imp 44340 89
imp 6578 44341
imp 44342 89
imp 44343 89
imp 387 44344
imp 44345 89
imp 44346 89
all 44347
imp 44348 89
imp 44349 89
all 44350
imp 44351 89
imp 21607 622
imp 44353 89
imp 44354 89
all 44355
imp 44356 89
imp 44357 6613
imp 44358 89
imp 44359 89
imp 44352 44360
imp 44361 89
imp 44362 89
all 44363
imp 44364 89
imp 44365 89
all 44366
imp 44367 89
imp 21891 22295
imp 44369 89
imp 44370 89
imp 21871 44371
imp 44372 89
imp 44373 89
all 44374
imp 44375 89
imp 44376 89
all 44377
imp 44378 89
imp 42697 44341
imp 44380 89
imp 44381 89
imp 387 44382
imp 44383 89
imp 44384 89
all 44385
imp 44386 89
imp 44387 89
all 44388
imp 44389 89
imp 44357 42710
imp 44391 89
imp 44392 89
imp 44390 44393
imp 44394 89
imp 44395 89
all 44396
imp 44397 89
spec 44377 5 5698
spec 44396 1 5698
imp 4302 42742
imp 44401 89
imp 44402 89
imp 30595 44403
imp 44404 89
imp 44405 89
all 44406
imp 44407 89
imp 44408 89
all 44409
imp 44410 89
imp 4230 44411
all 44412
imp 44413 89
imp 42734 44414
imp 44415 89
imp 44416 89
imp 42727 44417
imp 44418 89
imp 44419 89
all 44420
imp 44421 89
spec 44308 127 5698
imp 722 35743
imp 44424 89
imp 44425 89
imp 30584 44426
imp 44427 89
imp 44428 89
all 44429
imp 44430 89
imp 44431 89
all 44432
imp 44433 89
imp 673 44434
all 44435
imp 44436 89
imp 42610 44437
imp 44438 89
imp 44439 89
imp 30177 44440
imp 44441 89
spec 44420 17 5698
imp 4302 35769
imp 44444 89
imp 44445 89
imp 30799 44446
imp 44447 89
imp 44448 89
all 44449
imp 44450 89
imp 44451 89
all 44452
imp 44453 89
imp 5746 44454
spec 44455 1 5698
mp 20947 44456 42806
intro 44457
gen 44458
mp 44436 42787 44459
intro 44460
mp 44439 42786 44461
intro 44462
mp 44442 44443 44463
intro 44464
mp 44422 44423 44465
intro 44466
mp 44310 5698 44467
mp 44315 5698 5698
mp 21509 44469 42868
intro 44470
mp 44317 44468 44471
intro 44472
mp 44320 44400 44473
intro 44474
mp 44398 44399 44475
intro 44476
intro 44477
mp 44327 5698 42880
intro 44479
dne 44480
mp 42622 44478 44481
intro 44482
intro 44469
intro 44484
mp 44327 5698 44485
intro 44486
dne 44487
mp 44315 44483 44488
intro 44489
mp 44328 5698 5698
intro 44491
intro 44492
mp 44330 5698 44493
intro 44494
dne 44495
mp 44328 44490 44496
intro 44497
mp 44330 5698 42902
intro 44499
dne 44500
mp 42610 44498 44501
intro 44502
mp 44331 44503 5698
mp 44379 5698 44504
intro 44505
gen 44506
mp 44333 5698 44507
intro 44508
dne 44509
mp 44368 5698 44510
intro 44511
gen 44512
mp 44336 44338 44513
intro 44514
dne 44515
intro 44516
mp 640 5698 5698
intro 44518
intro 44519
mp 642 5698 44520
intro 44521
dne 44522
mp 640 44517 44523
intro 44524
mp 642 5698 29700
intro 44526
dne 44527
mp 573 44525 44528
intro 44529
mp 643 5698 5698
intro 44531
intro 44532
mp 645 5698 44533
intro 44534
dne 44535
mp 643 44530 44536
intro 44537
mp 645 5698 29724
intro 44539
dne 44540
mp 387 44538 44541
intro 44542
mp 646 44543 5698
mp 44326 5698 44544
intro 44545
gen 44546
mp 648 5698 44547
intro 44548
dne 44549
mp 44296 5698 44550
intro 44551
gen 44552
mp 651 5698 44553
intro 44554
dne 44555
intro 44556
gen 44557
gen 44558
gen 44559
gen 44560
gen 44561
mp 814 44285 44562
intro 44563
mp 540 5698 5698
intro 44565
intro 44566
mp 542 5698 44567
intro 44568
dne 44569
mp 540 29829 44570
intro 44571
mp 542 5698 29832
intro 44573
dne 44574
mp 400 44572 44575
intro 44576
mp 543 5698 5698
intro 44578
intro 44579
mp 545 5698 44580
intro 44581
dne 44582
mp 543 44577 44583
intro 44584
mp 545 5698 29724
intro 44586
dne 44587
mp 387 44585 44588
intro 44589
mp 546 44590 5698
mp 1182 5698 44591
intro 44592
gen 44593
mp 548 5698 44594
intro 44595
dne 44596
mp 510 5698 44597
intro 44598
gen 44599
mp 551 5698 44600
intro 44601
dne 44602
intro 44603
gen 44604
gen 44605
gen 44606
gen 44607
mp 557 44564 44608
intro 44609
mp 453 5698 5698
intro 44611
intro 44612
mp 455 5698 44613
intro 44614
dne 44615
mp 453 29829 44616
intro 44617
mp 455 5698 29832
intro 44619
dne 44620
mp 400 44618 44621
intro 44622
mp 456 5698 5698
intro 44624
intro 44625
mp 458 5698 44626
intro 44627
dne 44628
mp 456 44623 44629
intro 44630
mp 458 5698 29724
intro 44632
dne 44633
mp 387 44631 44634
intro 44635
mp 459 44636 5698
mp 1182 5698 44637
intro 44638
gen 44639
mp 461 5698 44640
intro 44641
dne 44642
mp 510 5698 44643
intro 44644
gen 44645
mp 464 5698 44646
intro 44647
dne 44648
intro 44649
gen 44650
gen 44651
gen 44652
mp 470 44610 44653
intro 44654
+ 1595 17
= 44656 255
imp 44657 89
all 44658
imp 44659 89
imp 44660 89
imp 342 44661
imp 44662 89
+ 37636 127
= 44664 653
imp 44665 89
all 44666
imp 44667 89
imp 44668 89
imp 35893 44669
imp 44670 89
+ 37636 5
= 44672 653
imp 44673 89
all 44674
imp 44675 89
imp 44676 89
imp 1290 44677
imp 44678 89
imp 44679 1072
imp 44671 44680
+ 37648 17
= 44682 405
imp 44683 89
all 44684
imp 44685 89
imp 44686 89
imp 35834 44687
imp 44688 89
+ 37648 5
= 44690 405
imp 44691 89
all 44692
imp 44693 89
imp 44694 89
imp 753 44695
imp 44696 89
imp 44697 119
imp 44689 44698
all 44699
= 282 412
imp 44701 89
all 44702
imp 44703 89
imp 44704 89
imp 280 44705
imp 44706 89
= 294 412
imp 44708 89
all 44709
imp 44710 89
imp 44711 89
imp 293 44712
imp 44713 89
imp 44714 119
imp 44707 44715
all 44716
all 44717
spec 306 142 5698
spec 44718 308 44719
spec 44700 5 44720
spec 44681 1 44721
imp 1299 44679
+ 37670 5
= 44724 405
imp 44725 89
all 44726
imp 44727 89
imp 44728 89
imp 1638 44729
imp 44730 89
imp 1647 44731
all 44732
= 412 315
imp 44734 89
all 44735
imp 44736 89
imp 44737 89
imp 313 44738
imp 44739 89
= 324 412
imp 44741 89
all 44742
imp 44743 89
imp 44744 89
imp 313 44745
imp 44746 89
imp 44740 44747
all 44748
all 44749
spec 335 142 5698
spec 44750 127 44751
spec 44733 17 44752
spec 44723 5 44753
mp 351 44754 5698
mp 44663 44722 44755
spec 44723 1 44753
mp 363 44757 5698
mp 42156 44756 44758
intro 44759
intro 44760
gen 44761
gen 44762
gen 44763
gen 44764
gen 44765
mp 370 44655 44766
intro 44767
mp 321 5698 42199
intro 44769
dne 44770
mp 313 5698 44771
spec 44658 1 5698
= 42211 1
subst 44774 315 142 37418 42218
mp 325 44773 44775
intro 44776
mp 44660 5698 44777
intro 44778
gen 44779
mp 318 37409 44780
intro 44781
dne 44782
mp 328 44772 44783
intro 44784
intro 44785
gen 44786
gen 44787
gen 44788
gen 44789
mp 336 44768 44790
intro 44791
imp 266 89
all 44793
= 262 42346
= 14913 18556
imp 44796 43178
spec 43397 17 43398
spec 44797 261 44798
+ 13664 142
= 44800 1
= 653 1
+ 40514 127
+ 13664 127
= 44803 44804
= 388 256
imp 44806 89
all 44807
imp 44808 89
= 254 654
imp 44810 89
all 44811
imp 44812 89
+ 1738 127
= 44814 653
+ 40514 142
= 44816 653
imp 44817 219
imp 44815 44818
imp 44813 44819
= 3339 4211
imp 44821 89
all 44822
imp 44823 89
+ 655 142
= 44825 405
* 654 1
+ 44827 255
= 44828 405
imp 44829 219
imp 44826 44830
imp 44824 44831
all 44832
= 4210 4401
imp 44834 89
all 44835
imp 44836 89
+ 4212 255
= 44838 412
* 4211 1
+ 44840 17
= 44841 412
imp 44842 219
imp 44839 44843
imp 44837 44844
all 44845
all 44846
= 254 4698
imp 44848 89
all 44849
imp 44850 89
+ 4491 127
= 44852 477
* 4401 1
+ 44854 17
= 44855 477
imp 44856 219
imp 44853 44857
imp 44851 44858
all 44859
all 44860
all 44861
all 43329
spec 274 255 5698
spec 44863 142 44864
spec 44862 17 44865
spec 44847 127 44866
spec 44833 1 44867
spec 44820 5 44868
mp 44809 44869 5698
mp 266 44870 5698
mp 263 44871 5698
mp 123 27935 44872
= 3339 654
imp 44874 89
all 44875
imp 44876 89
= 44800 653
= 44803 653
imp 44879 1481
imp 44878 44880
imp 44877 44881
= 4210 4211
imp 44883 89
all 44884
imp 44885 89
+ 655 255
= 44887 405
+ 44827 142
= 44889 405
imp 44890 219
imp 44888 44891
imp 44886 44892
all 44893
= 8437 4401
imp 44895 89
all 44896
imp 44897 89
+ 4212 653
= 44899 412
imp 44900 44843
imp 44898 44901
all 44902
all 44903
spec 44862 127 44865
spec 44904 17 44905
spec 44894 5 44906
spec 44882 1 44907
mp 260 44908 5698
mp 263 44909 5698
mp 266 44910 5698
mp 219 44873 44911
subst 913 5 1 44912 6309
subst 839 1 5 44913 6333
refl 42346
law 44915
subst 44805 5 1 44914 44916
= 1 44814
refl 265
law 44919
subst 44918 265 255 5698 44920
subst 44802 265 42346 44917 44921
subst 44801 255 42346 44922 5698
mp 44795 44799 44923
mp 20190 5698 44924
intro 44925
gen 44926
mp 44794 5698 44927
intro 44928
dne 44929
mp 37 5698 44930
intro 44931
gen 44932
mp 285 5698 44933
intro 44934
dne 44935
intro 44936
mp 298 5698 5698
intro 44938
intro 44939
mp 300 5698 44940
intro 44941
dne 44942
mp 298 44937 44943
intro 44944
mp 300 5698 42423
intro 44946
dne 44947
mp 293 44945 44948
intro 44949
mp 301 44950 5698
intro 44951
mp 286 5698 5698
intro 44953
intro 44954
mp 288 5698 44955
intro 44956
dne 44957
mp 286 44952 44958
intro 44959
intro 35046
intro 44961
mp 288 5698 44962
intro 44963
dne 44964
mp 280 44960 44965
intro 44966
mp 289 44967 5698
intro 44968
intro 44969
gen 44970
gen 44971
gen 44972
gen 44973
mp 307 44792 44974
intro 44975
s 44800
+ 44977 1
= 44978 44800
imp 44979 89
all 44980
imp 44981 89
spec 196 262 5698
+ 44814 1
= 44984 44800
imp 44985 89
all 44986
imp 44987 89
= 44978 44814
imp 44989 89
all 44990
imp 44991 89
+ 29650 255
s 44993
+ 44994 1
+ 13677 142
= 44995 44996
imp 44997 89
all 44998
imp 44999 89
+ 44996 1
= 45001 5
imp 45002 89
all 45003
imp 45004 89
= 44995 5
imp 45006 89
all 45007
imp 45008 89
imp 45005 45009
imp 45000 45010
* 4211 142
+ 45012 653
s 45013
+ 45014 1
= 45015 17
imp 45016 89
all 45017
imp 45018 89
= 45015 5
imp 45020 89
all 45021
imp 45022 89
imp 123 45023
imp 45019 45024
all 45025
s 262
spec 140 45027 5698
spec 45026 265 45028
spec 45011 262 45029
+ 13664 256
+ 45031 1
= 45032 44814
imp 45033 89
all 45034
imp 45035 89
= 44978 45031
imp 45037 89
all 45038
imp 45039 89
+ 29650 654
= 44995 45041
imp 45042 89
all 45043
imp 45044 89
+ 45041 1
= 45046 5
imp 45047 89
all 45048
imp 45049 89
imp 45050 45009
imp 45045 45051
spec 45026 42382 45028
spec 45052 265 45053
+ 13664 253
+ 45055 1
= 45056 45031
imp 45057 89
all 45058
imp 45059 89
= 44978 45055
imp 45061 89
all 45062
imp 45063 89
+ 29650 256
= 44995 45065
imp 45066 89
all 45067
imp 45068 89
+ 45065 1
= 45070 5
imp 45071 89
all 45072
imp 45073 89
imp 45074 45009
imp 45069 45075
+ 261 276
spec 45026 45077 45028
spec 45076 42382 45078
= 45027 45077
= 44977 1
imp 45081 45009
spec 125 45027 5698
spec 45082 45077 45083
= 1 45055
addS 261 127
law 45086
refl 45077
law 45088
subst 45085 45077 45027 45087 45089
mp 45080 45084 45090
mp 45064 45079 45091
= 13665 13664
imp 45093 89
all 45094
imp 45095 89
+ 29650 1
= 45097 29650
imp 45098 89
all 45099
imp 45100 89
+ 29650 5
= 45070 45102
imp 45103 89
all 45104
imp 45105 89
imp 13596 45106
imp 45101 45107
+ 45012 1
= 45109 45012
imp 45110 89
all 45111
imp 45112 89
+ 45012 17
+ 45114 1
+ 45012 5
= 45115 45116
imp 45117 89
all 45118
imp 45119 89
imp 123 45120
imp 45113 45121
all 45122
+ 30613 1
= 45124 127
imp 45125 89
all 45126
imp 45127 89
+ 30613 17
+ 45129 1
= 45130 150
imp 45131 89
all 45132
imp 45133 89
imp 123 45134
imp 45128 45135
all 45136
all 45137
spec 159 261 5698
spec 45138 261 45139
spec 45123 276 45140
spec 45108 253 45141
spec 107 261 5698
mp 45096 45142 45143
mp 260 45144 5698
mp 45060 45092 45145
mp 45040 45054 45146
+ 1738 1
= 45148 44814
imp 45149 89
all 45150
imp 45151 89
= 45032 1738
imp 45153 89
all 45154
imp 45155 89
= 45046 13677
imp 45157 89
all 45158
imp 45159 89
= 13678 5
imp 45161 89
all 45162
imp 45163 89
imp 45164 45050
imp 45160 45165
+ 45012 4211
+ 45167 1
= 45168 17
imp 45169 89
all 45170
imp 45171 89
= 45168 5
imp 45173 89
all 45174
imp 45175 89
imp 123 45176
imp 45172 45177
all 45178
spec 140 42382 5698
spec 45179 264 45180
spec 45166 265 45181
* 256 183
+ 45183 1
= 45184 1738
imp 45185 89
all 45186
imp 45187 89
= 45032 45183
imp 45189 89
all 45190
imp 45191 89
* 654 276
= 45046 45193
imp 45194 89
all 45195
imp 45196 89
+ 45193 1
= 45198 5
imp 45199 89
all 45200
imp 45201 89
imp 45202 45050
imp 45197 45203
spec 45179 42378 45180
spec 45204 264 45205
= 42382 42378
= 45031 1
imp 45208 45050
spec 125 42382 5698
spec 45209 42378 45210
= 1 45183
mulS 253 5
law 45213
refl 42378
law 45215
subst 45212 42378 42382 45214 45216
mp 45207 45211 45217
mp 45192 45206 45218
= 45198 655
imp 45220 89
all 45221
imp 45222 89
imp 13560 45223
imp 29649 45224
= 14980 4212
imp 45226 89
all 45227
imp 45228 89
imp 123 45229
imp 12654 45230
all 45231
= 4402 127
imp 45233 89
all 45234
imp 45235 89
+ 36175 1
= 45237 163
imp 45238 89
all 45239
imp 45240 89
imp 123 45241
imp 45236 45242
all 45243
all 45244
spec 172 253 5698
spec 45245 253 45246
spec 45232 6 45247
spec 45225 1 45248
mp 13225 45249 29683
mp 201 45250 5698
mp 45188 45219 45251
mp 45156 45182 45252
= 265 265
spec 45150 17 5698
mp 45254 45255 44920
intro 45256
mp 45152 45253 45257
mp 45036 45147 45258
mp 44992 45030 45259
= 265 262
= 44814 1
imp 45262 45005
spec 125 265 5698
spec 45263 262 45264
= 1 44800
refl 262
law 45267
subst 45266 262 255 5698 45268
subst 45262 255 262 45269 5698
mp 45261 45265 45270
mp 44988 45260 45271
mp 44982 44983 45272
intro 45273
mp 201 45274 15375
intro 45275
dne 45276
intro 45277
intro 45278
intro 45279
gen 45280
gen 45281
gen 45282
gen 45283
gen 45284
gen 45285
mp 275 44976 45286
intro 45287
mp 219 14350 33492
spec 44227 1 44228
subst 839 1 5 5698 6333
mp 119 45290 45291
mp 123 5698 45292
intro 45293
mp 4091 45289 45294
intro 45295
gen 45296
gen 45297
mp 252 45288 45298
intro 45299
= 236 235
= 235 31599
imp 45302 31999
imp 13982 45303
= 31599 236
imp 45305 1071
imp 28079 45306
all 45307
spec 241 5 5698
spec 45308 17 45309
spec 45304 1 45310
mp 1530 45311 14024
* 127 6
= 1 45313
refl 235
law 45315
subst 45314 235 236 5698 45316
mp 45301 45312 45317
subst 913 5 17 45318 6309
mp 37 5698 45319
intro 45320
= 31599 235
imp 45322 20190
imp 147 45323
* 142 208
= 45325 236
imp 45326 20260
imp 33300 45327
all 45328
spec 241 17 5698
spec 45329 5 45330
spec 45324 1 45331
mp 132 45332 5698
mp 237 45333 5698
mp 37 5698 45334
intro 45335
mp 14019 45321 45336
intro 45337
dne 45338
intro 45339
gen 45340
gen 45341
gen 45342
mp 245 45300 45343
intro 45344
= 15287 0
= 142 143
= 1 14922
refl 14920
law 45349
subst 45348 14920 127 14926 45350
subst 45347 0 1 28248 45351
subst 20218 128 17 5698 45352
intro 45353
= 42384 0
= 38635 0
imp 45356 206
spec 233 64 5698
spec 45357 1 45358
+ 9669 5
= 45360 1
= 1 41757
mulS 1 5
law 45363
refl 15287
law 45365
subst 45362 15287 42384 45364 45366
subst 45361 15287 0 5698 45367
mp 45355 45359 45368
mp 206 45354 45369
intro 45370
+ 45313 15287
+ 45313 0
= 45372 45373
+ 1 41757
= 45375 12862
= 41757 0
imp 45376 45377
+ 1 41762
= 45379 13
= 41762 5
imp 45380 45381
all 45382
spec 46 15287 5698
spec 45383 0 45384
spec 45378 45313 45385
* 142 183
+ 45387 41757
= 45388 1
* 128 6
* 18193 183
= 45391 1
* 17 6
* 127 183
= 45394 1
+ 45387 0
= 1 45396
add0 45313
law 45398
refl 45373
law 45400
subst 45397 45373 45313 45399 45401
= 1 45387
refl 45313
law 45404
subst 45403 45313 45393 5698 45405
subst 45395 45313 45373 45402 45406
= 45391 15801
refl 45390
law 45409
subst 45408 128 17 5698 45410
subst 45392 45393 45373 45407 45411
+ 14732 127
+ 64 45413
+ 1 45414
= 1 45391
* 18556 6371
* 27936 2928
= 45418 1
+ 1 64
+ 45420 45413
+ 40608 1
+ 5 38635
= 45422 45423
spec 22 64 19181
spec 45424 45413 45425
* 1 6371
* 127 6371
+ 45427 45428
* 5 2928
* 142 2928
+ 45430 45431
= 45432 1
+ 45420 45428
+ 40608 45431
= 45435 45422
= 45431 1
+ 127 14732
spec 14914 14732 14915
+ 38793 163
+ 18887 161
= 45441 1
+ 127 163
+ 142 161
= 45444 143
refl 45443
law 45446
subst 45445 163 14732 14746 45447
= 45441 14897
spec 53 127 5698
refl 45440
law 45451
subst 45449 38793 127 45450 45452
subst 45442 45443 45438 45448 45453
* 142 866
+ 18887 928
= 45455 45456
spec 40675 51 40676
spec 45457 5 45458
subst 45437 45440 45438 45454 45459
subst 45437 45438 45413 45439 45460
refl 45434
law 45462
subst 45436 45428 45413 45461 45463
+ 1 45431
= 45432 45465
= 45430 1
+ 52 64
+ 15236 9669
+ 1 9669
= 45469 45470
refl 45468
law 45472
subst 45471 52 1 15240 45473
spec 15246 5 15248
subst 45467 45468 45420 45474 45475
refl 45429
law 45477
subst 45466 45427 45420 45476 45478
subst 45433 45434 45421 45464 45479
* 27936 1
+ 59 928
= 45481 45482
spec 79 127 38106
spec 45483 6371 45484
subst 45419 45429 45421 45480 45485
subst 45419 45421 45415 45426 45486
* 18556 6
* 27936 183
= 45489 45481
refl 45488
law 45491
subst 45490 6 6371 15797 45492
spec 14914 1 14915
subst 45408 128 18556 45494 45410
subst 45392 45488 45417 45493 45495
subst 45392 45417 45415 45487 45496
subst 45416 45390 45415 45497 45410
+ 45413 45420
+ 2031 142
+ 45500 40608
= 45501 1
+ 64 127
+ 1 45503
+ 14732 45504
+ 9669 142
+ 5 45506
+ 2031 45507
= 45508 1
+ 14732 45503
+ 1 45510
+ 2031 45506
+ 5 45512
= 45513 8
+ 2031 38635
+ 9669 14737
= 45515 45516
spec 40780 64 40781
spec 45517 127 45518
refl 45511
law 45520
subst 45514 45510 45414 45519 45521
spec 40780 1 40781
spec 39854 45503 45523
subst 45509 45511 45415 45522 45524
+ 127 45420
+ 14732 45526
+ 142 40608
+ 2031 45528
= 45529 14737
= 45528 1
+ 127 64
+ 1 45532
+ 142 9669
+ 5 45534
= 45535 8
spec 14914 64 14915
refl 45533
law 45538
subst 45536 45532 45503 45537 45539
spec 18159 64 38419
subst 45531 45533 45504 45540 45541
refl 45527
law 45543
subst 45530 45526 45504 45542 45544
+ 45500 1
+ 2031 143
= 45546 45547
+ 2548 5
+ 45549 1
= 45550 40777
all 45551
spec 23 14732 5698
spec 45552 127 45553
spec 45548 45420 45554
subst 45502 45527 45505 45545 45555
subst 45502 45505 45415 45525 45556
+ 45413 15287
+ 45500 41757
= 45559 45546
= 41757 1
= 41757 59
subst 45562 6 6371 15797 45366
subst 45561 45427 45420 45476 45563
refl 45558
law 45565
subst 45560 15287 45420 45564 45566
= 45388 45375
= 45387 1
= 45387 928
subst 45570 6 6371 15797 45405
subst 45569 45428 45413 45461 45571
refl 45372
law 45573
subst 45568 45313 45413 45572 45574
subst 45389 45558 45499 45567 45575
subst 45389 45499 45415 45557 45576
subst 45389 45415 45390 45498 45577
subst 45389 45390 45373 45412 45578
mp 45374 45386 45579
mp 45346 45371 45580
mp 20190 5698 45581
intro 45582
gen 45583
mp 131 5698 45584
intro 45585
dne 45586
intro 45587
intro 45588
gen 45589
gen 45590
gen 45591
mp 242 45345 45592
intro 45593
+ 5 208
= 45595 0
= 208 0
imp 45596 45597
imp 232 45598
all 45599
= 12862 0
imp 45601 20102
ind 232
mp 45602 45603 20151
= 9 0
nz 8
law 45606
s 18
= 45608 1
+ 17 6
= 1 45610
addS 5 1
law 45612
refl 45595
law 45614
subst 45611 45595 9 45613 45615
subst 45609 45595 0 5698 45616
mp 45605 45607 45617
intro 45618
dne 45619
intro 45620
intro 45621
gen 45622
mp 45600 45604 45623
gen 45624
mp 234 45594 45625
intro 45626
spec 13784 1 13785
spec 14552 5 45628
spec 30442 1 30443
mp 123 45630 5698
mp 202 45631 5698
mp 201 45629 45632
mp 219 45633 5698
mp 14467 14468 45634
intro 45635
dne 45636
intro 45637
intro 45638
gen 45639
gen 45640
mp 230 45627 45641
intro 45642
mp 207 43478 5698
spec 4062 1 5698
+ 253 5
= 45646 1
= 1 148
refl 150
law 45649
subst 45648 150 17 5698 45650
subst 2099 17 150 45651 6205
= 45646 143
+ 51 18556
+ 127 208
+ 142 6
= 1 45656
= 45656 1
+ 127 866
+ 142 6371
= 45660 1
+ 51 128
+ 51 18193
= 45663 866
refl 45662
law 45665
subst 45664 128 18556 45494 45666
+ 142 866
+ 51 143
= 45668 45669
spec 38411 51 38412
spec 45670 1 45671
subst 45661 45662 45654 45667 45672
= 45656 143
refl 45655
law 45675
subst 45674 208 866 14593 45676
subst 45658 45659 45654 45673 45677
subst 45657 45655 45654 45678 45676
+ 14883 1
+ 14885 5
= 45681 1
+ 14885 1
= 45683 45669
spec 6375 127 6376
spec 45684 1 45685
subst 45682 45662 45654 45667 45686
= 45646 13
refl 388
law 45689
subst 45688 276 14883 14936 45690
subst 45647 45680 45654 45687 45691
subst 45647 45654 45655 45679 45692
subst 45653 208 5 28516 45693
subst 45647 150 17 45652 45694
mp 13691 45645 45695
intro 45696
mp 4064 5698 45697
intro 45698
gen 45699
mp 211 45644 45700
intro 45701
dne 45702
mp 13694 5698 45703
intro 45704
= 127 128
subst 45706 0 1 28248 28254
subst 17673 25 5 5698 45707
mp 37 5698 45708
intro 45709
dne 45710
mp 13694 5698 45711
intro 45712
mp 207 45705 45713
intro 45714
dne 45715
mp 13694 5698 45716
intro 45717
gen 45718
mp 122 5698 45719
intro 45720
dne 45721
intro 45722
intro 45723
gen 45724
gen 45725
mp 226 45643 45726
intro 45727
= 8 183
imp 45729 89
all 45730
imp 45731 89
imp 3995 45732
all 45733
imp 221 45734
all 45735
imp 112 89
imp 45737 2086
all 45738
ind 221
mp 112 5698 13846
intro 45741
dne 45742
intro 45743
gen 45744
mp 45739 45740 45745
spec 190 1 5698
spec 189 17 45747
spec 14021 1 5698
imp 1680 43274
spec 190 17 5698
spec 45750 1 45751
mp 136 45752 5698
subst 13653 208 5 28516 45753
mp 13694 5698 45754
intro 45755
mp 1485 45749 45756
mp 1481 45748 45757
subst 41745 208 5 28516 45758
mp 31881 5698 45759
intro 45760
gen 45761
mp 211 45644 45762
intro 45763
dne 45764
mp 45732 5698 45765
intro 45766
spec 112 6 5698
subst 15146 0 1 28248 45768
mp 45732 5698 45769
intro 45770
mp 207 45767 45771
intro 45772
dne 45773
intro 45774
gen 45775
intro 45776
gen 45777
mp 45736 45746 45778
mp 222 45728 45779
intro 45780
imp 45597 89
= 6 208
imp 45783 89
all 45784
imp 45785 89
imp 45782 45786
imp 213 45787
all 45788
imp 20102 89
= 0 208
imp 45791 89
all 45792
imp 45793 89
imp 45790 45794
ind 213
mp 20102 5698 13881
intro 45797
dne 45798
intro 45799
mp 45795 45796 45800
= 208 208
spec 45784 1 5698
refl 208
law 45804
mp 45802 45803 45805
intro 45806
intro 45807
intro 45808
gen 45809
mp 45789 45801 45810
mp 214 45781 45811
intro 45812
mp 201 45629 5698
spec 125 1 5698
spec 124 5 45815
mp 839 45816 20771
mp 219 45814 45817
mp 14467 14468 45818
intro 45819
intro 45820
gen 45821
gen 45822
mp 205 45813 45823
intro 45824
nz 1
law 45826
= 45595 14571
+ 1 6
= 45829 12862
= 6 0
imp 45830 45831
+ 1 183
= 45833 13
= 183 5
imp 45834 45835
all 45836
spec 46 208 5698
spec 45837 0 45838
spec 45832 5 45839
= 45610 1
subst 40369 5 14571 28330 5698
+ 17 6371
= 45843 1
spec 15722 1 15728
subst 45844 6373 40366 40376 45845
= 45610 25
subst 45847 208 866 14593 45615
subst 45841 19168 40366 45846 45848
subst 45841 40366 7 40384 45849
subst 45841 7 14571 45842 45850
mp 45828 45840 45851
mp 45597 45827 45852
mp 89 5698 45853
intro 45854
gen 45855
mp 194 5698 45856
intro 45857
dne 45858
intro 45859
gen 45860
mp 197 45825 45861
intro 45862
spec 13777 1 5698
+ 276 5
= 45865 208
subst 913 5 25 28227 6309
= 45865 1
+ 51 42
s 25
s 150
= 1 45871
= 45871 1
+ 42 51
+ 2825 51
= 45875 1
+ 1 2928
spec 19169 17 19171
+ 1 15780
+ 5 14912
= 45880 8
refl 45879
law 45882
subst 45881 15780 2928 27163 45883
= 28024 15724
spec 22 17 19181
spec 45885 51 45886
subst 45876 45879 45877 45884 45887
subst 45876 45877 45869 45878 45888
s 42
= 1 45875
+ 42 0
s 45892
+ 2825 0
s 45894
= 45895 208
add0 42
law 45897
refl 45893
law 45899
subst 45896 45892 42 45898 45900
addS 42 0
law 45902
subst 45876 45893 45890 45901 45903
refl 45874
law 45905
subst 45891 45874 45890 45904 45906
= 45871 208
refl 45870
law 45909
subst 45908 25 42 27965 45910
subst 45873 45890 45874 45907 45911
subst 45873 45874 45869 45889 45912
subst 45872 45870 45869 45913 45910
+ 14883 5
= 45915 1
+ 51 150
= 45917 866
refl 15721
law 45919
subst 45918 25 42 27965 45920
= 45680 45662
spec 6375 17 6376
spec 45922 1 45923
subst 45916 15721 45869 45921 45924
= 45865 13
refl 184
law 45927
subst 45926 183 2928 27176 45928
subst 45868 15733 45869 45925 45929
subst 45868 45869 45870 45914 45930
subst 45866 25 5 45867 45931
mp 185 45864 45932
intro 45933
mp 13779 5698 45934
intro 45935
gen 45936
mp 122 5698 45937
intro 45938
dne 45939
intro 45940
gen 45941
gen 45942
mp 191 45863 45943
intro 45944
spec 145 1 5698
+ 128 5
= 45947 18
= 18194 128
= 18193 127
imp 45949 45950
= 28142 8
= 17877 5
imp 45952 45953
all 45954
spec 40 128 5698
spec 45955 17 45956
spec 45951 5 45957
+ 18193 17
= 45959 1
+ 1 2825
+ 148 5
= 1 45962
= 45962 1
+ 2777 5
= 45965 1
+ 5 18556
spec 32 127 38277
+ 17 18193
= 45969 25
refl 15724
law 45971
subst 45970 128 18556 45494 45972
+ 17 143
= 28033 45974
spec 15830 127 15831
spec 45975 1 45976
subst 45966 15724 45967 45973 45977
subst 45966 45967 45961 45968 45978
= 45962 13
refl 174
law 45981
subst 45980 150 2825 34698 45982
subst 45964 28024 45961 45979 45983
subst 45963 174 45961 45984 45982
+ 18556 5
+ 27936 17
= 45987 1
+ 1 150
+ 5 148
= 45990 8
refl 45989
law 45992
subst 45991 150 2825 34698 45993
+ 27936 1
= 45995 18158
spec 22 127 19181
spec 45996 5 45997
subst 45988 45989 45961 45994 45998
= 45959 42
refl 45947
law 46001
subst 46000 128 18556 45494 46002
subst 45960 45986 45961 45999 46003
subst 45960 45961 174 45985 46004
subst 45960 174 18 5698 46005
mp 45948 45958 46006
mp 129 45946 46007
intro 46008
mp 147 5698 46009
intro 46010
gen 46011
mp 177 5698 46012
intro 46013
dne 46014
intro 46015
gen 46016
gen 46017
gen 46018
mp 182 45945 46019
intro 46020
= 14824 161
imp 46022 89
all 46023
imp 46024 89
= 14836 2067
imp 46026 89
all 46027
imp 46028 89
+ 14732 928
+ 2067 46030
= 46031 161
spec 46027 46030 5698
+ 2031 64
+ 14684 46034
= 46035 2677
= 1 17039
refl 1600
law 46038
subst 46037 1600 142 5698 46039
subst 3810 142 1600 46040 37417
* 17039 5
+ 2031 46042
+ 14684 46043
* 17039 1
= 46044 46045
= 1 18193
refl 128
law 46048
subst 46047 128 17 5698 46049
subst 2099 17 128 46050 6205
= 46044 1
+ 14732 2548
+ 9658 46053
+ 64 46054
* 1600 128
* 17039 18193
= 1 46057
= 46057 1
* 27943 18556
+ 17 653
* 46061 27936
= 46062 1
+ 64 14732
+ 9658 2548
+ 46064 46065
+ 9669 2031
+ 2584 29971
+ 46067 46068
= 46069 1
+ 14732 46065
+ 64 46071
+ 2031 46068
+ 9669 46073
= 46074 38635
+ 2031 18153
+ 2584 14737
= 46076 46077
spec 40780 9658 40781
spec 46078 2548 46079
refl 46072
law 46081
subst 46075 46071 46054 46080 46082
+ 46067 1
= 46084 45516
spec 38740 14732 38741
spec 46085 46065 46086
subst 46070 46072 46055 46083 46087
* 5 18556
* 255 18556
+ 46089 46090
* 17 27936
* 653 27936
+ 46092 46093
= 46094 1
+ 46064 46090
+ 46067 46093
= 46097 46084
= 46093 1
+ 1428 2067
+ 2047 14684
= 46101 1
+ 9658 2067
+ 2584 14684
= 46104 18153
spec 16732 127 16733
refl 46103
law 46107
subst 46105 2067 2548 46106 46108
+ 1 14684
= 46101 46110
refl 46100
law 46112
subst 46111 1428 9658 18169 46113
subst 46102 46103 46065 46109 46114
spec 33536 1 33537
spec 18921 127 46116
subst 46099 46100 46065 46115 46117
refl 46096
law 46119
subst 46098 46090 46065 46118 46120
+ 1 46093
= 46094 46122
= 46092 1
+ 59 14732
+ 69 2031
= 46126 14738
refl 46125
law 46128
subst 46127 59 64 9691 46129
spec 38050 1 38051
spec 72 127 46131
subst 46124 46125 46064 46130 46132
refl 46091
law 46134
subst 46123 46089 46064 46133 46135
subst 46095 46096 46066 46121 46136
* 46061 1
+ 70 2049
= 46138 46139
* 150 1
+ 498 59
= 46141 46142
all 46143
spec 80 5 5698
spec 46144 255 46145
spec 46140 18556 46146
subst 46063 46091 46066 46137 46147
subst 46063 46066 46055 46088 46148
* 27943 128
* 46061 18193
= 46151 46138
refl 46150
law 46153
subst 46152 128 18556 45494 46154
* 1 18193
= 46057 46156
spec 34482 5 34483
refl 46056
law 46159
subst 46157 1600 27943 46158 46160
subst 46059 46150 46060 46155 46161
subst 46059 46060 46055 46149 46162
subst 46058 46056 46055 46163 46160
+ 9658 14732
+ 64 46165
+ 2548 46166
+ 2584 2031
+ 9669 46168
+ 29971 46169
= 46170 1
+ 2548 46165
+ 64 46172
+ 29971 46168
+ 9669 46174
= 46175 38635
= 46174 1
+ 2548 14732
+ 9658 46178
+ 29971 2031
+ 2584 46180
= 46181 18153
+ 29971 1
+ 1 29971
= 46183 46184
spec 15 2548 5698
spec 46185 14732 46186
refl 46179
law 46188
subst 46182 46178 46053 46187 46189
+ 29971 18153
+ 2584 46183
= 46191 46192
+ 23034 8
+ 23034 1
+ 5 46195
= 46194 46196
all 46197
spec 34 2548 5698
spec 46198 9658 46199
spec 46193 14732 46200
subst 46177 46179 46054 46190 46201
refl 46173
law 46203
subst 46176 46172 46054 46202 46204
+ 29971 38635
+ 9669 46183
= 46206 46207
spec 46198 64 46199
spec 46208 46165 46209
subst 46171 46173 46055 46205 46210
+ 14732 16750
+ 2548 46212
+ 29971 46043
= 46214 46183
= 46043 1
+ 64 9658
+ 14732 46217
+ 9669 2584
+ 2031 46219
= 46220 1
+ 14732 9658
+ 64 46222
+ 2031 2584
+ 9669 46224
= 46225 38635
spec 14739 9658 14740
refl 46223
law 46228
subst 46226 46222 46165 46227 46229
spec 45517 9658 45518
subst 46221 46223 46166 46230 46231
= 46043 14737
= 46042 1
* 27943 1
* 46061 5
= 46236 1
+ 59 1428
+ 69 2047
= 46239 1
+ 64 1428
+ 9669 2047
= 46242 38635
refl 46241
law 46244
subst 46243 1428 9658 18169 46245
= 46239 18207
refl 46238
law 46248
subst 46247 59 64 9691 46249
subst 46240 46241 46217 46246 46250
spec 46140 1 46146
subst 46237 46238 46217 46251 46252
= 46042 64
refl 16750
law 46255
subst 46254 1600 27943 46158 46256
subst 46234 46235 46217 46253 46257
refl 46212
law 46259
subst 46233 16750 46217 46258 46260
subst 46216 46218 46166 46232 46261
refl 46213
law 46263
subst 46215 46212 46166 46262 46264
+ 1 46043
= 46044 46266
+ 2067 46212
refl 46268
law 46269
subst 46267 2067 2548 46106 46270
subst 46052 46213 46167 46265 46271
subst 46052 46167 46055 46211 46272
subst 46052 46055 46056 46164 46273
subst 46046 128 17 46051 46274
subst 46036 1600 142 46041 46275
mp 46032 46033 46276
intro 46277
mp 46029 5698 46278
intro 46279
gen 46280
mp 131 5698 46281
intro 46282
dne 46283
mp 46025 5698 46284
intro 46285
gen 46286
mp 146 5698 46287
intro 46288
dne 46289
intro 46290
intro 46291
gen 46292
gen 46293
gen 46294
gen 46295
mp 173 46021 46296
intro 46297
+ 3763 1
= 46299 148
imp 46300 89
all 46301
imp 46302 89
+ 18317 1
= 46304 3763
imp 46305 89
all 46306
imp 46307 89
+ 3763 8
= 46309 148
spec 46306 8 5698
+ 18317 18
= 46312 18556
= 46312 28150
= 46312 1
+ 5 16716
+ 1 46316
+ 1600 128
+ 17039 18193
= 1 46319
= 46319 1
+ 27943 18556
+ 46061 27936
= 46323 1
+ 1 16716
+ 5 46325
spec 32 16716 38277
+ 255 18556
+ 5 46328
+ 653 27936
+ 17 46330
= 46331 25
= 46330 1
+ 1 3763
+ 5 18317
= 46335 8
spec 34482 127 34483
refl 46334
law 46338
subst 46336 3763 16716 46337 46339
+ 405 8
+ 5 26995
= 46341 46342
all 46343
spec 34 255 5698
spec 46344 1 46345
spec 18881 127 46346
subst 46333 46334 46325 46340 46347
refl 46329
law 46349
subst 46332 46328 46325 46348 46350
+ 46061 1
+ 17 14110
= 46352 46353
spec 15830 255 15831
spec 46354 18556 46355
subst 46324 46329 46326 46351 46356
subst 46324 46326 46317 46327 46357
+ 27943 128
+ 46061 18193
= 46360 46352
refl 46359
law 46362
subst 46361 128 18556 45494 46363
+ 1 18193
= 46319 46365
refl 46318
law 46367
subst 46366 1600 27943 46158 46368
subst 46321 46359 46322 46364 46369
subst 46321 46322 46317 46358 46370
subst 46320 46318 46317 46371 46368
+ 16716 13
+ 16718 28004
= 46374 1
+ 1 27943
+ 127 46376
+ 5 46061
+ 142 46378
= 46379 1
+ 127 27943
+ 1 46381
+ 142 46061
+ 5 46383
= 46384 8
+ 142 25
= 46386 45974
spec 38411 5 38412
spec 46387 255 46388
refl 46382
law 46390
subst 46385 46381 46316 46389 46391
spec 18159 27943 38419
subst 46380 46382 46317 46392 46393
+ 255 13
+ 127 46395
+ 653 28004
+ 142 46397
= 46398 143
= 46397 1
+ 1 1600
+ 5 17039
= 46402 8
refl 46401
law 46404
subst 46403 1600 27943 46158 46405
spec 18881 5 46346
subst 46400 46401 46376 46406 46407
refl 46396
law 46409
subst 46399 46395 46376 46408 46410
+ 16718 1
+ 142 14110
= 46412 46413
= 33292 38408
all 46415
spec 23 127 5698
spec 46416 255 46417
spec 46414 13 46418
subst 46375 46396 46377 46411 46419
subst 46375 46377 46317 46394 46420
+ 16716 8
+ 16718 18
= 46423 46412
refl 46422
law 46425
subst 46424 8 13 33251 46426
+ 1 18
= 46312 46428
refl 46309
law 46430
subst 46429 3763 16716 46337 46431
subst 46315 46422 46373 46427 46432
subst 46315 46373 46317 46421 46433
subst 46315 46317 46318 46372 46434
subst 46314 128 17 46051 46435
subst 46313 1600 142 46041 46436
mp 46310 46311 46437
intro 46438
mp 46308 5698 46439
intro 46440
gen 46441
mp 131 5698 46442
intro 46443
dne 46444
mp 46303 5698 46445
intro 46446
gen 46447
mp 146 5698 46448
intro 46449
dne 46450
intro 46451
intro 46452
gen 46453
gen 46454
gen 46455
gen 46456
mp 160 46298 46457
intro 46458
= 18157 17
spec 14002 8 5698
+ 255 18
= 46462 1
= 46462 13
= 1 17877
subst 46465 18193 127 5698 36522
subst 2911 127 18193 46466 29053
+ 1 27936
+ 17877 5
= 1 46469
= 46469 1
+ 18481 5
= 46472 1
+ 5 14913
spec 32 142 38277
+ 17 1600
= 46476 25
spec 18237 1 18238
refl 18158
law 46479
subst 46477 143 14913 46478 46480
+ 17 14000
= 28045 46482
spec 15830 142 15831
spec 46483 1 46484
subst 46473 18158 46474 46481 46485
subst 46473 46474 46468 46475 46486
= 46469 13
spec 18237 5 18238
refl 18194
law 46490
subst 46488 18193 27936 46489 46491
subst 46471 45995 46468 46487 46492
subst 46470 18194 46468 46493 46491
+ 142 13
+ 255 28004
= 46496 1
+ 5 17877
= 46498 8
refl 46365
law 46500
subst 46499 18193 27936 46489 46501
spec 18882 1 18883
spec 38410 5 46503
subst 46497 46365 46468 46502 46504
= 46462 14000
refl 18157
law 46507
subst 46506 8 13 33251 46508
subst 46463 46495 46468 46505 46509
subst 46463 46468 18194 46494 46510
subst 46464 18193 127 46467 46511
subst 46463 128 17 46051 46512
mp 46460 46461 46513
intro 46514
mp 14004 5698 46515
intro 46516
gen 46517
mp 131 5698 46518
intro 46519
dne 46520
mp 28079 5698 46521
intro 46522
gen 46523
mp 131 5698 46524
intro 46525
dne 46526
intro 46527
intro 46528
gen 46529
gen 46530
gen 46531
mp 141 46459 46532
intro 46533
= 14571 1
spec 121 0 5698
= 15783 1
subst 46537 5 1 5698 15787
mp 46535 46536 46538
intro 46539
intro 46540
gen 46541
gen 46542
mp 126 46534 46543
intro 46544
= 13490 208
spec 115 51 5698
= 1 6
subst 46548 208 866 14593 45805
subst 14569 866 208 46549 14566
mp 46546 46547 46550
intro 46551
gen 46552
mp 118 46545 46553
intro 46554
spec 110 1 5698
mp 3 46556 32436
intro 46557
gen 46558
mp 113 46555 46559
intro 46560
= 12862 1
spec 105 0 5698
mp 46562 46563 14575
intro 46564
gen 46565
mp 108 46561 46566
intro 46567
= 6364 0
spec 100 0 5698
mul0 1
law 46571
mp 46569 46570 46572
intro 46573
gen 46574
mp 103 46568 46575
intro 46576
spec 95 1 5698
mp 56 46578 14586
intro 46579
gen 46580
mp 98 46577 46581
intro 46582
spec 90 51 5698
mp 53 46584 15240
intro 46585
gen 46586
mp 93 46583 46587
intro 46588
* 69 208
* 17 236
= 46590 46591
imp 84 46592
all 46593
* 59 0
* 5 6364
= 46595 46596
ind 84
* 69 0
= 46599 1
= 20158 70
= 1 20154
refl 6364
law 46603
subst 46602 6364 0 46572 46604
refl 20154
law 46606
subst 46601 0 6364 46605 46607
= 1 20158
subst 46609 20154 0 20163 46607
subst 13840 20154 46596 46608 46610
mul0 59
law 46612
subst 46600 0 46596 46611 46613
mp 46597 46598 46614
* 1094 6
= 46616 1
+ 82 69
* 1094 5
+ 46619 1094
= 46620 1
+ 83 69
+ 40995 1094
= 46623 1
+ 59 5
* 17 46625
+ 69 17
* 127 46627
= 46628 498
= 1 45393
mulS 5 1
law 46631
refl 236
law 46633
subst 46630 236 46625 46632 46634
refl 46626
law 46636
subst 46629 46625 236 46635 46637
= 1 46628
* 127 1130
+ 40995 498
= 46640 46641
spec 34045 59 34046
spec 46642 5 46643
subst 46639 46626 46622 46644 46637
subst 46624 46626 46591 46638 46645
= 46620 40182
refl 46618
law 46648
subst 46647 82 83 5698 46649
subst 46621 46622 46591 46646 46650
mulS 69 1
law 46652
subst 46617 46618 46591 46651 46653
intro 46654
gen 46655
mp 46594 46615 46656
gen 46657
gen 46658
mp 87 46589 46659
intro 46660
* 2798 5
= 46662 1
* 1 18
* 5 2798
= 46665 1
+ 9688 64
+ 14732 9669
= 46668 1
+ 70 64
+ 163 9669
= 46671 1108
spec 66 1 5698
spec 65 5 46673
refl 46670
law 46675
subst 46672 64 59 46674 46676
= 46668 45470
spec 65 17 46673
refl 46667
law 46680
subst 46678 9688 70 46679 46681
subst 46669 46670 77 46677 46682
* 5 128
+ 14732 59
= 46684 46685
spec 73 17 15247
spec 46686 5 46687
subst 46666 46667 77 46683 46688
* 2798 1
* 1 2798
= 46690 46691
spec 66 18 5698
spec 46692 1 46693
subst 46663 46664 77 46689 46694
gen 46695
gen 46696
gen 46697
mp 81 46661 46698
intro 46699
* 17 45595
+ 69 235
= 46701 46702
imp 72 46703
all 46704
* 5 12862
+ 59 20154
= 46706 46707
ind 72
* 17 14571
= 46710 1
= 69 1
+ 59 0
+ 69 0
= 46714 1130
refl 46713
law 46716
subst 46715 0 20154 46610 46717
= 1 46714
add0 59
law 46720
subst 46719 46713 59 46721 46717
subst 46712 46713 46707 46718 46722
= 46710 70
refl 46706
law 46725
subst 46724 12862 1 14575 46726
subst 46711 59 46707 46723 46727
mp 46708 46709 46728
* 127 45610
= 46730 1
* 17 9
* 127 45608
= 46733 1
+ 68 17
* 127 18
+ 46736 127
= 46737 1
+ 71 17
+ 1094 163
+ 46740 127
= 46741 1
+ 70 17
+ 69 46743
+ 163 127
+ 1094 46745
= 46746 1095
mulS 17 1
law 46748
subst 45314 235 46743 46749 45316
refl 46744
law 46751
subst 46747 46743 235 46750 46752
+ 46740 1
+ 1094 1108
= 46754 46755
+ 32477 1
+ 1060 8
= 46757 46758
all 46759
spec 23 69 5698
spec 46760 70 46761
spec 46756 17 46762
subst 46742 46744 46702 46753 46763
= 46737 18556
refl 46735
law 46766
subst 46765 68 71 5698 46767
subst 46738 46739 46702 46764 46768
mulS 17 8
law 46770
subst 46734 46735 46702 46769 46771
= 46730 498
refl 46701
law 46774
subst 46773 45595 9 45613 46775
subst 46731 46732 46702 46772 46776
intro 46777
gen 46778
mp 46705 46729 46779
gen 46780
gen 46781
mp 75 46700 46782
intro 46783
= 236 28513
imp 65 46785
all 46786
= 6364 48
ind 65
= 20154 1
subst 44135 48 0 20793 44137
subst 46790 0 48 46791 46572
mp 46788 46789 46792
= 45393 1
= 46627 1
+ 64 5
* 6 17
= 1 46797
spec 62 1 5698
spec 61 5 46799
refl 28513
law 46801
subst 46798 28513 46796 46800 46802
= 46627 42
refl 46625
law 46805
subst 46804 59 64 5698 46806
subst 46795 46796 28513 46803 46807
subst 46794 46625 28513 46808 46632
intro 46809
gen 46810
mp 46787 46793 46811
gen 46812
mp 67 46784 46813
intro 46814
* 6 208
+ 236 208
= 46816 46817
imp 61 46818
all 46819
+ 6364 0
= 28511 46821
ind 61
= 42274 1
= 1 20155
add0 6364
law 46826
refl 46821
law 46828
subst 46825 46821 6364 46827 46829
subst 13840 6364 46821 46830 46605
subst 46824 0 46821 46831 42278
mp 46822 46823 46832
* 183 6
= 46834 1
+ 40596 183
= 46836 1
+ 60 6
+ 69 5
+ 46839 183
= 46840 1
+ 60 5
s 46842
+ 46839 17
s 46844
= 46845 1
+ 46625 1
s 46847
+ 46627 5
s 46849
= 46850 1
+ 46625 208
+ 46627 6
= 46853 45829
refl 46852
law 46855
subst 46854 46625 236 46635 46856
= 1 46853
addS 46625 1
law 46859
subst 46858 46852 46848 46860 46856
subst 46851 46852 46817 46857 46861
= 46845 208
+ 46839 1
+ 1130 5
= 46864 46865
+ 1583 1
+ 1095 5
= 46867 46868
all 46869
spec 29 59 5698
spec 46870 1 46871
spec 46866 5 46872
refl 46843
law 46874
subst 46863 46842 46847 46873 46875
subst 46846 46848 46817 46862 46876
addS 60 5
law 46878
subst 46841 46843 46817 46877 46879
= 46836 45833
subst 46881 58 60 5698 42394
subst 46837 46838 46817 46880 46882
mulS 6 1
law 46884
subst 46835 42392 46817 46883 46885
intro 46886
gen 46887
mp 46820 46833 46888
gen 46889
mp 63 46815 46890
intro 46891
* 51 208
= 46893 208
imp 56 46894
all 46895
* 51 0
= 46897 0
ind 56
mul0 51
law 46900
mp 46898 46899 46901
* 51 6
= 46903 1
+ 55 51
+ 373 51
= 46906 1
+ 55 0
s 46908
+ 373 0
s 46910
= 46911 1
subst 14585 55 1 5698 14588
= 46911 208
add0 55
law 46915
refl 46909
law 46917
subst 46914 46908 55 46916 46918
subst 46912 14554 208 46913 46919
addS 55 0
law 46921
subst 46907 46909 208 46920 46922
mulS 51 1
law 46924
subst 46904 46905 208 46923 46925
intro 46926
gen 46927
mp 46896 46902 46928
mp 57 46892 46929
intro 46930
= 15236 1
+ 6364 1
+ 20154 5
= 46934 1
= 46934 13
refl 46933
law 46937
subst 46936 6364 0 46572 46938
subst 46935 2 1 32436 46939
mulS 1 0
law 46941
subst 46932 46933 1 46940 46942
gen 46943
mp 54 46931 46944
intro 46945
* 0 208
= 46947 0
imp 49 46948
all 46949
= 3981 0
ind 49
mp 46951 46952 15393
* 0 6
= 46954 1
+ 48 0
+ 3526 0
= 46957 1
add0 48
law 46959
subst 46958 48 0 5698 46960
mulS 0 1
law 46962
subst 46955 46956 0 46961 46963
intro 46964
gen 46965
mp 46950 46953 46966
mp 50 46946 46967
intro 46968
= 128 25
imp 46970 20190
= 143 8
imp 46972 20260
all 46973
spec 40 17 5698
spec 46974 5 46975
spec 46971 1 46976
= 2825 1
spec 14 5 14565
subst 46978 13 8 46979 5698
subst 28234 42 8 46980 27965
mp 36 46977 46981
intro 46982
gen 46983
gen 46984
gen 46985
mp 47 46969 46986
intro 46987
+ 17 208
= 46989 45595
imp 46990 37
imp 38 46991
all 46992
= 14571 12862
imp 46994 119
ind 38
subst 46537 12862 1 14575 5698
subst 1072 14571 1 46997 28330
intro 46998
mp 46995 46996 46999
= 45870 9
inj 25 8
law 47002
+ 127 6
= 47004 1
subst 47005 45595 9 45613 5698
= 1 47004
addS 17 1
law 47008
refl 46989
law 47010
subst 47007 46989 45870 47009 47011
subst 45873 46989 9 47006 47012
mp 47001 47003 47013
mp 36 5698 47014
intro 47015
intro 47016
gen 47017
mp 46993 47000 47018
gen 47019
gen 47020
mp 41 46988 47021
intro 47022
+ 127 18
= 47024 1
+ 2798 5
= 47026 1
+ 28004 1
= 2815 38662
spec 15830 17 15831
spec 47029 1 47030
= 47026 13
refl 19
law 47033
subst 47032 18 28004 28010 47034
subst 47027 47028 31 47031 47035
= 1 47026
+ 2798 1
= 47038 38661
spec 18196 5 18197
spec 47039 1 47040
subst 47037 19 20 47041 47034
subst 47025 19 31 47036 47042
gen 47043
gen 47044
gen 47045
mp 35 47023 47046
intro 47047
+ 17 13
+ 150 17
= 1 47050
spec 18196 1 18197
spec 15829 5 47052
refl 26
law 47054
subst 47051 26 47049 47053 47055
= 47024 128
refl 20
law 47058
subst 47057 8 13 33251 47059
subst 47025 47049 26 47056 47060
subst 47027 20 26 47061 47041
gen 47062
gen 47063
gen 47064
mp 30 47048 47065
intro 47066
+ 18 208
+ 17 45595
= 47068 47069
imp 21 47070
all 47071
+ 8 0
+ 5 12862
= 47073 47074
ind 21
+ 18 0
= 47077 1
= 18 25
= 1 14571
refl 12862
law 47081
subst 47080 12862 1 14575 47082
subst 47079 1 12862 47083 28332
add0 8
law 47085
subst 47078 8 47074 47084 47086
mp 47075 47076 47087
+ 2798 6
= 47089 1
s 19
s 47026
= 47092 1
s 20
s 47024
= 47095 1
+ 17 9
+ 127 45608
= 47098 128
refl 47097
law 47100
subst 47099 9 45595 45616 47101
= 1 47098
addS 17 8
law 47104
subst 47103 47097 47094 47105 47101
subst 47096 47097 47069 47102 47106
= 47092 208
refl 47091
law 47109
subst 47108 19 20 5698 47110
subst 47093 47094 47069 47107 47111
addS 18 1
law 47113
subst 47090 47091 47069 47112 47114
intro 47115
gen 47116
mp 47072 47088 47117
gen 47118
gen 47119
mp 24 47067 47120
intro 47121
= 45595 40361
imp 14 47123
all 47124
= 12862 2
ind 14
= 1 33282
refl 2
law 47129
subst 47128 2 1 32436 47130
subst 46535 1 2 47131 14575
mp 47126 47127 47132
s 13
= 1 40364
spec 11 1 5698
spec 10 5 47136
subst 47135 40361 47134 47137 40389
= 45608 208
refl 9
law 47140
subst 47139 8 13 5698 47141
subst 45609 47134 40361 47138 47142
subst 45841 9 40361 47143 45613
intro 47144
gen 47145
mp 47125 47133 47146
gen 47147
mp 16 47122 47148
intro 47149
+ 6 208
s 45595
= 47151 47152
imp 10 47153
all 47154
+ 208 0
= 47156 14570
ind 10
+ 6 0
= 47159 1
subst 45783 1 12862 47083 45805
add0 208
law 47162
subst 47160 208 14570 47161 47163
mp 47157 47158 47164
+ 183 6
= 47166 1
s 7
s 40367
= 47169 1
s 9
s 45608
= 47172 208
refl 47171
law 47174
subst 47173 9 45595 45616 47175
= 47169 208
refl 47168
law 47178
subst 47177 7 9 5698 47179
subst 47170 47171 47152 47176 47180
addS 6 1
law 47182
subst 47167 47168 47152 47181 47183
intro 47184
gen 47185
mp 47155 47165 47186
gen 47187
mp 12 47150 47188
intro 47189
+ 0 208
= 47191 208
imp 3 47192
all 47193
= 15388 0
ind 3
mp 47195 47196 15390
+ 0 6
= 47198 1
s 2
s 33282
= 47201 208
refl 47200
law 47203
subst 47202 2 1 5698 47204
addS 0 1
law 47206
subst 47199 47200 208 47205 47207
intro 47208
gen 47209
mp 47194 47197 47210
mp 4 47190 47211"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n1 * n4)) = (0 + (n1 * n5))) → False)) → False) → False)) → False) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 + (n1 * n5)) = (0 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = (n2 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6))) → False)) → False) → False)) → False)))))))))))) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n2))) → False)) → False) → (((∀ n10 : Nat, ((n1 = ((n10 * (Nat.succ ((Nat.succ n8) * n2))) + n9)) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n9) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n9) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n9)))) → False)) → False) → (((n9 = (Nat.succ (Nat.succ 0))) → False) → False)) → False))))) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n4)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n2))) → False)) → False) → (((∀ n13 : Nat, ((n1 = ((n13 * (Nat.succ ((Nat.succ n10) * n2))) + n12)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n5)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n2))) → False)) → False) → (((∀ n14 : Nat, ((n1 = ((n14 * (Nat.succ ((Nat.succ n10) * n2))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, (((n13 * n14) = n0) → False)) → False) → (n12 = 0)) → (((((∀ n14 : Nat, (((n13 * n14) = n0) → False)) → False) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n14 * n14) + (n13 * n15)) = (n0 + (n13 * n16))) → False)) → False) → False)) → False) → False)) → False) → (n12 = (Nat.succ 0))) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n14 * n14) + (n13 * n15)) = (n0 + (n13 * n16))) → False)) → False) → False)) → False) → False)) → False) → False) → (n12 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, (((n0 * n8) = n4) → False)) → False) → (n6 = 0)) → (((((∀ n8 : Nat, (((n0 * n8) = n4) → False)) → False) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((n8 * n8) + (n0 * n9)) = (n4 + (n0 * n10))) → False)) → False) → False)) → False) → False)) → False) → (n6 = (Nat.succ 0))) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((n8 * n8) + (n0 * n9)) = (n4 + (n0 * n10))) → False)) → False) → False)) → False) → False)) → False) → False) → (n6 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, ((((((((Nat.succ (Nat.succ 0)) = 0) → (n8 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n8) + n10) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n9) + n10) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n10 : Nat, (((n8 * n9) = (n10 + n10)) → False)) → False) → (n7 = (Nat.succ 0))) → (((((∀ n10 : Nat, (((n8 * n9) = (n10 + n10)) → False)) → False) → False) → (n7 = (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n5 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = ((n7 * n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) → False)) → False) → False)) → False)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n5) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n6) * n4))) + n7)) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n7) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n7)))) → False)) → False) → (((n7 = (Nat.succ (Nat.succ 0))) → False) → False)) → False))))) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n0) + n8) = (Nat.succ ((Nat.succ n5) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n5) * n7))) + n0)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n5) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n4))) → False)) → False) → (((∀ n11 : Nat, ((n3 = ((n11 * (Nat.succ ((Nat.succ n8) * n4))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n2))) → False)) → False) → (((∀ n13 : Nat, ((n1 = ((n13 * (Nat.succ ((Nat.succ n11) * n2))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = n12) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((n13 * n14) = n12) → False)) → False) → (((n13 = (Nat.succ 0)) → False) → (n13 = n12)))) → False)) → False) → (((n12 = (Nat.succ (Nat.succ 0))) → False) → False)) → False))))) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n7) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n7)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n6) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n13) * n2))) → False)) → False) → (((∀ n16 : Nat, ((n1 = ((n16 * (Nat.succ ((Nat.succ n13) * n2))) + n15)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n5) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n8)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n5) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n4))) → False)) → False) → (((∀ n17 : Nat, ((n3 = ((n17 * (Nat.succ ((Nat.succ n13) * n4))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, (((n16 * n17) = n7) → False)) → False) → (n15 = 0)) → (((((∀ n17 : Nat, (((n16 * n17) = n7) → False)) → False) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n16 * n18)) = (n7 + (n16 * n19))) → False)) → False) → False)) → False) → False)) → False) → (n15 = (Nat.succ 0))) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n16 * n18)) = (n7 + (n16 * n19))) → False)) → False) → False)) → False) → False)) → False) → False) → (n15 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n9)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n6) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n2))) → False)) → False) → (((∀ n17 : Nat, ((n1 = ((n17 * (Nat.succ ((Nat.succ n13) * n2))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, (((n16 * n17) = n0) → False)) → False) → (n15 = 0)) → (((((∀ n17 : Nat, (((n16 * n17) = n0) → False)) → False) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n16 * n18)) = (n0 + (n16 * n19))) → False)) → False) → False)) → False) → False)) → False) → (n15 = (Nat.succ 0))) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n16 * n18)) = (n0 + (n16 * n19))) → False)) → False) → False)) → False) → False)) → False) → False) → (n15 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, ((((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n11) + n13) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n12) + n13) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n13 : Nat, (((n11 * n12) = (n13 + n13)) → False)) → False) → (n10 = (Nat.succ 0))) → (((((∀ n13 : Nat, (((n11 * n12) = (n13 + n13)) → False)) → False) → False) → (n10 = (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n8 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) = ((n10 * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12))) → False)) → False) → False)) → False))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n1 * n4)) = (0 + (n1 * n5))))) → False) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n0 + (n1 * n5)) = (0 + (n1 * n6))))) → False) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = (n2 + (n1 * n6))))) → False) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6)))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n2)))) ∧ (∃ n10 : Nat, (n1 = ((n10 * (Nat.succ ((Nat.succ n8) * n2))) + n9)))) → (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n9)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n9)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n9))))) ∧ ((n9 = (Nat.succ (Nat.succ 0))) → False)))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n4)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n2)))) ∧ (∃ n13 : Nat, (n1 = ((n13 * (Nat.succ ((Nat.succ n10) * n2))) + n12)))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n12))))))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n5)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n2)))) ∧ (∃ n14 : Nat, (n1 = ((n14 * (Nat.succ ((Nat.succ n10) * n2))) + n13)))) ∧ (((∃ n14 : Nat, ((n13 * n14) = n0)) → (n12 = 0)) ∧ (((∃ n14 : Nat, ((n13 * n14) = n0)) → False) → (((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n14 * n14) + (n13 * n15)) = (n0 + (n13 * n16)))))) → (n12 = (Nat.succ 0))) ∧ (((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n14 * n14) + (n13 * n15)) = (n0 + (n13 * n16)))))) → False) → (n12 = (Nat.succ (Nat.succ 0))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n12))))))))))))))) → ((((∃ n8 : Nat, ((n0 * n8) = n4)) → (n6 = 0)) ∧ (((∃ n8 : Nat, ((n0 * n8) = n4)) → False) → (((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n8 * n8) + (n0 * n9)) = (n4 + (n0 * n10)))))) → (n6 = (Nat.succ 0))) ∧ (((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n8 * n8) + (n0 * n9)) = (n4 + (n0 * n10)))))) → False) → (n6 = (Nat.succ (Nat.succ 0))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n8 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0)))) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n8) + n10) = n0))))) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ (Nat.succ 0)))) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n9) + n10) = n4))))) ∧ (((∃ n10 : Nat, ((n8 * n9) = (n10 + n10))) → (n7 = (Nat.succ 0))) ∧ (((∃ n10 : Nat, ((n8 * n9) = (n10 + n10))) → False) → (n7 = (Nat.succ (Nat.succ 0))))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n5 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) = ((n7 * n6) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n5)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n6) * n4))) + n7)))) → (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n7)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n7)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n7))))) ∧ ((n7 = (Nat.succ (Nat.succ 0))) → False)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ n0) + n8) = (Nat.succ ((Nat.succ n5) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n5) * n7))) + n0)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n5)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n4)))) ∧ (∃ n11 : Nat, (n3 = ((n11 * (Nat.succ ((Nat.succ n8) * n4))) + n10)))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))))))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n2)))) ∧ (∃ n13 : Nat, (n1 = ((n13 * (Nat.succ ((Nat.succ n11) * n2))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = n12)) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, ((n13 * n14) = n12)) → (((n13 = (Nat.succ 0)) → False) → (n13 = n12))))) ∧ ((n12 = (Nat.succ (Nat.succ 0))) → False)))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n13 : Nat, (((Nat.succ n7) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n7)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n6)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n13) * n2)))) ∧ (∃ n16 : Nat, (n1 = ((n16 * (Nat.succ ((Nat.succ n13) * n2))) + n15)))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n15))))))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n5) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n8)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n5)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ ((∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n4)))) ∧ (∃ n17 : Nat, (n3 = ((n17 * (Nat.succ ((Nat.succ n13) * n4))) + n16)))) ∧ (((∃ n17 : Nat, ((n16 * n17) = n7)) → (n15 = 0)) ∧ (((∃ n17 : Nat, ((n16 * n17) = n7)) → False) → (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n16 * n18)) = (n7 + (n16 * n19)))))) → (n15 = (Nat.succ 0))) ∧ (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n16 * n18)) = (n7 + (n16 * n19)))))) → False) → (n15 = (Nat.succ (Nat.succ 0))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n15))))))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n9)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n6)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ ((∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n2)))) ∧ (∃ n17 : Nat, (n1 = ((n17 * (Nat.succ ((Nat.succ n13) * n2))) + n16)))) ∧ (((∃ n17 : Nat, ((n16 * n17) = n0)) → (n15 = 0)) ∧ (((∃ n17 : Nat, ((n16 * n17) = n0)) → False) → (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n16 * n18)) = (n0 + (n16 * n19)))))) → (n15 = (Nat.succ 0))) ∧ (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n16 * n18)) = (n0 + (n16 * n19)))))) → False) → (n15 = (Nat.succ (Nat.succ 0))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n15))))))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0)))) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n11) + n13) = n7))))) ∧ (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0)))) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n12) + n13) = n0))))) ∧ (((∃ n13 : Nat, ((n11 * n12) = (n13 + n13))) → (n10 = (Nat.succ 0))) ∧ (((∃ n13 : Nat, ((n11 * n12) = (n13 + n13))) → False) → (n10 = (Nat.succ (Nat.succ 0))))))))) → (∃ n11 : Nat, (∃ n12 : Nat, ((n8 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) = ((n10 * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12))))))))))))))))))))))))) :=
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
