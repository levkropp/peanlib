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
v n11
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n12
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
* 13 11
+ 5 27
v n10
v n7
+ 29 30
* 13 3
+ 31 32
= 28 33
imp 34 7
all 35
imp 36 7
imp 37 7
all 38
imp 39 7
v n9
+ 41 27
v n8
v n6
+ 43 44
+ 45 32
= 42 46
imp 47 7
all 48
imp 49 7
imp 50 7
all 51
imp 52 7
* 5 41
* 29 43
+ 54 55
+ 56 27
* 5 43
* 29 41
+ 58 59
v n5
+ 60 61
+ 62 32
= 57 63
imp 64 7
all 65
imp 66 7
imp 67 7
all 68
imp 69 7
* 5 3
= 71 44
imp 72 7
all 73
imp 74 7
v n2
= 76 0
imp 75 77
imp 75 7
* 76 76
v n13
* 81 11
+ 80 82
* 81 3
+ 43 84
= 83 85
imp 86 7
all 87
imp 88 7
imp 89 7
all 90
imp 91 7
imp 92 7
all 93
imp 94 7
= 76 1
imp 95 96
imp 95 7
= 76 2
imp 98 99
imp 100 7
imp 97 101
imp 102 7
imp 79 103
imp 104 7
imp 78 105
imp 106 7
= 71 61
imp 108 7
all 109
imp 110 7
= 11 0
imp 111 112
imp 111 7
+ 30 84
= 83 115
imp 116 7
all 117
imp 118 7
imp 119 7
all 120
imp 121 7
imp 122 7
all 123
imp 124 7
= 11 1
imp 125 126
imp 125 7
= 11 2
imp 128 129
imp 130 7
imp 127 131
imp 132 7
imp 114 133
imp 134 7
imp 113 135
imp 136 7
v n4
= 71 138
imp 139 7
all 140
imp 141 7
= 3 0
imp 142 143
imp 142 7
+ 44 84
= 83 146
imp 147 7
all 148
imp 149 7
imp 150 7
all 151
imp 152 7
imp 153 7
all 154
imp 155 7
imp 156 18
imp 156 7
= 3 2
imp 158 159
imp 160 7
imp 157 161
imp 162 7
imp 145 163
imp 164 7
imp 144 165
imp 166 7
s 2
* 168 11
+ 76 169
v n3
* 138 171
* 168 3
+ 172 173
= 170 174
imp 175 7
all 176
imp 177 7
imp 178 7
all 179
imp 180 7
imp 167 181
imp 137 182
imp 107 183
imp 70 184
imp 53 185
imp 40 186
imp 26 187
all 188
all 189
all 190
all 191
all 192
all 193
all 194
all 195
all 196
all 197
all 198
* 171 3
= 200 76
imp 201 7
all 202
imp 203 7
imp 204 143
imp 204 7
* 61 11
+ 80 207
* 61 3
+ 138 209
= 208 210
imp 211 7
all 212
imp 213 7
imp 214 7
all 215
imp 216 7
imp 217 7
all 218
imp 219 7
imp 220 18
imp 220 7
imp 222 159
imp 223 7
imp 221 224
imp 225 7
imp 206 226
imp 227 7
imp 205 228
imp 229 7
imp 143 204
imp 205 7
imp 231 232
imp 233 7
imp 230 234
all 235
all 236
all 237
* 44 11
+ 61 239
* 44 3
+ 138 241
= 240 242
imp 243 7
all 244
imp 245 7
imp 246 7
all 247
imp 248 7
= 209 138
imp 250 7
all 251
imp 252 7
imp 253 112
imp 253 7
* 30 11
+ 80 256
* 30 3
+ 44 258
= 257 259
imp 260 7
all 261
imp 262 7
imp 263 7
all 264
imp 265 7
imp 266 7
all 267
imp 268 7
imp 269 126
imp 269 7
imp 271 129
imp 272 7
imp 270 273
imp 274 7
imp 255 275
imp 276 7
imp 254 277
imp 278 7
= 209 171
imp 280 7
all 281
imp 282 7
imp 283 143
imp 283 7
+ 61 258
= 257 286
imp 287 7
all 288
imp 289 7
imp 290 7
all 291
imp 292 7
imp 293 7
all 294
imp 295 7
imp 296 18
imp 296 7
imp 298 159
imp 299 7
imp 297 300
imp 301 7
imp 285 302
imp 303 7
imp 284 304
imp 305 7
= 11 3
imp 306 307
imp 279 308
imp 249 309
all 310
all 311
all 312
all 313
all 314
imp 315 7
imp 238 316
imp 317 7
imp 318 7
imp 199 319
imp 320 7
s 76
+ 322 3
= 323 44
imp 324 7
all 325
imp 326 7
s 11
+ 328 3
* 322 30
s 330
= 329 331
imp 332 7
all 333
imp 334 7
* 3 331
+ 336 11
= 43 337
imp 338 7
all 339
imp 340 7
imp 341 7
imp 335 342
imp 343 7
= 4 11
imp 345 7
all 346
imp 347 7
= 12 76
imp 349 7
all 350
imp 351 7
= 3 11
imp 19 353
imp 352 354
all 355
imp 356 7
imp 348 357
imp 358 7
imp 344 359
imp 327 360
all 361
all 362
* 1 11
s 364
= 4 365
imp 366 7
all 367
imp 368 7
* 3 365
+ 370 1
= 76 371
imp 372 7
all 373
imp 374 7
imp 375 7
imp 369 376
imp 377 7
s 61
+ 379 3
s 44
* 381 11
s 382
= 380 383
imp 384 7
all 385
imp 386 7
* 3 383
+ 388 61
= 76 389
imp 390 7
all 391
imp 392 7
imp 393 7
imp 387 394
imp 395 7
= 329 30
imp 397 7
all 398
imp 399 7
s 171
* 401 138
s 402
= 323 403
imp 404 7
all 405
imp 406 7
* 3 403
+ 408 76
= 61 409
imp 410 7
all 411
imp 412 7
imp 413 7
imp 407 414
imp 415 7
s 138
* 417 5
s 418
= 329 419
imp 420 7
all 421
imp 422 7
* 3 419
+ 424 11
= 13 425
imp 426 7
all 427
imp 428 7
imp 429 7
imp 423 430
imp 431 7
imp 143 112
imp 143 7
v n18
* 171 11
+ 435 436
v n17
+ 438 76
+ 439 200
= 437 440
imp 441 7
all 442
imp 443 7
imp 444 7
all 445
imp 446 7
* 76 3
= 448 11
imp 449 7
all 450
imp 451 7
imp 452 77
imp 452 7
* 138 11
+ 80 455
* 138 3
+ 171 457
= 456 458
imp 459 7
all 460
imp 461 7
imp 462 7
all 463
imp 464 7
imp 465 7
all 466
imp 467 7
imp 468 96
imp 468 7
imp 470 99
imp 471 7
imp 469 472
imp 473 7
imp 454 474
imp 475 7
imp 453 476
imp 477 7
imp 478 7
imp 447 479
imp 480 7
imp 481 7
all 482
imp 483 7
imp 434 484
imp 485 7
imp 433 486
imp 487 7
imp 488 7
imp 432 489
imp 490 7
imp 491 7
all 492
imp 493 7
* 76 11
s 495
+ 496 3
s 401
* 498 138
s 499
= 497 500
imp 501 7
all 502
imp 503 7
* 3 500
+ 505 495
= 61 506
imp 507 7
all 508
imp 509 7
imp 510 7
imp 504 511
imp 512 7
imp 513 7
imp 494 514
imp 515 7
imp 516 7
imp 416 517
imp 518 7
imp 519 7
all 520
imp 521 7
imp 522 7
all 523
imp 524 7
imp 400 525
all 526
imp 527 7
imp 396 528
imp 529 7
imp 530 7
imp 378 531
imp 532 7
imp 533 7
all 534
imp 535 7
imp 536 7
all 537
imp 538 7
+ 417 3
= 540 383
imp 541 7
all 542
imp 543 7
+ 388 138
= 76 545
imp 546 7
all 547
imp 548 7
imp 549 7
imp 544 550
imp 551 7
v n16
+ 553 436
v n15
+ 555 76
+ 556 200
= 554 557
imp 558 7
all 559
imp 560 7
imp 561 7
all 562
imp 563 7
imp 564 479
imp 565 7
imp 566 7
all 567
imp 568 7
imp 434 569
imp 570 7
imp 433 571
imp 572 7
imp 573 7
imp 432 574
imp 575 7
imp 576 7
all 577
imp 578 7
imp 579 514
imp 580 7
imp 581 7
imp 416 582
imp 583 7
imp 584 7
all 585
imp 586 7
imp 587 7
all 588
imp 589 7
imp 400 590
all 591
imp 592 7
imp 552 593
imp 594 7
imp 595 7
imp 378 596
imp 597 7
imp 598 7
all 599
imp 600 7
imp 601 7
all 602
imp 603 7
+ 401 3
= 605 383
imp 606 7
all 607
imp 608 7
+ 388 171
= 76 610
imp 611 7
all 612
imp 613 7
imp 614 7
imp 609 615
imp 616 7
* 435 553
* 438 555
+ 618 619
+ 620 436
* 435 555
* 438 553
+ 622 623
+ 624 76
+ 625 200
= 621 626
imp 627 7
all 628
imp 629 7
imp 630 7
all 631
imp 632 7
imp 633 479
imp 634 7
imp 635 7
all 636
imp 637 7
imp 434 638
imp 639 7
imp 433 640
imp 641 7
imp 642 7
imp 432 643
imp 644 7
imp 645 7
all 646
imp 647 7
imp 648 514
imp 649 7
imp 650 7
imp 416 651
imp 652 7
imp 653 7
all 654
imp 655 7
imp 656 7
all 657
imp 658 7
imp 400 659
all 660
imp 661 7
imp 617 662
imp 663 7
imp 664 7
imp 378 665
imp 666 7
imp 667 7
all 668
imp 669 7
imp 670 7
all 671
imp 672 7
imp 673 181
imp 604 674
imp 539 675
imp 363 676
all 677
all 678
all 679
all 680
imp 321 681
all 682
all 683
all 684
all 685
all 686
all 687"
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
* 51 1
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
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 8 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 2 5
imp 91 86
all 92
imp 93 86
all 94
= 8 6
imp 96 86
all 97
imp 98 86
all 99
= 5 1
= 25 5
imp 102 86
all 103
imp 104 86
imp 101 105
all 106
all 107
v n3
+ 109 1
= 110 17
imp 111 86
all 112
imp 113 86
= 110 5
imp 115 86
all 116
imp 117 86
imp 105 118
imp 114 119
all 120
all 121
all 122
v n4
+ 124 1
= 125 109
imp 126 86
all 127
imp 128 86
+ 124 17
+ 130 1
+ 109 5
= 131 132
imp 133 86
all 134
imp 135 86
imp 105 136
imp 129 137
all 138
all 139
all 140
all 141
* 124 17
+ 143 1
* 109 5
= 144 145
imp 146 86
all 147
imp 148 86
imp 105 149
imp 129 150
all 151
all 152
all 153
all 154
s 17
+ 156 1
= 157 6
imp 158 86
all 159
imp 160 86
imp 105 161
all 162
all 163
= 7 5
imp 165 86
all 166
imp 167 86
imp 168 86
all 169
= 1 0
imp 171 86
s 1
= 5 173
imp 174 86
all 175
imp 176 86
imp 172 177
all 178
imp 105 86
= 8 17
imp 181 86
all 182
imp 183 86
imp 180 184
all 185
all 186
imp 101 86
= 157 5
imp 189 86
all 190
imp 191 86
imp 188 192
imp 105 193
all 194
all 195
imp 184 101
imp 105 197
all 198
all 199
= 7 17
imp 201 86
all 202
imp 203 86
imp 180 204
all 205
all 206
s 124
+ 208 1
v n5
s 210
= 209 211
imp 212 86
all 213
imp 214 86
* 208 5
+ 216 109
= 217 210
* 208 1
+ 219 17
= 220 210
imp 221 184
imp 218 222
imp 215 223
all 224
all 225
all 226
all 227
all 228
all 229
s 109
= 157 231
imp 232 86
all 233
imp 234 86
* 231 1
+ 236 17
= 237 124
imp 238 86
all 239
imp 240 86
imp 241 86
imp 235 242
imp 243 86
= 7 231
imp 245 86
all 246
imp 247 86
+ 236 5
= 249 124
imp 250 86
all 251
imp 252 86
imp 253 86
imp 248 254
imp 255 86
imp 256 101
imp 244 257
all 258
all 259
all 260
all 261
* 156 109
s 263
= 7 264
imp 265 86
all 266
imp 267 86
* 1 264
+ 269 5
= 124 270
imp 271 86
all 272
imp 273 86
imp 274 86
imp 268 275
imp 276 86
* 264 1
+ 278 5
= 279 124
imp 280 86
all 281
imp 282 86
imp 283 86
imp 268 284
imp 285 86
imp 277 286
all 287
all 288
all 289
all 290
* 231 124
s 292
= 157 293
imp 294 86
all 295
imp 296 86
* 1 293
+ 298 17
= 210 299
imp 300 86
all 301
imp 302 86
imp 303 86
imp 297 304
imp 305 86
= 7 293
imp 307 86
all 308
imp 309 86
+ 298 5
= 210 311
imp 312 86
all 313
imp 314 86
imp 315 86
imp 310 316
imp 317 86
imp 318 101
imp 306 319
all 320
all 321
all 322
all 323
all 324
s 51
+ 326 1
* 51 5
s 328
= 327 329
imp 330 86
all 331
imp 332 86
* 1 329
+ 334 51
= 17 335
imp 336 86
all 337
imp 338 86
imp 339 86
imp 333 340
imp 341 86
+ 231 1
= 343 329
imp 344 86
all 345
imp 346 86
+ 334 109
= 17 348
imp 349 86
all 350
imp 351 86
imp 352 86
imp 347 353
imp 354 86
= 7 0
imp 356 86
all 357
imp 358 86
v n8
* 208 360
s 361
= 7 362
imp 363 86
all 364
imp 365 86
v n9
* 1 362
+ 368 5
= 367 369
imp 370 86
all 371
imp 372 86
imp 373 86
imp 366 374
imp 375 86
= 5 0
imp 171 377
v n13
+ 379 145
v n12
+ 381 17
* 109 1
+ 382 383
= 380 384
imp 385 86
all 386
imp 387 86
imp 388 86
all 389
imp 390 86
= 67 5
imp 392 86
all 393
imp 394 86
= 17 0
imp 395 396
imp 395 86
* 17 17
* 124 5
+ 399 400
* 124 1
+ 109 402
= 401 403
imp 404 86
all 405
imp 406 86
imp 407 86
all 408
imp 409 86
imp 410 86
all 411
imp 412 86
= 17 51
imp 413 414
imp 413 86
= 17 326
imp 416 417
imp 418 86
imp 415 419
imp 420 86
imp 398 421
imp 422 86
imp 397 423
imp 424 86
imp 425 86
imp 391 426
imp 427 86
imp 428 86
all 429
imp 430 86
imp 172 431
imp 432 86
imp 378 433
imp 434 86
imp 435 86
imp 376 436
imp 437 86
imp 438 86
all 439
imp 440 86
s 66
+ 442 1
s 231
* 444 124
s 445
= 443 446
imp 447 86
all 448
imp 449 86
* 1 446
+ 451 66
= 210 452
imp 453 86
all 454
imp 455 86
imp 456 86
imp 450 457
imp 458 86
imp 459 86
imp 441 460
imp 461 86
imp 462 86
imp 306 463
imp 464 86
imp 465 86
all 466
imp 467 86
imp 468 86
all 469
imp 470 86
imp 359 471
all 472
imp 473 86
imp 355 474
imp 475 86
imp 476 86
imp 342 477
imp 478 86
imp 479 86
all 480
imp 481 86
imp 482 86
all 483
imp 484 86
= 1 51
imp 485 486
all 487
all 488
all 489
all 490
all 491
s 208
* 493 5
s 494
= 343 495
imp 496 86
all 497
imp 498 86
* 1 495
+ 500 109
= 17 501
imp 502 86
all 503
imp 504 86
imp 505 86
imp 499 506
imp 507 86
= 7 211
imp 509 86
all 510
imp 511 86
* 208 367
s 513
= 7 514
imp 515 86
all 516
imp 517 86
v n10
* 1 514
+ 520 5
= 519 521
imp 522 86
all 523
imp 524 86
imp 525 86
imp 518 526
imp 527 86
v n14
+ 529 145
+ 379 17
+ 531 383
= 530 532
imp 533 86
all 534
imp 535 86
imp 536 86
all 537
imp 538 86
imp 539 426
imp 540 86
imp 541 86
all 542
imp 543 86
imp 172 544
imp 545 86
imp 378 546
imp 547 86
imp 548 86
imp 528 549
imp 550 86
imp 551 86
all 552
imp 553 86
imp 554 460
imp 555 86
imp 556 86
imp 306 557
imp 558 86
imp 559 86
all 560
imp 561 86
imp 562 86
all 563
imp 564 86
imp 512 565
all 566
imp 567 86
imp 508 568
imp 569 86
imp 570 86
imp 342 571
imp 572 86
imp 573 86
all 574
imp 575 86
imp 576 86
all 577
imp 578 86
v n6
s 580
* 581 5
s 582
= 209 583
imp 584 86
all 585
imp 586 86
* 1 583
+ 588 124
= 17 589
imp 590 86
all 591
imp 592 86
imp 593 86
imp 587 594
imp 595 86
v n7
= 7 597
imp 598 86
all 599
imp 600 86
v n11
* 208 602
s 603
= 7 604
imp 605 86
all 606
imp 607 86
* 1 604
+ 609 5
= 381 610
imp 611 86
all 612
imp 613 86
imp 614 86
imp 608 615
imp 616 86
v n16
+ 618 145
v n15
+ 620 17
+ 621 383
= 619 622
imp 623 86
all 624
imp 625 86
imp 626 86
all 627
imp 628 86
imp 629 426
imp 630 86
imp 631 86
all 632
imp 633 86
imp 172 634
imp 635 86
imp 378 636
imp 637 86
imp 638 86
imp 617 639
imp 640 86
imp 641 86
all 642
imp 643 86
imp 644 460
imp 645 86
imp 646 86
imp 306 647
imp 648 86
imp 649 86
all 650
imp 651 86
imp 652 86
all 653
imp 654 86
imp 601 655
all 656
imp 657 86
imp 596 658
imp 659 86
imp 660 86
imp 342 661
imp 662 86
imp 663 86
all 664
imp 665 86
imp 666 86
all 667
imp 668 86
* 211 580
s 670
= 7 671
imp 672 86
all 673
imp 674 86
* 1 671
+ 676 5
= 597 677
imp 678 86
all 679
imp 680 86
imp 681 86
imp 675 682
imp 683 86
+ 602 145
+ 519 17
+ 686 383
= 685 687
imp 688 86
all 689
imp 690 86
imp 691 86
all 692
imp 693 86
imp 694 426
imp 695 86
imp 696 86
all 697
imp 698 86
imp 172 699
imp 700 86
imp 378 701
imp 702 86
imp 703 86
imp 684 704
imp 705 86
imp 706 86
all 707
imp 708 86
= 17 56
imp 710 86
imp 709 711
imp 712 86
imp 713 86
imp 669 714
imp 715 86
imp 716 86
all 717
imp 718 86
imp 719 86
all 720
imp 721 86
imp 579 722
all 723
all 724
all 725
all 726
all 727
all 728
* 210 5
+ 124 730
* 210 1
+ 109 732
= 731 733
imp 734 86
all 735
imp 736 86
imp 737 86
all 738
imp 739 86
+ 109 730
+ 17 732
= 741 742
imp 743 86
all 744
imp 745 86
imp 746 86
all 747
imp 748 86
= 731 742
imp 750 86
all 751
imp 752 86
imp 753 86
all 754
imp 755 86
imp 749 756
imp 740 757
all 758
all 759
all 760
all 761
+ 143 730
* 109 17
+ 764 732
= 763 765
imp 766 86
all 767
imp 768 86
imp 769 86
all 770
imp 771 86
imp 740 772
all 773
all 774
all 775
all 776
* 17 124
+ 778 730
* 17 109
+ 780 732
= 779 781
imp 782 86
all 783
imp 784 86
imp 785 86
all 786
imp 787 86
imp 740 788
all 789
all 790
all 791
all 792
* 580 5
+ 210 794
* 580 1
+ 124 796
= 795 797
imp 798 86
all 799
imp 800 86
imp 801 86
all 802
imp 803 86
+ 109 794
+ 17 796
= 805 806
imp 807 86
all 808
imp 809 86
imp 810 86
all 811
imp 812 86
* 210 109
+ 814 794
+ 143 796
= 815 816
imp 817 86
all 818
imp 819 86
imp 820 86
all 821
imp 822 86
imp 813 823
imp 804 824
all 825
all 826
all 827
all 828
all 829
* 156 124
s 831
= 7 832
imp 833 86
all 834
imp 835 86
* 1 832
+ 837 5
= 210 838
imp 839 86
all 840
imp 841 86
imp 842 86
imp 836 843
imp 844 86
= 327 5
imp 846 86
all 847
imp 848 86
= 56 17
imp 850 86
all 851
imp 852 86
imp 486 86
= 1 5
imp 854 855
imp 853 856
all 857
imp 858 86
imp 849 859
imp 860 86
imp 845 861
imp 235 862
all 863
all 864
= 157 109
imp 866 86
all 867
imp 868 86
imp 869 862
all 870
all 871
imp 865 872
all 873
all 874
all 875
+ 51 1
= 877 5
imp 878 86
all 879
imp 880 86
imp 861 881
all 882
= 327 602
imp 884 86
all 885
imp 886 86
= 56 381
imp 888 86
all 889
imp 890 86
= 1 602
imp 854 892
imp 891 893
all 894
imp 895 86
imp 887 896
imp 897 86
* 381 5
+ 602 899
+ 519 597
* 381 1
+ 901 902
= 900 903
imp 904 86
all 905
imp 906 86
imp 907 86
all 908
imp 909 86
+ 367 899
+ 360 580
+ 912 902
= 911 913
imp 914 86
all 915
imp 916 86
imp 917 86
all 918
imp 919 86
* 602 367
* 519 360
+ 921 922
+ 923 899
* 602 360
* 519 367
+ 925 926
+ 927 210
+ 928 902
= 924 929
imp 930 86
all 931
imp 932 86
imp 933 86
all 934
imp 935 86
* 602 1
= 937 580
imp 938 86
all 939
imp 940 86
imp 941 396
imp 941 86
* 379 5
+ 399 944
* 379 1
+ 360 946
= 945 947
imp 948 86
all 949
imp 950 86
imp 951 86
all 952
imp 953 86
imp 954 86
all 955
imp 956 86
imp 957 414
imp 957 86
imp 959 417
imp 960 86
imp 958 961
imp 962 86
imp 943 963
imp 964 86
imp 942 965
imp 966 86
= 937 210
imp 968 86
all 969
imp 970 86
imp 971 377
imp 971 86
+ 597 946
= 945 974
imp 975 86
all 976
imp 977 86
imp 978 86
all 979
imp 980 86
imp 981 86
all 982
imp 983 86
= 5 51
imp 984 985
imp 984 86
= 5 326
imp 987 988
imp 989 86
imp 986 990
imp 991 86
imp 973 992
imp 993 86
imp 972 994
imp 995 86
= 937 124
imp 997 86
all 998
imp 999 86
imp 1000 171
imp 1000 86
+ 580 946
= 945 1003
imp 1004 86
all 1005
imp 1006 86
imp 1007 86
all 1008
imp 1009 86
imp 1010 86
all 1011
imp 1012 86
imp 1013 486
imp 1013 86
= 1 326
imp 1015 1016
imp 1017 86
imp 1014 1018
imp 1019 86
imp 1002 1020
imp 1021 86
imp 1001 1022
imp 1023 86
s 326
* 1025 5
+ 17 1026
* 124 109
* 1025 1
+ 1028 1029
= 1027 1030
imp 1031 86
all 1032
imp 1033 86
imp 1034 86
all 1035
imp 1036 86
imp 1024 1037
imp 996 1038
imp 967 1039
imp 936 1040
imp 920 1041
imp 910 1042
imp 898 1043
all 1044
all 1045
all 1046
all 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
= 383 17
imp 1056 86
all 1057
imp 1058 86
imp 1059 171
imp 1059 86
+ 399 730
+ 124 732
= 1062 1063
imp 1064 86
all 1065
imp 1066 86
imp 1067 86
all 1068
imp 1069 86
imp 1070 86
all 1071
imp 1072 86
imp 1073 486
imp 1073 86
imp 1075 1016
imp 1076 86
imp 1074 1077
imp 1078 86
imp 1061 1079
imp 1080 86
imp 1060 1081
imp 1082 86
imp 171 1059
imp 1060 86
imp 1084 1085
imp 1086 86
imp 1083 1087
all 1088
all 1089
all 1090
= 732 124
imp 1092 86
all 1093
imp 1094 86
imp 1095 377
imp 1095 86
* 597 5
+ 399 1098
* 597 1
+ 580 1100
= 1099 1101
imp 1102 86
all 1103
imp 1104 86
imp 1105 86
all 1106
imp 1107 86
imp 1108 86
all 1109
imp 1110 86
imp 1111 985
imp 1111 86
imp 1113 988
imp 1114 86
imp 1112 1115
imp 1116 86
imp 1097 1117
imp 1118 86
imp 1096 1119
imp 1120 86
= 732 109
imp 1122 86
all 1123
imp 1124 86
imp 1125 171
imp 1125 86
+ 210 1100
= 1099 1128
imp 1129 86
all 1130
imp 1131 86
imp 1132 86
all 1133
imp 1134 86
imp 1135 86
all 1136
imp 1137 86
imp 1138 486
imp 1138 86
imp 1140 1016
imp 1141 86
imp 1139 1142
imp 1143 86
imp 1127 1144
imp 1145 86
imp 1126 1146
imp 1147 86
imp 1148 101
imp 1121 1149
imp 804 1150
all 1151
all 1152
all 1153
all 1154
all 1155
imp 1156 86
imp 1091 1157
imp 1158 86
imp 1159 86
imp 1055 1160
imp 1161 86
= 327 360
imp 1163 86
all 1164
imp 1165 86
= 56 367
imp 1167 86
all 1168
imp 1169 86
= 1 360
imp 854 1171
imp 1170 1172
all 1173
imp 1174 86
imp 1166 1175
imp 1176 86
= 597 0
imp 1178 396
imp 1178 86
* 519 5
+ 367 1181
+ 360 17
* 519 1
+ 1183 1184
= 1182 1185
imp 1186 86
all 1187
imp 1188 86
imp 1189 86
all 1190
imp 1191 86
* 367 1
= 1193 5
imp 1194 86
all 1195
imp 1196 86
= 109 0
imp 1197 1198
imp 1197 86
* 602 5
+ 399 1201
+ 109 937
= 1202 1203
imp 1204 86
all 1205
imp 1206 86
imp 1207 86
all 1208
imp 1209 86
imp 1210 86
all 1211
imp 1212 86
= 109 51
imp 1213 1214
imp 1213 86
= 109 326
imp 1216 1217
imp 1218 86
imp 1215 1219
imp 1220 86
imp 1200 1221
imp 1222 86
imp 1199 1223
imp 1224 86
imp 1225 86
imp 1192 1226
imp 1227 86
imp 1228 86
all 1229
imp 1230 86
imp 1180 1231
imp 1232 86
imp 1179 1233
imp 1234 86
imp 1178 377
+ 597 1181
+ 580 17
+ 1238 1184
= 1237 1239
imp 1240 86
all 1241
imp 1242 86
imp 1243 86
all 1244
imp 1245 86
imp 1197 396
imp 1213 414
imp 1216 417
imp 1249 86
imp 1248 1250
imp 1251 86
imp 1200 1252
imp 1253 86
imp 1247 1254
imp 1255 86
imp 1256 86
imp 1246 1257
imp 1258 86
imp 1259 86
all 1260
imp 1261 86
imp 1180 1262
imp 1263 86
imp 1236 1264
imp 1265 86
imp 1178 171
* 367 597
* 360 580
+ 1268 1269
+ 1270 1181
* 367 580
* 360 597
+ 1272 1273
+ 1274 17
+ 1275 1184
= 1271 1276
imp 1277 86
all 1278
imp 1279 86
imp 1280 86
all 1281
imp 1282 86
imp 1197 377
imp 1213 985
imp 1216 988
imp 1286 86
imp 1285 1287
imp 1288 86
imp 1200 1289
imp 1290 86
imp 1284 1291
imp 1292 86
imp 1293 86
imp 1283 1294
imp 1295 86
imp 1296 86
all 1297
imp 1298 86
imp 1180 1299
imp 1300 86
imp 1267 1301
imp 1302 86
imp 1303 1037
imp 1266 1304
imp 1235 1305
imp 1177 1306
imp 1162 1307
all 1308
all 1309
all 1310
all 1311
all 1312
all 1313
all 1314
all 1315
= 157 580
imp 1317 86
all 1318
imp 1319 86
* 156 597
s 1321
= 7 1322
imp 1323 86
all 1324
imp 1325 86
* 1 1322
+ 1327 5
= 360 1328
imp 1329 86
all 1330
imp 1331 86
imp 1332 86
imp 1326 1333
imp 1334 86
imp 1335 861
imp 1320 1336
all 1337
all 1338
+ 211 1
= 1340 583
imp 1341 86
all 1342
imp 1343 86
+ 588 210
= 17 1345
imp 1346 86
all 1347
imp 1348 86
imp 1349 86
imp 1344 1350
imp 1351 86
v n18
+ 1353 145
v n17
+ 1355 17
+ 1356 383
= 1354 1357
imp 1358 86
all 1359
imp 1360 86
imp 1361 86
all 1362
imp 1363 86
imp 1364 426
imp 1365 86
imp 1366 86
all 1367
imp 1368 86
imp 172 1369
imp 1370 86
imp 378 1371
imp 1372 86
imp 1373 86
imp 617 1374
imp 1375 86
imp 1376 86
all 1377
imp 1378 86
imp 1379 460
imp 1380 86
imp 1381 86
imp 306 1382
imp 1383 86
imp 1384 86
all 1385
imp 1386 86
imp 1387 86
all 1388
imp 1389 86
imp 601 1390
all 1391
imp 1392 86
imp 1352 1393
imp 1394 86
imp 1395 86
imp 342 1396
imp 1397 86
imp 1398 86
all 1399
imp 1400 86
imp 1401 86
all 1402
imp 1403 86
= 343 583
imp 1405 86
all 1406
imp 1407 86
+ 588 109
= 17 1409
imp 1410 86
all 1411
imp 1412 86
imp 1413 86
imp 1408 1414
imp 1415 86
* 1353 618
* 1355 620
+ 1417 1418
+ 1419 145
* 1353 620
* 1355 618
+ 1421 1422
+ 1423 17
+ 1424 383
= 1420 1425
imp 1426 86
all 1427
imp 1428 86
imp 1429 86
all 1430
imp 1431 86
imp 1432 426
imp 1433 86
imp 1434 86
all 1435
imp 1436 86
imp 172 1437
imp 1438 86
imp 378 1439
imp 1440 86
imp 1441 86
imp 617 1442
imp 1443 86
imp 1444 86
all 1445
imp 1446 86
imp 1447 460
imp 1448 86
imp 1449 86
imp 306 1450
imp 1451 86
imp 1452 86
all 1453
imp 1454 86
imp 1455 86
all 1456
imp 1457 86
imp 601 1458
all 1459
imp 1460 86
imp 1416 1461
imp 1462 86
imp 1463 86
imp 342 1464
imp 1465 86
imp 1466 86
all 1467
imp 1468 86
imp 1469 86
all 1470
imp 1471 86
imp 1472 1037
imp 669 1473
imp 1404 1474
imp 1339 1475
all 1476
all 1477
all 1478
= 157 581
imp 1480 86
all 1481
imp 1482 86
imp 1483 1336
all 1484
all 1485
s 581
* 1487 5
s 1488
= 1340 1489
imp 1490 86
all 1491
imp 1492 86
* 1 1489
+ 1494 210
= 17 1495
imp 1496 86
all 1497
imp 1498 86
imp 1499 86
imp 1493 1500
imp 1501 86
s 597
= 7 1503
imp 1504 86
all 1505
imp 1506 86
imp 1507 1390
all 1508
imp 1509 86
imp 1502 1510
imp 1511 86
imp 1512 86
imp 342 1513
imp 1514 86
imp 1515 86
all 1516
imp 1517 86
imp 1518 86
all 1519
imp 1520 86
= 209 1489
imp 1522 86
all 1523
imp 1524 86
+ 1494 124
= 17 1526
imp 1527 86
all 1528
imp 1529 86
imp 1530 86
imp 1525 1531
imp 1532 86
imp 1507 655
all 1534
imp 1535 86
imp 1533 1536
imp 1537 86
imp 1538 86
imp 342 1539
imp 1540 86
imp 1541 86
all 1542
imp 1543 86
imp 1544 86
all 1545
imp 1546 86
= 343 1489
imp 1548 86
all 1549
imp 1550 86
+ 1494 109
= 17 1552
imp 1553 86
all 1554
imp 1555 86
imp 1556 86
imp 1551 1557
imp 1558 86
imp 1507 1458
all 1560
imp 1561 86
imp 1559 1562
imp 1563 86
imp 1564 86
imp 342 1565
imp 1566 86
imp 1567 86
all 1568
imp 1569 86
imp 1570 86
all 1571
imp 1572 86
imp 1573 1037
imp 1547 1574
imp 1521 1575
imp 1486 1576
all 1577
all 1578
all 1579
imp 1479 1580
all 1581
= 157 0
imp 1583 86
all 1584
imp 1585 86
* 156 580
s 1587
= 7 1588
imp 1589 86
all 1590
imp 1591 86
* 1 1588
+ 1593 5
= 597 1594
imp 1595 86
all 1596
imp 1597 86
imp 1598 86
imp 1592 1599
imp 1600 86
imp 1601 861
imp 1586 1602
all 1603
all 1604
= 1340 329
imp 1606 86
all 1607
imp 1608 86
+ 334 210
= 17 1610
imp 1611 86
all 1612
imp 1613 86
imp 1614 86
imp 1609 1615
imp 1616 86
* 208 519
s 1618
= 7 1619
imp 1620 86
all 1621
imp 1622 86
* 1 1619
+ 1624 5
= 602 1625
imp 1626 86
all 1627
imp 1628 86
imp 1629 86
imp 1623 1630
imp 1631 86
+ 1355 145
+ 618 17
+ 1634 383
= 1633 1635
imp 1636 86
all 1637
imp 1638 86
imp 1639 86
all 1640
imp 1641 86
imp 1642 426
imp 1643 86
imp 1644 86
all 1645
imp 1646 86
imp 172 1647
imp 1648 86
imp 378 1649
imp 1650 86
imp 1651 86
imp 1632 1652
imp 1653 86
imp 1654 86
all 1655
imp 1656 86
imp 1657 460
imp 1658 86
imp 1659 86
imp 306 1660
imp 1661 86
imp 1662 86
all 1663
imp 1664 86
imp 1665 86
all 1666
imp 1667 86
imp 359 1668
all 1669
imp 1670 86
imp 1617 1671
imp 1672 86
imp 1673 86
imp 342 1674
imp 1675 86
imp 1676 86
all 1677
imp 1678 86
imp 1679 86
all 1680
imp 1681 86
= 209 329
imp 1683 86
all 1684
imp 1685 86
+ 334 124
= 17 1687
imp 1688 86
all 1689
imp 1690 86
imp 1691 86
imp 1686 1692
imp 1693 86
+ 620 145
+ 529 17
+ 1696 383
= 1695 1697
imp 1698 86
all 1699
imp 1700 86
imp 1701 86
all 1702
imp 1703 86
imp 1704 426
imp 1705 86
imp 1706 86
all 1707
imp 1708 86
imp 172 1709
imp 1710 86
imp 378 1711
imp 1712 86
imp 1713 86
imp 1632 1714
imp 1715 86
imp 1716 86
all 1717
imp 1718 86
imp 1719 460
imp 1720 86
imp 1721 86
imp 306 1722
imp 1723 86
imp 1724 86
all 1725
imp 1726 86
imp 1727 86
all 1728
imp 1729 86
imp 359 1730
all 1731
imp 1732 86
imp 1694 1733
imp 1734 86
imp 1735 86
imp 342 1736
imp 1737 86
imp 1738 86
all 1739
imp 1740 86
imp 1741 86
all 1742
imp 1743 86
* 618 529
+ 1418 1745
+ 1746 145
* 1355 529
* 618 620
+ 1748 1749
+ 1750 17
+ 1751 383
= 1747 1752
imp 1753 86
all 1754
imp 1755 86
imp 1756 86
all 1757
imp 1758 86
imp 1759 426
imp 1760 86
imp 1761 86
all 1762
imp 1763 86
imp 172 1764
imp 1765 86
imp 378 1766
imp 1767 86
imp 1768 86
imp 1632 1769
imp 1770 86
imp 1771 86
all 1772
imp 1773 86
imp 1774 460
imp 1775 86
imp 1776 86
imp 306 1777
imp 1778 86
imp 1779 86
all 1780
imp 1781 86
imp 1782 86
all 1783
imp 1784 86
imp 359 1785
all 1786
imp 1787 86
imp 355 1788
imp 1789 86
imp 1790 86
imp 342 1791
imp 1792 86
imp 1793 86
all 1794
imp 1795 86
imp 1796 86
all 1797
imp 1798 86
imp 1799 1037
imp 1744 1800
imp 1682 1801
imp 1605 1802
all 1803
all 1804
all 1805
ind 1479
+ 109 1026
+ 778 1029
= 1808 1809
imp 1810 86
all 1811
imp 1812 86
imp 1813 86
all 1814
imp 1815 86
= 1 109
imp 359 1390
all 1818
imp 1819 86
imp 355 1820
imp 1821 86
imp 1822 86
imp 342 1823
imp 1824 86
imp 1825 86
all 1826
imp 1827 86
imp 1828 86
all 1829
imp 1830 86
imp 1831 486
= 379 369
imp 1833 86
all 1834
imp 1835 86
imp 1836 86
imp 366 1837
imp 1838 86
v n19
+ 1840 145
+ 1353 17
+ 1842 383
= 1841 1843
imp 1844 86
all 1845
imp 1846 86
imp 1847 86
all 1848
imp 1849 86
imp 1850 426
imp 1851 86
imp 1852 86
all 1853
imp 1854 86
imp 172 1855
imp 1856 86
imp 378 1857
imp 1858 86
imp 1859 86
imp 1839 1860
imp 1861 86
imp 1862 86
all 1863
imp 1864 86
imp 1865 460
imp 1866 86
imp 1867 86
imp 306 1868
imp 1869 86
imp 1870 86
all 1871
imp 1872 86
imp 1873 86
all 1874
imp 1875 86
imp 359 1876
all 1877
imp 1878 86
imp 355 1879
imp 1880 86
imp 1881 86
imp 342 1882
imp 1883 86
imp 1884 86
all 1885
imp 1886 86
imp 1887 86
all 1888
imp 1889 86
imp 1890 486
all 1891
v n20
+ 1893 145
+ 1840 17
+ 1895 383
= 1894 1896
imp 1897 86
all 1898
imp 1899 86
imp 1900 86
all 1901
imp 1902 86
imp 1903 426
imp 1904 86
imp 1905 86
all 1906
imp 1907 86
imp 172 1908
imp 1909 86
imp 378 1910
imp 1911 86
imp 1912 86
imp 376 1913
imp 1914 86
imp 1915 86
all 1916
imp 1917 86
imp 1918 460
imp 1919 86
imp 1920 86
imp 306 1921
imp 1922 86
imp 1923 86
all 1924
imp 1925 86
imp 1926 86
all 1927
imp 1928 86
imp 359 1929
all 1930
imp 1931 86
imp 355 1932
imp 1933 86
imp 1934 86
imp 342 1935
imp 1936 86
imp 1937 86
all 1938
imp 1939 86
imp 1940 86
all 1941
imp 1942 86
imp 1943 486
all 1944
all 1945
v n21
+ 1947 145
= 1948 384
imp 1949 86
all 1950
imp 1951 86
imp 1952 86
all 1953
imp 1954 86
imp 1955 426
imp 1956 86
imp 1957 86
all 1958
imp 1959 86
imp 172 1960
imp 1961 86
imp 378 1962
imp 1963 86
imp 1964 86
imp 376 1965
imp 1966 86
imp 1967 86
all 1968
imp 1969 86
imp 1970 460
imp 1971 86
imp 1972 86
imp 306 1973
imp 1974 86
imp 1975 86
all 1976
imp 1977 86
imp 1978 86
all 1979
imp 1980 86
imp 359 1981
all 1982
imp 1983 86
imp 355 1984
imp 1985 86
imp 1986 86
imp 342 1987
imp 1988 86
imp 1989 86
all 1990
imp 1991 86
imp 1992 86
all 1993
imp 1994 86
imp 1995 486
all 1996
all 1997
all 1998
hyp
spec 491 360 2000
spec 1999 597 2001
spec 1946 124 2002
spec 1892 109 2003
spec 1832 17 2004
mp 1682 2005 2000
refl 17
law 2007
subst 1817 17 51 2006 2008
* 51 17
+ 2010 1029
= 1808 2011
imp 2012 86
all 2013
imp 2014 86
imp 2015 86
all 2016
imp 2017 86
= 1 17
imp 359 655
all 2020
imp 2021 86
imp 355 2022
imp 2023 86
imp 2024 86
imp 342 2025
imp 2026 86
imp 2027 86
all 2028
imp 2029 86
imp 2030 86
all 2031
imp 2032 86
imp 2033 486
imp 1839 1652
imp 2035 86
imp 2036 86
all 2037
imp 2038 86
imp 2039 460
imp 2040 86
imp 2041 86
imp 306 2042
imp 2043 86
imp 2044 86
all 2045
imp 2046 86
imp 2047 86
all 2048
imp 2049 86
imp 359 2050
all 2051
imp 2052 86
imp 355 2053
imp 2054 86
imp 2055 86
imp 342 2056
imp 2057 86
imp 2058 86
all 2059
imp 2060 86
imp 2061 86
all 2062
imp 2063 86
imp 2064 486
all 2065
imp 376 1374
imp 2067 86
imp 2068 86
all 2069
imp 2070 86
imp 2071 460
imp 2072 86
imp 2073 86
imp 306 2074
imp 2075 86
imp 2076 86
all 2077
imp 2078 86
imp 2079 86
all 2080
imp 2081 86
imp 359 2082
all 2083
imp 2084 86
imp 355 2085
imp 2086 86
imp 2087 86
imp 342 2088
imp 2089 86
imp 2090 86
all 2091
imp 2092 86
imp 2093 86
all 2094
imp 2095 86
imp 2096 486
all 2097
all 2098
= 1841 384
imp 2100 86
all 2101
imp 2102 86
imp 2103 86
all 2104
imp 2105 86
imp 2106 426
imp 2107 86
imp 2108 86
all 2109
imp 2110 86
imp 172 2111
imp 2112 86
imp 378 2113
imp 2114 86
imp 2115 86
imp 376 2116
imp 2117 86
imp 2118 86
all 2119
imp 2120 86
imp 2121 460
imp 2122 86
imp 2123 86
imp 306 2124
imp 2125 86
imp 2126 86
all 2127
imp 2128 86
imp 2129 86
all 2130
imp 2131 86
imp 359 2132
all 2133
imp 2134 86
imp 355 2135
imp 2136 86
imp 2137 86
imp 342 2138
imp 2139 86
imp 2140 86
all 2141
imp 2142 86
imp 2143 86
all 2144
imp 2145 86
imp 2146 486
all 2147
all 2148
all 2149
spec 491 580 2000
spec 2150 210 2151
spec 2099 124 2152
spec 2066 109 2153
spec 2034 5 2154
mp 1744 2155 2000
refl 5
law 2157
subst 2019 5 51 2156 2158
* 51 51
+ 2160 1029
= 1027 2161
imp 2162 86
all 2163
imp 2164 86
imp 2165 86
all 2166
imp 2167 86
imp 359 1458
all 2169
imp 2170 86
imp 355 2171
imp 2172 86
imp 2173 86
imp 342 2174
imp 2175 86
imp 2176 86
all 2177
imp 2178 86
imp 2179 86
all 2180
imp 2181 86
imp 2182 486
* 1840 1355
+ 2184 1417
+ 2185 145
* 1840 618
* 1353 1355
+ 2187 2188
+ 2189 17
+ 2190 383
= 2186 2191
imp 2192 86
all 2193
imp 2194 86
imp 2195 86
all 2196
imp 2197 86
imp 2198 426
imp 2199 86
imp 2200 86
all 2201
imp 2202 86
imp 172 2203
imp 2204 86
imp 378 2205
imp 2206 86
imp 2207 86
imp 1839 2208
imp 2209 86
imp 2210 86
all 2211
imp 2212 86
imp 2213 460
imp 2214 86
imp 2215 86
imp 306 2216
imp 2217 86
imp 2218 86
all 2219
imp 2220 86
imp 2221 86
all 2222
imp 2223 86
imp 359 2224
all 2225
imp 2226 86
imp 355 2227
imp 2228 86
imp 2229 86
imp 342 2230
imp 2231 86
imp 2232 86
all 2233
imp 2234 86
imp 2235 86
all 2236
imp 2237 86
imp 2238 486
all 2239
* 1893 1353
+ 2241 2184
+ 2242 145
* 1893 1355
* 1840 1353
+ 2244 2245
+ 2246 17
+ 2247 383
= 2243 2248
imp 2249 86
all 2250
imp 2251 86
imp 2252 86
all 2253
imp 2254 86
imp 2255 426
imp 2256 86
imp 2257 86
all 2258
imp 2259 86
imp 172 2260
imp 2261 86
imp 378 2262
imp 2263 86
imp 2264 86
imp 376 2265
imp 2266 86
imp 2267 86
all 2268
imp 2269 86
imp 2270 460
imp 2271 86
imp 2272 86
imp 306 2273
imp 2274 86
imp 2275 86
all 2276
imp 2277 86
imp 2278 86
all 2279
imp 2280 86
imp 359 2281
all 2282
imp 2283 86
imp 355 2284
imp 2285 86
imp 2286 86
imp 342 2287
imp 2288 86
imp 2289 86
all 2290
imp 2291 86
imp 2292 86
all 2293
imp 2294 86
imp 2295 486
all 2296
all 2297
* 1947 1840
+ 2299 2241
+ 2300 145
= 2301 384
imp 2302 86
all 2303
imp 2304 86
imp 2305 86
all 2306
imp 2307 86
imp 2308 426
imp 2309 86
imp 2310 86
all 2311
imp 2312 86
imp 172 2313
imp 2314 86
imp 378 2315
imp 2316 86
imp 2317 86
imp 376 2318
imp 2319 86
imp 2320 86
all 2321
imp 2322 86
imp 2323 460
imp 2324 86
imp 2325 86
imp 306 2326
imp 2327 86
imp 2328 86
all 2329
imp 2330 86
imp 2331 86
all 2332
imp 2333 86
imp 359 2334
all 2335
imp 2336 86
imp 355 2337
imp 2338 86
imp 2339 86
imp 342 2340
imp 2341 86
imp 2342 86
all 2343
imp 2344 86
imp 2345 86
all 2346
imp 2347 86
imp 2348 486
all 2349
all 2350
all 2351
* 360 210
* 597 580
+ 2353 2354
* 597 210
+ 1269 2356
spec 491 2357 2000
spec 2352 2355 2358
spec 2298 124 2359
spec 2240 109 2360
spec 2183 1 2361
mp 1799 2362 2000
refl 1
law 2364
subst 855 1 51 2363 2365
* 1025 0
+ 51 2367
= 2368 2161
imp 2369 86
all 2370
imp 2371 86
+ 51 1026
= 2373 2161
imp 2374 86
all 2375
imp 2376 86
imp 2377 86
spec 2378 0 2000
+ 2160 2367
= 2368 2380
spec 2370 0 2000
= 2368 1
= 1 2380
= 2380 1
+ 51 0
add0 51
law 2387
= 2368 877
= 2367 1
+ 51 51
+ 51 2391
* 2392 0
mul0 2392
law 2394
* 1 0
= 2367 2396
= 1025 1
+ 2391 51
+ 2391 1
+ 51 877
= 2400 2401
+ 51 5
+ 2403 1
+ 51 8
= 2404 2405
all 2406
spec 23 51 2000
spec 2407 51 2408
spec 2402 51 2409
s 2391
= 1 2399
= 2399 1
+ 2391 0
s 2414
= 2415 173
add0 2391
law 2417
refl 2415
law 2419
subst 2416 2414 2391 2418 2420
addS 2391 0
law 2422
subst 2413 2415 2411 2421 2423
refl 2399
law 2425
subst 2412 2399 2411 2424 2426
= 1025 173
= 1 2391
= 2391 1
s 2386
= 2431 173
refl 2431
law 2433
subst 2432 2386 51 2388 2434
addS 51 0
law 2436
subst 2430 2431 326 2435 2437
refl 2391
law 2439
subst 2429 2391 326 2438 2440
refl 1025
law 2442
subst 2428 326 2391 2441 2443
subst 2398 2411 2399 2427 2444
subst 2398 2399 2392 2410 2445
refl 2367
law 2447
subst 2397 1025 2392 2446 2448
subst 2390 2393 0 2395 2449
refl 2368
law 2451
subst 2389 2367 0 2450 2452
+ 1 2367
= 2380 2454
spec 53 51 2000
refl 2380
law 2457
subst 2455 2160 51 2456 2458
subst 2385 2368 2386 2453 2459
subst 2385 2386 51 2388 2460
subst 2384 2380 51 2461 2458
subst 2383 2386 51 2388 2453
subst 2383 51 2380 2462 2463
mp 2381 2382 2464
intro 2465
mp 2372 2379 2466
intro 2467
subst 2168 51 1 2366 2468
subst 2018 51 5 2159 2469
subst 1816 51 17 2009 2470
intro 2471
intro 2472
intro 2473
intro 2474
gen 2475
gen 2476
gen 2477
mp 1806 1807 2478
s 360
* 2480 5
s 2481
= 209 2482
imp 2483 86
all 2484
imp 2485 86
* 1 2482
+ 2487 124
= 17 2488
imp 2489 86
all 2490
imp 2491 86
imp 2492 86
imp 2486 2493
imp 2494 86
= 7 367
imp 2496 86
all 2497
imp 2498 86
* 208 379
s 2500
= 7 2501
imp 2502 86
all 2503
imp 2504 86
* 1 2501
+ 2506 5
= 529 2507
imp 2508 86
all 2509
imp 2510 86
imp 2511 86
imp 2505 2512
imp 2513 86
imp 2514 1913
imp 2515 86
imp 2516 86
all 2517
imp 2518 86
imp 2519 460
imp 2520 86
imp 2521 86
imp 306 2522
imp 2523 86
imp 2524 86
all 2525
imp 2526 86
imp 2527 86
all 2528
imp 2529 86
imp 2499 2530
all 2531
imp 2532 86
imp 2495 2533
imp 2534 86
imp 2535 86
imp 342 2536
imp 2537 86
imp 2538 86
all 2539
imp 2540 86
imp 2541 86
all 2542
imp 2543 86
* 1503 360
s 2545
= 7 2546
imp 2547 86
all 2548
imp 2549 86
* 1 2546
+ 2551 5
= 367 2552
imp 2553 86
all 2554
imp 2555 86
imp 2556 86
imp 2550 2557
imp 2558 86
imp 2559 1714
imp 2560 86
imp 2561 86
all 2562
imp 2563 86
= 124 56
imp 2565 86
imp 2564 2566
imp 2567 86
imp 2568 86
imp 2544 2569
imp 2570 86
imp 2571 86
all 2572
imp 2573 86
imp 2574 86
all 2575
s 1503
* 2577 5
s 2578
= 343 2579
imp 2580 86
all 2581
imp 2582 86
* 1 2579
+ 2584 109
= 17 2585
imp 2586 86
all 2587
imp 2588 86
imp 2589 86
imp 2583 2590
imp 2591 86
= 7 2480
imp 2593 86
all 2594
imp 2595 86
* 208 381
s 2597
= 7 2598
imp 2599 86
all 2600
imp 2601 86
* 1 2598
+ 2603 5
= 379 2604
imp 2605 86
all 2606
imp 2607 86
imp 2608 86
imp 2602 2609
imp 2610 86
imp 2611 1860
imp 2612 86
imp 2613 86
all 2614
imp 2615 86
imp 2616 460
imp 2617 86
imp 2618 86
imp 306 2619
imp 2620 86
imp 2621 86
all 2622
imp 2623 86
imp 2624 86
all 2625
imp 2626 86
imp 2596 2627
all 2628
imp 2629 86
imp 2592 2630
imp 2631 86
imp 2632 86
imp 342 2633
imp 2634 86
imp 2635 86
all 2636
imp 2637 86
imp 2638 86
all 2639
imp 2640 86
s 367
* 2642 5
s 2643
= 209 2644
imp 2645 86
all 2646
imp 2647 86
* 1 2644
+ 2649 124
= 17 2650
imp 2651 86
all 2652
imp 2653 86
imp 2654 86
imp 2648 2655
imp 2656 86
= 7 519
imp 2658 86
all 2659
imp 2660 86
* 208 529
s 2662
= 7 2663
imp 2664 86
all 2665
imp 2666 86
* 1 2663
+ 2668 5
= 620 2669
imp 2670 86
all 2671
imp 2672 86
imp 2673 86
imp 2667 2674
imp 2675 86
+ 1893 17
+ 2677 383
= 1948 2678
imp 2679 86
all 2680
imp 2681 86
imp 2682 86
all 2683
imp 2684 86
imp 2685 426
imp 2686 86
imp 2687 86
all 2688
imp 2689 86
imp 172 2690
imp 2691 86
imp 378 2692
imp 2693 86
imp 2694 86
imp 2676 2695
imp 2696 86
imp 2697 86
all 2698
imp 2699 86
imp 2700 460
imp 2701 86
imp 2702 86
imp 306 2703
imp 2704 86
imp 2705 86
all 2706
imp 2707 86
imp 2708 86
all 2709
imp 2710 86
imp 2661 2711
all 2712
imp 2713 86
imp 2657 2714
imp 2715 86
imp 2716 86
imp 342 2717
imp 2718 86
imp 2719 86
all 2720
imp 2721 86
imp 2722 86
all 2723
imp 2724 86
* 2480 367
s 2726
= 7 2727
imp 2728 86
all 2729
imp 2730 86
* 1 2727
+ 2732 5
= 519 2733
imp 2734 86
all 2735
imp 2736 86
imp 2737 86
imp 2731 2738
imp 2739 86
imp 2740 639
imp 2741 86
imp 2742 86
all 2743
imp 2744 86
imp 2745 711
imp 2746 86
imp 2747 86
imp 2725 2748
imp 2749 86
imp 2750 86
all 2751
imp 2752 86
imp 2753 86
all 2754
imp 2755 86
imp 2641 2756
imp 512 2530
all 2758
imp 2759 86
imp 508 2760
imp 2761 86
imp 2762 86
imp 342 2763
imp 2764 86
imp 2765 86
all 2766
imp 2767 86
imp 2768 86
all 2769
imp 2770 86
* 208 620
s 2772
= 7 2773
imp 2774 86
all 2775
imp 2776 86
* 1 2773
+ 2778 5
= 618 2779
imp 2780 86
all 2781
imp 2782 86
imp 2783 86
imp 2777 2784
imp 2785 86
v n22
+ 2787 145
+ 1947 17
+ 2789 383
= 2788 2790
imp 2791 86
all 2792
imp 2793 86
imp 2794 86
all 2795
imp 2796 86
imp 2797 426
imp 2798 86
imp 2799 86
all 2800
imp 2801 86
imp 172 2802
imp 2803 86
imp 378 2804
imp 2805 86
imp 2806 86
imp 2786 2807
imp 2808 86
imp 2809 86
all 2810
imp 2811 86
imp 2812 460
imp 2813 86
imp 2814 86
imp 306 2815
imp 2816 86
imp 2817 86
all 2818
imp 2819 86
imp 2820 86
all 2821
imp 2822 86
imp 601 2823
all 2824
imp 2825 86
imp 596 2826
imp 2827 86
imp 2828 86
imp 342 2829
imp 2830 86
imp 2831 86
all 2832
imp 2833 86
imp 2834 86
all 2835
imp 2836 86
* 211 519
s 2838
= 7 2839
imp 2840 86
all 2841
imp 2842 86
* 1 2839
+ 2844 5
= 602 2845
imp 2846 86
all 2847
imp 2848 86
imp 2849 86
imp 2843 2850
imp 2851 86
imp 2852 1652
imp 2853 86
imp 2854 86
all 2855
imp 2856 86
imp 2857 711
imp 2858 86
imp 2859 86
imp 2837 2860
imp 2861 86
imp 2862 86
all 2863
imp 2864 86
imp 2865 86
all 2866
imp 2867 86
imp 2771 2868
all 2869
= 620 521
imp 2871 86
all 2872
imp 2873 86
imp 2874 86
imp 518 2875
imp 2876 86
imp 2877 2695
imp 2878 86
imp 2879 86
all 2880
imp 2881 86
imp 2882 460
imp 2883 86
imp 2884 86
imp 306 2885
imp 2886 86
imp 2887 86
all 2888
imp 2889 86
imp 2890 86
all 2891
imp 2892 86
imp 512 2893
all 2894
imp 2895 86
imp 508 2896
imp 2897 86
imp 2898 86
imp 342 2899
imp 2900 86
imp 2901 86
all 2902
imp 2903 86
imp 2904 86
all 2905
imp 2906 86
= 1355 610
imp 2908 86
all 2909
imp 2910 86
imp 2911 86
imp 608 2912
imp 2913 86
v n23
+ 2915 145
+ 2787 17
+ 2917 383
= 2916 2918
imp 2919 86
all 2920
imp 2921 86
imp 2922 86
all 2923
imp 2924 86
imp 2925 426
imp 2926 86
imp 2927 86
all 2928
imp 2929 86
imp 172 2930
imp 2931 86
imp 378 2932
imp 2933 86
imp 2934 86
imp 2914 2935
imp 2936 86
imp 2937 86
all 2938
imp 2939 86
imp 2940 460
imp 2941 86
imp 2942 86
imp 306 2943
imp 2944 86
imp 2945 86
all 2946
imp 2947 86
imp 2948 86
all 2949
imp 2950 86
imp 601 2951
all 2952
imp 2953 86
imp 596 2954
imp 2955 86
imp 2956 86
imp 342 2957
imp 2958 86
imp 2959 86
all 2960
imp 2961 86
imp 2962 86
all 2963
imp 2964 86
= 381 677
imp 2966 86
all 2967
imp 2968 86
imp 2969 86
imp 675 2970
imp 2971 86
imp 2972 1374
imp 2973 86
imp 2974 86
all 2975
imp 2976 86
imp 2977 711
imp 2978 86
imp 2979 86
imp 2965 2980
imp 2981 86
imp 2982 86
all 2983
imp 2984 86
imp 2985 86
all 2986
imp 2987 86
imp 2907 2988
all 2989
all 2990
imp 528 2807
imp 2992 86
imp 2993 86
all 2994
imp 2995 86
imp 2996 460
imp 2997 86
imp 2998 86
imp 306 2999
imp 3000 86
imp 3001 86
all 3002
imp 3003 86
imp 3004 86
all 3005
imp 3006 86
imp 512 3007
all 3008
imp 3009 86
imp 508 3010
imp 3011 86
imp 3012 86
imp 342 3013
imp 3014 86
imp 3015 86
all 3016
imp 3017 86
imp 3018 86
all 3019
imp 3020 86
v n24
+ 3022 145
+ 2915 17
+ 3024 383
= 3023 3025
imp 3026 86
all 3027
imp 3028 86
imp 3029 86
all 3030
imp 3031 86
imp 3032 426
imp 3033 86
imp 3034 86
all 3035
imp 3036 86
imp 172 3037
imp 3038 86
imp 378 3039
imp 3040 86
imp 3041 86
imp 617 3042
imp 3043 86
imp 3044 86
all 3045
imp 3046 86
imp 3047 460
imp 3048 86
imp 3049 86
imp 306 3050
imp 3051 86
imp 3052 86
all 3053
imp 3054 86
imp 3055 86
all 3056
imp 3057 86
imp 601 3058
all 3059
imp 3060 86
imp 596 3061
imp 3062 86
imp 3063 86
imp 342 3064
imp 3065 86
imp 3066 86
all 3067
imp 3068 86
imp 3069 86
all 3070
imp 3071 86
imp 684 1860
imp 3073 86
imp 3074 86
all 3075
imp 3076 86
imp 3077 711
imp 3078 86
imp 3079 86
imp 3072 3080
imp 3081 86
imp 3082 86
all 3083
imp 3084 86
imp 3085 86
all 3086
imp 3087 86
imp 3021 3088
all 3089
all 3090
all 3091
= 2916 532
imp 3093 86
all 3094
imp 3095 86
imp 3096 86
all 3097
imp 3098 86
imp 3099 426
imp 3100 86
imp 3101 86
all 3102
imp 3103 86
imp 172 3104
imp 3105 86
imp 378 3106
imp 3107 86
imp 3108 86
imp 528 3109
imp 3110 86
imp 3111 86
all 3112
imp 3113 86
imp 3114 460
imp 3115 86
imp 3116 86
imp 306 3117
imp 3118 86
imp 3119 86
all 3120
imp 3121 86
imp 3122 86
all 3123
imp 3124 86
imp 512 3125
all 3126
imp 3127 86
imp 508 3128
imp 3129 86
imp 3130 86
imp 342 3131
imp 3132 86
imp 3133 86
all 3134
imp 3135 86
imp 3136 86
all 3137
imp 3138 86
v n25
+ 3140 145
= 3141 622
imp 3142 86
all 3143
imp 3144 86
imp 3145 86
all 3146
imp 3147 86
imp 3148 426
imp 3149 86
imp 3150 86
all 3151
imp 3152 86
imp 172 3153
imp 3154 86
imp 378 3155
imp 3156 86
imp 3157 86
imp 617 3158
imp 3159 86
imp 3160 86
all 3161
imp 3162 86
imp 3163 460
imp 3164 86
imp 3165 86
imp 306 3166
imp 3167 86
imp 3168 86
all 3169
imp 3170 86
imp 3171 86
all 3172
imp 3173 86
imp 601 3174
all 3175
imp 3176 86
imp 596 3177
imp 3178 86
imp 3179 86
imp 342 3180
imp 3181 86
imp 3182 86
all 3183
imp 3184 86
imp 3185 86
all 3186
imp 3187 86
= 1894 687
imp 3189 86
all 3190
imp 3191 86
imp 3192 86
all 3193
imp 3194 86
imp 3195 426
imp 3196 86
imp 3197 86
all 3198
imp 3199 86
imp 172 3200
imp 3201 86
imp 378 3202
imp 3203 86
imp 3204 86
imp 684 3205
imp 3206 86
imp 3207 86
all 3208
imp 3209 86
imp 3210 711
imp 3211 86
imp 3212 86
imp 3188 3213
imp 3214 86
imp 3215 86
all 3216
imp 3217 86
imp 3218 86
all 3219
imp 3220 86
imp 3139 3221
all 3222
all 3223
all 3224
all 3225
spec 728 367 2000
spec 3226 360 3227
spec 3092 210 3228
spec 2991 124 3229
spec 2870 109 3230
spec 2757 17 3231
mp 1521 3232 2000
* 210 124
+ 3234 1029
= 1808 3235
imp 3236 86
all 3237
imp 3238 86
imp 3239 86
all 3240
imp 3241 86
+ 124 1026
* 580 210
+ 3244 1029
= 3243 3245
imp 3246 86
all 3247
imp 3248 86
imp 3249 86
all 3250
imp 3251 86
s 519
* 3253 5
s 3254
= 209 3255
imp 3256 86
all 3257
imp 3258 86
* 1 3255
+ 3260 124
= 17 3261
imp 3262 86
all 3263
imp 3264 86
imp 3265 86
imp 3259 3266
imp 3267 86
= 7 602
imp 3269 86
all 3270
imp 3271 86
imp 2786 1913
imp 3273 86
imp 3274 86
all 3275
imp 3276 86
imp 3277 460
imp 3278 86
imp 3279 86
imp 306 3280
imp 3281 86
imp 3282 86
all 3283
imp 3284 86
imp 3285 86
all 3286
imp 3287 86
imp 3272 3288
all 3289
imp 3290 86
imp 3268 3291
imp 3292 86
imp 3293 86
imp 342 3294
imp 3295 86
imp 3296 86
all 3297
imp 3298 86
imp 3299 86
all 3300
imp 3301 86
* 2642 519
s 3303
= 7 3304
imp 3305 86
all 3306
imp 3307 86
* 1 3304
+ 3309 5
= 602 3310
imp 3311 86
all 3312
imp 3313 86
imp 3314 86
imp 3308 3315
imp 3316 86
imp 3317 1714
imp 3318 86
imp 3319 86
all 3320
imp 3321 86
= 210 56
imp 3323 86
imp 3322 3324
imp 3325 86
imp 3326 86
imp 3302 3327
imp 3328 86
imp 3329 86
all 3330
imp 3331 86
imp 3332 86
all 3333
+ 581 1
s 2480
* 3336 5
s 3337
= 3335 3338
imp 3339 86
all 3340
imp 3341 86
* 1 3338
+ 3343 580
= 17 3344
imp 3345 86
all 3346
imp 3347 86
imp 3348 86
imp 3342 3349
imp 3350 86
= 7 2642
imp 3352 86
all 3353
imp 3354 86
imp 2514 1374
imp 3356 86
imp 3357 86
all 3358
imp 3359 86
imp 3360 460
imp 3361 86
imp 3362 86
imp 306 3363
imp 3364 86
imp 3365 86
all 3366
imp 3367 86
imp 3368 86
all 3369
imp 3370 86
imp 3355 3371
all 3372
imp 3373 86
imp 3351 3374
imp 3375 86
imp 3376 86
imp 342 3377
imp 3378 86
imp 3379 86
all 3380
imp 3381 86
imp 3382 86
all 3383
imp 3384 86
s 2642
* 3386 5
s 3387
= 343 3388
imp 3389 86
all 3390
imp 3391 86
* 1 3388
+ 3393 109
= 17 3394
imp 3395 86
all 3396
imp 3397 86
imp 3398 86
imp 3392 3399
imp 3400 86
= 7 3253
imp 3402 86
all 3403
imp 3404 86
imp 2676 1860
imp 3406 86
imp 3407 86
all 3408
imp 3409 86
imp 3410 460
imp 3411 86
imp 3412 86
imp 306 3413
imp 3414 86
imp 3415 86
all 3416
imp 3417 86
imp 3418 86
all 3419
imp 3420 86
imp 3405 3421
all 3422
imp 3423 86
imp 3401 3424
imp 3425 86
imp 3426 86
imp 342 3427
imp 3428 86
imp 3429 86
all 3430
imp 3431 86
imp 3432 86
all 3433
imp 3434 86
s 602
* 3436 5
s 3437
= 209 3438
imp 3439 86
all 3440
imp 3441 86
* 1 3438
+ 3443 124
= 17 3444
imp 3445 86
all 3446
imp 3447 86
imp 3448 86
imp 3442 3449
imp 3450 86
= 7 381
imp 3452 86
all 3453
imp 3454 86
* 208 618
s 3456
= 7 3457
imp 3458 86
all 3459
imp 3460 86
* 1 3457
+ 3462 5
= 1355 3463
imp 3464 86
all 3465
imp 3466 86
imp 3467 86
imp 3461 3468
imp 3469 86
imp 3470 2695
imp 3471 86
imp 3472 86
all 3473
imp 3474 86
imp 3475 460
imp 3476 86
imp 3477 86
imp 306 3478
imp 3479 86
imp 3480 86
all 3481
imp 3482 86
imp 3483 86
all 3484
imp 3485 86
imp 3455 3486
all 3487
imp 3488 86
imp 3451 3489
imp 3490 86
imp 3491 86
imp 342 3492
imp 3493 86
imp 3494 86
all 3495
imp 3496 86
imp 3497 86
all 3498
imp 3499 86
* 3253 602
s 3501
= 7 3502
imp 3503 86
all 3504
imp 3505 86
* 1 3502
+ 3507 5
= 381 3508
imp 3509 86
all 3510
imp 3511 86
imp 3512 86
imp 3506 3513
imp 3514 86
imp 3515 639
imp 3516 86
imp 3517 86
all 3518
imp 3519 86
imp 3520 711
imp 3521 86
imp 3522 86
imp 3500 3523
imp 3524 86
imp 3525 86
all 3526
imp 3527 86
imp 3528 86
all 3529
imp 3530 86
imp 3435 3531
imp 512 3288
all 3533
imp 3534 86
imp 508 3535
imp 3536 86
imp 3537 86
imp 342 3538
imp 3539 86
imp 3540 86
all 3541
imp 3542 86
imp 3543 86
all 3544
imp 3545 86
* 208 1355
s 3547
= 7 3548
imp 3549 86
all 3550
imp 3551 86
* 1 3548
+ 3553 5
= 1353 3554
imp 3555 86
all 3556
imp 3557 86
imp 3558 86
imp 3552 3559
imp 3560 86
imp 3561 2807
imp 3562 86
imp 3563 86
all 3564
imp 3565 86
imp 3566 460
imp 3567 86
imp 3568 86
imp 306 3569
imp 3570 86
imp 3571 86
all 3572
imp 3573 86
imp 3574 86
all 3575
imp 3576 86
imp 601 3577
all 3578
imp 3579 86
imp 596 3580
imp 3581 86
imp 3582 86
imp 342 3583
imp 3584 86
imp 3585 86
all 3586
imp 3587 86
imp 3588 86
all 3589
imp 3590 86
* 211 381
s 3592
= 7 3593
imp 3594 86
all 3595
imp 3596 86
* 1 3593
+ 3598 5
= 379 3599
imp 3600 86
all 3601
imp 3602 86
imp 3603 86
imp 3597 3604
imp 3605 86
imp 3606 1652
imp 3607 86
imp 3608 86
all 3609
imp 3610 86
imp 3611 711
imp 3612 86
imp 3613 86
imp 3591 3614
imp 3615 86
imp 3616 86
all 3617
imp 3618 86
imp 3619 86
all 3620
imp 3621 86
imp 3546 3622
all 3623
= 1355 521
imp 3625 86
all 3626
imp 3627 86
imp 3628 86
imp 518 3629
imp 3630 86
imp 3631 2695
imp 3632 86
imp 3633 86
all 3634
imp 3635 86
imp 3636 460
imp 3637 86
imp 3638 86
imp 306 3639
imp 3640 86
imp 3641 86
all 3642
imp 3643 86
imp 3644 86
all 3645
imp 3646 86
imp 512 3647
all 3648
imp 3649 86
imp 508 3650
imp 3651 86
imp 3652 86
imp 342 3653
imp 3654 86
imp 3655 86
all 3656
imp 3657 86
imp 3658 86
all 3659
imp 3660 86
= 1840 610
imp 3662 86
all 3663
imp 3664 86
imp 3665 86
imp 608 3666
imp 3667 86
imp 3668 2935
imp 3669 86
imp 3670 86
all 3671
imp 3672 86
imp 3673 460
imp 3674 86
imp 3675 86
imp 306 3676
imp 3677 86
imp 3678 86
all 3679
imp 3680 86
imp 3681 86
all 3682
imp 3683 86
imp 601 3684
all 3685
imp 3686 86
imp 596 3687
imp 3688 86
imp 3689 86
imp 342 3690
imp 3691 86
imp 3692 86
all 3693
imp 3694 86
imp 3695 86
all 3696
imp 3697 86
= 529 677
imp 3699 86
all 3700
imp 3701 86
imp 3702 86
imp 675 3703
imp 3704 86
imp 3705 1374
imp 3706 86
imp 3707 86
all 3708
imp 3709 86
imp 3710 711
imp 3711 86
imp 3712 86
imp 3698 3713
imp 3714 86
imp 3715 86
all 3716
imp 3717 86
imp 3718 86
all 3719
imp 3720 86
imp 3661 3721
all 3722
all 3723
spec 3092 597 3228
spec 3724 580 3725
spec 3624 210 3726
spec 3532 109 3727
mp 3385 3728 2000
+ 210 1026
+ 2354 1029
= 3730 3731
imp 3732 86
all 3733
imp 3734 86
imp 3735 86
all 3736
imp 3737 86
+ 580 1026
+ 1273 1029
= 3739 3740
imp 3741 86
all 3742
imp 3743 86
imp 3744 86
all 3745
imp 3746 86
s 381
* 3748 5
s 3749
= 209 3750
imp 3751 86
all 3752
imp 3753 86
* 1 3750
+ 3755 124
= 17 3756
imp 3757 86
all 3758
imp 3759 86
imp 3760 86
imp 3754 3761
imp 3762 86
= 7 379
imp 3764 86
all 3765
imp 3766 86
* 3022 2787
* 2915 1947
+ 3768 3769
+ 3770 145
* 3022 1947
* 2915 2787
+ 3772 3773
+ 3774 17
+ 3775 383
= 3771 3776
imp 3777 86
all 3778
imp 3779 86
imp 3780 86
all 3781
imp 3782 86
imp 3783 426
imp 3784 86
imp 3785 86
all 3786
imp 3787 86
imp 172 3788
imp 3789 86
imp 378 3790
imp 3791 86
imp 3792 86
imp 3561 3793
imp 3794 86
imp 3795 86
all 3796
imp 3797 86
imp 3798 460
imp 3799 86
imp 3800 86
imp 306 3801
imp 3802 86
imp 3803 86
all 3804
imp 3805 86
imp 3806 86
all 3807
imp 3808 86
imp 3767 3809
all 3810
imp 3811 86
imp 3763 3812
imp 3813 86
imp 3814 86
imp 342 3815
imp 3816 86
imp 3817 86
all 3818
imp 3819 86
imp 3820 86
all 3821
imp 3822 86
* 3436 381
s 3824
= 7 3825
imp 3826 86
all 3827
imp 3828 86
* 1 3825
+ 3830 5
= 379 3831
imp 3832 86
all 3833
imp 3834 86
imp 3835 86
imp 3829 3836
imp 3837 86
imp 3838 2208
imp 3839 86
imp 3840 86
all 3841
imp 3842 86
= 580 56
imp 3844 86
imp 3843 3845
imp 3846 86
imp 3847 86
imp 3823 3848
imp 3849 86
imp 3850 86
all 3851
imp 3852 86
imp 3853 86
all 3854
+ 1503 1
s 3253
* 3857 5
s 3858
= 3856 3859
imp 3860 86
all 3861
imp 3862 86
* 1 3859
+ 3864 597
= 17 3865
imp 3866 86
all 3867
imp 3868 86
imp 3869 86
imp 3863 3870
imp 3871 86
= 7 3436
imp 3873 86
all 3874
imp 3875 86
* 2787 1893
+ 3877 2299
+ 3878 145
* 2787 1840
* 1947 1893
+ 3880 3881
+ 3882 17
+ 3883 383
= 3879 3884
imp 3885 86
all 3886
imp 3887 86
imp 3888 86
all 3889
imp 3890 86
imp 3891 426
imp 3892 86
imp 3893 86
all 3894
imp 3895 86
imp 172 3896
imp 3897 86
imp 378 3898
imp 3899 86
imp 3900 86
imp 2786 3901
imp 3902 86
imp 3903 86
all 3904
imp 3905 86
imp 3906 460
imp 3907 86
imp 3908 86
imp 306 3909
imp 3910 86
imp 3911 86
all 3912
imp 3913 86
imp 3914 86
all 3915
imp 3916 86
imp 3876 3917
all 3918
imp 3919 86
imp 3872 3920
imp 3921 86
imp 3922 86
imp 342 3923
imp 3924 86
imp 3925 86
all 3926
imp 3927 86
imp 3928 86
all 3929
imp 3930 86
s 3436
* 3932 5
s 3933
= 343 3934
imp 3935 86
all 3936
imp 3937 86
* 1 3934
+ 3939 109
= 17 3940
imp 3941 86
all 3942
imp 3943 86
imp 3944 86
imp 3938 3945
imp 3946 86
= 7 3748
imp 3948 86
all 3949
imp 3950 86
+ 3769 3877
+ 3952 145
* 2915 1893
* 2787 1947
+ 3954 3955
+ 3956 17
+ 3957 383
= 3953 3958
imp 3959 86
all 3960
imp 3961 86
imp 3962 86
all 3963
imp 3964 86
imp 3965 426
imp 3966 86
imp 3967 86
all 3968
imp 3969 86
imp 172 3970
imp 3971 86
imp 378 3972
imp 3973 86
imp 3974 86
imp 3470 3975
imp 3976 86
imp 3977 86
all 3978
imp 3979 86
imp 3980 460
imp 3981 86
imp 3982 86
imp 306 3983
imp 3984 86
imp 3985 86
all 3986
imp 3987 86
imp 3988 86
all 3989
imp 3990 86
imp 3951 3991
all 3992
imp 3993 86
imp 3947 3994
imp 3995 86
imp 3996 86
imp 342 3997
imp 3998 86
imp 3999 86
all 4000
imp 4001 86
imp 4002 86
all 4003
imp 4004 86
s 379
* 4006 5
s 4007
= 209 4008
imp 4009 86
all 4010
imp 4011 86
* 1 4008
+ 4013 124
= 17 4014
imp 4015 86
all 4016
imp 4017 86
imp 4018 86
imp 4012 4019
imp 4020 86
= 7 529
imp 4022 86
all 4023
imp 4024 86
* 208 1353
s 4026
= 7 4027
imp 4028 86
all 4029
imp 4030 86
* 1 4027
+ 4032 5
= 1840 4033
imp 4034 86
all 4035
imp 4036 86
imp 4037 86
imp 4031 4038
imp 4039 86
* 3140 2915
+ 4041 3768
+ 4042 145
* 3140 2787
* 3022 2915
+ 4044 4045
+ 4046 17
+ 4047 383
= 4043 4048
imp 4049 86
all 4050
imp 4051 86
imp 4052 86
all 4053
imp 4054 86
imp 4055 426
imp 4056 86
imp 4057 86
all 4058
imp 4059 86
imp 172 4060
imp 4061 86
imp 378 4062
imp 4063 86
imp 4064 86
imp 4040 4065
imp 4066 86
imp 4067 86
all 4068
imp 4069 86
imp 4070 460
imp 4071 86
imp 4072 86
imp 306 4073
imp 4074 86
imp 4075 86
all 4076
imp 4077 86
imp 4078 86
all 4079
imp 4080 86
imp 4025 4081
all 4082
imp 4083 86
imp 4021 4084
imp 4085 86
imp 4086 86
imp 342 4087
imp 4088 86
imp 4089 86
all 4090
imp 4091 86
imp 4092 86
all 4093
imp 4094 86
* 3748 379
s 4096
= 7 4097
imp 4098 86
all 4099
imp 4100 86
* 1 4097
+ 4102 5
= 529 4103
imp 4104 86
all 4105
imp 4106 86
imp 4107 86
imp 4101 4108
imp 4109 86
imp 4110 2265
imp 4111 86
imp 4112 86
all 4113
imp 4114 86
imp 4115 711
imp 4116 86
imp 4117 86
imp 4095 4118
imp 4119 86
imp 4120 86
all 4121
imp 4122 86
imp 4123 86
all 4124
imp 4125 86
imp 4005 4126
imp 512 3809
all 4128
imp 4129 86
imp 508 4130
imp 4131 86
imp 4132 86
imp 342 4133
imp 4134 86
imp 4135 86
all 4136
imp 4137 86
imp 4138 86
all 4139
imp 4140 86
* 208 1840
s 4142
= 7 4143
imp 4144 86
all 4145
imp 4146 86
* 1 4143
+ 4148 5
= 1893 4149
imp 4150 86
all 4151
imp 4152 86
imp 4153 86
imp 4147 4154
imp 4155 86
v n26
* 4157 3022
+ 4158 4041
+ 4159 145
* 4157 2915
* 3140 3022
+ 4161 4162
+ 4163 17
+ 4164 383
= 4160 4165
imp 4166 86
all 4167
imp 4168 86
imp 4169 86
all 4170
imp 4171 86
imp 4172 426
imp 4173 86
imp 4174 86
all 4175
imp 4176 86
imp 172 4177
imp 4178 86
imp 378 4179
imp 4180 86
imp 4181 86
imp 4156 4182
imp 4183 86
imp 4184 86
all 4185
imp 4186 86
imp 4187 460
imp 4188 86
imp 4189 86
imp 306 4190
imp 4191 86
imp 4192 86
all 4193
imp 4194 86
imp 4195 86
all 4196
imp 4197 86
imp 601 4198
all 4199
imp 4200 86
imp 596 4201
imp 4202 86
imp 4203 86
imp 342 4204
imp 4205 86
imp 4206 86
all 4207
imp 4208 86
imp 4209 86
all 4210
imp 4211 86
* 211 529
s 4213
= 7 4214
imp 4215 86
all 4216
imp 4217 86
* 1 4214
+ 4219 5
= 620 4220
imp 4221 86
all 4222
imp 4223 86
imp 4224 86
imp 4218 4225
imp 4226 86
* 1947 1353
* 1893 1840
+ 4228 4229
+ 4230 17
+ 4231 383
= 2301 4232
imp 4233 86
all 4234
imp 4235 86
imp 4236 86
all 4237
imp 4238 86
imp 4239 426
imp 4240 86
imp 4241 86
all 4242
imp 4243 86
imp 172 4244
imp 4245 86
imp 378 4246
imp 4247 86
imp 4248 86
imp 4227 4249
imp 4250 86
imp 4251 86
all 4252
imp 4253 86
imp 4254 711
imp 4255 86
imp 4256 86
imp 4212 4257
imp 4258 86
imp 4259 86
all 4260
imp 4261 86
imp 4262 86
all 4263
imp 4264 86
imp 4141 4265
all 4266
= 1840 521
imp 4268 86
all 4269
imp 4270 86
imp 4271 86
imp 518 4272
imp 4273 86
imp 4274 4065
imp 4275 86
imp 4276 86
all 4277
imp 4278 86
imp 4279 460
imp 4280 86
imp 4281 86
imp 306 4282
imp 4283 86
imp 4284 86
all 4285
imp 4286 86
imp 4287 86
all 4288
imp 4289 86
imp 512 4290
all 4291
imp 4292 86
imp 508 4293
imp 4294 86
imp 4295 86
imp 342 4296
imp 4297 86
imp 4298 86
all 4299
imp 4300 86
imp 4301 86
all 4302
imp 4303 86
= 1947 610
imp 4305 86
all 4306
imp 4307 86
imp 4308 86
imp 608 4309
imp 4310 86
v n27
* 4312 3140
+ 4313 4158
+ 4314 145
* 4312 3022
* 4157 3140
+ 4316 4317
+ 4318 17
+ 4319 383
= 4315 4320
imp 4321 86
all 4322
imp 4323 86
imp 4324 86
all 4325
imp 4326 86
imp 4327 426
imp 4328 86
imp 4329 86
all 4330
imp 4331 86
imp 172 4332
imp 4333 86
imp 378 4334
imp 4335 86
imp 4336 86
imp 4311 4337
imp 4338 86
imp 4339 86
all 4340
imp 4341 86
imp 4342 460
imp 4343 86
imp 4344 86
imp 306 4345
imp 4346 86
imp 4347 86
all 4348
imp 4349 86
imp 4350 86
all 4351
imp 4352 86
imp 601 4353
all 4354
imp 4355 86
imp 596 4356
imp 4357 86
imp 4358 86
imp 342 4359
imp 4360 86
imp 4361 86
all 4362
imp 4363 86
imp 4364 86
all 4365
imp 4366 86
= 618 677
imp 4368 86
all 4369
imp 4370 86
imp 4371 86
imp 675 4372
imp 4373 86
imp 4374 3901
imp 4375 86
imp 4376 86
all 4377
imp 4378 86
imp 4379 711
imp 4380 86
imp 4381 86
imp 4367 4382
imp 4383 86
imp 4384 86
all 4385
imp 4386 86
imp 4387 86
all 4388
imp 4389 86
imp 4304 4390
all 4391
all 4392
imp 528 4182
imp 4394 86
imp 4395 86
all 4396
imp 4397 86
imp 4398 460
imp 4399 86
imp 4400 86
imp 306 4401
imp 4402 86
imp 4403 86
all 4404
imp 4405 86
imp 4406 86
all 4407
imp 4408 86
imp 512 4409
all 4410
imp 4411 86
imp 508 4412
imp 4413 86
imp 4414 86
imp 342 4415
imp 4416 86
imp 4417 86
all 4418
imp 4419 86
imp 4420 86
all 4421
imp 4422 86
v n28
* 4424 4157
+ 4425 4313
+ 4426 145
* 4424 3140
* 4312 4157
+ 4428 4429
+ 4430 17
+ 4431 383
= 4427 4432
imp 4433 86
all 4434
imp 4435 86
imp 4436 86
all 4437
imp 4438 86
imp 4439 426
imp 4440 86
imp 4441 86
all 4442
imp 4443 86
imp 172 4444
imp 4445 86
imp 378 4446
imp 4447 86
imp 4448 86
imp 617 4449
imp 4450 86
imp 4451 86
all 4452
imp 4453 86
imp 4454 460
imp 4455 86
imp 4456 86
imp 306 4457
imp 4458 86
imp 4459 86
all 4460
imp 4461 86
imp 4462 86
all 4463
imp 4464 86
imp 601 4465
all 4466
imp 4467 86
imp 596 4468
imp 4469 86
imp 4470 86
imp 342 4471
imp 4472 86
imp 4473 86
all 4474
imp 4475 86
imp 4476 86
all 4477
imp 4478 86
imp 684 3975
imp 4480 86
imp 4481 86
all 4482
imp 4483 86
imp 4484 711
imp 4485 86
imp 4486 86
imp 4479 4487
imp 4488 86
imp 4489 86
all 4490
imp 4491 86
imp 4492 86
all 4493
imp 4494 86
imp 4423 4495
all 4496
all 4497
all 4498
= 4315 532
imp 4500 86
all 4501
imp 4502 86
imp 4503 86
all 4504
imp 4505 86
imp 4506 426
imp 4507 86
imp 4508 86
all 4509
imp 4510 86
imp 172 4511
imp 4512 86
imp 378 4513
imp 4514 86
imp 4515 86
imp 528 4516
imp 4517 86
imp 4518 86
all 4519
imp 4520 86
imp 4521 460
imp 4522 86
imp 4523 86
imp 306 4524
imp 4525 86
imp 4526 86
all 4527
imp 4528 86
imp 4529 86
all 4530
imp 4531 86
imp 512 4532
all 4533
imp 4534 86
imp 508 4535
imp 4536 86
imp 4537 86
imp 342 4538
imp 4539 86
imp 4540 86
all 4541
imp 4542 86
imp 4543 86
all 4544
imp 4545 86
v n29
* 4547 4312
+ 4548 4425
+ 4549 145
= 4550 622
imp 4551 86
all 4552
imp 4553 86
imp 4554 86
all 4555
imp 4556 86
imp 4557 426
imp 4558 86
imp 4559 86
all 4560
imp 4561 86
imp 172 4562
imp 4563 86
imp 378 4564
imp 4565 86
imp 4566 86
imp 617 4567
imp 4568 86
imp 4569 86
all 4570
imp 4571 86
imp 4572 460
imp 4573 86
imp 4574 86
imp 306 4575
imp 4576 86
imp 4577 86
all 4578
imp 4579 86
imp 4580 86
all 4581
imp 4582 86
imp 601 4583
all 4584
imp 4585 86
imp 596 4586
imp 4587 86
imp 4588 86
imp 342 4589
imp 4590 86
imp 4591 86
all 4592
imp 4593 86
imp 4594 86
all 4595
imp 4596 86
= 3771 687
imp 4598 86
all 4599
imp 4600 86
imp 4601 86
all 4602
imp 4603 86
imp 4604 426
imp 4605 86
imp 4606 86
all 4607
imp 4608 86
imp 172 4609
imp 4610 86
imp 378 4611
imp 4612 86
imp 4613 86
imp 684 4614
imp 4615 86
imp 4616 86
all 4617
imp 4618 86
imp 4619 711
imp 4620 86
imp 4621 86
imp 4597 4622
imp 4623 86
imp 4624 86
all 4625
imp 4626 86
imp 4627 86
all 4628
imp 4629 86
imp 4546 4630
all 4631
all 4632
all 4633
all 4634
* 379 519
* 381 602
+ 4636 4637
* 379 602
* 381 519
+ 4639 4640
spec 728 4641 2000
spec 4635 4638 4642
spec 4499 367 4643
spec 4393 360 4644
spec 4267 597 4645
spec 4127 124 4646
mp 3931 4647 2000
+ 597 1026
* 367 360
+ 4650 1029
= 4649 4651
imp 4652 86
all 4653
imp 4654 86
imp 4655 86
all 4656
imp 4657 86
+ 360 1026
+ 926 1029
= 4659 4660
imp 4661 86
all 4662
imp 4663 86
imp 4664 86
all 4665
imp 4666 86
= 210 0
imp 171 4668
= 580 0
imp 395 4670
= 580 51
imp 413 4672
= 580 326
imp 416 4674
imp 4675 86
imp 4673 4676
imp 4677 86
imp 398 4678
imp 4679 86
imp 4671 4680
imp 4681 86
imp 4682 86
imp 1850 4683
imp 4684 86
imp 4685 86
all 4686
imp 4687 86
imp 172 4688
imp 4689 86
imp 4669 4690
imp 4691 86
imp 4692 86
imp 3838 4693
imp 4694 86
imp 4695 86
all 4696
+ 367 1026
* 602 519
+ 4699 1029
= 4698 4700
imp 4701 86
all 4702
imp 4703 86
imp 4704 86
all 4705
imp 4706 86
= 124 0
imp 171 4708
imp 395 4668
= 210 51
imp 413 4711
= 210 326
imp 416 4713
imp 4714 86
imp 4712 4715
imp 4716 86
imp 398 4717
imp 4718 86
imp 4710 4719
imp 4720 86
imp 4721 86
imp 1364 4722
imp 4723 86
imp 4724 86
all 4725
imp 4726 86
imp 172 4727
imp 4728 86
imp 4709 4729
imp 4730 86
imp 4731 86
imp 4110 4732
imp 4733 86
imp 4734 86
all 4735
+ 519 1026
+ 4637 1029
= 4737 4738
imp 4739 86
all 4740
imp 4741 86
imp 4742 86
all 4743
imp 4744 86
* 4006 529
s 4746
= 7 4747
imp 4748 86
all 4749
imp 4750 86
* 1 4747
+ 4752 5
= 620 4753
imp 4754 86
all 4755
imp 4756 86
imp 4757 86
imp 4751 4758
imp 4759 86
imp 171 1198
imp 395 4708
= 124 51
imp 413 4763
= 124 326
imp 416 4765
imp 4766 86
imp 4764 4767
imp 4768 86
imp 398 4769
imp 4770 86
imp 4762 4771
imp 4772 86
imp 4773 86
imp 4239 4774
imp 4775 86
imp 4776 86
all 4777
imp 4778 86
imp 172 4779
imp 4780 86
imp 4761 4781
imp 4782 86
imp 4783 86
imp 4760 4784
imp 4785 86
imp 4786 86
all 4787
+ 602 1026
* 379 381
+ 4790 1029
= 4789 4791
imp 4792 86
all 4793
imp 4794 86
imp 4795 86
all 4796
imp 4797 86
imp 396 4668
imp 396 86
+ 1840 730
+ 1842 732
= 4801 4802
imp 4803 86
all 4804
imp 4805 86
imp 4806 86
all 4807
imp 4808 86
= 402 5
imp 4810 86
all 4811
imp 4812 86
imp 4813 4670
imp 4813 86
+ 399 794
+ 109 796
= 4816 4817
imp 4818 86
all 4819
imp 4820 86
imp 4821 86
all 4822
imp 4823 86
imp 4824 86
all 4825
imp 4826 86
imp 4827 4672
imp 4827 86
imp 4829 4674
imp 4830 86
imp 4828 4831
imp 4832 86
imp 4815 4833
imp 4834 86
imp 4814 4835
imp 4836 86
imp 4837 86
imp 4809 4838
imp 4839 86
imp 4840 86
all 4841
imp 4842 86
imp 4800 4843
imp 4844 86
imp 4799 4845
imp 4846 86
imp 396 1198
+ 2300 730
+ 4231 732
= 4849 4850
imp 4851 86
all 4852
imp 4853 86
imp 4854 86
all 4855
imp 4856 86
imp 4813 4708
imp 4827 4763
imp 4829 4765
imp 4860 86
imp 4859 4861
imp 4862 86
imp 4815 4863
imp 4864 86
imp 4858 4865
imp 4866 86
imp 4867 86
imp 4857 4868
imp 4869 86
imp 4870 86
all 4871
imp 4872 86
imp 4800 4873
imp 4874 86
imp 4848 4875
imp 4876 86
+ 381 1026
+ 17 1029
= 4878 4879
imp 4880 86
all 4881
imp 4882 86
imp 4883 86
all 4884
imp 4885 86
* 1269 2356
* 1268 1269
* 1 602
= 4888 4889
= 1 381
refl 602
law 4892
subst 4891 602 1273 2000 4893
* 4650 1
= 4888 4895
refl 519
law 4897
subst 892 519 3244 2000 4898
= 4888 1
* 597 360
* 580 4901
* 210 4902
* 1273 3244
* 4650 2354
= 1 4905
= 4905 1
* 210 580
* 4901 4908
* 360 367
* 580 597
* 4910 4911
= 4912 1
* 580 360
* 210 4914
* 597 4915
* 597 367
* 580 4917
* 360 4918
= 4919 1
* 597 4914
* 210 4921
* 360 4917
* 580 4923
= 4924 796
= 4923 1
* 4911 360
* 4901 1
* 360 1
* 597 4929
= 4928 4930
* 360 5
* 4932 1
* 360 56
= 4933 4934
all 4935
spec 83 580 2000
spec 4936 597 4937
spec 4931 360 4938
* 2354 360
* 1273 367
* 1 367
= 4941 4942
* 1 360
= 4929 4944
spec 63 597 2000
spec 4945 580 4946
refl 4940
law 4948
subst 4943 2354 4911 4947 4949
= 1 4941
* 1273 1
* 360 1100
= 4952 4953
* 367 5
* 4955 1
* 367 56
= 4956 4957
all 4958
spec 83 597 2000
spec 4959 580 4960
spec 4954 360 4961
subst 4951 4940 4921 4962 4949
subst 4926 4940 4927 4950 4963
subst 4926 4927 4902 4939 4964
refl 4922
law 4966
subst 4925 4921 4902 4965 4967
* 210 597
* 4969 4914
* 4914 1
* 580 4929
= 4971 4972
* 1098 1
* 597 56
= 4974 4975
all 4976
spec 83 210 2000
spec 4977 597 4978
spec 4973 4914 4979
* 2356 4914
* 1269 4917
* 1 4917
= 4982 4983
spec 4945 210 4946
refl 4981
law 4986
subst 4984 2356 4969 4985 4987
= 1 4982
* 1269 1
* 360 796
= 4990 4991
spec 4959 210 4960
spec 4992 4914 4993
subst 4989 4981 4916 4994 4987
subst 4920 4981 4970 4988 4995
subst 4920 4970 4922 4980 4996
subst 4920 4922 4903 4968 4997
* 360 4908
* 597 4999
* 367 4911
* 360 5001
= 5002 4929
= 5001 1
* 210 1269
* 580 1268
= 5006 796
= 1193 4942
spec 63 360 2000
spec 5008 580 5009
refl 5005
law 5011
subst 5007 1269 4914 5010 5012
* 210 360
* 5014 580
* 580 367
* 5016 1
* 580 1193
= 5017 5018
spec 4977 360 4978
spec 5019 580 5020
* 2353 580
* 1272 597
* 1 597
= 5023 5024
spec 5008 210 5009
refl 5022
law 5027
subst 5025 2353 5014 5026 5028
= 1 5023
* 1272 1
* 367 796
= 5031 5032
* 1181 1
* 519 56
= 5034 5035
all 5036
spec 83 360 2000
spec 5037 210 5038
spec 5033 580 5039
subst 5030 5022 4999 5040 5028
subst 5004 5022 5015 5029 5041
subst 5004 5015 5005 5021 5042
subst 5004 5005 4915 5013 5043
refl 5000
law 5045
subst 5003 4999 4915 5044 5046
* 4910 1
* 360 1193
= 5048 5049
spec 4959 360 4960
spec 5050 4908 5051
subst 4913 5000 4916 5047 5052
subst 4913 4916 4903 4998 5053
* 4901 3244
* 4910 2354
= 5056 5048
= 1100 5024
spec 63 580 2000
spec 5058 210 5059
refl 5055
law 5061
subst 5057 3244 4908 5060 5062
* 1 2354
= 4905 5064
spec 5008 597 5009
refl 4904
law 5067
subst 5065 1273 4901 5066 5068
subst 4907 5055 4909 5063 5069
subst 4907 4909 4903 5054 5070
subst 4906 4904 4903 5071 5068
* 4914 4969
* 4917 4914
= 5074 1
* 210 4901
* 580 5076
* 580 4910
* 597 5078
= 5079 1
* 4908 4901
* 4911 1
* 580 1100
= 5082 5083
spec 4977 580 4978
spec 5084 4901 5085
* 3244 4901
* 2354 4910
* 1 4910
= 5088 5089
refl 5087
law 5091
subst 5090 3244 4908 5060 5092
= 1 5088
* 2354 1
* 597 796
= 5095 5096
spec 4936 210 4937
spec 5097 4901 5098
subst 5094 5087 5077 5099 5092
subst 5080 5087 5081 5093 5100
subst 5080 5081 4903 5086 5101
* 360 4969
* 580 5103
* 367 4914
* 597 5105
= 5106 1100
= 5105 1
* 210 1273
* 580 4650
= 5110 796
refl 5109
law 5112
subst 5111 1273 4901 5066 5113
* 5014 597
spec 5019 597 5020
* 2353 597
* 1272 360
= 5118 4944
refl 5117
law 5120
subst 5119 2353 5014 5026 5121
= 1 5118
spec 5033 597 5039
subst 5123 5117 5103 5124 5121
subst 5108 5117 5115 5122 5125
subst 5108 5115 5109 5116 5126
subst 5108 5109 5076 5114 5127
refl 5104
law 5129
subst 5107 5103 5076 5128 5130
* 4917 1
* 597 1193
= 5132 5133
spec 4936 360 4937
spec 5134 4969 5135
subst 5075 5104 5077 5131 5136
subst 5075 5077 4903 5102 5137
* 4914 2356
* 4917 1269
= 5140 5132
refl 5139
law 5142
subst 5141 2356 4969 4985 5143
* 1 1269
= 4888 5145
refl 4887
law 5147
subst 5146 1269 4914 5010 5148
subst 4900 5139 5073 5144 5149
subst 4900 5073 4903 5138 5150
subst 4900 4903 4904 5072 5151
subst 4896 3244 519 4899 5152
subst 4890 1273 602 4894 5153
* 921 922
+ 5155 1029
= 1027 5156
imp 5157 86
all 5158
imp 5159 86
imp 5160 86
all 5161
imp 5162 86
= 1 519
refl 367
law 5165
subst 5164 367 1028 2000 5166
+ 1268 1029
= 3730 5168
imp 5169 86
all 5170
imp 5171 86
imp 5172 86
all 5173
imp 5174 86
+ 922 1029
= 3739 5176
imp 5177 86
all 5178
imp 5179 86
imp 5180 86
all 5181
imp 5182 86
+ 921 1029
= 4649 5184
imp 5185 86
all 5186
imp 5187 86
imp 5188 86
all 5189
imp 5190 86
= 3739 4879
imp 5192 86
all 5193
imp 5194 86
imp 5195 86
all 5196
imp 5197 86
+ 2354 1026
* 921 17
+ 5200 1029
= 5199 5201
imp 5202 86
all 5203
imp 5204 86
imp 5205 86
all 5206
imp 5207 86
imp 5198 5208
imp 5191 5209
+ 4640 1029
= 4659 5211
imp 5212 86
all 5213
imp 5214 86
imp 5215 86
all 5216
imp 5217 86
= 1808 4879
imp 5219 86
all 5220
imp 5221 86
imp 5222 86
all 5223
imp 5224 86
* 360 109
+ 5226 1026
* 4640 17
+ 5228 1029
= 5227 5229
imp 5230 86
all 5231
imp 5232 86
imp 5233 86
all 5234
imp 5235 86
imp 5225 5236
imp 5218 5237
all 5238
+ 124 1029
= 4698 5240
imp 5241 86
all 5242
imp 5243 86
imp 5244 86
all 5245
imp 5246 86
* 367 109
+ 5248 1026
+ 143 1029
= 5249 5250
imp 5251 86
all 5252
imp 5253 86
imp 5254 86
all 5255
imp 5256 86
imp 5225 5257
imp 5247 5258
all 5259
all 5260
= 3730 5240
imp 5262 86
all 5263
imp 5264 86
imp 5265 86
all 5266
imp 5267 86
+ 814 1026
= 5269 5250
imp 5270 86
all 5271
imp 5272 86
imp 5273 86
all 5274
imp 5275 86
imp 5225 5276
imp 5268 5277
all 5278
all 5279
all 5280
spec 829 1025 2000
spec 5281 124 5282
spec 5261 1269 5283
spec 5239 109 5284
spec 5210 2356 5285
s 620
* 5287 5
s 5288
= 3856 5289
imp 5290 86
all 5291
imp 5292 86
* 1 5289
+ 5294 597
= 17 5295
imp 5296 86
all 5297
imp 5298 86
imp 5299 86
imp 5293 5300
imp 5301 86
= 7 618
imp 5303 86
all 5304
imp 5305 86
* 208 1893
s 5307
= 7 5308
imp 5309 86
all 5310
imp 5311 86
* 1 5308
+ 5313 5
= 1947 5314
imp 5315 86
all 5316
imp 5317 86
imp 5318 86
imp 5312 5319
imp 5320 86
imp 5321 4337
imp 5322 86
imp 5323 86
all 5324
imp 5325 86
imp 5326 460
imp 5327 86
imp 5328 86
imp 306 5329
imp 5330 86
imp 5331 86
all 5332
imp 5333 86
imp 5334 86
all 5335
imp 5336 86
imp 5306 5337
all 5338
imp 5339 86
imp 5302 5340
imp 5341 86
imp 5342 86
imp 342 5343
imp 5344 86
imp 5345 86
all 5346
imp 5347 86
imp 5348 86
all 5349
imp 5350 86
+ 2642 1
= 5352 5289
imp 5353 86
all 5354
imp 5355 86
+ 5294 367
= 17 5357
imp 5358 86
all 5359
imp 5360 86
imp 5361 86
imp 5356 5362
imp 5363 86
+ 3022 17
+ 5365 383
= 3141 5366
imp 5367 86
all 5368
imp 5369 86
imp 5370 86
all 5371
imp 5372 86
imp 5373 426
imp 5374 86
imp 5375 86
all 5376
imp 5377 86
imp 172 5378
imp 5379 86
imp 378 5380
imp 5381 86
imp 5382 86
imp 5321 5383
imp 5384 86
imp 5385 86
all 5386
imp 5387 86
imp 5388 460
imp 5389 86
imp 5390 86
imp 306 5391
imp 5392 86
imp 5393 86
all 5394
imp 5395 86
imp 5396 86
all 5397
imp 5398 86
imp 5306 5399
all 5400
imp 5401 86
imp 5364 5402
imp 5403 86
imp 5404 86
imp 342 5405
imp 5406 86
imp 5407 86
all 5408
imp 5409 86
imp 5410 86
all 5411
imp 5412 86
+ 3436 1
= 5414 5289
imp 5415 86
all 5416
imp 5417 86
+ 5294 602
= 17 5419
imp 5420 86
all 5421
imp 5422 86
imp 5423 86
imp 5418 5424
imp 5425 86
+ 4312 145
+ 4157 17
+ 5428 383
= 5427 5429
imp 5430 86
all 5431
imp 5432 86
imp 5433 86
all 5434
imp 5435 86
imp 5436 426
imp 5437 86
imp 5438 86
all 5439
imp 5440 86
imp 172 5441
imp 5442 86
imp 378 5443
imp 5444 86
imp 5445 86
imp 5321 5446
imp 5447 86
imp 5448 86
all 5449
imp 5450 86
imp 5451 460
imp 5452 86
imp 5453 86
imp 306 5454
imp 5455 86
imp 5456 86
all 5457
imp 5458 86
imp 5459 86
all 5460
imp 5461 86
imp 5306 5462
all 5463
imp 5464 86
imp 5426 5465
imp 5466 86
imp 5467 86
imp 342 5468
imp 5469 86
imp 5470 86
all 5471
imp 5472 86
imp 5473 86
all 5474
imp 5475 86
= 157 620
imp 5477 86
all 5478
imp 5479 86
* 156 618
s 5481
= 7 5482
imp 5483 86
all 5484
imp 5485 86
* 1 5482
+ 5487 5
= 1355 5488
imp 5489 86
all 5490
imp 5491 86
imp 5492 86
imp 5486 5493
imp 5494 86
imp 5495 861
imp 5480 5496
all 5497
all 5498
= 157 618
imp 5500 86
all 5501
imp 5502 86
* 156 1355
s 5504
= 7 5505
imp 5506 86
all 5507
imp 5508 86
* 1 5505
+ 5510 5
= 1353 5511
imp 5512 86
all 5513
imp 5514 86
imp 5515 86
imp 5509 5516
imp 5517 86
imp 5518 861
imp 5503 5519
all 5520
all 5521
+ 3748 1
s 618
* 5524 5
s 5525
= 5523 5526
imp 5527 86
all 5528
imp 5529 86
* 1 5526
+ 5531 381
= 17 5532
imp 5533 86
all 5534
imp 5535 86
imp 5536 86
imp 5530 5537
imp 5538 86
= 7 1355
imp 5540 86
all 5541
imp 5542 86
* 208 1947
s 5544
= 7 5545
imp 5546 86
all 5547
imp 5548 86
* 1 5545
+ 5550 5
= 2787 5551
imp 5552 86
all 5553
imp 5554 86
imp 5555 86
imp 5549 5556
imp 5557 86
+ 4424 145
+ 4312 17
+ 5560 383
= 5559 5561
imp 5562 86
all 5563
imp 5564 86
imp 5565 86
all 5566
imp 5567 86
imp 5568 426
imp 5569 86
imp 5570 86
all 5571
imp 5572 86
imp 172 5573
imp 5574 86
imp 378 5575
imp 5576 86
imp 5577 86
imp 5558 5578
imp 5579 86
imp 5580 86
all 5581
imp 5582 86
imp 5583 460
imp 5584 86
imp 5585 86
imp 306 5586
imp 5587 86
imp 5588 86
all 5589
imp 5590 86
imp 5591 86
all 5592
imp 5593 86
imp 5543 5594
all 5595
imp 5596 86
imp 5539 5597
imp 5598 86
imp 5599 86
imp 342 5600
imp 5601 86
imp 5602 86
all 5603
imp 5604 86
imp 5605 86
all 5606
imp 5607 86
+ 3253 1
= 5609 5526
imp 5610 86
all 5611
imp 5612 86
+ 5531 519
= 17 5614
imp 5615 86
all 5616
imp 5617 86
imp 5618 86
imp 5613 5619
imp 5620 86
+ 4157 145
+ 3140 17
+ 5623 383
= 5622 5624
imp 5625 86
all 5626
imp 5627 86
imp 5628 86
all 5629
imp 5630 86
imp 5631 426
imp 5632 86
imp 5633 86
all 5634
imp 5635 86
imp 172 5636
imp 5637 86
imp 378 5638
imp 5639 86
imp 5640 86
imp 5558 5641
imp 5642 86
imp 5643 86
all 5644
imp 5645 86
imp 5646 460
imp 5647 86
imp 5648 86
imp 306 5649
imp 5650 86
imp 5651 86
all 5652
imp 5653 86
imp 5654 86
all 5655
imp 5656 86
imp 5543 5657
all 5658
imp 5659 86
imp 5621 5660
imp 5661 86
imp 5662 86
imp 342 5663
imp 5664 86
imp 5665 86
all 5666
imp 5667 86
imp 5668 86
all 5669
imp 5670 86
= 343 5526
imp 5672 86
all 5673
imp 5674 86
+ 5531 109
= 17 5676
imp 5677 86
all 5678
imp 5679 86
imp 5680 86
imp 5675 5681
imp 5682 86
imp 5558 4449
imp 5684 86
imp 5685 86
all 5686
imp 5687 86
imp 5688 460
imp 5689 86
imp 5690 86
imp 306 5691
imp 5692 86
imp 5693 86
all 5694
imp 5695 86
imp 5696 86
all 5697
imp 5698 86
imp 5543 5699
all 5700
imp 5701 86
imp 5683 5702
imp 5703 86
imp 5704 86
imp 342 5705
imp 5706 86
imp 5707 86
all 5708
imp 5709 86
imp 5710 86
all 5711
imp 5712 86
= 1027 5184
imp 5714 86
all 5715
imp 5716 86
imp 5717 86
all 5718
imp 5719 86
imp 5713 5720
imp 5671 5721
imp 5608 5722
imp 5522 5723
= 157 1355
imp 5725 86
all 5726
imp 5727 86
* 156 1353
s 5729
= 7 5730
imp 5731 86
all 5732
imp 5733 86
* 1 5730
+ 5735 5
= 1840 5736
imp 5737 86
all 5738
imp 5739 86
imp 5740 86
imp 5734 5741
imp 5742 86
imp 5743 861
imp 5728 5744
all 5745
all 5746
+ 4006 1
s 1355
* 5749 5
s 5750
= 5748 5751
imp 5752 86
all 5753
imp 5754 86
* 1 5751
+ 5756 379
= 17 5757
imp 5758 86
all 5759
imp 5760 86
imp 5761 86
imp 5755 5762
imp 5763 86
= 7 1353
imp 5765 86
all 5766
imp 5767 86
* 208 2787
s 5769
= 7 5770
imp 5771 86
all 5772
imp 5773 86
* 1 5770
+ 5775 5
= 2915 5776
imp 5777 86
all 5778
imp 5779 86
imp 5780 86
imp 5774 5781
imp 5782 86
+ 4547 145
+ 4424 17
+ 5785 383
= 5784 5786
imp 5787 86
all 5788
imp 5789 86
imp 5790 86
all 5791
imp 5792 86
imp 5793 426
imp 5794 86
imp 5795 86
all 5796
imp 5797 86
imp 172 5798
imp 5799 86
imp 378 5800
imp 5801 86
imp 5802 86
imp 5783 5803
imp 5804 86
imp 5805 86
all 5806
imp 5807 86
imp 5808 460
imp 5809 86
imp 5810 86
imp 306 5811
imp 5812 86
imp 5813 86
all 5814
imp 5815 86
imp 5816 86
all 5817
imp 5818 86
imp 5768 5819
all 5820
imp 5821 86
imp 5764 5822
imp 5823 86
imp 5824 86
imp 342 5825
imp 5826 86
imp 5827 86
all 5828
imp 5829 86
imp 5830 86
all 5831
imp 5832 86
= 209 5751
imp 5834 86
all 5835
imp 5836 86
+ 5756 124
= 17 5838
imp 5839 86
all 5840
imp 5841 86
imp 5842 86
imp 5837 5843
imp 5844 86
imp 5783 5446
imp 5846 86
imp 5847 86
all 5848
imp 5849 86
imp 5850 460
imp 5851 86
imp 5852 86
imp 306 5853
imp 5854 86
imp 5855 86
all 5856
imp 5857 86
imp 5858 86
all 5859
imp 5860 86
imp 5768 5861
all 5862
imp 5863 86
imp 5845 5864
imp 5865 86
imp 5866 86
imp 342 5867
imp 5868 86
imp 5869 86
all 5870
imp 5871 86
imp 5872 86
all 5873
imp 5874 86
= 343 5751
imp 5876 86
all 5877
imp 5878 86
+ 5756 109
= 17 5880
imp 5881 86
all 5882
imp 5883 86
imp 5884 86
imp 5879 5885
imp 5886 86
* 4547 4157
* 4424 4312
+ 5888 5889
+ 5890 17
+ 5891 383
= 4550 5892
imp 5893 86
all 5894
imp 5895 86
imp 5896 86
all 5897
imp 5898 86
imp 5899 426
imp 5900 86
imp 5901 86
all 5902
imp 5903 86
imp 172 5904
imp 5905 86
imp 378 5906
imp 5907 86
imp 5908 86
imp 5783 5909
imp 5910 86
imp 5911 86
all 5912
imp 5913 86
imp 5914 460
imp 5915 86
imp 5916 86
imp 306 5917
imp 5918 86
imp 5919 86
all 5920
imp 5921 86
imp 5922 86
all 5923
imp 5924 86
imp 5768 5925
all 5926
imp 5927 86
imp 5887 5928
imp 5929 86
imp 5930 86
imp 342 5931
imp 5932 86
imp 5933 86
all 5934
imp 5935 86
imp 5936 86
all 5937
imp 5938 86
* 381 109
+ 5940 1029
= 1027 5941
imp 5942 86
all 5943
imp 5944 86
imp 5945 86
all 5946
imp 5947 86
imp 5939 5948
imp 5875 5949
imp 5833 5950
imp 5747 5951
all 5952
= 157 1353
imp 5954 86
all 5955
imp 5956 86
* 156 1840
s 5958
= 7 5959
imp 5960 86
all 5961
imp 5962 86
* 1 5959
+ 5964 5
= 1893 5965
imp 5966 86
all 5967
imp 5968 86
imp 5969 86
imp 5963 5970
imp 5971 86
imp 5972 861
imp 5957 5973
all 5974
all 5975
s 1353
* 5977 5
s 5978
= 1340 5979
imp 5980 86
all 5981
imp 5982 86
* 1 5979
+ 5984 210
= 17 5985
imp 5986 86
all 5987
imp 5988 86
imp 5989 86
imp 5983 5990
imp 5991 86
= 7 1840
imp 5993 86
all 5994
imp 5995 86
* 208 2915
s 5997
= 7 5998
imp 5999 86
all 6000
imp 6001 86
* 1 5998
+ 6003 5
= 3022 6004
imp 6005 86
all 6006
imp 6007 86
imp 6008 86
imp 6002 6009
imp 6010 86
v n30
+ 6012 145
+ 4547 17
+ 6014 383
= 6013 6015
imp 6016 86
all 6017
imp 6018 86
imp 6019 86
all 6020
imp 6021 86
imp 6022 426
imp 6023 86
imp 6024 86
all 6025
imp 6026 86
imp 172 6027
imp 6028 86
imp 378 6029
imp 6030 86
imp 6031 86
imp 6011 6032
imp 6033 86
imp 6034 86
all 6035
imp 6036 86
imp 6037 460
imp 6038 86
imp 6039 86
imp 306 6040
imp 6041 86
imp 6042 86
all 6043
imp 6044 86
imp 6045 86
all 6046
imp 6047 86
imp 5996 6048
all 6049
imp 6050 86
imp 5992 6051
imp 6052 86
imp 6053 86
imp 342 6054
imp 6055 86
imp 6056 86
all 6057
imp 6058 86
imp 6059 86
all 6060
imp 6061 86
= 209 5979
imp 6063 86
all 6064
imp 6065 86
+ 5984 124
= 17 6067
imp 6068 86
all 6069
imp 6070 86
imp 6071 86
imp 6066 6072
imp 6073 86
imp 6011 5578
imp 6075 86
imp 6076 86
all 6077
imp 6078 86
imp 6079 460
imp 6080 86
imp 6081 86
imp 306 6082
imp 6083 86
imp 6084 86
all 6085
imp 6086 86
imp 6087 86
all 6088
imp 6089 86
imp 5996 6090
all 6091
imp 6092 86
imp 6074 6093
imp 6094 86
imp 6095 86
imp 342 6096
imp 6097 86
imp 6098 86
all 6099
imp 6100 86
imp 6101 86
all 6102
imp 6103 86
= 343 5979
imp 6105 86
all 6106
imp 6107 86
+ 5984 109
= 17 6109
imp 6110 86
all 6111
imp 6112 86
imp 6113 86
imp 6108 6114
imp 6115 86
* 6012 4424
+ 6117 4548
+ 6118 145
* 6012 4312
* 4547 4424
+ 6120 6121
+ 6122 17
+ 6123 383
= 6119 6124
imp 6125 86
all 6126
imp 6127 86
imp 6128 86
all 6129
imp 6130 86
imp 6131 426
imp 6132 86
imp 6133 86
all 6134
imp 6135 86
imp 172 6136
imp 6137 86
imp 378 6138
imp 6139 86
imp 6140 86
imp 6011 6141
imp 6142 86
imp 6143 86
all 6144
imp 6145 86
imp 6146 460
imp 6147 86
imp 6148 86
imp 306 6149
imp 6150 86
imp 6151 86
all 6152
imp 6153 86
imp 6154 86
all 6155
imp 6156 86
imp 5996 6157
all 6158
imp 6159 86
imp 6116 6160
imp 6161 86
imp 6162 86
imp 342 6163
imp 6164 86
imp 6165 86
all 6166
imp 6167 86
imp 6168 86
all 6169
imp 6170 86
imp 6171 1037
imp 6104 6172
imp 6062 6173
imp 5976 6174
all 6175
all 6176
spec 6177 360 2000
spec 5953 580 6178
spec 5724 124 6179
= 157 5287
imp 6181 86
all 6182
imp 6183 86
imp 6184 5496
all 6185
all 6186
imp 235 5519
all 6188
all 6189
imp 869 5519
all 6191
all 6192
imp 6190 6193
= 1840 838
imp 6195 86
all 6196
imp 6197 86
imp 6198 86
imp 836 6199
imp 6200 86
imp 6201 861
imp 235 6202
all 6203
all 6204
imp 869 6202
all 6206
all 6207
imp 6205 6208
all 6209
spec 875 529 2000
spec 6210 379 6211
spec 6194 381 6212
mp 6187 6213 2000
mp 5499 6180 6214
mp 5476 6215 2000
mp 5413 6216 2000
mp 5351 6217 2000
mp 5183 5286 6218
imp 396 1178
+ 1947 730
+ 2677 732
= 6221 6222
imp 6223 86
all 6224
imp 6225 86
imp 6226 86
all 6227
imp 6228 86
= 360 0
imp 4813 6230
= 360 51
imp 4827 6232
= 360 326
imp 4829 6234
imp 6235 86
imp 6233 6236
imp 6237 86
imp 4815 6238
imp 6239 86
imp 6231 6240
imp 6241 86
imp 6242 86
imp 6229 6243
imp 6244 86
imp 6245 86
all 6246
imp 6247 86
imp 4800 6248
imp 6249 86
imp 6220 6250
imp 6251 86
= 327 109
imp 6253 86
all 6254
imp 6255 86
= 56 124
imp 6257 86
all 6258
imp 6259 86
imp 854 1817
imp 6260 6261
all 6262
imp 6263 86
imp 6256 6264
imp 6265 86
= 327 124
imp 6267 86
all 6268
imp 6269 86
= 56 210
imp 6271 86
all 6272
imp 6273 86
= 1 124
imp 854 6275
imp 6274 6276
all 6277
imp 6278 86
imp 6270 6279
imp 6280 86
imp 1198 6230
imp 1198 86
+ 2787 794
+ 2789 796
= 6284 6285
imp 6286 86
all 6287
imp 6288 86
imp 6289 86
all 6290
imp 6291 86
= 732 5
imp 6293 86
all 6294
imp 6295 86
= 367 0
imp 6296 6297
imp 6296 86
+ 109 1100
= 1099 6300
imp 6301 86
all 6302
imp 6303 86
imp 6304 86
all 6305
imp 6306 86
imp 6307 86
all 6308
imp 6309 86
= 367 51
imp 6310 6311
imp 6310 86
= 367 326
imp 6313 6314
imp 6315 86
imp 6312 6316
imp 6317 86
imp 6299 6318
imp 6319 86
imp 6298 6320
imp 6321 86
imp 6322 86
imp 6292 6323
imp 6324 86
imp 6325 86
all 6326
imp 6327 86
imp 6283 6328
imp 6329 86
imp 6282 6330
imp 6331 86
imp 1198 4670
+ 1893 794
+ 1895 796
= 6334 6335
imp 6336 86
all 6337
imp 6338 86
imp 6339 86
all 6340
imp 6341 86
imp 6296 1178
= 597 51
imp 6310 6344
= 597 326
imp 6313 6346
imp 6347 86
imp 6345 6348
imp 6349 86
imp 6299 6350
imp 6351 86
imp 6343 6352
imp 6353 86
imp 6354 86
imp 6342 6355
imp 6356 86
imp 6357 86
all 6358
imp 6359 86
imp 6283 6360
imp 6361 86
imp 6333 6362
imp 6363 86
imp 1198 171
+ 3878 794
+ 3883 796
= 6366 6367
imp 6368 86
all 6369
imp 6370 86
imp 6371 86
all 6372
imp 6373 86
imp 6296 377
imp 6310 985
imp 6313 988
imp 6377 86
imp 6376 6378
imp 6379 86
imp 6299 6380
imp 6381 86
imp 6375 6382
imp 6383 86
imp 6384 86
imp 6374 6385
imp 6386 86
imp 6387 86
all 6388
imp 6389 86
imp 6283 6390
imp 6391 86
imp 6365 6392
imp 6393 86
= 1027 5176
imp 6395 86
all 6396
imp 6397 86
imp 6398 86
all 6399
imp 6400 86
imp 6394 6401
imp 6364 6402
imp 6332 6403
imp 6281 6404
imp 1162 6405
= 327 210
imp 6407 86
all 6408
imp 6409 86
= 56 580
imp 6411 86
all 6412
imp 6413 86
= 1 210
imp 854 6415
imp 6414 6416
all 6417
imp 6418 86
imp 6410 6419
imp 6420 86
imp 4708 6297
imp 4708 86
+ 2915 1098
+ 2917 1100
= 6424 6425
imp 6426 86
all 6427
imp 6428 86
imp 6429 86
all 6430
imp 6431 86
= 796 5
imp 6433 86
all 6434
imp 6435 86
= 519 0
imp 6436 6437
imp 6436 86
+ 399 4932
+ 109 4929
= 6440 6441
imp 6442 86
all 6443
imp 6444 86
imp 6445 86
all 6446
imp 6447 86
imp 6448 86
all 6449
imp 6450 86
= 519 51
imp 6451 6452
imp 6451 86
= 519 326
imp 6454 6455
imp 6456 86
imp 6453 6457
imp 6458 86
imp 6439 6459
imp 6460 86
imp 6438 6461
imp 6462 86
imp 6463 86
imp 6432 6464
imp 6465 86
imp 6466 86
all 6467
imp 6468 86
imp 6423 6469
imp 6470 86
imp 6422 6471
imp 6472 86
imp 4708 377
+ 1947 1098
+ 2677 1100
= 6475 6476
imp 6477 86
all 6478
imp 6479 86
imp 6480 86
all 6481
imp 6482 86
imp 6436 396
imp 6451 414
imp 6454 417
imp 6486 86
imp 6485 6487
imp 6488 86
imp 6439 6489
imp 6490 86
imp 6484 6491
imp 6492 86
imp 6493 86
imp 6483 6494
imp 6495 86
imp 6496 86
all 6497
imp 6498 86
imp 6423 6499
imp 6500 86
imp 6474 6501
imp 6502 86
imp 4708 171
+ 3952 1098
+ 3957 1100
= 6505 6506
imp 6507 86
all 6508
imp 6509 86
imp 6510 86
all 6511
imp 6512 86
imp 6436 377
imp 6451 985
imp 6454 988
imp 6516 86
imp 6515 6517
imp 6518 86
imp 6439 6519
imp 6520 86
imp 6514 6521
imp 6522 86
imp 6523 86
imp 6513 6524
imp 6525 86
imp 6526 86
all 6527
imp 6528 86
imp 6423 6529
imp 6530 86
imp 6504 6531
imp 6532 86
* 602 109
+ 6534 1029
= 1027 6535
imp 6536 86
all 6537
imp 6538 86
imp 6539 86
all 6540
imp 6541 86
imp 6533 6542
imp 6503 6543
imp 6473 6544
imp 6421 6545
imp 1162 6546
all 6547
= 327 580
imp 6549 86
all 6550
imp 6551 86
= 56 597
imp 6553 86
all 6554
imp 6555 86
= 1 580
imp 854 6557
imp 6556 6558
all 6559
imp 6560 86
imp 6552 6561
imp 6562 86
imp 4668 396
imp 4668 86
+ 3022 4932
+ 3024 4929
= 6566 6567
imp 6568 86
all 6569
imp 6570 86
imp 6571 86
all 6572
imp 6573 86
= 1100 5
imp 6575 86
all 6576
imp 6577 86
imp 6578 1198
imp 6578 86
+ 399 4955
+ 109 1193
= 6581 6582
imp 6583 86
all 6584
imp 6585 86
imp 6586 86
all 6587
imp 6588 86
imp 6589 86
all 6590
imp 6591 86
imp 6592 1214
imp 6592 86
imp 6594 1217
imp 6595 86
imp 6593 6596
imp 6597 86
imp 6580 6598
imp 6599 86
imp 6579 6600
imp 6601 86
imp 6602 86
imp 6574 6603
imp 6604 86
imp 6605 86
all 6606
imp 6607 86
imp 6565 6608
imp 6609 86
imp 6564 6610
imp 6611 86
imp 4668 377
+ 2787 4932
+ 2789 4929
= 6614 6615
imp 6616 86
all 6617
imp 6618 86
imp 6619 86
all 6620
imp 6621 86
imp 6578 396
imp 6592 414
imp 6594 417
imp 6625 86
imp 6624 6626
imp 6627 86
imp 6580 6628
imp 6629 86
imp 6623 6630
imp 6631 86
imp 6632 86
imp 6622 6633
imp 6634 86
imp 6635 86
all 6636
imp 6637 86
imp 6565 6638
imp 6639 86
imp 6613 6640
imp 6641 86
imp 4668 171
+ 3770 4932
+ 3775 4929
= 6644 6645
imp 6646 86
all 6647
imp 6648 86
imp 6649 86
all 6650
imp 6651 86
imp 6578 377
imp 6592 985
imp 6594 988
imp 6655 86
imp 6654 6656
imp 6657 86
imp 6580 6658
imp 6659 86
imp 6653 6660
imp 6661 86
imp 6662 86
imp 6652 6663
imp 6664 86
imp 6665 86
all 6666
imp 6667 86
imp 6565 6668
imp 6669 86
imp 6643 6670
imp 6671 86
imp 6672 1037
imp 6642 6673
imp 6612 6674
imp 6563 6675
imp 1162 6676
all 6677
all 6678
= 327 597
imp 6680 86
all 6681
imp 6682 86
= 56 360
imp 6684 86
all 6685
imp 6686 86
= 1 597
imp 854 6688
imp 6687 6689
all 6690
imp 6691 86
imp 6683 6692
imp 6693 86
imp 4670 396
imp 4670 86
+ 3140 4955
+ 5365 1193
= 6697 6698
imp 6699 86
all 6700
imp 6701 86
imp 6702 86
all 6703
imp 6704 86
= 4929 5
imp 6706 86
all 6707
imp 6708 86
imp 6709 1198
imp 6709 86
+ 399 1181
+ 109 1184
= 6712 6713
imp 6714 86
all 6715
imp 6716 86
imp 6717 86
all 6718
imp 6719 86
imp 6720 86
all 6721
imp 6722 86
imp 6723 1214
imp 6723 86
imp 6725 1217
imp 6726 86
imp 6724 6727
imp 6728 86
imp 6711 6729
imp 6730 86
imp 6710 6731
imp 6732 86
imp 6733 86
imp 6705 6734
imp 6735 86
imp 6736 86
all 6737
imp 6738 86
imp 6696 6739
imp 6740 86
imp 6695 6741
imp 6742 86
imp 4670 377
+ 2915 4955
+ 1238 1193
= 6745 6746
imp 6747 86
all 6748
imp 6749 86
imp 6750 86
all 6751
imp 6752 86
imp 6709 396
imp 6723 414
imp 6725 417
imp 6756 86
imp 6755 6757
imp 6758 86
imp 6711 6759
imp 6760 86
imp 6754 6761
imp 6762 86
imp 6763 86
imp 6753 6764
imp 6765 86
imp 6766 86
all 6767
imp 6768 86
imp 6696 6769
imp 6770 86
imp 6744 6771
imp 6772 86
imp 4670 171
* 3022 580
+ 4041 6775
+ 6776 4955
* 3140 580
+ 6778 4045
+ 6779 17
+ 6780 1193
= 6777 6781
imp 6782 86
all 6783
imp 6784 86
imp 6785 86
all 6786
imp 6787 86
imp 6709 377
imp 6723 985
imp 6725 988
imp 6791 86
imp 6790 6792
imp 6793 86
imp 6711 6794
imp 6795 86
imp 6789 6796
imp 6797 86
imp 6798 86
imp 6788 6799
imp 6800 86
imp 6801 86
all 6802
imp 6803 86
imp 6696 6804
imp 6805 86
imp 6774 6806
imp 6807 86
imp 6808 1037
imp 6773 6809
imp 6743 6810
imp 6694 6811
imp 1162 6812
all 6813
all 6814
all 6815
+ 4157 1181
+ 5623 1184
= 6817 6818
imp 6819 86
all 6820
imp 6821 86
imp 6822 86
all 6823
imp 6824 86
imp 6825 1226
imp 6826 86
imp 6827 86
all 6828
imp 6829 86
imp 1180 6830
imp 6831 86
imp 1179 6832
imp 6833 86
* 4157 597
+ 6835 6778
+ 6836 1181
* 4157 580
* 3140 597
+ 6838 6839
+ 6840 17
+ 6841 1184
= 6837 6842
imp 6843 86
all 6844
imp 6845 86
imp 6846 86
all 6847
imp 6848 86
imp 6849 1294
imp 6850 86
imp 6851 86
all 6852
imp 6853 86
imp 1180 6854
imp 6855 86
imp 1267 6856
imp 6857 86
imp 6858 1037
imp 1266 6859
imp 6834 6860
imp 1177 6861
imp 1162 6862
all 6863
all 6864
all 6865
all 6866
= 327 367
imp 6868 86
all 6869
imp 6870 86
= 56 519
imp 6872 86
all 6873
imp 6874 86
= 1 367
imp 854 6876
imp 6875 6877
all 6878
imp 6879 86
imp 6871 6880
imp 6881 86
imp 6230 396
imp 6230 86
+ 4312 1201
+ 1183 937
= 6885 6886
imp 6887 86
all 6888
imp 6889 86
imp 6890 86
all 6891
imp 6892 86
= 1184 5
imp 6894 86
all 6895
imp 6896 86
imp 6897 1198
imp 6897 86
+ 399 899
+ 109 902
= 6900 6901
imp 6902 86
all 6903
imp 6904 86
imp 6905 86
all 6906
imp 6907 86
imp 6908 86
all 6909
imp 6910 86
imp 6911 1214
imp 6911 86
imp 6913 1217
imp 6914 86
imp 6912 6915
imp 6916 86
imp 6899 6917
imp 6918 86
imp 6898 6919
imp 6920 86
imp 6921 86
imp 6893 6922
imp 6923 86
imp 6924 86
all 6925
imp 6926 86
imp 6884 6927
imp 6928 86
imp 6883 6929
imp 6930 86
imp 6230 377
+ 597 1201
+ 1238 937
= 6933 6934
imp 6935 86
all 6936
imp 6937 86
imp 6938 86
all 6939
imp 6940 86
imp 6897 396
imp 6911 414
imp 6913 417
imp 6944 86
imp 6943 6945
imp 6946 86
imp 6899 6947
imp 6948 86
imp 6942 6949
imp 6950 86
imp 6951 86
imp 6941 6952
imp 6953 86
imp 6954 86
all 6955
imp 6956 86
imp 6884 6957
imp 6958 86
imp 6932 6959
imp 6960 86
imp 6230 171
* 4312 597
+ 6963 1269
+ 6964 1201
* 4312 580
+ 6966 1273
+ 6967 17
+ 6968 937
= 6965 6969
imp 6970 86
all 6971
imp 6972 86
imp 6973 86
all 6974
imp 6975 86
imp 6897 377
imp 6911 985
imp 6913 988
imp 6979 86
imp 6978 6980
imp 6981 86
imp 6899 6982
imp 6983 86
imp 6977 6984
imp 6985 86
imp 6986 86
imp 6976 6987
imp 6988 86
imp 6989 86
all 6990
imp 6991 86
imp 6884 6992
imp 6993 86
imp 6962 6994
imp 6995 86
imp 6996 1037
imp 6961 6997
imp 6931 6998
imp 6882 6999
imp 1162 7000
all 7001
all 7002
all 7003
all 7004
all 7005
= 327 519
imp 7007 86
all 7008
imp 7009 86
= 56 602
imp 7011 86
all 7012
imp 7013 86
imp 854 5164
imp 7014 7015
all 7016
imp 7017 86
imp 7010 7018
imp 7019 86
imp 6297 396
imp 6297 86
+ 1183 902
= 911 7023
imp 7024 86
all 7025
imp 7026 86
imp 7027 86
all 7028
imp 7029 86
= 937 5
imp 7031 86
all 7032
imp 7033 86
imp 7034 1198
imp 7034 86
+ 109 946
= 945 7037
imp 7038 86
all 7039
imp 7040 86
imp 7041 86
all 7042
imp 7043 86
imp 7044 86
all 7045
imp 7046 86
imp 7047 1214
imp 7047 86
imp 7049 1217
imp 7050 86
imp 7048 7051
imp 7052 86
imp 7036 7053
imp 7054 86
imp 7035 7055
imp 7056 86
imp 7057 86
imp 7030 7058
imp 7059 86
imp 7060 86
all 7061
imp 7062 86
imp 7022 7063
imp 7064 86
imp 7021 7065
imp 7066 86
imp 6297 377
+ 597 899
+ 1238 902
= 7069 7070
imp 7071 86
all 7072
imp 7073 86
imp 7074 86
all 7075
imp 7076 86
imp 7034 396
imp 7047 414
imp 7049 417
imp 7080 86
imp 7079 7081
imp 7082 86
imp 7036 7083
imp 7084 86
imp 7078 7085
imp 7086 86
imp 7087 86
imp 7077 7088
imp 7089 86
imp 7090 86
all 7091
imp 7092 86
imp 7022 7093
imp 7094 86
imp 7068 7095
imp 7096 86
imp 6297 171
+ 1270 899
+ 1275 902
= 7099 7100
imp 7101 86
all 7102
imp 7103 86
imp 7104 86
all 7105
imp 7106 86
imp 7034 377
imp 7047 985
imp 7049 988
imp 7110 86
imp 7109 7111
imp 7112 86
imp 7036 7113
imp 7114 86
imp 7108 7115
imp 7116 86
imp 7117 86
imp 7107 7118
imp 7119 86
imp 7120 86
all 7121
imp 7122 86
imp 7022 7123
imp 7124 86
imp 7098 7125
imp 7126 86
imp 7127 1037
imp 7097 7128
imp 7067 7129
imp 7020 7130
imp 1162 7131
all 7132
all 7133
all 7134
all 7135
all 7136
all 7137
spec 1315 17 2000
spec 7138 1353 7139
spec 7006 1355 7140
spec 6867 618 7141
spec 6816 620 7142
spec 6679 597 7143
spec 6548 210 7144
spec 6406 109 7145
mp 1162 7146 2000
mp 6266 7147 2000
mp 6252 7148 2000
mp 4847 7149 2000
mp 4877 7150 2000
mp 5175 6219 7151
subst 5163 1028 367 5167 7152
subst 4886 4887 4699 5154 7153
intro 7154
imp 3891 4722
imp 7156 86
imp 7157 86
all 7158
imp 7159 86
imp 172 7160
imp 7161 86
imp 4709 7162
imp 7163 86
= 343 4747
imp 7165 86
all 7166
imp 7167 86
+ 4752 109
= 620 7169
imp 7170 86
all 7171
imp 7172 86
imp 7173 86
imp 7168 7174
imp 7175 86
s 529
* 7177 620
s 7178
= 157 7179
imp 7180 86
all 7181
imp 7182 86
* 1 7179
+ 7184 17
= 618 7185
imp 7186 86
all 7187
imp 7188 86
imp 7189 86
imp 7183 7190
imp 7191 86
= 7 7179
imp 7193 86
all 7194
imp 7195 86
+ 7184 5
= 618 7197
imp 7198 86
all 7199
imp 7200 86
imp 7201 86
imp 7196 7202
imp 7203 86
imp 7204 101
imp 7192 7205
* 5287 618
s 7207
= 157 7208
imp 7209 86
all 7210
imp 7211 86
* 1 7208
+ 7213 17
= 1355 7214
imp 7215 86
all 7216
imp 7217 86
imp 7218 86
imp 7212 7219
imp 7220 86
= 7 7208
imp 7222 86
all 7223
imp 7224 86
+ 7213 5
= 1355 7226
imp 7227 86
all 7228
imp 7229 86
imp 7230 86
imp 7225 7231
imp 7232 86
imp 7233 101
imp 7221 7234
all 7235
* 231 1355
s 7237
= 157 7238
imp 7239 86
all 7240
imp 7241 86
* 1 7238
+ 7243 17
= 1353 7244
imp 7245 86
all 7246
imp 7247 86
imp 7248 86
imp 7242 7249
imp 7250 86
= 7 7238
imp 7252 86
all 7253
imp 7254 86
+ 7243 5
= 1353 7256
imp 7257 86
all 7258
imp 7259 86
imp 7260 86
imp 7255 7261
imp 7262 86
imp 7263 101
imp 7251 7264
all 7265
all 7266
= 1840 299
imp 7268 86
all 7269
imp 7270 86
imp 7271 86
imp 297 7272
imp 7273 86
= 1840 311
imp 7275 86
all 7276
imp 7277 86
imp 7278 86
imp 310 7279
imp 7280 86
imp 7281 101
imp 7274 7282
all 7283
all 7284
all 7285
spec 324 529 2000
spec 7286 379 7287
spec 7267 381 7288
spec 7236 1 7289
spec 7206 17 7290
mp 4760 7291 2000
mp 7176 7292 2000
subst 7164 1 17 7293 2000
mp 4877 7155 7294
intro 7295
imp 171 4670
imp 395 1178
imp 413 6344
imp 416 6346
imp 7300 86
imp 7299 7301
imp 7302 86
imp 398 7303
imp 7304 86
imp 7298 7305
imp 7306 86
imp 7307 86
imp 1903 7308
imp 7309 86
imp 7310 86
all 7311
imp 7312 86
imp 172 7313
imp 7314 86
imp 7297 7315
imp 7316 86
= 157 4747
imp 7318 86
all 7319
imp 7320 86
+ 4752 17
= 620 7322
imp 7323 86
all 7324
imp 7325 86
imp 7326 86
imp 7321 7327
imp 7328 86
= 343 7179
imp 7330 86
all 7331
imp 7332 86
+ 7184 109
= 618 7334
imp 7335 86
all 7336
imp 7337 86
imp 7338 86
imp 7333 7339
imp 7340 86
= 17 1
imp 7204 7342
imp 7341 7343
spec 7236 5 7289
spec 7344 17 7345
mp 7329 7346 2000
mp 7176 7347 2000
subst 7317 5 17 7348 2000
mp 4847 7296 7349
intro 7350
mp 4783 2000 2000
intro 7352
intro 7353
mp 4785 2000 7354
intro 7355
dne 7356
mp 4783 7351 7357
intro 7358
mp 4760 2000 2000
intro 7360
intro 7361
mp 4785 2000 7362
intro 7363
dne 7364
mp 4760 7359 7365
intro 7366
mp 4786 7367 2000
mp 4798 2000 7368
intro 7369
gen 7370
mp 4788 2000 7371
intro 7372
dne 7373
intro 7374
mp 4731 2000 2000
intro 7376
intro 7377
mp 4733 2000 7378
intro 7379
dne 7380
mp 4731 7375 7381
intro 7382
mp 4110 2000 2000
intro 7384
intro 7385
mp 4733 2000 7386
intro 7387
dne 7388
mp 4110 7383 7389
intro 7390
mp 4734 7391 2000
mp 4745 2000 7392
intro 7393
gen 7394
mp 4736 2000 7395
intro 7396
dne 7397
intro 7398
= 5414 3436
imp 7400 86
all 7401
imp 7402 86
= 5523 3748
imp 7404 86
all 7405
imp 7406 86
imp 4110 861
imp 7407 7408
= 157 4006
imp 7410 86
all 7411
imp 7412 86
* 156 529
s 7414
= 7 7415
imp 7416 86
all 7417
imp 7418 86
* 1 7415
+ 7420 5
= 620 7421
imp 7422 86
all 7423
imp 7424 86
imp 7425 86
imp 7419 7426
imp 7427 86
imp 7428 861
imp 7413 7429
all 7430
spec 7431 519 2000
spec 7409 1 7432
spec 89 3253 2000
mp 7403 7433 7434
mp 3838 7435 2000
mp 861 7399 7436
intro 7437
mp 4692 2000 2000
intro 7439
intro 7440
mp 4694 2000 7441
intro 7442
dne 7443
mp 4692 7438 7444
intro 7445
mp 3838 2000 2000
intro 7447
intro 7448
mp 4694 2000 7449
intro 7450
dne 7451
mp 3838 7446 7452
intro 7453
mp 4695 7454 2000
mp 4707 2000 7455
intro 7456
gen 7457
mp 4697 2000 7458
intro 7459
dne 7460
intro 7461
mp 3844 2000 2000
intro 7463
intro 7464
mp 3846 2000 7465
intro 7466
dne 7467
mp 3844 7462 7468
intro 7469
mp 3843 2000 2000
intro 7471
intro 7472
mp 3846 2000 7473
intro 7474
dne 7475
mp 3843 7470 7476
intro 7477
mp 3847 2000 2000
intro 7479
intro 7480
mp 3849 2000 7481
intro 7482
dne 7483
mp 3847 7478 7484
intro 7485
mp 3823 2000 2000
intro 7487
intro 7488
mp 3849 2000 7489
intro 7490
dne 7491
mp 3823 7486 7492
intro 7493
mp 3850 7494 2000
mp 4667 2000 7495
intro 7496
gen 7497
mp 3852 2000 7498
intro 7499
dne 7500
mp 4658 2000 7501
intro 7502
gen 7503
mp 3855 4648 7504
intro 7505
dne 7506
intro 7507
mp 3323 2000 2000
intro 7509
intro 7510
mp 3325 2000 7511
intro 7512
dne 7513
mp 3323 7508 7514
intro 7515
mp 3322 2000 2000
intro 7517
intro 7518
mp 3325 2000 7519
intro 7520
dne 7521
mp 3322 7516 7522
intro 7523
mp 3326 2000 2000
intro 7525
intro 7526
mp 3328 2000 7527
intro 7528
dne 7529
mp 3326 7524 7530
intro 7531
mp 3302 2000 2000
intro 7533
intro 7534
mp 3328 2000 7535
intro 7536
dne 7537
mp 3302 7532 7538
intro 7539
mp 3329 7540 2000
mp 3747 2000 7541
intro 7542
gen 7543
mp 3331 2000 7544
intro 7545
dne 7546
mp 3738 2000 7547
intro 7548
gen 7549
mp 3334 3729 7550
intro 7551
dne 7552
intro 7553
mp 2565 2000 2000
intro 7555
intro 7556
mp 2567 2000 7557
intro 7558
dne 7559
mp 2565 7554 7560
intro 7561
mp 2564 2000 2000
intro 7563
intro 7564
mp 2567 2000 7565
intro 7566
dne 7567
mp 2564 7562 7568
intro 7569
mp 2568 2000 2000
intro 7571
intro 7572
mp 2570 2000 7573
intro 7574
dne 7575
mp 2568 7570 7576
intro 7577
mp 2544 2000 2000
intro 7579
intro 7580
mp 2570 2000 7581
intro 7582
dne 7583
mp 2544 7578 7584
intro 7585
mp 2571 7586 2000
mp 3252 2000 7587
intro 7588
gen 7589
mp 2573 2000 7590
intro 7591
dne 7592
mp 3242 2000 7593
intro 7594
gen 7595
mp 2576 3233 7596
intro 7597
dne 7598
intro 7599
intro 7600
intro 7601
intro 7602
gen 7603
gen 7604
gen 7605
intro 7606
gen 7607
mp 1582 2479 7608
intro 7609
gen 7610
gen 7611
gen 7612
gen 7613
gen 7614
gen 7615
intro 7616
mp 1232 2000 2000
intro 7618
intro 7619
mp 1234 2000 7620
intro 7621
dne 7622
mp 1180 7623 2000
+ 360 1201
+ 597 17
+ 7626 937
= 7625 7627
imp 7628 86
all 7629
imp 7630 86
imp 7631 86
all 7632
imp 7633 86
imp 7634 6922
imp 7635 86
imp 7636 86
all 7637
imp 7638 86
imp 6884 7639
imp 7640 86
imp 6883 7641
mp 7640 2000 2000
intro 7643
intro 7644
mp 7642 2000 7645
intro 7646
dne 7647
mp 6884 7648 2000
+ 927 17
+ 7650 902
= 924 7651
imp 7652 86
all 7653
imp 7654 86
imp 7655 86
all 7656
imp 7657 86
imp 7658 7058
imp 7659 86
imp 7660 86
all 7661
imp 7662 86
imp 7022 7663
imp 7664 86
imp 7021 7665
mp 7664 2000 2000
intro 7667
intro 7668
mp 7666 2000 7669
intro 7670
dne 7671
mp 7022 7672 2000
= 937 17
imp 7674 86
all 7675
imp 7676 86
imp 7677 4708
imp 7677 86
+ 124 946
= 945 7680
imp 7681 86
all 7682
imp 7683 86
imp 7684 86
all 7685
imp 7686 86
imp 7687 86
all 7688
imp 7689 86
imp 7690 4763
imp 7690 86
imp 7692 4765
imp 7693 86
imp 7691 7694
imp 7695 86
imp 7679 7696
imp 7697 86
imp 7678 7698
imp 7699 86
= 937 109
imp 7701 86
all 7702
imp 7703 86
imp 7704 4668
imp 7704 86
+ 210 946
= 945 7707
imp 7708 86
all 7709
imp 7710 86
imp 7711 86
all 7712
imp 7713 86
imp 7714 86
all 7715
imp 7716 86
imp 7717 4711
imp 7717 86
imp 7719 4713
imp 7720 86
imp 7718 7721
imp 7722 86
imp 7706 7723
imp 7724 86
imp 7705 7725
imp 7726 86
+ 360 109
+ 7728 902
= 911 7729
imp 7730 86
all 7731
imp 7732 86
imp 7733 86
all 7734
imp 7735 86
+ 519 124
+ 7737 902
= 900 7738
imp 7739 86
all 7740
imp 7741 86
imp 7742 86
all 7743
imp 7744 86
= 327 381
imp 7746 86
all 7747
imp 7748 86
= 56 379
imp 7750 86
all 7751
imp 7752 86
imp 854 4891
imp 7753 7754
all 7755
imp 7756 86
imp 7749 7757
imp 7758 86
+ 381 944
+ 602 210
+ 7761 946
= 7760 7762
imp 7763 86
all 7764
imp 7765 86
imp 7766 86
all 7767
imp 7768 86
+ 519 944
+ 367 124
+ 7771 946
= 7770 7772
imp 7773 86
all 7774
imp 7775 86
imp 7776 86
all 7777
imp 7778 86
+ 4640 921
+ 7780 944
* 381 367
+ 7782 4699
+ 7783 109
+ 7784 946
= 7781 7785
imp 7786 86
all 7787
imp 7788 86
imp 7789 86
all 7790
imp 7791 86
= 902 124
imp 7793 86
all 7794
imp 7795 86
imp 7796 4670
imp 7796 86
* 529 5
+ 399 7799
* 529 1
+ 580 7801
= 7800 7802
imp 7803 86
all 7804
imp 7805 86
imp 7806 86
all 7807
imp 7808 86
imp 7809 86
all 7810
imp 7811 86
imp 7812 4672
imp 7812 86
imp 7814 4674
imp 7815 86
imp 7813 7816
imp 7817 86
imp 7798 7818
imp 7819 86
imp 7797 7820
imp 7821 86
= 902 109
imp 7823 86
all 7824
imp 7825 86
imp 7826 4668
imp 7826 86
+ 210 7801
= 7800 7829
imp 7830 86
all 7831
imp 7832 86
imp 7833 86
all 7834
imp 7835 86
imp 7836 86
all 7837
imp 7838 86
imp 7839 4711
imp 7839 86
imp 7841 4713
imp 7842 86
imp 7840 7843
imp 7844 86
imp 7828 7845
imp 7846 86
imp 7827 7847
imp 7848 86
= 902 17
imp 7850 86
all 7851
imp 7852 86
imp 7853 171
imp 7853 86
+ 124 7801
= 7800 7856
imp 7857 86
all 7858
imp 7859 86
imp 7860 86
all 7861
imp 7862 86
imp 7863 86
all 7864
imp 7865 86
imp 7866 486
imp 7866 86
imp 7868 1016
imp 7869 86
imp 7867 7870
imp 7871 86
imp 7855 7872
imp 7873 86
imp 7854 7874
imp 7875 86
= 1027 3740
imp 7877 86
all 7878
imp 7879 86
imp 7880 86
all 7881
imp 7882 86
imp 7876 7883
imp 7849 7884
imp 7822 7885
imp 7792 7886
imp 7779 7887
imp 7769 7888
imp 7759 7889
= 327 379
imp 7891 86
all 7892
imp 7893 86
= 56 529
imp 7895 86
all 7896
imp 7897 86
= 1 379
imp 854 7899
imp 7898 7900
all 7901
imp 7902 86
imp 7894 7903
imp 7904 86
+ 379 7799
+ 381 580
+ 7907 7801
= 7906 7908
imp 7909 86
all 7910
imp 7911 86
imp 7912 86
all 7913
imp 7914 86
+ 602 7799
+ 519 210
+ 7917 7801
= 7916 7918
imp 7919 86
all 7920
imp 7921 86
imp 7922 86
all 7923
imp 7924 86
+ 4641 7799
+ 4638 124
+ 7927 7801
= 7926 7928
imp 7929 86
all 7930
imp 7931 86
imp 7932 86
all 7933
imp 7934 86
= 946 210
imp 7936 86
all 7937
imp 7938 86
imp 7939 1178
imp 7939 86
* 620 5
+ 399 7942
* 620 1
+ 597 7944
= 7943 7945
imp 7946 86
all 7947
imp 7948 86
imp 7949 86
all 7950
imp 7951 86
imp 7952 86
all 7953
imp 7954 86
imp 7955 6344
imp 7955 86
imp 7957 6346
imp 7958 86
imp 7956 7959
imp 7960 86
imp 7941 7961
imp 7962 86
imp 7940 7963
imp 7964 86
= 946 124
imp 7966 86
all 7967
imp 7968 86
imp 7969 377
imp 7969 86
+ 580 7944
= 7943 7972
imp 7973 86
all 7974
imp 7975 86
imp 7976 86
all 7977
imp 7978 86
imp 7979 86
all 7980
imp 7981 86
imp 7982 985
imp 7982 86
imp 7984 988
imp 7985 86
imp 7983 7986
imp 7987 86
imp 7971 7988
imp 7989 86
imp 7970 7990
imp 7991 86
= 946 109
imp 7993 86
all 7994
imp 7995 86
imp 7996 171
imp 7996 86
+ 210 7944
= 7943 7999
imp 8000 86
all 8001
imp 8002 86
imp 8003 86
all 8004
imp 8005 86
imp 8006 86
all 8007
imp 8008 86
imp 8009 486
imp 8009 86
imp 8011 1016
imp 8012 86
imp 8010 8013
imp 8014 86
imp 7998 8015
imp 8016 86
imp 7997 8017
imp 8018 86
+ 5248 1029
= 1027 8020
imp 8021 86
all 8022
imp 8023 86
imp 8024 86
all 8025
imp 8026 86
imp 8019 8027
imp 7992 8028
imp 7965 8029
imp 7935 8030
imp 7925 8031
imp 7915 8032
imp 7905 8033
all 8034
= 327 529
imp 8036 86
all 8037
imp 8038 86
= 56 620
imp 8040 86
all 8041
imp 8042 86
= 1 529
imp 854 8044
imp 8043 8045
all 8046
imp 8047 86
imp 8039 8048
imp 8049 86
+ 529 7942
+ 379 597
+ 8052 7944
= 8051 8053
imp 8054 86
all 8055
imp 8056 86
imp 8057 86
all 8058
imp 8059 86
+ 381 7942
+ 602 580
+ 8062 7944
= 8061 8063
imp 8064 86
all 8065
imp 8066 86
imp 8067 86
all 8068
imp 8069 86
* 529 381
+ 8071 4639
+ 8072 7942
* 529 602
+ 8074 4790
+ 8075 210
+ 8076 7944
= 8073 8077
imp 8078 86
all 8079
imp 8080 86
imp 8081 86
all 8082
imp 8083 86
= 7801 580
imp 8085 86
all 8086
imp 8087 86
imp 8088 396
imp 8088 86
* 618 5
+ 399 8091
* 618 1
+ 360 8093
= 8092 8094
imp 8095 86
all 8096
imp 8097 86
imp 8098 86
all 8099
imp 8100 86
imp 8101 86
all 8102
imp 8103 86
imp 8104 414
imp 8104 86
imp 8106 417
imp 8107 86
imp 8105 8108
imp 8109 86
imp 8090 8110
imp 8111 86
imp 8089 8112
imp 8113 86
= 7801 210
imp 8115 86
all 8116
imp 8117 86
imp 8118 377
imp 8118 86
+ 597 8093
= 8092 8121
imp 8122 86
all 8123
imp 8124 86
imp 8125 86
all 8126
imp 8127 86
imp 8128 86
all 8129
imp 8130 86
imp 8131 985
imp 8131 86
imp 8133 988
imp 8134 86
imp 8132 8135
imp 8136 86
imp 8120 8137
imp 8138 86
imp 8119 8139
imp 8140 86
= 7801 124
imp 8142 86
all 8143
imp 8144 86
imp 8145 171
imp 8145 86
+ 580 8093
= 8092 8148
imp 8149 86
all 8150
imp 8151 86
imp 8152 86
all 8153
imp 8154 86
imp 8155 86
all 8156
imp 8157 86
imp 8158 486
imp 8158 86
imp 8160 1016
imp 8161 86
imp 8159 8162
imp 8163 86
imp 8147 8164
imp 8165 86
imp 8146 8166
imp 8167 86
imp 8168 1037
imp 8141 8169
imp 8114 8170
imp 8084 8171
imp 8070 8172
imp 8060 8173
imp 8050 8174
all 8175
all 8176
= 327 620
imp 8178 86
all 8179
imp 8180 86
= 56 618
imp 8182 86
all 8183
imp 8184 86
= 1 620
imp 854 8186
imp 8185 8187
all 8188
imp 8189 86
imp 8181 8190
imp 8191 86
+ 620 8091
+ 529 360
+ 8194 8093
= 8193 8195
imp 8196 86
all 8197
imp 8198 86
imp 8199 86
all 8200
imp 8201 86
+ 379 8091
+ 381 597
+ 8204 8093
= 8203 8205
imp 8206 86
all 8207
imp 8208 86
imp 8209 86
all 8210
imp 8211 86
* 620 379
+ 8213 8071
+ 8214 8091
* 620 381
* 529 379
+ 8216 8217
+ 8218 210
+ 8219 8093
= 8215 8220
imp 8221 86
all 8222
imp 8223 86
imp 8224 86
all 8225
imp 8226 86
= 7944 597
imp 8228 86
all 8229
imp 8230 86
imp 8231 396
imp 8231 86
* 1355 5
+ 399 8234
* 1355 1
+ 367 8236
= 8235 8237
imp 8238 86
all 8239
imp 8240 86
imp 8241 86
all 8242
imp 8243 86
imp 8244 86
all 8245
imp 8246 86
imp 8247 414
imp 8247 86
imp 8249 417
imp 8250 86
imp 8248 8251
imp 8252 86
imp 8233 8253
imp 8254 86
imp 8232 8255
imp 8256 86
= 7944 580
imp 8258 86
all 8259
imp 8260 86
imp 8261 377
imp 8261 86
+ 360 8236
= 8235 8264
imp 8265 86
all 8266
imp 8267 86
imp 8268 86
all 8269
imp 8270 86
imp 8271 86
all 8272
imp 8273 86
imp 8274 985
imp 8274 86
imp 8276 988
imp 8277 86
imp 8275 8278
imp 8279 86
imp 8263 8280
imp 8281 86
imp 8262 8282
imp 8283 86
= 7944 124
imp 8285 86
all 8286
imp 8287 86
imp 8288 171
imp 8288 86
+ 580 8236
= 8235 8291
imp 8292 86
all 8293
imp 8294 86
imp 8295 86
all 8296
imp 8297 86
imp 8298 86
all 8299
imp 8300 86
imp 8301 486
imp 8301 86
imp 8303 1016
imp 8304 86
imp 8302 8305
imp 8306 86
imp 8290 8307
imp 8308 86
imp 8289 8309
imp 8310 86
imp 8311 1037
imp 8284 8312
imp 8257 8313
imp 8227 8314
imp 8212 8315
imp 8202 8316
imp 8192 8317
all 8318
all 8319
all 8320
= 327 618
imp 8322 86
all 8323
imp 8324 86
= 56 1355
imp 8326 86
all 8327
imp 8328 86
= 1 618
imp 854 8330
imp 8329 8331
all 8332
imp 8333 86
imp 8325 8334
imp 8335 86
+ 618 8234
+ 620 367
+ 8338 8236
= 8337 8339
imp 8340 86
all 8341
imp 8342 86
imp 8343 86
all 8344
imp 8345 86
+ 529 8234
+ 379 580
+ 8348 8236
= 8347 8349
imp 8350 86
all 8351
imp 8352 86
imp 8353 86
all 8354
imp 8355 86
+ 1745 8213
+ 8357 8234
* 618 379
* 620 529
+ 8359 8360
+ 8361 210
+ 8362 8236
= 8358 8363
imp 8364 86
all 8365
imp 8366 86
imp 8367 86
all 8368
imp 8369 86
= 8093 360
imp 8371 86
all 8372
imp 8373 86
imp 8374 396
imp 8374 86
* 1353 5
+ 399 8377
* 1353 1
+ 519 8379
= 8378 8380
imp 8381 86
all 8382
imp 8383 86
imp 8384 86
all 8385
imp 8386 86
imp 8387 86
all 8388
imp 8389 86
imp 8390 414
imp 8390 86
imp 8392 417
imp 8393 86
imp 8391 8394
imp 8395 86
imp 8376 8396
imp 8397 86
imp 8375 8398
imp 8399 86
= 8093 210
imp 8401 86
all 8402
imp 8403 86
imp 8404 377
imp 8404 86
+ 597 8379
= 8378 8407
imp 8408 86
all 8409
imp 8410 86
imp 8411 86
all 8412
imp 8413 86
imp 8414 86
all 8415
imp 8416 86
imp 8417 985
imp 8417 86
imp 8419 988
imp 8420 86
imp 8418 8421
imp 8422 86
imp 8406 8423
imp 8424 86
imp 8405 8425
imp 8426 86
= 8093 124
imp 8428 86
all 8429
imp 8430 86
imp 8431 171
imp 8431 86
+ 580 8379
= 8378 8434
imp 8435 86
all 8436
imp 8437 86
imp 8438 86
all 8439
imp 8440 86
imp 8441 86
all 8442
imp 8443 86
imp 8444 486
imp 8444 86
imp 8446 1016
imp 8447 86
imp 8445 8448
imp 8449 86
imp 8433 8450
imp 8451 86
imp 8432 8452
imp 8453 86
imp 8454 1037
imp 8427 8455
imp 8400 8456
imp 8370 8457
imp 8356 8458
imp 8346 8459
imp 8336 8460
all 8461
all 8462
all 8463
all 8464
= 327 1355
imp 8466 86
all 8467
imp 8468 86
= 56 1353
imp 8470 86
all 8471
imp 8472 86
= 1 1355
imp 854 8474
imp 8473 8475
all 8476
imp 8477 86
imp 8469 8478
imp 8479 86
+ 1355 8377
+ 618 597
+ 8482 8379
= 8481 8483
imp 8484 86
all 8485
imp 8486 86
imp 8487 86
all 8488
imp 8489 86
+ 620 8377
+ 529 580
+ 8492 8379
= 8491 8493
imp 8494 86
all 8495
imp 8496 86
imp 8497 86
all 8498
imp 8499 86
+ 1746 8377
+ 1750 210
+ 8502 8379
= 8501 8503
imp 8504 86
all 8505
imp 8506 86
imp 8507 86
all 8508
imp 8509 86
= 8236 580
imp 8511 86
all 8512
imp 8513 86
imp 8514 396
imp 8514 86
* 1840 5
+ 399 8517
* 1840 1
+ 360 8519
= 8518 8520
imp 8521 86
all 8522
imp 8523 86
imp 8524 86
all 8525
imp 8526 86
imp 8527 86
all 8528
imp 8529 86
imp 8530 414
imp 8530 86
imp 8532 417
imp 8533 86
imp 8531 8534
imp 8535 86
imp 8516 8536
imp 8537 86
imp 8515 8538
imp 8539 86
= 8236 210
imp 8541 86
all 8542
imp 8543 86
imp 8544 377
imp 8544 86
+ 597 8519
= 8518 8547
imp 8548 86
all 8549
imp 8550 86
imp 8551 86
all 8552
imp 8553 86
imp 8554 86
all 8555
imp 8556 86
imp 8557 985
imp 8557 86
imp 8559 988
imp 8560 86
imp 8558 8561
imp 8562 86
imp 8546 8563
imp 8564 86
imp 8545 8565
imp 8566 86
= 8236 124
imp 8568 86
all 8569
imp 8570 86
imp 8571 171
imp 8571 86
+ 580 8519
= 8518 8574
imp 8575 86
all 8576
imp 8577 86
imp 8578 86
all 8579
imp 8580 86
imp 8581 86
all 8582
imp 8583 86
imp 8584 486
imp 8584 86
imp 8586 1016
imp 8587 86
imp 8585 8588
imp 8589 86
imp 8573 8590
imp 8591 86
imp 8572 8592
imp 8593 86
imp 8594 1037
imp 8567 8595
imp 8540 8596
imp 8510 8597
imp 8500 8598
imp 8490 8599
imp 8480 8600
all 8601
all 8602
all 8603
all 8604
all 8605
= 327 1353
imp 8607 86
all 8608
imp 8609 86
= 56 1840
imp 8611 86
all 8612
imp 8613 86
= 1 1353
imp 854 8615
imp 8614 8616
all 8617
imp 8618 86
imp 8610 8619
imp 8620 86
+ 1353 8517
+ 1355 597
+ 8623 8519
= 8622 8624
imp 8625 86
all 8626
imp 8627 86
imp 8628 86
all 8629
imp 8630 86
+ 618 8517
+ 912 8519
= 8632 8633
imp 8634 86
all 8635
imp 8636 86
imp 8637 86
all 8638
imp 8639 86
* 1355 360
+ 1417 8641
+ 8642 8517
* 1353 360
+ 8644 1422
+ 8645 210
+ 8646 8519
= 8643 8647
imp 8648 86
all 8649
imp 8650 86
imp 8651 86
all 8652
imp 8653 86
= 8379 580
imp 8655 86
all 8656
imp 8657 86
imp 8658 396
imp 8658 86
* 1893 5
+ 399 8661
* 1893 1
+ 360 8663
= 8662 8664
imp 8665 86
all 8666
imp 8667 86
imp 8668 86
all 8669
imp 8670 86
imp 8671 86
all 8672
imp 8673 86
imp 8674 414
imp 8674 86
imp 8676 417
imp 8677 86
imp 8675 8678
imp 8679 86
imp 8660 8680
imp 8681 86
imp 8659 8682
imp 8683 86
= 8379 210
imp 8685 86
all 8686
imp 8687 86
imp 8688 377
imp 8688 86
+ 597 8663
= 8662 8691
imp 8692 86
all 8693
imp 8694 86
imp 8695 86
all 8696
imp 8697 86
imp 8698 86
all 8699
imp 8700 86
imp 8701 985
imp 8701 86
imp 8703 988
imp 8704 86
imp 8702 8705
imp 8706 86
imp 8690 8707
imp 8708 86
imp 8689 8709
imp 8710 86
= 8379 124
imp 8712 86
all 8713
imp 8714 86
imp 8715 171
imp 8715 86
+ 580 8663
= 8662 8718
imp 8719 86
all 8720
imp 8721 86
imp 8722 86
all 8723
imp 8724 86
imp 8725 86
all 8726
imp 8727 86
imp 8728 486
imp 8728 86
imp 8730 1016
imp 8731 86
imp 8729 8732
imp 8733 86
imp 8717 8734
imp 8735 86
imp 8716 8736
imp 8737 86
imp 8738 1037
imp 8711 8739
imp 8684 8740
imp 8654 8741
imp 8640 8742
imp 8631 8743
imp 8621 8744
all 8745
all 8746
all 8747
all 8748
all 8749
all 8750
= 327 1840
imp 8752 86
all 8753
imp 8754 86
= 56 1893
imp 8756 86
all 8757
imp 8758 86
= 1 1840
imp 854 8760
imp 8759 8761
all 8762
imp 8763 86
imp 8755 8764
imp 8765 86
+ 1840 8661
+ 1353 597
+ 8768 8663
= 8767 8769
imp 8770 86
all 8771
imp 8772 86
imp 8773 86
all 8774
imp 8775 86
+ 367 8661
+ 912 8663
= 8777 8778
imp 8779 86
all 8780
imp 8781 86
imp 8782 86
all 8783
imp 8784 86
* 1840 367
+ 8786 8644
+ 8787 8661
* 1840 360
* 1353 367
+ 8789 8790
+ 8791 210
+ 8792 8663
= 8788 8793
imp 8794 86
all 8795
imp 8796 86
imp 8797 86
all 8798
imp 8799 86
= 8519 580
imp 8801 86
all 8802
imp 8803 86
imp 8804 396
imp 8804 86
* 1947 5
+ 399 8807
* 1947 1
+ 360 8809
= 8808 8810
imp 8811 86
all 8812
imp 8813 86
imp 8814 86
all 8815
imp 8816 86
imp 8817 86
all 8818
imp 8819 86
imp 8820 414
imp 8820 86
imp 8822 417
imp 8823 86
imp 8821 8824
imp 8825 86
imp 8806 8826
imp 8827 86
imp 8805 8828
imp 8829 86
= 8519 210
imp 8831 86
all 8832
imp 8833 86
imp 8834 377
imp 8834 86
+ 597 8809
= 8808 8837
imp 8838 86
all 8839
imp 8840 86
imp 8841 86
all 8842
imp 8843 86
imp 8844 86
all 8845
imp 8846 86
imp 8847 985
imp 8847 86
imp 8849 988
imp 8850 86
imp 8848 8851
imp 8852 86
imp 8836 8853
imp 8854 86
imp 8835 8855
imp 8856 86
= 8519 124
imp 8858 86
all 8859
imp 8860 86
imp 8861 171
imp 8861 86
+ 580 8809
= 8808 8864
imp 8865 86
all 8866
imp 8867 86
imp 8868 86
all 8869
imp 8870 86
imp 8871 86
all 8872
imp 8873 86
imp 8874 486
imp 8874 86
imp 8876 1016
imp 8877 86
imp 8875 8878
imp 8879 86
imp 8863 8880
imp 8881 86
imp 8862 8882
imp 8883 86
imp 8884 1037
imp 8857 8885
imp 8830 8886
imp 8800 8887
imp 8785 8888
imp 8776 8889
imp 8766 8890
all 8891
all 8892
all 8893
all 8894
all 8895
all 8896
all 8897
= 327 1893
imp 8899 86
all 8900
imp 8901 86
= 56 1947
imp 8903 86
all 8904
imp 8905 86
= 1 1893
imp 854 8907
imp 8906 8908
all 8909
imp 8910 86
imp 8902 8911
imp 8912 86
+ 1893 8807
+ 901 8809
= 8914 8915
imp 8916 86
all 8917
imp 8918 86
imp 8919 86
all 8920
imp 8921 86
+ 367 8807
+ 912 8809
= 8923 8924
imp 8925 86
all 8926
imp 8927 86
imp 8928 86
all 8929
imp 8930 86
* 1893 367
+ 8932 922
+ 8933 8807
* 1893 360
+ 8935 926
+ 8936 210
+ 8937 8809
= 8934 8938
imp 8939 86
all 8940
imp 8941 86
imp 8942 86
all 8943
imp 8944 86
= 8663 580
imp 8946 86
all 8947
imp 8948 86
imp 8949 396
imp 8949 86
* 2787 5
+ 399 8952
* 2787 1
+ 360 8954
= 8953 8955
imp 8956 86
all 8957
imp 8958 86
imp 8959 86
all 8960
imp 8961 86
imp 8962 86
all 8963
imp 8964 86
imp 8965 414
imp 8965 86
imp 8967 417
imp 8968 86
imp 8966 8969
imp 8970 86
imp 8951 8971
imp 8972 86
imp 8950 8973
imp 8974 86
= 8663 210
imp 8976 86
all 8977
imp 8978 86
imp 8979 377
imp 8979 86
+ 597 8954
= 8953 8982
imp 8983 86
all 8984
imp 8985 86
imp 8986 86
all 8987
imp 8988 86
imp 8989 86
all 8990
imp 8991 86
imp 8992 985
imp 8992 86
imp 8994 988
imp 8995 86
imp 8993 8996
imp 8997 86
imp 8981 8998
imp 8999 86
imp 8980 9000
imp 9001 86
= 8663 124
imp 9003 86
all 9004
imp 9005 86
imp 9006 171
imp 9006 86
+ 580 8954
= 8953 9009
imp 9010 86
all 9011
imp 9012 86
imp 9013 86
all 9014
imp 9015 86
imp 9016 86
all 9017
imp 9018 86
imp 9019 486
imp 9019 86
imp 9021 1016
imp 9022 86
imp 9020 9023
imp 9024 86
imp 9008 9025
imp 9026 86
imp 9007 9027
imp 9028 86
imp 9029 1037
imp 9002 9030
imp 8975 9031
imp 8945 9032
imp 8931 9033
imp 8922 9034
imp 8913 9035
all 9036
all 9037
all 9038
all 9039
all 9040
all 9041
all 9042
all 9043
= 327 1947
imp 9045 86
all 9046
imp 9047 86
= 56 2787
imp 9049 86
all 9050
imp 9051 86
= 1 1947
imp 854 9053
imp 9052 9054
all 9055
imp 9056 86
imp 9048 9057
imp 9058 86
+ 602 8952
+ 901 8954
= 9060 9061
imp 9062 86
all 9063
imp 9064 86
imp 9065 86
all 9066
imp 9067 86
+ 367 8952
+ 912 8954
= 9069 9070
imp 9071 86
all 9072
imp 9073 86
imp 9074 86
all 9075
imp 9076 86
+ 923 8952
+ 928 8954
= 9078 9079
imp 9080 86
all 9081
imp 9082 86
imp 9083 86
all 9084
imp 9085 86
= 8809 580
imp 9087 86
all 9088
imp 9089 86
imp 9090 396
imp 9090 86
* 2915 5
+ 399 9093
* 2915 1
+ 360 9095
= 9094 9096
imp 9097 86
all 9098
imp 9099 86
imp 9100 86
all 9101
imp 9102 86
imp 9103 86
all 9104
imp 9105 86
imp 9106 414
imp 9106 86
imp 9108 417
imp 9109 86
imp 9107 9110
imp 9111 86
imp 9092 9112
imp 9113 86
imp 9091 9114
imp 9115 86
= 8809 210
imp 9117 86
all 9118
imp 9119 86
imp 9120 377
imp 9120 86
+ 597 9095
= 9094 9123
imp 9124 86
all 9125
imp 9126 86
imp 9127 86
all 9128
imp 9129 86
imp 9130 86
all 9131
imp 9132 86
imp 9133 985
imp 9133 86
imp 9135 988
imp 9136 86
imp 9134 9137
imp 9138 86
imp 9122 9139
imp 9140 86
imp 9121 9141
imp 9142 86
= 8809 124
imp 9144 86
all 9145
imp 9146 86
imp 9147 171
imp 9147 86
+ 580 9095
= 9094 9150
imp 9151 86
all 9152
imp 9153 86
imp 9154 86
all 9155
imp 9156 86
imp 9157 86
all 9158
imp 9159 86
imp 9160 486
imp 9160 86
imp 9162 1016
imp 9163 86
imp 9161 9164
imp 9165 86
imp 9149 9166
imp 9167 86
imp 9148 9168
imp 9169 86
imp 9170 1037
imp 9143 9171
imp 9116 9172
imp 9086 9173
imp 9077 9174
imp 9068 9175
imp 9059 9176
all 9177
all 9178
all 9179
all 9180
all 9181
all 9182
all 9183
all 9184
all 9185
spec 1054 519 2000
spec 9186 367 9187
spec 9044 360 9188
spec 8898 597 9189
spec 8751 580 9190
spec 8606 17 9191
spec 8465 5 9192
spec 8321 1 9193
spec 8177 210 9194
spec 8035 124 9195
spec 7890 109 9196
mp 898 9197 2000
mp 7745 9198 2000
mp 7736 9199 2000
mp 7658 9200 2000
mp 7727 9201 2000
mp 7700 9202 2000
mp 7057 9203 2000
intro 9204
mp 1055 2000 2000
intro 9206
intro 9207
mp 1161 2000 9208
intro 9209
dne 9210
mp 1055 9205 9211
intro 9212
mp 7057 2000 2000
intro 9214
intro 9215
mp 7659 2000 9216
intro 9217
dne 9218
mp 7057 9213 9219
intro 9220
mp 7658 2000 2000
intro 9222
intro 9223
mp 7659 2000 9224
intro 9225
dne 9226
mp 7658 9221 9227
intro 9228
mp 7660 9229 2000
mp 3738 2000 9230
intro 9231
gen 9232
mp 7662 7673 9233
intro 9234
dne 9235
intro 9236
mp 6921 2000 2000
intro 9238
intro 9239
mp 7635 2000 9240
intro 9241
dne 9242
mp 6921 9237 9243
intro 9244
mp 7634 2000 2000
intro 9246
intro 9247
mp 7635 2000 9248
intro 9249
dne 9250
mp 7634 9245 9251
intro 9252
mp 7636 9253 2000
mp 3252 2000 9254
intro 9255
gen 9256
mp 7638 7649 9257
intro 9258
dne 9259
intro 9260
mp 1225 2000 2000
intro 9262
intro 9263
mp 1227 2000 9264
intro 9265
dne 9266
mp 1225 9261 9267
intro 9268
mp 1192 2000 2000
intro 9270
intro 9271
mp 1227 2000 9272
intro 9273
dne 9274
mp 1192 9269 9275
intro 9276
mp 1228 9277 2000
mp 3242 2000 9278
intro 9279
gen 9280
mp 1230 7624 9281
intro 9282
dne 9283
intro 9284
= 877 0
imp 9286 86
all 9287
imp 9288 86
spec 169 0 2000
+ 360 1
= 9291 0
imp 9292 86
all 9293
imp 9294 86
= 877 360
imp 9296 86
all 9297
imp 9298 86
= 877 367
imp 9300 86
all 9301
imp 9302 86
+ 367 1
= 9304 5
imp 9305 86
all 9306
imp 9307 86
imp 9308 881
imp 9303 9309
= 877 17
imp 9311 86
all 9312
imp 9313 86
imp 105 881
imp 9314 9315
all 9316
spec 122 51 2000
spec 9317 597 9318
spec 9310 0 9319
spec 882 597 2000
mp 1177 9321 2000
mp 9299 9320 9322
= 360 1
imp 9324 9308
spec 107 597 2000
spec 9325 0 9326
mp 1178 9327 2000
mp 9295 9323 9328
mp 9289 9290 9329
intro 9330
mp 1180 9285 9331
intro 9332
intro 9333
intro 9334
intro 9335
intro 9336
gen 9337
gen 9338
gen 9339
gen 9340
gen 9341
gen 9342
gen 9343
gen 9344
mp 1316 7617 9345
intro 9346
= 877 326
imp 9348 86
all 9349
imp 9350 86
imp 849 881
imp 9351 9352
spec 9317 326 9318
spec 9353 1 9354
spec 99 51 2000
mp 9351 9355 9356
mp 849 2000 2000
intro 9358
intro 9359
mp 860 2000 9360
intro 9361
dne 9362
mp 849 9357 9363
intro 9364
gen 9365
mp 883 9347 9366
intro 9367
= 343 208
imp 9369 86
all 9370
imp 9371 86
* 231 210
s 9373
= 7 9374
imp 9375 86
all 9376
imp 9377 86
* 1 9374
+ 9379 5
= 580 9380
imp 9381 86
all 9382
imp 9383 86
imp 9384 86
imp 9378 9385
imp 9386 86
imp 9387 861
imp 9372 9388
= 157 211
imp 9390 86
all 9391
imp 9392 86
imp 9393 1602
all 9394
spec 9395 5 2000
spec 9389 1 9396
= 110 231
imp 9398 86
all 9399
imp 9400 86
= 343 124
imp 9402 86
all 9403
imp 9404 86
= 125 5
imp 9406 86
all 9407
imp 9408 86
= 343 5
imp 9410 86
all 9411
imp 9412 86
imp 9409 9413
imp 9405 9414
= 209 17
imp 9416 86
all 9417
imp 9418 86
= 209 5
imp 9420 86
all 9421
imp 9422 86
imp 105 9423
imp 9419 9424
all 9425
spec 122 6 2000
spec 9426 17 9427
spec 9415 156 9428
mp 869 9429 2000
spec 99 17 2000
mp 9401 9430 9431
mp 235 9397 9432
mp 845 9433 2000
intro 9434
intro 9435
gen 9436
gen 9437
intro 9438
gen 9439
gen 9440
gen 9441
mp 876 9368 9442
intro 9443
+ 1028 794
= 9445 816
imp 9446 86
all 9447
imp 9448 86
imp 9449 86
all 9450
imp 9451 86
+ 1028 796
= 815 9453
imp 9454 86
all 9455
imp 9456 86
imp 9457 86
all 9458
imp 9459 86
* 580 124
+ 9461 1098
+ 3234 1100
= 9462 9463
imp 9464 86
all 9465
imp 9466 86
imp 9467 86
all 9468
imp 9469 86
+ 3234 1098
+ 17 1100
= 9471 9472
imp 9473 86
all 9474
imp 9475 86
imp 9476 86
all 9477
imp 9478 86
= 9462 9472
imp 9480 86
all 9481
imp 9482 86
imp 9483 86
all 9484
imp 9485 86
imp 9479 9486
imp 9470 9487
+ 2356 4932
= 9489 6441
imp 9490 86
all 9491
imp 9492 86
imp 9493 86
all 9494
imp 9495 86
+ 109 4932
+ 17 4929
= 9497 9498
imp 9499 86
all 9500
imp 9501 86
imp 9502 86
all 9503
imp 9504 86
= 9489 9498
imp 9506 86
all 9507
imp 9508 86
imp 9509 86
all 9510
imp 9511 86
imp 9505 9512
imp 9496 9513
all 9514
+ 124 4955
= 9516 6582
imp 9517 86
all 9518
imp 9519 86
imp 9520 86
all 9521
imp 9522 86
+ 109 4955
+ 17 1193
= 9524 9525
imp 9526 86
all 9527
imp 9528 86
imp 9529 86
all 9530
imp 9531 86
= 9516 9525
imp 9533 86
all 9534
imp 9535 86
imp 9536 86
all 9537
imp 9538 86
imp 9532 9539
imp 9523 9540
all 9541
all 9542
spec 761 124 2000
spec 9543 145 9544
spec 9515 66 9545
spec 9488 67 9546
+ 580 1098
= 9548 1128
imp 9549 86
all 9550
imp 9551 86
imp 9552 86
all 9553
imp 9554 86
* 580 17
+ 9556 1098
* 210 17
+ 9558 1100
= 9557 9559
imp 9560 86
all 9561
imp 9562 86
imp 9563 86
all 9564
imp 9565 86
imp 9555 9566
+ 597 4932
= 9568 6441
imp 9569 86
all 9570
imp 9571 86
imp 9572 86
all 9573
imp 9574 86
* 597 17
+ 9576 4932
+ 764 4929
= 9577 9578
imp 9579 86
all 9580
imp 9581 86
imp 9582 86
all 9583
imp 9584 86
imp 9575 9585
all 9586
+ 143 4955
+ 764 1193
= 9588 9589
imp 9590 86
all 9591
imp 9592 86
imp 9593 86
all 9594
imp 9595 86
imp 9523 9596
all 9597
all 9598
spec 776 124 2000
spec 9599 109 9600
spec 9587 17 9601
spec 9567 5 9602
mp 804 9603 2000
mp 9460 9547 9604
+ 124 1098
= 9606 6300
imp 9607 86
all 9608
imp 9609 86
imp 9610 86
all 9611
imp 9612 86
+ 778 1098
+ 780 1100
= 9614 9615
imp 9616 86
all 9617
imp 9618 86
imp 9619 86
all 9620
imp 9621 86
imp 9613 9622
+ 210 4932
= 9624 6441
imp 9625 86
all 9626
imp 9627 86
imp 9628 86
all 9629
imp 9630 86
* 17 210
+ 9632 4932
+ 780 4929
= 9633 9634
imp 9635 86
all 9636
imp 9637 86
imp 9638 86
all 9639
imp 9640 86
imp 9631 9641
all 9642
+ 778 4955
+ 780 1193
= 9644 9645
imp 9646 86
all 9647
imp 9648 86
imp 9649 86
all 9650
imp 9651 86
imp 9523 9652
all 9653
all 9654
spec 792 124 2000
spec 9655 5 9656
spec 9643 1 9657
spec 9623 17 9658
mp 813 9659 2000
mp 9452 9605 9660
intro 9661
intro 9662
gen 9663
gen 9664
gen 9665
gen 9666
gen 9667
mp 830 9444 9668
intro 9669
* 109 210
+ 9671 794
* 109 124
+ 9673 796
= 9672 9674
imp 9675 86
all 9676
imp 9677 86
imp 9678 86
all 9679
imp 9680 86
* 124 580
+ 9682 1098
* 124 210
+ 9684 1100
= 9683 9685
imp 9686 86
all 9687
imp 9688 86
imp 9689 86
all 9690
imp 9691 86
* 580 764
+ 9671 9693
= 9694 9674
imp 9695 86
all 9696
imp 9697 86
spec 9690 66 2000
* 210 66
+ 778 9700
* 210 67
+ 780 9702
= 9701 9703
spec 9696 67 2000
= 9694 1
* 17 731
+ 210 9556
* 109 9708
= 9709 1
* 17 733
+ 124 794
* 109 9712
= 9713 1
* 1 9632
+ 9715 780
* 580 145
+ 9673 9717
= 1 9718
= 9718 1
+ 780 9715
+ 9673 1
+ 1 9673
= 9722 9723
spec 15 780 2000
spec 9724 9715 9725
= 9718 9722
= 9717 1
* 1 17
* 210 9729
* 5 109
* 580 9731
= 9732 1
* 1 9558
* 580 109
* 5 9735
= 9736 56
* 1 580
= 796 9738
spec 63 210 2000
spec 9739 17 9740
refl 9734
law 9742
subst 9737 9558 9632 9741 9743
* 1 210
* 9745 17
* 5 580
* 9747 1
* 5 796
= 9748 9749
spec 83 1 2000
spec 82 210 9751
spec 9750 17 9752
* 732 17
* 794 109
* 1 109
= 9755 9756
spec 9739 1 9740
refl 9754
law 9759
subst 9757 732 9745 9758 9760
= 1 9755
* 794 1
* 580 56
= 9763 9764
spec 4977 1 4978
spec 9765 17 9766
subst 9762 9754 9730 9767 9760
subst 9733 9754 9746 9761 9768
subst 9733 9746 9734 9753 9769
subst 9733 9734 9715 9744 9770
= 9717 796
= 383 9756
spec 63 17 2000
spec 9773 1 9774
refl 9702
law 9776
subst 9772 67 9729 9775 9777
subst 9728 9730 9715 9771 9778
refl 9703
law 9780
subst 9727 9702 9715 9779 9781
subst 9720 9721 9716 9726 9782
subst 9719 9703 9716 9783 9781
+ 9745 109
* 17 9785
+ 9747 124
* 109 9787
= 9788 1
* 17 9745
+ 9790 780
* 109 9747
+ 9792 9673
= 9793 9723
= 9792 1
* 9729 210
* 9731 1
* 5 383
= 9797 9798
spec 82 17 9751
spec 9799 210 9800
* 67 210
* 145 580
= 9803 9738
refl 9802
law 9805
subst 9804 67 9729 9775 9806
= 1 9803
* 145 1
* 109 56
= 9809 9810
* 400 1
* 124 56
= 9812 9813
all 9814
spec 83 17 2000
spec 9815 1 9816
spec 9811 210 9817
subst 9808 9802 9790 9818 9806
subst 9795 9802 9796 9807 9819
subst 9795 9796 9715 9801 9820
refl 9791
law 9822
subst 9794 9790 9715 9821 9823
+ 9747 1
* 109 9825
+ 9792 383
= 9826 9827
* 124 8
+ 400 402
= 9829 9830
all 9831
spec 71 17 2000
spec 9832 9745 9833
spec 9828 109 9834
subst 9789 9791 9716 9824 9835
= 9713 383
= 9712 1
+ 109 9745
+ 1 124
= 125 9840
spec 15 109 2000
spec 9841 9745 9842
= 9712 125
refl 733
law 9845
subst 9844 732 9745 9758 9846
subst 9838 9839 9785 9843 9847
refl 9711
law 9849
subst 9837 733 9785 9848 9850
subst 9714 9786 9716 9836 9851
subst 9714 9716 9703 9784 9852
= 9709 383
refl 9707
law 9855
subst 9854 731 733 2000 9856
subst 9710 9711 9703 9853 9857
* 5 9632
+ 9859 778
= 1 9709
* 5 210
+ 9862 124
* 17 9863
* 17 580
+ 9865 210
* 109 9866
= 9867 1
* 17 9862
+ 9869 778
* 109 9865
+ 9871 9671
+ 1 9671
= 9872 9873
= 9871 1
* 5 17
* 9876 210
* 780 1
* 17 383
= 9878 9879
all 9811
spec 83 5 2000
spec 9881 17 9882
spec 9880 210 9883
* 66 210
* 764 580
= 9886 9738
spec 9773 5 9774
refl 9885
law 9889
subst 9887 66 9876 9888 9890
= 1 9886
* 764 1
* 109 67
= 9893 9894
spec 9815 5 9816
spec 9895 210 9896
subst 9892 9885 9869 9897 9890
subst 9875 9885 9877 9891 9898
subst 9875 9877 9859 9884 9899
refl 9870
law 9901
subst 9874 9869 9859 9900 9902
+ 9865 1
* 109 9904
+ 9871 383
= 9905 9906
spec 9832 9862 9833
spec 9907 124 9908
subst 9868 9870 9860 9903 9909
= 9708 1
+ 124 9862
+ 210 1
+ 1 210
= 9913 9914
spec 15 124 2000
spec 9915 9862 9916
= 9708 9913
spec 9739 5 9740
refl 731
law 9920
subst 9918 730 9862 9919 9921
subst 9911 9912 9863 9917 9922
subst 9854 731 9863 9923 9856
subst 9710 9864 9860 9910 9924
subst 9861 9707 9860 9925 9856
+ 778 9859
+ 9671 1
= 9928 9873
spec 15 778 2000
spec 9929 9859 9930
= 9694 9928
= 9693 1
* 210 9876
* 580 780
= 9935 1
* 5 9558
* 17 9735
= 9938 67
refl 9937
law 9940
subst 9939 9558 9632 9741 9941
* 9862 17
* 9865 1
* 17 796
= 9944 9945
spec 9881 210 9882
spec 9946 17 9947
* 730 17
* 9556 109
= 9950 9756
refl 9949
law 9952
subst 9951 730 9862 9919 9953
= 1 9950
* 9556 1
* 580 67
= 9956 9957
spec 4977 5 4978
spec 9958 17 9959
subst 9955 9949 9934 9960 9953
subst 9936 9949 9943 9954 9961
subst 9936 9943 9937 9948 9962
subst 9936 9937 9859 9942 9963
= 9693 796
refl 9700
law 9966
subst 9965 66 9876 9888 9967
subst 9933 9934 9859 9964 9968
refl 9701
law 9970
subst 9932 9700 9859 9969 9971
subst 9706 9927 9860 9931 9972
subst 9706 9860 9707 9926 9973
subst 9706 9707 9703 9858 9974
mp 9704 9705 9975
intro 9976
mp 9698 9699 9977
intro 9978
mp 9692 2000 9979
intro 9980
gen 9981
mp 736 2000 9982
intro 9983
dne 9984
mp 9681 2000 9985
intro 9986
gen 9987
mp 739 2000 9988
intro 9989
dne 9990
intro 9991
gen 9992
gen 9993
gen 9994
gen 9995
mp 793 9670 9996
intro 9997
+ 814 9693
= 9999 9453
imp 10000 86
all 10001
imp 10002 86
spec 9468 66 2000
+ 143 9700
+ 764 9702
= 10005 10006
spec 10001 67 2000
= 9999 1
* 731 17
* 9708 109
= 10011 1
* 733 17
* 9712 109
= 10014 1
+ 1028 9717
= 1 10016
= 10016 1
+ 1 9717
= 10016 10019
* 1 124
= 402 10021
spec 63 109 2000
spec 10022 17 10023
refl 10006
law 10025
subst 10020 764 780 10024 10026
subst 10018 9703 9721 9782 10027
subst 10018 9721 9716 9726 10028
subst 10017 10006 9716 10029 10026
* 9785 17
* 9787 109
= 10032 1
+ 9746 764
* 9747 109
+ 10035 1028
= 10036 1
+ 9715 764
* 109 580
* 5 10039
+ 10040 1028
+ 10040 1
= 10041 10042
refl 10038
law 10044
subst 10043 764 780 10024 10045
+ 1 1028
= 10036 10047
= 10035 1
subst 10049 9734 9715 9744 9753
refl 10034
law 10051
subst 10048 9746 9715 10050 10052
subst 10037 10038 9716 10046 10053
* 9787 1
+ 9748 402
= 10055 10056
* 17 597
+ 10058 5
* 10059 1
* 10058 1
+ 10061 56
= 10060 10062
all 10063
spec 77 9745 2000
spec 10064 109 10065
spec 10057 17 10066
subst 10033 10034 9716 10054 10067
= 10014 9756
refl 10013
law 10070
subst 10069 733 9785 9848 10071
subst 10015 10031 9716 10068 10072
subst 10015 9716 10006 10030 10073
= 10011 9756
refl 10010
law 10076
subst 10075 731 733 2000 10077
subst 10012 10013 10006 10074 10078
= 1 10011
* 9863 17
* 9866 109
= 10082 1
+ 9943 143
* 9865 109
+ 10085 814
= 10086 1
+ 9859 143
* 17 10039
+ 10089 814
+ 10089 1
= 10090 10091
= 732 9745
spec 63 124 2000
spec 10093 17 10094
refl 10088
law 10096
subst 10092 143 778 10095 10097
+ 1 814
= 10086 10099
= 10085 1
subst 10101 9937 9859 9942 9948
refl 10084
law 10103
subst 10100 9943 9859 10102 10104
subst 10087 10088 9860 10098 10105
* 9866 1
+ 9944 732
= 10107 10108
* 109 597
+ 10110 5
* 10111 1
* 10110 1
+ 10113 56
= 10112 10114
all 10115
spec 77 9862 2000
spec 10116 124 10117
spec 10109 17 10118
subst 10083 10084 9860 10106 10119
subst 10075 731 9863 9923 10077
subst 10012 10081 9860 10120 10121
subst 10080 10010 9860 10122 10077
+ 1 9693
= 9999 10124
refl 10005
law 10126
subst 10125 143 778 10095 10127
subst 10009 9701 9927 9972 10128
subst 10009 9927 9860 9931 10129
subst 10009 9860 10010 10123 10130
subst 10009 10010 10006 10079 10131
mp 10007 10008 10132
intro 10133
mp 10003 10004 10134
intro 10135
mp 9470 2000 10136
intro 10137
gen 10138
mp 736 2000 10139
intro 10140
dne 10141
mp 9460 2000 10142
intro 10143
gen 10144
mp 739 2000 10145
intro 10146
dne 10147
intro 10148
gen 10149
gen 10150
gen 10151
gen 10152
mp 777 9998 10153
intro 10154
= 795 4817
imp 10156 86
all 10157
imp 10158 86
imp 10159 86
all 10160
imp 10161 86
+ 124 1100
= 9548 10163
imp 10164 86
all 10165
imp 10166 86
imp 10167 86
all 10168
imp 10169 86
+ 210 1098
= 10171 10163
imp 10172 86
all 10173
imp 10174 86
imp 10175 86
all 10176
+ 210 4929
= 9568 10178
imp 10179 86
all 10180
imp 10181 86
imp 10182 86
all 10183
imp 10184 86
+ 360 4955
+ 580 1193
= 10186 10187
imp 10188 86
all 10189
imp 10190 86
imp 10191 86
all 10192
imp 10193 86
* 360 130
+ 597 10195
= 10196 10178
imp 10197 86
all 10198
imp 10199 86
spec 10192 132 2000
* 597 132
+ 580 10202
* 597 25
+ 124 10204
= 10203 10205
spec 10198 25 2000
= 10196 1
* 597 109
+ 580 10209
+ 10210 1098
* 360 124
+ 597 10212
* 360 17
+ 10213 10214
= 10215 1
+ 210 9576
+ 10217 1098
+ 580 5226
+ 10219 10214
= 10220 1
+ 10171 9576
+ 580 10214
+ 10223 5226
= 10224 1
+ 10163 9576
+ 9624 5226
= 10227 1
+ 10058 124
+ 5024 10229
* 360 132
+ 210 10231
= 1 10232
= 10232 1
+ 5024 10058
+ 124 10235
* 5 360
* 109 360
+ 10237 10238
+ 210 10239
= 10240 1
+ 124 10058
+ 5024 10242
+ 210 10238
+ 10237 10244
+ 10237 1
= 10245 10246
spec 9915 10058 9916
refl 10243
law 10249
subst 10247 10242 10229 10248 10250
+ 210 10246
+ 10237 9913
= 10252 10253
+ 580 8
+ 580 1
+ 5 10256
= 10255 10257
all 10258
spec 34 124 2000
spec 10259 5024 10260
spec 10254 10058 10261
subst 10241 10243 10230 10251 10262
= 10232 9913
= 10231 1
* 597 42
+ 5 109
* 360 10267
= 10268 1
+ 1100 9576
+ 4932 5226
= 10271 1
+ 5024 9576
+ 10237 5226
= 10274 10246
spec 4945 17 4946
refl 10273
law 10277
subst 10275 9576 10058 10276 10278
+ 1 5226
= 10271 10280
spec 4945 1 4946
refl 10270
law 10283
subst 10281 1100 5024 10282 10284
subst 10272 10273 10235 10279 10285
* 360 8
+ 4932 4929
= 10287 10288
* 367 8
+ 4955 1193
= 10290 10291
all 10292
spec 71 597 2000
spec 10293 1 10294
spec 10289 17 10295
subst 10269 10270 10235 10286 10296
= 10231 4929
+ 1 109
= 110 10299
spec 15 17 2000
spec 10300 1 10301
refl 10204
law 10303
subst 10298 25 42 10302 10304
subst 10265 10266 10235 10297 10305
refl 10205
law 10307
subst 10264 10204 10235 10306 10308
subst 10234 10236 10230 10263 10309
subst 10233 10205 10230 10310 10308
+ 5024 124
+ 10312 10058
+ 10237 210
+ 10314 10238
= 10315 1
+ 10314 1
= 10317 10253
* 17 367
+ 10319 5
+ 10320 1
+ 10319 8
= 10321 10322
all 10323
spec 23 5024 2000
spec 10324 124 10325
spec 10318 10058 10326
subst 10316 10243 10230 10251 10327
+ 10312 9576
+ 10314 5226
= 10330 10317
refl 10329
law 10332
subst 10331 9576 10058 10276 10333
= 10227 10280
= 9624 1
+ 124 5024
spec 9915 5024 9916
= 9624 9913
refl 10163
law 10340
subst 10339 1100 5024 10282 10341
subst 10336 10337 10312 10338 10342
refl 10226
law 10344
subst 10335 10163 10312 10343 10345
subst 10228 10329 10313 10334 10346
subst 10228 10313 10230 10328 10347
subst 10228 10230 10205 10311 10348
= 10224 10280
refl 10222
law 10351
subst 10350 10171 10163 2000 10352
subst 10225 10226 10205 10349 10353
* 5 597
+ 10058 210
+ 10355 10356
= 1 10224
+ 10355 210
+ 10359 10058
* 17 360
+ 10361 580
+ 10362 10238
= 10363 1
+ 210 10058
+ 10355 10365
+ 580 10238
+ 10361 10367
+ 10361 1
= 10368 10369
+ 1 580
= 10256 10371
spec 15 210 2000
spec 10372 10058 10373
refl 10366
law 10375
subst 10370 10365 10356 10374 10376
+ 10362 1
+ 10361 10256
= 10378 10379
* 109 367
+ 10381 5
+ 10382 1
+ 10381 8
= 10383 10384
all 10385
spec 23 10355 2000
spec 10386 210 10387
spec 10380 10058 10388
subst 10364 10366 10357 10377 10389
+ 10359 9576
+ 10362 5226
= 10392 10378
refl 10391
law 10394
subst 10393 9576 10058 10276 10395
= 10223 1
+ 210 10355
spec 10372 10355 10373
= 10223 10256
spec 4945 5 4946
refl 10171
law 10402
subst 10400 1098 10355 10401 10403
subst 10397 10398 10359 10399 10404
subst 10350 10171 10359 10405 10352
subst 10225 10391 10360 10396 10406
subst 10225 10360 10357 10390 10407
subst 10358 10222 10357 10408 10352
+ 10356 10355
+ 10238 580
+ 10411 10361
= 10412 1
+ 10058 10359
+ 10238 10369
+ 10238 1
+ 10361 10416
= 10415 10417
* 124 367
+ 10419 8
+ 10419 1
+ 5 10421
= 10420 10422
all 10423
spec 34 10058 2000
spec 10424 10355 10425
spec 10418 210 10426
+ 10058 10398
+ 580 10361
+ 10238 10429
= 10430 10416
refl 10428
law 10432
subst 10431 10398 10359 10399 10433
+ 10411 1
+ 10238 10256
= 10435 10436
+ 10419 5
+ 10438 1
= 10439 10420
all 10440
spec 23 10058 2000
spec 10441 210 10442
spec 10437 10355 10443
subst 10413 10428 10414 10434 10444
subst 10413 10414 10357 10427 10445
+ 10356 1098
+ 10411 10214
= 10448 10435
refl 10447
law 10450
subst 10449 1098 10355 10401 10451
+ 1 10214
= 10220 10453
= 10219 1
= 10219 10256
refl 10217
law 10457
subst 10456 9576 10058 10276 10458
subst 10455 10365 10356 10374 10459
refl 10218
law 10461
subst 10454 10217 10356 10460 10462
subst 10221 10447 10410 10452 10463
subst 10221 10410 10357 10446 10464
subst 10221 10357 10222 10409 10465
subst 10221 10222 10205 10354 10466
= 10215 10453
refl 10211
law 10469
subst 10468 10210 10217 2000 10470
subst 10216 10218 10205 10467 10471
+ 10110 580
+ 10355 10473
= 1 10215
+ 10473 10355
* 124 360
+ 10477 597
+ 10478 10361
= 10479 1
+ 10355 580
+ 10110 10481
+ 10477 10369
+ 10477 1
+ 10361 10484
= 10483 10485
* 210 367
+ 10487 8
+ 10487 1
+ 5 10489
= 10488 10490
all 10491
spec 34 10110 2000
spec 10492 10355 10493
spec 10486 580 10494
+ 580 10355
+ 10110 10496
+ 597 10361
+ 10477 10498
= 10499 10484
+ 597 1
+ 1 597
= 10501 10502
spec 15 580 2000
spec 10503 10355 10504
refl 10497
law 10506
subst 10500 10496 10481 10505 10507
+ 10478 1
+ 10477 10501
= 10509 10510
+ 10487 5
+ 10512 1
= 10513 10488
all 10514
spec 23 10110 2000
spec 10515 580 10516
spec 10511 10355 10517
subst 10480 10497 10482 10508 10518
subst 10480 10482 10474 10495 10519
+ 10473 1098
+ 10478 10214
= 10522 10509
refl 10521
law 10524
subst 10523 1098 10355 10401 10525
= 10213 1
+ 580 10110
spec 10503 10110 10504
= 10213 10501
spec 4945 109 4946
refl 10210
law 10532
subst 10530 10209 10110 10531 10533
subst 10527 10528 10473 10529 10534
subst 10468 10210 10473 10535 10470
subst 10216 10521 10476 10526 10536
subst 10216 10476 10474 10520 10537
subst 10475 10211 10474 10538 10470
+ 10355 10110
+ 580 10540
+ 10361 10477
+ 597 10542
= 10543 1
+ 10355 10528
+ 597 10477
+ 10361 10546
= 10547 10369
refl 10545
law 10549
subst 10548 10528 10473 10529 10550
+ 597 10369
+ 10361 10501
= 10552 10553
+ 360 8
+ 5 9291
= 10555 10556
all 10557
spec 34 580 2000
spec 10558 10355 10559
spec 10554 10110 10560
subst 10544 10545 10474 10551 10561
= 10196 10501
= 10195 1
* 597 10267
+ 17 124
* 360 10566
= 10567 1
+ 1098 10209
+ 10214 10212
= 10570 1
+ 10355 10209
+ 10361 10212
= 10573 10369
refl 10572
law 10575
subst 10574 10209 10110 10531 10576
+ 1 10212
= 10570 10578
refl 10569
law 10580
subst 10579 1098 10355 10401 10581
subst 10571 10572 10540 10577 10582
* 360 25
+ 10214 4929
= 10584 10585
spec 10293 5 10294
spec 10586 109 10587
subst 10568 10569 10540 10583 10588
= 10195 4929
spec 9841 5 9842
refl 10202
law 10592
subst 10590 132 10267 10591 10593
subst 10564 10565 10540 10589 10594
refl 10203
law 10596
subst 10563 10202 10540 10595 10597
subst 10208 10541 10474 10562 10598
subst 10208 10474 10211 10539 10599
subst 10208 10211 10205 10472 10600
mp 10206 10207 10601
intro 10602
mp 10200 10201 10603
intro 10604
mp 10194 2000 10605
intro 10606
gen 10607
mp 10174 2000 10608
intro 10609
dne 10610
mp 10185 2000 10611
intro 10612
gen 10613
mp 10177 2000 10614
intro 10615
dne 10616
mp 10170 2000 10617
intro 10618
gen 10619
mp 736 2000 10620
intro 10621
dne 10622
mp 10162 2000 10623
intro 10624
gen 10625
mp 739 2000 10626
intro 10627
dne 10628
intro 10629
intro 10630
gen 10631
gen 10632
gen 10633
gen 10634
mp 762 10155 10635
intro 10636
* 1503 5
s 10638
= 209 10639
imp 10640 86
all 10641
imp 10642 86
* 1 10639
+ 10644 124
= 17 10645
imp 10646 86
all 10647
imp 10648 86
imp 10649 86
imp 10643 10650
imp 10651 86
= 7 360
imp 10653 86
all 10654
imp 10655 86
imp 2611 1652
imp 10657 86
imp 10658 86
all 10659
imp 10660 86
imp 10661 460
imp 10662 86
imp 10663 86
imp 306 10664
imp 10665 86
imp 10666 86
all 10667
imp 10668 86
imp 10669 86
all 10670
imp 10671 86
imp 10656 10672
all 10673
imp 10674 86
imp 10652 10675
imp 10676 86
imp 10677 86
imp 342 10678
imp 10679 86
imp 10680 86
all 10681
imp 10682 86
imp 10683 86
all 10684
imp 10685 86
* 581 597
s 10687
= 7 10688
imp 10689 86
all 10690
imp 10691 86
* 1 10688
+ 10693 5
= 360 10694
imp 10695 86
all 10696
imp 10697 86
imp 10698 86
imp 10692 10699
imp 10700 86
+ 381 145
+ 602 17
+ 10703 383
= 10702 10704
imp 10705 86
all 10706
imp 10707 86
imp 10708 86
all 10709
imp 10710 86
imp 10711 426
imp 10712 86
imp 10713 86
all 10714
imp 10715 86
imp 172 10716
imp 10717 86
imp 378 10718
imp 10719 86
imp 10720 86
imp 10701 10721
imp 10722 86
imp 10723 86
all 10724
imp 10725 86
= 109 56
imp 10727 86
imp 10726 10728
imp 10729 86
imp 10730 86
imp 10686 10731
imp 10732 86
imp 10733 86
all 10734
imp 10735 86
imp 10736 86
all 10737
imp 10738 86
imp 2499 3371
all 10740
imp 10741 86
imp 2495 10742
imp 10743 86
imp 10744 86
imp 342 10745
imp 10746 86
imp 10747 86
all 10748
imp 10749 86
imp 10750 86
all 10751
imp 10752 86
imp 2559 436
imp 10754 86
imp 10755 86
all 10756
imp 10757 86
imp 10758 2566
imp 10759 86
imp 10760 86
imp 10753 10761
imp 10762 86
imp 10763 86
all 10764
imp 10765 86
imp 10766 86
all 10767
imp 10768 86
* 581 109
s 10770
= 157 10771
imp 10772 86
all 10773
imp 10774 86
* 1 10771
+ 10776 17
= 124 10777
imp 10778 86
all 10779
imp 10780 86
imp 10781 86
imp 10775 10782
imp 10783 86
* 1487 109
s 10785
= 443 10786
imp 10787 86
all 10788
imp 10789 86
* 1 10786
+ 10791 66
= 124 10792
imp 10793 86
all 10794
imp 10795 86
imp 10796 86
imp 10790 10797
imp 10798 86
imp 10799 86
imp 10758 10800
imp 10801 86
imp 10802 86
imp 10784 10803
imp 10804 86
imp 10805 86
all 10806
imp 10807 86
imp 10808 86
all 10809
= 209 208
imp 10811 86
all 10812
imp 10813 86
spec 566 109 2000
spec 89 231 2000
mp 10814 10815 10816
imp 2661 3421
all 10818
imp 10819 86
imp 2657 10820
imp 10821 86
imp 10822 86
imp 342 10823
imp 10824 86
imp 10825 86
all 10826
imp 10827 86
imp 10828 86
all 10829
imp 10830 86
imp 2740 549
imp 10832 86
imp 10833 86
all 10834
imp 10835 86
imp 10836 3324
imp 10837 86
imp 10838 86
imp 10831 10839
imp 10840 86
imp 10841 86
all 10842
imp 10843 86
imp 10844 86
all 10845
imp 10846 86
imp 3322 3845
imp 10848 86
imp 10849 86
imp 3302 10850
imp 10851 86
imp 10852 86
all 10853
imp 10854 86
imp 10855 86
all 10856
imp 10857 86
= 1340 2644
imp 10859 86
all 10860
imp 10861 86
+ 2649 210
= 17 10863
imp 10864 86
all 10865
imp 10866 86
imp 10867 86
imp 10862 10868
imp 10869 86
imp 10870 10820
imp 10871 86
imp 10872 86
imp 342 10873
imp 10874 86
imp 10875 86
all 10876
imp 10877 86
imp 10878 86
all 10879
imp 10880 86
= 210 67
imp 10882 86
imp 10836 10883
imp 10884 86
imp 10885 86
imp 10881 10886
imp 10887 86
imp 10888 86
all 10889
imp 10890 86
spec 10856 5 2000
spec 10889 1 2000
= 210 335
imp 10894 86
all 10895
imp 10896 86
imp 10897 86
imp 333 10898
imp 10899 86
= 343 10639
imp 10901 86
all 10902
imp 10903 86
+ 10644 109
= 210 10905
imp 10906 86
all 10907
imp 10908 86
imp 10909 86
imp 10904 10910
imp 10911 86
= 360 299
imp 10913 86
all 10914
imp 10915 86
imp 10916 86
imp 297 10917
imp 10918 86
= 360 452
imp 10920 86
all 10921
imp 10922 86
imp 10923 86
imp 450 10924
imp 10925 86
imp 10926 86
imp 10661 10927
imp 10928 86
imp 10929 86
imp 10919 10930
imp 10931 86
imp 10932 86
all 10933
imp 10934 86
imp 10935 86
all 10936
imp 10937 86
imp 10656 10938
all 10939
imp 10940 86
imp 10912 10941
imp 10942 86
imp 10943 86
imp 10900 10944
imp 10945 86
imp 10946 86
all 10947
imp 10948 86
spec 10751 109 2000
* 51 109
s 10951
= 327 10952
imp 10953 86
all 10954
imp 10955 86
* 1 10952
+ 10957 51
= 124 10958
imp 10959 86
all 10960
imp 10961 86
imp 10962 86
imp 10956 10963
imp 10964 86
* 231 580
s 10966
= 157 10967
imp 10968 86
all 10969
imp 10970 86
* 1 10967
+ 10972 17
= 597 10973
imp 10974 86
all 10975
imp 10976 86
imp 10977 86
imp 10971 10978
imp 10979 86
* 444 580
s 10981
= 443 10982
imp 10983 86
all 10984
imp 10985 86
* 1 10982
+ 10987 66
= 597 10988
imp 10989 86
all 10990
imp 10991 86
imp 10992 86
imp 10986 10993
imp 10994 86
imp 10995 86
imp 644 10996
imp 10997 86
imp 10998 86
imp 10980 10999
imp 11000 86
imp 11001 86
all 11002
imp 11003 86
imp 11004 86
all 11005
imp 11006 86
imp 601 11007
all 11008
imp 11009 86
imp 10784 11010
imp 11011 86
imp 11012 86
imp 10965 11013
imp 11014 86
spec 10947 17 2000
mp 10965 2000 2000
mp 10784 2000 2000
* 231 597
s 11019
= 157 11020
imp 11021 86
all 11022
imp 11023 86
* 1 11020
+ 11025 17
= 360 11026
imp 11027 86
all 11028
imp 11029 86
imp 11030 86
imp 11024 11031
imp 11032 86
* 444 597
s 11034
= 443 11035
imp 11036 86
all 11037
imp 11038 86
* 1 11035
+ 11040 66
= 360 11041
imp 11042 86
all 11043
imp 11044 86
imp 11045 86
imp 11039 11046
imp 11047 86
imp 11048 86
imp 10661 11049
imp 11050 86
imp 11051 86
imp 11033 11052
imp 11053 86
imp 11054 86
all 11055
imp 11056 86
imp 11057 86
all 11058
imp 11059 86
imp 2596 11060
spec 11061 1 2000
= 10501 1503
imp 11063 86
all 11064
imp 11065 86
= 157 360
imp 11067 86
all 11068
imp 11069 86
= 9291 5
imp 11071 86
all 11072
imp 11073 86
imp 11074 192
imp 11070 11075
= 343 17
imp 11077 86
all 11078
imp 11079 86
imp 105 9413
imp 11080 11081
all 11082
spec 122 173 2000
spec 11083 580 11084
spec 11076 581 11085
mp 601 11086 2000
spec 99 580 2000
mp 11066 11087 11088
mp 1507 11062 11089
intro 11090
gen 11091
mp 11009 11018 11092
intro 11093
mp 11012 11017 11094
intro 11095
mp 11015 11016 11096
intro 11097
mp 10949 10950 11098
intro 11099
mp 10753 2000 11100
mp 10758 2000 2000
= 1340 10786
imp 11103 86
all 11104
imp 11105 86
+ 10791 210
= 124 11107
imp 11108 86
all 11109
imp 11110 86
imp 11111 86
imp 11106 11112
imp 11113 86
* 2577 124
s 11115
= 3335 11116
imp 11117 86
all 11118
imp 11119 86
* 1 11116
+ 11121 580
= 210 11122
imp 11123 86
all 11124
imp 11125 86
imp 11126 86
imp 11120 11127
imp 11128 86
= 7 11116
imp 11130 86
all 11131
imp 11132 86
+ 11121 5
= 210 11134
imp 11135 86
all 11136
imp 11137 86
imp 11138 86
imp 11133 11139
imp 11140 86
= 210 1
imp 11141 11142
imp 11129 11143
* 3336 210
s 11145
= 157 11146
imp 11147 86
all 11148
imp 11149 86
* 1 11146
+ 11151 17
= 580 11152
imp 11153 86
all 11154
imp 11155 86
imp 11156 86
imp 11150 11157
imp 11158 86
= 7 11146
imp 11160 86
all 11161
imp 11162 86
+ 11151 5
= 580 11164
imp 11165 86
all 11166
imp 11167 86
imp 11168 86
imp 11163 11169
imp 11170 86
imp 11171 101
imp 11159 11172
all 11173
= 7 10967
imp 11175 86
all 11176
imp 11177 86
+ 10972 5
= 597 11179
imp 11180 86
all 11181
imp 11182 86
imp 11183 86
imp 11178 11184
imp 11185 86
imp 11186 101
imp 10980 11187
all 11188
all 11189
= 360 311
imp 11191 86
all 11192
imp 11193 86
imp 11194 86
imp 310 11195
imp 11196 86
imp 11197 101
imp 10919 11198
all 11199
all 11200
all 11201
spec 324 109 2000
spec 11202 17 11203
spec 11190 211 11204
spec 11174 124 11205
spec 11144 56 11206
mp 11114 11207 2000
mp 10799 11208 2000
mp 2565 11102 11209
intro 11210
mp 10760 11101 11211
intro 11212
mp 10763 10893 11213
intro 11214
mp 10891 10892 11215
intro 11216
intro 11217
mp 10799 2000 2000
intro 11219
intro 11220
mp 10801 2000 11221
intro 11222
dne 11223
mp 10799 11218 11224
intro 11225
intro 11102
intro 11227
mp 10801 2000 11228
intro 11229
dne 11230
mp 10758 11226 11231
intro 11232
mp 10802 2000 2000
intro 11234
intro 11235
mp 10804 2000 11236
intro 11237
dne 11238
mp 10802 11233 11239
intro 11240
intro 11018
intro 11242
mp 10804 2000 11243
intro 11244
dne 11245
mp 10784 11241 11246
intro 11247
mp 10805 11248 2000
mp 10858 2000 11249
intro 11250
gen 11251
mp 10807 2000 11252
intro 11253
dne 11254
mp 10847 2000 11255
intro 11256
gen 11257
mp 10810 10817 11258
intro 11259
dne 11260
intro 11261
mp 567 2000 2000
intro 11263
intro 11264
mp 569 2000 11265
intro 11266
dne 11267
mp 567 11262 11268
intro 11269
mp 508 2000 2000
intro 11271
intro 11272
mp 569 2000 11273
intro 11274
dne 11275
mp 508 11270 11276
intro 11277
mp 570 2000 2000
intro 11279
intro 11280
mp 572 2000 11281
intro 11282
dne 11283
mp 570 11278 11284
intro 11285
mp 342 2000 2000
intro 11287
intro 11288
mp 572 2000 11289
intro 11290
dne 11291
mp 342 11286 11292
intro 11293
mp 573 11294 2000
mp 10769 2000 11295
intro 11296
gen 11297
mp 575 2000 11298
intro 11299
dne 11300
mp 10739 2000 11301
intro 11302
gen 11303
mp 578 2000 11304
intro 11305
dne 11306
intro 11307
gen 11308
gen 11309
gen 11310
gen 11311
gen 11312
gen 11313
mp 729 10637 11314
intro 11315
s 2010
= 209 11317
imp 11318 86
all 11319
imp 11320 86
* 1 11317
+ 11322 124
= 109 11323
imp 11324 86
all 11325
imp 11326 86
imp 11327 86
imp 11321 11328
imp 11329 86
= 7 11317
imp 11331 86
all 11332
imp 11333 86
+ 11322 5
= 109 11335
imp 11336 86
all 11337
imp 11338 86
imp 11339 86
imp 11334 11340
imp 11341 86
= 109 1
imp 11342 11343
imp 11330 11344
= 157 10952
imp 11346 86
all 11347
imp 11348 86
+ 10957 17
= 124 11350
imp 11351 86
all 11352
imp 11353 86
imp 11354 86
imp 11349 11355
imp 11356 86
= 7 10952
imp 11358 86
all 11359
imp 11360 86
+ 10957 5
= 124 11362
imp 11363 86
all 11364
imp 11365 86
imp 11366 86
imp 11361 11367
imp 11368 86
imp 11369 101
imp 11357 11370
all 11371
= 580 299
imp 11373 86
all 11374
imp 11375 86
imp 11376 86
imp 297 11377
imp 11378 86
= 580 311
imp 11380 86
all 11381
imp 11382 86
imp 11383 86
imp 310 11384
imp 11385 86
imp 11386 101
imp 11379 11387
all 11388
all 11389
all 11390
spec 324 5 2000
spec 11391 1 11392
spec 322 0 11393
spec 11372 17 11394
spec 11345 51 11395
mp 355 11396 2000
mp 342 11397 2000
intro 11398
mp 473 2000 2000
intro 11400
intro 11401
mp 475 2000 11402
intro 11403
dne 11404
mp 473 11399 11405
intro 11406
mp 355 2000 2000
intro 11408
intro 11409
mp 475 2000 11410
intro 11411
dne 11412
mp 355 11407 11413
intro 11414
mp 476 2000 2000
intro 11416
intro 11417
mp 478 2000 11418
intro 11419
dne 11420
mp 476 11415 11421
intro 11422
mp 478 2000 11289
intro 11424
dne 11425
mp 342 11423 11426
intro 11427
mp 479 11428 2000
mp 414 2000 11429
intro 11430
gen 11431
mp 481 2000 11432
intro 11433
dne 11434
mp 985 2000 11435
intro 11436
gen 11437
mp 484 2000 11438
intro 11439
dne 11440
intro 11441
gen 11442
gen 11443
gen 11444
gen 11445
gen 11446
mp 492 11316 11447
intro 11448
* 293 1
+ 11450 5
= 11451 210
imp 11452 86
all 11453
imp 11454 86
imp 11455 86
imp 310 11456
imp 11457 86
+ 11450 17
= 11459 210
imp 11460 86
all 11461
imp 11462 86
imp 11463 86
imp 297 11464
imp 11465 86
* 208 210
s 11467
= 343 11468
imp 11469 86
all 11470
imp 11471 86
* 11468 1
+ 11473 109
= 11474 580
imp 11475 86
all 11476
imp 11477 86
imp 11478 86
imp 11472 11479
imp 11480 86
= 7 11468
imp 11482 86
all 11483
imp 11484 86
+ 11473 5
= 11486 580
imp 11487 86
all 11488
imp 11489 86
imp 11490 86
imp 11485 11491
imp 11492 86
imp 11493 7342
imp 11481 11494
= 157 671
imp 11496 86
all 11497
imp 11498 86
* 671 1
+ 11500 17
= 11501 597
imp 11502 86
all 11503
imp 11504 86
imp 11505 86
imp 11499 11506
imp 11507 86
+ 11500 5
= 11509 597
imp 11510 86
all 11511
imp 11512 86
imp 11513 86
imp 675 11514
imp 11515 86
imp 11516 101
imp 11508 11517
all 11518
= 237 360
imp 11520 86
all 11521
imp 11522 86
imp 11523 86
imp 235 11524
imp 11525 86
= 249 360
imp 11527 86
all 11528
imp 11529 86
imp 11530 86
imp 248 11531
imp 11532 86
imp 11533 101
imp 11526 11534
all 11535
all 11536
spec 261 124 2000
spec 11537 263 11538
spec 11519 5 11539
spec 11495 1 11540
* 1 11468
+ 11542 5
= 580 11543
imp 11544 86
all 11545
imp 11546 86
imp 11547 86
imp 11485 11548
imp 11549 86
imp 11550 11493
* 1588 1
+ 11552 5
= 11553 597
imp 11554 86
all 11555
imp 11556 86
imp 11557 86
imp 1592 11558
imp 11559 86
imp 1601 11560
all 11561
= 360 270
imp 11563 86
all 11564
imp 11565 86
imp 11566 86
imp 268 11567
imp 11568 86
= 279 360
imp 11570 86
all 11571
imp 11572 86
imp 11573 86
imp 268 11574
imp 11575 86
imp 11569 11576
all 11577
all 11578
spec 290 124 2000
spec 11579 109 11580
spec 11562 17 11581
spec 11551 5 11582
mp 306 11583 2000
mp 11466 11541 11584
spec 11551 1 11582
mp 318 11586 2000
mp 11458 11585 11587
intro 11588
intro 11589
gen 11590
gen 11591
gen 11592
gen 11593
gen 11594
mp 325 11449 11595
intro 11596
mp 268 2000 2000
intro 11598
intro 11599
mp 276 2000 11600
intro 11601
dne 11602
mp 268 2000 11603
mp 274 2000 2000
intro 11605
intro 11606
mp 276 2000 11607
intro 11608
dne 11609
spec 11461 1 2000
* 293 5
+ 11612 17
= 11613 1
refl 124
law 11615
subst 6415 124 270 2000 11616
= 11613 42
= 11450 298
spec 63 264 2000
spec 11619 1 11620
refl 279
law 11622
subst 11618 278 269 11621 11623
subst 11614 270 124 11617 11624
mp 280 11611 11625
intro 11626
mp 11463 2000 11627
intro 11628
gen 11629
mp 273 11610 11630
intro 11631
dne 11632
mp 283 11604 11633
intro 11634
intro 11635
gen 11636
gen 11637
gen 11638
gen 11639
mp 291 11597 11640
intro 11641
imp 221 86
all 11643
= 109 17
+ 216 17
= 217 11646
= 9840 10299
= 124 109
imp 11648 11649
= 9914 13
= 210 5
imp 11651 11652
all 11653
spec 46 109 2000
spec 11654 17 11655
spec 11650 216 11656
* 211 17
+ 11658 124
= 11659 1
= 580 1
* 211 1
+ 11662 109
+ 11658 109
= 11663 11664
= 8 109
imp 11666 86
all 11667
imp 11668 86
imp 11669 7342
imp 118 11670
spec 199 5 2000
spec 11671 1 11672
= 343 211
imp 11674 86
all 11675
imp 11676 86
= 209 581
imp 11678 86
all 11679
imp 11680 86
* 211 5
+ 11682 109
= 11683 580
+ 11662 124
= 11685 580
imp 11686 184
imp 11684 11687
imp 11681 11688
= 1340 1503
imp 11690 86
all 11691
imp 11692 86
+ 582 124
= 11694 597
* 581 1
+ 11696 210
= 11697 597
imp 11698 184
imp 11695 11699
imp 11693 11700
all 11701
= 3335 2480
imp 11703 86
all 11704
imp 11705 86
+ 10638 210
= 11707 360
* 1503 1
+ 11709 17
= 11710 360
imp 11711 184
imp 11708 11712
imp 11706 11713
all 11714
all 11715
= 209 2642
imp 11717 86
all 11718
imp 11719 86
+ 2481 109
= 11721 367
* 2480 1
+ 11723 17
= 11724 367
imp 11725 184
imp 11722 11726
imp 11720 11727
all 11728
all 11729
all 11730
= 217 519
= 220 519
imp 11733 184
imp 11732 11734
imp 215 11735
all 11736
all 11737
all 11738
all 11739
spec 229 210 2000
spec 11740 124 11741
spec 11731 17 11742
spec 11716 109 11743
spec 11702 1 11744
spec 11689 5 11745
mp 11677 11746 2000
mp 221 11747 2000
mp 218 11748 2000
mp 105 11673 11749
= 1340 581
imp 11751 86
all 11752
imp 11753 86
= 11659 580
= 11663 580
imp 11756 11669
imp 11755 11757
imp 11754 11758
= 3335 1503
imp 11760 86
all 11761
imp 11762 86
+ 582 210
= 11764 597
+ 11696 124
= 11766 597
imp 11767 184
imp 11765 11768
imp 11763 11769
all 11770
= 3856 2480
imp 11772 86
all 11773
imp 11774 86
+ 10638 580
= 11776 360
imp 11777 11712
imp 11775 11778
all 11779
all 11780
spec 11731 109 11742
spec 11781 17 11782
spec 11771 5 11783
spec 11759 1 11784
mp 215 11785 2000
mp 218 11786 2000
mp 221 11787 2000
mp 184 11750 11788
subst 2019 5 1 11789 2158
subst 855 1 5 11790 2365
refl 11646
law 11792
subst 11665 5 1 11791 11793
= 1 11683
refl 220
law 11796
subst 11795 220 210 2000 11797
subst 11661 220 11646 11794 11798
subst 11660 210 11646 11799 2000
mp 11647 11657 11800
mp 11645 2000 11801
intro 11802
gen 11803
mp 11644 2000 11804
intro 11805
dne 11806
mp 37 2000 11807
intro 11808
gen 11809
mp 240 2000 11810
intro 11811
dne 11812
intro 11813
mp 253 2000 2000
intro 11815
intro 11816
mp 255 2000 11817
intro 11818
dne 11819
mp 253 11814 11820
intro 11821
mp 248 2000 2000
intro 11823
intro 11824
mp 255 2000 11825
intro 11826
dne 11827
mp 248 11822 11828
intro 11829
mp 256 11830 2000
intro 11831
mp 241 2000 2000
intro 11833
intro 11834
mp 243 2000 11835
intro 11836
dne 11837
mp 241 11832 11838
intro 11839
mp 235 2000 2000
intro 11841
intro 11842
mp 243 2000 11843
intro 11844
dne 11845
mp 235 11840 11846
intro 11847
mp 244 11848 2000
intro 11849
intro 11850
gen 11851
gen 11852
gen 11853
gen 11854
mp 262 11642 11855
intro 11856
s 11659
+ 11858 1
= 11859 11659
imp 11860 86
all 11861
imp 11862 86
spec 169 217 2000
+ 11683 1
= 11865 11659
imp 11866 86
all 11867
imp 11868 86
= 11859 11683
imp 11870 86
all 11871
imp 11872 86
+ 10770 210
s 11874
+ 11875 1
* 581 17
+ 11877 124
= 11876 11878
imp 11879 86
all 11880
imp 11881 86
+ 11878 1
= 11883 5
imp 11884 86
all 11885
imp 11886 86
= 11876 5
imp 11888 86
all 11889
imp 11890 86
imp 11887 11891
imp 11882 11892
* 1503 124
+ 11894 580
s 11895
+ 11896 1
= 11897 17
imp 11898 86
all 11899
imp 11900 86
= 11897 5
imp 11902 86
all 11903
imp 11904 86
imp 105 11905
imp 11901 11906
all 11907
s 217
spec 122 11909 2000
spec 11908 220 11910
spec 11893 217 11911
+ 11658 211
+ 11913 1
= 11914 11683
imp 11915 86
all 11916
imp 11917 86
= 11859 11913
imp 11919 86
all 11920
imp 11921 86
+ 10770 581
= 11876 11923
imp 11924 86
all 11925
imp 11926 86
+ 11923 1
= 11928 5
imp 11929 86
all 11930
imp 11931 86
imp 11932 11891
imp 11927 11933
+ 216 208
spec 11908 11935 11910
spec 11934 220 11936
+ 11658 208
+ 11938 1
= 11939 11913
imp 11940 86
all 11941
imp 11942 86
= 11859 11938
imp 11944 86
all 11945
imp 11946 86
+ 10770 211
= 11876 11948
imp 11949 86
all 11950
imp 11951 86
+ 11948 1
= 11953 5
imp 11954 86
all 11955
imp 11956 86
imp 11957 11891
imp 11952 11958
+ 216 231
spec 11908 11960 11910
spec 11959 11935 11961
= 11909 11960
= 11858 1
imp 11964 11891
spec 107 11909 2000
spec 11965 11960 11966
= 1 11938
addS 216 109
law 11969
refl 11960
law 11971
subst 11968 11960 11909 11970 11972
mp 11963 11967 11973
mp 11947 11962 11974
+ 11658 1
= 11976 11658
imp 11977 86
all 11978
imp 11979 86
+ 10770 1
= 11981 10770
imp 11982 86
all 11983
imp 11984 86
= 1340 5
imp 11986 86
all 11987
imp 11988 86
+ 10770 5
= 11953 11990
imp 11991 86
all 11992
imp 11993 86
imp 11989 11994
imp 11985 11995
+ 11894 1
= 11997 11894
imp 11998 86
all 11999
imp 12000 86
+ 11894 17
+ 12002 1
+ 11894 5
= 12003 12004
imp 12005 86
all 12006
imp 12007 86
imp 105 12008
imp 12001 12009
all 12010
* 2480 210
+ 12012 1
= 12013 109
imp 12014 86
all 12015
imp 12016 86
+ 12012 17
+ 12018 1
= 12019 132
imp 12020 86
all 12021
imp 12022 86
imp 105 12023
imp 12017 12024
all 12025
all 12026
spec 141 216 2000
spec 12027 216 12028
spec 12011 231 12029
spec 11996 208 12030
spec 89 216 2000
mp 11980 12031 12032
mp 215 12033 2000
mp 11943 11975 12034
mp 11922 11937 12035
+ 11682 1
= 12037 11683
imp 12038 86
all 12039
imp 12040 86
= 11914 11682
imp 12042 86
all 12043
imp 12044 86
= 11928 11877
imp 12046 86
all 12047
imp 12048 86
+ 11877 1
= 12050 5
imp 12051 86
all 12052
imp 12053 86
imp 12054 11932
imp 12049 12055
+ 11894 1503
+ 12057 1
= 12058 17
imp 12059 86
all 12060
imp 12061 86
= 12058 5
imp 12063 86
all 12064
imp 12065 86
imp 105 12066
imp 12062 12067
all 12068
spec 122 11935 2000
spec 12069 219 12070
spec 12056 220 12071
* 211 156
+ 12073 1
= 12074 11682
imp 12075 86
all 12076
imp 12077 86
= 11914 12073
imp 12079 86
all 12080
imp 12081 86
* 581 231
= 11928 12083
imp 12084 86
all 12085
imp 12086 86
+ 12083 1
= 12088 5
imp 12089 86
all 12090
imp 12091 86
imp 12092 11932
imp 12087 12093
* 208 6
spec 12069 12095 12070
spec 12094 219 12096
= 11935 12095
= 11913 1
imp 12099 11932
spec 107 11935 2000
spec 12100 12095 12101
= 1 12073
mulS 208 5
law 12104
refl 12095
law 12106
subst 12103 12095 11935 12105 12107
mp 12098 12102 12108
mp 12082 12097 12109
= 1340 211
imp 12111 86
all 12112
imp 12113 86
= 3335 581
imp 12115 86
all 12116
imp 12117 86
= 12088 582
imp 12119 86
all 12120
imp 12121 86
imp 9413 12122
imp 12118 12123
= 3856 1503
imp 12125 86
all 12126
imp 12127 86
* 1503 17
+ 12129 1
= 12130 10638
imp 12131 86
all 12132
imp 12133 86
imp 105 12134
imp 12128 12135
all 12136
+ 2480 1
= 12138 109
imp 12139 86
all 12140
imp 12141 86
* 2480 17
+ 12143 1
= 12144 145
imp 12145 86
all 12146
imp 12147 86
imp 105 12148
imp 12142 12149
all 12150
all 12151
spec 154 208 2000
spec 12152 208 12153
spec 12137 6 12154
spec 12124 1 12155
spec 89 208 2000
mp 12114 12156 12157
mp 192 12158 2000
mp 12078 12110 12159
mp 12045 12072 12160
= 220 220
spec 12039 17 2000
mp 12162 12163 11797
intro 12164
mp 12041 12161 12165
mp 11918 12036 12166
mp 11873 11912 12167
= 220 217
= 11683 1
imp 12170 11887
spec 107 220 2000
spec 12171 217 12172
= 1 11659
refl 217
law 12175
subst 12174 217 210 2000 12176
subst 12170 210 217 12177 2000
mp 12169 12173 12178
mp 11869 12168 12179
mp 11863 11864 12180
intro 12181
imp 184 86
spec 206 1 2000
spec 205 5 12184
mp 12183 12185 2000
mp 192 12182 12186
intro 12187
dne 12188
intro 12189
intro 12190
intro 12191
gen 12192
gen 12193
gen 12194
gen 12195
gen 12196
gen 12197
mp 230 11857 12198
intro 12199
imp 855 86
spec 195 1 2000
spec 194 5 12202
imp 118 86
imp 12204 11669
spec 186 5 2000
spec 12205 1 12206
mp 180 12207 2000
mp 184 12203 12208
imp 7342 118
spec 107 5 2000
spec 12210 1 12211
subst 855 1 5 2000 2365
mp 101 12212 12213
mp 105 2000 12214
intro 12215
mp 12201 12209 12216
intro 12217
gen 12218
gen 12219
mp 207 12200 12220
intro 12221
= 157 17
imp 12223 86
all 12224
imp 12225 86
spec 169 5 2000
spec 9426 1 9427
spec 11082 5 12228
imp 7342 86
imp 12230 9413
imp 118 12231
spec 195 5 2000
spec 12232 1 12233
mp 105 12234 2000
mp 188 12235 2000
mp 192 12229 12236
mp 184 12237 2000
mp 12226 12227 12238
intro 12239
dne 12240
intro 12241
intro 12242
gen 12243
gen 12244
mp 200 12222 12245
intro 12246
spec 178 1 2000
mp 172 12248 2000
= 209 109
imp 12250 86
all 12251
imp 12252 86
spec 12251 1 2000
+ 208 5
= 12255 1
= 1 130
refl 132
law 12258
subst 12257 132 17 2000 12259
subst 1817 17 132 12260 2008
= 12255 125
subst 2019 5 173 2000 2158
+ 51 10299
+ 109 173
+ 124 6
= 1 12266
= 12266 1
+ 109 877
+ 124 2403
= 12270 1
+ 51 110
+ 124 5
+ 51 12273
= 12274 877
spec 9841 1 9842
refl 12272
law 12277
subst 12275 110 10299 12276 12278
+ 124 877
+ 51 125
= 12280 12281
+ 210 8
+ 5 9913
= 12283 12284
all 12285
spec 34 109 2000
spec 12286 51 12287
spec 12282 1 12288
subst 12271 12272 12264 12279 12289
= 12266 125
= 6 1
+ 1 51
spec 15 1 2000
spec 14 51 12294
+ 5 51
= 1 12296
= 12296 1
+ 1 0
s 12299
+ 5 0
s 12301
= 12302 173
add0 1
law 12304
refl 12300
law 12306
subst 12303 12299 1 12305 12307
addS 1 0
law 12309
subst 12298 12300 173 12308 12310
refl 12293
law 12312
subst 12297 12293 173 12311 12313
subst 12292 12293 877 12295 12314
refl 12265
law 12316
subst 12291 173 877 12315 12317
subst 12268 12269 12264 12290 12318
subst 12267 12265 12264 12319 12317
+ 51 109
+ 12321 1
+ 51 124
+ 12323 5
= 12324 1
+ 12323 1
= 12326 12281
spec 2407 109 2408
spec 12327 1 12328
subst 12325 12272 12264 12279 12329
= 12255 13
= 208 1
+ 109 51
spec 9841 51 9842
+ 124 51
= 1 12335
= 12335 1
+ 109 0
s 12338
+ 124 0
s 12340
= 12341 173
add0 109
law 12343
refl 12339
law 12345
subst 12342 12338 109 12344 12346
addS 109 0
law 12348
subst 12337 12339 231 12347 12349
refl 12333
law 12351
subst 12336 12333 231 12350 12352
subst 12332 12333 12321 12334 12353
refl 343
law 12355
subst 12331 231 12321 12354 12356
subst 12256 12322 12264 12330 12357
subst 12256 12264 12265 12320 12358
subst 12262 173 5 12263 12359
subst 12256 132 17 12261 12360
mp 11077 12254 12361
intro 12362
mp 12253 2000 12363
intro 12364
gen 12365
mp 176 12249 12366
intro 12367
dne 12368
mp 11080 2000 12369
intro 12370
= 109 110
subst 855 1 0 2000 2365
= 1 12338
+ 17 0
add0 17
law 12376
refl 12375
law 12378
subst 12374 12375 17 12377 12379
subst 12372 0 1 12373 12380
subst 11343 25 5 2000 12381
mp 37 2000 12382
intro 12383
dne 12384
mp 11080 2000 12385
intro 12386
mp 172 12371 12387
intro 12388
dne 12389
mp 11080 2000 12390
intro 12391
gen 12392
mp 104 2000 12393
intro 12394
dne 12395
intro 12396
intro 12397
gen 12398
gen 12399
mp 196 12247 12400
intro 12401
imp 192 86
= 8 156
imp 12404 86
all 12405
imp 12406 86
imp 12403 12407
all 12408
imp 186 12409
all 12410
imp 94 86
= 8 0
imp 12413 86
all 12414
imp 12415 86
imp 12412 12416
all 12417
ind 186
spec 94 1 2000
mp 94 2000 12420
intro 12421
dne 12422
intro 12423
gen 12424
mp 12418 12419 12425
= 25 231
imp 12427 86
all 12428
imp 12429 86
= 8 208
imp 12431 86
all 12432
imp 12433 86
spec 163 1 2000
spec 162 17 12435
imp 9409 86
= 8 124
imp 12438 86
all 12439
imp 12440 86
imp 12437 12441
spec 12442 1 2000
= 209 6
imp 12444 86
all 12445
imp 12446 86
imp 9409 12447
spec 163 17 2000
spec 12448 1 12449
mp 118 12450 2000
subst 9423 173 5 12263 12451
mp 11080 2000 12452
intro 12453
mp 12204 12443 12454
mp 11669 12436 12455
subst 12434 173 5 12263 12456
mp 12430 2000 12457
intro 12458
gen 12459
mp 176 12249 12460
intro 12461
dne 12462
mp 12407 2000 12463
intro 12464
= 8 231
imp 12466 86
all 12467
imp 12468 86
spec 94 6 2000
subst 12469 0 1 12373 12470
mp 12407 2000 12471
intro 12472
mp 172 12465 12473
intro 12474
dne 12475
intro 12476
gen 12477
intro 12478
gen 12479
mp 12411 12426 12480
mp 187 12402 12481
intro 12482
= 173 0
imp 12484 86
= 6 173
imp 12486 86
all 12487
imp 12488 86
imp 12485 12489
imp 178 12490
all 12491
= 0 0
imp 12493 86
= 0 173
imp 12495 86
all 12496
imp 12497 86
imp 12494 12498
ind 178
refl 0
law 12501
mp 12493 2000 12502
intro 12503
dne 12504
intro 12505
mp 12499 12500 12506
= 173 173
spec 12487 1 2000
refl 173
law 12510
mp 12508 12509 12511
intro 12512
intro 12513
intro 12514
gen 12515
mp 12492 12507 12516
mp 179 12483 12517
intro 12518
nz 1
law 12520
+ 5 173
= 12522 12301
+ 1 6
= 12524 12299
= 6 0
imp 12525 12526
+ 1 156
= 12528 13
= 156 5
imp 12529 12530
all 12531
spec 46 173 2000
spec 12532 0 12533
spec 12527 5 12534
+ 17 6
= 12536 1
+ 156 5
= 12538 1
= 1 12375
add0 5
law 12541
refl 12301
law 12543
subst 12540 12301 5 12542 12544
subst 12539 5 12301 12545 2000
+ 51 13
= 1 12538
+ 51 17
+ 12549 5
= 12550 1
+ 51 18
= 12552 877
= 25 42
spec 15 5 2000
spec 12554 1 12555
refl 2405
law 12557
subst 12553 8 13 12556 12558
+ 12549 1
+ 51 25
= 12560 12561
spec 2407 5 2408
spec 12562 1 12563
subst 12551 2405 12547 12559 12564
= 12538 13
= 156 1
spec 12554 51 12555
+ 17 51
= 1 12569
= 12569 1
s 12375
= 12572 173
refl 12302
law 12574
subst 12573 12301 5 12542 12575
addS 5 0
law 12577
subst 12571 12302 6 12576 12578
refl 12296
law 12580
subst 12570 12296 6 12579 12581
subst 12567 12296 2403 12568 12582
refl 7
law 12584
subst 12566 6 2403 12583 12585
subst 12539 2404 12547 12565 12586
subst 12548 7 12547 12587 12585
+ 5 877
+ 17 2403
= 12590 1
+ 17 877
= 12592 12561
+ 109 8
+ 5 110
= 12594 12595
all 12596
spec 34 5 2000
spec 12597 51 12598
spec 12593 1 12599
subst 12591 2405 12547 12559 12600
= 12536 25
refl 12522
law 12603
subst 12602 173 877 12315 12604
subst 12537 12589 12547 12601 12605
subst 12537 12547 7 12588 12606
subst 12537 7 12301 12546 12607
mp 12523 12535 12608
mp 12484 12521 12609
mp 86 2000 12610
intro 12611
gen 12612
mp 167 2000 12613
intro 12614
dne 12615
intro 12616
gen 12617
mp 170 12519 12618
intro 12619
= 343 156
imp 12621 86
all 12622
imp 12623 86
spec 12622 1 2000
+ 231 5
= 12626 173
= 1 132
refl 25
law 12629
subst 12628 25 5 2000 12630
subst 2019 5 25 12631 2158
= 12626 1
+ 51 42
s 25
s 132
= 1 12636
= 12636 1
+ 42 51
+ 10267 51
= 12640 1
+ 1 12549
= 12589 2405
spec 34 1 2000
spec 33 51 12644
spec 12643 17 12645
+ 1 12569
+ 5 12333
= 12648 8
spec 10300 51 10301
refl 12647
law 12651
subst 12649 12569 12549 12650 12652
+ 10267 1
= 12654 12595
spec 23 1 2000
spec 22 17 12656
spec 12655 51 12657
subst 12641 12647 12642 12653 12658
subst 12641 12642 12634 12646 12659
s 42
= 1 12640
+ 42 0
s 12663
+ 10267 0
s 12665
= 12666 173
add0 42
law 12668
refl 12664
law 12670
subst 12667 12663 42 12669 12671
addS 42 0
law 12673
subst 12641 12664 12661 12672 12674
refl 12639
law 12676
subst 12662 12639 12661 12675 12677
= 12636 173
refl 12635
law 12680
subst 12679 25 42 10302 12681
subst 12638 12661 12639 12678 12682
subst 12638 12639 12634 12660 12683
subst 12637 12635 12634 12684 12681
+ 12321 5
= 12686 1
+ 51 132
= 12688 877
refl 12561
law 12690
subst 12689 25 42 10302 12691
= 12322 12272
spec 2407 17 2408
spec 12693 1 12694
subst 12687 12561 12634 12692 12695
= 12626 13
= 231 1
= 1 12333
= 12333 1
= 12339 173
refl 12572
law 12702
subst 12701 12375 17 12377 12703
addS 17 0
law 12705
subst 12700 12572 156 12704 12706
refl 12569
law 12708
subst 12699 12569 156 12707 12709
subst 12698 12569 12549 12650 12710
refl 157
law 12712
subst 12697 156 12549 12711 12713
subst 12633 12560 12634 12696 12714
subst 12633 12634 12635 12685 12715
subst 12627 25 5 12632 12716
mp 158 12625 12717
intro 12718
mp 12624 2000 12719
intro 12720
gen 12721
mp 104 2000 12722
intro 12723
dne 12724
intro 12725
gen 12726
gen 12727
mp 164 12620 12728
intro 12729
+ 814 1
= 12731 143
imp 12732 86
all 12733
imp 12734 86
+ 9461 1
= 12736 814
imp 12737 86
all 12738
imp 12739 86
+ 9731 402
+ 814 12741
= 12742 143
spec 12738 12741 2000
+ 778 61
+ 9461 12745
= 12746 9756
+ 210 5
= 1 1238
refl 12748
law 12750
subst 12749 12748 124 2000 12751
subst 6415 124 12748 12752 11616
* 1238 5
+ 778 12754
+ 9461 12755
* 1238 1
= 12756 12757
= 1 12273
refl 110
law 12760
subst 12759 110 17 2000 12761
subst 1817 17 110 12762 2008
= 12756 1
+ 9731 9671
+ 9745 12765
+ 61 12766
* 12748 110
* 1238 12273
= 1 12769
= 12769 1
+ 5 210
* 12772 10299
+ 17 580
+ 5 124
* 12774 12775
= 12776 1
+ 61 9731
+ 9745 9671
+ 12778 12779
+ 9876 778
+ 9747 9682
+ 12781 12782
= 12783 1
+ 9731 12779
+ 61 12785
+ 778 12782
+ 9876 12787
+ 9876 1
= 12788 12789
+ 778 9825
+ 778 1
+ 9747 12792
= 12791 12793
+ 9671 8
+ 5 9928
= 12795 12796
all 12797
spec 34 9731 2000
spec 12798 9745 12799
spec 12794 9671 12800
refl 12786
law 12802
subst 12790 12785 12766 12801 12803
+ 12781 1
+ 9876 12792
= 12805 12806
+ 780 5
+ 12808 1
+ 780 8
= 12809 12810
all 12811
spec 23 61 2000
spec 12812 9731 12813
spec 12807 12779 12814
subst 12784 12786 12767 12804 12815
* 5 10299
* 210 10299
+ 12817 12818
* 17 12775
* 580 12775
+ 12820 12821
= 12822 1
+ 12778 12818
+ 12781 12821
= 12825 12805
= 12821 1
+ 732 814
+ 794 9461
= 12829 1
+ 9745 814
+ 9747 9461
= 12832 9825
spec 9739 109 9740
refl 12831
law 12835
subst 12833 814 9671 12834 12836
+ 1 9461
= 12829 12838
refl 12828
law 12840
subst 12839 732 9745 9758 12841
subst 12830 12831 12779 12837 12842
* 580 8
+ 794 796
= 12844 12845
* 597 8
+ 1098 1100
= 12847 12848
all 12849
spec 71 210 2000
spec 12850 1 12851
spec 12846 109 12852
subst 12827 12828 12779 12843 12853
refl 12824
law 12855
subst 12826 12818 12779 12854 12856
+ 1 12821
= 12822 12858
= 12820 1
+ 56 9731
+ 66 778
+ 1 778
= 12862 12863
= 67 9729
spec 63 5 2000
spec 12865 1 12866
refl 12861
law 12868
subst 12864 56 61 12867 12869
* 109 8
+ 145 383
= 12871 12872
all 12873
spec 71 5 2000
spec 12874 1 12875
spec 69 109 12876
subst 12860 12861 12778 12870 12877
refl 12819
law 12879
subst 12859 12817 12778 12878 12880
subst 12823 12824 12780 12857 12881
* 12774 1
+ 67 796
= 12883 12884
* 132 1
+ 383 56
= 12886 12887
all 12888
spec 77 5 2000
spec 12889 210 12890
spec 12885 10299 12891
subst 12777 12819 12780 12882 12892
subst 12777 12780 12767 12816 12893
* 12772 110
* 12774 12273
= 12896 12883
refl 12895
law 12898
subst 12897 110 10299 12276 12899
* 1 12273
= 12769 12901
spec 10372 5 10373
refl 12768
law 12904
subst 12902 12748 12772 12903 12905
subst 12771 12895 12773 12900 12906
subst 12771 12773 12767 12894 12907
subst 12770 12768 12767 12908 12905
+ 9745 9731
+ 61 12910
+ 9671 12911
+ 9747 778
+ 9876 12913
+ 9682 12914
= 12915 1
+ 9671 12910
+ 61 12917
+ 9682 12913
+ 9876 12919
= 12920 12789
= 12919 1
+ 9671 9731
+ 9745 12923
+ 9682 778
+ 9747 12925
= 12926 9825
+ 9682 1
+ 1 9682
= 12928 12929
spec 15 9671 2000
spec 12930 9731 12931
refl 12924
law 12933
subst 12927 12923 12765 12932 12934
+ 9682 9825
+ 9747 12928
= 12936 12937
+ 4969 8
+ 4969 1
+ 5 12940
= 12939 12941
all 12942
spec 34 9671 2000
spec 12943 9745 12944
spec 12938 9731 12945
subst 12922 12924 12766 12935 12946
refl 12918
law 12948
subst 12921 12917 12766 12947 12949
+ 9682 12789
+ 9876 12928
= 12951 12952
spec 12943 61 12944
spec 12953 12910 12954
subst 12916 12918 12767 12950 12955
* 12748 1
+ 9731 12957
+ 9671 12958
+ 9682 12755
= 12960 12928
= 12755 1
+ 61 9745
+ 9731 12963
+ 9876 9747
+ 778 12965
= 12966 1
+ 9731 9745
+ 61 12968
+ 778 9747
+ 9876 12970
= 12971 12789
= 12792 12863
spec 15 9731 2000
spec 12973 9745 12974
refl 12969
law 12976
subst 12972 12968 12910 12975 12977
+ 778 12789
= 12979 12806
spec 12798 61 12799
spec 12980 9745 12981
subst 12967 12969 12911 12978 12982
= 12755 12792
= 12754 1
* 12772 1
* 12774 5
= 12987 1
+ 56 732
+ 66 794
= 12990 1
+ 61 732
+ 9876 794
= 12993 12789
refl 12992
law 12995
subst 12994 732 9745 9758 12996
+ 1 794
= 12990 12998
refl 12989
law 13000
subst 12999 56 61 12867 13001
subst 12991 12992 12963 12997 13002
spec 12885 1 12891
subst 12988 12989 12963 13003 13004
= 12754 61
refl 12957
law 13007
subst 13006 12748 12772 12903 13008
subst 12985 12986 12963 13005 13009
refl 12958
law 13011
subst 12984 12957 12963 13010 13012
subst 12962 12964 12911 12983 13013
refl 12959
law 13015
subst 12961 12958 12911 13014 13016
+ 1 12755
= 12756 13018
+ 814 12958
refl 13020
law 13021
subst 13019 814 9671 12834 13022
subst 12764 12959 12912 13017 13023
subst 12764 12912 12767 12956 13024
subst 12764 12767 12768 12909 13025
subst 12758 110 17 12763 13026
subst 12747 12748 124 12753 13027
mp 12743 12744 13028
intro 13029
mp 12740 2000 13030
intro 13031
gen 13032
mp 113 2000 13033
intro 13034
dne 13035
mp 12735 2000 13036
intro 13037
gen 13038
mp 128 2000 13039
intro 13040
dne 13041
intro 13042
intro 13043
gen 13044
gen 13045
gen 13046
gen 13047
mp 155 12730 13048
intro 13049
+ 210 109
+ 13051 1
= 13052 130
imp 13053 86
all 13054
imp 13055 86
+ 580 124
+ 13057 1
= 13058 13051
imp 13059 86
all 13060
imp 13061 86
+ 13051 8
= 13063 130
spec 13060 8 2000
+ 13057 18
= 13066 10299
+ 1238 1
= 13066 13068
= 13066 1
+ 109 210
+ 5 13071
+ 1 13072
+ 12748 110
+ 1238 12273
= 1 13075
= 13075 1
+ 12772 10299
+ 12774 12775
= 13079 1
+ 1 13071
+ 5 13081
spec 12597 1 12598
spec 32 13071 13083
+ 210 10299
+ 5 13085
+ 580 12775
+ 17 13087
= 13088 25
= 13087 1
+ 1 13051
+ 5 13057
= 13092 8
spec 10372 109 10373
refl 13091
law 13095
subst 13093 13051 13071 13094 13096
+ 597 8
+ 5 10501
= 13098 13099
all 13100
spec 34 210 2000
spec 13101 1 13102
spec 10258 109 13103
subst 13090 13091 13081 13097 13104
refl 13086
law 13106
subst 13089 13085 13081 13105 13107
+ 12774 1
+ 17 10256
= 13109 13110
+ 132 1
= 13112 12594
all 13113
spec 23 5 2000
spec 13114 210 13115
spec 13111 10299 13116
subst 13080 13086 13082 13108 13117
subst 13080 13082 13073 13084 13118
+ 12772 110
+ 12774 12273
= 13121 13109
refl 13120
law 13123
subst 13122 110 10299 12276 13124
+ 1 12273
= 13075 13126
refl 13074
law 13128
subst 13127 12748 12772 12903 13129
subst 13077 13120 13078 13125 13130
subst 13077 13078 13073 13119 13131
subst 13076 13074 13073 13132 13129
+ 13071 13
+ 124 580
+ 5 17
+ 13135 13136
= 13137 1
+ 1 12772
+ 109 13139
+ 5 12774
+ 124 13141
= 13142 1
+ 109 12772
+ 1 13144
+ 124 12774
+ 5 13146
= 13147 8
+ 124 25
+ 17 125
= 13149 13150
spec 12286 5 12287
spec 13151 210 13152
refl 13145
law 13154
subst 13148 13144 13072 13153 13155
+ 124 8
+ 5 125
= 13157 13158
spec 12286 1 12287
spec 13159 12772 13160
subst 13143 13145 13073 13156 13161
+ 210 13
+ 109 13163
+ 580 13136
+ 124 13165
= 13166 125
= 13165 1
+ 1 12748
+ 5 1238
= 13170 8
refl 13169
law 13172
subst 13171 12748 12772 12903 13173
spec 10258 5 13103
subst 13168 13169 13139 13174 13175
refl 13164
law 13177
subst 13167 13163 13139 13176 13178
+ 13135 1
+ 124 10256
= 13180 13181
+ 12748 1
= 13183 12283
all 13184
spec 23 109 2000
spec 13185 210 13186
spec 13182 13 13187
subst 13138 13164 13140 13179 13188
subst 13138 13140 13073 13162 13189
+ 13071 8
+ 13135 18
= 13192 13180
refl 13191
law 13194
subst 13193 8 13 12556 13195
+ 1 18
= 13066 13197
refl 13063
law 13199
subst 13198 13051 13071 13094 13200
subst 13070 13191 13134 13196 13201
subst 13070 13134 13073 13190 13202
subst 13070 13073 13074 13133 13203
subst 13069 110 17 12763 13204
subst 13067 12748 124 12753 13205
mp 13064 13065 13206
intro 13207
mp 13062 2000 13208
intro 13209
gen 13210
mp 113 2000 13211
intro 13212
dne 13213
mp 13056 2000 13214
intro 13215
gen 13216
mp 128 2000 13217
intro 13218
dne 13219
intro 13220
intro 13221
gen 13222
gen 13223
gen 13224
gen 13225
mp 142 13050 13226
intro 13227
= 125 17
imp 13229 86
all 13230
imp 13231 86
= 9913 109
imp 13233 86
all 13234
imp 13235 86
= 13157 17
spec 13234 8 2000
+ 210 18
= 13239 1
= 13239 13
+ 210 17
= 1 13242
refl 12273
law 13244
subst 13243 12273 109 2000 13245
refl 109
law 13247
subst 6275 109 12273 13246 13248
+ 1 12775
+ 12273 1
+ 13242 5
= 1 13252
= 13252 1
+ 12775 1
+ 17 210
+ 13256 5
= 13257 1
+ 5 9840
spec 32 124 13083
+ 17 12748
= 13261 25
spec 9915 1 9916
refl 13158
law 13264
subst 13262 125 9840 13263 13265
+ 13256 1
+ 17 9913
= 13267 13268
spec 13114 124 13115
spec 13269 1 13270
subst 13258 13158 13259 13266 13271
subst 13258 13259 13250 13260 13272
= 13252 13
spec 9915 5 9916
refl 13251
law 13276
subst 13274 12273 12775 13275 13277
subst 13254 13255 13250 13273 13278
subst 13253 13251 13250 13279 13277
+ 124 13
+ 210 13136
= 13282 1
+ 5 13242
= 13284 8
refl 13126
law 13286
subst 13285 12273 12775 13275 13287
spec 10259 1 10260
spec 12285 5 13289
subst 13283 13126 13250 13288 13290
= 13239 9913
refl 13157
law 13293
subst 13292 8 13 12556 13294
subst 13240 13281 13250 13291 13295
subst 13240 13250 13251 13280 13296
subst 13241 12273 109 13249 13297
subst 13240 110 17 12763 13298
mp 13237 13238 13299
intro 13300
mp 13236 2000 13301
intro 13302
gen 13303
mp 113 2000 13304
intro 13305
dne 13306
mp 13232 2000 13307
intro 13308
gen 13309
mp 113 2000 13310
intro 13311
dne 13312
intro 13313
intro 13314
gen 13315
gen 13316
gen 13317
mp 123 13228 13318
intro 13319
= 12301 1
spec 103 0 2000
= 12375 1
subst 13323 5 1 2000 12542
mp 13321 13322 13324
intro 13325
intro 13326
gen 13327
gen 13328
mp 108 13320 13329
intro 13330
= 12293 173
spec 97 51 2000
= 1 6
subst 13334 173 877 12315 12511
subst 12298 877 173 13335 12295
mp 13332 13333 13336
intro 13337
gen 13338
mp 100 13331 13339
intro 13340
spec 92 1 2000
spec 3 1 2000
mp 3 13342 13343
intro 13344
gen 13345
mp 95 13341 13346
intro 13347
= 12299 1
spec 87 0 2000
mp 13349 13350 12305
intro 13351
gen 13352
mp 90 13348 13353
intro 13354
* 66 173
* 5 173
* 17 13357
= 13356 13358
imp 81 13359
all 13360
* 56 0
* 5 2396
= 13362 13363
ind 81
* 66 0
= 13366 1
= 0 1
* 5 0
* 17 0
= 13370 67
= 1 13369
mul0 1
law 13373
refl 2396
law 13375
subst 13372 2396 0 13374 13376
refl 13369
law 13378
subst 13371 0 2396 13377 13379
= 1 13370
mul0 5
law 13382
subst 13381 13369 0 13383 13379
subst 13368 13369 13363 13380 13384
mul0 56
law 13386
subst 13367 0 13363 13385 13387
mp 13364 13365 13388
* 764 6
= 13390 1
+ 79 66
* 764 5
+ 13393 764
= 13394 1
+ 80 66
* 109 66
+ 13397 764
= 13398 1
+ 56 5
* 17 13400
+ 66 17
* 109 13402
= 13403 383
* 17 6
= 1 13405
mulS 5 1
law 13407
refl 13357
law 13409
subst 13406 13357 13400 13408 13410
refl 13401
law 13412
subst 13404 13400 13357 13411 13413
= 1 13403
+ 66 1
* 109 13416
+ 13397 383
= 13417 13418
spec 9832 56 9833
spec 13419 5 13420
subst 13415 13401 13396 13421 13413
subst 13399 13401 13358 13414 13422
+ 1 764
= 13394 13424
refl 13392
law 13426
subst 13425 79 80 2000 13427
subst 13395 13396 13358 13423 13428
mulS 66 1
law 13430
subst 13391 13392 13358 13429 13431
intro 13432
gen 13433
mp 13361 13389 13434
gen 13435
gen 13436
mp 84 13355 13437
intro 13438
+ 109 17
* 13440 5
= 13441 1
* 1 18
* 5 13440
= 13444 1
+ 9729 61
+ 9731 9876
= 13447 1
+ 67 61
+ 145 9876
+ 145 1
= 13450 13451
spec 63 1 2000
spec 62 5 13453
refl 13449
law 13455
subst 13452 61 56 13454 13456
+ 1 9876
= 13447 13458
spec 62 17 13453
refl 13446
law 13461
subst 13459 9729 67 13460 13462
subst 13448 13449 74 13457 13463
* 5 110
+ 9731 56
= 13465 13466
spec 71 1 2000
spec 70 17 13468
spec 13467 5 13469
subst 13445 13446 74 13464 13470
* 13440 1
* 1 13440
= 13472 13473
spec 63 18 2000
spec 13474 1 13475
subst 13442 13443 74 13471 13476
gen 13477
gen 13478
gen 13479
mp 78 13439 13480
intro 13481
* 17 12522
* 17 173
+ 66 13484
= 13483 13485
imp 69 13486
all 13487
* 5 12299
+ 56 13369
= 13489 13490
ind 69
* 17 12301
= 13493 1
= 66 1
+ 56 0
+ 66 0
= 13497 13416
refl 13496
law 13499
subst 13498 0 13369 13384 13500
= 1 13497
add0 56
law 13503
subst 13502 13496 56 13504 13500
subst 13495 13496 13490 13501 13505
= 13493 67
refl 13489
law 13508
subst 13507 12299 1 12305 13509
subst 13494 56 13490 13506 13510
mp 13491 13492 13511
* 109 12536
= 13513 1
* 17 9
s 18
* 109 13516
= 13517 1
+ 65 17
* 109 18
+ 13520 109
= 13521 1
+ 68 17
+ 764 145
+ 13524 109
= 13525 1
+ 67 17
+ 66 13527
+ 145 109
+ 764 13529
+ 764 1
= 13530 13531
* 109 6
= 1 13533
mulS 17 1
law 13535
refl 13484
law 13537
subst 13534 13484 13527 13536 13538
refl 13528
law 13540
subst 13532 13527 13484 13539 13541
+ 13524 1
+ 764 13451
= 13543 13544
+ 1028 5
+ 13546 1
+ 1028 8
= 13547 13548
all 13549
spec 23 66 2000
spec 13550 67 13551
spec 13545 17 13552
subst 13526 13528 13485 13542 13553
= 13521 10299
refl 13519
law 13556
subst 13555 65 68 2000 13557
subst 13522 13523 13485 13554 13558
mulS 17 8
law 13560
subst 13518 13519 13485 13559 13561
= 13513 383
addS 5 1
law 13564
refl 13483
law 13566
subst 13563 12522 9 13565 13567
subst 13514 13515 13485 13562 13568
intro 13569
gen 13570
mp 13488 13512 13571
gen 13572
gen 13573
mp 72 13482 13574
intro 13575
* 173 5
= 13357 13577
imp 62 13578
all 13579
= 2396 48
ind 62
= 13369 1
* 0 5
= 1 13584
spec 49 1 2000
refl 48
law 13587
subst 13585 48 0 13586 13588
subst 13583 0 48 13589 13374
mp 13581 13582 13590
= 13405 1
= 13402 1
+ 61 5
* 6 17
= 1 13595
spec 59 1 2000
spec 58 5 13597
refl 13577
law 13599
subst 13596 13577 13594 13598 13600
= 13402 42
refl 13400
law 13603
subst 13602 56 61 2000 13604
subst 13593 13594 13577 13601 13605
subst 13592 13400 13577 13606 13408
intro 13607
gen 13608
mp 13580 13591 13609
gen 13610
mp 64 13576 13611
intro 13612
* 6 173
+ 13357 173
= 13614 13615
imp 58 13616
all 13617
* 173 0
+ 2396 0
= 13619 13620
ind 58
* 6 0
= 13623 1
+ 13369 0
= 1 13625
add0 2396
law 13627
refl 13620
law 13629
subst 13626 13620 2396 13628 13630
subst 13368 2396 13620 13631 13377
mul0 173
law 13633
subst 13624 0 13620 13632 13634
mp 13621 13622 13635
* 156 6
= 13637 1
+ 55 6
* 156 5
+ 13640 156
= 13641 1
+ 57 6
+ 66 5
+ 13644 156
= 13645 1
+ 57 5
s 13647
+ 13644 17
s 13649
= 13650 1
+ 13400 1
s 13652
+ 13402 5
s 13654
= 13655 1
+ 13400 173
+ 13402 6
= 13658 12524
refl 13657
law 13660
subst 13659 13400 13357 13411 13661
= 1 13658
addS 13400 1
law 13664
subst 13663 13657 13653 13665 13661
subst 13656 13657 13615 13662 13666
= 13650 173
+ 13644 1
+ 13416 5
= 13669 13670
+ 764 5
+ 13672 1
+ 13531 5
= 13673 13674
all 13675
spec 29 56 2000
spec 13676 1 13677
spec 13671 5 13678
refl 13648
law 13680
subst 13668 13647 13652 13679 13681
subst 13651 13653 13615 13667 13682
addS 57 5
law 13684
subst 13646 13648 13615 13683 13685
= 13641 12528
refl 13639
law 13688
subst 13687 55 57 2000 13689
subst 13642 13643 13615 13686 13690
mulS 6 1
law 13692
subst 13638 13639 13615 13691 13693
intro 13694
gen 13695
mp 13618 13636 13696
gen 13697
mp 60 13613 13698
intro 13699
* 51 173
= 13701 173
imp 53 13702
all 13703
* 51 0
= 13705 0
ind 53
mul0 51
law 13708
mp 13706 13707 13709
* 51 6
= 13711 1
+ 52 51
+ 328 51
= 13714 1
+ 52 0
s 13716
+ 328 0
s 13718
= 13719 1
s 52
= 329 173
refl 13721
law 13723
subst 13722 52 1 2000 13724
= 13719 173
add0 52
law 13727
refl 13717
law 13729
subst 13726 13716 52 13728 13730
subst 13720 13721 173 13725 13731
addS 52 0
law 13733
subst 13715 13717 173 13732 13734
mulS 51 1
law 13736
subst 13712 13713 173 13735 13737
intro 13738
gen 13739
mp 13704 13710 13740
mp 54 13700 13741
intro 13742
* 0 173
= 13744 0
imp 49 13745
all 13746
* 0 0
= 13748 0
ind 49
mul0 0
law 13751
mp 13749 13750 13752
* 0 6
= 13754 1
+ 48 0
+ 13584 0
= 13757 1
add0 48
law 13759
subst 13758 48 0 2000 13760
mulS 0 1
law 13762
subst 13755 13756 0 13761 13763
intro 13764
gen 13765
mp 13747 13753 13766
mp 50 13743 13767
intro 13768
= 110 25
imp 13770 11645
= 125 8
= 124 5
imp 13772 13773
all 13774
spec 40 17 2000
spec 13775 5 13776
spec 13771 1 13777
= 132 1
= 10267 1
spec 14 5 12294
subst 13780 13 8 13781 2000
subst 13779 42 8 13782 10302
mp 36 13778 13783
intro 13784
gen 13785
gen 13786
gen 13787
mp 47 13769 13788
intro 13789
+ 17 173
= 13791 12522
imp 13792 37
imp 38 13793
all 13794
= 12301 12299
imp 13796 101
ind 38
subst 13323 12299 1 12305 2000
subst 7342 12301 1 13799 12545
intro 13800
mp 13797 13798 13801
= 12635 9
inj 25 8
law 13804
+ 109 6
= 13806 1
subst 13807 12522 9 13565 2000
= 1 13806
addS 17 1
law 13810
refl 13791
law 13812
subst 13809 13791 12635 13811 13813
subst 12638 13791 9 13808 13814
mp 13803 13805 13815
mp 36 2000 13816
intro 13817
intro 13818
gen 13819
mp 13795 13802 13820
gen 13821
gen 13822
mp 41 13790 13823
intro 13824
+ 109 18
= 13826 1
+ 13440 5
= 13828 1
+ 13136 1
+ 17 109
+ 13831 1
+ 17 110
= 13832 13833
spec 13114 17 13115
spec 13834 1 13835
= 13828 13
spec 10300 5 10301
refl 19
law 13839
subst 13837 18 13136 13838 13840
subst 13829 13830 31 13836 13841
= 1 13828
+ 13440 1
+ 109 25
= 13844 13845
= 13251 13157
all 13847
spec 23 17 2000
spec 13848 5 13849
spec 13846 1 13850
subst 13843 19 20 13851 13840
subst 13827 19 31 13842 13852
gen 13853
gen 13854
gen 13855
mp 35 13825 13856
intro 13857
+ 17 13
+ 132 17
= 1 13860
spec 13848 1 13849
spec 13113 5 13862
refl 26
law 13864
subst 13861 26 13859 13863 13865
= 13826 110
refl 20
law 13868
subst 13867 8 13 12556 13869
subst 13827 13859 26 13866 13870
subst 13829 20 26 13871 13851
gen 13872
gen 13873
gen 13874
mp 30 13858 13875
intro 13876
+ 18 173
+ 17 12522
= 13878 13879
imp 21 13880
all 13881
+ 8 0
+ 5 12299
= 13883 13884
ind 21
+ 18 0
= 13887 1
= 18 25
= 1 12301
refl 12299
law 13891
subst 13890 12299 1 12305 13892
refl 8
law 13894
subst 13889 1 12299 13893 13895
add0 8
law 13897
subst 13888 8 13884 13896 13898
mp 13885 13886 13899
+ 13440 6
= 13901 1
s 19
s 13828
= 13904 1
s 20
s 13826
= 13907 1
+ 17 9
+ 109 13516
= 13910 110
= 1 12536
subst 13912 12522 9 13565 12604
refl 13909
law 13914
subst 13911 9 12522 13913 13915
= 1 13910
addS 17 8
law 13918
subst 13917 13909 13906 13919 13915
subst 13908 13909 13879 13916 13920
= 13904 173
refl 13903
law 13923
subst 13922 19 20 2000 13924
subst 13905 13906 13879 13921 13925
addS 18 1
law 13927
subst 13902 13903 13879 13926 13928
intro 13929
gen 13930
mp 13882 13900 13931
gen 13932
gen 13933
mp 24 13877 13934
intro 13935
+ 173 5
= 12522 13937
imp 14 13938
all 13939
= 12299 2
ind 14
+ 0 5
= 1 13943
refl 2
law 13945
subst 13944 2 1 13343 13946
subst 13321 1 2 13947 12305
mp 13941 13942 13948
= 13516 1
s 13
+ 6 17
= 1 13952
spec 11 1 2000
spec 10 5 13954
refl 13937
law 13956
subst 13953 13937 13951 13955 13957
= 13516 173
refl 9
law 13960
subst 13959 8 13 2000 13961
subst 13950 13951 13937 13958 13962
subst 12537 9 13937 13963 13565
intro 13964
gen 13965
mp 13940 13949 13966
gen 13967
mp 16 13936 13968
intro 13969
+ 6 173
s 12522
= 13971 13972
imp 10 13973
all 13974
+ 173 0
= 13976 12300
ind 10
+ 6 0
= 13979 1
subst 12486 1 12299 13893 12511
add0 173
law 13982
subst 13980 173 12300 13981 13983
mp 13977 13978 13984
+ 156 6
= 13986 1
s 7
s 12538
= 13989 1
s 9
s 13516
= 13992 173
refl 13991
law 13994
subst 13993 9 12522 13913 13995
= 13989 173
refl 13988
law 13998
subst 13997 7 9 2000 13999
subst 13990 13991 13972 13996 14000
addS 6 1
law 14002
subst 13987 13988 13972 14001 14003
intro 14004
gen 14005
mp 13975 13985 14006
gen 14007
mp 12 13970 14008
intro 14009
+ 0 173
= 14011 173
imp 3 14012
all 14013
+ 0 0
= 14015 0
ind 3
add0 0
law 14018
mp 14016 14017 14019
+ 0 6
= 14021 1
s 2
s 13943
= 14024 173
refl 14023
law 14026
subst 14025 2 1 2000 14027
addS 0 1
law 14029
subst 14022 14023 173 14028 14030
intro 14031
gen 14032
mp 14014 14020 14033
mp 4 14010 14034"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = n6) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((n17 * n18) = n6) → False)) → False) → (((n17 = (Nat.succ 0)) → False) → (n17 = n6)))) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((n7 + (n6 * n17)) = ((n8 + n11) + (n6 * n18))) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((n9 + (n6 * n17)) = ((n10 + n12) + (n6 * n18))) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n7 * n9) + (n8 * n10)) + (n6 * n17)) = ((((n7 * n10) + (n8 * n9)) + n13) + (n6 * n18))) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, (((n6 * n17) = n11) → False)) → False) → (n14 = 0)) → (((((∀ n17 : Nat, (((n6 * n17) = n11) → False)) → False) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n6 * n18)) = (n11 + (n6 * n19))) → False)) → False) → False)) → False) → False)) → False) → (n14 = (Nat.succ 0))) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n6 * n18)) = (n11 + (n6 * n19))) → False)) → False) → False)) → False) → False)) → False) → False) → (n14 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → ((((((∀ n17 : Nat, (((n6 * n17) = n12) → False)) → False) → (n15 = 0)) → (((((∀ n17 : Nat, (((n6 * n17) = n12) → False)) → False) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n6 * n18)) = (n12 + (n6 * n19))) → False)) → False) → False)) → False) → False)) → False) → (n15 = (Nat.succ 0))) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n6 * n18)) = (n12 + (n6 * n19))) → False)) → False) → False)) → False) → False)) → False) → False) → (n15 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → ((((((∀ n17 : Nat, (((n6 * n17) = n13) → False)) → False) → (n16 = 0)) → (((((∀ n17 : Nat, (((n6 * n17) = n13) → False)) → False) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n6 * n18)) = (n13 + (n6 * n19))) → False)) → False) → False)) → False) → False)) → False) → (n16 = (Nat.succ 0))) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n6 * n18)) = (n13 + (n6 * n19))) → False)) → False) → False)) → False) → False)) → False) → False) → (n16 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((n16 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n17)) = ((n14 * n15) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n18))) → False)) → False) → False)) → False))))))))))))))))))) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((((∀ n9 : Nat, (((n6 * n9) = n7) → False)) → False) → (n8 = 0)) → (((((∀ n9 : Nat, (((n6 * n9) = n7) → False)) → False) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n9 * n9) + (n6 * n10)) = (n7 + (n6 * n11))) → False)) → False) → False)) → False) → False)) → False) → (n8 = (Nat.succ 0))) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n9 * n9) + (n6 * n10)) = (n7 + (n6 * n11))) → False)) → False) → False)) → False) → False)) → False) → False) → (n8 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → ((((n8 = 0) → ((∀ n9 : Nat, (((n6 * n9) = n7) → False)) → False)) → ((((∀ n9 : Nat, (((n6 * n9) = n7) → False)) → False) → (n8 = 0)) → False)) → False))))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((n7 + (n6 * n11)) = (n8 + (n6 * n12))) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, (((n6 * n11) = n7) → False)) → False) → (n9 = 0)) → (((((∀ n11 : Nat, (((n6 * n11) = n7) → False)) → False) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n11 * n11) + (n6 * n12)) = (n7 + (n6 * n13))) → False)) → False) → False)) → False) → False)) → False) → (n9 = (Nat.succ 0))) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n11 * n11) + (n6 * n12)) = (n7 + (n6 * n13))) → False)) → False) → False)) → False) → False)) → False) → False) → (n9 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → ((((((∀ n11 : Nat, (((n6 * n11) = n8) → False)) → False) → (n10 = 0)) → (((((∀ n11 : Nat, (((n6 * n11) = n8) → False)) → False) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n11 * n11) + (n6 * n12)) = (n8 + (n6 * n13))) → False)) → False) → False)) → False) → False)) → False) → (n10 = (Nat.succ 0))) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n11 * n11) + (n6 * n12)) = (n8 + (n6 * n13))) → False)) → False) → False)) → False) → False)) → False) → False) → (n10 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → (n9 = n10))))))))) → False)) → False) → False)) → False) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n11) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n11) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = n11)))) → False)) → False))))) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n7)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n6) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n16 : Nat, ((n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)) → False)) → False) → False)) → False) → (((((n15 = 0) → (n14 = 0)) → ((((n15 = 0) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((n0 + (n15 * n17)) = ((n1 + n16) + (n15 * n18))) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, (((n15 * n17) = n16) → False)) → False) → (n14 = 0)) → (((((∀ n17 : Nat, (((n15 * n17) = n16) → False)) → False) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19))) → False)) → False) → False)) → False) → False)) → False) → (n14 = (Nat.succ 0))) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19))) → False)) → False) → False)) → False) → False)) → False) → False) → (n14 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n8)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n6) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n16 : Nat, ((n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)) → False)) → False) → False)) → False) → (((((n15 = 0) → (n14 = 0)) → ((((n15 = 0) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((n2 + (n15 * n17)) = ((n3 + n16) + (n15 * n18))) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, (((n15 * n17) = n16) → False)) → False) → (n14 = 0)) → (((((∀ n17 : Nat, (((n15 * n17) = n16) → False)) → False) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19))) → False)) → False) → False)) → False) → False)) → False) → (n14 = (Nat.succ 0))) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19))) → False)) → False) → False)) → False) → False)) → False) → False) → (n14 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n6) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n16 : Nat, ((n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)) → False)) → False) → False)) → False) → (((((n15 = 0) → (n14 = 0)) → ((((n15 = 0) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((n0 * n2) + (n1 * n3)) + (n15 * n17)) = ((((n0 * n3) + (n1 * n2)) + n16) + (n15 * n18))) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, (((n15 * n17) = n16) → False)) → False) → (n14 = 0)) → (((((∀ n17 : Nat, (((n15 * n17) = n16) → False)) → False) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19))) → False)) → False) → False)) → False) → False)) → False) → (n14 = (Nat.succ 0))) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19))) → False)) → False) → False)) → False) → False)) → False) → False) → (n14 = (Nat.succ (Nat.succ 0)))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n9 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = ((n7 * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11))) → False)) → False) → False)) → False)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = n6)) ∧ (∀ n17 : Nat, ((∃ n18 : Nat, ((n17 * n18) = n6)) → (((n17 = (Nat.succ 0)) → False) → (n17 = n6))))) → ((∃ n17 : Nat, (∃ n18 : Nat, ((n7 + (n6 * n17)) = ((n8 + n11) + (n6 * n18))))) → ((∃ n17 : Nat, (∃ n18 : Nat, ((n9 + (n6 * n17)) = ((n10 + n12) + (n6 * n18))))) → ((∃ n17 : Nat, (∃ n18 : Nat, ((((n7 * n9) + (n8 * n10)) + (n6 * n17)) = ((((n7 * n10) + (n8 * n9)) + n13) + (n6 * n18))))) → ((((∃ n17 : Nat, ((n6 * n17) = n11)) → (n14 = 0)) ∧ (((∃ n17 : Nat, ((n6 * n17) = n11)) → False) → (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n6 * n18)) = (n11 + (n6 * n19)))))) → (n14 = (Nat.succ 0))) ∧ (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n6 * n18)) = (n11 + (n6 * n19)))))) → False) → (n14 = (Nat.succ (Nat.succ 0))))))) → ((((∃ n17 : Nat, ((n6 * n17) = n12)) → (n15 = 0)) ∧ (((∃ n17 : Nat, ((n6 * n17) = n12)) → False) → (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n6 * n18)) = (n12 + (n6 * n19)))))) → (n15 = (Nat.succ 0))) ∧ (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n6 * n18)) = (n12 + (n6 * n19)))))) → False) → (n15 = (Nat.succ (Nat.succ 0))))))) → ((((∃ n17 : Nat, ((n6 * n17) = n13)) → (n16 = 0)) ∧ (((∃ n17 : Nat, ((n6 * n17) = n13)) → False) → (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n6 * n18)) = (n13 + (n6 * n19)))))) → (n16 = (Nat.succ 0))) ∧ (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n6 * n18)) = (n13 + (n6 * n19)))))) → False) → (n16 = (Nat.succ (Nat.succ 0))))))) → (∃ n17 : Nat, (∃ n18 : Nat, ((n16 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n17)) = ((n14 * n15) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n18))))))))))))))))))))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((∃ n9 : Nat, ((n6 * n9) = n7)) → (n8 = 0)) ∧ (((∃ n9 : Nat, ((n6 * n9) = n7)) → False) → (((∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n9 * n9) + (n6 * n10)) = (n7 + (n6 * n11)))))) → (n8 = (Nat.succ 0))) ∧ (((∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n9 * n9) + (n6 * n10)) = (n7 + (n6 * n11)))))) → False) → (n8 = (Nat.succ (Nat.succ 0))))))) → (((n8 = 0) → (∃ n9 : Nat, ((n6 * n9) = n7))) ∧ ((∃ n9 : Nat, ((n6 * n9) = n7)) → (n8 = 0))))))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, ((n7 + (n6 * n11)) = (n8 + (n6 * n12))))) → ((((∃ n11 : Nat, ((n6 * n11) = n7)) → (n9 = 0)) ∧ (((∃ n11 : Nat, ((n6 * n11) = n7)) → False) → (((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n11 * n11) + (n6 * n12)) = (n7 + (n6 * n13)))))) → (n9 = (Nat.succ 0))) ∧ (((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n11 * n11) + (n6 * n12)) = (n7 + (n6 * n13)))))) → False) → (n9 = (Nat.succ (Nat.succ 0))))))) → ((((∃ n11 : Nat, ((n6 * n11) = n8)) → (n10 = 0)) ∧ (((∃ n11 : Nat, ((n6 * n11) = n8)) → False) → (((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n11 * n11) + (n6 * n12)) = (n8 + (n6 * n13)))))) → (n10 = (Nat.succ 0))) ∧ (((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n11 * n11) + (n6 * n12)) = (n8 + (n6 * n13)))))) → False) → (n10 = (Nat.succ (Nat.succ 0))))))) → (n9 = n10))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n11)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n11)) → (((n12 = (Nat.succ 0)) → False) → (n12 = n11))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n7)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n6)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n16 : Nat, (n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)))) ∧ (((n15 = 0) → (n14 = 0)) ∧ (((n15 = 0) → False) → (∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, ((n0 + (n15 * n17)) = ((n1 + n16) + (n15 * n18))))) ∧ (((∃ n17 : Nat, ((n15 * n17) = n16)) → (n14 = 0)) ∧ (((∃ n17 : Nat, ((n15 * n17) = n16)) → False) → (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19)))))) → (n14 = (Nat.succ 0))) ∧ (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19)))))) → False) → (n14 = (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))))))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n8)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n6)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n16 : Nat, (n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)))) ∧ (((n15 = 0) → (n14 = 0)) ∧ (((n15 = 0) → False) → (∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, ((n2 + (n15 * n17)) = ((n3 + n16) + (n15 * n18))))) ∧ (((∃ n17 : Nat, ((n15 * n17) = n16)) → (n14 = 0)) ∧ (((∃ n17 : Nat, ((n15 * n17) = n16)) → False) → (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19)))))) → (n14 = (Nat.succ 0))) ∧ (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19)))))) → False) → (n14 = (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))))))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n6)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n16 : Nat, (n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)))) ∧ (((n15 = 0) → (n14 = 0)) ∧ (((n15 = 0) → False) → (∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, ((((n0 * n2) + (n1 * n3)) + (n15 * n17)) = ((((n0 * n3) + (n1 * n2)) + n16) + (n15 * n18))))) ∧ (((∃ n17 : Nat, ((n15 * n17) = n16)) → (n14 = 0)) ∧ (((∃ n17 : Nat, ((n15 * n17) = n16)) → False) → (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19)))))) → (n14 = (Nat.succ 0))) ∧ (((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n17 * n17) + (n15 * n18)) = (n16 + (n15 * n19)))))) → False) → (n14 = (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))))))))))))))) → (∃ n10 : Nat, (∃ n11 : Nat, ((n9 + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) = ((n7 * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)))))))))))))))))))) :=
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
