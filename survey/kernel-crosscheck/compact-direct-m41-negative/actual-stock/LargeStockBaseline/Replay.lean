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
v n3
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n4
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
+ 1 3
v n1
* 1 24
s 25
= 23 26
imp 27 9
all 28
imp 29 9
v n2
* 3 26
+ 32 0
= 31 33
imp 34 9
all 35
imp 36 9
imp 37 9
imp 30 38
imp 39 9
s 5
+ 41 3
v n10
= 42 43
imp 44 9
all 45
imp 46 9
s 31
+ 48 3
v n6
* 41 50
s 51
= 49 52
imp 53 9
all 54
imp 55 9
v n7
* 3 52
+ 58 31
= 57 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 56 64
imp 65 9
s 24
+ 67 3
* 41 13
s 69
= 68 70
imp 71 9
all 72
imp 73 9
v n5
* 3 70
+ 76 24
= 75 77
imp 78 9
all 79
imp 80 9
imp 81 9
imp 74 82
imp 83 9
v n12
* 31 85
v n11
* 87 24
+ 86 88
s 89
+ 90 3
s 41
* 92 50
s 93
= 91 94
imp 95 9
all 96
imp 97 9
* 3 94
+ 99 89
= 57 100
imp 101 9
all 102
imp 103 9
imp 104 9
imp 98 105
imp 106 9
* 24 85
+ 31 108
s 109
+ 110 3
* 92 13
s 112
= 111 113
imp 114 9
all 115
imp 116 9
* 3 113
+ 118 109
= 75 119
imp 120 9
all 121
imp 122 9
imp 123 9
imp 117 124
imp 125 9
imp 126 9
imp 107 127
imp 128 9
imp 84 129
imp 66 130
imp 47 131
all 132
all 133
all 134
s 50
+ 136 3
s 57
* 138 5
s 139
= 137 140
imp 141 9
all 142
imp 143 9
* 3 140
+ 145 50
= 13 146
imp 147 9
all 148
imp 149 9
imp 150 9
imp 144 151
imp 152 9
s 75
+ 154 3
* 138 24
s 156
= 155 157
imp 158 9
all 159
imp 160 9
* 3 157
+ 162 75
= 31 163
imp 164 9
all 165
imp 166 9
imp 167 9
imp 161 168
imp 169 9
imp 170 9
imp 153 171
imp 172 9
imp 173 9
imp 135 174
imp 175 9
imp 176 9
imp 40 177
imp 178 9
imp 179 9
imp 22 180
imp 181 9
imp 182 9
all 183
imp 184 9
imp 185 9
all 186
imp 187 9
imp 188 9
all 189
imp 190 9
imp 191 9
all 192
imp 193 9
imp 194 9
all 195
imp 196 9
imp 197 9
all 198
imp 199 9
all 200
all 201
all 202
v n8
* 204 204
+ 57 1
= 205 206
v n14
= 42 208
imp 209 9
all 210
imp 211 9
v n16
* 31 213
v n15
* 215 24
+ 214 216
s 217
+ 218 3
= 219 94
imp 220 9
all 221
imp 222 9
+ 99 217
= 57 224
imp 225 9
all 226
imp 227 9
imp 228 9
imp 223 229
imp 230 9
* 24 213
+ 31 232
s 233
+ 234 3
= 235 113
imp 236 9
all 237
imp 238 9
+ 118 233
= 75 240
imp 241 9
all 242
imp 243 9
imp 244 9
imp 239 245
imp 246 9
imp 247 9
imp 231 248
imp 249 9
imp 84 250
imp 66 251
imp 212 252
all 253
all 254
all 255
s 43
+ 257 3
s 87
* 259 5
s 260
= 258 261
imp 262 9
all 263
imp 264 9
* 3 261
+ 266 43
= 13 267
imp 268 9
all 269
imp 270 9
imp 271 9
imp 265 272
imp 273 9
v n9
s 275
+ 276 3
* 259 24
s 278
= 277 279
imp 280 9
all 281
imp 282 9
* 3 279
+ 284 275
= 31 285
imp 286 9
all 287
imp 288 9
imp 289 9
imp 283 290
imp 291 9
imp 292 9
imp 274 293
imp 294 9
imp 295 9
imp 256 296
imp 297 9
imp 298 9
imp 40 299
imp 300 9
imp 301 9
imp 22 302
imp 303 9
imp 304 9
all 305
imp 306 9
imp 307 9
all 308
imp 309 9
imp 310 9
all 311
imp 312 9
imp 313 9
all 314
imp 315 9
s 208
= 42 317
imp 318 9
all 319
imp 320 9
imp 321 252
all 322
all 323
all 324
s 204
+ 326 3
s 259
* 328 5
s 329
= 327 330
imp 331 9
all 332
imp 333 9
* 3 330
+ 335 204
= 13 336
imp 337 9
all 338
imp 339 9
imp 340 9
imp 334 341
imp 342 9
+ 138 3
* 328 24
s 345
= 344 346
imp 347 9
all 348
imp 349 9
* 3 346
+ 351 57
= 31 352
imp 353 9
all 354
imp 355 9
imp 356 9
imp 350 357
imp 358 9
imp 359 9
imp 343 360
imp 361 9
imp 362 9
imp 325 363
imp 364 9
imp 365 9
imp 40 366
imp 367 9
imp 368 9
imp 22 369
imp 370 9
imp 371 9
all 372
imp 373 9
imp 374 9
all 375
imp 376 9
imp 377 9
all 378
imp 379 9
imp 380 9
all 381
imp 382 9
s 317
= 42 384
imp 385 9
all 386
imp 387 9
imp 388 252
all 389
all 390
all 391
s 328
* 393 5
s 394
= 137 395
imp 396 9
all 397
imp 398 9
* 3 395
+ 400 50
= 13 401
imp 402 9
all 403
imp 404 9
imp 405 9
imp 399 406
imp 407 9
* 393 24
s 409
= 155 410
imp 411 9
all 412
imp 413 9
* 3 410
+ 415 75
= 31 416
imp 417 9
all 418
imp 419 9
imp 420 9
imp 414 421
imp 422 9
imp 423 9
imp 408 424
imp 425 9
imp 426 9
imp 392 427
imp 428 9
imp 429 9
imp 40 430
imp 431 9
imp 432 9
imp 22 433
imp 434 9
imp 435 9
all 436
imp 437 9
imp 438 9
all 439
imp 440 9
imp 441 9
all 442
imp 443 9
imp 444 9
all 445
imp 446 9
+ 24 75
* 2 204
* 449 5
= 448 450
+ 3 13
* 449 31
= 452 453
imp 454 9
imp 451 455
imp 456 9
imp 447 457
imp 383 458
imp 316 459
imp 207 460
all 461
all 462
all 463
all 464
all 465
all 466
all 467
all 468
all 469
imp 470 9
imp 203 471
imp 472 9"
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
s 51
+ 216 1
* 51 112
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 127 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
+ 51 1
* 51 5
s 234
= 233 235
imp 236 89
all 237
imp 238 89
* 1 235
+ 240 0
= 17 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 239 246
imp 247 89
s 112
+ 249 1
= 250 0
imp 251 89
all 252
imp 253 89
v n6
* 249 255
s 256
= 169 257
imp 258 89
all 259
imp 260 89
v n7
* 1 257
+ 263 17
= 262 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 261 269
imp 270 89
* 249 127
s 272
= 7 273
imp 274 89
all 275
imp 276 89
v n5
* 1 273
+ 279 5
= 278 280
imp 281 89
all 282
imp 283 89
imp 284 89
imp 277 285
imp 286 89
v n9
* 17 288
v n8
* 290 5
+ 289 291
s 292
+ 293 1
s 249
* 295 255
s 296
= 294 297
imp 298 89
all 299
imp 300 89
* 1 297
+ 302 292
= 262 303
imp 304 89
all 305
imp 306 89
imp 307 89
imp 301 308
imp 309 89
* 5 288
+ 17 311
s 312
+ 313 1
* 295 127
s 315
= 314 316
imp 317 89
all 318
imp 319 89
* 1 316
+ 321 312
= 278 322
imp 323 89
all 324
imp 325 89
imp 326 89
imp 320 327
imp 328 89
imp 329 89
imp 310 330
imp 331 89
imp 287 332
imp 271 333
imp 254 334
all 335
all 336
all 337
imp 248 89
imp 232 339
imp 340 89
imp 341 89
imp 338 342
imp 343 89
imp 344 89
imp 248 345
imp 346 89
imp 347 89
imp 232 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 353 89
all 354
imp 355 89
imp 356 89
all 357
imp 358 89
imp 359 89
all 360
imp 361 89
all 362
all 363
= 233 6
imp 365 89
all 366
imp 367 89
all 368
= 233 17
imp 370 89
all 371
imp 372 89
= 233 5
imp 374 89
all 375
imp 376 89
= 233 69
imp 378 89
all 379
imp 380 89
imp 377 381
imp 373 382
all 383
all 384
* 112 1
= 386 17
imp 387 89
all 388
imp 389 89
= 386 69
imp 391 89
all 392
imp 393 89
imp 390 394
all 395
all 396
all 397
imp 173 108
all 399
all 400
= 25 69
imp 402 89
all 403
imp 404 89
imp 377 405
all 406
all 407
= 8 112
imp 409 89
all 410
imp 411 89
= 59 17
imp 413 89
all 414
imp 415 89
imp 412 416
imp 377 417
all 418
imp 121 89
imp 419 420
imp 421 89
imp 422 89
imp 377 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
= 7 249
imp 431 89
all 432
imp 433 89
* 249 1
+ 435 5
= 436 17
imp 437 89
all 438
imp 439 89
imp 440 89
imp 434 441
imp 442 89
imp 443 89
all 444
imp 445 89
all 446
all 447
* 168 112
s 449
= 7 450
imp 451 89
all 452
imp 453 89
* 450 1
+ 455 5
= 456 127
imp 457 89
all 458
imp 459 89
imp 460 89
imp 454 461
imp 462 89
* 1 450
+ 464 5
= 127 465
imp 466 89
all 467
imp 468 89
imp 469 89
imp 454 470
imp 471 89
imp 463 472
all 473
all 474
all 475
all 476
imp 472 89
all 478
imp 479 89
all 480
all 481
all 482
imp 377 197
all 484
* 5 5
* 5 486
s 487
= 58 488
imp 489 89
all 490
imp 491 89
imp 377 492
all 493
* 112 17
* 495 59
* 148 70
= 496 497
all 498
all 499
all 500
all 501
= 233 127
imp 503 89
all 504
imp 505 89
= 8 127
imp 507 89
all 508
imp 509 89
= 59 278
imp 511 89
all 512
imp 513 89
imp 510 514
imp 377 515
all 516
= 25 112
imp 518 89
all 519
imp 520 89
= 7 17
imp 522 89
all 523
imp 524 89
* 168 278
s 526
* 527 5
* 249 278
s 529
* 530 1
s 531
= 528 532
imp 533 89
all 534
imp 535 89
imp 536 89
all 537
imp 538 89
imp 525 539
imp 521 540
imp 517 541
imp 506 542
all 543
all 544
all 545
all 546
s 70
* 5 548
+ 549 1
* 17 550
s 551
s 69
* 553 548
= 552 554
all 555
all 556
all 557
= 59 112
imp 559 89
all 560
imp 561 89
imp 204 562
imp 377 563
all 564
= 7 112
imp 566 89
all 567
imp 568 89
* 6 127
s 570
* 571 1
* 273 17
s 573
= 572 574
imp 575 89
all 576
imp 577 89
imp 569 578
all 579
imp 580 89
all 581
imp 582 89
imp 565 583
imp 373 584
all 585
all 586
s 435
+ 495 5
* 588 589
+ 17 590
* 1 589
+ 592 17
* 593 249
+ 594 5
= 591 595
all 596
all 597
all 598
all 599
= 169 273
imp 601 89
all 602
imp 603 89
+ 279 17
= 278 605
imp 606 89
all 607
imp 608 89
imp 609 89
imp 604 610
imp 611 89
* 273 1
= 613 5
imp 614 89
all 615
imp 616 89
+ 278 5
= 618 605
imp 619 89
all 620
imp 621 89
imp 622 89
imp 604 623
imp 624 89
imp 617 625
imp 612 626
all 627
all 628
all 629
all 630
all 631
= 233 112
imp 633 89
all 634
imp 635 89
= 59 127
imp 637 89
all 638
imp 639 89
imp 412 640
imp 377 641
all 642
= 5 605
imp 644 89
all 645
imp 646 89
imp 647 89
imp 604 648
imp 649 89
= 169 278
imp 651 89
all 652
imp 653 89
* 168 255
s 655
= 7 656
imp 657 89
all 658
imp 659 89
* 1 656
+ 661 5
= 262 662
imp 663 89
all 664
imp 665 89
imp 666 89
imp 660 667
imp 668 89
= 112 662
imp 670 89
all 671
imp 672 89
imp 673 89
imp 660 674
imp 675 89
imp 669 676
imp 654 677
all 678
all 679
imp 680 89
imp 650 681
imp 682 89
imp 683 89
all 684
imp 685 89
imp 412 686
imp 643 687
imp 636 688
all 689
all 690
all 691
all 692
imp 472 510
all 694
all 695
all 696
all 697
imp 200 525
all 699
all 700
s 127
+ 702 1
s 278
= 703 704
imp 705 89
all 706
imp 707 89
* 702 5
+ 709 112
= 710 278
* 702 1
+ 712 17
= 713 278
imp 714 204
imp 711 715
imp 708 716
all 717
all 718
all 719
all 720
all 721
all 722
= 169 249
imp 724 89
all 725
imp 726 89
+ 435 17
= 728 127
imp 729 89
all 730
imp 731 89
imp 732 89
imp 727 733
imp 734 89
= 436 127
imp 736 89
all 737
imp 738 89
imp 739 89
imp 434 740
imp 741 89
imp 742 104
imp 735 743
all 744
all 745
all 746
all 747
imp 472 463
all 749
all 750
all 751
all 752
imp 287 104
imp 612 754
all 755
all 756
all 757
all 758
all 759
= 128 5
imp 761 89
all 762
imp 763 89
* 168 127
s 765
= 7 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 5
= 112 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
imp 669 779
imp 654 780
all 781
all 782
imp 783 89
all 784
imp 785 89
imp 764 786
imp 419 787
imp 377 788
all 789
all 790
all 791
all 792
s 709
= 250 794
imp 795 89
all 796
imp 797 89
* 1 794
+ 799 112
= 17 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 798 805
imp 806 89
= 169 255
imp 808 89
all 809
imp 810 89
* 168 262
s 812
= 7 813
imp 814 89
all 815
imp 816 89
* 1 813
+ 818 5
= 290 819
imp 820 89
all 821
imp 822 89
imp 823 89
imp 817 824
imp 825 89
imp 826 472
imp 811 827
all 828
all 829
imp 830 89
imp 807 831
imp 832 89
imp 833 89
all 834
imp 835 89
imp 836 89
all 837
imp 838 89
all 839
all 840
all 841
all 842
* 168 290
s 844
= 7 845
imp 846 89
all 847
imp 848 89
* 1 845
+ 850 5
= 288 851
imp 852 89
all 853
imp 854 89
imp 855 89
imp 849 856
imp 857 89
imp 858 669
imp 654 859
all 860
all 861
= 169 112
imp 863 89
all 864
imp 865 89
= 278 772
imp 867 89
all 868
imp 869 89
imp 870 89
imp 770 871
imp 872 89
imp 873 669
imp 866 874
imp 862 875
all 876
all 877
all 878
all 879
all 880
all 881
all 882
v n10
= 250 884
imp 885 89
all 886
imp 887 89
v n12
* 17 889
v n11
* 891 5
+ 890 892
s 893
+ 894 1
= 895 297
imp 896 89
all 897
imp 898 89
+ 302 893
= 262 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 899 905
imp 906 89
* 5 889
+ 17 908
s 909
+ 910 1
= 911 316
imp 912 89
all 913
imp 914 89
+ 321 909
= 278 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 923 89
imp 907 924
imp 925 89
imp 287 926
imp 271 927
imp 888 928
all 929
all 930
all 931
s 255
+ 933 1
s 262
* 935 112
s 936
= 934 937
imp 938 89
all 939
imp 940 89
* 1 937
+ 942 255
= 127 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 941 948
imp 949 89
+ 704 1
* 935 5
s 952
= 951 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 278
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 950 967
imp 968 89
imp 969 89
imp 932 970
imp 971 89
imp 972 89
imp 248 973
imp 974 89
imp 975 89
imp 232 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
s 884
= 250 991
imp 992 89
all 993
imp 994 89
imp 995 928
all 996
all 997
all 998
* 255 288
* 290 278
+ 1000 1001
s 1002
+ 1003 1
s 935
* 1005 112
s 1006
= 1004 1007
imp 1008 89
all 1009
imp 1010 89
* 1 1007
+ 1012 1002
= 127 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1011 1018
imp 1019 89
* 278 288
+ 255 1021
s 1022
+ 1023 1
* 1005 5
s 1025
= 1024 1026
imp 1027 89
all 1028
imp 1029 89
* 1 1026
+ 1031 1022
= 17 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 1030 1037
imp 1038 89
imp 1039 89
imp 1020 1040
imp 1041 89
imp 1042 89
imp 999 1043
imp 1044 89
imp 1045 89
imp 248 1046
imp 1047 89
imp 1048 89
imp 232 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 990 1063
all 1064
all 1065
all 1066
all 1067
all 1068
imp 990 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
all 1075
all 1076
all 1077
= 934 1007
imp 1079 89
all 1080
imp 1081 89
+ 1012 255
= 127 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1082 1088
imp 1089 89
= 951 1026
imp 1091 89
all 1092
imp 1093 89
+ 1031 278
= 17 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1094 1100
imp 1101 89
imp 1102 89
imp 1090 1103
imp 1104 89
imp 1105 89
imp 999 1106
imp 1107 89
imp 1108 89
imp 248 1109
imp 1110 89
imp 1111 89
imp 232 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
= 250 889
imp 1127 89
all 1128
imp 1129 89
v n14
* 17 1131
v n13
* 1133 5
+ 1132 1134
s 1135
+ 1136 1
= 1137 297
imp 1138 89
all 1139
imp 1140 89
+ 302 1135
= 262 1142
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
imp 1141 1147
imp 1148 89
* 5 1131
+ 17 1150
s 1151
+ 1152 1
= 1153 316
imp 1154 89
all 1155
imp 1156 89
+ 321 1151
= 278 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 1157 1163
imp 1164 89
imp 1165 89
imp 1149 1166
imp 1167 89
imp 287 1168
imp 271 1169
imp 1130 1170
all 1171
all 1172
all 1173
s 288
* 1175 112
s 1176
= 934 1177
imp 1178 89
all 1179
imp 1180 89
* 1 1177
+ 1182 255
= 127 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1181 1188
imp 1189 89
* 1175 5
s 1191
= 951 1192
imp 1193 89
all 1194
imp 1195 89
* 1 1192
+ 1197 278
= 17 1198
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
imp 1196 1203
imp 1204 89
imp 1205 89
imp 1190 1206
imp 1207 89
imp 1208 89
imp 1174 1209
imp 1210 89
imp 1211 89
imp 248 1212
imp 1213 89
imp 1214 89
imp 232 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
* 5 255
* 278 1
+ 1230 1231
= 112 1232
* 1 255
+ 5 1234
= 17 1235
imp 1236 89
imp 1233 1237
imp 1238 89
imp 1239 89
imp 1229 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1126 1248
all 1249
all 1250
all 1251
all 1252
all 1253
* 17 891
* 884 5
+ 1255 1256
s 1257
+ 1258 1
= 1259 297
imp 1260 89
all 1261
imp 1262 89
+ 302 1257
= 262 1264
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
imp 1263 1269
imp 1270 89
* 5 891
+ 17 1272
s 1273
+ 1274 1
= 1275 316
imp 1276 89
all 1277
imp 1278 89
+ 321 1273
= 278 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1279 1285
imp 1286 89
imp 1287 89
imp 1271 1288
imp 1289 89
imp 287 1290
imp 271 1291
imp 254 1292
all 1293
all 1294
all 1295
= 934 219
imp 1297 89
all 1298
imp 1299 89
+ 224 255
= 127 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1300 1306
imp 1307 89
= 951 235
imp 1309 89
all 1310
imp 1311 89
+ 240 278
= 17 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
imp 1312 1318
imp 1319 89
imp 1320 89
imp 1308 1321
imp 1322 89
imp 1323 89
imp 1296 1324
imp 1325 89
imp 1326 89
imp 248 1327
imp 1328 89
imp 1329 89
imp 232 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
= 5 51
imp 1345 192
imp 1346 89
imp 1344 1347
all 1348
all 1349
all 1350
all 1351
s 290
+ 1353 1
= 1354 1177
imp 1355 89
all 1356
imp 1357 89
+ 1182 290
= 127 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
+ 935 1
= 1367 1192
imp 1368 89
all 1369
imp 1370 89
+ 1197 262
= 17 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1371 1377
imp 1378 89
imp 1379 89
imp 1366 1380
imp 1381 89
imp 1382 89
imp 1174 1383
imp 1384 89
imp 1385 89
imp 248 1386
imp 1387 89
imp 1388 89
imp 232 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
= 112 5
= 17 1
imp 1405 89
imp 1404 1406
imp 1407 89
imp 1229 1408
imp 1403 1409
all 1410
all 1411
all 1412
all 1413
all 1414
all 1415
all 1416
s 889
= 250 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 1170
all 1423
all 1424
all 1425
s 1175
* 1427 112
s 1428
= 934 1429
imp 1430 89
all 1431
imp 1432 89
* 1 1429
+ 1434 255
= 127 1435
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
imp 1433 1440
imp 1441 89
* 1427 5
s 1443
= 951 1444
imp 1445 89
all 1446
imp 1447 89
* 1 1444
+ 1449 278
= 17 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1448 1455
imp 1456 89
imp 1457 89
imp 1442 1458
imp 1459 89
imp 1460 89
imp 1426 1461
imp 1462 89
imp 1463 89
imp 248 1464
imp 1465 89
imp 1466 89
imp 232 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
* 112 255
* 278 17
+ 1482 1483
= 5 1484
* 17 255
+ 112 1486
= 1 1487
imp 1488 89
imp 1485 1489
imp 1490 89
imp 1481 1491
imp 1403 1492
all 1493
all 1494
all 1495
all 1496
all 1497
all 1498
all 1499
* 290 290
+ 262 51
= 1501 1502
= 250 1131
imp 1504 89
all 1505
imp 1506 89
v n16
* 17 1508
v n15
* 1510 5
+ 1509 1511
s 1512
+ 1513 1
= 1514 297
imp 1515 89
all 1516
imp 1517 89
+ 302 1512
= 262 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
* 5 1508
+ 17 1527
s 1528
+ 1529 1
= 1530 316
imp 1531 89
all 1532
imp 1533 89
+ 321 1528
= 278 1535
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
imp 1534 1540
imp 1541 89
imp 1542 89
imp 1526 1543
imp 1544 89
imp 287 1545
imp 271 1546
imp 1507 1547
all 1548
all 1549
all 1550
+ 991 1
s 891
* 1553 112
s 1554
= 1552 1555
imp 1556 89
all 1557
imp 1558 89
* 1 1555
+ 1560 884
= 127 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 1559 1566
imp 1567 89
+ 1175 1
* 1553 5
s 1570
= 1569 1571
imp 1572 89
all 1573
imp 1574 89
* 1 1571
+ 1576 288
= 17 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1575 1582
imp 1583 89
imp 1584 89
imp 1568 1585
imp 1586 89
imp 1587 89
imp 1551 1588
imp 1589 89
imp 1590 89
imp 248 1591
imp 1592 89
imp 1593 89
imp 232 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
s 1131
= 250 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 1547
all 1614
all 1615
all 1616
s 1553
* 1618 112
s 1619
= 1354 1620
imp 1621 89
all 1622
imp 1623 89
* 1 1620
+ 1625 290
= 127 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1624 1631
imp 1632 89
* 1618 5
s 1634
= 1367 1635
imp 1636 89
all 1637
imp 1638 89
* 1 1635
+ 1640 262
= 17 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1639 1646
imp 1647 89
imp 1648 89
imp 1633 1649
imp 1650 89
imp 1651 89
imp 1617 1652
imp 1653 89
imp 1654 89
imp 248 1655
imp 1656 89
imp 1657 89
imp 232 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
s 1609
= 250 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 1547
all 1678
all 1679
all 1680
s 1618
* 1682 112
s 1683
= 934 1684
imp 1685 89
all 1686
imp 1687 89
* 1 1684
+ 1689 255
= 127 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 1688 1695
imp 1696 89
* 1682 5
s 1698
= 951 1699
imp 1700 89
all 1701
imp 1702 89
* 1 1699
+ 1704 278
= 17 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1703 1710
imp 1711 89
imp 1712 89
imp 1697 1713
imp 1714 89
imp 1715 89
imp 1681 1716
imp 1717 89
imp 1718 89
imp 248 1719
imp 1720 89
imp 1721 89
imp 232 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
+ 5 278
* 216 290
* 1738 112
= 1737 1739
+ 1 127
* 1738 17
= 1741 1742
imp 1743 89
imp 1740 1744
imp 1745 89
imp 1736 1746
imp 1672 1747
imp 1608 1748
imp 1503 1749
all 1750
all 1751
all 1752
all 1753
all 1754
all 1755
all 1756
all 1757
all 1758
hyp
mp 1078 1760 1760
mp 1759 1761 1760
intro 1762
intro 1763
+ 1 255
* 216 288
* 1766 127
= 1765 1767
* 112 290
* 262 17
+ 1769 1770
= 1 17
= 5 1771
* 17 290
+ 112 1774
= 1 1775
imp 1776 89
imp 1773 1777
s 1510
= 250 1779
imp 1780 89
all 1781
imp 1782 89
v n17
* 17 1784
* 1508 5
+ 1785 1786
s 1787
+ 1788 1
= 1789 297
imp 1790 89
all 1791
imp 1792 89
+ 302 1787
= 262 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1793 1799
imp 1800 89
* 5 1784
+ 17 1802
s 1803
+ 1804 1
= 1805 316
imp 1806 89
all 1807
imp 1808 89
+ 321 1803
= 278 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 1809 1815
imp 1816 89
imp 1817 89
imp 1801 1818
imp 1819 89
imp 287 1820
imp 271 1821
imp 1783 1822
all 1823
all 1824
all 1825
s 1418
* 1827 112
s 1828
= 1569 1829
imp 1830 89
all 1831
imp 1832 89
* 1 1829
+ 1834 288
= 127 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1833 1840
imp 1841 89
* 1827 5
s 1843
= 1354 1844
imp 1845 89
all 1846
imp 1847 89
* 1 1844
+ 1849 290
= 17 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 1848 1855
imp 1856 89
imp 1857 89
imp 1842 1858
imp 1859 89
imp 1860 89
imp 1826 1861
imp 1862 89
imp 1863 89
imp 248 1864
imp 1865 89
imp 1866 89
imp 232 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
s 1779
= 250 1882
imp 1883 89
all 1884
imp 1885 89
imp 1886 1822
all 1887
all 1888
all 1889
s 1827
* 1891 112
s 1892
= 1367 1893
imp 1894 89
all 1895
imp 1896 89
* 1 1893
+ 1898 262
= 127 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1897 1904
imp 1905 89
* 1891 5
s 1907
= 951 1908
imp 1909 89
all 1910
imp 1911 89
* 1 1908
+ 1913 278
= 17 1914
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
imp 1912 1919
imp 1920 89
imp 1921 89
imp 1906 1922
imp 1923 89
imp 1924 89
imp 1890 1925
imp 1926 89
imp 1927 89
imp 248 1928
imp 1929 89
imp 1930 89
imp 232 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
* 127 288
* 290 112
+ 1946 1947
= 17 1948
* 112 288
+ 127 1950
= 1 1951
imp 1952 89
imp 1949 1953
imp 1954 89
imp 1945 1955
imp 1881 1956
s 1508
= 250 1958
imp 1959 89
all 1960
imp 1961 89
v n18
* 17 1963
* 1784 5
+ 1964 1965
s 1966
+ 1967 1
= 1968 297
imp 1969 89
all 1970
imp 1971 89
+ 302 1966
= 262 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1972 1978
imp 1979 89
* 5 1963
+ 17 1981
s 1982
+ 1983 1
= 1984 316
imp 1985 89
all 1986
imp 1987 89
+ 321 1982
= 278 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1988 1994
imp 1995 89
imp 1996 89
imp 1980 1997
imp 1998 89
imp 287 1999
imp 271 2000
imp 1962 2001
all 2002
all 2003
all 2004
s 1133
s 2006
* 2007 112
s 2008
= 1552 2009
imp 2010 89
all 2011
imp 2012 89
* 1 2009
+ 2014 884
= 127 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2013 2020
imp 2021 89
* 2007 5
s 2023
= 1569 2024
imp 2025 89
all 2026
imp 2027 89
* 1 2024
+ 2029 288
= 17 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2028 2035
imp 2036 89
imp 2037 89
imp 2022 2038
imp 2039 89
imp 2040 89
imp 2005 2041
imp 2042 89
imp 2043 89
imp 248 2044
imp 2045 89
imp 2046 89
imp 232 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
s 1958
= 250 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 2001
all 2067
all 2068
all 2069
s 2007
* 2071 112
s 2072
= 934 2073
imp 2074 89
all 2075
imp 2076 89
* 1 2073
+ 2078 255
= 127 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 2077 2084
imp 2085 89
* 2071 5
s 2087
= 951 2088
imp 2089 89
all 2090
imp 2091 89
* 1 2088
+ 2093 278
= 17 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2092 2099
imp 2100 89
imp 2101 89
imp 2086 2102
imp 2103 89
imp 2104 89
imp 2070 2105
imp 2106 89
imp 2107 89
imp 248 2108
imp 2109 89
imp 2110 89
imp 232 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
* 278 884
* 288 127
+ 2126 2127
= 5 2128
* 127 884
+ 278 2130
= 1 2131
imp 2132 89
imp 2129 2133
imp 2134 89
imp 2125 2135
imp 2061 2136
all 2137
s 1784
= 250 2139
imp 2140 89
all 2141
imp 2142 89
v n19
* 17 2144
* 1963 5
+ 2145 2146
s 2147
+ 2148 1
= 2149 297
imp 2150 89
all 2151
imp 2152 89
+ 302 2147
= 262 2154
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 2153 2159
imp 2160 89
* 5 2144
+ 17 2162
s 2163
+ 2164 1
= 2165 316
imp 2166 89
all 2167
imp 2168 89
+ 321 2163
= 278 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 2169 2175
imp 2176 89
imp 2177 89
imp 2161 2178
imp 2179 89
imp 287 2180
imp 271 2181
imp 2143 2182
all 2183
all 2184
all 2185
+ 1553 1
* 1673 112
s 2188
= 2187 2189
imp 2190 89
all 2191
imp 2192 89
* 1 2189
+ 2194 891
= 127 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2193 2200
imp 2201 89
* 1673 5
s 2203
= 1367 2204
imp 2205 89
all 2206
imp 2207 89
* 1 2204
+ 2209 262
= 17 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2208 2215
imp 2216 89
imp 2217 89
imp 2202 2218
imp 2219 89
imp 2220 89
imp 2186 2221
imp 2222 89
imp 2223 89
imp 248 2224
imp 2225 89
imp 2226 89
imp 232 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
s 2139
= 250 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 2182
all 2247
all 2248
all 2249
s 1673
* 2251 112
s 2252
= 934 2253
imp 2254 89
all 2255
imp 2256 89
* 1 2253
+ 2258 255
= 127 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2257 2264
imp 2265 89
* 2251 5
s 2267
= 951 2268
imp 2269 89
all 2270
imp 2271 89
* 1 2268
+ 2273 278
= 17 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2272 2279
imp 2280 89
imp 2281 89
imp 2266 2282
imp 2283 89
imp 2284 89
imp 2250 2285
imp 2286 89
imp 2287 89
imp 248 2288
imp 2289 89
imp 2290 89
imp 232 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
* 255 891
* 884 17
+ 2306 2307
= 5 2308
+ 255 1255
= 1 2310
imp 2311 89
imp 2309 2312
imp 2313 89
imp 2305 2314
imp 2241 2315
all 2316
all 2317
s 1963
= 250 2319
imp 2320 89
all 2321
imp 2322 89
v n20
* 17 2324
* 2144 5
+ 2325 2326
s 2327
+ 2328 1
= 2329 297
imp 2330 89
all 2331
imp 2332 89
+ 302 2327
= 262 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
* 5 2324
+ 17 2342
s 2343
+ 2344 1
= 2345 316
imp 2346 89
all 2347
imp 2348 89
+ 321 2343
= 278 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 2349 2355
imp 2356 89
imp 2357 89
imp 2341 2358
imp 2359 89
imp 287 2360
imp 271 2361
imp 2323 2362
all 2363
all 2364
all 2365
* 1882 112
s 2367
= 1354 2368
imp 2369 89
all 2370
imp 2371 89
* 1 2368
+ 2373 290
= 127 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2372 2379
imp 2380 89
* 1882 5
s 2382
= 1367 2383
imp 2384 89
all 2385
imp 2386 89
* 1 2383
+ 2388 262
= 17 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2387 2394
imp 2395 89
imp 2396 89
imp 2381 2397
imp 2398 89
imp 2399 89
imp 2366 2400
imp 2401 89
imp 2402 89
imp 248 2403
imp 2404 89
imp 2405 89
imp 232 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
s 2319
= 250 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 2362
all 2426
all 2427
all 2428
s 1882
* 2430 112
s 2431
= 934 2432
imp 2433 89
all 2434
imp 2435 89
* 1 2432
+ 2437 255
= 127 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 2436 2443
imp 2444 89
* 2430 5
s 2446
= 951 2447
imp 2448 89
all 2449
imp 2450 89
* 1 2447
+ 2452 278
= 17 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2451 2458
imp 2459 89
imp 2460 89
imp 2445 2461
imp 2462 89
imp 2463 89
imp 2429 2464
imp 2465 89
imp 2466 89
imp 248 2467
imp 2468 89
imp 2469 89
imp 232 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
* 112 889
* 891 17
+ 2485 2486
= 5 2487
+ 112 890
= 1 2489
imp 2490 89
imp 2488 2491
imp 2492 89
imp 2484 2493
imp 2420 2494
all 2495
all 2496
all 2497
v n21
* 17 2499
* 2324 5
+ 2500 2501
s 2502
+ 2503 1
= 2504 297
imp 2505 89
all 2506
imp 2507 89
+ 302 2502
= 262 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2508 2514
imp 2515 89
* 5 2499
+ 17 2517
s 2518
+ 2519 1
= 2520 316
imp 2521 89
all 2522
imp 2523 89
+ 321 2518
= 278 2525
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
imp 2524 2530
imp 2531 89
imp 2532 89
imp 2516 2533
imp 2534 89
imp 287 2535
imp 271 2536
imp 1130 2537
all 2538
all 2539
all 2540
imp 2541 1383
imp 2542 89
imp 2543 89
imp 248 2544
imp 2545 89
imp 2546 89
imp 232 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 1422 2537
all 2562
all 2563
all 2564
imp 2565 1461
imp 2566 89
imp 2567 89
imp 248 2568
imp 2569 89
imp 2570 89
imp 232 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
* 112 1133
* 889 17
+ 2586 2587
= 5 2588
* 17 1133
+ 112 2590
= 1 2591
imp 2592 89
imp 2589 2593
imp 2594 89
imp 2585 2595
imp 2561 2596
all 2597
all 2598
all 2599
all 2600
v n22
* 17 2602
+ 2603 1134
s 2604
+ 2605 1
= 2606 297
imp 2607 89
all 2608
imp 2609 89
+ 302 2604
= 262 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2610 2616
imp 2617 89
* 5 2602
+ 17 2619
s 2620
+ 2621 1
= 2622 316
imp 2623 89
all 2624
imp 2625 89
+ 321 2620
= 278 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2626 2632
imp 2633 89
imp 2634 89
imp 2618 2635
imp 2636 89
imp 287 2637
imp 271 2638
imp 1130 2639
all 2640
all 2641
all 2642
imp 2643 1383
imp 2644 89
imp 2645 89
imp 248 2646
imp 2647 89
imp 2648 89
imp 232 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 1422 2639
all 2664
all 2665
all 2666
imp 2667 1461
imp 2668 89
imp 2669 89
imp 248 2670
imp 2671 89
imp 2672 89
imp 232 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
* 112 1131
+ 2688 1483
= 5 2689
+ 112 1132
= 1 2691
imp 2692 89
imp 2690 2693
imp 2694 89
imp 2687 2695
imp 2663 2696
all 2697
all 2698
all 2699
all 2700
all 2701
spec 1499 290 1760
spec 2702 262 2703
spec 2601 933 2704
spec 2498 112 2705
spec 2318 17 2706
spec 2138 5 2707
spec 1957 1 2708
mp 1672 2709 1760
mp 1736 2710 1760
mp 1773 1760 1760
intro 2712
intro 2713
mp 1778 2711 2714
intro 2715
dne 2716
refl 5
law 2718
subst 1772 5 1771 2717 2719
* 1 288
+ 2721 1947
+ 2722 255
* 1766 1
= 2723 2724
* 278 290
* 262 127
+ 2726 2727
= 1 127
= 112 2728
* 127 290
+ 278 2731
= 17 2732
imp 2733 89
imp 2730 2734
= 250 1510
imp 2736 89
all 2737
imp 2738 89
imp 2739 1822
all 2740
all 2741
all 2742
* 1418 112
s 2744
= 2187 2745
imp 2746 89
all 2747
imp 2748 89
* 1 2745
+ 2750 891
= 127 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 2749 2756
imp 2757 89
* 1418 5
s 2759
= 1552 2760
imp 2761 89
all 2762
imp 2763 89
* 1 2760
+ 2765 884
= 17 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2764 2771
imp 2772 89
imp 2773 89
imp 2758 2774
imp 2775 89
imp 2776 89
imp 2743 2777
imp 2778 89
imp 2779 89
imp 248 2780
imp 2781 89
imp 2782 89
imp 232 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
= 951 1844
imp 2798 89
all 2799
imp 2800 89
+ 1849 278
= 17 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 2801 2807
imp 2808 89
imp 2809 89
imp 1842 2810
imp 2811 89
imp 2812 89
imp 1826 2813
imp 2814 89
imp 2815 89
imp 248 2816
imp 2817 89
imp 2818 89
imp 232 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
= 127 1002
= 1 1022
imp 2835 89
imp 2834 2836
imp 2837 89
imp 2833 2838
imp 2797 2839
= 250 1508
imp 2841 89
all 2842
imp 2843 89
imp 2844 2001
all 2845
all 2846
all 2847
+ 1418 1
* 2006 112
s 2850
= 2849 2851
imp 2852 89
all 2853
imp 2854 89
* 1 2851
+ 2856 889
= 127 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 2855 2862
imp 2863 89
* 2006 5
s 2865
= 2187 2866
imp 2867 89
all 2868
imp 2869 89
* 1 2866
+ 2871 891
= 17 2872
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 2870 2877
imp 2878 89
imp 2879 89
imp 2864 2880
imp 2881 89
imp 2882 89
imp 2848 2883
imp 2884 89
imp 2885 89
imp 248 2886
imp 2887 89
imp 2888 89
imp 232 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
= 934 2009
imp 2904 89
all 2905
imp 2906 89
+ 2014 255
= 127 2908
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 2907 2913
imp 2914 89
= 951 2024
imp 2916 89
all 2917
imp 2918 89
+ 2029 278
= 17 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2919 2925
imp 2926 89
imp 2927 89
imp 2915 2928
imp 2929 89
imp 2930 89
imp 2005 2931
imp 2932 89
imp 2933 89
imp 248 2934
imp 2935 89
imp 2936 89
imp 232 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
* 262 884
* 288 255
+ 2952 2953
= 5 2954
* 255 884
+ 262 2956
= 1 2957
imp 2958 89
imp 2955 2959
imp 2960 89
imp 2951 2961
imp 2903 2962
all 2963
= 250 1784
imp 2965 89
all 2966
imp 2967 89
imp 2968 2182
all 2969
all 2970
all 2971
+ 2006 1
* 1609 112
s 2974
= 2973 2975
imp 2976 89
all 2977
imp 2978 89
* 1 2975
+ 2980 1133
= 127 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2979 2986
imp 2987 89
* 1609 5
s 2989
= 1367 2990
imp 2991 89
all 2992
imp 2993 89
* 1 2990
+ 2995 262
= 17 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 2994 3001
imp 3002 89
imp 3003 89
imp 2988 3004
imp 3005 89
imp 3006 89
imp 2972 3007
imp 3008 89
imp 3009 89
imp 248 3010
imp 3011 89
imp 3012 89
imp 232 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
= 934 2189
imp 3028 89
all 3029
imp 3030 89
+ 2194 255
= 127 3032
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 3031 3037
imp 3038 89
= 951 2204
imp 3040 89
all 3041
imp 3042 89
+ 2209 278
= 17 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3043 3049
imp 3050 89
imp 3051 89
imp 3039 3052
imp 3053 89
imp 3054 89
imp 2186 3055
imp 3056 89
imp 3057 89
imp 248 3058
imp 3059 89
imp 3060 89
imp 232 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
* 290 891
+ 3076 2307
= 5 3077
+ 290 1255
= 1 3079
imp 3080 89
imp 3078 3081
imp 3082 89
imp 3075 3083
imp 3027 3084
all 3085
all 3086
= 250 1963
imp 3088 89
all 3089
imp 3090 89
imp 3091 2362
all 3092
all 3093
all 3094
* 1779 112
s 3096
= 1354 3097
imp 3098 89
all 3099
imp 3100 89
* 1 3097
+ 3102 290
= 127 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3101 3108
imp 3109 89
* 1779 5
s 3111
= 1367 3112
imp 3113 89
all 3114
imp 3115 89
* 1 3112
+ 3117 262
= 17 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3116 3123
imp 3124 89
imp 3125 89
imp 3110 3126
imp 3127 89
imp 3128 89
imp 3095 3129
imp 3130 89
imp 3131 89
imp 248 3132
imp 3133 89
imp 3134 89
imp 232 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
= 934 2368
imp 3150 89
all 3151
imp 3152 89
+ 2373 255
= 127 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3153 3159
imp 3160 89
= 951 2383
imp 3162 89
all 3163
imp 3164 89
+ 2388 278
= 17 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3165 3171
imp 3172 89
imp 3173 89
imp 3161 3174
imp 3175 89
imp 3176 89
imp 2366 3177
imp 3178 89
imp 3179 89
imp 248 3180
imp 3181 89
imp 3182 89
imp 232 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 2493
imp 3149 3198
all 3199
all 3200
all 3201
spec 2601 255 2704
spec 3202 278 3203
spec 3087 127 3204
spec 2964 112 3205
spec 2840 17 3206
mp 1608 3207 1760
mp 1672 3208 1760
mp 2730 1760 1760
intro 3210
intro 3211
mp 2735 3209 3212
intro 3213
dne 3214
refl 112
law 3216
subst 2729 112 2728 3215 3217
* 1002 288
* 290 1
+ 3219 3220
+ 3221 255
* 1766 1002
= 3222 3223
= 1 112
mp 2733 1760 1760
intro 3226
intro 3227
mp 2735 3209 3228
intro 3229
dne 3230
refl 17
law 3232
subst 3225 17 2732 3231 3233
* 290 1022
+ 3219 3235
+ 3236 255
= 3237 1
* 278 1501
* 2727 290
+ 3239 3240
+ 3241 3240
* 262 278
+ 3243 278
+ 3242 3244
* 1738 2728
* 288 288
* 255 3247
* 1001 288
+ 3248 3249
+ 3250 3249
* 290 255
+ 3252 255
+ 3251 3253
= 3254 1
* 216 278
* 3256 1501
* 1738 262
* 3258 127
+ 3257 3259
* 216 255
* 3261 3247
* 1766 290
* 3263 278
+ 3262 3264
= 3265 1
* 262 290
* 127 3267
+ 3239 3239
+ 3268 3269
+ 3268 3270
= 1 3223
= 3223 1
+ 290 290
* 127 262
+ 3275 2726
* 3274 3276
+ 288 288
+ 2726 1000
* 3278 3279
= 3280 1
+ 3268 3239
+ 3282 3282
* 290 288
* 278 3284
+ 3285 3248
+ 3286 3286
= 3287 1
+ 3239 3282
+ 3268 3289
+ 3248 3286
+ 3285 3291
+ 3285 1
= 3292 3293
+ 3248 3293
+ 3248 1
+ 3285 3296
= 3295 3297
* 884 884
* 262 3299
+ 3300 8
+ 3300 1
+ 5 3302
= 3301 3303
all 3304
spec 34 3239 1760
spec 3305 3268 3306
spec 3298 3239 3307
refl 3290
law 3309
subst 3294 3289 3270 3308 3310
+ 3286 1
= 3312 3297
* 288 884
* 255 3314
+ 3315 5
+ 3316 1
+ 3315 8
= 3317 3318
all 3319
spec 23 3268 1760
spec 3320 3239 3321
spec 3313 3282 3322
subst 3288 3290 3271 3311 3323
* 290 3276
+ 3325 3325
* 288 3279
+ 3327 3327
= 3328 1
+ 3282 3325
+ 3286 3327
= 3331 3312
= 3327 1
* 290 3275
* 290 2726
+ 3334 3335
* 288 2726
* 288 1000
+ 3337 3338
= 3339 1
+ 3268 3335
+ 3285 3338
= 3342 3293
= 3338 1
* 2726 290
* 1000 1
* 288 1
* 255 3347
= 3346 3348
* 262 5
* 3350 1
* 262 59
= 3351 3352
all 3353
spec 86 278 1760
spec 3354 290 3355
spec 3349 290 3356
* 1001 290
* 2953 288
= 3359 2721
= 3347 2721
spec 66 290 1760
spec 3361 278 3362
refl 3358
law 3364
subst 3360 1001 2726 3363 3365
= 1 3359
* 2953 1
* 255 1
* 288 3369
= 3368 3370
* 1256 1
* 884 59
= 3372 3373
all 3374
spec 86 290 1760
spec 3375 278 3376
spec 3371 290 3377
subst 3367 3358 3335 3378 3365
subst 3344 3358 3345 3366 3379
subst 3344 3345 3239 3357 3380
refl 3341
law 3382
subst 3343 3335 3239 3381 3383
+ 1 3338
= 3339 3385
= 3337 1
* 290 262
* 127 3388
* 288 290
* 278 3390
= 3391 1231
spec 3361 262 3362
refl 3389
law 3394
subst 3392 3388 3267 3393 3395
* 2731 262
* 1021 1
* 278 3347
= 3398 3399
* 255 5
* 3401 1
* 255 59
= 3402 3403
all 3404
spec 86 127 1760
spec 3405 290 3406
spec 3400 262 3407
* 290 127
* 3409 262
* 288 278
* 3411 290
* 1 290
= 3412 3413
spec 3361 127 3362
refl 3410
law 3416
subst 3414 3409 2731 3415 3417
= 1 3412
* 3411 1
* 288 1231
= 3420 3421
spec 3375 127 3376
spec 3422 262 3423
subst 3419 3410 3334 3424 3417
subst 3387 3410 3397 3418 3425
subst 3387 3397 3389 3408 3426
subst 3387 3389 3268 3396 3427
refl 3336
law 3429
subst 3386 3334 3268 3428 3430
subst 3340 3341 3282 3384 3431
+ 2726 1
* 288 3433
+ 3337 3347
= 3434 3435
* 884 8
* 884 1
+ 1256 3438
= 3437 3439
all 3440
spec 74 290 1760
spec 3441 3275 3442
spec 3436 2726 3443
subst 3333 3336 3282 3432 3444
refl 3330
law 3446
subst 3332 3325 3282 3445 3447
+ 1 3327
= 3328 3449
refl 3326
law 3451
subst 3450 3325 3282 3445 3452
subst 3329 3330 3283 3448 3453
* 3278 1
+ 3347 3347
= 3455 3456
+ 884 5
* 3458 1
+ 3438 59
= 3459 3460
all 3461
spec 80 290 1760
spec 3462 290 3463
spec 3457 3276 3464
subst 3281 3326 3283 3454 3465
subst 3281 3283 3271 3324 3466
* 3274 2728
* 3278 1002
= 3469 3455
= 1002 1
+ 2726 3275
+ 1000 1
+ 1 1000
= 3473 3474
spec 15 2726 1760
spec 3475 3275 3476
= 1002 3473
= 3220 3413
spec 66 262 1760
spec 3479 127 3480
refl 2728
law 3482
subst 3478 2727 3275 3481 3483
subst 3471 3472 3276 3477 3484
refl 3468
law 3486
subst 3470 2728 3276 3485 3487
* 1 1002
= 3223 3489
= 1766 1
+ 51 51
* 3492 290
* 3492 288
= 3494 1
* 51 290
+ 3496 3496
* 51 288
+ 3498 3498
= 3499 1
+ 290 3496
+ 288 3498
+ 288 1
= 3502 3503
spec 56 290 1760
refl 3501
law 3506
subst 3504 3496 290 3505 3507
+ 1 3498
= 3499 3509
refl 3497
law 3511
subst 3510 3496 290 3505 3512
subst 3500 3501 3274 3508 3513
* 3492 1
+ 55 55
= 3515 3516
+ 51 5
* 3518 1
+ 55 59
= 3519 3520
all 3521
spec 80 51 1760
spec 3522 51 3523
spec 3517 290 3524
subst 3495 3497 3274 3514 3525
= 1766 2721
= 1 3492
= 3492 1
+ 51 0
s 3530
= 3531 193
add0 51
law 3533
refl 3531
law 3535
subst 3532 3530 51 3534 3536
addS 51 0
law 3538
subst 3529 3531 216 3537 3539
refl 3492
law 3541
subst 3528 3492 216 3540 3542
refl 1738
law 3544
subst 3527 216 3492 3543 3545
subst 3491 3493 3274 3526 3546
refl 3246
law 3548
subst 3490 1738 3274 3547 3549
subst 3273 3468 3277 3488 3550
subst 3273 3277 3271 3467 3551
subst 3272 3246 3271 3552 3549
+ 3268 3268
+ 3269 3554
+ 3248 3248
+ 3285 3285
+ 3556 3557
= 3558 1
+ 3268 3282
+ 3239 3560
+ 3285 3286
+ 3248 3562
= 3563 1
spec 3298 3282 3307
subst 3564 3290 3271 3311 3565
+ 3239 3554
+ 3239 3567
+ 3248 3557
+ 3248 3569
= 3570 3296
= 3569 1
+ 3239 3268
+ 3268 3573
+ 3248 3285
+ 3285 3575
= 3576 3293
+ 1 3248
= 3296 3578
spec 15 3239 1760
spec 3579 3268 3580
refl 3574
law 3582
subst 3577 3573 3282 3581 3583
spec 3298 3268 3307
subst 3572 3574 3560 3584 3585
refl 3568
law 3587
subst 3571 3567 3560 3586 3588
+ 3556 1
+ 3248 3296
= 3590 3591
+ 3300 5
+ 3593 1
= 3594 3301
all 3595
spec 23 3239 1760
spec 3596 3239 3597
spec 3592 3554 3598
subst 3559 3568 3561 3589 3599
subst 3559 3561 3271 3566 3600
+ 3269 3259
+ 3556 3264
= 3603 3590
= 3264 1
+ 3267 3267
* 3606 127
+ 3284 3284
* 3608 278
= 3609 1
* 3267 127
+ 3611 3611
* 3284 278
+ 3613 3613
= 3614 1
+ 3268 3611
+ 3285 3613
= 3617 3293
= 3613 1
* 262 2731
* 290 1021
= 3621 1
* 3275 290
* 2726 1
* 278 3220
= 3624 3625
spec 3405 262 3406
spec 3626 290 3627
= 3249 2721
refl 3240
law 3630
subst 3629 2727 3275 3481 3631
= 1 3249
* 1001 1
* 290 1231
= 3634 3635
* 288 5
* 3637 1
* 288 59
= 3638 3639
all 3640
spec 86 262 1760
spec 3641 127 3642
spec 3636 290 3643
subst 3633 3240 3620 3644 3631
subst 3622 3240 3623 3632 3645
subst 3622 3623 3268 3628 3646
* 262 3409
* 290 3411
= 3649 3220
refl 3648
law 3651
subst 3650 3409 2731 3415 3652
* 3284 1
* 290 3347
= 3654 3655
spec 3641 290 3642
spec 3656 127 3657
subst 3619 3648 3620 3653 3658
subst 3619 3620 3268 3647 3659
refl 3616
law 3661
subst 3618 3611 3268 3660 3662
+ 1 3613
= 3614 3664
refl 3612
law 3666
subst 3665 3611 3268 3660 3667
subst 3615 3616 3554 3663 3668
* 3608 1
+ 3654 3654
= 3670 3671
+ 3314 5
* 3673 1
* 3314 1
+ 3675 59
= 3674 3676
all 3677
spec 80 3267 1760
spec 3678 3267 3679
spec 3672 127 3680
subst 3610 3612 3554 3669 3681
* 1 278
= 3264 3683
= 3263 1
* 3274 262
* 3278 290
= 3687 1
+ 3388 3388
+ 3390 3390
= 3690 1
+ 3267 3388
+ 3284 3390
+ 3284 1
= 3693 3694
refl 3692
law 3696
subst 3695 3388 3267 3393 3697
+ 1 3390
= 3690 3699
refl 3689
law 3701
subst 3700 3388 3267 3393 3702
subst 3691 3692 3606 3698 3703
spec 3457 262 3464
subst 3688 3689 3606 3704 3705
= 3263 3413
refl 3258
law 3708
subst 3707 1738 3274 3547 3709
subst 3685 3686 3606 3706 3710
refl 3259
law 3712
subst 3684 3258 3606 3711 3713
subst 3605 3607 3554 3682 3714
refl 3602
law 3716
subst 3604 3259 3554 3715 3717
+ 1 3264
= 3265 3719
= 3262 1
+ 278 278
* 3722 1501
+ 255 255
* 3724 1
+ 3369 3369
= 3725 3726
+ 262 5
* 3728 1
* 262 1
+ 3730 59
= 3729 3731
all 3732
spec 80 278 1760
spec 3733 278 3734
spec 3727 1501 3735
* 1 3247
= 3262 3737
= 3261 1
* 3492 278
* 3492 255
= 3741 1
* 51 278
+ 3743 3743
* 51 255
+ 3745 3745
= 3746 1
+ 278 3743
+ 255 3745
+ 255 1
= 3749 3750
spec 56 278 1760
refl 3748
law 3753
subst 3751 3743 278 3752 3754
+ 1 3745
= 3746 3756
refl 3744
law 3758
subst 3757 3743 278 3752 3759
subst 3747 3748 3722 3755 3760
spec 3517 278 3524
subst 3742 3744 3722 3761 3762
= 3261 1234
refl 3256
law 3765
subst 3764 216 3492 3543 3766
subst 3739 3740 3722 3763 3767
refl 3257
law 3769
subst 3738 3256 3722 3768 3770
subst 3721 3723 3269 3736 3771
refl 3260
law 3773
subst 3720 3257 3269 3772 3774
subst 3266 3602 3555 3718 3775
subst 3266 3555 3271 3601 3776
subst 3266 3271 3246 3553 3777
+ 3369 3249
+ 3779 3249
+ 3780 3253
* 3261 1
+ 3782 3264
= 3781 3783
= 1 3247
refl 1501
law 3786
subst 3785 1501 1502 1760 3787
+ 290 51
* 255 3789
+ 3790 3249
+ 3791 3249
+ 3792 3253
= 3793 1
* 278 262
+ 3795 3795
+ 278 3796
+ 278 3797
+ 3268 3798
+ 3268 3799
* 3256 1502
+ 3801 3259
* 3261 3789
+ 3803 3264
= 1 3804
= 3804 1
+ 3798 3554
* 255 290
+ 3808 3808
+ 255 3809
+ 255 3810
+ 3811 3557
= 3812 1
+ 3268 3797
+ 3268 3814
+ 278 3815
+ 3285 3810
+ 3285 3817
+ 255 3818
= 3819 1
+ 278 3814
+ 3268 3821
+ 255 3817
+ 3285 3823
= 3824 3293
+ 255 3293
+ 3285 3750
= 3826 3827
+ 262 8
+ 262 1
+ 5 3830
= 3829 3831
all 3832
spec 34 278 1760
spec 3833 3268 3834
spec 3828 3797 3835
refl 3822
law 3837
subst 3825 3821 3799 3836 3838
spec 3828 3814 3835
subst 3820 3822 3800 3839 3840
+ 3797 3554
+ 278 3842
+ 3810 3557
+ 255 3844
= 3845 3750
= 3844 1
+ 3268 3796
+ 3268 3848
+ 278 3849
+ 3285 3809
+ 3285 3851
+ 255 3852
= 3853 1
+ 278 3848
+ 3268 3855
+ 255 3851
+ 3285 3857
= 3858 3293
spec 3828 3796 3835
refl 3856
law 3861
subst 3859 3855 3814 3860 3862
spec 3828 3848 3835
subst 3854 3856 3815 3863 3864
+ 3796 3554
+ 278 3866
+ 3809 3557
+ 255 3868
= 3869 3750
= 3868 1
+ 3268 3795
+ 3268 3872
+ 3795 3873
+ 3285 3808
+ 3285 3875
+ 3808 3876
= 3877 1
+ 3795 3872
+ 3268 3879
+ 3808 3875
+ 3285 3881
= 3882 3293
+ 3808 3293
+ 3808 1
+ 3285 3885
= 3884 3886
* 262 288
+ 3888 8
+ 3888 1
+ 5 3890
= 3889 3891
all 3892
spec 34 3795 1760
spec 3893 3268 3894
spec 3887 3795 3895
refl 3880
law 3897
subst 3883 3879 3848 3896 3898
spec 3887 3872 3895
subst 3878 3880 3849 3899 3900
+ 3795 3554
+ 3795 3902
+ 3808 3557
+ 3808 3904
= 3905 3885
= 3904 1
+ 3795 3268
+ 3268 3908
+ 3808 3285
+ 3285 3910
= 3911 3293
+ 1 3808
= 3885 3913
spec 15 3795 1760
spec 3914 3268 3915
refl 3909
law 3917
subst 3912 3908 3872 3916 3918
spec 3887 3268 3895
subst 3907 3909 3873 3919 3920
refl 3903
law 3922
subst 3906 3902 3873 3921 3923
+ 3809 1
+ 3808 3885
= 3925 3926
+ 3888 5
+ 3928 1
= 3929 3889
all 3930
spec 23 3795 1760
spec 3931 3795 3932
spec 3927 3554 3933
subst 3871 3903 3874 3924 3934
subst 3871 3874 3849 3901 3935
refl 3867
law 3937
subst 3870 3866 3849 3936 3938
+ 3810 1
+ 255 3925
= 3940 3941
+ 3728 1
= 3943 3829
all 3944
spec 23 278 1760
spec 3945 3796 3946
spec 3942 3554 3947
subst 3847 3867 3850 3939 3948
subst 3847 3850 3815 3865 3949
refl 3843
law 3951
subst 3846 3842 3815 3950 3952
+ 3811 1
+ 255 3940
= 3954 3955
spec 3945 3797 3946
spec 3956 3554 3957
subst 3813 3843 3816 3953 3958
subst 3813 3816 3800 3841 3959
+ 3798 3259
+ 3811 3264
= 3962 3954
refl 3961
law 3964
subst 3963 3259 3554 3715 3965
= 3804 3719
= 3803 1
+ 51 262
* 3722 3969
+ 51 290
* 3724 3971
= 3972 1
+ 278 3795
+ 3974 3974
+ 255 3808
+ 3976 3976
= 3977 1
+ 3795 3974
+ 278 3979
+ 3808 3976
+ 255 3981
= 3982 3750
+ 3808 3750
+ 255 3885
= 3984 3985
spec 3893 278 3894
spec 3986 3795 3987
refl 3980
law 3989
subst 3983 3979 3797 3988 3990
+ 3976 1
= 3992 3985
spec 3945 3795 3946
spec 3993 3974 3994
subst 3978 3980 3798 3991 3995
* 278 3969
+ 3997 3997
* 255 3971
+ 3999 3999
= 4000 1
+ 3974 3997
+ 3976 3999
= 4003 3992
= 3999 1
* 278 51
+ 4006 3795
* 255 51
+ 4008 3808
= 4009 3913
spec 53 278 1760
refl 4007
law 4012
subst 4010 4006 278 4011 4013
* 255 233
+ 4008 3369
= 4015 4016
* 262 8
+ 3350 3730
= 4018 4019
all 4020
spec 74 278 1760
spec 4021 51 4022
spec 4017 262 4023
subst 4005 4007 3974 4014 4024
refl 4002
law 4026
subst 4004 3997 3974 4025 4027
+ 1 3999
= 4000 4029
refl 3998
law 4031
subst 4030 3997 3974 4025 4032
subst 4001 4002 3975 4028 4033
spec 3727 3969 3735
subst 3973 3998 3975 4034 4035
subst 3973 3975 3798 3996 4036
* 3722 1502
* 3724 3789
= 4039 3725
+ 290 1
+ 1 290
= 4041 4042
spec 15 262 1760
spec 4043 51 4044
refl 4038
law 4046
subst 4040 1502 3969 4045 4047
* 1 3789
= 3803 4049
refl 3801
law 4051
subst 4050 3256 3722 3768 4052
subst 3968 4038 3970 4048 4053
subst 3968 3970 3798 4037 4054
refl 3802
law 4056
subst 3967 3801 3798 4055 4057
subst 3806 3961 3807 3966 4058
subst 3806 3807 3800 3960 4059
subst 3805 3802 3800 4060 4057
+ 3268 3974
+ 3268 4062
+ 4063 3974
+ 3285 3976
+ 3285 4065
+ 4066 3976
= 4067 1
+ 4062 3974
+ 3268 4069
+ 4065 3976
+ 3285 4071
= 4072 3293
= 4071 1
+ 3268 3975
+ 3285 3977
= 4076 3293
refl 4075
law 4078
subst 4077 3975 3798 3996 4079
+ 4065 1
+ 3285 3992
= 4081 4082
spec 3320 3974 3321
spec 4083 3974 4084
subst 4074 4075 3799 4080 4085
refl 4070
law 4087
subst 4073 4069 3799 4086 4088
+ 4066 1
+ 3285 4081
= 4090 4091
spec 3320 4062 3321
spec 4092 3974 4093
subst 4068 4070 3800 4089 4094
+ 4063 3244
+ 4066 3253
= 4097 4090
= 3253 1
+ 3795 278
spec 3914 278 3915
= 3253 1765
spec 3479 278 3480
refl 3244
law 4104
subst 4102 3243 3795 4103 4105
subst 4099 4100 3974 4101 4106
refl 4096
law 4108
subst 4098 3244 3974 4107 4109
+ 1 3253
= 3793 4111
* 278 1502
+ 4113 3240
+ 4114 3240
= 3792 1
+ 4062 3268
+ 4065 3285
= 4118 1
+ 3974 3268
+ 3268 4120
+ 3976 3285
+ 3285 4122
= 4123 3293
= 4122 1
+ 278 3872
spec 3828 3795 3835
+ 278 3908
+ 255 3910
= 4129 3750
refl 4128
law 4131
subst 4130 3908 3872 3916 4132
spec 3993 3268 3994
subst 4125 4128 4126 4133 4134
subst 4125 4126 4062 4127 4135
refl 4121
law 4137
subst 4124 4120 4062 4136 4138
spec 4083 3268 4084
subst 4119 4121 4063 4139 4140
+ 4062 3240
+ 4065 3249
= 4143 4081
= 3249 1
subst 4145 3623 3268 3628 3632
refl 4142
law 4147
subst 4144 3240 3268 4146 4148
+ 1 3249
= 3792 4150
= 3791 1
+ 3974 3240
+ 3976 3249
= 4154 3992
refl 4153
law 4156
subst 4155 3240 3268 4146 4157
= 3791 4150
= 3790 1
= 3790 3369
refl 4113
law 4162
subst 4161 1502 3969 4045 4163
subst 4160 3997 3974 4025 4164
refl 4114
law 4166
subst 4159 4113 3974 4165 4167
subst 4152 4153 4120 4158 4168
subst 4152 4120 4062 4136 4169
refl 4115
law 4171
subst 4151 4114 4062 4170 4172
subst 4116 4142 4117 4149 4173
subst 4116 4117 4063 4141 4174
+ 4115 3244
refl 4176
law 4177
subst 4112 4115 4063 4175 4178
subst 3794 4096 4064 4110 4179
subst 3794 4064 3800 4095 4180
subst 3794 3800 3802 4061 4181
subst 3784 1502 1501 3788 4182
subst 3255 3260 3246 3778 4183
+ 3795 3239
+ 278 4185
+ 3268 4186
+ 3268 4187
= 1 3254
+ 3560 3974
+ 3562 3976
= 4191 1
+ 3282 3974
+ 3268 4193
+ 3286 3976
+ 3285 4195
= 4196 3293
= 4195 1
+ 3239 3974
+ 3268 4199
+ 3248 3976
+ 3285 4201
= 4202 3293
= 4201 1
+ 3239 3795
+ 278 4205
+ 3248 3808
+ 255 4207
= 4208 3750
spec 3579 3795 3580
refl 4206
law 4211
subst 4209 4205 4185 4210 4212
+ 3248 3750
+ 255 3296
= 4214 4215
spec 3305 278 3306
spec 4216 3795 4217
subst 4204 4206 4186 4213 4218
refl 4200
law 4220
subst 4203 4199 4186 4219 4221
spec 3313 3974 3322
subst 4198 4200 4187 4222 4223
refl 4194
law 4225
subst 4197 4193 4187 4224 4226
+ 3562 1
+ 3285 3312
= 4228 4229
spec 3320 3282 3321
spec 4230 3974 4231
subst 4192 4194 4188 4227 4232
+ 3560 3244
+ 3562 3253
= 4235 4228
refl 4234
law 4237
subst 4236 3244 3974 4107 4238
= 3254 4111
= 3251 1
+ 3282 3268
+ 3286 3285
= 4243 1
spec 3313 3268 3322
subst 4244 3574 3560 3584 4245
+ 3282 3240
+ 3286 3249
= 4248 3312
refl 4247
law 4250
subst 4249 3240 3268 4146 4251
= 3251 4150
= 3250 1
= 3250 3296
refl 3241
law 4256
subst 4255 3240 3268 4146 4257
subst 4254 3573 3282 3581 4258
refl 3242
law 4260
subst 4253 3241 3282 4259 4261
subst 4241 4247 4242 4252 4262
subst 4241 4242 3560 4246 4263
refl 3245
law 4265
subst 4240 3242 3560 4264 4266
subst 3255 4234 4190 4239 4267
subst 3255 4190 4188 4233 4268
subst 4189 3245 4188 4269 4266
+ 3268 4185
+ 3268 4271
+ 4272 278
+ 3808 3248
+ 3285 4274
+ 3285 4275
+ 4276 255
= 4277 1
+ 4271 278
+ 3268 4279
+ 4275 255
+ 3285 4281
= 4282 3293
= 4281 1
+ 4185 278
+ 3268 4285
+ 4274 255
+ 3285 4287
= 4288 3293
= 4287 1
+ 278 3239
+ 3795 4291
spec 3986 3239 3987
+ 3239 278
+ 3795 4294
+ 3248 255
+ 3808 4296
= 4297 3885
spec 3579 278 3580
refl 4295
law 4300
subst 4298 4294 4291 4299 4301
+ 4274 1
+ 3808 3296
= 4303 4304
spec 3931 3239 3932
spec 4305 278 4306
subst 4290 4295 4292 4302 4307
subst 4290 4292 4186 4293 4308
refl 4286
law 4310
subst 4289 4285 4186 4309 4311
+ 4275 1
+ 3285 4303
= 4313 4314
spec 3320 4185 3321
spec 4315 278 4316
subst 4284 4286 4187 4312 4317
refl 4280
law 4319
subst 4283 4279 4187 4318 4320
+ 4276 1
+ 3285 4313
= 4322 4323
spec 3320 4271 3321
spec 4324 278 4325
subst 4278 4280 4188 4321 4326
= 3237 1765
* 2728 290
* 262 2732
+ 4329 4330
= 3236 1
+ 3282 3872
+ 3286 3875
= 4334 1
+ 3239 3872
+ 3268 4336
+ 3248 3875
+ 3285 4338
= 4339 3293
= 4338 1
+ 3268 4205
+ 3285 4207
= 4343 3293
refl 4342
law 4345
subst 4344 4205 4185 4210 4346
spec 3298 3795 3307
subst 4341 4342 4271 4347 4348
refl 4337
law 4350
subst 4340 4336 4271 4349 4351
spec 3313 3872 3322
subst 4335 4337 4272 4352 4353
+ 3282 4330
+ 3286 3235
= 4356 3312
= 3235 1
+ 2731 278
* 262 4359
+ 1021 255
* 290 4361
= 4362 1
+ 3620 3243
+ 3621 3252
= 4365 1
+ 3268 3243
+ 3285 3252
= 4368 3293
refl 4367
law 4370
subst 4369 3243 3795 4103 4371
+ 1 3252
= 4365 4373
refl 4364
law 4375
subst 4374 3620 3268 3647 4376
subst 4366 4367 3872 4372 4377
+ 1021 1
* 290 4379
+ 3621 3220
= 4380 4381
* 288 8
+ 3637 3347
= 4383 4384
all 4385
spec 74 262 1760
spec 4386 2731 4387
spec 4382 278 4388
subst 4363 4364 3872 4378 4389
= 3235 3220
= 3750 1765
spec 15 278 1760
spec 4392 2731 4393
refl 4330
law 4395
subst 4391 2732 4359 4394 4396
subst 4358 4360 3872 4390 4397
refl 4355
law 4399
subst 4357 4330 3872 4398 4400
+ 1 3235
= 3236 4402
= 3219 1
* 3276 290
* 3279 288
= 4406 1
+ 3623 3345
* 2726 288
* 1000 288
+ 4409 4410
= 4411 1
+ 3268 3345
+ 3285 4410
= 4414 3293
refl 4413
law 4416
subst 4415 3345 3239 3357 4417
+ 1 4410
= 4411 4419
refl 4408
law 4421
subst 4420 3623 3268 3628 4422
subst 4412 4413 3282 4418 4423
* 3279 1
+ 3624 3346
= 4425 4426
+ 1000 5
* 4428 1
+ 3346 59
= 4429 4430
all 4431
spec 80 3275 1760
spec 4432 2726 4433
spec 4427 290 4434
subst 4407 4408 3282 4424 4435
= 3219 2721
refl 4329
law 4438
subst 4437 2728 3276 3485 4439
subst 4404 4405 3282 4436 4440
refl 4331
law 4442
subst 4403 4329 3282 4441 4443
subst 4332 4355 4333 4401 4444
subst 4332 4333 4272 4354 4445
+ 4331 278
refl 4447
law 4448
subst 4328 4331 4272 4446 4449
subst 3238 4273 4188 4327 4450
subst 3238 4188 3245 4270 4451
subst 3238 3245 3246 4184 4452
subst 3224 2732 17 3234 4453
subst 2725 2728 112 3218 4454
subst 1768 1771 5 2720 4455
mp 1740 1760 4456
+ 1 278
* 1766 112
= 4458 4459
= 1 5
mp 1776 1760 1760
intro 4462
intro 4463
mp 1778 2711 4464
intro 4465
dne 4466
refl 1
law 4468
subst 4461 1 1775 4467 4469
+ 1 1950
+ 4471 278
= 4472 4459
+ 1002 2721
+ 4474 278
= 4475 2724
* 1022 288
+ 1002 4477
+ 4478 278
= 4479 1
* 3256 290
+ 4481 2727
* 127 1501
+ 4483 127
+ 4482 4484
* 1738 2732
* 3261 288
+ 4487 1001
* 278 3247
+ 4489 278
+ 4488 4490
= 4491 1
* 216 127
* 4493 1501
+ 4481 4494
* 3256 3247
+ 4487 4496
= 4497 1
+ 2726 2726
+ 4483 4499
+ 4483 4500
* 1766 1022
= 1 4502
= 4502 1
* 3274 4359
* 3278 4361
= 4506 1
+ 4483 2726
+ 4508 4508
+ 4489 1000
+ 4510 4510
= 4511 1
+ 2726 4508
+ 4483 4513
+ 1000 4510
+ 4489 4515
+ 4489 1
= 4516 4517
+ 1000 4517
+ 4489 3473
= 4519 4520
+ 2952 8
+ 2952 1
+ 5 4523
= 4522 4524
all 4525
spec 34 2726 1760
spec 4526 4483 4527
spec 4521 2726 4528
refl 4514
law 4530
subst 4518 4513 4500 4529 4531
+ 4510 1
= 4533 4520
* 255 3299
+ 4535 5
+ 4536 1
+ 4535 8
= 4537 4538
all 4539
spec 23 4483 1760
spec 4540 2726 4541
spec 4534 4508 4542
subst 4512 4514 4501 4532 4543
* 290 4359
+ 4545 4545
* 288 4361
+ 4547 4547
= 4548 1
+ 4508 4545
+ 4510 4547
= 4551 4533
= 4547 1
* 290 2731
+ 4554 1001
* 288 1021
+ 4556 2953
= 4557 1
+ 4483 1001
+ 4489 2953
= 4560 4517
refl 4559
law 4562
subst 4561 1001 2726 3363 4563
+ 1 2953
= 4557 4565
= 4556 1
* 2731 290
spec 3400 290 3407
* 3409 290
* 3411 288
= 4571 2721
refl 4570
law 4573
subst 4572 3409 2731 3415 4574
= 1 4571
spec 3422 290 3423
subst 4576 4570 4554 4577 4574
subst 4567 4570 4568 4575 4578
subst 4567 4568 4483 4569 4579
refl 4555
law 4581
subst 4566 4554 4483 4580 4582
subst 4558 4559 4508 4564 4583
* 288 4379
+ 4556 3347
= 4585 4586
spec 3441 2731 3442
spec 4587 278 4588
subst 4553 4555 4508 4584 4589
refl 4550
law 4591
subst 4552 4545 4508 4590 4592
+ 1 4547
= 4548 4594
refl 4546
law 4596
subst 4595 4545 4508 4590 4597
subst 4549 4550 4509 4593 4598
spec 3457 4359 3464
subst 4507 4546 4509 4599 4600
subst 4507 4509 4501 4544 4601
* 3274 2732
* 3278 1022
= 4604 3455
refl 4603
law 4606
subst 4605 2732 4359 4394 4607
* 1 1022
= 4502 4609
refl 4486
law 4611
subst 4610 1738 3274 3547 4612
subst 4504 4603 4505 4608 4613
subst 4504 4505 4501 4602 4614
subst 4503 4486 4501 4615 4612
+ 4483 4483
+ 4499 4617
+ 1000 1000
+ 4489 4489
+ 4619 4620
= 4621 1
+ 4483 4508
+ 2726 4623
+ 4489 4510
+ 1000 4625
= 4626 1
spec 4521 4508 4528
subst 4627 4514 4501 4532 4628
+ 2726 4617
+ 2726 4630
+ 1000 4620
+ 1000 4632
= 4633 3473
= 4632 1
+ 2726 4483
+ 4483 4636
+ 1000 4489
+ 4489 4638
= 4639 4517
spec 3475 4483 3476
refl 4637
law 4642
subst 4640 4636 4508 4641 4643
spec 4521 4483 4528
subst 4635 4637 4623 4644 4645
refl 4631
law 4647
subst 4634 4630 4623 4646 4648
+ 4619 1
+ 1000 3473
= 4650 4651
+ 2952 5
+ 4653 1
= 4654 4522
all 4655
spec 23 2726 1760
spec 4656 2726 4657
spec 4652 4617 4658
subst 4622 4631 4624 4649 4659
subst 4622 4624 4501 4629 4660
+ 4499 4494
+ 4619 4496
= 4663 4650
= 4496 1
+ 127 127
* 4666 1501
* 3722 1
+ 1231 1231
= 4668 4669
+ 255 5
* 4671 1
+ 3369 59
= 4672 4673
all 4674
spec 80 127 1760
spec 4675 127 4676
spec 4670 1501 4677
= 4496 3737
= 3256 1
* 3492 127
= 3740 1
* 51 127
+ 4683 4683
= 3744 1
+ 127 4683
+ 278 1
= 3748 4687
spec 56 127 1760
refl 4686
law 4690
subst 4688 4683 127 4689 4691
+ 1 3743
= 3744 4693
refl 4684
law 4695
subst 4694 4683 127 4689 4696
subst 4685 4686 4666 4692 4697
spec 3517 127 3524
subst 4682 4684 4666 4698 4699
= 3256 3683
refl 4493
law 4702
subst 4701 216 3492 3543 4703
subst 4680 4681 4666 4700 4704
refl 4494
law 4706
subst 4679 4493 4666 4705 4707
subst 4665 4667 4617 4678 4708
refl 4662
law 4710
subst 4664 4494 4617 4709 4711
+ 1 4496
= 4497 4713
= 4487 1
* 3722 290
spec 3727 290 3735
= 4487 2721
refl 4481
law 4719
subst 4718 3256 3722 3768 4720
subst 4715 4716 4499 4717 4721
refl 4495
law 4723
subst 4714 4481 4499 4722 4724
subst 4498 4662 4618 4712 4725
subst 4498 4618 4501 4661 4726
subst 4498 4501 4486 4616 4727
+ 1231 278
+ 4488 4729
* 3256 1
+ 4487 4731
= 4730 4732
* 278 3789
+ 4734 278
+ 4488 4735
= 4736 1
+ 3275 4499
+ 3275 4738
+ 127 4739
+ 127 4740
* 4493 1502
+ 4481 4742
* 3256 3789
+ 4487 4744
= 1 4745
= 4745 1
+ 3275 3275
+ 127 4748
+ 127 4749
+ 4499 4750
+ 278 4499
+ 278 4752
+ 4619 4753
= 4754 1
+ 3275 3276
+ 127 4756
+ 127 4757
+ 2726 4758
+ 2726 3279
+ 278 4760
+ 278 4761
+ 1000 4762
= 4763 1
+ 2726 4757
+ 127 4765
+ 1000 4761
+ 278 4767
= 4768 4687
= 4767 1
+ 2726 4756
+ 127 4771
+ 1000 4760
+ 278 4773
= 4774 4687
= 4773 1
+ 2726 3276
+ 3275 4777
+ 1000 3279
+ 2726 4779
= 4780 3433
+ 1000 3433
+ 2726 3473
= 4782 4783
spec 4526 3275 4527
spec 4784 2726 4785
refl 4778
law 4787
subst 4781 4777 4738 4786 4788
spec 4784 3276 4785
subst 4776 4778 4739 4789 4790
refl 4772
law 4792
subst 4775 4771 4739 4791 4793
+ 1000 4687
+ 278 3473
= 4795 4796
spec 4526 127 4527
spec 4797 4756 4798
subst 4770 4772 4740 4794 4799
refl 4766
law 4801
subst 4769 4765 4740 4800 4802
spec 4797 4757 4798
subst 4764 4766 4741 4803 4804
+ 2726 4750
+ 2726 4806
+ 1000 4753
+ 1000 4808
= 4809 3473
= 4808 1
+ 2726 4749
+ 127 4812
+ 1000 4752
+ 278 4814
= 4815 4687
= 4814 1
+ 2726 4748
+ 127 4818
+ 1000 4499
+ 278 4820
= 4821 4687
= 4820 1
+ 3275 3472
+ 1000 2726
+ 2726 4825
= 4826 3433
refl 4824
law 4828
subst 4827 3472 3276 3477 4829
spec 4784 3275 4785
subst 4823 4824 4756 4830 4831
refl 4819
law 4833
subst 4822 4818 4756 4832 4834
spec 4797 4748 4798
subst 4817 4819 4757 4835 4836
refl 4813
law 4838
subst 4816 4812 4757 4837 4839
spec 4797 4749 4798
subst 4811 4813 4758 4840 4841
refl 4807
law 4843
subst 4810 4806 4758 4842 4844
spec 4652 4750 4658
subst 4755 4807 4759 4845 4846
subst 4755 4759 4741 4805 4847
+ 4499 4742
+ 4619 4744
= 4850 4650
= 4744 1
* 4666 3969
* 3722 3971
= 4854 1
+ 127 3275
+ 4856 4856
+ 278 2726
+ 4858 4858
= 4859 1
+ 3275 4856
+ 127 4861
+ 2726 4858
+ 278 4863
= 4864 4687
+ 2726 4687
+ 278 3433
= 4866 4867
+ 1000 8
+ 5 3473
= 4869 4870
all 4871
spec 34 3275 1760
spec 4872 127 4873
spec 4868 3275 4874
refl 4862
law 4876
subst 4865 4861 4749 4875 4877
+ 4858 1
= 4879 4867
+ 4671 1
+ 255 8
= 4881 4882
all 4883
spec 23 127 1760
spec 4884 3275 4885
spec 4880 4856 4886
subst 4860 4862 4750 4878 4887
* 127 3969
+ 4889 4889
* 278 3971
+ 4891 4891
= 4892 1
+ 4856 4889
+ 4858 4891
= 4895 4879
= 4891 1
* 127 51
+ 4898 3275
+ 4006 2726
+ 1 2726
= 4900 4901
spec 53 127 1760
refl 4899
law 4904
subst 4902 4898 127 4903 4905
* 278 233
+ 4006 1231
= 4907 4908
* 255 8
+ 3401 3369
= 4910 4911
all 4912
spec 74 127 1760
spec 4913 51 4914
spec 4909 262 4915
subst 4897 4899 4856 4906 4916
refl 4894
law 4918
subst 4896 4889 4856 4917 4919
+ 1 4891
= 4892 4921
refl 4890
law 4923
subst 4922 4889 4856 4917 4924
subst 4893 4894 4857 4920 4925
spec 4670 3969 4677
subst 4855 4890 4857 4926 4927
subst 4855 4857 4750 4888 4928
* 4666 1502
* 3722 3789
= 4931 4668
refl 4930
law 4933
subst 4932 1502 3969 4045 4934
= 4744 4049
refl 4742
law 4937
subst 4936 4493 4666 4705 4938
subst 4852 4930 4853 4935 4939
subst 4852 4853 4750 4929 4940
refl 4849
law 4942
subst 4851 4742 4750 4941 4943
+ 1 4744
= 4745 4945
refl 4743
law 4947
subst 4946 4481 4499 4722 4948
subst 4747 4849 4751 4944 4949
subst 4747 4751 4741 4848 4950
subst 4746 4743 4741 4951 4948
+ 127 4856
+ 4738 4953
+ 2726 4619
+ 278 4858
+ 4955 4956
= 4957 1
+ 127 4738
+ 127 4959
+ 3275 4960
+ 278 4955
+ 278 4962
+ 2726 4963
= 4964 1
+ 3275 4959
+ 127 4966
+ 2726 4962
+ 278 4968
= 4969 4687
spec 4868 4738 4874
refl 4967
law 4972
subst 4970 4966 4740 4971 4973
spec 4868 4959 4874
subst 4965 4967 4741 4974 4975
+ 4499 4953
+ 3275 4977
+ 4619 4956
+ 2726 4979
= 4980 3433
= 4979 1
+ 127 3276
+ 127 4983
+ 2726 4984
+ 278 3279
+ 278 4986
+ 1000 4987
= 4988 1
+ 2726 4983
+ 127 4990
+ 1000 4986
+ 278 4992
= 4993 4687
= 4992 1
+ 127 4777
+ 278 4779
= 4997 4687
refl 4996
law 4999
subst 4998 4777 4738 4786 5000
spec 4797 3276 4798
subst 4995 4996 4959 5001 5002
refl 4991
law 5004
subst 4994 4990 4959 5003 5005
spec 4797 4983 4798
subst 4989 4991 4960 5006 5007
+ 2726 4953
+ 2726 5009
+ 1000 4956
+ 1000 5011
= 5012 3473
= 5011 1
+ 2726 4856
+ 127 5015
+ 1000 4858
+ 278 5017
= 5018 4687
= 5017 1
+ 127 3472
+ 278 4825
= 5022 4687
refl 5021
law 5024
subst 5023 3472 3276 3477 5025
spec 4797 3275 4798
subst 5020 5021 4983 5026 5027
refl 5016
law 5029
subst 5019 5015 4983 5028 5030
spec 4797 4856 4798
subst 5014 5016 4984 5031 5032
refl 5010
law 5034
subst 5013 5009 4984 5033 5035
spec 4652 4953 4658
subst 4982 5010 4985 5036 5037
subst 4982 4985 4960 5008 5038
refl 4978
law 5040
subst 4981 4977 4960 5039 5041
+ 4955 1
+ 2726 4650
= 5043 5044
+ 4428 1
= 5046 4869
all 5047
spec 23 3275 1760
spec 5048 4499 5049
spec 5045 4953 5050
subst 4958 4978 4961 5042 5051
subst 4958 4961 4741 4976 5052
* 127 1502
+ 5054 127
+ 4738 5055
+ 4955 4735
= 5057 5043
= 4735 1
+ 4856 127
+ 4858 278
= 5061 1
+ 3275 127
+ 127 5063
+ 2726 278
+ 278 5065
= 5066 4687
= 3433 4901
spec 15 3275 1760
spec 5068 127 5069
refl 5064
law 5071
subst 5067 5063 4856 5070 5072
spec 4880 127 4886
subst 5062 5064 4953 5073 5074
= 4735 4458
= 4734 1
= 4734 1231
refl 5054
law 5079
subst 5078 1502 3969 4045 5080
subst 5077 4889 4856 4917 5081
refl 5055
law 5083
subst 5076 5054 4856 5082 5084
subst 5059 5060 4953 5075 5085
refl 5056
law 5087
subst 5058 5055 4953 5086 5088
+ 1 4735
= 4736 5090
= 4488 1
+ 4499 3275
+ 4619 2726
= 5094 1
+ 2726 3472
+ 1000 4825
= 5097 3473
refl 5096
law 5099
subst 5098 3472 3276 3477 5100
spec 4652 3275 4658
subst 5095 5096 4777 5101 5102
subst 5095 4777 4738 4786 5103
+ 4499 2727
+ 4619 1001
= 5106 4650
refl 5105
law 5108
subst 5107 2727 3275 3481 5109
+ 1 1001
= 4488 5111
refl 4482
law 5113
subst 5112 4481 4499 4722 5114
subst 5092 5105 5093 5110 5115
subst 5092 5093 4738 5104 5116
+ 4482 5055
refl 5118
law 5119
subst 5091 4482 4738 5117 5120
subst 4737 5056 4954 5089 5121
subst 4737 4954 4741 5053 5122
subst 4737 4741 4743 4952 5123
subst 4733 1502 1501 3788 5124
subst 4492 4495 4486 4728 5125
+ 3275 4500
+ 127 5127
= 1 4491
+ 127 4483
+ 4738 5130
+ 278 4489
+ 4955 5132
= 5133 1
+ 127 4500
+ 3275 5135
spec 4868 4500 4874
+ 4499 5130
+ 3275 5138
+ 4619 5132
+ 2726 5140
= 5141 3433
= 5140 1
+ 127 4508
+ 2726 5144
+ 278 4510
+ 1000 5146
= 5147 1
+ 127 4513
+ 278 4515
= 5150 4687
refl 5149
law 5152
subst 5151 4513 4500 4529 5153
spec 4797 4508 4798
subst 5148 5149 5135 5154 5155
+ 2726 5130
+ 2726 5157
+ 1000 5132
+ 1000 5159
= 5160 3473
= 5159 1
+ 127 4636
+ 278 4638
= 5164 4687
refl 5163
law 5166
subst 5165 4636 4508 4641 5167
spec 4797 4483 4798
subst 5162 5163 5144 5168 5169
refl 5158
law 5171
subst 5161 5157 5144 5170 5172
spec 4652 5130 4658
subst 5143 5158 5145 5173 5174
subst 5143 5145 5135 5156 5175
refl 5139
law 5177
subst 5142 5138 5135 5176 5178
spec 5045 5130 5050
subst 5134 5139 5136 5179 5180
subst 5134 5136 5128 5137 5181
+ 4738 4484
+ 4955 4490
= 5184 5043
+ 1 4489
= 4517 5186
spec 15 4483 1760
spec 5187 127 5188
refl 5183
law 5190
subst 5185 4484 5130 5189 5191
+ 1 4490
= 4491 5193
refl 4485
law 5195
subst 5194 4482 4738 5117 5196
subst 4492 5183 5131 5192 5197
subst 4492 5131 5128 5182 5198
subst 5129 4485 5128 5199 5196
+ 5127 127
+ 4489 4619
+ 2726 5202
+ 5203 278
= 5204 1
+ 4500 127
+ 3275 5206
+ 5202 278
+ 2726 5208
= 5209 3433
= 5208 1
+ 127 4499
+ 4483 5212
+ 4489 4687
+ 278 4517
= 5214 5215
+ 4535 1
+ 5 5217
= 4538 5218
all 5219
spec 34 4483 1760
spec 5220 127 5221
spec 5216 4499 5222
+ 4499 127
+ 4483 5224
+ 4619 278
+ 4489 5226
= 5227 4517
= 5226 1
+ 127 2726
+ 2726 5230
spec 4797 2726 4798
+ 2726 127
+ 2726 5233
+ 1000 278
+ 1000 5235
= 5236 3473
spec 3475 127 3476
refl 5234
law 5239
subst 5237 5233 5230 5238 5240
spec 4652 127 4658
subst 5229 5234 5231 5241 5242
subst 5229 5231 5212 5232 5243
refl 5225
law 5245
subst 5228 5224 5212 5244 5246
+ 5202 1
+ 4489 4650
= 5248 5249
spec 4540 4499 4541
spec 5250 127 5251
subst 5211 5225 5213 5247 5252
subst 5211 5213 5135 5223 5253
refl 5207
law 5255
subst 5210 5206 5135 5254 5256
+ 5203 1
+ 2726 5248
= 5258 5259
spec 5048 4500 5049
spec 5260 127 5261
subst 5205 5207 5136 5257 5262
subst 5205 5136 5128 5137 5263
= 4479 4458
* 2732 290
+ 2728 5266
= 4478 1
+ 3276 4508
+ 3279 4510
= 5270 1
+ 3275 4513
+ 2726 4515
= 5273 3433
refl 5272
law 5275
subst 5274 4513 4500 4529 5276
+ 3279 1
= 5278 4783
spec 5048 2726 5049
spec 5279 4508 5280
subst 5271 5272 5127 5277 5281
+ 3276 5266
+ 3279 4477
= 5284 5278
= 4477 1
* 4359 290
* 4361 288
= 5288 1
+ 4568 2726
* 1021 288
+ 5291 1000
= 5292 3474
refl 5290
law 5294
subst 5293 4568 4483 4569 5295
* 4361 1
+ 3398 3369
= 5297 5298
+ 2956 5
* 5300 1
* 2956 1
+ 5302 59
= 5301 5303
all 5304
spec 80 2731 1760
spec 5305 278 5306
spec 5299 290 5307
subst 5289 5290 4508 5296 5308
= 4477 2721
refl 5266
law 5311
subst 5310 2732 4359 4394 5312
subst 5286 5287 4508 5309 5313
refl 5283
law 5315
subst 5285 5266 4508 5314 5316
+ 1 4477
= 4478 5318
refl 5267
law 5320
subst 5319 2728 3276 3485 5321
subst 5268 5283 5269 5317 5322
subst 5268 5269 5127 5282 5323
+ 5267 127
refl 5325
law 5326
subst 5265 5267 5127 5324 5327
subst 4480 5201 5128 5264 5328
subst 4480 5128 4485 5200 5329
subst 4480 4485 4486 5126 5330
subst 4476 2732 17 3234 5331
subst 4473 2728 112 3218 5332
subst 4460 1775 1 4470 5333
mp 1743 4457 5334
intro 5335
intro 5336
intro 5337
intro 5338
intro 5339
gen 5340
gen 5341
gen 5342
gen 5343
gen 5344
gen 5345
gen 5346
gen 5347
gen 5348
mp 1759 1764 5349
intro 5350
= 934 1555
imp 5352 89
all 5353
imp 5354 89
+ 1560 255
= 127 5356
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
imp 5355 5361
imp 5362 89
= 951 1571
imp 5364 89
all 5365
imp 5366 89
+ 1576 278
= 17 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
imp 5367 5373
imp 5374 89
imp 5375 89
imp 5363 5376
imp 5377 89
imp 5378 89
imp 1551 5379
imp 5380 89
imp 5381 89
imp 248 5382
imp 5383 89
imp 5384 89
imp 232 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
* 5 290
+ 5400 3730
= 112 5401
+ 5 3413
= 17 5403
imp 5404 89
imp 5402 5405
imp 5406 89
imp 5407 89
imp 5399 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
= 250 2006
imp 5416 89
all 5417
imp 5418 89
* 17 1510
* 1131 5
+ 5420 5421
s 5422
+ 5423 1
= 5424 297
imp 5425 89
all 5426
imp 5427 89
+ 302 5422
= 262 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5428 5434
imp 5435 89
* 5 1510
+ 17 5437
s 5438
+ 5439 1
= 5440 316
imp 5441 89
all 5442
imp 5443 89
+ 321 5438
= 278 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 5444 5450
imp 5451 89
imp 5452 89
imp 5436 5453
imp 5454 89
imp 287 5455
imp 271 5456
imp 5419 5457
all 5458
all 5459
all 5460
s 991
* 5462 112
s 5463
= 1367 5464
imp 5465 89
all 5466
imp 5467 89
* 1 5464
+ 5469 262
= 127 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
imp 5468 5475
imp 5476 89
* 5462 5
s 5478
= 951 5479
imp 5480 89
all 5481
imp 5482 89
* 1 5479
+ 5484 278
= 17 5485
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
imp 5483 5490
imp 5491 89
imp 5492 89
imp 5477 5493
imp 5494 89
imp 5495 89
imp 5461 5496
imp 5497 89
imp 5498 89
imp 248 5499
imp 5500 89
imp 5501 89
imp 232 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
= 934 2745
imp 5517 89
all 5518
imp 5519 89
+ 2750 255
= 127 5521
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
imp 5520 5526
imp 5527 89
= 951 2760
imp 5529 89
all 5530
imp 5531 89
+ 2765 278
= 17 5533
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
imp 5532 5538
imp 5539 89
imp 5540 89
imp 5528 5541
imp 5542 89
imp 5543 89
imp 2743 5544
imp 5545 89
imp 5546 89
imp 248 5547
imp 5548 89
imp 5549 89
imp 232 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
+ 311 3220
= 127 5565
+ 5 2721
= 17 5567
imp 5568 89
imp 5566 5569
imp 5570 89
imp 5571 89
imp 5564 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5516 5580
= 934 1620
imp 5582 89
all 5583
imp 5584 89
+ 1625 255
= 127 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 5585 5591
imp 5592 89
= 951 1635
imp 5594 89
all 5595
imp 5596 89
+ 1640 278
= 17 5598
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
imp 5597 5603
imp 5604 89
imp 5605 89
imp 5593 5606
imp 5607 89
imp 5608 89
imp 1617 5609
imp 5610 89
imp 5611 89
imp 248 5612
imp 5613 89
imp 5614 89
imp 232 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
= 934 2851
imp 5630 89
all 5631
imp 5632 89
+ 2856 255
= 127 5634
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
imp 5633 5639
imp 5640 89
= 951 2866
imp 5642 89
all 5643
imp 5644 89
+ 2871 278
= 17 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 5645 5651
imp 5652 89
imp 5653 89
imp 5641 5654
imp 5655 89
imp 5656 89
imp 2848 5657
imp 5658 89
imp 5659 89
imp 248 5660
imp 5661 89
imp 5662 89
imp 232 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
* 5 884
+ 5678 3347
= 112 5679
* 1 884
+ 5 5681
= 17 5682
imp 5683 89
imp 5680 5684
imp 5685 89
imp 5686 89
imp 5677 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5629 5695
all 5696
imp 995 1822
all 5698
all 5699
all 5700
imp 5701 1106
imp 5702 89
imp 5703 89
imp 248 5704
imp 5705 89
imp 5706 89
imp 232 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 1130 2182
all 5722
all 5723
all 5724
imp 5725 1209
imp 5726 89
imp 5727 89
imp 248 5728
imp 5729 89
imp 5730 89
imp 232 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
+ 1272 3438
= 112 5746
* 1 891
+ 5 5748
= 17 5749
imp 5750 89
imp 5747 5751
imp 5752 89
imp 5753 89
imp 5745 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5721 5762
all 5763
all 5764
+ 1964 892
s 5766
+ 5767 1
= 5768 297
imp 5769 89
all 5770
imp 5771 89
+ 302 5766
= 262 5773
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 5772 5778
imp 5779 89
imp 5780 1997
imp 5781 89
imp 287 5782
imp 271 5783
imp 995 5784
all 5785
all 5786
all 5787
imp 5788 1106
imp 5789 89
imp 5790 89
imp 248 5791
imp 5792 89
imp 5793 89
imp 232 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
+ 2325 1134
s 5809
+ 5810 1
= 5811 297
imp 5812 89
all 5813
imp 5814 89
+ 302 5809
= 262 5816
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 5815 5821
imp 5822 89
imp 5823 2358
imp 5824 89
imp 287 5825
imp 271 5826
imp 1130 5827
all 5828
all 5829
all 5830
imp 5831 1209
imp 5832 89
imp 5833 89
imp 248 5834
imp 5835 89
imp 5836 89
imp 232 5837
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
+ 908 1231
= 112 5852
* 1 889
+ 5 5854
= 17 5855
imp 5856 89
imp 5853 5857
imp 5858 89
imp 5859 89
imp 5851 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5808 5868
all 5869
all 5870
all 5871
spec 1253 255 1760
spec 5872 278 5873
spec 5765 127 5874
spec 5697 5 5875
spec 5581 1 5876
mp 1481 5877 1760
* 255 112
+ 3275 5879
= 17 5880
* 112 262
+ 127 5882
= 5 5883
imp 5884 89
imp 5881 5885
imp 5886 89
imp 2735 89
= 127 1
+ 2721 291
= 5890 1002
= 5 278
imp 2729 89
imp 5892 5893
= 1367 2745
imp 5895 89
all 5896
imp 5897 89
+ 2750 262
= 127 5899
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 5898 5904
imp 5905 89
= 934 2760
imp 5907 89
all 5908
imp 5909 89
+ 2765 255
= 17 5911
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
imp 5910 5916
imp 5917 89
imp 5918 89
imp 5906 5919
imp 5920 89
imp 5921 89
imp 2743 5922
imp 5923 89
imp 5924 89
imp 248 5925
imp 5926 89
imp 5927 89
imp 232 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 2758 5541
imp 5943 89
imp 5944 89
imp 2743 5945
imp 5946 89
imp 5947 89
imp 248 5948
imp 5949 89
imp 5950 89
imp 232 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
= 17 255
imp 5966 187
imp 5967 89
imp 5965 5968
imp 5942 5969
= 1354 2851
imp 5971 89
all 5972
imp 5973 89
+ 2856 290
= 127 5975
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
imp 5974 5980
imp 5981 89
= 1367 2866
imp 5983 89
all 5984
imp 5985 89
+ 2871 262
= 17 5987
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 5986 5992
imp 5993 89
imp 5994 89
imp 5982 5995
imp 5996 89
imp 5997 89
imp 2848 5998
imp 5999 89
imp 6000 89
imp 248 6001
imp 6002 89
imp 6003 89
imp 232 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 5677 1408
imp 6018 6019
all 6020
= 1569 2975
imp 6022 89
all 6023
imp 6024 89
+ 2980 288
= 127 6026
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 6025 6031
imp 6032 89
imp 6033 3004
imp 6034 89
imp 6035 89
imp 2972 6036
imp 6037 89
imp 6038 89
imp 248 6039
imp 6040 89
imp 6041 89
imp 232 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
= 934 2975
imp 6057 89
all 6058
imp 6059 89
+ 2980 255
= 127 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6060 6066
imp 6067 89
= 951 2990
imp 6069 89
all 6070
imp 6071 89
+ 2995 278
= 17 6073
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 6072 6078
imp 6079 89
imp 6080 89
imp 6068 6081
imp 6082 89
imp 6083 89
imp 2972 6084
imp 6085 89
imp 6086 89
imp 248 6087
imp 6088 89
imp 6089 89
imp 232 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
= 127 5
imp 6105 1406
imp 6106 89
imp 6104 6107
imp 6056 6108
all 6109
all 6110
= 934 3097
imp 6112 89
all 6113
imp 6114 89
+ 3102 255
= 127 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6115 6121
imp 6122 89
= 951 3112
imp 6124 89
all 6125
imp 6126 89
+ 3117 278
= 17 6128
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 6127 6133
imp 6134 89
imp 6135 89
imp 6123 6136
imp 6137 89
imp 6138 89
imp 3095 6139
imp 6140 89
imp 6141 89
imp 248 6142
imp 6143 89
imp 6144 89
imp 232 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 1408
imp 3149 6160
all 6161
all 6162
all 6163
imp 2541 1209
imp 6165 89
imp 6166 89
imp 248 6167
imp 6168 89
imp 6169 89
imp 232 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 1408
imp 2561 6185
all 6186
all 6187
all 6188
all 6189
imp 2643 1209
imp 6191 89
imp 6192 89
imp 248 6193
imp 6194 89
imp 6195 89
imp 232 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 1408
imp 2663 6211
all 6212
all 6213
all 6214
all 6215
all 6216
spec 1416 290 1760
spec 6217 262 6218
spec 6190 255 6219
spec 6164 5 6220
spec 6111 1 6221
spec 6021 278 6222
spec 5970 127 6223
mp 5399 6224 1760
mp 1608 6225 1760
mp 5892 1760 1760
intro 6227
intro 6228
mp 5894 6226 6229
intro 6230
dne 6231
subst 1772 5 278 6232 2719
+ 1000 3220
= 6234 1002
mp 2729 1760 1760
intro 6236
intro 6237
mp 5894 6226 6238
intro 6239
dne 6240
subst 4461 1 127 6241 4469
subst 6235 127 1 6242 3483
subst 5891 278 5 6233 6243
subst 5889 5401 2728 6244 1760
mp 2730 1760 6245
= 112 1
+ 1 311
= 6248 1022
+ 255 2721
= 6250 1022
refl 2732
law 6252
subst 6251 127 1 6242 6253
subst 6249 278 5 6233 6254
subst 6247 5403 2732 6255 1760
mp 2733 6246 6256
intro 6257
intro 6258
mp 5404 1760 1760
intro 6260
intro 6261
mp 5406 1760 6262
intro 6263
dne 6264
mp 5404 6259 6265
intro 6266
mp 5402 1760 1760
intro 6268
intro 6269
mp 5406 1760 6270
intro 6271
dne 6272
mp 5402 6267 6273
intro 6274
mp 5407 1760 1760
intro 6276
intro 6277
mp 5409 1760 6278
intro 6279
dne 6280
mp 5407 6275 6281
intro 6282
mp 5399 1760 1760
intro 6284
intro 6285
mp 5409 1760 6286
intro 6287
dne 6288
mp 5399 6283 6289
intro 6290
mp 5410 6291 1760
mp 5888 1760 6292
intro 6293
gen 6294
mp 5412 1760 6295
intro 6296
dne 6297
mp 5887 1760 6298
intro 6299
gen 6300
mp 5415 5878 6301
intro 6302
dne 6303
intro 6304
intro 6305
gen 6306
gen 6307
gen 6308
gen 6309
gen 6310
gen 6311
gen 6312
mp 1500 5351 6313
intro 6314
= 1354 1429
imp 6316 89
all 6317
imp 6318 89
+ 1434 290
= 127 6320
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 6319 6325
imp 6326 89
= 1367 1444
imp 6328 89
all 6329
imp 6330 89
+ 1449 262
= 17 6332
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 6331 6337
imp 6338 89
imp 6339 89
imp 6327 6340
imp 6341 89
imp 6342 89
imp 1426 6343
imp 6344 89
imp 6345 89
imp 248 6346
imp 6347 89
imp 6348 89
imp 232 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 1481 1408
imp 6363 6364
all 6365
all 6366
all 6367
all 6368
imp 1414 6369
all 6370
* 889 5
+ 2590 6372
s 6373
+ 6374 1
= 6375 297
imp 6376 89
all 6377
imp 6378 89
+ 302 6373
= 262 6380
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 6379 6385
imp 6386 89
* 5 1133
+ 17 6388
s 6389
+ 6390 1
= 6391 316
imp 6392 89
all 6393
imp 6394 89
+ 321 6389
= 278 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6395 6401
imp 6402 89
imp 6403 89
imp 6387 6404
imp 6405 89
imp 287 6406
imp 271 6407
imp 254 6408
all 6409
all 6410
all 6411
= 1354 219
imp 6413 89
all 6414
imp 6415 89
+ 224 290
= 127 6417
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 6416 6422
imp 6423 89
= 1367 235
imp 6425 89
all 6426
imp 6427 89
+ 240 262
= 17 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6428 6434
imp 6435 89
imp 6436 89
imp 6424 6437
imp 6438 89
imp 6439 89
imp 6412 6440
imp 6441 89
imp 6442 89
imp 248 6443
imp 6444 89
imp 6445 89
imp 232 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 6412 1324
imp 6461 89
imp 6462 89
imp 248 6463
imp 6464 89
imp 6465 89
imp 232 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 1408
imp 6460 6481
all 6482
all 6483
all 6484
all 6485
ind 1414
imp 254 1170
all 6488
all 6489
all 6490
= 1367 219
imp 6492 89
all 6493
imp 6494 89
+ 224 262
= 127 6496
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
imp 6495 6501
imp 6502 89
imp 6503 1321
imp 6504 89
imp 6505 89
imp 6491 6506
imp 6507 89
imp 6508 89
imp 248 6509
imp 6510 89
imp 6511 89
imp 232 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
= 17 51
imp 6527 192
imp 6528 89
imp 6526 6529
imp 254 5457
all 6531
all 6532
all 6533
imp 6534 1324
imp 6535 89
imp 6536 89
imp 248 6537
imp 6538 89
imp 6539 89
imp 232 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 1347
all 6555
+ 1509 1256
s 6557
+ 6558 1
= 6559 297
imp 6560 89
all 6561
imp 6562 89
+ 302 6557
= 262 6564
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 6563 6569
imp 6570 89
imp 6571 1543
imp 6572 89
imp 287 6573
imp 271 6574
imp 254 6575
all 6576
all 6577
all 6578
imp 6579 1324
imp 6580 89
imp 6581 89
imp 248 6582
imp 6583 89
imp 6584 89
imp 232 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 1347
all 6600
all 6601
spec 1351 278 1760
spec 6602 127 6603
spec 6556 5 6604
spec 6530 1 6605
mp 6480 6606 1760
mp 1345 1760 1760
intro 6608
intro 6609
mp 1346 6607 6610
intro 6611
dne 6612
subst 1772 5 51 6613 2719
= 112 51
= 17 0
imp 6616 89
imp 6615 6617
= 1569 219
imp 6619 89
all 6620
imp 6621 89
+ 224 288
= 127 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 6622 6628
imp 6629 89
imp 6630 1321
imp 6631 89
imp 6632 89
imp 6491 6633
imp 6634 89
imp 6635 89
imp 248 6636
imp 6637 89
imp 6638 89
imp 232 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
= 127 51
imp 6654 192
imp 6655 89
imp 6653 6656
spec 6556 112 6604
spec 6657 17 6658
mp 6460 6659 1760
mp 6615 1760 1760
intro 6661
intro 6662
mp 6618 6660 6663
intro 6664
dne 6665
subst 5889 51 5 6614 6666
mp 1404 1760 6667
mp 191 1760 1760
intro 6669
intro 6670
mp 1346 6607 6671
intro 6672
dne 6673
subst 4461 1 0 6674 4469
mp 6616 1760 1760
intro 6676
intro 6677
mp 6618 6660 6678
intro 6679
dne 6680
subst 6247 0 1 6675 6681
mp 1405 6668 6682
intro 6683
intro 6684
intro 6685
gen 6686
gen 6687
gen 6688
gen 6689
mp 6486 6487 6690
= 278 5401
= 127 5403
imp 6693 89
imp 6692 6694
imp 6695 89
imp 6696 89
imp 5399 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
= 1569 5464
imp 6705 89
all 6706
imp 6707 89
+ 5469 288
= 127 6709
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 6708 6714
imp 6715 89
imp 6716 5493
imp 6717 89
imp 6718 89
imp 5461 6719
imp 6720 89
imp 6721 89
imp 248 6722
imp 6723 89
imp 6724 89
imp 232 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
= 255 5565
imp 6740 5569
imp 6741 89
imp 6742 89
imp 5564 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6739 6751
spec 5697 112 5875
spec 6752 17 6753
mp 6363 6754 1760
= 127 17
imp 1404 89
imp 6756 6757
imp 6758 89
= 278 112
imp 6756 89
imp 6760 6761
imp 6762 89
= 278 5679
= 127 5682
imp 6765 89
imp 6764 6766
imp 6767 89
imp 6768 89
imp 5677 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
= 255 5746
imp 6777 5751
imp 6778 89
imp 6779 89
imp 6104 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 2833 6788
* 891 1
+ 908 6790
= 112 6791
imp 6792 5857
imp 6793 89
imp 6794 89
imp 6159 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 2951 6803
all 6804
imp 995 2182
all 6806
all 6807
all 6808
imp 6809 1106
imp 6810 89
imp 6811 89
imp 248 6812
imp 6813 89
imp 6814 89
imp 232 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
* 889 1
+ 6388 6830
= 112 6831
* 1 1133
+ 5 6833
= 17 6834
imp 6835 89
imp 6832 6836
imp 6837 89
imp 6838 89
imp 6184 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6829 6847
all 6848
all 6849
+ 2325 892
s 6851
+ 6852 1
= 6853 297
imp 6854 89
all 6855
imp 6856 89
+ 302 6851
= 262 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 6857 6863
imp 6864 89
imp 6865 2358
imp 6866 89
imp 287 6867
imp 271 6868
imp 995 6869
all 6870
all 6871
all 6872
imp 6873 1106
imp 6874 89
imp 6875 89
imp 248 6876
imp 6877 89
imp 6878 89
imp 232 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
+ 1150 1231
= 112 6894
* 1 1131
+ 5 6896
= 17 6897
imp 6898 89
imp 6895 6899
imp 6900 89
imp 6901 89
imp 6210 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6893 6910
all 6911
all 6912
all 6913
spec 1253 290 1760
spec 6914 262 6915
spec 6850 255 6916
spec 6805 112 6917
spec 6789 17 6918
mp 1672 6919 1760
= 255 127
imp 6760 89
imp 6921 6922
imp 6923 89
= 262 278
imp 6921 89
imp 6925 6926
imp 6927 89
= 290 1
* 112 884
* 288 17
+ 6930 6931
* 127 891
* 884 112
+ 6933 6934
= 6935 1
= 1 255
refl 278
law 6938
subst 6937 278 5679 1760 6939
+ 5748 6934
= 6941 1257
= 1354 2990
imp 6943 89
all 6944
imp 6945 89
+ 2995 290
= 17 6947
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 6946 6952
imp 6953 89
imp 6954 89
imp 6033 6955
imp 6956 89
imp 6957 89
imp 2972 6958
imp 6959 89
imp 6960 89
imp 248 6961
imp 6962 89
imp 6963 89
imp 232 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
= 1367 2975
imp 6979 89
all 6980
imp 6981 89
+ 2980 262
= 127 6983
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 6982 6988
imp 6989 89
imp 6990 6081
imp 6991 89
imp 6992 89
imp 2972 6993
imp 6994 89
imp 6995 89
imp 248 6996
imp 6997 89
imp 6998 89
imp 232 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 6247 89
imp 6756 7014
imp 7015 89
imp 7013 7016
imp 6978 7017
= 1552 3097
imp 7019 89
all 7020
imp 7021 89
+ 3102 884
= 127 7023
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 7022 7028
imp 7029 89
= 1569 3112
imp 7031 89
all 7032
imp 7033 89
+ 3117 288
= 17 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7034 7040
imp 7041 89
imp 7042 89
imp 7030 7043
imp 7044 89
imp 7045 89
imp 3095 7046
imp 7047 89
imp 7048 89
imp 248 7049
imp 7050 89
imp 7051 89
imp 232 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
= 278 5
imp 5889 89
imp 7067 7068
imp 7069 89
imp 6159 7070
imp 7066 7071
all 7072
= 250 2144
imp 7074 89
all 7075
imp 7076 89
imp 7077 2537
all 7078
all 7079
all 7080
* 1958 112
s 7082
= 2187 7083
imp 7084 89
all 7085
imp 7086 89
* 1 7083
+ 7088 891
= 127 7089
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 7087 7094
imp 7095 89
* 1958 5
s 7097
= 1367 7098
imp 7099 89
all 7100
imp 7101 89
* 1 7098
+ 7103 262
= 17 7104
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 7102 7109
imp 7110 89
imp 7111 89
imp 7096 7112
imp 7113 89
imp 7114 89
imp 7081 7115
imp 7116 89
imp 7117 89
imp 248 7118
imp 7119 89
imp 7120 89
imp 232 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
= 934 7083
imp 7136 89
all 7137
imp 7138 89
+ 7088 255
= 127 7140
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
imp 7139 7145
imp 7146 89
= 951 7098
imp 7148 89
all 7149
imp 7150 89
+ 7103 278
= 17 7152
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
imp 7151 7157
imp 7158 89
imp 7159 89
imp 7147 7160
imp 7161 89
imp 7162 89
imp 7081 7163
imp 7164 89
imp 7165 89
imp 248 7166
imp 7167 89
imp 7168 89
imp 232 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
= 255 5
imp 7184 1406
imp 7185 89
imp 7183 7186
imp 7135 7187
all 7188
all 7189
= 250 2324
imp 7191 89
all 7192
imp 7193 89
* 2499 5
+ 2603 7195
s 7196
+ 7197 1
= 7198 297
imp 7199 89
all 7200
imp 7201 89
+ 302 7196
= 262 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7202 7208
imp 7209 89
imp 7210 2635
imp 7211 89
imp 287 7212
imp 271 7213
imp 7194 7214
all 7215
all 7216
all 7217
* 2139 112
s 7219
= 1354 7220
imp 7221 89
all 7222
imp 7223 89
* 1 7220
+ 7225 290
= 127 7226
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
imp 7224 7231
imp 7232 89
* 2139 5
s 7234
= 1367 7235
imp 7236 89
all 7237
imp 7238 89
* 1 7235
+ 7240 262
= 17 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7239 7246
imp 7247 89
imp 7248 89
imp 7233 7249
imp 7250 89
imp 7251 89
imp 7218 7252
imp 7253 89
imp 7254 89
imp 248 7255
imp 7256 89
imp 7257 89
imp 232 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
= 934 7220
imp 7273 89
all 7274
imp 7275 89
+ 7225 255
= 127 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 7276 7282
imp 7283 89
= 951 7235
imp 7285 89
all 7286
imp 7287 89
+ 7240 278
= 17 7289
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 7288 7294
imp 7295 89
imp 7296 89
imp 7284 7297
imp 7298 89
imp 7299 89
imp 7218 7300
imp 7301 89
imp 7302 89
imp 248 7303
imp 7304 89
imp 7305 89
imp 232 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 1408
imp 7272 7321
all 7322
all 7323
all 7324
spec 7325 112 1760
spec 7190 17 7326
spec 7073 5 7327
spec 7018 1 7328
mp 6018 7329 1760
mp 5677 7330 1760
mp 1404 1760 1760
intro 7332
intro 7333
mp 1407 7331 7334
intro 7335
dne 7336
subst 2729 112 5 7337 3217
+ 1255 3438
= 7339 1257
mp 1405 1760 1760
intro 7341
intro 7342
mp 1407 7331 7343
intro 7344
dne 7345
subst 3225 17 1 7346 3233
refl 5679
law 7348
subst 7340 1 17 7347 7349
subst 6942 5 112 7338 7350
subst 6936 5679 278 6940 7351
subst 6929 6932 278 7352 1760
mp 6925 1760 7353
= 262 1
* 17 884
+ 112 7356
* 112 891
+ 127 7358
= 7359 1
= 1 278
refl 127
law 7362
subst 7361 127 5682 1760 7363
+ 1 7358
= 7365 1273
+ 17 5748
= 7367 1273
refl 5682
law 7369
subst 7368 1 17 7347 7370
subst 7366 5 112 7338 7371
subst 7360 5682 127 7364 7372
subst 7355 7357 127 7373 1760
mp 6921 7354 7374
intro 7375
intro 7376
mp 6765 1760 1760
intro 7378
intro 7379
mp 6767 1760 7380
intro 7381
dne 7382
mp 6765 7377 7383
intro 7384
mp 6764 1760 1760
intro 7386
intro 7387
mp 6767 1760 7388
intro 7389
dne 7390
mp 6764 7385 7391
intro 7392
mp 6768 1760 1760
intro 7394
intro 7395
mp 6770 1760 7396
intro 7397
dne 7398
mp 6768 7393 7399
intro 7400
mp 5677 1760 1760
intro 7402
intro 7403
mp 6770 1760 7404
intro 7405
dne 7406
mp 5677 7401 7407
intro 7408
mp 6771 7409 1760
mp 6928 1760 7410
intro 7411
gen 7412
mp 6773 1760 7413
intro 7414
dne 7415
mp 6924 1760 7416
intro 7417
gen 7418
mp 6776 6920 7419
intro 7420
dne 7421
intro 7422
mp 6693 1760 1760
intro 7424
intro 7425
mp 6695 1760 7426
intro 7427
dne 7428
mp 6693 7423 7429
intro 7430
mp 6692 1760 1760
intro 7432
intro 7433
mp 6695 1760 7434
intro 7435
dne 7436
mp 6692 7431 7437
intro 7438
mp 6696 1760 1760
intro 7440
intro 7441
mp 6698 1760 7442
intro 7443
dne 7444
mp 6696 7439 7445
intro 7446
mp 6698 1760 6286
intro 7448
dne 7449
mp 5399 7447 7450
intro 7451
mp 6699 7452 1760
mp 6763 1760 7453
intro 7454
gen 7455
mp 6701 1760 7456
intro 7457
dne 7458
mp 6759 1760 7459
intro 7460
gen 7461
mp 6704 6755 7462
intro 7463
dne 7464
intro 7465
intro 7466
gen 7467
gen 7468
gen 7469
gen 7470
intro 7471
gen 7472
mp 6371 6691 7473
gen 7474
gen 7475
mp 1417 6315 7476
intro 7477
= 5 0
imp 7479 89
imp 6527 7480
imp 7481 89
imp 6618 89
= 112 0
imp 7484 89
imp 6654 7485
imp 7486 89
= 278 51
= 127 0
imp 7489 89
imp 7488 7490
imp 7491 89
s 4683
= 1367 7493
imp 7494 89
all 7495
imp 7496 89
* 1 7493
+ 7498 262
= 278 7499
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 7497 7504
imp 7505 89
= 7 7493
imp 7507 89
all 7508
imp 7509 89
+ 7498 5
= 278 7511
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 7510 7516
imp 7517 89
= 255 1
imp 7518 7519
imp 7506 7520
s 3743
= 169 7522
imp 7523 89
all 7524
imp 7525 89
* 1 7522
+ 7527 17
= 255 7528
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 7526 7533
imp 7534 89
= 7 7522
imp 7536 89
all 7537
imp 7538 89
+ 7527 5
= 255 7540
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 7539 7545
imp 7546 89
imp 7547 104
imp 7535 7548
all 7549
= 7 257
imp 7551 89
all 7552
imp 7553 89
+ 263 5
= 262 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 7554 7560
imp 7561 89
imp 7562 104
imp 271 7563
all 7564
all 7565
= 290 605
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 604 7571
imp 7572 89
= 290 280
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 277 7578
imp 7579 89
imp 7580 104
imp 7573 7581
all 7582
all 7583
all 7584
spec 759 112 1760
spec 7585 17 7586
spec 7566 0 7587
spec 7550 278 7588
spec 7521 51 7589
mp 1308 7590 1760
mp 232 7591 1760
mp 7488 1760 7592
* 51 17
s 7594
= 934 7595
imp 7596 89
all 7597
imp 7598 89
* 1 7595
+ 7600 255
= 112 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
imp 7599 7606
imp 7607 89
= 7 7595
imp 7609 89
all 7610
imp 7611 89
+ 7600 5
= 112 7613
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
imp 7612 7618
imp 7619 89
= 278 1
imp 7620 7621
imp 7608 7622
= 169 219
imp 7624 89
all 7625
imp 7626 89
+ 224 17
= 127 7628
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 7627 7633
imp 7634 89
= 7 219
imp 7636 89
all 7637
imp 7638 89
+ 224 5
= 127 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
imp 7639 7645
imp 7646 89
imp 7647 104
imp 7635 7648
all 7649
= 255 605
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 604 7655
imp 7656 89
= 255 280
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 277 7662
imp 7663 89
imp 7664 104
imp 7657 7665
all 7666
all 7667
all 7668
spec 759 5 1760
spec 7669 1 7670
spec 757 0 7671
spec 7650 127 7672
spec 7623 0 7673
mp 1320 7674 1760
mp 248 7675 1760
mp 7489 7593 7676
intro 7677
intro 7678
mp 1320 1760 1760
intro 7680
intro 7681
mp 1322 1760 7682
intro 7683
dne 7684
mp 1320 7679 7685
intro 7686
mp 1308 1760 1760
intro 7688
intro 7689
mp 1322 1760 7690
intro 7691
dne 7692
mp 1308 7687 7693
intro 7694
mp 1323 1760 1760
intro 7696
intro 7697
mp 1325 1760 7698
intro 7699
dne 7700
mp 1323 7695 7701
intro 7702
mp 1296 1760 1760
intro 7704
intro 7705
mp 1325 1760 7706
intro 7707
dne 7708
mp 1296 7703 7709
intro 7710
mp 1326 1760 1760
intro 7712
intro 7713
mp 1328 1760 7714
intro 7715
dne 7716
mp 1326 7711 7717
intro 7718
mp 248 1760 1760
intro 7720
intro 7721
mp 1328 1760 7722
intro 7723
dne 7724
mp 248 7719 7725
intro 7726
mp 1329 1760 1760
intro 7728
intro 7729
mp 1331 1760 7730
intro 7731
dne 7732
mp 1329 7727 7733
intro 7734
mp 232 1760 1760
intro 7736
intro 7737
mp 1331 1760 7738
intro 7739
dne 7740
mp 232 7735 7741
intro 7742
mp 1332 7743 1760
mp 7492 1760 7744
intro 7745
gen 7746
mp 1334 1760 7747
intro 7748
dne 7749
mp 7487 1760 7750
intro 7751
gen 7752
mp 1337 1760 7753
intro 7754
dne 7755
mp 7483 1760 7756
intro 7757
gen 7758
mp 1340 1760 7759
intro 7760
dne 7761
mp 7482 1760 7762
intro 7763
gen 7764
mp 1343 1760 7765
intro 7766
dne 7767
intro 7768
gen 7769
gen 7770
gen 7771
gen 7772
mp 1352 7478 7773
intro 7774
= 250 1133
imp 7776 89
all 7777
imp 7778 89
imp 7779 5457
all 7780
all 7781
all 7782
* 991 112
s 7784
= 934 7785
imp 7786 89
all 7787
imp 7788 89
* 1 7785
+ 7790 255
= 127 7791
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
imp 7789 7796
imp 7797 89
* 991 5
s 7799
= 951 7800
imp 7801 89
all 7802
imp 7803 89
* 1 7800
+ 7805 278
= 17 7806
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 7804 7811
imp 7812 89
imp 7813 89
imp 7798 7814
imp 7815 89
imp 7816 89
imp 7783 7817
imp 7818 89
imp 7819 89
imp 248 7820
imp 7821 89
imp 7822 89
imp 232 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
* 5 262
+ 7838 3369
= 127 7839
* 1 262
+ 5 7841
= 112 7842
imp 7843 89
imp 7840 7844
imp 7845 89
imp 7846 89
imp 7837 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 6704 89
= 278 5567
imp 7857 89
imp 6740 7858
imp 7859 89
imp 7860 89
imp 5564 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
= 262 5679
= 255 5682
imp 7871 89
imp 7870 7872
imp 7873 89
imp 7874 89
imp 5677 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
* 1353 127
s 7884
= 7 7885
imp 7886 89
all 7887
imp 7888 89
* 1 7885
+ 7890 5
= 278 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7889 7896
imp 7897 89
imp 7898 89
all 7899
= 7 527
imp 7901 89
all 7902
imp 7903 89
* 1 527
+ 7905 5
= 255 7906
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 7904 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
= 262 465
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 454 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
all 7926
spec 482 112 1760
spec 7927 17 7928
spec 7916 255 7929
= 290 5746
= 262 5749
imp 7932 89
imp 7931 7933
imp 7934 89
imp 7935 89
imp 6104 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
= 7 1177
imp 7945 89
all 7946
imp 7947 89
+ 1182 5
= 127 7949
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
imp 7948 7954
imp 7955 89
imp 7956 89
all 7957
imp 873 89
all 7959
imp 7960 89
= 255 465
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
imp 454 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
all 7971
spec 482 17 1760
spec 7972 5 7973
spec 7961 262 7974
= 288 6791
= 290 5855
imp 7977 89
imp 7976 7978
imp 7979 89
imp 7980 89
imp 6159 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
= 290 7339
= 262 7367
imp 7991 89
imp 7990 7992
imp 7993 89
imp 7994 89
imp 7013 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
spec 7987 5 1760
spec 7998 1 1760
= 288 225
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 223 8007
imp 8008 89
= 889 264
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 261 8014
imp 8015 89
= 889 1794
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 1793 8021
imp 8022 89
imp 8023 1818
imp 8024 89
imp 287 8025
imp 8016 8026
imp 2739 8027
all 8028
all 8029
all 8030
= 951 2745
imp 8032 89
all 8033
imp 8034 89
+ 2750 278
= 288 8036
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
imp 8035 8041
imp 8042 89
= 703 2760
imp 8044 89
all 8045
imp 8046 89
+ 2765 127
= 17 8048
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
imp 8047 8053
imp 8054 89
imp 8055 89
imp 8043 8056
imp 8057 89
imp 8058 89
imp 8031 8059
imp 8060 89
imp 8061 89
imp 248 8062
imp 8063 89
imp 8064 89
imp 8009 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
spec 5675 278 1760
* 51 262
s 8078
= 217 8079
imp 8080 89
all 8081
imp 8082 89
* 1 8079
+ 8084 51
= 290 8085
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
imp 8083 8090
imp 8091 89
* 249 884
s 8093
= 169 8094
imp 8095 89
all 8096
imp 8097 89
* 1 8094
+ 8099 17
= 891 8100
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
imp 8098 8105
imp 8106 89
* 295 884
s 8108
= 1514 8109
imp 8110 89
all 8111
imp 8112 89
* 1 8109
+ 8114 1512
= 891 8115
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
imp 8113 8120
imp 8121 89
imp 8122 1543
imp 8123 89
imp 287 8124
imp 8107 8125
imp 1507 8126
all 8127
all 8128
all 8129
* 1553 262
s 8131
= 703 8132
imp 8133 89
all 8134
imp 8135 89
* 1 8132
+ 8137 127
= 290 8138
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 8136 8143
imp 8144 89
= 250 1571
imp 8146 89
all 8147
imp 8148 89
+ 1576 112
= 17 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8149 8155
imp 8156 89
imp 8157 89
imp 8145 8158
imp 8159 89
imp 8160 89
imp 8130 8161
imp 8162 89
imp 8163 89
imp 248 8164
imp 8165 89
imp 8166 89
imp 8092 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
spec 8074 127 1760
s 3745
= 217 8177
imp 8178 89
all 8179
imp 8180 89
* 1 8177
+ 8182 51
= 262 8183
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 8181 8188
imp 8189 89
= 278 241
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 239 8195
imp 8196 89
* 249 288
s 8198
= 169 8199
imp 8200 89
all 8201
imp 8202 89
* 1 8199
+ 8204 17
= 884 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8203 8210
imp 8211 89
* 295 288
s 8213
= 5424 8214
imp 8215 89
all 8216
imp 8217 89
* 1 8214
+ 8219 5422
= 884 8220
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
imp 8218 8225
imp 8226 89
= 290 5445
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
imp 5444 8232
imp 8233 89
imp 8234 89
imp 8227 8235
imp 8236 89
imp 7580 8237
imp 8212 8238
imp 7779 8239
all 8240
all 8241
all 8242
* 991 255
s 8244
= 250 8245
imp 8246 89
all 8247
imp 8248 89
* 1 8245
+ 8250 112
= 262 8251
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
imp 8249 8256
imp 8257 89
= 169 7800
imp 8259 89
all 8260
imp 8261 89
+ 7805 17
= 278 8263
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
imp 8262 8268
imp 8269 89
imp 8270 89
imp 8258 8271
imp 8272 89
imp 8273 89
imp 8243 8274
imp 8275 89
imp 8276 89
imp 8197 8277
imp 8278 89
imp 8279 89
imp 8190 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
spec 8173 112 1760
= 217 7522
imp 8287 89
all 8288
imp 8289 89
+ 7527 51
= 255 8291
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
imp 8290 8296
imp 8297 89
= 233 219
imp 8299 89
all 8300
imp 8301 89
+ 224 0
= 127 8303
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 8302 8308
imp 8309 89
* 249 290
s 8311
= 169 8312
imp 8313 89
all 8314
imp 8315 89
* 1 8312
+ 8317 17
= 288 8318
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 8316 8323
imp 8324 89
* 295 290
s 8326
= 1137 8327
imp 8328 89
all 8329
imp 8330 89
* 1 8327
+ 8332 1135
= 288 8333
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 8331 8338
imp 8339 89
= 1153 297
imp 8341 89
all 8342
imp 8343 89
+ 302 1151
= 262 8345
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
imp 8344 8350
imp 8351 89
imp 8352 89
imp 8340 8353
imp 8354 89
imp 7562 8355
imp 8325 8356
imp 1130 8357
all 8358
all 8359
all 8360
* 1175 278
s 8362
= 169 8363
imp 8364 89
all 8365
imp 8366 89
* 1 8363
+ 8368 17
= 255 8369
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 8367 8374
imp 8375 89
imp 8376 7957
imp 8377 89
imp 8378 89
imp 8361 8379
imp 8380 89
imp 8381 89
imp 8310 8382
imp 8383 89
imp 8384 89
imp 8298 8385
imp 8386 89
spec 8283 17 1760
mp 8298 1760 1760
mp 8310 1760 1760
= 703 2006
imp 8391 89
all 8392
imp 8393 89
* 702 288
s 8395
= 250 8396
imp 8397 89
all 8398
imp 8399 89
* 1 8396
+ 8401 112
= 884 8402
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 8400 8407
imp 8408 89
* 702 262
s 8410
= 7 8411
imp 8412 89
all 8413
imp 8414 89
* 1 8411
+ 8416 5
= 290 8417
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
imp 8415 8422
imp 8423 89
* 112 1510
+ 8425 5421
s 8426
+ 8427 1
s 702
* 8429 288
s 8430
= 8428 8431
imp 8432 89
all 8433
imp 8434 89
* 1 8431
+ 8436 8426
= 884 8437
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 8435 8442
imp 8443 89
+ 112 5437
s 8445
+ 8446 1
* 8429 262
s 8448
= 8447 8449
imp 8450 89
all 8451
imp 8452 89
* 1 8449
+ 8454 8445
= 290 8455
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
imp 8453 8460
imp 8461 89
imp 8462 89
imp 8444 8463
imp 8464 89
imp 8424 8465
imp 8409 8466
imp 8394 8467
= 951 1609
imp 8469 89
all 8470
imp 8471 89
* 704 884
s 8473
= 169 8474
imp 8475 89
all 8476
imp 8477 89
* 1 8474
+ 8479 17
= 891 8480
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
imp 8478 8485
imp 8486 89
* 704 290
s 8488
= 7 8489
imp 8490 89
all 8491
imp 8492 89
* 1 8489
+ 8494 5
= 288 8495
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
imp 8493 8500
imp 8501 89
s 704
* 8503 884
s 8504
= 1514 8505
imp 8506 89
all 8507
imp 8508 89
* 1 8505
+ 8510 1512
= 891 8511
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
imp 8509 8516
imp 8517 89
* 8503 290
s 8519
= 1530 8520
imp 8521 89
all 8522
imp 8523 89
* 1 8520
+ 8525 1528
= 288 8526
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 8524 8531
imp 8532 89
imp 8533 89
imp 8518 8534
imp 8535 89
imp 8502 8536
imp 8487 8537
imp 8472 8538
all 8539
* 249 891
s 8541
= 169 8542
imp 8543 89
all 8544
imp 8545 89
* 1 8542
+ 8547 17
= 889 8548
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
imp 8546 8553
imp 8554 89
= 7 8199
imp 8556 89
all 8557
imp 8558 89
+ 8204 5
= 884 8560
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
imp 8559 8565
imp 8566 89
* 295 891
s 8568
= 1789 8569
imp 8570 89
all 8571
imp 8572 89
* 1 8569
+ 8574 1787
= 889 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8573 8580
imp 8581 89
= 1805 8214
imp 8583 89
all 8584
imp 8585 89
+ 8219 1803
= 884 8587
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
imp 8586 8592
imp 8593 89
imp 8594 89
imp 8582 8595
imp 8596 89
imp 8567 8597
imp 8555 8598
imp 1783 8599
all 8600
all 8601
spec 8602 17 1760
spec 8540 5 8603
spec 8468 1 8604
+ 889 1
= 8606 1418
imp 8607 89
all 8608
imp 8609 89
= 703 1133
imp 8611 89
all 8612
imp 8613 89
+ 1133 1
= 8615 5
imp 8616 89
all 8617
imp 8618 89
= 703 5
imp 8620 89
all 8621
imp 8622 89
imp 8619 8623
imp 8614 8624
= 951 17
imp 8626 89
all 8627
imp 8628 89
= 951 5
imp 8630 89
all 8631
imp 8632 89
imp 108 8633
imp 8629 8634
all 8635
spec 125 168 1760
spec 8636 891 8637
spec 8625 1553 8638
mp 1130 8639 1760
spec 102 891 1760
mp 8610 8640 8641
mp 1422 8605 8642
mp 8325 8643 1760
mp 7562 8644 1760
intro 8645
intro 8646
intro 8647
gen 8648
gen 8649
gen 8650
mp 8361 1760 8651
mp 8376 1760 1760
mp 7956 8653 1760
intro 8654
mp 8378 8652 8655
intro 8656
mp 8381 8390 8657
intro 8658
mp 8384 8389 8659
intro 8660
mp 8387 8388 8661
intro 8662
mp 8285 8286 8663
intro 8664
mp 8175 8176 8665
intro 8666
mp 8076 8077 8667
intro 8668
mp 5677 1760 8669
* 1427 278
s 8671
= 1259 8672
imp 8673 89
all 8674
imp 8675 89
* 1 8672
+ 8677 1257
= 255 8678
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
imp 8676 8683
imp 8684 89
= 1354 8672
imp 8686 89
all 8687
imp 8688 89
+ 8677 290
= 255 8690
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
imp 8689 8695
imp 8696 89
* 5462 255
s 8698
= 1569 8699
imp 8700 89
all 8701
imp 8702 89
* 1 8699
+ 8704 288
= 262 8705
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
imp 8703 8710
imp 8711 89
= 7 8699
imp 8713 89
all 8714
imp 8715 89
+ 8704 5
= 262 8717
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
imp 8716 8722
imp 8723 89
imp 8724 6929
imp 8712 8725
* 1618 262
s 8727
= 169 8728
imp 8729 89
all 8730
imp 8731 89
* 1 8728
+ 8733 17
= 290 8734
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
imp 8732 8739
imp 8740 89
= 7 8728
imp 8742 89
all 8743
imp 8744 89
+ 8733 5
= 290 8746
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 8745 8751
imp 8752 89
imp 8753 104
imp 8741 8754
all 8755
= 7 8312
imp 8757 89
all 8758
imp 8759 89
+ 8317 5
= 288 8761
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
imp 8760 8766
imp 8767 89
imp 8768 104
imp 8325 8769
all 8770
all 8771
= 884 605
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
imp 604 8777
imp 8778 89
= 884 280
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
imp 277 8784
imp 8785 89
imp 8786 104
imp 8779 8787
all 8788
all 8789
all 8790
spec 759 278 1760
spec 8791 127 8792
spec 8772 1353 8793
spec 8756 262 8794
spec 8726 5679 8795
mp 8697 8796 1760
= 1275 1429
imp 8798 89
all 8799
imp 8800 89
+ 1434 1273
= 127 8802
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
imp 8801 8807
imp 8808 89
imp 8809 89
imp 8685 8810
= 1569 1175
imp 8812 89
all 8813
imp 8814 89
= 1552 991
imp 8816 89
all 8817
imp 8818 89
* 991 127
s 8820
= 7 8821
imp 8822 89
all 8823
imp 8824 89
* 1 8821
+ 8826 5
= 278 8827
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
imp 8825 8832
imp 8833 89
+ 2485 892
s 8835
+ 8836 1
= 8837 8699
imp 8838 89
all 8839
imp 8840 89
+ 8704 8835
= 262 8842
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
imp 8841 8847
imp 8848 89
+ 112 908
s 8850
+ 8851 1
* 5462 127
s 8853
= 8852 8854
imp 8855 89
all 8856
imp 8857 89
* 1 8854
+ 8859 8850
= 278 8860
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
imp 8858 8865
imp 8866 89
imp 8867 89
imp 8849 8868
imp 8869 89
imp 8834 8870
imp 8258 8871
imp 8819 8872
= 2187 1553
imp 8874 89
all 8875
imp 8876 89
= 169 8132
imp 8878 89
all 8879
imp 8880 89
+ 8137 17
= 290 8882
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
imp 8881 8887
imp 8888 89
* 1553 278
s 8890
= 7 8891
imp 8892 89
all 8893
imp 8894 89
* 1 8891
+ 8896 5
= 255 8897
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 8895 8902
imp 8903 89
= 6375 8728
imp 8905 89
all 8906
imp 8907 89
+ 8733 6373
= 290 8909
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
imp 8908 8914
imp 8915 89
* 1618 278
s 8917
= 6391 8918
imp 8919 89
all 8920
imp 8921 89
* 1 8918
+ 8923 6389
= 255 8924
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
imp 8922 8929
imp 8930 89
imp 8931 89
imp 8916 8932
imp 8933 89
imp 8904 8934
imp 8889 8935
imp 8877 8936
all 8937
imp 1422 8357
all 8939
all 8940
spec 8941 290 1760
spec 8938 5 8942
spec 8873 1 8943
spec 92 1353 1760
mp 8815 8944 8945
mp 8376 8946 1760
mp 7956 8947 1760
mp 8685 1760 1760
intro 8949
intro 8950
mp 8811 8948 8951
intro 8952
dne 8953
mp 8685 8797 8954
mp 7870 1760 8955
= 1367 1429
imp 8957 89
all 8958
imp 8959 89
+ 1434 262
= 127 8961
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
imp 8960 8966
imp 8967 89
= 1354 8854
imp 8969 89
all 8970
imp 8971 89
+ 8859 290
= 278 8973
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
imp 8972 8978
imp 8979 89
= 7 8854
imp 8981 89
all 8982
imp 8983 89
+ 8859 5
= 278 8985
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
imp 8984 8990
imp 8991 89
imp 8992 7355
imp 8980 8993
= 169 8918
imp 8995 89
all 8996
imp 8997 89
+ 8923 17
= 255 8999
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
imp 8998 9004
imp 9005 89
= 7 8918
imp 9007 89
all 9008
imp 9009 89
+ 8923 5
= 255 9011
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
imp 9010 9016
imp 9017 89
imp 9018 104
imp 9006 9019
all 9020
spec 7566 1353 7587
spec 9021 255 9022
spec 8994 5682 9023
mp 8968 9024 1760
mp 8809 1760 1760
intro 9026
intro 9027
mp 8811 8948 9028
intro 9029
dne 9030
mp 8809 9025 9031
mp 7871 8956 9032
intro 9033
mp 7874 8670 9034
intro 9035
mp 7877 8002 9036
intro 9037
mp 8000 8001 9038
intro 9039
mp 7989 1760 9040
intro 9041
gen 9042
mp 7958 7975 9043
intro 9044
dne 9045
mp 7944 1760 9046
intro 9047
gen 9048
mp 7900 7930 9049
intro 9050
dne 9051
intro 9052
mp 1102 1760 1760
intro 9054
intro 9055
mp 1104 1760 9056
intro 9057
dne 9058
mp 1102 9053 9059
intro 9060
mp 1090 1760 1760
intro 9062
intro 9063
mp 1104 1760 9064
intro 9065
dne 9066
mp 1090 9061 9067
intro 9068
mp 1105 1760 1760
intro 9070
intro 9071
mp 1107 1760 9072
intro 9073
dne 9074
mp 1105 9069 9075
intro 9076
mp 999 1760 1760
intro 9078
intro 9079
mp 1107 1760 9080
intro 9081
dne 9082
mp 999 9077 9083
intro 9084
mp 1108 1760 1760
intro 9086
intro 9087
mp 1110 1760 9088
intro 9089
dne 9090
mp 1108 9085 9091
intro 9092
mp 1110 1760 7722
intro 9094
dne 9095
mp 248 9093 9096
intro 9097
mp 1111 1760 1760
intro 9099
intro 9100
mp 1113 1760 9101
intro 9102
dne 9103
mp 1111 9098 9104
intro 9105
mp 1113 1760 7738
intro 9107
dne 9108
mp 232 9106 9109
intro 9110
mp 1114 9111 1760
mp 7883 1760 9112
intro 9113
gen 9114
mp 1116 1760 9115
intro 9116
dne 9117
mp 7869 1760 9118
intro 9119
gen 9120
mp 1119 1760 9121
intro 9122
dne 9123
mp 7856 1760 9124
intro 9125
gen 9126
mp 1122 1760 9127
intro 9128
dne 9129
mp 7855 1760 9130
intro 9131
gen 9132
mp 1125 1760 9133
intro 9134
dne 9135
intro 9136
gen 9137
gen 9138
gen 9139
gen 9140
gen 9141
mp 1254 7775 9142
intro 9143
imp 1126 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 1075 9150
all 9151
imp 1344 89
all 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
ind 1075
+ 7356 3637
s 9160
+ 9161 1
= 9162 297
imp 9163 89
all 9164
imp 9165 89
+ 302 9160
= 262 9167
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
imp 9166 9172
imp 9173 89
+ 17 5678
s 9175
+ 9176 1
= 9177 316
imp 9178 89
all 9179
imp 9180 89
+ 321 9175
= 278 9182
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9181 9187
imp 9188 89
imp 9189 89
imp 9174 9190
imp 9191 89
imp 287 9192
imp 271 9193
imp 254 9194
all 9195
all 9196
all 9197
imp 232 1321
imp 9199 89
imp 9200 89
imp 9198 9201
imp 9202 89
imp 9203 89
imp 248 9204
imp 9205 89
imp 9206 89
imp 232 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
spec 9156 51 1760
spec 9222 0 1760
+ 7356 291
s 9227
+ 9228 1
= 9229 297
imp 9230 89
all 9231
imp 9232 89
+ 302 9227
= 262 9234
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
imp 9233 9239
imp 9240 89
imp 9241 9190
imp 9242 89
imp 287 9243
imp 271 9244
imp 254 9245
all 9246
all 9247
all 9248
imp 9249 342
imp 9250 89
imp 9251 89
imp 248 9252
imp 9253 89
imp 9254 89
imp 232 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
spec 363 5 1760
spec 9269 1 9270
mp 362 9226 9271
intro 9272
mp 9224 9225 9273
intro 9274
mp 9158 9159 9275
= 250 1553
imp 9277 89
all 9278
imp 9279 89
imp 9280 6408
all 9281
all 9282
all 9283
s 1353
* 9285 112
s 9286
= 934 9287
imp 9288 89
all 9289
imp 9290 89
* 1 9287
+ 9292 255
= 127 9293
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
imp 9291 9298
imp 9299 89
* 9285 5
s 9301
= 951 9302
imp 9303 89
all 9304
imp 9305 89
* 1 9302
+ 9307 278
= 17 9308
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
imp 9306 9313
imp 9314 89
imp 9315 89
imp 9300 9316
imp 9317 89
imp 9318 89
imp 9284 9319
imp 9320 89
imp 9321 89
imp 248 9322
imp 9323 89
imp 9324 89
imp 232 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 1481 89
all 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
s 2954
+ 9352 1
= 9353 9287
imp 9354 89
all 9355
imp 9356 89
+ 9292 2954
= 127 9358
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
imp 9357 9363
imp 9364 89
imp 9365 9316
imp 9366 89
imp 9367 89
imp 9284 9368
imp 9369 89
imp 9370 89
imp 248 9371
imp 9372 89
imp 9373 89
imp 232 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
* 5 127
+ 9392 386
spec 9349 9393 1760
* 1 127
+ 5 9395
spec 9389 9396 1760
= 250 891
imp 9398 89
all 9399
imp 9400 89
imp 9401 6408
all 9402
all 9403
all 9404
* 1353 112
s 9406
= 1367 9407
imp 9408 89
all 9409
imp 9410 89
* 1 9407
+ 9412 262
= 127 9413
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
imp 9411 9418
imp 9419 89
* 1353 5
s 9421
= 951 9422
imp 9423 89
all 9424
imp 9425 89
* 1 9422
+ 9427 278
= 17 9428
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
imp 9426 9433
imp 9434 89
imp 9435 89
imp 9420 9436
imp 9437 89
imp 9438 89
imp 9405 9439
imp 9440 89
imp 9441 89
imp 248 9442
imp 9443 89
imp 9444 89
imp 232 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
+ 2952 3411
s 9460
+ 9461 1
= 9462 9287
imp 9463 89
all 9464
imp 9465 89
+ 9292 9460
= 127 9467
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
imp 9466 9472
imp 9473 89
+ 262 2126
s 9475
+ 9476 1
= 9477 9302
imp 9478 89
all 9479
imp 9480 89
+ 9307 9475
= 17 9482
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
imp 9481 9487
imp 9488 89
imp 9489 89
imp 9474 9490
imp 9491 89
imp 9492 89
imp 9284 9493
imp 9494 89
imp 9495 89
imp 248 9496
imp 9497 89
imp 9498 89
imp 232 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9459 9513
* 884 278
+ 2306 9515
s 9516
+ 9517 1
= 9518 1429
imp 9519 89
all 9520
imp 9521 89
+ 1434 9516
= 127 9523
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
imp 9522 9528
imp 9529 89
* 278 891
+ 255 9531
s 9532
+ 9533 1
= 9534 1444
imp 9535 89
all 9536
imp 9537 89
+ 1449 9532
= 17 9539
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 9538 9544
imp 9545 89
imp 9546 89
imp 9530 9547
imp 9548 89
imp 9549 89
imp 1426 9550
imp 9551 89
imp 9552 89
imp 248 9553
imp 9554 89
imp 9555 89
imp 232 9556
imp 9557 89
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 1229 9570
all 9571
imp 888 5457
all 9573
all 9574
all 9575
imp 9576 970
imp 9577 89
imp 9578 89
imp 248 9579
imp 9580 89
imp 9581 89
imp 232 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 995 5457
all 9597
all 9598
all 9599
* 255 889
* 891 278
+ 9601 9602
s 9603
+ 9604 1
= 9605 1007
imp 9606 89
all 9607
imp 9608 89
+ 1012 9603
= 127 9610
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
imp 9609 9615
imp 9616 89
* 278 889
+ 255 9618
s 9619
+ 9620 1
= 9621 1026
imp 9622 89
all 9623
imp 9624 89
+ 1031 9619
= 17 9626
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
imp 9625 9631
imp 9632 89
imp 9633 89
imp 9617 9634
imp 9635 89
imp 9636 89
imp 9600 9637
imp 9638 89
imp 9639 89
imp 248 9640
imp 9641 89
imp 9642 89
imp 232 9643
imp 9644 89
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
imp 9596 9657
all 9658
all 9659
+ 1509 892
s 9661
+ 9662 1
= 9663 297
imp 9664 89
all 9665
imp 9666 89
+ 302 9661
= 262 9668
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
imp 9667 9673
imp 9674 89
imp 9675 1543
imp 9676 89
imp 287 9677
imp 271 9678
imp 888 9679
all 9680
all 9681
all 9682
imp 9683 970
imp 9684 89
imp 9685 89
imp 248 9686
imp 9687 89
imp 9688 89
imp 232 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 995 9679
all 9704
all 9705
all 9706
* 255 1133
+ 9708 1001
s 9709
+ 9710 1
= 9711 1007
imp 9712 89
all 9713
imp 9714 89
+ 1012 9709
= 127 9716
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 9715 9721
imp 9722 89
* 278 1133
+ 255 9724
s 9725
+ 9726 1
= 9727 1026
imp 9728 89
all 9729
imp 9730 89
+ 1031 9725
= 17 9732
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
imp 9731 9737
imp 9738 89
imp 9739 89
imp 9723 9740
imp 9741 89
imp 9742 89
imp 9707 9743
imp 9744 89
imp 9745 89
imp 248 9746
imp 9747 89
imp 9748 89
imp 232 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9703 9763
all 9764
all 9765
all 9766
spec 1068 127 1760
spec 9767 112 9768
spec 9660 17 9769
spec 9572 5 9770
spec 9514 1 9771
mp 990 9772 1760
mp 1063 9397 9773
intro 9774
mp 9391 9394 9775
intro 9776
mp 9351 1760 9777
intro 9778
gen 9779
mp 1071 1760 9780
intro 9781
dne 9782
mp 9345 1760 9783
intro 9784
gen 9785
mp 1074 1760 9786
intro 9787
dne 9788
intro 9789
gen 9790
mp 9152 9276 9791
gen 9792
gen 9793
mp 1078 9144 9794
intro 9795
s 2957
+ 9797 1
= 9798 9302
imp 9799 89
all 9800
imp 9801 89
+ 9307 2957
= 17 9803
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
imp 9802 9808
imp 9809 89
imp 9810 89
imp 9365 9811
imp 9812 89
imp 9813 89
imp 9284 9814
imp 9815 89
imp 9816 89
imp 248 9817
imp 9818 89
imp 9819 89
imp 232 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
* 884 262
+ 3076 9835
s 9836
+ 9837 1
= 9838 1429
imp 9839 89
all 9840
imp 9841 89
+ 1434 9836
= 127 9843
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
imp 9842 9848
imp 9849 89
* 262 891
+ 290 9851
s 9852
+ 9853 1
= 9854 1444
imp 9855 89
all 9856
imp 9857 89
+ 1449 9852
= 17 9859
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
imp 9858 9864
imp 9865 89
imp 9866 89
imp 9850 9867
imp 9868 89
imp 9869 89
imp 1426 9870
imp 9871 89
imp 9872 89
imp 248 9873
imp 9874 89
imp 9875 89
imp 232 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
* 288 889
* 891 290
+ 9891 9892
s 9893
+ 9894 1
= 9895 5464
imp 9896 89
all 9897
imp 9898 89
+ 5469 9893
= 127 9900
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
imp 9899 9905
imp 9906 89
* 290 889
+ 288 9908
s 9909
+ 9910 1
= 9911 5479
imp 9912 89
all 9913
imp 9914 89
+ 5484 9909
= 17 9916
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
imp 9915 9921
imp 9922 89
imp 9923 89
imp 9907 9924
imp 9925 89
imp 9926 89
imp 5461 9927
imp 9928 89
imp 9929 89
imp 248 9930
imp 9931 89
imp 9932 89
imp 232 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
* 884 1133
* 889 288
+ 9948 9949
s 9950
+ 9951 1
= 9952 1620
imp 9953 89
all 9954
imp 9955 89
+ 1625 9950
= 127 9957
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
imp 9956 9962
imp 9963 89
* 288 1133
+ 884 9965
s 9966
+ 9967 1
= 9968 1635
imp 9969 89
all 9970
imp 9971 89
+ 1640 9966
= 17 9973
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
imp 9972 9978
imp 9979 89
imp 9980 89
imp 9964 9981
imp 9982 89
imp 9983 89
imp 1617 9984
imp 9985 89
imp 9986 89
imp 248 9987
imp 9988 89
imp 9989 89
imp 232 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
all 10002
imp 10003 89
= 9838 1444
imp 10005 89
all 10006
imp 10007 89
+ 1449 9836
= 17 10009
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
imp 10008 10014
imp 10015 89
= 169 1553
imp 10017 89
all 10018
imp 10019 89
imp 10020 827
all 10021
all 10022
imp 10023 89
imp 10016 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
all 10030
= 250 5479
imp 10032 89
all 10033
imp 10034 89
+ 5484 112
= 17 10036
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 10035 10041
imp 10042 89
= 169 1418
imp 10044 89
all 10045
imp 10046 89
imp 858 472
imp 10047 10048
all 10049
all 10050
imp 10051 89
imp 10043 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
* 168 288
s 10061
= 7 10062
imp 10063 89
all 10064
imp 10065 89
* 1 10062
+ 10067 5
= 884 10068
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
imp 10066 10073
imp 10074 89
imp 10075 472
imp 811 10076
all 10077
all 10078
imp 10079 89
imp 807 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
all 10088
= 891 819
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
imp 817 10094
imp 10095 89
imp 10096 472
imp 811 10097
all 10098
all 10099
imp 10100 89
imp 807 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
all 10109
all 10110
spec 842 112 1760
spec 10111 17 10112
spec 10089 933 10113
spec 10060 2728 10114
* 891 1131
* 1133 884
+ 10116 10117
s 10118
+ 10119 1
= 10120 1829
imp 10121 89
all 10122
imp 10123 89
+ 1834 10118
= 127 10125
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
imp 10124 10130
imp 10131 89
* 884 1131
+ 891 10133
s 10134
+ 10135 1
= 10136 1844
imp 10137 89
all 10138
imp 10139 89
+ 1849 10134
= 17 10141
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
imp 10140 10146
imp 10147 89
imp 10148 89
imp 10132 10149
imp 10150 89
imp 10151 89
imp 1826 10152
imp 10153 89
imp 10154 89
imp 248 10155
imp 10156 89
imp 10157 89
imp 232 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
* 889 1510
* 1131 891
+ 10173 10174
s 10175
+ 10176 1
= 10177 2009
imp 10178 89
all 10179
imp 10180 89
+ 2014 10175
= 127 10182
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
imp 10181 10187
imp 10188 89
* 891 1510
+ 889 10190
s 10191
+ 10192 1
= 10193 2024
imp 10194 89
all 10195
imp 10196 89
+ 2029 10191
= 17 10198
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
imp 10197 10203
imp 10204 89
imp 10205 89
imp 10189 10206
imp 10207 89
imp 10208 89
imp 2005 10209
imp 10210 89
imp 10211 89
imp 248 10212
imp 10213 89
imp 10214 89
imp 232 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
= 169 2006
imp 10230 89
all 10231
imp 10232 89
imp 10233 827
all 10234
all 10235
imp 10236 89
imp 9980 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
all 10243
= 250 1844
imp 10245 89
all 10246
imp 10247 89
+ 1849 112
= 17 10249
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
imp 10248 10254
imp 10255 89
= 169 1609
imp 10257 89
all 10258
imp 10259 89
imp 10260 10048
all 10261
all 10262
imp 10263 89
imp 10256 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
all 10270
imp 10271 89
spec 10089 1353 10113
spec 10272 2957 10273
* 1133 1508
* 1510 889
+ 10275 10276
s 10277
+ 10278 1
= 10279 2189
imp 10280 89
all 10281
imp 10282 89
+ 2194 10277
= 127 10284
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
imp 10283 10289
imp 10290 89
* 889 1508
+ 1133 10292
s 10293
+ 10294 1
= 10295 2204
imp 10296 89
all 10297
imp 10298 89
+ 2209 10293
= 17 10300
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
imp 10299 10305
imp 10306 89
imp 10307 89
imp 10291 10308
imp 10309 89
imp 10310 89
imp 2186 10311
imp 10312 89
imp 10313 89
imp 248 10314
imp 10315 89
imp 10316 89
imp 232 10317
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
* 1131 1784
* 1508 1133
+ 10332 10333
s 10334
+ 10335 1
= 10336 2368
imp 10337 89
all 10338
imp 10339 89
+ 2373 10334
= 127 10341
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
imp 10340 10346
imp 10347 89
* 1133 1784
+ 1131 10349
s 10350
+ 10351 1
= 10352 2383
imp 10353 89
all 10354
imp 10355 89
+ 2388 10350
= 17 10357
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
imp 10356 10362
imp 10363 89
imp 10364 89
imp 10348 10365
imp 10366 89
imp 10367 89
imp 2366 10368
imp 10369 89
imp 10370 89
imp 248 10371
imp 10372 89
imp 10373 89
imp 232 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
= 262 225
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
imp 223 10393
imp 10394 89
= 884 264
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
imp 261 10400
imp 10401 89
= 884 2154
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
imp 2153 10407
imp 10408 89
imp 10409 2178
imp 10410 89
imp 287 10411
imp 10402 10412
imp 2143 10413
all 10414
all 10415
all 10416
= 262 10284
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
imp 10283 10422
imp 10423 89
imp 10424 10308
imp 10425 89
imp 10426 89
imp 10417 10427
imp 10428 89
imp 10429 89
imp 248 10430
imp 10431 89
imp 10432 89
imp 10395 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
spec 10386 112 1760
= 1968 8327
imp 10446 89
all 10447
imp 10448 89
+ 8332 1966
= 288 10450
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
imp 10449 10455
imp 10456 89
imp 10457 1997
imp 10458 89
imp 287 10459
imp 8325 10460
imp 1962 10461
all 10462
all 10463
all 10464
* 2007 278
s 10466
= 10177 10467
imp 10468 89
all 10469
imp 10470 89
* 1 10467
+ 10472 10175
= 255 10473
imp 10474 89
all 10475
imp 10476 89
imp 10477 89
imp 10471 10478
imp 10479 89
imp 10480 10206
imp 10481 89
imp 10482 89
imp 10465 10483
imp 10484 89
imp 10485 89
imp 248 10486
imp 10487 89
imp 10488 89
imp 8298 10489
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
spec 10442 17 1760
= 217 7493
imp 10499 89
all 10500
imp 10501 89
+ 7498 51
= 278 10503
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
imp 10502 10508
imp 10509 89
= 112 241
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
imp 239 10515
imp 10516 89
* 249 262
s 10518
= 169 10519
imp 10520 89
all 10521
imp 10522 89
* 1 10519
+ 10524 17
= 290 10525
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
imp 10523 10530
imp 10531 89
* 295 262
s 10533
= 1789 10534
imp 10535 89
all 10536
imp 10537 89
* 1 10534
+ 10539 1787
= 290 10540
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
imp 10538 10545
imp 10546 89
= 255 1810
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
imp 1809 10552
imp 10553 89
imp 10554 89
imp 10547 10555
imp 10556 89
imp 7664 10557
imp 10532 10558
imp 1783 10559
all 10560
all 10561
all 10562
* 1827 127
s 10564
= 10120 10565
imp 10566 89
all 10567
imp 10568 89
* 1 10565
+ 10570 10118
= 278 10571
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
imp 10569 10576
imp 10577 89
= 112 10141
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
imp 10140 10583
imp 10584 89
imp 10585 89
imp 10578 10586
imp 10587 89
imp 10588 89
imp 10563 10589
imp 10590 89
imp 10591 89
imp 10517 10592
imp 10593 89
imp 10594 89
imp 10510 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
spec 10495 5 1760
spec 10598 1 1760
= 233 1553
imp 10603 89
all 10604
imp 10605 89
= 233 1418
imp 10607 89
all 10608
imp 10609 89
s 3496
= 7 10611
imp 10612 89
all 10613
imp 10614 89
* 1 10611
+ 10616 5
= 288 10617
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
imp 10615 10622
imp 10623 89
imp 10624 7518
imp 10610 10625
imp 10075 7913
imp 10233 10627
all 10628
spec 10629 0 1760
spec 10626 51 10630
spec 368 884 1760
mp 10606 10631 10632
mp 8092 10633 1760
mp 232 1760 10634
= 233 7522
imp 10636 89
all 10637
imp 10638 89
+ 7527 0
= 255 10640
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
imp 10639 10645
imp 10646 89
= 7 8177
imp 10648 89
all 10649
imp 10650 89
+ 8182 5
= 262 10652
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
imp 10651 10657
imp 10658 89
imp 10659 7620
imp 10610 10660
spec 10235 0 1760
spec 10661 0 10662
mp 10606 10663 10632
mp 10647 10664 1760
mp 248 1760 10665
= 17 1133
imp 10667 89
+ 295 1
= 10669 1609
imp 10670 89
all 10671
imp 10672 89
+ 8429 1
= 10674 1779
imp 10675 89
all 10676
imp 10677 89
* 8429 891
s 10679
= 7 10680
imp 10681 89
all 10682
imp 10683 89
* 1 10680
+ 10685 5
= 889 10686
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
imp 10684 10691
imp 10692 89
= 7 8449
imp 10694 89
all 10695
imp 10696 89
+ 8454 5
= 290 10698
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
imp 10697 10703
imp 10704 89
imp 10693 10705
imp 10678 10706
* 1131 1
+ 5437 10708
= 169 1958
imp 10710 89
all 10711
imp 10712 89
* 168 889
s 10714
= 7 10715
imp 10716 89
all 10717
imp 10718 89
* 1 10715
+ 10720 5
= 1133 10721
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
imp 10719 10726
imp 10727 89
imp 10728 858
imp 10713 10729
all 10730
spec 10731 168 1760
spec 10707 10709 10732
= 10674 6
imp 10734 89
all 10735
imp 10736 89
imp 8623 10737
spec 175 168 1760
spec 10738 1133 10739
mp 1507 10740 1760
mp 10673 10733 10741
= 1530 8327
imp 10743 89
all 10744
imp 10745 89
+ 8332 1528
= 288 10747
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
imp 10746 10752
imp 10753 89
imp 10754 89
imp 8122 10755
= 703 1510
imp 10757 89
all 10758
imp 10759 89
* 702 891
s 10761
= 250 10762
imp 10763 89
all 10764
imp 10765 89
* 1 10762
+ 10767 112
= 889 10768
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
imp 10766 10773
imp 10774 89
= 7 8396
imp 10776 89
all 10777
imp 10778 89
+ 8401 5
= 884 10780
imp 10781 89
all 10782
imp 10783 89
imp 10784 89
imp 10779 10785
imp 10786 89
* 112 1784
+ 10788 1786
s 10789
+ 10790 1
= 10791 10680
imp 10792 89
all 10793
imp 10794 89
+ 10685 10789
= 889 10796
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
imp 10795 10801
imp 10802 89
+ 112 1802
s 10804
+ 10805 1
= 10806 8431
imp 10807 89
all 10808
imp 10809 89
+ 8436 10804
= 884 10811
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
imp 10810 10816
imp 10817 89
imp 10818 89
imp 10803 10819
imp 10820 89
imp 10787 10821
imp 10775 10822
imp 10760 10823
= 951 1508
imp 10825 89
all 10826
imp 10827 89
* 704 889
s 10829
= 169 10830
imp 10831 89
all 10832
imp 10833 89
* 1 10830
+ 10835 17
= 1133 10836
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
imp 10834 10841
imp 10842 89
= 7 8474
imp 10844 89
all 10845
imp 10846 89
+ 8479 5
= 891 10848
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
imp 10847 10853
imp 10854 89
* 8503 889
s 10856
= 1968 10857
imp 10858 89
all 10859
imp 10860 89
* 1 10857
+ 10862 1966
= 1133 10863
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
imp 10861 10868
imp 10869 89
= 1984 8505
imp 10871 89
all 10872
imp 10873 89
+ 8510 1982
= 891 10875
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 10874 10880
imp 10881 89
imp 10882 89
imp 10870 10883
imp 10884 89
imp 10855 10885
imp 10843 10886
imp 10828 10887
all 10888
* 249 1133
s 10890
= 169 10891
imp 10892 89
all 10893
imp 10894 89
* 1 10891
+ 10896 17
= 1131 10897
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 10895 10902
imp 10903 89
= 7 8542
imp 10905 89
all 10906
imp 10907 89
+ 8547 5
= 889 10909
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
imp 10908 10914
imp 10915 89
* 295 1133
s 10917
= 2149 10918
imp 10919 89
all 10920
imp 10921 89
* 1 10918
+ 10923 2147
= 1131 10924
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 10922 10929
imp 10930 89
= 2165 8569
imp 10932 89
all 10933
imp 10934 89
+ 8574 2163
= 889 10936
imp 10937 89
all 10938
imp 10939 89
imp 10940 89
imp 10935 10941
imp 10942 89
imp 10943 89
imp 10931 10944
imp 10945 89
imp 10916 10946
imp 10904 10947
imp 2968 10948
all 10949
all 10950
spec 10951 17 1760
spec 10889 5 10952
spec 10824 1 10953
mp 1507 10954 1760
all 10731
= 169 2139
imp 10957 89
all 10958
imp 10959 89
* 168 1133
s 10961
= 7 10962
imp 10963 89
all 10964
imp 10965 89
* 1 10962
+ 10967 5
= 1131 10968
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
imp 10966 10973
imp 10974 89
imp 10975 10075
imp 10960 10976
all 10977
all 10978
= 703 1779
imp 10980 89
all 10981
imp 10982 89
= 7 10762
imp 10984 89
all 10985
imp 10986 89
+ 10767 5
= 889 10988
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
imp 10987 10993
imp 10994 89
imp 8424 10995
imp 10983 10996
imp 10979 10997
= 169 2319
imp 10999 89
all 11000
imp 11001 89
* 168 1131
s 11003
= 7 11004
imp 11005 89
all 11006
imp 11007 89
* 1 11004
+ 11009 5
= 1510 11010
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
imp 11008 11015
imp 11016 89
* 168 884
s 11018
= 7 11019
imp 11020 89
all 11021
imp 11022 89
* 1 11019
+ 11024 5
= 891 11025
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
imp 11023 11030
imp 11031 89
imp 11017 11032
imp 11002 11033
all 11034
all 11035
imp 858 10728
imp 10713 11037
imp 11036 11038
all 11039
* 168 1510
s 11041
= 7 11042
imp 11043 89
all 11044
imp 11045 89
* 1 11042
+ 11047 5
= 1508 11048
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
imp 11046 11053
imp 11054 89
* 168 891
s 11056
= 7 11057
imp 11058 89
all 11059
imp 11060 89
* 1 11057
+ 11062 5
= 889 11063
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
imp 11061 11068
imp 11069 89
imp 11055 11070
imp 654 11071
all 11072
all 11073
imp 10075 10975
imp 866 11075
imp 11074 11076
all 11077
all 11078
* 168 1508
s 11080
= 7 11081
imp 11082 89
all 11083
imp 11084 89
* 1 11081
+ 11086 5
= 1784 11087
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 11085 11092
imp 11093 89
= 1133 662
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
imp 660 11099
imp 11100 89
imp 11094 11101
imp 654 11102
all 11103
all 11104
= 891 772
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
imp 770 11110
imp 11111 89
imp 11112 11017
imp 866 11113
imp 11105 11114
all 11115
all 11116
all 11117
* 168 1784
s 11119
= 7 11120
imp 11121 89
all 11122
imp 11123 89
* 1 11120
+ 11125 5
= 1963 11126
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
imp 11124 11131
imp 11132 89
imp 11133 669
imp 654 11134
all 11135
all 11136
imp 873 11055
imp 866 11138
imp 11137 11139
all 11140
all 11141
all 11142
all 11143
= 2144 851
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
imp 849 11149
imp 11150 89
imp 11151 669
imp 654 11152
all 11153
all 11154
= 1784 662
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
imp 660 11160
imp 11161 89
imp 873 11162
imp 866 11163
imp 11155 11164
all 11165
all 11166
all 11167
all 11168
all 11169
spec 882 884 1760
spec 11170 288 11171
spec 11144 255 11172
spec 11118 278 11173
spec 11079 2006 11174
spec 11040 17 11175
spec 10998 5 11176
mp 10956 11177 1760
mp 1613 11178 1760
mp 271 11179 1760
mp 8107 10955 11180
imp 11032 669
imp 10713 11182
all 11183
all 11184
imp 11070 826
imp 10960 11186
all 11187
all 11188
* 702 278
s 11190
= 7 11191
imp 11192 89
all 11193
imp 11194 89
* 1 11191
+ 11196 5
= 255 11197
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
imp 11195 11202
imp 11203 89
imp 11204 10787
imp 10983 11205
imp 11189 11206
imp 11002 10729
all 11208
all 11209
imp 669 11032
imp 10713 11211
imp 11210 11212
all 11213
imp 654 10976
all 11215
all 11216
imp 826 11070
imp 866 11218
imp 11217 11219
all 11220
all 11221
= 891 662
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
imp 660 11227
imp 11228 89
imp 11017 11229
imp 654 11230
all 11231
all 11232
= 288 772
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
imp 770 11238
imp 11239 89
imp 11240 10728
imp 866 11241
imp 11233 11242
all 11243
all 11244
all 11245
imp 11055 669
imp 654 11247
all 11248
all 11249
imp 873 10975
imp 866 11251
imp 11250 11252
all 11253
all 11254
all 11255
all 11256
= 1784 851
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
imp 849 11262
imp 11263 89
imp 11264 669
imp 654 11265
all 11266
all 11267
= 1510 662
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
imp 660 11273
imp 11274 89
imp 873 11275
imp 866 11276
imp 11268 11277
all 11278
all 11279
all 11280
all 11281
all 11282
spec 882 290 1760
spec 11283 262 11284
spec 11257 127 11285
spec 11246 112 11286
spec 11222 2006 11287
spec 11214 17 11288
spec 11207 1 11289
mp 11185 11290 1760
mp 1613 11291 1760
mp 287 11292 1760
mp 8768 11181 11293
mp 8122 1760 1760
intro 11295
intro 11296
mp 10756 11294 11297
intro 11298
dne 11299
mp 8122 10742 11300
mp 1526 1760 11301
= 7 8431
imp 11303 89
all 11304
imp 11305 89
+ 8436 5
= 884 11307
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
imp 11306 11312
imp 11313 89
* 8429 278
s 11315
= 7 11316
imp 11317 89
all 11318
imp 11319 89
* 1 11316
+ 11321 5
= 255 11322
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
imp 11320 11327
imp 11328 89
imp 11314 11329
imp 10678 11330
* 1 1510
+ 5 11332
spec 11184 168 1760
spec 11331 11333 11334
mp 10673 11335 10741
mp 10754 1760 1760
intro 11337
intro 11338
mp 10756 11294 11339
intro 11340
dne 11341
mp 10754 11336 11342
mp 1542 11302 11343
intro 11344
intro 11345
= 113 1131
imp 11347 89
all 11348
imp 11349 89
imp 7014 8623
imp 764 11351
spec 210 17 1760
spec 11352 1133 11353
= 703 6
imp 11355 89
all 11356
imp 11357 89
imp 11358 764
spec 400 17 1760
spec 11359 1133 11360
mp 1613 11361 1760
mp 11350 11354 11362
mp 10668 11363 1760
mp 1507 11346 11364
mp 1545 1760 11365
intro 11366
* 1508 17
+ 10788 11368
s 11369
+ 11370 1
s 6
* 11372 262
s 11373
= 11371 11374
imp 11375 89
all 11376
imp 11377 89
* 1 11374
+ 11379 11369
= 290 11380
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
imp 11378 11385
imp 11386 89
+ 112 1785
s 11388
+ 11389 1
* 11372 278
s 11391
= 11390 11392
imp 11393 89
all 11394
imp 11395 89
* 1 11392
+ 11397 11388
= 255 11398
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 11396 11403
imp 11404 89
imp 11405 89
imp 11387 11406
imp 11407 89
subst 3225 17 1133 1760 3233
+ 1802 11368
s 11410
+ 11411 1
* 1882 262
s 11413
= 11412 11414
imp 11415 89
all 11416
imp 11417 89
* 1 11414
+ 11419 11410
= 290 11420
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
imp 11418 11425
imp 11426 89
+ 5 1785
s 11428
+ 11429 1
* 1882 278
s 11431
= 11430 11432
imp 11433 89
all 11434
imp 11435 89
* 1 11432
+ 11437 11428
= 255 11438
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 11436 11443
imp 11444 89
imp 11445 89
imp 11427 11446
imp 11447 89
* 1609 255
s 11449
= 169 11450
imp 11451 89
all 11452
imp 11453 89
* 1 11450
+ 11455 17
= 262 11456
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
imp 11454 11461
imp 11462 89
= 2973 11450
imp 11464 89
all 11465
imp 11466 89
+ 11455 1133
= 262 11468
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
imp 11467 11473
imp 11474 89
+ 1609 1
* 1779 262
s 11477
= 11476 11478
imp 11479 89
all 11480
imp 11481 89
* 1 11478
+ 11483 1131
= 290 11484
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
imp 11482 11489
imp 11490 89
= 7 11478
imp 11492 89
all 11493
imp 11494 89
+ 11483 5
= 290 11496
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
imp 11495 11501
imp 11502 89
= 1133 1
imp 11503 11504
imp 11491 11505
* 1958 290
s 11507
= 169 11508
imp 11509 89
all 11510
imp 11511 89
* 1 11508
+ 11513 17
= 288 11514
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
imp 11512 11519
imp 11520 89
= 7 11508
imp 11522 89
all 11523
imp 11524 89
+ 11513 5
= 288 11526
imp 11527 89
all 11528
imp 11529 89
imp 11530 89
imp 11525 11531
imp 11532 89
imp 11533 104
imp 11521 11534
all 11535
imp 8567 104
imp 8212 11537
all 11538
all 11539
= 891 605
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
imp 604 11545
imp 11546 89
= 891 280
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
imp 277 11552
imp 11553 89
imp 11554 104
imp 11547 11555
all 11556
all 11557
all 11558
spec 759 255 1760
spec 11559 278 11560
spec 11540 1133 11561
spec 11536 889 11562
spec 11506 5 11563
* 1609 884
s 11565
= 2973 11566
imp 11567 89
all 11568
imp 11569 89
* 1 11566
+ 11571 1133
= 891 11572
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
imp 11570 11577
imp 11578 89
= 11476 1609
imp 11580 89
all 11581
imp 11582 89
+ 1779 1
= 11584 1779
imp 11585 89
all 11586
imp 11587 89
* 1779 891
s 11589
= 7 11590
imp 11591 89
all 11592
imp 11593 89
* 1 11590
+ 11595 5
= 889 11596
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
imp 11594 11601
imp 11602 89
imp 11603 11503
imp 11588 11604
spec 10731 1133 1760
spec 11605 889 11606
spec 92 2006 1760
mp 11583 11607 11608
mp 11579 11609 1760
mp 11475 11564 11610
* 6 262
s 11612
= 250 11613
imp 11614 89
all 11615
imp 11616 89
* 1 11613
+ 11618 112
= 290 11619
imp 11620 89
all 11621
imp 11622 89
imp 11623 89
imp 11617 11624
imp 11625 89
subst 11626 17 1133 1760 1760
mp 11463 11611 11627
+ 10332 1786
s 11629
+ 11630 1
= 11631 11414
imp 11632 89
all 11633
imp 11634 89
+ 11419 11629
= 290 11636
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
imp 11635 11641
imp 11642 89
+ 1131 1802
s 11644
+ 11645 1
= 11646 11432
imp 11647 89
all 11648
imp 11649 89
+ 11437 11644
= 255 11651
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
imp 11650 11656
imp 11657 89
imp 11658 89
imp 11643 11659
imp 11660 89
* 1609 127
s 11662
= 7 11663
imp 11664 89
all 11665
imp 11666 89
* 1 11663
+ 11668 5
= 278 11669
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
imp 11667 11674
imp 11675 89
= 2849 11663
imp 11677 89
all 11678
imp 11679 89
+ 11668 889
= 278 11681
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
imp 11680 11686
imp 11687 89
* 1779 278
s 11689
= 2973 11690
imp 11691 89
all 11692
imp 11693 89
* 1 11690
+ 11695 1133
= 255 11696
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
imp 11694 11701
imp 11702 89
= 7 11690
imp 11704 89
all 11705
imp 11706 89
+ 11695 5
= 255 11708
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
imp 11707 11713
imp 11714 89
= 889 1
imp 11715 11716
imp 11703 11717
* 1958 255
s 11719
= 169 11720
imp 11721 89
all 11722
imp 11723 89
* 1 11720
+ 11725 17
= 262 11726
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
imp 11724 11731
imp 11732 89
= 7 11720
imp 11734 89
all 11735
imp 11736 89
+ 11725 5
= 262 11738
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
imp 11737 11743
imp 11744 89
imp 11745 104
imp 11733 11746
all 11747
= 7 10519
imp 11749 89
all 11750
imp 11751 89
+ 10524 5
= 290 11753
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
imp 11752 11758
imp 11759 89
imp 11760 104
imp 10532 11761
all 11762
all 11763
= 288 605
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
imp 604 11769
imp 11770 89
= 288 280
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
imp 277 11776
imp 11777 89
imp 11778 104
imp 11771 11779
all 11780
all 11781
all 11782
spec 759 127 1760
spec 11783 112 11784
spec 11764 1133 11785
spec 11748 891 11786
spec 11718 1 11787
* 1609 290
s 11789
= 2849 11790
imp 11791 89
all 11792
imp 11793 89
* 1 11790
+ 11795 889
= 288 11796
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
imp 11794 11801
imp 11802 89
* 1779 288
s 11804
= 7 11805
imp 11806 89
all 11807
imp 11808 89
* 1 11805
+ 11810 5
= 884 11811
imp 11812 89
all 11813
imp 11814 89
imp 11815 89
imp 11809 11816
imp 11817 89
imp 11818 11715
imp 11588 11819
spec 11184 1133 1760
spec 11820 891 11821
mp 11583 11822 11608
mp 11803 11823 1760
mp 11688 11788 11824
* 6 278
s 11826
= 169 11827
imp 11828 89
all 11829
imp 11830 89
* 1 11827
+ 11832 17
= 255 11833
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
imp 11831 11838
imp 11839 89
subst 11840 17 1133 1760 1760
mp 11676 11825 11841
* 1673 127
s 11843
= 10295 11844
imp 11845 89
all 11846
imp 11847 89
* 1 11844
+ 11849 10293
= 278 11850
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
imp 11848 11855
imp 11856 89
* 1673 255
s 11858
= 10279 11859
imp 11860 89
all 11861
imp 11862 89
* 1 11859
+ 11864 10277
= 262 11865
imp 11866 89
all 11867
imp 11868 89
imp 11869 89
imp 11863 11870
imp 11871 89
mp 11872 1760 1760
mp 11857 11873 1760
intro 11874
subst 11661 891 1 11842 11875
subst 11448 889 5 11628 11876
subst 11408 1133 17 11409 11877
mp 1545 1760 11878
intro 11879
mp 10668 11367 11880
intro 11881
dne 11882
intro 11883
intro 11884
intro 11885
gen 11886
gen 11887
gen 11888
mp 1617 1760 11889
mp 9964 1760 1760
mp 9980 11891 1760
intro 11892
mp 9983 11890 11893
intro 11894
mp 9986 10666 11895
intro 11896
mp 9989 10635 11897
intro 11898
mp 9992 10602 11899
intro 11900
mp 10600 10601 11901
intro 11902
mp 10497 10498 11903
intro 11904
mp 10444 10445 11905
intro 11906
intro 11907
mp 10236 1760 1760
intro 11909
intro 11910
mp 10238 1760 11911
intro 11912
dne 11913
mp 10236 11908 11914
intro 11915
mp 9980 1760 1760
intro 11917
intro 11918
mp 10238 1760 11919
intro 11920
dne 11921
mp 9980 11916 11922
intro 11923
mp 10239 11924 1760
mp 10388 1760 11925
intro 11926
gen 11927
mp 10241 1760 11928
intro 11929
dne 11930
mp 10331 1760 11931
intro 11932
gen 11933
mp 10244 10274 11934
intro 11935
dne 11936
intro 11937
mp 10023 1760 1760
intro 11939
intro 11940
mp 10025 1760 11941
intro 11942
dne 11943
mp 10023 11938 11944
intro 11945
mp 10016 1760 1760
intro 11947
intro 11948
mp 10025 1760 11949
intro 11950
dne 11951
mp 10016 11946 11952
intro 11953
mp 10026 11954 1760
mp 10229 1760 11955
intro 11956
gen 11957
mp 10028 1760 11958
intro 11959
dne 11960
mp 10172 1760 11961
intro 11962
gen 11963
mp 10031 10115 11964
intro 11965
dne 11966
intro 11967
mp 966 1760 1760
intro 11969
intro 11970
mp 968 1760 11971
intro 11972
dne 11973
mp 966 11968 11974
intro 11975
mp 950 1760 1760
intro 11977
intro 11978
mp 968 1760 11979
intro 11980
dne 11981
mp 950 11976 11982
intro 11983
mp 969 1760 1760
intro 11985
intro 11986
mp 971 1760 11987
intro 11988
dne 11989
mp 969 11984 11990
intro 11991
mp 932 1760 1760
intro 11993
intro 11994
mp 971 1760 11995
intro 11996
dne 11997
mp 932 11992 11998
intro 11999
mp 972 1760 1760
intro 12001
intro 12002
mp 974 1760 12003
intro 12004
dne 12005
mp 972 12000 12006
intro 12007
mp 974 1760 7722
intro 12009
dne 12010
mp 248 12008 12011
intro 12012
mp 975 1760 1760
intro 12014
intro 12015
mp 977 1760 12016
intro 12017
dne 12018
mp 975 12013 12019
intro 12020
mp 977 1760 7738
intro 12022
dne 12023
mp 232 12021 12024
intro 12025
mp 978 12026 1760
mp 10004 1760 12027
intro 12028
gen 12029
mp 980 1760 12030
intro 12031
dne 12032
mp 9947 1760 12033
intro 12034
gen 12035
mp 983 1760 12036
intro 12037
dne 12038
mp 9890 1760 12039
intro 12040
gen 12041
mp 986 1760 12042
intro 12043
dne 12044
mp 9834 1760 12045
intro 12046
gen 12047
mp 989 1760 12048
intro 12049
dne 12050
intro 12051
gen 12052
gen 12053
gen 12054
gen 12055
gen 12056
mp 1069 9796 12057
intro 12058
imp 11760 89
all 12060
imp 858 89
all 12062
imp 12063 89
= 884 465
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
imp 454 12069
imp 12070 89
imp 12071 89
all 12072
imp 12073 89
all 12074
spec 482 255 1760
spec 12075 278 12076
spec 12064 5 12077
* 702 290
s 12079
= 7 12080
imp 12081 89
all 12082
imp 12083 89
* 1 12080
+ 12085 5
= 288 12086
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
imp 12084 12091
imp 12092 89
= 169 530
imp 12094 89
all 12095
imp 12096 89
* 1 530
+ 12098 17
= 255 12099
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
imp 12097 12104
imp 12105 89
= 7 530
imp 12107 89
all 12108
imp 12109 89
+ 12098 5
= 255 12111
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
imp 12110 12116
imp 12117 89
* 702 255
s 12119
= 169 12120
imp 12121 89
all 12122
imp 12123 89
* 1 12120
+ 12125 17
= 262 12126
imp 12127 89
all 12128
imp 12129 89
imp 12130 89
imp 12124 12131
imp 12132 89
= 7 12120
imp 12134 89
all 12135
imp 12136 89
+ 12125 5
= 262 12138
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 12137 12143
imp 12144 89
imp 12145 104
imp 12133 12146
* 704 262
s 12148
= 169 12149
imp 12150 89
all 12151
imp 12152 89
* 1 12149
+ 12154 17
= 290 12155
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
imp 12153 12160
imp 12161 89
= 7 12149
imp 12163 89
all 12164
imp 12165 89
+ 12154 5
= 290 12167
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
imp 12166 12172
imp 12173 89
imp 12174 104
imp 12162 12175
all 12176
spec 8772 17 8793
spec 12177 1 12178
spec 12147 5 12179
= 250 127
imp 12181 89
all 12182
imp 12183 89
= 703 278
imp 12185 89
all 12186
imp 12187 89
imp 12093 12145
imp 12188 12189
imp 10075 826
imp 811 12191
all 12192
spec 12193 17 1760
spec 12190 1 12194
mp 12184 12195 1760
mp 11760 12196 1760
mp 12118 12180 12197
mp 12106 12198 1760
subst 12093 1 5 12199 1760
mp 10532 1760 12200
intro 12201
gen 12202
mp 12061 12078 12203
intro 12204
dne 12205
intro 12206
intro 12207
intro 12208
gen 12209
gen 12210
gen 12211
gen 12212
gen 12213
gen 12214
gen 12215
mp 883 12059 12216
intro 12217
imp 510 416
imp 377 12219
all 12220
+ 278 17
+ 12222 1
= 12223 5
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
imp 12221 12228
imp 12229 89
imp 12230 89
imp 377 12231
imp 12232 89
imp 12233 89
all 12234
+ 255 112
+ 12236 1
= 12237 5
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
imp 419 12242
imp 12243 89
imp 12244 89
imp 377 12245
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
spec 429 113 1760
spec 12250 5 12251
* 704 5
s 12253
= 703 12254
imp 12255 89
all 12256
imp 12257 89
* 1 12254
+ 12259 127
= 17 12260
imp 12261 89
all 12262
imp 12263 89
imp 12264 89
imp 12258 12265
imp 12266 89
= 169 262
imp 12268 89
all 12269
imp 12270 89
imp 12271 10048
all 12272
all 12273
imp 12274 89
imp 12267 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
imp 826 779
imp 811 12284
all 12285
all 12286
imp 12287 89
all 12288
= 4687 5
imp 12290 89
all 12291
imp 12292 89
= 8 278
imp 12294 89
all 12295
imp 12296 89
imp 12297 416
imp 377 12298
all 12299
= 3750 5
imp 12301 89
all 12302
imp 12303 89
imp 858 779
imp 12271 12305
all 12306
all 12307
imp 12308 89
all 12309
imp 12310 89
imp 12304 12311
imp 12300 12312
imp 377 12313
= 3830 5
imp 12315 89
all 12316
imp 12317 89
imp 10075 779
imp 654 12319
all 12320
all 12321
imp 12322 89
all 12323
imp 12324 89
imp 12318 12325
imp 419 12326
imp 377 12327
all 12328
= 4041 5
imp 12330 89
all 12331
imp 12332 89
imp 11229 779
imp 654 12334
all 12335
all 12336
imp 12337 89
all 12338
imp 12339 89
imp 12333 12340
imp 419 12341
imp 377 12342
all 12343
all 12344
spec 792 127 1760
spec 12345 112 12346
spec 12329 17 12347
spec 12314 1 12348
mp 377 12349 1760
mp 12221 12350 1760
= 4687 12222
imp 12352 89
all 12353
imp 12354 89
= 3750 12236
imp 12356 89
all 12357
imp 12358 89
imp 12241 12304
imp 12359 12360
= 3830 17
imp 12362 89
all 12363
imp 12364 89
imp 108 12318
imp 12365 12366
all 12367
+ 127 5
spec 125 127 1760
spec 12368 12369 12370
spec 12361 1 12371
= 12369 12369
spec 12353 5 1760
refl 12369
law 12375
mp 12373 12374 12376
intro 12377
mp 12355 12372 12378
mp 12227 12379 1760
mp 12293 12351 12380
* 933 5
s 12382
= 951 12383
imp 12384 89
all 12385
imp 12386 89
* 1 12383
+ 12388 278
= 17 12389
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
imp 12387 12394
imp 12395 89
= 169 290
imp 12397 89
all 12398
imp 12399 89
imp 12400 10076
all 12401
all 12402
imp 12403 89
imp 12396 12404
imp 12405 89
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
* 704 112
s 12413
= 703 12414
imp 12415 89
all 12416
imp 12417 89
* 1 12414
+ 12419 127
= 5 12420
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
imp 12418 12425
imp 12426 89
= 127 7906
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
imp 7904 12432
imp 12433 89
= 112 7906
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
imp 7904 12439
imp 12440 89
imp 12434 12441
imp 12271 12442
all 12443
all 12444
imp 12445 89
imp 12427 12446
imp 12447 89
imp 12448 89
all 12449
imp 12297 562
imp 377 12451
all 12452
= 8 255
imp 12454 89
all 12455
imp 12456 89
imp 12457 640
imp 377 12458
all 12459
* 933 127
s 12461
= 169 12462
imp 12463 89
all 12464
imp 12465 89
* 1 12462
+ 12467 17
= 5 12468
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
imp 12466 12473
imp 12474 89
= 278 662
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 660 12480
imp 12481 89
imp 12482 676
imp 12400 12483
all 12484
all 12485
imp 12486 89
imp 12475 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
imp 412 12492
imp 12460 12493
imp 636 12494
imp 412 514
imp 377 12496
all 12497
= 5 12099
imp 12499 89
all 12500
imp 12501 89
imp 12502 89
imp 12097 12503
imp 12504 89
= 255 819
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
imp 817 12510
imp 12511 89
= 112 819
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
imp 817 12517
imp 12518 89
imp 12512 12519
imp 654 12520
all 12521
all 12522
imp 12523 89
imp 12505 12524
imp 12525 89
imp 12526 89
all 12527
imp 12528 89
imp 510 12529
imp 12498 12530
imp 506 12531
all 12532
spec 692 1 1760
spec 691 5 12534
spec 12533 112 12535
spec 12495 17 12536
mp 373 12537 1760
mp 12453 12538 1760
= 12237 17
imp 12540 89
all 12541
imp 12542 89
= 113 12236
imp 12544 89
all 12545
imp 12546 89
+ 262 127
= 128 12548
imp 12549 89
all 12550
imp 12551 89
+ 12548 1
= 12553 5
imp 12554 89
all 12555
imp 12556 89
imp 12557 764
imp 12552 12558
= 4687 17
imp 12560 89
all 12561
imp 12562 89
imp 108 12293
imp 12563 12564
all 12565
spec 125 17 1760
spec 12566 12222 12567
spec 12559 5 12568
+ 17 278
= 12570 12222
spec 12545 278 1760
+ 1 112
= 113 12573
spec 15 17 1760
spec 12574 278 12575
mp 12571 12572 12576
intro 12577
mp 12547 12569 12578
mp 12543 12579 1760
mp 117 12539 12580
= 934 953
imp 12582 89
all 12583
imp 12584 89
+ 958 255
= 17 12586
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
imp 12585 12591
imp 12592 89
= 169 288
imp 12594 89
all 12595
imp 12596 89
imp 11032 472
imp 12597 12598
all 12599
all 12600
imp 12601 89
imp 12593 12602
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
spec 12608 1 1760
imp 858 12441
imp 12271 12612
all 12613
all 12614
imp 12615 89
imp 12427 12616
imp 12617 89
spec 12407 17 1760
mp 12427 1760 1760
= 250 290
imp 12621 89
all 12622
imp 12623 89
= 278 7555
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
imp 7554 12629
imp 12630 89
= 127 7555
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
imp 7554 12636
imp 12637 89
imp 12631 12638
imp 12624 12639
= 278 819
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
imp 817 12645
imp 12646 89
imp 12512 12647
imp 12597 12648
all 12649
spec 12650 5 1760
spec 12640 1 12651
mp 12271 12652 1760
imp 8567 12631
imp 12624 12654
imp 11032 12512
imp 12597 12656
all 12657
spec 12658 5 1760
spec 12655 1 12659
mp 12271 12660 1760
mp 858 12661 1760
mp 12434 12653 12662
intro 12663
intro 12664
gen 12665
gen 12666
mp 12615 12620 12667
intro 12668
mp 12618 12619 12669
intro 12670
mp 12409 12611 12671
intro 12672
intro 12673
mp 12445 1760 1760
intro 12675
intro 12676
mp 12447 1760 12677
intro 12678
dne 12679
mp 12445 12674 12680
intro 12681
intro 12620
intro 12683
mp 12447 1760 12684
intro 12685
dne 12686
mp 12427 12682 12687
intro 12688
mp 12448 12689 1760
mp 12610 1760 12690
intro 12691
gen 12692
mp 12450 12581 12693
intro 12694
dne 12695
mp 12412 1760 12696
intro 12697
gen 12698
mp 12289 12381 12699
intro 12700
dne 12701
intro 12702
mp 12227 1760 1760
intro 12704
intro 12705
mp 12229 1760 12706
intro 12707
dne 12708
mp 12227 12703 12709
intro 12710
mp 12221 1760 1760
intro 12712
intro 12713
mp 12229 1760 12714
intro 12715
dne 12716
mp 12221 12711 12717
intro 12718
mp 12230 1760 1760
intro 12720
intro 12721
mp 12232 1760 12722
intro 12723
dne 12724
mp 12230 12719 12725
intro 12726
mp 377 1760 1760
intro 12728
intro 12729
mp 12232 1760 12730
intro 12731
dne 12732
mp 377 12727 12733
intro 12734
mp 12233 12735 1760
mp 12283 1760 12736
intro 12737
gen 12738
mp 12235 12252 12739
intro 12740
dne 12741
gen 12742
gen 12743
gen 12744
gen 12745
mp 843 12218 12746
intro 12747
= 169 127
imp 12749 89
all 12750
imp 12751 89
imp 826 12441
imp 12752 12753
all 12754
all 12755
imp 12756 89
all 12757
imp 12758 89
imp 412 12759
all 12760
= 25 17
imp 12762 89
all 12763
imp 12764 89
spec 12760 5 1760
spec 92 5 1760
mp 12765 12766 12767
intro 12768
= 169 702
imp 12770 89
all 12771
imp 12772 89
imp 12773 12753
all 12774
all 12775
imp 12776 89
all 12777
imp 12778 89
imp 569 12779
imp 12760 12780
all 12781
= 2 17
imp 12783 89
all 12784
imp 12785 89
= 169 0
imp 12787 89
all 12788
imp 12789 89
imp 12790 780
all 12791
all 12792
imp 12793 89
all 12794
imp 12795 89
imp 12786 12796
ind 12760
= 0 465
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
imp 454 12803
imp 12804 89
imp 7913 12805
imp 12790 12806
all 12807
all 12808
spec 12794 0 1760
= 169 17
imp 12811 89
all 12812
imp 12813 89
spec 181 5 1760
= 250 5
imp 12816 89
all 12817
imp 12818 89
imp 97 12819
imp 254 12820
= 703 17
imp 12822 89
all 12823
imp 12824 89
imp 108 8623
imp 12825 12826
all 12827
spec 125 6 1760
spec 12828 0 12829
spec 12821 5 12830
mp 12790 12831 1760
spec 97 5 1760
mp 12786 12832 12833
mp 12814 12815 12834
intro 12835
dne 12836
intro 12837
intro 12838
gen 12839
gen 12840
mp 12809 12810 12841
intro 12842
intro 12843
mp 12797 12798 12844
mp 412 1760 1760
= 169 704
imp 12847 89
all 12848
imp 12849 89
imp 858 676
imp 12850 12851
all 12852
all 12853
imp 12854 89
all 12855
imp 12856 89
imp 7562 89
all 12858
imp 826 89
all 12860
imp 12861 89
= 288 465
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
imp 454 12867
imp 12868 89
imp 12869 89
all 12870
imp 12871 89
all 12872
spec 482 278 1760
spec 12873 127 12874
spec 12862 5 12875
= 169 933
imp 12877 89
all 12878
imp 12879 89
imp 10075 12519
imp 12880 12881
all 12882
all 12883
imp 12884 89
all 12885
imp 12886 89
= 169 11191
imp 12888 89
all 12889
imp 12890 89
+ 11196 17
= 5 12892
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 12891 12897
imp 12898 89
imp 12647 12519
imp 811 12900
all 12901
all 12902
imp 12903 89
imp 12899 12904
imp 12905 89
imp 12906 89
all 12907
= 233 278
imp 12909 89
all 12910
imp 12911 89
= 59 255
imp 12913 89
all 12914
imp 12915 89
imp 12297 12916
imp 377 12917
all 12918
* 704 255
s 12920
= 169 12921
imp 12922 89
all 12923
imp 12924 89
* 1 12921
+ 12926 17
= 5 12927
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
imp 12925 12932
imp 12933 89
= 255 851
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
imp 849 12939
imp 12940 89
= 112 851
imp 12942 89
all 12943
imp 12944 89
imp 12945 89
imp 849 12946
imp 12947 89
imp 12941 12948
imp 12271 12949
all 12950
all 12951
imp 12952 89
imp 12934 12953
imp 12954 89
imp 12955 89
all 12956
imp 12957 89
imp 12297 12958
imp 12919 12959
imp 12912 12960
= 233 255
imp 12962 89
all 12963
imp 12964 89
= 59 262
imp 12966 89
all 12967
imp 12968 89
imp 412 12969
imp 377 12970
all 12971
= 5 10525
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
imp 10523 12977
imp 12978 89
= 262 10068
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
imp 10066 12984
imp 12985 89
= 112 10068
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
imp 10066 12991
imp 12992 89
imp 12986 12993
imp 654 12994
all 12995
all 12996
imp 12997 89
imp 12979 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
imp 12457 13003
imp 12972 13004
imp 12965 13005
all 13006
= 290 662
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
imp 660 13012
imp 13013 89
imp 13014 676
imp 654 13015
all 13016
all 13017
imp 13018 89
imp 650 13019
imp 13020 89
imp 13021 89
all 13022
imp 13023 89
imp 412 13024
imp 643 13025
imp 636 13026
all 13027
all 13028
spec 692 5 1760
spec 13029 112 13030
spec 13007 17 13031
spec 12961 1 13032
mp 506 13033 1760
= 8 262
imp 13035 89
all 13036
imp 13037 89
imp 13038 12916
imp 377 13039
spec 13040 1 1760
mp 377 13041 1760
= 128 255
imp 13043 89
all 13044
imp 13045 89
= 25 278
imp 13047 89
all 13048
imp 13049 89
imp 12293 108
imp 13050 13051
spec 125 1 1760
spec 124 112 13053
spec 13052 278 13054
mp 510 13055 1760
mp 13046 13056 1760
mp 12457 13042 13057
intro 13058
intro 13059
gen 13060
mp 517 13034 13061
= 3830 127
imp 13063 89
all 13064
imp 13065 89
= 25 290
imp 13067 89
all 13068
imp 13069 89
imp 12333 108
imp 13070 13071
spec 124 255 13053
spec 13072 112 13073
= 8 290
imp 13075 89
all 13076
imp 13077 89
imp 8424 13078
= 8 288
imp 13080 89
all 13081
imp 13082 89
imp 858 13083
all 13084
= 8 884
imp 13086 89
all 13087
imp 13088 89
imp 12071 13089
all 13090
all 13091
spec 697 255 1760
spec 13092 278 13093
spec 13085 17 13094
spec 13079 1 13095
mp 7562 13096 1760
mp 13038 13074 13097
mp 13066 13098 1760
mp 510 13062 13099
= 169 935
imp 13101 89
all 13102
imp 13103 89
imp 11032 12948
imp 13104 13105
all 13106
all 13107
imp 13108 89
all 13109
imp 13110 89
spec 13109 1 1760
imp 5892 89
= 250 262
imp 13114 89
all 13115
imp 13116 89
= 255 8761
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
imp 8760 13122
imp 13123 89
= 127 8761
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
imp 8760 13129
imp 13130 89
imp 13124 13131
imp 13117 13132
= 278 10068
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
imp 10066 13138
imp 13139 89
imp 12986 13140
imp 12400 13141
all 13142
spec 13143 5 1760
spec 13133 1 13144
mp 811 13145 1760
= 7 8094
imp 13147 89
all 13148
imp 13149 89
+ 8099 5
= 891 13151
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
imp 13150 13156
imp 13157 89
imp 13158 13124
imp 13117 13159
imp 11070 12986
imp 12400 13161
all 13162
spec 13163 5 1760
spec 13160 1 13164
mp 811 13165 1760
mp 10075 13166 1760
mp 12647 13146 13167
intro 13168
= 25 255
imp 13170 89
all 13171
imp 13172 89
imp 1406 12819
imp 121 13174
spec 210 5 1760
spec 13175 278 13176
= 250 6
imp 13178 89
all 13179
imp 13180 89
imp 13181 121
spec 400 5 1760
spec 13182 278 13183
mp 12880 13184 1760
mp 13173 13177 13185
mp 13113 13186 1760
mp 811 13169 13187
mp 12519 1760 13188
intro 13189
* 6 290
s 13191
= 169 13192
imp 13193 89
all 13194
imp 13195 89
* 1 13192
+ 13197 17
= 127 13198
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
imp 13196 13203
imp 13204 89
subst 1772 5 278 1760 2719
* 933 288
s 13207
= 7 13208
imp 13209 89
all 13210
imp 13211 89
* 1 13208
+ 13213 5
= 884 13214
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
imp 13212 13219
imp 13220 89
* 935 290
s 13222
= 7 13223
imp 13224 89
all 13225
imp 13226 89
* 1 13223
+ 13228 5
= 127 13229
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
imp 13227 13234
imp 13235 89
= 703 13208
imp 13237 89
all 13238
imp 13239 89
+ 13213 127
= 884 13241
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
imp 13240 13246
imp 13247 89
* 935 884
s 13249
= 951 13250
imp 13251 89
all 13252
imp 13253 89
* 1 13250
+ 13255 278
= 891 13256
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
imp 13254 13261
imp 13262 89
= 7 13250
imp 13264 89
all 13265
imp 13266 89
+ 13255 5
= 891 13268
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
imp 13267 13273
imp 13274 89
imp 13275 5889
imp 13263 13276
* 1353 891
s 13278
= 169 13279
imp 13280 89
all 13281
imp 13282 89
* 1 13279
+ 13284 17
= 889 13285
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
imp 13283 13290
imp 13291 89
= 7 13279
imp 13293 89
all 13294
imp 13295 89
+ 13284 5
= 889 13297
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
imp 13296 13302
imp 13303 89
imp 13304 104
imp 13292 13305
all 13306
* 249 889
s 13308
= 169 13309
imp 13310 89
all 13311
imp 13312 89
* 1 13309
+ 13314 17
= 1133 13315
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
imp 13313 13320
imp 13321 89
= 7 13309
imp 13323 89
all 13324
imp 13325 89
+ 13314 5
= 1133 13327
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
imp 13326 13332
imp 13333 89
imp 13334 104
imp 13322 13335
all 13336
all 13337
= 1131 605
imp 13339 89
all 13340
imp 13341 89
imp 13342 89
imp 604 13343
imp 13344 89
= 1131 280
imp 13346 89
all 13347
imp 13348 89
imp 13349 89
imp 277 13350
imp 13351 89
imp 13352 104
imp 13345 13353
all 13354
all 13355
all 13356
spec 759 288 1760
spec 13357 290 13358
spec 13338 278 13359
spec 13307 112 13360
spec 13277 1 13361
mp 13248 13362 1760
mp 13221 13363 1760
subst 13236 112 1 13364 1760
intro 13365
* 6 884
s 13367
= 169 13368
imp 13369 89
all 13370
imp 13371 89
* 1 13368
+ 13373 17
= 891 13374
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
imp 13372 13379
imp 13380 89
subst 6937 278 5 13206 6939
subst 13381 5 278 13382 1760
mp 13221 13366 13383
subst 13205 278 5 13206 13384
mp 12519 1760 13385
intro 13386
mp 13113 13190 13387
intro 13388
dne 13389
intro 13390
intro 13391
gen 13392
gen 13393
mp 12884 13112 13394
intro 13395
intro 13396
mp 12903 1760 1760
intro 13398
intro 13399
mp 12905 1760 13400
intro 13401
dne 13402
mp 12903 13397 13403
intro 13404
mp 12899 1760 1760
intro 13406
intro 13407
mp 12905 1760 13408
intro 13409
dne 13410
mp 12899 13405 13411
intro 13412
mp 12906 13413 1760
mp 13111 1760 13414
intro 13415
gen 13416
mp 12908 13100 13417
intro 13418
dne 13419
mp 12887 1760 13420
intro 13421
gen 13422
mp 12859 12876 13423
intro 13424
dne 13425
mp 12857 1760 13426
intro 13427
gen 13428
mp 12758 12846 13429
intro 13430
dne 13431
intro 13432
= 25 168
imp 13434 89
all 13435
imp 13436 89
imp 186 108
imp 13437 13438
spec 124 193 13053
spec 13439 17 13440
spec 102 1 1760
mp 102 13441 13442
mp 569 13443 1760
mp 412 13433 13444
intro 13445
intro 13446
gen 13447
mp 12782 12845 13448
mp 12761 12769 13449
intro 13450
intro 13451
intro 13452
gen 13453
gen 13454
gen 13455
gen 13456
mp 793 12748 13457
intro 13458
+ 613 5
= 13460 278
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
imp 277 13465
imp 13466 89
+ 613 17
= 13468 278
imp 13469 89
all 13470
imp 13471 89
imp 13472 89
imp 604 13473
imp 13474 89
= 250 11191
imp 13476 89
all 13477
imp 13478 89
* 11191 1
+ 13480 112
= 13481 255
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
imp 13479 13486
imp 13487 89
+ 13480 5
= 13489 255
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
imp 11195 13494
imp 13495 89
imp 13496 1405
imp 13488 13497
* 12921 1
+ 13499 17
= 13500 262
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
imp 12925 13505
imp 13506 89
= 7 12921
imp 13508 89
all 13509
imp 13510 89
+ 13499 5
= 13512 262
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
imp 13511 13517
imp 13518 89
imp 13519 104
imp 13507 13520
all 13521
= 728 290
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
imp 727 13527
imp 13528 89
= 436 290
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
imp 434 13534
imp 13535 89
imp 13536 104
imp 13529 13537
all 13538
all 13539
spec 747 127 1760
spec 13540 449 13541
spec 13522 5 13542
spec 13498 1 13543
imp 11204 13496
* 656 1
+ 13546 5
= 13547 262
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
imp 660 13552
imp 13553 89
imp 669 13554
all 13555
= 290 465
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
imp 454 13561
imp 13562 89
= 456 290
imp 13564 89
all 13565
imp 13566 89
imp 13567 89
imp 454 13568
imp 13569 89
imp 13563 13570
all 13571
all 13572
spec 752 127 1760
spec 13573 112 13574
spec 13556 17 13575
spec 13545 5 13576
mp 612 13577 1760
mp 13475 13544 13578
spec 13545 1 13576
mp 287 13580 1760
mp 13467 13579 13581
intro 13582
intro 13583
gen 13584
gen 13585
gen 13586
gen 13587
gen 13588
mp 760 13459 13589
intro 13590
mp 454 1760 1760
intro 13592
intro 13593
mp 471 1760 13594
intro 13595
dne 13596
mp 454 1760 13597
mp 469 1760 1760
intro 13599
intro 13600
mp 471 1760 13601
intro 13602
dne 13603
spec 13470 1 1760
* 273 5
+ 13606 17
= 13607 1
subst 7361 127 465 1760 7363
= 13607 42
= 613 279
spec 66 450 1760
spec 13611 1 13612
refl 456
law 13614
subst 13610 455 464 13613 13615
subst 13608 465 127 13609 13616
mp 457 13605 13617
intro 13618
mp 13472 1760 13619
intro 13620
gen 13621
mp 468 13604 13622
intro 13623
dne 13624
mp 460 13598 13625
intro 13626
intro 13627
gen 13628
gen 13629
gen 13630
gen 13631
mp 753 13591 13632
intro 13633
imp 714 89
all 13635
= 112 17
+ 709 17
= 710 13638
= 1741 12573
= 127 112
imp 13640 13641
= 4458 13
imp 13643 7067
all 13644
spec 46 112 1760
spec 13645 17 13646
spec 13642 709 13647
* 704 17
+ 13649 127
= 13650 1
* 704 1
+ 13652 112
+ 13649 112
= 13653 13654
imp 412 1405
imp 121 13656
spec 214 5 1760
spec 13657 1 13658
= 250 704
imp 13660 89
all 13661
imp 13662 89
= 703 933
imp 13664 89
all 13665
imp 13666 89
+ 12253 112
= 13668 255
+ 13652 127
= 13670 255
imp 13671 204
imp 13669 13672
imp 13667 13673
= 951 935
imp 13675 89
all 13676
imp 13677 89
+ 12382 127
= 13679 262
* 933 1
+ 13681 278
= 13682 262
imp 13683 204
imp 13680 13684
imp 13678 13685
all 13686
= 934 1353
imp 13688 89
all 13689
imp 13690 89
+ 952 278
= 13692 290
* 935 1
+ 13694 17
= 13695 290
imp 13696 204
imp 13693 13697
imp 13691 13698
all 13699
all 13700
= 703 1175
imp 13702 89
all 13703
imp 13704 89
+ 9421 112
= 13706 288
* 1353 1
+ 13708 17
= 13709 288
imp 13710 204
imp 13707 13711
imp 13705 13712
all 13713
all 13714
all 13715
= 710 884
= 713 884
imp 13718 204
imp 13717 13719
imp 708 13720
all 13721
all 13722
all 13723
all 13724
spec 722 278 1760
spec 13725 127 13726
spec 13716 17 13727
spec 13701 112 13728
spec 13687 1 13729
spec 13674 5 13730
mp 13663 13731 1760
mp 714 13732 1760
mp 711 13733 1760
mp 108 13659 13734
= 951 933
imp 13736 89
all 13737
imp 13738 89
= 13650 255
= 13653 255
imp 13741 412
imp 13740 13742
imp 13739 13743
= 934 935
imp 13745 89
all 13746
imp 13747 89
+ 12382 278
= 13749 262
+ 13681 127
= 13751 262
imp 13752 204
imp 13750 13753
imp 13748 13754
all 13755
= 1367 1353
imp 13757 89
all 13758
imp 13759 89
+ 952 255
= 13761 290
imp 13762 13697
imp 13760 13763
all 13764
all 13765
spec 13716 112 13727
spec 13766 17 13767
spec 13756 5 13768
spec 13744 1 13769
mp 708 13770 1760
mp 711 13771 1760
mp 714 13772 1760
mp 204 13735 13773
subst 1772 5 1 13774 2719
subst 4461 1 5 13775 4469
refl 13638
law 13777
subst 13655 5 1 13776 13778
= 1 13668
refl 713
law 13781
subst 13780 713 278 1760 13782
subst 7519 713 13638 13779 13783
subst 13651 278 13638 13784 1760
mp 13639 13648 13785
mp 13637 1760 13786
intro 13787
gen 13788
mp 13636 1760 13789
intro 13790
dne 13791
mp 37 1760 13792
intro 13793
gen 13794
mp 731 1760 13795
intro 13796
dne 13797
intro 13798
mp 739 1760 1760
intro 13800
intro 13801
mp 741 1760 13802
intro 13803
dne 13804
mp 739 13799 13805
intro 13806
mp 434 1760 1760
intro 13808
intro 13809
mp 741 1760 13810
intro 13811
dne 13812
mp 434 13807 13813
intro 13814
mp 742 13815 1760
intro 13816
mp 732 1760 1760
intro 13818
intro 13819
mp 734 1760 13820
intro 13821
dne 13822
mp 732 13817 13823
intro 13824
mp 727 1760 1760
intro 13826
intro 13827
mp 734 1760 13828
intro 13829
dne 13830
mp 727 13825 13831
intro 13832
mp 735 13833 1760
intro 13834
intro 13835
gen 13836
gen 13837
gen 13838
gen 13839
mp 748 13634 13840
intro 13841
s 13650
+ 13843 1
= 13844 13650
imp 13845 89
all 13846
imp 13847 89
spec 181 710 1760
+ 13668 1
= 13850 13650
imp 13851 89
all 13852
imp 13853 89
= 13844 13668
imp 13855 89
all 13856
imp 13857 89
* 933 112
+ 13859 278
s 13860
+ 13861 1
* 933 17
+ 13863 127
= 13862 13864
imp 13865 89
all 13866
imp 13867 89
+ 13864 1
= 13869 5
imp 13870 89
all 13871
imp 13872 89
= 13862 5
imp 13874 89
all 13875
imp 13876 89
imp 13873 13877
imp 13868 13878
* 935 127
+ 13880 255
s 13881
+ 13882 1
= 13883 17
imp 13884 89
all 13885
imp 13886 89
= 13883 5
imp 13888 89
all 13889
imp 13890 89
imp 108 13891
imp 13887 13892
all 13893
s 710
spec 125 13895 1760
spec 13894 713 13896
spec 13879 710 13897
+ 13649 704
+ 13899 1
= 13900 13668
imp 13901 89
all 13902
imp 13903 89
= 13844 13899
imp 13905 89
all 13906
imp 13907 89
+ 13859 933
= 13862 13909
imp 13910 89
all 13911
imp 13912 89
+ 13909 1
= 13914 5
imp 13915 89
all 13916
imp 13917 89
imp 13918 13877
imp 13913 13919
+ 709 702
spec 13894 13921 13896
spec 13920 713 13922
+ 13649 702
+ 13924 1
= 13925 13899
imp 13926 89
all 13927
imp 13928 89
= 13844 13924
imp 13930 89
all 13931
imp 13932 89
+ 13859 704
= 13862 13934
imp 13935 89
all 13936
imp 13937 89
+ 13934 1
= 13939 5
imp 13940 89
all 13941
imp 13942 89
imp 13943 13877
imp 13938 13944
+ 709 249
spec 13894 13946 13896
spec 13945 13921 13947
= 13895 13946
= 13843 1
imp 13950 13877
spec 110 13895 1760
spec 13951 13946 13952
= 1 13924
addS 709 112
law 13955
refl 13946
law 13957
subst 13954 13946 13895 13956 13958
mp 13949 13953 13959
mp 13933 13948 13960
+ 13649 1
= 13962 13649
imp 13963 89
all 13964
imp 13965 89
+ 13859 1
= 13967 13859
imp 13968 89
all 13969
imp 13970 89
+ 13859 5
= 13939 13972
imp 13973 89
all 13974
imp 13975 89
imp 8633 13976
imp 13971 13977
+ 13880 1
= 13979 13880
imp 13980 89
all 13981
imp 13982 89
+ 13880 17
+ 13984 1
+ 13880 5
= 13985 13986
imp 13987 89
all 13988
imp 13989 89
imp 108 13990
imp 13983 13991
all 13992
* 1353 278
+ 13994 1
= 13995 112
imp 13996 89
all 13997
imp 13998 89
+ 13994 17
+ 14000 1
= 14001 135
imp 14002 89
all 14003
imp 14004 89
imp 108 14005
imp 13999 14006
all 14007
all 14008
spec 144 709 1760
spec 14009 709 14010
spec 13993 249 14011
spec 13978 702 14012
spec 92 709 1760
mp 13966 14013 14014
mp 708 14015 1760
mp 13929 13961 14016
mp 13908 13923 14017
+ 12253 1
= 14019 13668
imp 14020 89
all 14021
imp 14022 89
= 13900 12253
imp 14024 89
all 14025
imp 14026 89
= 13914 13863
imp 14028 89
all 14029
imp 14030 89
+ 13863 1
= 14032 5
imp 14033 89
all 14034
imp 14035 89
imp 14036 13918
imp 14031 14037
+ 13880 935
+ 14039 1
= 14040 17
imp 14041 89
all 14042
imp 14043 89
= 14040 5
imp 14045 89
all 14046
imp 14047 89
imp 108 14048
imp 14044 14049
all 14050
spec 125 13921 1760
spec 14051 712 14052
spec 14038 713 14053
* 704 168
+ 14055 1
= 14056 12253
imp 14057 89
all 14058
imp 14059 89
= 13900 14055
imp 14061 89
all 14062
imp 14063 89
* 933 249
= 13914 14065
imp 14066 89
all 14067
imp 14068 89
+ 14065 1
= 14070 5
imp 14071 89
all 14072
imp 14073 89
imp 14074 13918
imp 14069 14075
* 702 6
spec 14051 14077 14052
spec 14076 712 14078
= 13921 14077
= 13899 1
imp 14081 13918
spec 110 13921 1760
spec 14082 14077 14083
= 1 14055
mulS 702 5
law 14086
refl 14077
law 14088
subst 14085 14077 13921 14087 14089
mp 14080 14084 14090
mp 14064 14079 14091
= 951 704
imp 14093 89
all 14094
imp 14095 89
= 934 933
imp 14097 89
all 14098
imp 14099 89
= 14070 12382
imp 14101 89
all 14102
imp 14103 89
imp 12819 14104
imp 14100 14105
= 1367 935
imp 14107 89
all 14108
imp 14109 89
* 935 17
+ 14111 1
= 14112 952
imp 14113 89
all 14114
imp 14115 89
imp 108 14116
imp 14110 14117
all 14118
= 1354 112
imp 14120 89
all 14121
imp 14122 89
* 1353 17
+ 14124 1
= 14125 148
imp 14126 89
all 14127
imp 14128 89
imp 108 14129
imp 14123 14130
all 14131
all 14132
spec 157 702 1760
spec 14133 702 14134
spec 14119 6 14135
spec 14106 1 14136
spec 92 702 1760
mp 14096 14137 14138
mp 186 14139 1760
mp 14060 14092 14140
mp 14027 14054 14141
= 713 713
spec 14021 17 1760
mp 14143 14144 13782
intro 14145
mp 14023 14142 14146
mp 13904 14018 14147
mp 13858 13898 14148
= 713 710
= 13668 1
imp 14151 13873
spec 110 713 1760
spec 14152 710 14153
= 1 13650
refl 710
law 14156
subst 14155 710 278 1760 14157
subst 14151 278 710 14158 1760
mp 14150 14154 14159
mp 13854 14149 14160
mp 13848 13849 14161
intro 14162
imp 204 89
spec 700 1 1760
spec 699 5 14165
mp 14164 14166 1760
mp 186 14163 14167
intro 14168
dne 14169
intro 14170
intro 14171
intro 14172
gen 14173
gen 14174
gen 14175
gen 14176
gen 14177
gen 14178
mp 723 13842 14179
intro 14180
imp 4461 89
spec 210 1 1760
spec 209 5 14183
imp 420 412
spec 206 5 1760
spec 14185 1 14186
mp 200 14187 1760
mp 204 14184 14188
imp 1405 121
spec 110 5 1760
spec 14190 1 14191
subst 4461 1 5 1760 4469
mp 104 14192 14193
mp 108 1760 14194
intro 14195
mp 14182 14189 14196
intro 14197
gen 14198
gen 14199
mp 701 14181 14200
intro 14201
+ 5 464
= 14203 127
spec 13048 464 1760
* 5 273
+ 17 14206
= 14207 1
= 25 42
spec 15 5 1760
spec 14209 464 14210
subst 14208 465 127 13609 14211
mp 14204 14205 14212
intro 14213
mp 13050 1760 14214
intro 14215
gen 14216
mp 468 13604 14217
intro 14218
dne 14219
intro 14220
gen 14221
gen 14222
gen 14223
gen 14224
mp 698 14202 14225
intro 14226
= 7 127
imp 14228 89
all 14229
imp 14230 89
* 11827 1
* 11191 17
s 14233
= 14232 14234
imp 14235 89
all 14236
imp 14237 89
imp 14231 14238
all 14239
imp 14240 89
all 14241
imp 204 514
imp 377 14243
all 14244
* 6 255
s 14246
* 14247 1
* 257 17
s 14249
= 14248 14250
imp 14251 89
all 14252
imp 14253 89
imp 569 14254
all 14255
imp 14256 89
all 14257
imp 14258 89
imp 14245 14259
imp 506 14260
spec 586 17 1760
spec 14261 5 14262
mp 636 14263 1760
mp 643 14264 1760
+ 11196 112
= 5 14266
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 13479 14271
imp 14272 89
imp 826 12519
imp 811 14274
all 14275
all 14276
imp 14277 89
imp 14273 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
s 13606
* 272 278
+ 14285 17
* 14284 14286
+ 278 14287
= 14288 605
imp 14289 89
all 14290
imp 14291 89
imp 14292 89
imp 604 14293
imp 14294 89
* 12921 112
s 14296
* 12920 262
+ 14298 127
* 14297 14299
+ 262 14300
= 14301 662
imp 14302 89
all 14303
imp 14304 89
imp 14305 89
imp 660 14306
imp 14307 89
imp 669 14308
imp 654 14309
all 14310
all 14311
imp 14312 89
imp 14295 14313
imp 14314 89
s 455
* 449 127
+ 14317 5
* 14316 14318
+ 127 14319
spec 14281 14320 1760
= 25 272
imp 14322 89
all 14323
imp 14324 89
imp 121 13181
spec 175 5 1760
spec 14326 449 14327
= 128 272
imp 14329 89
all 14330
imp 14331 89
= 25 127
imp 14333 89
all 14334
imp 14335 89
= 113 278
imp 14337 89
all 14338
imp 14339 89
imp 12293 121
imp 14340 14341
= 128 17
imp 14343 89
all 14344
imp 14345 89
imp 108 764
imp 14346 14347
all 14348
spec 125 5 1760
spec 14349 112 14350
spec 14342 449 14351
mp 14336 14352 1760
+ 4683 1
= 14354 272
imp 14355 89
all 14356
imp 14357 89
= 128 4683
imp 14359 89
all 14360
imp 14361 89
= 4687 3743
imp 14363 89
all 14364
imp 14365 89
+ 3743 1
= 14367 5
imp 14368 89
all 14369
imp 14370 89
imp 14371 12293
imp 14366 14372
= 3750 17
imp 14374 89
all 14375
imp 14376 89
imp 108 12304
imp 14377 14378
all 14379
spec 125 112 1760
spec 14380 218 14381
spec 14373 449 14382
= 112 218
imp 5889 12293
spec 110 112 1760
spec 14385 218 14386
= 1 4683
spec 56 112 1760
refl 218
law 14390
subst 14388 218 112 14389 14391
mp 14384 14387 14392
mp 14362 14383 14393
= 128 127
imp 14395 89
all 14396
imp 14397 89
= 233 249
imp 14399 89
all 14400
imp 14401 89
= 233 702
imp 14403 89
all 14404
imp 14405 89
= 14367 709
imp 14407 89
all 14408
imp 14409 89
imp 12293 14410
imp 14406 14411
= 233 704
imp 14413 89
all 14414
imp 14415 89
+ 7594 1
= 14417 12253
imp 14418 89
all 14419
imp 14420 89
imp 108 14421
imp 14416 14422
all 14423
= 14417 148
imp 14425 89
all 14426
imp 14427 89
imp 108 14428
imp 636 14429
all 14430
all 14431
spec 157 51 1760
spec 14432 168 14433
spec 14424 112 14434
spec 14412 112 14435
spec 368 17 1760
mp 14402 14436 14437
spec 92 112 1760
mp 14398 14438 14439
mp 14358 14394 14440
mp 14332 14353 14441
mp 14325 14328 14442
mp 604 1760 14443
* 1 14318
+ 14445 127
* 14446 450
+ 14447 5
= 14320 14448
spec 14290 14446 1760
s 613
* 14451 14286
+ 278 14452
* 1 14286
+ 14454 278
* 14455 273
+ 14456 17
= 14453 14457
s 13480
* 11190 255
+ 14460 5
* 14459 14461
+ 255 14462
* 1 14461
+ 14464 255
* 14465 11191
+ 14466 5
= 14463 14467
all 14468
s 13499
* 12920 17
+ 14471 5
* 14470 14472
+ 17 14473
* 1 14472
+ 14475 17
* 14476 12921
+ 14477 5
= 14474 14478
all 14479
all 14480
spec 599 449 1760
spec 14481 127 14482
spec 14469 5 14483
spec 14458 1 14484
mp 14449 14450 14485
intro 14486
mp 14292 14444 14487
intro 14488
mp 14295 1760 14489
= 13546 14300
imp 14491 89
all 14492
imp 14493 89
* 10519 1
= 14495 5
imp 14496 89
all 14497
imp 14498 89
+ 290 5
= 14500 10525
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
imp 10523 14505
imp 14506 89
imp 14499 14507
imp 10532 14508
+ 14460 112
* 14234 14510
= 169 12080
imp 14512 89
all 14513
imp 14514 89
+ 12085 17
= 288 14516
imp 14517 89
all 14518
imp 14519 89
imp 14520 89
imp 14515 14521
imp 14522 89
* 12080 1
= 14524 5
imp 14525 89
all 14526
imp 14527 89
+ 288 5
= 14529 14516
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
imp 14515 14534
imp 14535 89
imp 14528 14536
imp 14523 14537
all 14538
* 8199 1
= 14540 5
imp 14541 89
all 14542
imp 14543 89
= 3458 8205
imp 14545 89
all 14546
imp 14547 89
imp 14548 89
imp 8203 14549
imp 14550 89
imp 14544 14551
imp 8212 14552
all 14553
all 14554
+ 891 5
= 14556 605
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
imp 604 14561
imp 14562 89
imp 617 14563
imp 11547 14564
all 14565
all 14566
all 14567
spec 631 255 1760
spec 14568 278 14569
spec 14555 5 14570
spec 14539 1 14571
spec 14509 14511 14572
mp 669 14573 1760
= 13546 14297
imp 14575 89
all 14576
imp 14577 89
* 933 262
s 14579
* 14580 127
s 14581
= 14495 14582
imp 14583 89
all 14584
imp 14585 89
* 14582 5
= 14495 14587
imp 14588 89
all 14589
imp 14590 89
imp 14586 14591
= 14524 17
imp 14593 89
all 14594
imp 14595 89
= 14524 69
imp 14597 89
all 14598
imp 14599 89
imp 14596 14600
all 14601
spec 397 11827 1760
spec 14602 14234 14603
spec 14592 14510 14604
= 7 255
imp 14606 89
all 14607
imp 14608 89
* 11613 1
= 14610 14582
imp 14611 89
all 14612
imp 14613 89
imp 14609 14614
spec 14615 5 1760
mp 654 14616 1760
mp 14578 14605 14617
mp 14494 14574 14618
intro 14619
intro 14620
gen 14621
gen 14622
mp 14312 14490 14623
intro 14624
mp 14315 14321 14625
intro 14626
mp 14283 1760 14627
intro 14628
gen 14629
mp 14242 14265 14630
intro 14631
dne 14632
intro 14633
intro 14634
intro 14635
gen 14636
gen 14637
gen 14638
gen 14639
mp 693 14227 14640
intro 14641
mp 604 1760 1760
intro 14643
intro 14644
mp 611 1760 14645
intro 14646
dne 14647
mp 604 1760 14648
mp 609 1760 1760
intro 14650
intro 14651
mp 611 1760 14652
intro 14653
dne 14654
+ 255 17
= 14656 14266
imp 14657 89
all 14658
imp 14659 89
= 13480 17
imp 14661 89
all 14662
+ 262 112
+ 12926 127
= 14664 14665
imp 14666 89
all 14667
imp 14668 89
* 8 11191
+ 14670 112
= 14656 14671
spec 14667 8 1760
* 18 12921
+ 14674 127
= 12573 14675
* 5 11191
+ 14677 112
= 1 262
refl 255
law 14680
subst 14679 255 14678 1760 14681
* 17 12921
+ 14683 127
+ 14684 1
= 14685 14675
* 12921 5
= 1 14687
refl 13480
law 14689
subst 14688 13480 17 1760 14690
subst 3225 17 13480 14691 3233
+ 14684 14687
= 14693 1
* 127 278
* 1 14695
* 5 14695
* 5 278
+ 14698 112
+ 14697 14699
+ 5 14700
+ 3683 14701
+ 14696 14702
+ 1 14703
= 1 14675
= 14675 1
+ 14697 14698
+ 5 14707
+ 3683 14708
+ 14696 14709
+ 1 14710
+ 14711 112
* 278 255
* 5 14713
* 17 14713
+ 14715 1486
+ 17 14716
+ 1230 14717
+ 14714 14718
+ 5 14719
+ 14720 127
= 14721 1
+ 14710 112
+ 1 14723
+ 14719 127
+ 5 14725
= 14726 8
= 14725 1
+ 14709 112
+ 14696 14729
+ 14718 127
+ 14714 14731
+ 14714 1
= 14732 14733
= 14731 1
+ 14708 112
+ 3683 14736
+ 14717 127
+ 1230 14738
+ 1230 1
= 14739 14740
= 14738 1
+ 14707 112
+ 5 14743
+ 14716 127
+ 17 14745
= 14746 25
+ 14716 1
+ 1486 1
+ 14715 14749
= 14748 14750
* 255 262
* 112 14752
+ 14753 5
+ 14754 1
+ 14753 8
= 14755 14756
all 14757
spec 23 14697 1760
spec 14758 14698 14759
spec 14751 112 14760
refl 14744
law 14762
subst 14747 14743 14700 14761 14763
+ 14717 1
+ 17 14748
= 14765 14766
+ 112 8
= 159 14768
all 14769
spec 23 5 1760
spec 14770 14707 14771
spec 14767 112 14772
subst 14742 14744 14701 14764 14773
refl 14737
law 14775
subst 14741 14736 14701 14774 14776
+ 14718 1
+ 1230 14765
= 14778 14779
* 17 262
+ 14781 5
+ 14782 1
+ 14781 8
= 14783 14784
all 14785
spec 23 3683 1760
spec 14786 14708 14787
spec 14780 112 14788
subst 14735 14737 14702 14777 14789
refl 14730
law 14791
subst 14734 14729 14702 14790 14792
+ 14719 1
+ 14714 14778
= 14794 14795
* 17 14752
+ 14797 5
+ 14798 1
+ 14797 8
= 14799 14800
all 14801
spec 23 14696 1760
spec 14802 14709 14803
spec 14796 112 14804
subst 14728 14730 14703 14793 14805
refl 14724
law 14807
subst 14727 14723 14703 14806 14808
+ 14720 1
+ 5 14794
= 14810 14811
spec 23 1 1760
spec 22 14710 14813
spec 14812 112 14814
subst 14722 14724 14704 14809 14815
= 14675 1741
= 14674 1
+ 14695 278
+ 51 14819
* 13 14820
+ 5 17
+ 14713 255
+ 51 14823
* 14822 14824
= 14825 1
+ 14696 3683
+ 1 14827
+ 14828 14708
+ 14714 1230
+ 5 14830
+ 14831 14717
= 14832 1
+ 14827 14708
+ 1 14834
+ 14830 14717
+ 5 14836
= 14837 8
+ 14830 1
+ 14714 14740
= 14839 14840
spec 14802 3683 14803
spec 14841 14708 14842
refl 14835
law 14844
subst 14838 14834 14710 14843 14845
+ 14831 1
+ 5 14839
= 14847 14848
spec 22 14827 14813
spec 14849 14708 14850
subst 14833 14835 14711 14846 14851
* 1 14820
* 5 14820
+ 14853 14854
* 5 14824
* 17 14824
+ 14856 14857
= 14858 1
+ 14828 14854
+ 14831 14857
= 14861 14847
= 14857 1
* 5 51
* 5 14819
+ 14864 14865
* 17 51
* 17 14823
+ 14867 14868
= 14869 1
+ 5 14865
+ 17 14868
= 14872 25
+ 14713 1
* 17 14874
+ 14715 70
= 14875 14876
* 112 8
+ 148 386
= 14878 14879
all 14880
spec 74 5 1760
spec 14881 14695 14882
spec 14877 278 14883
refl 14871
law 14885
subst 14873 14865 14707 14884 14886
+ 1 14868
= 14869 14888
spec 53 5 1760
refl 14866
law 14891
subst 14889 14864 5 14890 14892
subst 14870 14871 14708 14887 14893
* 17 233
+ 14867 70
= 14895 14896
spec 14881 51 14882
spec 14897 14819 14898
subst 14863 14866 14708 14894 14899
refl 14860
law 14901
subst 14862 14854 14708 14900 14902
+ 1 14857
= 14858 14904
= 14856 1
* 1 14819
+ 52 14907
* 5 14823
+ 14864 14909
= 14910 1
+ 1 14907
+ 5 14909
= 14913 8
* 5 14874
+ 14714 59
= 14915 14916
spec 74 1 1760
spec 73 14695 14918
spec 14917 278 14919
refl 14912
law 14921
subst 14914 14907 14827 14920 14922
+ 1 14909
= 14910 14924
spec 53 1 1760
refl 14908
law 14927
subst 14925 52 1 14926 14928
subst 14911 14912 14828 14923 14929
* 5 233
+ 14864 59
= 14931 14932
spec 73 51 14918
spec 14933 14819 14934
subst 14906 14908 14828 14930 14935
refl 14855
law 14937
subst 14905 14853 14828 14936 14938
subst 14859 14860 14829 14903 14939
* 14822 1
+ 59 70
= 14941 14942
spec 80 1 1760
spec 79 5 14944
spec 14943 14820 14945
subst 14826 14855 14829 14940 14946
subst 14826 14829 14711 14852 14947
* 13 11191
* 14822 12921
= 14950 14941
= 12921 1
+ 14819 51
+ 14823 51
= 14954 1
+ 51 278
+ 14695 14956
+ 14713 233
+ 51 14874
= 14958 14959
+ 14752 8
+ 14752 1
+ 5 14962
= 14961 14963
all 14964
spec 34 14695 1760
spec 14965 51 14966
spec 14960 278 14967
+ 278 51
+ 14695 14969
+ 255 51
+ 14713 14971
= 14972 14874
spec 4392 51 4393
refl 14970
law 14975
subst 14973 14969 14956 14974 14976
+ 14823 1
+ 14713 3750
= 14978 14979
+ 14752 5
+ 14981 1
= 14982 14961
all 14983
spec 23 14695 1760
spec 14984 278 14985
spec 14980 51 14986
subst 14955 14970 14957 14977 14987
subst 14955 14957 14820 14968 14988
s 14819
= 1 14954
+ 14819 0
s 14992
+ 14823 0
s 14994
= 14995 193
add0 14819
law 14997
refl 14993
law 14999
subst 14996 14992 14819 14998 15000
addS 14819 0
law 15002
subst 14955 14993 14990 15001 15003
refl 14953
law 15005
subst 14991 14953 14990 15004 15006
= 12921 193
= 12920 1
+ 51 127
* 15010 278
* 14956 255
= 15012 1
+ 278 14695
spec 4392 14695 4393
+ 3743 14695
+ 3745 14713
+ 1 14713
= 15017 15018
refl 15016
law 15020
subst 15019 3743 278 3752 15021
* 14956 1
+ 55 1231
= 15023 15024
spec 3522 127 3523
spec 15025 278 15026
subst 15013 15016 15014 15022 15027
subst 15013 15014 14819 15015 15028
= 12920 1234
= 704 1
+ 127 51
= 4687 4458
spec 15 127 1760
spec 15033 51 15034
= 1 14969
= 14969 1
+ 127 0
s 15038
+ 278 0
s 15040
= 15041 193
add0 127
law 15043
refl 15039
law 15045
subst 15042 15038 127 15044 15046
addS 127 0
law 15048
subst 15037 15039 702 15047 15049
refl 15032
law 15051
subst 15036 15032 702 15050 15052
subst 15031 15032 15010 15035 15053
refl 11190
law 15055
subst 15030 702 15010 15054 15056
subst 15009 15011 14819 15029 15057
refl 11191
law 15059
subst 15008 11190 14819 15058 15060
subst 14952 14990 14953 15007 15061
subst 14952 14953 14820 14989 15062
refl 14949
law 15064
subst 14951 11191 14820 15063 15065
= 14674 12926
spec 14209 1 14210
refl 14670
law 15069
subst 15067 8 13 15068 15070
subst 14818 14949 14821 15066 15071
subst 14818 14821 14711 14948 15072
refl 14671
law 15074
subst 14817 14670 14711 15073 15075
subst 14706 14712 14704 14816 15076
subst 14705 14671 14704 15077 15075
+ 14701 14828
+ 1486 127
+ 14715 15080
+ 17 15081
+ 15082 14831
= 15083 1
+ 3683 14700
+ 14696 15085
+ 1 15086
+ 5 15087
+ 1230 15081
+ 14714 15089
+ 5 15090
+ 17 15091
= 15092 1
+ 5 15086
+ 1 15094
+ 17 15090
+ 5 15096
= 15097 8
= 15096 1
+ 5 15085
+ 14696 15100
+ 17 15089
+ 14714 15102
= 15103 14733
+ 17 14740
+ 1230 25
= 15105 15106
+ 5 113
= 14768 15108
all 15109
spec 34 5 1760
spec 15110 3683 15111
spec 15107 14700 15112
refl 15101
law 15114
subst 15104 15100 14702 15113 15115
+ 17 14733
+ 14714 25
= 15117 15118
spec 15110 14696 15111
spec 15119 15085 15120
subst 15099 15101 14703 15116 15121
refl 15095
law 15123
subst 15098 15094 14703 15122 15124
spec 15110 1 15111
spec 32 15086 15126
subst 15093 15095 14704 15125 15127
+ 14700 14828
+ 5 15129
+ 15081 14831
+ 17 15131
= 15132 25
= 15131 1
+ 3683 14699
+ 14696 15135
+ 1 15136
+ 14697 15137
+ 1230 15080
+ 14714 15139
+ 5 15140
+ 14715 15141
= 15142 1
+ 14697 15136
+ 1 15144
+ 14715 15140
+ 5 15146
= 15147 8
= 15146 1
+ 14697 15135
+ 14696 15150
+ 14715 15139
+ 14714 15152
= 15153 14733
+ 14715 14740
+ 14715 1
+ 1230 15156
= 15155 15157
+ 14753 1
+ 5 15159
= 14756 15160
all 15161
spec 34 14697 1760
spec 15162 3683 15163
spec 15158 14699 15164
refl 15151
law 15166
subst 15154 15150 15085 15165 15167
+ 14715 14733
+ 14714 15156
= 15169 15170
spec 15162 14696 15163
spec 15171 15135 15172
subst 15149 15151 15086 15168 15173
refl 15145
law 15175
subst 15148 15144 15086 15174 15176
+ 14715 8
+ 5 15156
= 15178 15179
spec 15162 1 15163
spec 15180 15136 15181
subst 15143 15145 15087 15177 15182
+ 14699 14828
+ 14697 15184
+ 15080 14831
+ 14715 15186
= 15187 15156
= 15186 1
+ 3683 112
+ 14696 15190
+ 1 15191
+ 14698 15192
+ 1230 127
+ 14714 15194
+ 5 15195
+ 1486 15196
= 15197 1
+ 14698 15191
+ 1 15199
+ 1486 15195
+ 5 15201
= 15202 8
= 15201 1
+ 14698 15190
+ 14696 15205
+ 1486 15194
+ 14714 15207
= 15208 14733
+ 1486 14740
+ 1230 14749
= 15210 15211
+ 5882 8
+ 5882 1
+ 5 15214
= 15213 15215
all 15216
spec 34 14698 1760
spec 15217 3683 15218
spec 15212 112 15219
refl 15206
law 15221
subst 15209 15205 15135 15220 15222
+ 1486 14733
+ 14714 14749
= 15224 15225
spec 15217 14696 15218
spec 15226 15190 15227
subst 15204 15206 15136 15223 15228
refl 15200
law 15230
subst 15203 15199 15136 15229 15231
+ 1486 8
+ 5 14749
= 15233 15234
spec 15217 1 15218
spec 15235 15191 15236
subst 15198 15200 15137 15232 15237
+ 112 14828
+ 14698 15239
+ 127 14831
+ 1486 15241
= 15242 14749
= 15241 1
+ 112 14827
+ 1 15245
+ 127 14830
+ 5 15247
= 15248 8
= 15247 1
+ 112 3683
+ 14696 15251
+ 127 1230
+ 14714 15253
= 15254 14733
= 128 1741
spec 15 112 1760
spec 15256 3683 15257
refl 15252
law 15259
subst 15255 15251 15190 15258 15260
+ 127 14733
+ 14714 128
= 15262 15263
+ 278 8
+ 5 4687
= 15265 15266
all 15267
spec 34 112 1760
spec 15268 14696 15269
spec 15264 3683 15270
subst 15250 15252 15191 15261 15271
refl 15246
law 15273
subst 15249 15245 15191 15272 15274
+ 127 8
+ 5 128
= 15276 15277
spec 15268 1 15269
spec 15278 14827 15279
subst 15244 15246 15192 15275 15280
refl 15240
law 15282
subst 15243 15239 15192 15281 15283
+ 15080 1
+ 1486 128
= 15285 15286
+ 5882 5
+ 15288 1
= 15289 15213
all 15290
spec 23 14698 1760
spec 15291 112 15292
spec 15287 14828 15293
subst 15189 15240 15193 15284 15294
subst 15189 15193 15137 15238 15295
refl 15185
law 15297
subst 15188 15184 15137 15296 15298
+ 15081 1
+ 14715 15285
= 15300 15301
spec 14758 14699 14759
spec 15302 14828 15303
subst 15134 15185 15138 15299 15304
subst 15134 15138 15087 15183 15305
refl 15130
law 15307
subst 15133 15129 15087 15306 15308
+ 15082 1
+ 17 15300
= 15310 15311
spec 14770 14700 14771
spec 15312 14828 15313
subst 15084 15130 15088 15309 15314
subst 15084 15088 14704 15128 15315
+ 14701 13480
+ 15082 14687
= 15318 15310
= 14687 1
* 14820 1
* 14824 5
= 15322 1
* 14819 1
+ 55 15324
* 14823 5
+ 234 15326
= 15327 1
+ 1 15324
+ 5 15326
= 15330 8
= 15326 1
* 14695 1
+ 15333 1231
* 14713 5
+ 15335 3401
= 15336 1
+ 14696 1231
+ 14714 3401
= 15339 14733
= 3369 1234
spec 66 278 1760
spec 15341 1 15342
refl 15338
law 15344
subst 15340 1231 3683 15343 15345
+ 1 3401
= 15336 15347
= 15335 1
* 127 3683
* 278 1230
= 15351 1
* 9395 278
* 14698 1
* 5 1231
= 15354 15355
spec 86 1 1760
spec 85 127 15357
spec 15356 278 15358
* 127 1
* 15360 278
* 278 5
* 15362 255
= 15363 1234
= 1231 3683
spec 66 127 1760
spec 15365 1 15366
refl 15361
law 15368
subst 15364 15360 9395 15367 15369
= 1 15363
* 15362 1
* 278 59
= 15372 15373
spec 3405 1 3406
spec 15374 278 15375
subst 15371 15361 15350 15376 15369
subst 15352 15361 15353 15370 15377
subst 15352 15353 14696 15359 15378
* 127 1231
* 278 3401
= 15381 1231
refl 15380
law 15383
subst 15382 1231 3683 15343 15384
* 14713 1
* 278 3369
= 15386 15387
spec 3405 278 3406
spec 15388 1 15389
subst 15349 15380 15350 15385 15390
subst 15349 15350 14696 15379 15391
refl 15334
law 15393
subst 15348 15333 14696 15392 15394
subst 15337 15338 14827 15346 15395
* 14823 1
+ 15386 3369
= 15397 15398
* 14981 1
* 14752 1
+ 15401 59
= 15400 15402
all 15403
spec 80 14695 1760
spec 15404 278 15405
spec 15399 1 15406
subst 15332 15334 14827 15396 15407
refl 15329
law 15409
subst 15331 15324 14827 15408 15410
+ 1 15326
= 15327 15412
spec 56 1 1760
refl 15325
law 15415
subst 15413 55 1 15414 15416
subst 15328 15329 14828 15411 15417
* 14824 1
+ 55 15397
= 15419 15420
spec 3522 14819 3523
spec 15421 1 15422
subst 15323 15325 14828 15418 15423
= 14687 64
subst 15425 11191 14820 15063 14690
subst 15320 15321 14828 15424 15426
refl 15317
law 15428
subst 15319 13480 14828 15427 15429
+ 1 14687
= 14693 15431
= 14684 1
= 14684 1741
= 14683 1
= 14683 70
refl 14677
law 15437
subst 15436 11191 14820 15063 15438
subst 15435 14854 14708 14900 15439
refl 14678
law 15441
subst 15434 14677 14708 15440 15442
subst 15433 14736 14701 14774 15443
+ 14678 13480
refl 15445
law 15446
subst 15432 14678 14701 15444 15447
subst 14694 15317 15079 15430 15448
subst 14694 15079 14704 15316 15449
subst 14694 14704 14671 15078 15450
subst 14686 13480 17 14692 15451
subst 14676 14678 255 14682 15452
mp 14672 14673 15453
intro 15454
mp 14669 1760 15455
intro 15456
gen 15457
mp 14663 1760 15458
intro 15459
dne 15460
mp 14660 1760 15461
intro 15462
gen 15463
mp 608 14655 15464
intro 15465
dne 15466
mp 622 14649 15467
intro 15468
intro 15469
intro 15470
gen 15471
gen 15472
gen 15473
gen 15474
gen 15475
mp 632 14642 15476
intro 15477
* 127 112
+ 15479 17
* 794 15480
+ 112 15481
= 15482 1
* 5 112
* 1 15484
* 17 112
* 1 15486
* 112 112
* 17 15488
* 1 15489
+ 17 15486
+ 5 15491
+ 15490 15492
+ 15487 15493
+ 15485 15494
+ 64 15495
* 5 15480
+ 15497 112
* 15498 702
+ 15499 17
= 1 15500
= 15500 1
+ 15490 15491
+ 15487 15503
+ 15485 15504
+ 64 15505
+ 15506 5
* 5 17
* 17 127
* 5 15509
* 112 127
* 5 15511
* 127 127
* 112 15513
* 5 15514
+ 112 15511
+ 15515 15516
+ 15512 15517
+ 15510 15518
+ 15508 15519
+ 15520 17
= 15521 1
+ 15505 5
+ 64 15523
+ 15519 17
+ 15508 15525
+ 15508 1
= 15526 15527
= 15525 1
+ 15504 5
+ 15485 15530
+ 15518 17
+ 15510 15532
+ 15510 1
= 15533 15534
= 15532 1
+ 15503 5
+ 15487 15537
+ 15517 17
+ 15512 15539
+ 15512 1
= 15540 15541
= 15539 1
+ 15491 5
+ 15490 15544
+ 15516 17
+ 15515 15546
+ 15515 1
= 15547 15548
= 15546 1
+ 5 15486
+ 17 15551
+ 112 25
+ 17 113
= 15553 15554
all 15278
spec 34 17 1760
spec 15556 5 15557
spec 15555 15486 15558
+ 15486 5
+ 17 15560
+ 15511 17
+ 112 15562
= 15563 113
+ 15511 1
+ 1 15511
= 15565 15566
spec 15 15486 1760
spec 15567 5 15568
refl 15561
law 15570
subst 15564 15560 15551 15569 15571
+ 15516 1
+ 112 15565
= 15573 15574
+ 12369 1
= 15576 15276
all 15577
spec 23 17 1760
spec 15578 15486 15579
spec 15575 5 15580
subst 15550 15561 15552 15572 15581
subst 15550 15552 15492 15559 15582
refl 15545
law 15584
subst 15549 15544 15492 15583 15585
+ 15517 1
+ 15515 15573
= 15587 15588
* 278 278
* 127 15590
* 17 15591
+ 15592 5
+ 15593 1
+ 15592 8
= 15594 15595
all 15596
spec 23 15490 1760
spec 15597 15491 15598
spec 15589 5 15599
subst 15543 15545 15493 15586 15600
refl 15538
law 15602
subst 15542 15537 15493 15601 15603
+ 15518 1
+ 15512 15587
= 15605 15606
* 17 14695
+ 15608 5
+ 15609 1
+ 15608 8
= 15610 15611
all 15612
spec 23 15487 1760
spec 15613 15503 15614
spec 15607 5 15615
subst 15536 15538 15494 15604 15616
refl 15531
law 15618
subst 15535 15530 15494 15617 15619
+ 15519 1
+ 15510 15605
= 15621 15622
* 112 278
* 17 15624
+ 15625 5
+ 15626 1
+ 15625 8
= 15627 15628
all 15629
spec 23 15485 1760
spec 15630 15504 15631
spec 15623 5 15632
subst 15529 15531 15495 15620 15633
refl 15524
law 15635
subst 15528 15523 15495 15634 15636
+ 15520 1
+ 15508 15621
= 15638 15639
+ 15560 1
+ 15486 8
= 15641 15642
all 15643
spec 23 64 1760
spec 15644 15505 15645
spec 15640 5 15646
subst 15522 15524 15496 15637 15647
= 15500 42
= 15499 1
+ 15487 17
+ 64 15651
+ 51 112
* 15652 15653
+ 15512 112
+ 15508 15655
* 15656 15010
= 15657 1
+ 64 15485
+ 15659 15504
+ 15508 15510
+ 15661 1
+ 15508 15534
= 15662 15663
spec 15644 15485 15645
spec 15664 15504 15665
* 64 15653
* 15651 15653
+ 15667 15668
* 15508 15010
* 15655 15010
+ 15670 15671
= 15672 1
+ 15659 15668
+ 15661 15671
= 15675 15662
= 15671 1
+ 15487 15490
+ 15678 15491
+ 15512 15515
+ 15680 1
+ 15512 15548
= 15681 15682
spec 15613 15490 15614
spec 15683 15491 15684
* 15487 15653
* 17 15653
+ 15686 15687
* 15512 15010
* 112 15010
+ 15689 15690
= 15691 1
+ 15678 15687
+ 15680 15690
= 15694 15681
= 15690 1
+ 14867 15486
* 112 51
+ 15698 15511
= 15699 15566
spec 53 17 1760
refl 15697
law 15702
subst 15700 14867 17 15701 15703
* 112 233
+ 15698 386
= 15705 15706
* 127 8
* 127 5
+ 15709 15360
= 15708 15710
all 15711
spec 74 17 1760
spec 15712 51 15713
spec 15707 112 15714
subst 15696 15697 15491 15704 15715
refl 15693
law 15717
subst 15695 15687 15491 15716 15718
+ 1 15690
= 15691 15720
= 15689 1
* 15487 51
* 15487 112
+ 15723 15724
* 15512 51
* 15512 127
+ 15726 15727
= 15728 1
+ 15487 15724
+ 15512 15727
= 15731 15541
= 15727 1
* 15486 112
* 1 15734
* 15511 127
* 5 15736
= 15737 59
* 15511 1
* 112 15360
= 15739 15740
* 15709 1
* 127 59
= 15742 15743
all 15744
spec 86 17 1760
spec 15745 112 15746
spec 15741 112 15747
refl 15735
law 15749
subst 15738 15734 15489 15748 15750
* 15512 1
* 5 15739
= 15752 15753
spec 85 15486 15357
spec 15754 112 15755
subst 15733 15735 15490 15751 15756
refl 15730
law 15758
subst 15732 15724 15490 15757 15759
+ 1 15727
= 15728 15761
spec 53 15487 1760
refl 15725
law 15764
subst 15762 15723 15487 15763 15765
subst 15729 15730 15678 15760 15766
* 15512 233
+ 15726 15752
= 15768 15769
* 15608 8
* 15608 5
* 15608 1
+ 15772 15773
= 15771 15774
all 15775
spec 74 15487 1760
spec 15776 51 15777
spec 15770 112 15778
subst 15722 15725 15678 15767 15779
refl 15688
law 15781
subst 15721 15686 15678 15780 15782
subst 15692 15693 15679 15719 15783
* 15655 1
+ 15752 386
= 15785 15786
* 15609 1
+ 15773 59
= 15788 15789
all 15790
spec 80 15487 1760
spec 15791 17 15792
spec 15787 15653 15793
subst 15677 15688 15679 15784 15794
subst 15677 15679 15504 15685 15795
refl 15674
law 15797
subst 15676 15668 15504 15796 15798
+ 1 15671
= 15672 15800
= 15670 1
* 64 51
* 64 112
+ 15803 15804
* 15508 51
* 15508 127
+ 15806 15807
= 15808 1
+ 64 15804
+ 15508 15807
= 15811 15527
* 15508 1
* 5 70
= 15813 15814
spec 85 5 15357
spec 15815 112 15816
refl 15810
law 15818
subst 15812 15804 15485 15817 15819
+ 1 15807
= 15808 15821
spec 53 64 1760
refl 15805
law 15824
subst 15822 15803 64 15823 15825
subst 15809 15810 15659 15820 15826
* 15508 233
+ 15806 15813
= 15828 15829
* 15486 8
* 15486 5
* 15486 1
+ 15832 15833
= 15831 15834
all 15835
spec 74 64 1760
spec 15836 51 15837
spec 15830 112 15838
subst 15802 15805 15659 15827 15839
refl 15669
law 15841
subst 15801 15667 15659 15840 15842
subst 15673 15674 15660 15799 15843
* 15656 1
+ 15813 15785
= 15845 15846
* 15560 1
+ 15833 59
= 15848 15849
all 15850
spec 80 64 1760
spec 15851 15651 15852
spec 15847 15653 15853
subst 15658 15669 15660 15844 15854
subst 15658 15660 15506 15666 15855
* 15652 249
* 15656 702
= 15858 15845
= 702 1
+ 112 51
spec 15256 51 15257
= 1 15032
= 15032 1
+ 112 0
s 15865
= 15039 193
add0 112
law 15868
refl 15866
law 15870
subst 15867 15865 112 15869 15871
addS 112 0
law 15873
subst 15864 15866 249 15872 15874
refl 15861
law 15876
subst 15863 15861 249 15875 15877
subst 15860 15861 15653 15862 15878
refl 15857
law 15880
subst 15859 249 15653 15879 15881
* 1 702
= 15499 15883
= 15498 1
+ 64 15487
+ 15886 17
+ 15508 15512
+ 15888 1
+ 15508 15541
= 15889 15890
spec 15644 15487 15645
spec 15891 17 15892
= 15498 12573
= 15497 1
* 1 15551
* 5 25
+ 15508 59
= 15897 15898
spec 73 5 14918
spec 15899 15486 15900
= 15497 59
= 15480 1
= 15480 42
= 15360 9395
spec 66 112 1760
spec 15905 17 15906
refl 589
law 15908
subst 15904 495 15486 15907 15909
subst 15903 15560 15551 15569 15910
refl 592
law 15912
subst 15902 589 15551 15911 15913
subst 15895 15896 15886 15901 15914
refl 593
law 15916
subst 15894 592 15886 15915 15917
subst 15885 15887 15652 15893 15918
refl 594
law 15920
subst 15884 593 15652 15919 15921
subst 15650 15857 15654 15882 15922
subst 15650 15654 15506 15856 15923
refl 595
law 15925
subst 15649 594 15506 15924 15926
subst 15502 15507 15496 15648 15927
subst 15501 595 15496 15928 15926
+ 15490 15551
+ 15487 15930
+ 15485 15931
+ 64 15932
+ 17 15933
+ 17 15511
+ 15515 15935
+ 15512 15936
+ 15510 15937
+ 15508 15938
+ 112 15939
= 15940 1
+ 17 15932
+ 64 15942
+ 112 15938
+ 15508 15944
= 15945 15527
= 15944 1
+ 17 15931
+ 15485 15948
+ 112 15937
+ 15510 15950
= 15951 15534
= 15950 1
+ 17 15930
+ 15487 15954
+ 112 15936
+ 15512 15956
= 15957 15541
= 15956 1
+ 15490 15552
+ 112 15935
+ 15515 15961
= 15962 15548
refl 15960
law 15964
subst 15963 15552 15492 15559 15965
+ 112 15548
+ 15515 113
= 15967 15968
spec 15556 15490 15557
spec 15969 15551 15970
subst 15959 15960 15493 15966 15971
refl 15955
law 15973
subst 15958 15954 15493 15972 15974
+ 112 15541
+ 15512 113
= 15976 15977
spec 15556 15487 15557
spec 15978 15930 15979
subst 15953 15955 15494 15975 15980
refl 15949
law 15982
subst 15952 15948 15494 15981 15983
+ 112 15534
+ 15510 113
= 15985 15986
spec 15556 15485 15557
spec 15987 15931 15988
subst 15947 15949 15495 15984 15989
refl 15943
law 15991
subst 15946 15942 15495 15990 15992
+ 112 15527
+ 15508 113
= 15994 15995
spec 15556 64 15557
spec 15996 15932 15997
subst 15941 15943 15496 15993 15998
= 15482 113
= 15481 1
* 1 112
+ 1 16002
+ 51 16003
* 16004 15551
+ 5 9392
+ 51 16006
* 16007 15935
= 16008 1
+ 15485 15678
+ 64 16010
+ 15551 16011
+ 15510 15680
+ 15508 16013
+ 15935 16014
= 16015 1
+ 15490 15486
+ 15487 16017
+ 15485 16018
+ 64 16019
+ 5 16020
+ 15515 15511
+ 15512 16022
+ 15510 16023
+ 15508 16024
+ 17 16025
= 16026 1
+ 5 16019
+ 64 16028
+ 17 16024
+ 15508 16030
= 16031 15527
= 16030 1
+ 5 16018
+ 15485 16034
+ 17 16023
+ 15510 16036
= 16037 15534
= 16036 1
+ 5 16017
+ 15487 16040
+ 17 16022
+ 15512 16042
= 16043 15541
+ 17 15548
+ 15515 25
= 16045 16046
spec 15110 15490 15111
spec 16047 15486 16048
refl 16041
law 16050
subst 16044 16040 15930 16049 16051
+ 17 15541
+ 15512 25
= 16053 16054
spec 15110 15487 15111
spec 16055 16017 16056
subst 16039 16041 15931 16052 16057
refl 16035
law 16059
subst 16038 16034 15931 16058 16060
+ 17 15534
+ 15510 25
= 16062 16063
spec 15110 15485 15111
spec 16064 16018 16065
subst 16033 16035 15932 16061 16066
refl 16029
law 16068
subst 16032 16028 15932 16067 16069
+ 17 15527
+ 15508 25
= 16071 16072
spec 15110 64 15111
spec 16073 16019 16074
subst 16027 16029 15933 16070 16075
+ 15486 16011
+ 5 16077
+ 15511 16014
+ 17 16079
= 16080 25
= 16079 1
+ 15486 16010
+ 64 16083
+ 15511 16013
+ 15508 16085
= 16086 15527
= 16085 1
+ 15486 15678
+ 15485 16089
+ 15511 15680
+ 15510 16091
= 16092 15534
= 16091 1
+ 15486 15490
+ 15487 16095
+ 15511 15515
+ 15512 16097
= 16098 15541
spec 15567 15490 15568
refl 16096
law 16101
subst 16099 16095 16017 16100 16102
+ 15511 15541
+ 15512 15565
= 16104 16105
+ 14695 8
+ 14695 1
+ 5 16108
= 16107 16109
all 16110
spec 34 15486 1760
spec 16111 15487 16112
spec 16106 15490 16113
subst 16094 16096 16018 16103 16114
refl 16090
law 16116
subst 16093 16089 16018 16115 16117
+ 15511 15534
+ 15510 15565
= 16119 16120
spec 16111 15485 16112
spec 16121 15678 16122
subst 16088 16090 16019 16118 16123
refl 16084
law 16125
subst 16087 16083 16019 16124 16126
+ 15511 15527
+ 15508 15565
= 16128 16129
spec 16111 64 16112
spec 16130 16010 16131
subst 16082 16084 16020 16127 16132
refl 16078
law 16134
subst 16081 16077 16020 16133 16135
+ 15935 1
+ 17 15565
= 16137 16138
spec 14770 15486 14771
spec 16139 16011 16140
subst 16016 16078 16021 16136 16141
subst 16016 16021 15933 16076 16142
* 51 15551
* 16003 15551
+ 16144 16145
* 51 15935
* 16006 15935
+ 16147 16148
= 16149 1
+ 15551 16145
+ 15935 16148
= 16152 16137
= 16148 1
+ 15485 15490
+ 15886 16155
+ 15510 15515
+ 15888 16157
= 16158 1
+ 15487 16155
+ 64 16160
+ 15512 16157
+ 15508 16162
= 16163 15527
+ 15512 15534
+ 15510 15541
= 16165 16166
+ 15608 1
+ 5 16168
= 15611 16169
all 16170
spec 34 15487 1760
spec 16171 15485 16172
spec 16167 15490 16173
refl 16161
law 16175
subst 16164 16160 16010 16174 16176
spec 15891 16155 15892
subst 16159 16161 16011 16177 16178
* 16002 15551
+ 15896 16180
* 5 15935
* 9392 15935
+ 16182 16183
= 16184 1
+ 15886 16180
+ 15888 16183
= 16187 15889
= 16183 1
* 16002 5
* 16002 15486
+ 16190 16191
* 9392 17
* 9392 15511
+ 16193 16194
= 16195 1
+ 15485 16191
+ 15510 16194
= 16198 15534
= 16194 1
* 112 15486
* 1 16201
* 127 15511
* 5 16203
= 16204 59
= 16203 1
* 495 112
* 15479 127
= 16208 9395
refl 16207
law 16210
subst 16209 495 15486 15907 16211
= 1 16208
* 15479 1
* 127 386
= 16214 16215
all 15374
spec 86 112 1760
spec 16217 17 16218
spec 16216 112 16219
subst 16213 16207 16201 16220 16211
subst 16206 16207 15734 16212 16221
subst 16206 15734 15489 15748 16222
refl 16202
law 16224
subst 16205 16201 15489 16223 16225
* 9392 1
* 5 15360
= 16227 16228
spec 85 112 15357
spec 16229 15486 16230
subst 16200 16202 15490 16226 16231
refl 16197
law 16233
subst 16199 16191 15490 16232 16234
+ 1 16194
= 16195 16236
= 16193 1
* 1 148
* 5 146
= 16240 59
spec 15905 5 15906
refl 16239
law 16243
subst 16241 148 15484 16242 16244
spec 16229 5 16230
subst 16238 16239 15485 16245 16246
refl 16192
law 16248
subst 16237 16190 15485 16247 16249
subst 16196 16197 16155 16235 16250
* 9392 25
+ 16193 16227
= 16252 16253
* 17 278
* 16255 8
* 16255 5
* 16255 1
+ 16257 16258
= 16256 16259
all 16260
spec 74 16002 1760
spec 16261 5 16262
spec 16254 15486 16263
subst 16189 16192 16155 16251 16264
refl 16186
law 16266
subst 16188 16180 16155 16265 16267
+ 1 16183
= 16184 16269
refl 16181
law 16271
subst 16270 15896 15886 15901 16272
subst 16185 16186 16156 16268 16273
* 16006 1
+ 59 16227
= 16275 16276
spec 79 16002 14944
spec 16277 15551 16278
subst 16154 16181 16156 16274 16279
subst 16154 16156 16011 16179 16280
refl 16151
law 16282
subst 16153 16145 16011 16281 16283
+ 1 16148
= 16149 16285
= 16147 1
* 51 15486
+ 234 16288
* 51 15511
+ 7594 16290
= 16291 1
+ 5 16288
+ 17 16290
= 16294 25
spec 56 15486 1760
refl 16293
law 16297
subst 16295 16288 15486 16296 16298
+ 1 16290
= 16291 16300
spec 56 5 1760
refl 16289
law 16303
subst 16301 234 5 16302 16304
subst 16292 16293 15551 16299 16305
* 51 25
+ 7594 55
= 16307 16308
* 51 8
+ 234 55
= 16310 16311
all 16312
spec 74 51 1760
spec 16313 5 16314
spec 16309 15486 16315
subst 16287 16289 15551 16306 16316
refl 16146
law 16318
subst 16286 16144 15551 16317 16319
subst 16150 16151 16012 16284 16320
* 16007 1
+ 55 16275
= 16322 16323
spec 3522 16003 3523
spec 16324 15551 16325
subst 16009 16146 16012 16321 16326
subst 16009 16012 15933 16143 16327
* 16004 589
* 16007 15480
= 16330 16322
refl 16329
law 16332
subst 16331 589 15551 15911 16333
* 1 15480
= 15481 16335
= 794 1
+ 16003 51
+ 16006 51
= 16339 1
+ 51 16002
+ 1 16341
+ 5 233
+ 51 8
= 16343 16344
spec 34 1 1760
spec 33 51 16346
spec 16345 16002 16347
+ 16002 51
+ 1 16349
+ 9392 51
+ 5 16351
= 16352 8
+ 9392 1
+ 1 9392
= 16354 16355
spec 15 16002 1760
spec 16356 51 16357
refl 16350
law 16359
subst 16353 16349 16341 16358 16360
+ 16006 1
+ 5 16354
= 16362 16363
spec 22 16002 14813
spec 16364 51 16365
subst 16340 16350 16342 16361 16366
subst 16340 16342 16004 16348 16367
s 16003
= 1 16339
+ 16003 0
s 16371
+ 16006 0
s 16373
= 16374 193
add0 16003
law 16376
refl 16372
law 16378
subst 16375 16371 16003 16377 16379
addS 16003 0
law 16381
subst 16340 16372 16369 16380 16382
refl 16338
law 16384
subst 16370 16338 16369 16383 16385
= 794 193
= 709 1
* 15653 1
* 15010 5
= 16390 1
+ 55 386
+ 234 15709
= 16393 1
+ 1 386
+ 5 15709
= 16396 8
spec 15905 1 15906
refl 16395
law 16399
subst 16397 386 16002 16398 16400
+ 1 15709
= 16393 16402
refl 16392
law 16404
subst 16403 55 1 15414 16405
subst 16394 16395 16003 16401 16406
* 15010 1
+ 55 15360
= 16408 16409
spec 3522 112 3523
spec 16410 1 16411
subst 16391 16392 16003 16407 16412
= 709 64
refl 435
law 16415
subst 16414 249 15653 15879 16416
subst 16388 16389 16003 16413 16417
refl 588
law 16419
subst 16387 435 16003 16418 16420
subst 16337 16369 16338 16386 16421
subst 16337 16338 16004 16368 16422
refl 590
law 16424
subst 16336 588 16004 16423 16425
subst 16001 16329 16005 16334 16426
subst 16001 16005 15933 16328 16427
refl 591
law 16429
subst 16000 590 15933 16428 16430
subst 15483 15934 15496 15999 16431
subst 15483 15496 595 15929 16432
gen 16433
gen 16434
gen 16435
gen 16436
mp 600 15478 16437
intro 16438
imp 569 14238
all 16440
imp 16441 89
all 16442
imp 16443 89
imp 204 16444
all 16445
spec 16445 1 1760
spec 92 1 1760
mp 92 16447 16448
intro 16449
imp 434 14238
all 16451
imp 16452 89
all 16453
imp 16454 89
imp 525 16455
imp 16445 16456
all 16457
= 7 0
imp 16459 89
all 16460
imp 16461 89
imp 16462 578
all 16463
imp 16464 89
all 16465
imp 16466 89
imp 97 16467
ind 16445
* 6 112
s 16470
* 16471 1
* 450 0
s 16473
= 16472 16474
imp 16475 89
all 16476
imp 16477 89
imp 16462 16478
all 16479
spec 16465 0 1760
spec 181 1 1760
imp 97 186
imp 12790 16483
= 250 17
imp 16485 89
all 16486
imp 16487 89
imp 108 12819
imp 16488 16489
all 16490
spec 125 193 1760
spec 16491 0 16492
spec 16484 1 16493
mp 16462 16494 1760
spec 97 1 1760
mp 97 16495 16496
mp 180 16482 16497
intro 16498
dne 16499
intro 16500
gen 16501
mp 16480 16481 16502
intro 16503
intro 16504
mp 16468 16469 16505
spec 13439 5 13440
mp 102 16507 13442
mp 525 16508 1760
mp 204 1760 16509
= 7 702
imp 16511 89
all 16512
imp 16513 89
* 12921 17
s 16515
= 14248 16516
imp 16517 89
all 16518
imp 16519 89
imp 16514 16520
all 16521
imp 16522 89
all 16523
imp 16524 89
* 530 5
= 16526 14459
imp 16527 89
all 16528
imp 16529 89
imp 16530 89
all 16531
= 113 112
imp 16533 89
all 16534
imp 16535 89
* 656 5
= 16537 14470
imp 16538 89
all 16539
imp 16540 89
imp 16541 89
all 16542
imp 16543 89
imp 14231 16544
imp 14398 16545
imp 12919 16546
imp 12912 16547
imp 12457 12969
imp 377 16549
all 16550
* 813 5
s 14495
= 16552 16553
imp 16554 89
all 16555
imp 16556 89
imp 16557 89
all 16558
imp 16559 89
imp 525 16560
imp 13050 16561
imp 16551 16562
imp 12965 16563
all 16564
= 233 262
imp 16566 89
all 16567
imp 16568 89
= 59 290
imp 16570 89
all 16571
imp 16572 89
imp 510 16573
imp 377 16574
all 16575
* 845 5
* 8312 1
s 16578
= 16577 16579
imp 16580 89
all 16581
imp 16582 89
imp 16583 89
all 16584
imp 16585 89
imp 525 16586
imp 521 16587
imp 16576 16588
imp 16569 16589
all 16590
all 16591
spec 546 112 1760
spec 16592 17 16593
spec 16565 17 16594
spec 16548 5 16595
mp 506 16596 1760
mp 517 16597 1760
spec 92 17 1760
mp 16536 16598 16599
mp 866 16600 1760
= 7 704
imp 16602 89
all 16603
imp 16604 89
* 14580 17
s 16606
= 14610 16607
imp 16608 89
all 16609
imp 16610 89
imp 16605 16611
all 16612
imp 16613 89
all 16614
imp 16615 89
= 7 933
imp 16617 89
all 16618
imp 16619 89
* 13192 1
* 13223 17
s 16622
= 16621 16623
imp 16624 89
all 16625
imp 16626 89
imp 16620 16627
all 16628
imp 16629 89
all 16630
imp 16631 89
* 127 16607
+ 16633 17
* 14580 16634
s 16635
= 14610 16636
imp 16637 89
all 16638
imp 16639 89
imp 16605 16640
all 16641
* 17 14459
+ 16643 1
spec 16630 16644 1760
* 845 1
= 16646 5
imp 16647 89
all 16648
imp 16649 89
s 14687
* 14297 16651
* 112 16651
+ 16653 5
* 12921 16654
s 16655
= 1 16636
* 14580 1
s 16658
* 127 16659
+ 16660 1
* 14580 16661
s 16662
* 14582 16659
= 16663 16664
* 13223 1
s 16666
* 5 16667
+ 16668 1
* 13223 16669
s 16670
* 13223 5
s 16672
* 16673 16667
= 16671 16674
all 16675
spec 557 12921 1760
spec 16676 112 16677
spec 16665 5 16678
refl 16656
law 16680
subst 16657 16656 16652 16679 16681
* 14582 16607
= 14610 16683
imp 16684 89
all 16685
imp 16686 89
* 13223 278
s 16688
= 16646 16689
imp 16690 89
all 16691
imp 16692 89
* 16689 5
= 16646 16694
imp 16695 89
all 16696
imp 16697 89
imp 16693 16698
= 14540 17
imp 16700 89
all 16701
imp 16702 89
= 14540 69
imp 16704 89
all 16705
imp 16706 89
imp 16703 16707
all 16708
* 193 255
s 16710
spec 397 16711 1760
spec 16709 14297 16712
spec 16699 16651 16713
= 7 278
imp 16715 89
all 16716
imp 16717 89
= 16621 16689
imp 16719 89
all 16720
imp 16721 89
imp 14609 16722
spec 16723 1 1760
spec 209 127 14183
spec 400 1 1760
spec 399 127 16726
mp 16605 16727 1760
mp 12297 16725 16728
mp 5893 16729 1760
mp 16718 16724 16730
mp 14614 16714 16731
mp 16687 1760 16732
intro 16733
* 13223 112
s 16735
* 16689 16736
= 16621 16737
imp 16738 89
all 16739
imp 16740 89
subst 4461 1 127 1760 4469
* 933 290
s 16743
* 16744 1
= 16745 5
imp 16746 89
all 16747
imp 16748 89
* 16651 14297
= 1 16683
* 14582 1
* 1 14582
= 16752 16753
spec 66 14297 1760
spec 16754 16651 16755
refl 16652
law 16757
subst 16751 16652 16750 16756 16758
* 12149 1
= 16760 16607
imp 16761 89
all 16762
imp 16763 89
= 16745 16736
imp 16765 89
all 16766
imp 16767 89
* 16736 5
= 16745 16769
imp 16770 89
all 16771
imp 16772 89
imp 16768 16773
* 935 288
s 16775
* 16776 1
= 16777 17
imp 16778 89
all 16779
imp 16780 89
= 16777 69
imp 16782 89
all 16783
imp 16784 89
imp 16781 16785
all 16786
spec 397 12120 1760
spec 16787 16651 16788
spec 16774 14297 16789
* 12120 17
= 16791 16651
spec 16762 17 1760
mp 16792 16793 1760
intro 16794
mp 16764 16790 16795
subst 16749 16750 16652 16759 16796
subst 16741 127 1 16742 16797
mp 16687 1760 16798
intro 16799
mp 5893 16734 16800
intro 16801
dne 16802
subst 16650 16652 16656 16682 16803
intro 16804
gen 16805
mp 16642 16645 16806
intro 16807
mp 16632 1760 16808
intro 16809
gen 16810
mp 16529 1760 16811
intro 16812
dne 16813
mp 16616 1760 16814
intro 16815
gen 16816
mp 16532 16601 16817
intro 16818
dne 16819
mp 16525 1760 16820
intro 16821
gen 16822
mp 16443 16510 16823
intro 16824
dne 16825
intro 16826
intro 16827
gen 16828
mp 16458 16506 16829
mp 16446 16450 16830
intro 16831
intro 16832
gen 16833
gen 16834
mp 587 16439 16835
intro 16836
s 148
* 17 16838
+ 16839 5
* 112 16840
s 16841
= 16842 1
* 17 17
* 5 16844
* 1 16845
* 1 17
+ 16847 15508
+ 16846 16848
+ 51 16849
s 495
* 16851 16838
= 1 16852
= 16852 1
+ 51 15508
+ 51 16847
* 16855 16856
+ 51 15486
+ 51 15484
* 16858 16859
= 16860 1
+ 16846 15508
+ 16856 16862
* 5 15489
+ 16864 15486
+ 16859 16865
= 16866 1
+ 16847 16862
+ 51 16868
+ 15484 16865
+ 51 16870
= 16871 233
+ 16864 1
+ 15484 16873
+ 15484 1
+ 16864 16875
= 16874 16876
+ 15509 8
+ 15509 1
+ 5 16879
= 16878 16880
all 16881
spec 34 16847 1760
spec 16882 16846 16883
spec 16877 15508 16884
refl 16869
law 16886
subst 16872 16868 16849 16885 16887
+ 16859 1
+ 51 16875
= 16889 16890
+ 3518 1
= 16892 16344
all 16893
spec 23 51 1760
spec 16894 16847 16895
spec 16891 16862 16896
subst 16867 16869 16850 16888 16897
* 51 16856
* 15508 16856
+ 16899 16900
* 51 16859
* 15486 16859
+ 16902 16903
= 16904 1
+ 16856 16900
+ 16859 16903
= 16907 16889
= 16903 1
+ 15508 16846
+ 15486 1
+ 1 15486
= 16911 16912
spec 15 15508 1760
spec 16913 16846 16914
* 15508 16847
+ 15806 16916
* 15486 51
* 15486 15484
+ 16918 16919
= 16920 1
+ 15508 16916
+ 15486 16919
= 16923 16911
= 16919 1
* 1 16844
* 5 16926
* 5 15488
* 17 16928
= 16929 1
* 64 16844
spec 15815 16844 15816
* 59 16844
* 69 15488
* 1 15488
= 16934 16935
= 70 16847
spec 66 5 1760
spec 16937 1 16938
refl 16933
law 16940
subst 16936 59 64 16939 16941
= 1 16934
* 148 1
* 112 59
= 16944 16945
all 16946
spec 86 5 1760
spec 16947 1 16948
spec 84 16844 16949
subst 16943 16933 16927 16950 16941
subst 16930 16933 16931 16942 16951
subst 16930 16931 16846 16932 16952
* 17 16847
* 5 16954
* 112 15484
* 17 16956
= 16957 70
= 16956 1
* 16847 17
* 15484 1
* 5 386
= 16961 16962
spec 85 17 15357
spec 16963 17 16964
* 70 17
* 148 112
= 16967 16002
= 386 16002
spec 66 17 1760
spec 16969 1 16970
refl 16966
law 16972
subst 16968 70 16847 16971 16973
= 1 16967
spec 15745 1 15746
spec 16946 17 16976
subst 16975 16966 16954 16977 16973
subst 16959 16966 16960 16974 16978
subst 16959 16960 16926 16965 16979
refl 16955
law 16981
subst 16958 16954 16926 16980 16982
* 17 386
= 15833 16984
spec 16947 17 16948
spec 16985 16847 16986
subst 16925 16955 16927 16983 16987
subst 16925 16927 16846 16953 16988
refl 16922
law 16990
subst 16924 16916 16846 16989 16991
+ 1 16919
= 16920 16993
spec 53 15508 1760
refl 16917
law 16996
subst 16994 15806 15508 16995 16997
subst 16921 16922 16910 16992 16998
* 15486 233
+ 16918 15833
= 17000 17001
* 15511 8
* 15511 5
+ 17004 15739
= 17003 17005
all 17006
spec 74 15508 1760
spec 17007 51 17008
spec 17002 16847 17009
subst 16909 16917 16910 16999 17010
subst 16909 16910 16862 16915 17011
refl 16906
law 17013
subst 16908 16900 16862 17012 17014
+ 1 16903
= 16904 17016
= 16902 1
* 51 51
* 51 16847
+ 17019 17020
* 51 15484
+ 17019 17022
= 17023 1
+ 51 17020
+ 51 17022
= 17026 233
spec 56 16847 1760
refl 17025
law 17029
subst 17027 17020 16847 17028 17030
+ 1 17022
= 17023 17032
spec 56 51 1760
refl 17021
law 17035
subst 17033 17019 51 17034 17036
subst 17024 17025 16856 17031 17037
* 51 233
+ 17019 55
= 17039 17040
spec 16313 51 16314
spec 17041 16847 17042
subst 17018 17021 16856 17038 17043
refl 16901
law 17045
subst 17017 16899 16856 17044 17046
subst 16905 16906 16863 17015 17047
* 16858 1
+ 55 15833
= 17049 17050
spec 3522 15508 3523
spec 17051 16856 17052
subst 16861 16901 16863 17048 17053
subst 16861 16863 16850 16898 17054
* 16855 548
* 16858 16838
= 17057 17049
= 16838 1
+ 16847 51
+ 1 15484
= 16875 17061
spec 15 16847 1760
spec 17062 51 17063
s 16847
+ 15484 51
= 1 17066
= 17066 1
+ 16847 0
s 17069
+ 15484 0
s 17071
= 17072 193
add0 16847
law 17074
refl 17070
law 17076
subst 17073 17069 16847 17075 17077
addS 16847 0
law 17079
subst 17068 17070 17065 17078 17080
refl 17060
law 17082
subst 17067 17060 17065 17081 17083
= 16838 193
refl 548
law 17086
subst 17085 70 16847 16971 17087
subst 17059 17065 17060 17084 17088
subst 17059 17060 16856 17064 17089
refl 17056
law 17091
subst 17058 548 16856 17090 17092
* 1 16838
= 16852 17094
= 16851 1
+ 15508 51
spec 16913 51 16914
s 15508
+ 15486 51
= 1 17100
= 17100 1
+ 15508 0
s 17103
+ 15486 0
s 17105
= 17106 193
add0 15508
law 17108
refl 17104
law 17110
subst 17107 17103 15508 17109 17111
addS 15508 0
law 17113
subst 17102 17104 17099 17112 17114
refl 17097
law 17116
subst 17101 17097 17099 17115 17117
= 16851 193
spec 16969 5 16970
refl 553
law 17121
subst 17119 69 15508 17120 17122
subst 17096 17099 17097 17118 17123
subst 17096 17097 16855 17098 17124
refl 554
law 17126
subst 17095 553 16855 17125 17127
subst 16854 17056 16857 17093 17128
subst 16854 16857 16850 17055 17129
subst 16853 554 16850 17130 17127
+ 16849 51
+ 15484 15486
+ 16864 17133
+ 17134 51
= 17135 1
+ 51 16848
+ 16846 17137
+ 16864 233
+ 51 16873
= 17139 17140
* 17 15514
+ 17142 8
+ 17142 1
+ 5 17144
= 17143 17145
all 17146
spec 34 16846 1760
spec 17147 51 17148
spec 17141 16848 17149
+ 16848 51
+ 16846 17151
+ 17133 51
+ 16864 17153
= 17154 16873
= 17153 1
+ 16847 16855
+ 15484 233
= 17158 16890
spec 16882 51 16883
spec 17159 15508 17160
+ 16847 17097
+ 15484 17100
= 17163 16875
refl 17162
law 17165
subst 17164 17097 16855 17098 17166
+ 17133 1
+ 15484 16911
= 17168 17169
+ 15509 5
+ 17171 1
= 17172 16878
all 17173
spec 23 16847 1760
spec 17174 15508 17175
spec 17170 51 17176
subst 17156 17162 17157 17167 17177
subst 17156 17157 17137 17161 17178
refl 17152
law 17180
subst 17155 17151 17137 17179 17181
+ 17134 1
+ 16864 17168
= 17183 17184
+ 17142 5
+ 17186 1
= 17187 17143
all 17188
spec 23 16846 1760
spec 17189 16848 17190
spec 17185 51 17191
subst 17136 17152 17138 17182 17192
subst 17136 17138 16850 17150 17193
s 16849
= 1 17135
+ 16849 0
s 17197
+ 17134 0
s 17199
= 17200 193
add0 16849
law 17202
refl 17198
law 17204
subst 17201 17197 16849 17203 17205
addS 16849 0
law 17207
subst 17136 17198 17195 17206 17208
refl 17132
law 17210
subst 17196 17132 17195 17209 17211
= 16842 193
= 16841 1
* 1 15508
+ 17215 5
+ 1 17216
* 17 17217
* 5 15486
+ 17219 17
+ 5 17220
* 112 17221
= 17222 1
* 17 17216
+ 70 17224
* 112 17220
+ 148 17226
= 17227 1
+ 16847 17224
+ 15484 17226
= 17230 16875
= 17226 1
* 17 17215
+ 17233 69
* 112 17219
+ 17235 495
= 17236 1
+ 16846 69
+ 16864 495
= 17239 16873
refl 17238
law 17241
subst 17240 69 15508 17120 17242
+ 1 495
= 17236 17244
= 17235 1
* 17 15508
* 1 17247
* 5 16201
= 17249 59
= 16201 1
* 15508 17
spec 16985 17 16986
* 69 17
= 16207 16002
refl 17254
law 17256
subst 17255 69 15508 17120 17257
= 1 16207
* 495 1
* 112 70
= 17260 17261
spec 15745 5 15746
spec 17262 17 17263
subst 17259 17254 17247 17264 17257
subst 17251 17254 17252 17258 17265
subst 17251 17252 16845 17253 17266
refl 17248
law 17268
subst 17250 17247 16845 17267 17269
* 16847 15508
spec 16963 15508 16964
* 70 15508
* 148 15486
= 17274 15487
refl 17273
law 17276
subst 17275 70 16847 16971 17277
= 1 17274
spec 16946 15508 16976
subst 17279 17273 17233 17280 17277
subst 17246 17273 17271 17278 17281
subst 17246 17271 17248 17272 17282
subst 17246 17248 16846 17270 17283
refl 17234
law 17285
subst 17245 17233 16846 17284 17286
subst 17237 17238 16862 17243 17287
+ 17219 1
* 112 17289
+ 17235 386
= 17290 17291
spec 15712 17215 15713
spec 17292 5 17293
subst 17232 17234 16862 17288 17294
refl 17229
law 17296
subst 17231 17224 16862 17295 17297
+ 1 17226
= 17227 17299
refl 17225
law 17301
subst 17300 70 16847 16971 17302
subst 17228 17229 16868 17298 17303
spec 15712 1 15713
spec 14880 17216 17305
subst 17223 17225 16868 17304 17306
subst 17223 16868 16849 16885 17307
= 16841 386
= 16840 1
+ 17216 1
+ 17220 5
= 17312 1
+ 17215 13
+ 17219 8
+ 5 17289
= 17315 17316
* 17 15511
+ 17318 8
+ 17318 1
+ 5 17320
= 17319 17321
all 17322
spec 34 17215 1760
spec 17323 1 17324
spec 17317 5 17325
+ 17215 8
+ 17219 18
= 17328 17289
refl 17327
law 17330
subst 17329 8 13 15068 17331
+ 17220 1
+ 17219 25
= 17333 17334
+ 17318 5
+ 17336 1
= 17337 17319
all 17338
spec 23 17215 1760
spec 17339 5 17340
spec 17335 1 17341
subst 17313 17327 17314 17332 17342
subst 17313 17314 17217 17326 17343
= 16840 13
= 16839 1
* 5 16856
* 17 16859
= 17348 1
+ 5 17215
spec 14209 17215 14210
* 5 16847
+ 14864 17352
* 17 15484
+ 14867 17354
= 17355 1
+ 5 17352
+ 17 17354
= 17358 25
= 17354 1
* 64 17
spec 15815 17 15816
* 59 17
* 69 112
= 17364 16002
refl 17363
law 17366
subst 17365 59 64 16939 17367
= 1 17364
spec 84 17 16949
subst 17369 17363 17352 17370 17367
subst 17360 17363 17361 17368 17371
subst 17360 17361 17215 17362 17372
refl 17357
law 17374
subst 17359 17352 17215 17373 17375
+ 1 17354
= 17355 17377
refl 17353
law 17379
subst 17378 14864 5 14890 17380
subst 17356 17357 17350 17376 17381
spec 14897 16847 14898
subst 17349 17353 17350 17382 17383
subst 17349 17350 17216 17351 17384
= 16839 70
refl 549
law 17387
subst 17386 548 16856 17090 17388
subst 17346 17347 17216 17385 17389
refl 550
law 17391
subst 17345 549 17216 17390 17392
subst 17310 17311 17217 17344 17393
refl 551
law 17395
subst 17309 550 17217 17394 17396
subst 17214 17218 16849 17308 17397
refl 552
law 17399
subst 17213 551 16849 17398 17400
subst 16843 17195 17132 17212 17401
subst 16843 17132 16850 17194 17402
subst 16843 16850 554 17131 17403
gen 17404
gen 17405
gen 17406
mp 558 16837 17407
intro 17408
* 257 5
* 12120 1
s 17411
= 17410 17412
imp 17413 89
all 17414
imp 17415 89
imp 17416 89
all 17417
imp 17418 89
= 58 278
imp 17420 89
all 17421
spec 12918 193 1760
spec 368 1 1760
mp 368 17423 17424
= 113 127
imp 17426 89
all 17427
imp 17428 89
imp 764 186
imp 12752 17430
spec 16491 17 16492
spec 17431 112 17432
+ 193 5
= 17434 17
spec 567 5 1760
+ 6 17
= 17437 1
+ 51 13
+ 168 5
= 1 17440
= 17440 1
+ 51 17
+ 17443 5
= 17444 1
+ 51 18
= 17446 233
refl 16344
law 17448
subst 17447 8 13 15068 17449
+ 17443 1
+ 51 25
= 17451 17452
spec 16894 5 16895
spec 17453 1 17454
subst 17445 16344 17439 17450 17455
= 17440 13
= 168 1
+ 5 51
spec 14209 51 14210
+ 17 51
= 1 17461
= 17461 1
+ 5 0
s 17464
+ 17 0
s 17466
= 17467 193
add0 5
law 17469
refl 17465
law 17471
subst 17468 17464 5 17470 17472
addS 5 0
law 17474
subst 17463 17465 6 17473 17475
refl 17459
law 17477
subst 17462 17459 6 17476 17478
subst 17458 17459 3518 17460 17479
refl 7
law 17481
subst 17457 6 3518 17480 17482
subst 17442 16892 17439 17456 17483
subst 17441 7 17439 17484 17482
+ 233 5
spec 16894 1 16895
spec 16893 5 17487
= 17437 42
= 6 1
+ 1 51
spec 15 1 1760
spec 14 51 17492
= 1 17459
= 17459 1
+ 1 0
s 17496
= 17465 193
add0 1
law 17499
refl 17497
law 17501
subst 17498 17496 1 17500 17502
addS 1 0
law 17504
subst 17495 17497 193 17503 17505
refl 17491
law 17507
subst 17494 17491 193 17506 17508
subst 17490 17491 233 17493 17509
refl 17434
law 17511
subst 17489 193 233 17510 17512
subst 17438 17486 17439 17488 17513
subst 17438 17439 7 17485 17514
subst 17438 7 17 1760 17515
mp 17435 17436 17516
intro 17517
mp 569 17433 17518
mp 17429 17519 1760
mp 14231 17425 17520
* 8411 5
s 16760
= 17522 17523
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
all 17528
imp 17529 89
* 257 1
* 256 256
* 256 17532
s 17533
= 17531 17534
imp 17535 89
all 17536
= 233 256
imp 17538 89
all 17539
imp 17540 89
spec 493 526 1760
= 233 709
imp 17543 89
all 17544
imp 17545 89
imp 377 17546
imp 14406 17547
spec 384 168 1760
spec 17548 278 17549
mp 14402 17550 14437
mp 12965 17551 1760
mp 17541 17542 17552
* 8489 5
s 16745
= 17554 17555
imp 17556 89
all 17557
imp 17558 89
imp 17559 89
all 17560
imp 17561 89
* 702 17
* 702 8410
* 17563 17564
+ 17565 5
* 8411 17566
= 17567 17523
imp 17568 89
all 17569
imp 17570 89
* 249 5
* 249 256
* 17572 17573
+ 17574 1
spec 17560 17575 1760
* 257 17575
* 12120 17574
s 17578
= 17577 17579
spec 17569 17574 1760
= 17567 1
* 257 17574
+ 17583 17531
* 8411 17565
+ 17585 17522
= 17586 1
+ 17583 17534
* 8410 8410
* 8410 17589
s 17590
+ 17585 17591
= 17592 1
* 655 17574
s 17594
+ 17583 17595
* 10518 17565
s 17597
+ 17585 17598
= 17599 1
+ 257 655
* 17601 17574
s 17602
+ 8411 10518
* 17604 17565
s 17605
* 1 17565
s 17607
= 17606 17608
= 1 12149
= 12149 1
+ 249 168
* 17612 255
s 17613
+ 702 249
* 17615 262
s 17616
= 17617 1
+ 256 655
s 17619
= 1 17604
+ 8411 1
+ 8410 1
s 17623
= 17622 17624
spec 11 256 1760
spec 17625 655 17626
refl 17601
law 17628
subst 17621 17601 17620 17627 17629
= 17617 193
* 17615 1
+ 712 435
= 17632 17633
+ 704 5
* 17635 1
+ 13652 59
= 17636 17637
all 17638
spec 80 249 1760
spec 17639 168 17640
spec 17634 255 17641
refl 17614
law 17643
subst 17631 17613 17619 17642 17644
subst 17618 17620 17601 17630 17645
s 7841
= 12149 17647
+ 249 17
s 17649
= 1 17615
addS 249 17
law 17652
refl 17612
law 17654
subst 17651 17612 17650 17653 17655
= 704 193
+ 702 112
= 1 17658
refl 17649
law 17660
subst 17659 17649 127 1760 17661
refl 702
law 17663
subst 17657 127 17649 17662 17664
subst 15031 17650 17612 17656 17665
refl 12120
law 17667
subst 17648 702 17612 17666 17668
subst 17611 17614 17601 17646 17669
subst 17610 12120 17601 17670 17668
refl 17603
law 17672
subst 17609 17601 12120 17671 17673
+ 17583 17594
s 17675
+ 17585 17597
s 17677
= 17678 193
= 1 17605
* 17604 1
* 8411 1
* 10518 1
+ 17682 17683
= 17681 17684
+ 8489 5
* 17686 1
* 8489 1
+ 17688 59
= 17687 17689
all 17690
spec 80 257 1760
spec 17691 655 17692
spec 17685 17574 17693
refl 17602
law 17695
subst 17680 17602 17675 17694 17696
refl 17676
law 17698
subst 17679 17675 17602 17697 17699
addS 17583 17594
law 17701
subst 17600 17676 17603 17700 17702
subst 17600 17603 17579 17674 17703
+ 17585 193
= 17592 17705
= 1 17597
= 17597 1
* 168 17572
* 255 17573
* 17709 17710
* 262 17564
* 1 17712
= 17713 17590
* 249 17563
= 1 17715
= 17715 1
* 168 5
* 249 17718
* 249 17
* 702 17720
= 17721 712
refl 17719
law 17723
subst 17722 17718 255 1760 17724
+ 17219 15484
+ 15508 17726
+ 5 17727
= 1 17721
= 17721 1
+ 5 15508
* 15653 17731
* 15010 15491
= 17733 1
+ 17731 17726
+ 15491 1
+ 17 16911
= 17736 17737
spec 14770 15508 14771
spec 17738 17726 17739
* 51 17731
* 112 17731
+ 17741 17742
* 51 15491
* 127 15491
+ 17744 17745
= 17746 1
+ 17731 17742
+ 15491 17745
= 17749 17736
= 17745 1
+ 15484 17219
+ 1 15509
= 16879 17753
spec 15 15484 1760
spec 17754 17219 17755
* 112 15508
+ 148 17757
* 127 15486
+ 146 17759
= 17760 1
+ 15484 17757
+ 15509 17759
= 17763 16879
= 17759 1
* 5 495
* 17 15479
= 17767 70
refl 17766
law 17769
subst 17768 495 15486 15907 17770
* 15484 17
* 15509 1
* 17 15360
= 17773 17774
spec 16947 112 16948
spec 17775 17 17776
* 148 17
* 146 112
= 17779 16002
refl 17778
law 17781
subst 17780 148 15484 16242 17782
= 1 17779
* 146 1
* 127 70
= 17785 17786
spec 16217 5 16218
spec 17787 17 17788
subst 17784 17778 17757 17789 17782
subst 17765 17778 17772 17783 17790
subst 17765 17772 17766 17777 17791
subst 17765 17766 17219 17771 17792
refl 17762
law 17794
subst 17764 17757 17219 17793 17795
+ 1 17759
= 17760 17797
refl 17758
law 17799
subst 17798 148 15484 16242 17800
subst 17761 17762 17752 17796 17801
* 127 25
+ 146 15360
= 17803 17804
* 278 8
+ 15362 1231
= 17806 17807
all 17808
spec 74 112 1760
spec 17809 5 17810
spec 17805 15508 17811
subst 17751 17758 17752 17802 17812
subst 17751 17752 17726 17756 17813
refl 17748
law 17815
subst 17750 17742 17726 17814 17816
+ 1 17745
= 17746 17818
= 17744 1
* 51 15508
+ 234 17821
+ 7594 16288
= 17823 1
+ 5 17821
+ 17 16288
= 17826 25
spec 56 15508 1760
refl 17825
law 17829
subst 17827 17821 15508 17828 17830
+ 1 16288
= 17823 17832
refl 17822
law 17834
subst 17833 234 5 16302 17835
subst 17824 17825 17731 17831 17836
spec 16309 15508 16315
subst 17820 17822 17731 17837 17838
refl 17743
law 17840
subst 17819 17741 17731 17839 17841
subst 17747 17748 17735 17817 17842
spec 16410 17731 16411
subst 17734 17743 17735 17843 17844
subst 17734 17735 17728 17740 17845
* 15653 17718
* 15010 17720
= 17848 16408
= 17720 1
* 17443 5
* 15653 17
= 17852 1
+ 234 69
+ 7594 495
= 17855 1
+ 5 69
+ 17 495
= 17858 25
refl 17857
law 17860
subst 17859 69 15508 17120 17861
= 17855 17244
refl 17854
law 17864
subst 17863 234 5 16302 17865
subst 17856 17857 17731 17862 17866
= 16389 16392
spec 3522 17 3523
spec 17868 5 17869
subst 17853 17854 17731 17867 17870
= 17720 16847
= 249 1
spec 12574 51 12575
= 1 15861
= 15861 1
= 15866 193
add0 17
law 17878
refl 17467
law 17880
subst 17877 17466 17 17879 17881
addS 17 0
law 17883
subst 17876 17467 168 17882 17884
refl 17461
law 17886
subst 17875 17461 168 17885 17887
subst 17873 17461 17443 17874 17888
refl 17718
law 17890
subst 17872 168 17443 17889 17891
subst 17850 17851 17731 17871 17892
refl 17847
law 17894
subst 17849 17718 17731 17893 17895
* 1 17720
= 17721 17897
subst 17898 249 15653 15879 17724
subst 17730 17847 17732 17896 17899
subst 17730 17732 17728 17846 17900
subst 17729 17719 17728 17901 17724
+ 5 15484
* 17443 17903
+ 17 15509
* 15653 17905
= 17906 1
+ 15508 17219
+ 17903 17908
+ 15486 17318
+ 17905 17910
= 17911 1
+ 15484 17908
+ 5 17913
+ 15509 17910
+ 17 17915
= 17916 25
= 17915 1
+ 15508 17752
+ 15509 17318
+ 15486 17920
= 17921 16911
refl 17919
law 17923
subst 17922 17752 17726 17756 17924
+ 15509 16911
+ 15486 16879
= 17926 17927
+ 15624 8
+ 15624 1
+ 5 17930
= 17929 17931
all 17932
spec 34 15484 1760
spec 17933 15508 17934
spec 17928 17219 17935
subst 17918 17919 17727 17925 17936
refl 17914
law 17938
subst 17917 17913 17727 17937 17939
+ 17905 1
+ 17 16879
= 17941 17942
spec 14770 15484 14771
spec 17943 17908 17944
subst 17912 17914 17728 17940 17945
* 51 17903
* 17 17903
+ 17947 17948
* 51 17905
* 112 17905
+ 17950 17951
= 17952 1
+ 17903 17948
+ 17905 17951
= 17955 17941
= 17951 1
+ 69 17354
* 112 15509
+ 495 17959
= 17960 1
+ 15508 17354
+ 15486 17959
= 17963 16911
= 17959 1
* 15508 112
spec 16985 112 16986
* 495 127
= 17968 9395
refl 17364
law 17970
subst 17969 69 15508 17120 17971
= 1 17968
spec 17262 112 17263
subst 17973 17364 17354 17974 17971
subst 17965 17364 17966 17972 17975
subst 17965 17966 17219 17967 17976
refl 17962
law 17978
subst 17964 17354 17219 17977 17979
+ 1 17959
= 17960 17981
refl 17958
law 17983
subst 17982 69 15508 17120 17984
subst 17961 17962 17908 17980 17985
* 112 25
+ 495 386
= 17987 17988
spec 15712 5 15713
spec 17989 15484 17990
subst 17957 17958 17908 17986 17991
refl 17954
law 17993
subst 17956 17948 17908 17992 17994
+ 1 17951
= 17952 17996
= 17950 1
+ 234 17022
* 51 15509
+ 7594 18000
= 18001 1
+ 5 17022
+ 17 18000
= 18004 25
spec 56 15484 1760
refl 18003
law 18007
subst 18005 17022 15484 18006 18008
+ 1 18000
= 18001 18010
refl 17999
law 18012
subst 18011 234 5 16302 18013
subst 18002 18003 17903 18009 18014
spec 16309 15484 16315
subst 17998 17999 17903 18015 18016
refl 17949
law 18018
subst 17997 17947 17903 18017 18019
subst 17953 17954 17909 17995 18020
spec 17868 17903 17869
subst 17907 17949 17909 18021 18022
subst 17907 17909 17728 17946 18023
* 17443 17572
* 15653 17563
= 18026 16389
= 17563 1
* 15653 5
* 15010 17
= 18030 1
+ 234 148
+ 7594 146
= 18033 1
+ 5 148
+ 17 146
= 18036 25
refl 18035
law 18038
subst 18037 148 15484 16242 18039
+ 1 146
= 18033 18041
refl 18032
law 18043
subst 18042 234 5 16302 18044
subst 18034 18035 17903 18040 18045
spec 16410 5 16411
subst 18031 18032 17903 18046 18047
= 17563 16847
refl 17572
law 18050
subst 18049 249 15653 15879 18051
subst 18028 18029 17903 18048 18052
refl 18025
law 18054
subst 18027 17572 17903 18053 18055
* 1 17563
= 17715 18057
refl 17709
law 18059
subst 18058 168 17443 17889 18060
subst 17717 18025 17904 18056 18061
subst 17717 17904 17728 18024 18062
subst 17717 17728 17719 17902 18063
subst 17717 17719 256 17725 18064
subst 17716 17709 256 18065 18060
* 8410 1
= 18067 17590
= 1 17712
= 17712 1
* 255 249
* 18071 256
* 262 702
* 18073 8410
* 1 8410
= 18074 18075
= 3730 7841
spec 66 255 1760
spec 18077 249 18078
refl 18072
law 18080
subst 18076 18071 256 18079 18081
= 1 18074
* 18073 1
* 262 712
= 18084 18085
* 291 1
* 290 59
= 18087 18088
all 18089
spec 86 255 1760
spec 18090 249 18091
spec 18086 256 18092
subst 18083 18072 17710 18093 18081
subst 18070 18072 17532 18082 18094
refl 17710
law 18096
subst 18069 17710 17532 18095 18097
refl 17533
law 18099
subst 18068 17532 17710 18098 18100
subst 17714 256 17709 18066 18101
* 17563 1
* 10518 18103
* 17715 3730
= 18104 18105
* 12079 59
* 709 3220
= 18107 18108
all 18109
* 13649 59
* 12253 70
= 18111 18112
all 18113
all 18114
spec 501 168 1760
spec 18115 255 18116
spec 18110 17572 18117
spec 18106 17573 18118
subst 17708 17711 17533 18102 18119
refl 17594
law 18121
subst 17707 17594 17533 18120 18122
refl 17588
law 18124
subst 17706 17533 17594 18123 18125
subst 17593 17596 17579 17704 18126
+ 17585 1
= 17586 18128
refl 17584
law 18130
subst 18129 17531 17534 1760 18131
subst 17587 17588 17579 18127 18132
+ 17565 1
* 8411 18134
+ 17585 17682
= 18135 18136
* 8489 8
+ 17554 17688
= 18138 18139
all 18140
spec 74 257 1760
spec 18141 17574 18142
spec 18137 1 18143
subst 17582 17584 17579 18133 18144
mp 17580 17581 18145
intro 18146
mp 17571 17576 18147
intro 18148
mp 17562 1760 18149
intro 18150
gen 18151
mp 17537 17553 18152
intro 18153
dne 18154
mp 17530 1760 18155
intro 18156
gen 18157
mp 17422 17521 18158
intro 18159
dne 18160
mp 17419 1760 18161
intro 18162
gen 18163
mp 524 1760 18164
intro 18165
dne 18166
intro 18167
intro 18168
intro 18169
intro 18170
gen 18171
gen 18172
gen 18173
gen 18174
mp 547 17409 18175
intro 18176
* 15479 69
= 18178 1
* 112 83
* 112 69
* 127 18181
= 18182 1
* 112 15814
* 146 148
= 1 18185
spec 17787 70 17788
refl 497
law 18188
subst 18186 497 18184 18187 18189
= 18182 15360
= 18181 1
* 17 148
= 1 18193
= 18193 1
= 18193 70
refl 15814
law 18197
subst 18196 70 16847 16971 18198
subst 18195 17352 17215 17373 18199
subst 18194 15814 17215 18200 18198
* 17 64
= 17757 1
* 1 69
= 17766 59
refl 18204
law 18206
subst 18205 69 15508 17120 18207
* 16847 5
spec 16963 5 16964
* 70 5
= 17778 16847
refl 18211
law 18213
subst 18212 70 16847 16971 18214
= 1 17778
spec 16946 5 16976
subst 18216 18211 18202 18217 18214
subst 18203 18211 18209 18215 18218
subst 18203 18209 18204 18210 18219
subst 18203 18204 17215 18208 18220
= 18181 386
refl 83
law 18223
subst 18222 59 64 16939 18224
subst 18192 18202 17215 18221 18225
subst 18192 17215 15814 18201 18226
refl 18180
law 18228
subst 18191 83 15814 18227 18229
subst 18183 18184 497 18190 18230
spec 16216 59 16219
subst 18179 18180 497 18231 18232
gen 18233
gen 18234
gen 18235
gen 18236
mp 502 18177 18237
intro 18238
spec 484 1 1760
mp 377 18240 1760
* 168 1
* 17 16844
s 18243
= 18242 18244
imp 18245 89
all 18246
imp 18247 89
s 59
* 6 18249
= 18250 488
spec 18246 18249 1760
s 64
* 193 18253
* 1 1
* 1 18255
s 18256
= 18254 18257
subst 1772 5 193 1760 2719
* 6 5
s 18260
* 11372 18261
= 18262 1
+ 18255 18256
+ 18255 18264
+ 18255 18265
+ 1 18266
+ 1 18267
+ 1 18268
+ 51 18269
+ 51 18270
* 193 193
* 193 18272
s 18273
* 6 6
* 6 18275
s 18276
= 1 18277
= 18277 1
+ 18270 51
+ 486 487
+ 486 18281
+ 486 18282
+ 5 18283
+ 5 18284
+ 5 18285
+ 51 18286
+ 18287 51
= 18288 1
+ 18269 51
+ 51 18290
+ 18286 51
+ 51 18292
= 18293 233
= 18292 1
+ 51 18268
+ 1 18296
spec 16345 18268 16347
+ 18268 51
+ 1 18299
+ 18285 51
+ 5 18301
= 18302 8
= 18301 1
+ 51 18267
+ 1 18305
spec 16345 18267 16347
+ 18267 51
+ 1 18308
+ 18284 51
+ 5 18310
= 18311 8
= 18310 1
+ 51 18266
+ 1 18314
spec 16345 18266 16347
+ 18266 51
+ 1 18317
+ 18283 51
+ 5 18319
= 18320 8
= 18319 1
+ 51 18265
+ 18255 18323
+ 486 233
+ 486 1
+ 51 18326
= 18325 18327
+ 16844 8
+ 16844 1
+ 5 18330
= 18329 18331
all 18332
spec 34 18255 1760
spec 18333 51 18334
spec 18328 18265 18335
+ 18265 51
+ 18255 18337
+ 18282 51
+ 486 18339
= 18340 18326
= 18339 1
+ 51 18264
+ 18255 18343
spec 18328 18264 18335
+ 18264 51
+ 18255 18346
+ 18281 51
+ 486 18348
= 18349 18326
= 18348 1
+ 51 18256
+ 18255 18352
spec 18328 18256 18335
+ 18256 51
+ 18255 18355
+ 487 51
+ 486 18357
= 18358 18326
+ 487 1
+ 1 487
= 18360 18361
spec 15 18256 1760
spec 18362 51 18363
refl 18356
law 18365
subst 18359 18355 18352 18364 18366
+ 18281 1
+ 486 18360
= 18368 18369
+ 16844 5
+ 18371 1
= 18372 18329
all 18373
spec 23 18255 1760
spec 18374 18256 18375
spec 18370 51 18376
subst 18351 18356 18353 18367 18377
subst 18351 18353 18343 18354 18378
refl 18347
law 18380
subst 18350 18346 18343 18379 18381
+ 18282 1
+ 486 18368
= 18383 18384
spec 18374 18264 18375
spec 18385 51 18386
subst 18342 18347 18344 18382 18387
subst 18342 18344 18323 18345 18388
refl 18338
law 18390
subst 18341 18337 18323 18389 18391
+ 18283 1
+ 486 18383
= 18393 18394
spec 18374 18265 18375
spec 18395 51 18396
subst 18322 18338 18324 18392 18397
subst 18322 18324 18314 18336 18398
refl 18318
law 18400
subst 18321 18317 18314 18399 18401
+ 18284 1
+ 5 18393
= 18403 18404
spec 22 18266 14813
spec 18405 51 18406
subst 18313 18318 18315 18402 18407
subst 18313 18315 18305 18316 18408
refl 18309
law 18410
subst 18312 18308 18305 18409 18411
+ 18285 1
+ 5 18403
= 18413 18414
spec 22 18267 14813
spec 18415 51 18416
subst 18304 18309 18306 18412 18417
subst 18304 18306 18296 18307 18418
refl 18300
law 18420
subst 18303 18299 18296 18419 18421
+ 18286 1
+ 5 18413
= 18423 18424
spec 22 18268 14813
spec 18425 51 18426
subst 18295 18300 18297 18422 18427
subst 18295 18297 18270 18298 18428
refl 18291
law 18430
subst 18294 18290 18270 18429 18431
+ 18287 1
+ 51 18423
= 18433 18434
spec 16894 18269 16895
spec 18435 51 18436
subst 18289 18291 18271 18432 18437
s 18270
= 1 18288
+ 18270 0
s 18441
+ 18287 0
s 18443
= 18444 193
add0 18270
law 18446
refl 18442
law 18448
subst 18445 18441 18270 18447 18449
addS 18270 0
law 18451
subst 18289 18442 18439 18450 18452
refl 18280
law 18454
subst 18440 18280 18439 18453 18455
= 18277 193
= 18276 1
+ 1 18255
+ 1 18459
+ 51 18460
* 233 18461
+ 5 486
+ 5 18463
+ 51 18464
* 3518 18465
= 18466 1
+ 1 18265
+ 18461 18468
+ 5 18282
+ 18465 18470
= 18471 1
+ 18460 18468
+ 51 18473
+ 18464 18470
+ 51 18475
= 18476 233
= 18475 1
+ 18459 18468
+ 1 18479
+ 18463 18470
+ 5 18481
= 18482 8
= 18481 1
+ 18255 18468
+ 1 18485
+ 486 18470
+ 5 18487
= 18488 8
+ 486 8
+ 5 18326
= 18490 18491
spec 18333 1 18334
spec 18492 18265 18493
refl 18486
law 18495
subst 18489 18485 18267 18494 18496
+ 18463 1
= 18498 18491
spec 22 18255 14813
spec 18499 18468 18500
subst 18484 18486 18268 18497 18501
refl 18480
law 18503
subst 18483 18479 18268 18502 18504
+ 18464 1
+ 5 18498
= 18506 18507
spec 22 18459 14813
spec 18508 18468 18509
subst 18478 18480 18269 18505 18510
refl 18474
law 18512
subst 18477 18473 18269 18511 18513
+ 18465 1
+ 51 18506
= 18515 18516
spec 16894 18460 16895
spec 18517 18468 18518
subst 18472 18474 18270 18514 18519
* 51 18461
* 1 18461
+ 18521 18522
* 51 18465
* 5 18465
+ 18524 18525
= 18526 1
+ 18461 18522
+ 18465 18525
= 18529 18515
= 18525 1
* 1 18460
+ 52 18532
* 5 18464
+ 14864 18534
= 18535 1
+ 1 18532
+ 5 18534
= 18538 8
= 18534 1
* 1 18459
+ 18255 18541
* 5 18463
+ 486 18543
= 18544 18326
* 5 8
+ 486 59
= 18546 18547
spec 73 1 14918
spec 18548 18255 18549
refl 18542
law 18551
subst 18545 18541 18264 18550 18552
spec 18548 18459 18549
subst 18540 18542 18265 18553 18554
refl 18537
law 18556
subst 18539 18532 18265 18555 18557
+ 1 18534
= 18535 18559
refl 18533
law 18561
subst 18560 52 1 14926 18562
subst 18536 18537 18468 18558 18563
spec 14933 18460 14934
subst 18531 18533 18468 18564 18565
refl 18528
law 18567
subst 18530 18522 18468 18566 18568
+ 1 18525
= 18526 18570
= 18524 1
* 51 18460
+ 17019 18573
* 51 18464
+ 17019 18575
= 18576 1
+ 51 18573
+ 51 18575
= 18579 233
= 18575 1
* 51 18459
+ 55 18582
* 51 18463
+ 234 18584
= 18585 1
+ 1 18582
+ 5 18584
= 18588 8
= 18584 1
* 51 18255
+ 55 18591
* 51 486
+ 234 18593
= 18594 1
+ 1 18591
+ 5 18593
= 18597 8
spec 56 18255 1760
refl 18596
law 18600
subst 18598 18591 18255 18599 18601
+ 1 18593
= 18594 18603
refl 18592
law 18605
subst 18604 55 1 15414 18606
subst 18595 18596 18459 18602 18607
spec 16313 1 16314
spec 16312 18255 18609
subst 18590 18592 18459 18608 18610
refl 18587
law 18612
subst 18589 18582 18459 18611 18613
+ 1 18584
= 18585 18615
refl 18583
law 18617
subst 18616 55 1 15414 18618
subst 18586 18587 18460 18614 18619
spec 16312 18459 18609
subst 18581 18583 18460 18620 18621
refl 18578
law 18623
subst 18580 18573 18460 18622 18624
+ 1 18575
= 18576 18626
refl 18574
law 18628
subst 18627 17019 51 17034 18629
subst 18577 18578 18461 18625 18630
spec 17041 18460 17042
subst 18572 18574 18461 18631 18632
refl 18523
law 18634
subst 18571 18521 18461 18633 18635
subst 18527 18528 18469 18569 18636
spec 3522 1 3523
spec 3521 18461 18638
subst 18467 18523 18469 18637 18639
subst 18467 18469 18270 18520 18640
* 233 18272
* 3518 18275
= 18643 3519
= 18275 1
* 233 233
* 3518 3518
= 18647 1
+ 233 18459
spec 16893 18459 17487
* 1 233
+ 17039 18651
* 51 3518
* 5 3518
+ 18653 18654
= 18655 1
+ 233 18651
+ 3518 18654
= 18658 16892
= 18654 1
+ 52 18255
+ 14864 486
+ 1 486
= 18662 18663
refl 18661
law 18665
subst 18664 52 1 14926 18666
spec 14933 1 14934
subst 18660 18661 18459 18667 18668
refl 18657
law 18670
subst 18659 18651 18459 18669 18671
+ 1 18654
= 18655 18673
= 18653 1
+ 17019 234
= 18676 1
+ 51 55
+ 51 234
= 18679 233
refl 18678
law 18681
subst 18680 55 1 15414 18682
+ 1 234
= 18676 18684
refl 17040
law 18686
subst 18685 17019 51 17034 18687
subst 18677 18678 233 18683 18688
spec 17041 1 17042
subst 18675 17040 233 18689 18690
refl 18652
law 18692
subst 18674 17039 233 18691 18693
subst 18656 18657 18649 18672 18694
spec 3521 233 18638
subst 18648 18652 18649 18695 18696
subst 18648 18649 18461 18650 18697
* 233 193
* 3518 6
= 18700 3519
refl 18699
law 18702
subst 18701 193 233 17510 18703
* 1 6
= 18275 18705
refl 18272
law 18707
subst 18706 193 233 17510 18708
subst 18645 18699 18646 18704 18709
subst 18645 18646 18461 18698 18710
refl 18642
law 18712
subst 18644 18272 18461 18711 18713
* 1 18275
= 18276 18715
refl 18273
law 18717
subst 18716 193 233 17510 18718
subst 18458 18642 18462 18714 18719
subst 18458 18462 18270 18641 18720
refl 18274
law 18722
subst 18457 18273 18270 18721 18723
subst 18279 18439 18280 18456 18724
subst 18279 18280 18271 18438 18725
subst 18278 18274 18271 18726 18723
+ 51 233
+ 51 18459
* 18728 18729
+ 51 3518
+ 51 18463
* 18731 18732
= 18733 1
+ 1 18468
+ 51 18735
+ 18729 18736
+ 5 18470
+ 51 18738
+ 18732 18739
= 18740 1
+ 18459 18736
+ 51 18742
+ 18463 18739
+ 51 18744
= 18745 233
= 18744 1
+ 18255 18736
+ 1 18748
+ 486 18739
+ 5 18750
= 18751 8
= 18750 1
+ 18255 18735
+ 51 18754
+ 486 18738
+ 51 18756
= 18757 233
= 18756 1
spec 18492 18468 18493
subst 18759 18486 18268 18497 18760
refl 18755
law 18762
subst 18758 18754 18268 18761 18763
spec 18328 18735 18335
subst 18753 18755 18296 18764 18765
refl 18749
law 18767
subst 18752 18748 18296 18766 18768
spec 18499 18736 18500
subst 18747 18749 18297 18769 18770
subst 18747 18297 18270 18298 18771
refl 18743
law 18773
subst 18746 18742 18270 18772 18774
+ 18732 1
+ 51 18498
= 18776 18777
spec 16894 18459 16895
spec 18778 18736 18779
subst 18741 18743 18271 18775 18780
* 51 18729
* 233 18729
+ 18782 18783
* 51 18732
* 3518 18732
+ 18785 18786
= 18787 1
+ 18729 18783
+ 18732 18786
= 18790 18776
= 18786 1
+ 1 18264
+ 18729 18793
+ 5 18281
+ 18732 18795
= 18796 1
+ 18459 18793
+ 51 18798
+ 18463 18795
+ 51 18800
= 18801 233
= 18800 1
+ 18255 18793
+ 1 18804
+ 486 18795
+ 5 18806
= 18807 8
spec 18492 18264 18493
refl 18805
law 18810
subst 18808 18804 18468 18809 18811
spec 18499 18793 18500
subst 18803 18805 18735 18812 18813
refl 18799
law 18815
subst 18802 18798 18735 18814 18816
spec 18778 18793 18779
subst 18797 18799 18736 18817 18818
* 1 18729
+ 18782 18820
* 5 18732
+ 18785 18822
= 18823 1
+ 18729 18820
+ 18732 18822
= 18826 18776
= 18822 1
+ 52 18541
+ 14864 18543
= 18830 1
+ 1 18541
+ 5 18543
= 18833 8
refl 18832
law 18835
subst 18834 18541 18264 18550 18836
+ 1 18543
= 18830 18838
refl 18829
law 18840
subst 18839 52 1 14926 18841
subst 18831 18832 18793 18837 18842
spec 14933 18459 14934
subst 18828 18829 18793 18843 18844
refl 18825
law 18846
subst 18827 18820 18793 18845 18847
+ 1 18822
= 18823 18849
= 18785 1
+ 17019 18582
+ 17019 18584
= 18853 1
+ 51 18582
+ 51 18584
= 18856 233
refl 18855
law 18858
subst 18857 18582 18459 18611 18859
= 18853 18615
refl 18852
law 18862
subst 18861 17019 51 17034 18863
subst 18854 18855 18729 18860 18864
spec 17041 18459 17042
subst 18851 18852 18729 18865 18866
refl 18821
law 18868
subst 18850 18782 18729 18867 18869
subst 18824 18825 18794 18848 18870
spec 3521 18729 18638
subst 18792 18821 18794 18871 18872
subst 18792 18794 18736 18819 18873
refl 18789
law 18875
subst 18791 18783 18736 18874 18876
+ 1 18786
= 18787 18878
refl 18784
law 18880
subst 18879 18782 18729 18867 18881
subst 18788 18789 18737 18877 18882
* 18731 1
+ 55 3519
= 18884 18885
spec 3522 233 3523
spec 18886 18729 18887
subst 18734 18784 18737 18883 18888
subst 18734 18737 18271 18781 18889
* 193 1
s 18891
* 18728 18892
* 18731 18261
= 18894 18884
= 18261 1
+ 18459 51
+ 18463 51
= 18898 1
+ 51 18255
+ 1 18900
spec 16345 18255 16347
+ 18255 51
+ 1 18903
+ 486 51
+ 5 18905
= 18906 8
= 18326 18663
spec 15 18255 1760
spec 18908 51 18909
refl 18904
law 18911
subst 18907 18903 18900 18910 18912
spec 18499 51 18500
subst 18899 18904 18901 18913 18914
subst 18899 18901 18729 18902 18915
s 18459
= 1 18898
+ 18459 0
s 18919
+ 18463 0
s 18921
= 18922 193
add0 18459
law 18924
refl 18920
law 18926
subst 18923 18919 18459 18925 18927
addS 18459 0
law 18929
subst 18899 18920 18917 18928 18930
refl 18897
law 18932
subst 18918 18897 18917 18931 18933
= 18261 193
= 18260 1
* 233 1
* 3518 5
= 18938 1
+ 55 18255
+ 234 486
= 18941 18663
refl 18940
law 18943
subst 18942 55 1 15414 18944
spec 3521 1 18638
subst 18939 18940 18459 18945 18946
= 18260 64
refl 18891
law 18949
subst 18948 193 233 17510 18950
subst 18936 18937 18459 18947 18951
refl 18892
law 18953
subst 18935 18891 18459 18952 18954
subst 18896 18917 18897 18934 18955
subst 18896 18897 18729 18916 18956
refl 18893
law 18958
subst 18895 18892 18729 18957 18959
* 1 18261
= 18262 18961
s 193
= 11372 1
+ 233 51
+ 3518 51
= 18966 1
+ 51 17491
+ 51 17459
= 18969 233
refl 18968
law 18971
subst 18970 17491 233 17493 18972
spec 16893 51 17487
subst 18967 18968 18728 18973 18974
s 233
= 1 18966
+ 233 0
s 18978
+ 3518 0
s 18980
= 18981 193
add0 233
law 18983
refl 18979
law 18985
subst 18982 18978 233 18984 18986
addS 233 0
law 18988
subst 18967 18979 18976 18987 18989
refl 18965
law 18991
subst 18977 18965 18976 18990 18992
= 11372 193
refl 18963
law 18995
subst 18994 193 233 17510 18996
subst 18964 18976 18965 18993 18997
subst 18964 18965 18728 18975 18998
* 18963 18892
refl 19000
law 19001
subst 18962 18963 18728 18999 19002
subst 18263 18893 18730 18960 19003
subst 18263 18730 18271 18890 19004
subst 18263 18271 18274 18727 19005
subst 18258 193 5 18259 19006
mp 18251 18252 19007
intro 19008
mp 18248 1760 19009
intro 19010
gen 19011
mp 196 18241 19012
intro 19013
dne 19014
intro 19015
gen 19016
mp 494 18239 19017
intro 19018
spec 198 1 1760
= 0 1
imp 19021 89
imp 377 19022
spec 189 0 1760
spec 19023 1 19024
mp 377 19025 1760
subst 4461 1 0 1760 4469
mp 19021 19026 19027
intro 19028
mp 192 19020 19029
intro 19030
gen 19031
mp 485 19019 19032
intro 19033
imp 463 89
all 19035
= 13460 17
imp 19037 89
all 19038
imp 19039 89
imp 19040 89
imp 277 19041
imp 19042 89
imp 19043 89
all 19044
imp 19045 89
* 193 5
spec 447 19047 1760
spec 19046 17 19048
imp 287 89
all 19050
imp 19051 89
spec 19050 1 1760
imp 13467 287
* 527 1
+ 19055 5
= 19056 255
imp 19057 89
all 19058
imp 19059 89
imp 19060 89
imp 7904 19061
imp 19062 89
imp 19063 7913
all 19064
= 456 262
imp 19066 89
all 19067
imp 19068 89
imp 19069 89
imp 454 19070
imp 19071 89
imp 19072 7923
all 19073
all 19074
spec 476 112 1760
spec 19075 17 19076
spec 19065 5 19077
spec 19054 1 19078
mp 463 19079 1760
mp 472 19053 19080
intro 19081
mp 19052 1760 19082
intro 19083
gen 19084
mp 19036 19049 19085
intro 19086
dne 19087
gen 19088
gen 19089
gen 19090
mp 483 19034 19091
intro 19092
mp 462 1760 13594
intro 19094
dne 19095
mp 454 1760 19096
mp 460 1760 1760
intro 19098
intro 19099
mp 462 1760 19100
intro 19101
dne 19102
spec 607 1 1760
= 1 13607
subst 19105 456 127 1760 13615
subst 7621 456 465 13616 19106
mp 466 19104 19107
intro 19108
mp 609 1760 19109
intro 19110
gen 19111
mp 459 19103 19112
intro 19113
dne 19114
mp 469 19097 19115
intro 19116
intro 19117
gen 19118
gen 19119
gen 19120
gen 19121
mp 477 19093 19122
intro 19123
= 436 168
imp 19125 89
all 19126
imp 19127 89
imp 19128 89
imp 434 19129
imp 19130 89
imp 19131 89
all 19132
imp 19133 89
imp 446 19134
all 19135
= 7 168
imp 19137 89
all 19138
imp 19139 89
+ 18242 5
= 19141 0
imp 19142 89
all 19143
imp 19144 89
imp 19145 89
imp 19140 19146
imp 19147 89
imp 19148 89
all 19149
imp 19150 89
ind 446
+ 58 0
= 19153 0
imp 19154 89
all 19155
imp 19156 89
imp 19157 89
imp 368 19158
imp 19159 89
spec 19149 0 1760
mp 368 1760 17424
* 193 0
+ 19163 0
= 19164 0
spec 19155 0 1760
* 6 0
+ 19167 0
= 19168 1
mul0 193
law 19170
add0 19163
law 19172
subst 19169 19163 0 19171 19173
mp 19165 19166 19174
intro 19175
mp 19157 19162 19176
intro 19177
mp 19160 19161 19178
intro 19179
mp 19151 19152 19180
+ 712 5
= 19182 249
imp 19183 89
all 19184
imp 19185 89
imp 19186 89
imp 16514 19187
imp 19188 89
imp 19189 89
all 19190
imp 19191 89
mp 440 1760 1760
intro 19193
intro 19194
mp 442 1760 19195
intro 19196
dne 19197
+ 13652 5
= 19199 702
imp 19200 89
all 19201
imp 19202 89
imp 19203 89
imp 16605 19204
imp 19205 89
imp 19206 89
all 19207
imp 19208 89
= 6 249
imp 19210 89
s 168
+ 19212 1
= 19213 702
imp 19214 89
all 19215
imp 19216 89
+ 712 168
= 19218 249
imp 19219 89
all 19220
imp 19221 89
imp 19222 89
imp 19217 19223
imp 19224 89
spec 19207 6 1760
imp 17458 89
= 10669 5
imp 19228 89
all 19229
imp 19230 89
imp 19227 19231
imp 12819 19232
spec 210 6 1760
spec 19233 249 19234
mp 12773 19235 1760
mp 19211 19236 1760
mp 19217 1760 19237
+ 435 6
= 19239 168
spec 19220 1 1760
+ 709 168
= 19242 1
s 436
s 13638
= 19245 193
refl 19244
law 19247
subst 19246 436 17 1760 19248
addS 435 5
law 19250
subst 19243 19244 168 19249 19251
mp 19240 19241 19252
intro 19253
mp 19222 19238 19254
intro 19255
mp 19225 19226 19256
intro 19257
mp 19209 1760 19258
intro 19259
+ 712 0
= 19261 249
imp 19262 89
all 19263
imp 19264 89
imp 19265 89
imp 14406 19266
imp 19267 89
spec 19207 0 1760
spec 368 112 1760
mp 14406 1760 19270
* 249 193
+ 19272 0
= 19273 168
spec 19263 193 1760
+ 14077 0
= 19276 1
+ 435 249
= 13921 1
+ 64 1
+ 64 168
= 19280 19281
= 1 702
= 1 168
refl 6
law 19285
subst 19284 6 249 1760 19286
refl 249
law 19288
subst 19283 249 6 19287 19289
+ 58 6
refl 19291
law 19292
subst 19282 6 249 19290 19293
subst 19279 19239 168 19252 19294
mulS 249 1
law 19296
add0 19272
law 19298
subst 19277 19272 19278 19297 19299
subst 19277 19278 168 19295 19300
mp 19274 19275 19301
intro 19302
mp 19265 19271 19303
intro 19304
mp 19268 19269 19305
intro 19306
mp 19209 1760 19307
intro 19308
mp 19211 19260 19309
intro 19310
dne 19311
mp 19209 1760 19312
intro 19313
gen 19314
mp 439 19198 19315
intro 19316
dne 19317
intro 19318
mp 442 1760 13810
intro 19320
dne 19321
mp 434 19319 19322
mp 19192 1760 19323
intro 19324
gen 19325
mp 445 1760 19326
intro 19327
dne 19328
intro 19329
gen 19330
mp 19136 19181 19331
gen 19332
mp 448 19124 19333
intro 19334
= 8 249
imp 19336 89
all 19337
imp 19338 89
imp 19339 416
imp 377 19340
all 19341
imp 19342 420
imp 19343 89
imp 19344 89
imp 377 19345
imp 19346 89
imp 19347 89
all 19348
imp 19349 89
imp 428 19350
all 19351
= 8 0
imp 19353 89
all 19354
imp 19355 89
imp 19356 416
imp 377 19357
all 19358
imp 19359 200
imp 19360 89
imp 19361 89
imp 377 19362
imp 19363 89
imp 19364 89
all 19365
imp 19366 89
ind 428
= 59 168
imp 19369 89
all 19370
imp 19371 89
imp 19356 19372
imp 377 19373
all 19374
imp 102 89
imp 19375 19376
imp 19377 89
imp 19378 89
imp 368 19379
imp 19380 89
spec 19365 193 1760
= 233 0
imp 19383 89
all 19384
imp 19385 89
spec 181 0 1760
imp 108 377
imp 373 19388
all 19389
spec 125 51 1760
spec 19390 1 19391
spec 19389 0 19392
mp 377 19393 1760
mp 19356 19394 1760
mp 19386 19387 19395
intro 19396
dne 19397
intro 19398
intro 19399
gen 19400
mp 19375 1760 19401
mp 102 19402 13442
intro 19403
mp 19378 19162 19404
intro 19405
mp 19381 19382 19406
intro 19407
mp 19367 19368 19408
= 8 702
imp 19410 89
all 19411
imp 19412 89
imp 19413 416
imp 377 19414
all 19415
imp 764 89
imp 19416 19417
imp 19418 89
imp 19419 89
imp 377 19420
imp 19421 89
imp 19422 89
all 19423
imp 19424 89
* 5 168
= 233 19426
imp 19427 89
all 19428
imp 19429 89
* 17 249
= 59 19431
imp 19432 89
all 19433
imp 19434 89
imp 19339 19435
imp 377 19436
all 19437
= 113 19426
imp 19439 89
all 19440
imp 19441 89
imp 19442 89
imp 19438 19443
imp 19444 89
imp 19445 89
imp 19430 19446
imp 19447 89
spec 19423 18705 1760
= 233 168
imp 19450 89
all 19451
imp 19452 89
spec 384 1 1760
spec 383 6 19454
mp 377 19455 1760
spec 368 5 1760
mp 19453 19456 19457
mp 19430 1760 19458
imp 19284 89
= 70 112
imp 19461 89
all 19462
imp 19463 89
= 70 148
imp 19465 89
all 19466
imp 19467 89
imp 19464 19468
spec 397 1 1760
spec 396 5 19470
spec 19469 168 19471
imp 510 562
imp 377 19473
spec 19474 1 1760
mp 377 19475 1760
spec 399 17 16726
spec 209 168 14183
mp 19339 19478 1760
mp 19460 19479 1760
mp 434 19477 19480
mp 412 19476 19481
mp 416 19472 19482
mp 19435 1760 19483
intro 19484
= 64 19426
spec 19433 5 1760
= 16847 19431
subst 4461 1 168 1760 4469
* 1 249
= 435 19490
spec 66 168 1760
spec 19491 5 19492
subst 19488 168 1 19489 19493
mp 19486 19487 19494
intro 19495
mp 19435 1760 19496
intro 19497
mp 19460 19485 19498
intro 19499
dne 19500
intro 19501
intro 19502
gen 19503
mp 19438 1760 19504
= 8 19426
imp 19506 89
all 19507
imp 19508 89
spec 12566 1 12567
spec 14348 18705 19510
mp 121 19511 1760
spec 407 1 1760
spec 406 6 19513
mp 19453 19514 19457
mp 19509 19512 19515
mp 19442 19505 19516
intro 19517
mp 19445 19459 19518
intro 19519
mp 19448 19449 19520
intro 19521
intro 19522
mp 121 1760 1760
intro 19524
intro 19525
mp 421 1760 19526
intro 19527
dne 19528
mp 121 19523 19529
intro 19530
mp 419 1760 1760
intro 19532
intro 19533
mp 421 1760 19534
intro 19535
dne 19536
mp 419 19531 19537
intro 19538
mp 422 1760 1760
intro 19540
intro 19541
mp 424 1760 19542
intro 19543
dne 19544
mp 422 19539 19545
intro 19546
mp 424 1760 12730
intro 19548
dne 19549
mp 377 19547 19550
intro 19551
mp 425 19552 1760
mp 19425 1760 19553
intro 19554
gen 19555
mp 427 1760 19556
intro 19557
dne 19558
intro 19559
gen 19560
mp 19352 19409 19561
gen 19562
mp 430 19335 19563
intro 19564
+ 14867 1
= 19566 69
imp 19567 89
all 19568
imp 19569 89
= 25 14867
imp 19571 89
all 19572
imp 19573 89
= 113 15698
imp 19575 89
all 19576
imp 19577 89
+ 15698 1
= 19579 5
imp 19580 89
all 19581
imp 19582 89
imp 19583 121
imp 19578 19584
spec 14349 14864 14350
spec 19585 59 19586
= 5 14864
spec 14190 14864 14191
= 1 14867
refl 14864
law 19591
subst 19590 14864 5 14890 19592
mp 19588 19589 19593
mp 19574 19587 19594
= 19579 148
imp 19596 89
all 19597
imp 19598 89
imp 377 19599
imp 16536 19600
= 147 15709
imp 19602 89
all 19603
imp 19604 89
imp 108 19605
imp 14398 19606
all 19607
= 4687 112
imp 19609 89
all 19610
imp 19611 89
+ 1483 1
= 19613 148
imp 19614 89
all 19615
imp 19616 89
imp 108 19617
imp 19612 19618
all 19619
all 19620
spec 157 5 1760
spec 19621 5 19622
spec 19608 51 19623
spec 19601 1 19624
mp 12765 19625 12767
mp 377 19626 1760
mp 19570 19595 19627
intro 19628
gen 19629
gen 19630
mp 408 19565 19631
intro 19632
+ 17461 1
= 19634 17459
imp 19635 89
all 19636
imp 19637 89
= 15576 18
imp 19639 89
all 19640
imp 19641 89
imp 19642 14346
all 19643
spec 166 5 1760
spec 19644 1 19645
spec 164 51 19646
= 169 17459
imp 19648 89
all 19649
imp 19650 89
= 19634 168
imp 19652 89
all 19653
imp 19654 89
+ 15861 1
= 19656 249
imp 19657 89
all 19658
imp 19659 89
= 19656 5
imp 19661 89
all 19662
imp 19663 89
imp 12819 19664
imp 19660 19665
+ 15032 1
= 19667 17
imp 19668 89
all 19669
imp 19670 89
= 19667 5
imp 19672 89
all 19673
imp 19674 89
imp 108 19675
imp 19671 19676
all 19677
spec 125 17459 1760
spec 19678 6 19679
spec 19666 17491 19680
= 17459 6
imp 17463 19664
spec 110 17459 1760
spec 19683 6 19684
subst 19284 6 3518 17480 19286
subst 17463 3518 6 19686 17460
mp 19682 19685 19687
mp 19655 19681 19688
= 7 17459
imp 19690 89
all 19691
imp 19692 89
= 250 168
imp 19694 89
all 19695
imp 19696 89
imp 186 12819
imp 19697 19698
spec 12828 193 12829
spec 19699 17491 19700
mp 173 19701 1760
= 193 17491
imp 17490 186
spec 110 193 1760
spec 19704 17491 19705
subst 17494 17491 233 17493 17508
subst 17490 233 17491 19707 17510
mp 19703 19706 19708
mp 19693 19702 19709
mp 19651 19689 19710
mp 19638 19647 19711
intro 19712
gen 19713
gen 19714
mp 401 19633 19715
intro 19716
= 15360 495
imp 19718 89
all 19719
imp 19720 89
* 112 64
= 19722 69
spec 19719 64 1760
* 127 15508
= 19725 1
* 386 5
* 15709 17
= 19728 16847
refl 19727
law 19730
subst 19729 386 17 1760 19731
= 1 19728
spec 16217 1 16218
spec 15744 5 19734
subst 19733 19727 19722 19735 19731
subst 19726 19727 69 19732 19736
mp 19723 19724 19737
intro 19738
mp 19721 1760 19739
intro 19740
gen 19741
mp 389 1760 19742
intro 19743
dne 19744
intro 19745
gen 19746
gen 19747
gen 19748
mp 398 19717 19749
intro 19750
+ 17019 1
= 19752 69
imp 19753 89
all 19754
imp 19755 89
= 233 17019
imp 19757 89
all 19758
imp 19759 89
= 19752 5
imp 19761 89
all 19762
imp 19763 89
imp 19764 377
imp 19760 19765
spec 19390 17019 19391
spec 19766 59 19767
= 51 17019
= 51 1
imp 19770 377
spec 110 51 1760
spec 19771 17019 19772
= 1 17019
refl 17019
law 19775
subst 19774 17019 51 17034 19776
mp 19769 19773 19777
mp 19760 19768 19778
= 19752 148
imp 19780 89
all 19781
imp 19782 89
imp 377 19783
imp 636 19784
= 14417 15709
imp 19786 89
all 19787
imp 19788 89
imp 108 19789
imp 506 19790
all 19791
spec 14432 5 14433
spec 19792 51 19793
spec 19785 1 19794
mp 373 19795 1760
mp 377 19796 1760
mp 19756 19779 19797
intro 19798
intro 19799
gen 19800
gen 19801
mp 385 19751 19802
intro 19803
imp 97 368
spec 175 0 1760
spec 19805 1 19806
mp 97 19807 16496
gen 19808
mp 369 19804 19809
intro 19810
= 51 225
imp 19812 89
all 19813
imp 19814 89
imp 19815 89
imp 223 19816
imp 19817 89
= 51 264
imp 19819 89
all 19820
imp 19821 89
imp 19822 89
imp 261 19823
imp 19824 89
+ 1774 3350
s 19826
+ 19827 1
= 19828 297
imp 19829 89
all 19830
imp 19831 89
+ 302 19826
= 51 19833
imp 19834 89
all 19835
imp 19836 89
imp 19837 89
imp 19832 19838
imp 19839 89
+ 17 5400
s 19841
+ 19842 1
= 19843 316
imp 19844 89
all 19845
imp 19846 89
+ 321 19841
= 278 19848
imp 19849 89
all 19850
imp 19851 89
imp 19852 89
imp 19847 19853
imp 19854 89
imp 19855 89
imp 19840 19856
imp 19857 89
imp 287 19858
imp 19825 19859
imp 254 19860
all 19861
all 19862
all 19863
imp 19818 339
imp 19865 89
imp 19866 89
imp 19864 19867
imp 19868 89
imp 19869 89
imp 248 19870
imp 19871 89
imp 19872 89
imp 19818 19873
imp 19874 89
imp 19875 89
all 19876
imp 19877 89
imp 19878 89
all 19879
imp 19880 89
imp 19881 89
all 19882
imp 19883 89
spec 360 51 1760
s 17019
= 217 19886
imp 19887 89
all 19888
imp 19889 89
* 1 19886
+ 19891 51
= 51 19892
imp 19893 89
all 19894
imp 19895 89
imp 19896 89
imp 19890 19897
imp 19898 89
* 249 51
s 19900
= 169 19901
imp 19902 89
all 19903
imp 19904 89
* 1 19901
+ 19906 17
= 51 19907
imp 19908 89
all 19909
imp 19910 89
imp 19911 89
imp 19905 19912
imp 19913 89
+ 14781 3401
s 19915
+ 19916 1
* 295 51
s 19918
= 19917 19919
imp 19920 89
all 19921
imp 19922 89
* 1 19919
+ 19924 19915
= 51 19925
imp 19926 89
all 19927
imp 19928 89
imp 19929 89
imp 19923 19930
imp 19931 89
+ 17 7838
s 19933
+ 19934 1
= 19935 316
imp 19936 89
all 19937
imp 19938 89
+ 321 19933
= 278 19940
imp 19941 89
all 19942
imp 19943 89
imp 19944 89
imp 19939 19945
imp 19946 89
imp 19947 89
imp 19932 19948
imp 19949 89
imp 287 19950
imp 19914 19951
imp 254 19952
all 19953
all 19954
all 19955
imp 19899 339
imp 19957 89
imp 19958 89
imp 19956 19959
imp 19960 89
imp 19961 89
imp 248 19962
imp 19963 89
imp 19964 89
imp 19899 19965
imp 19966 89
imp 19967 89
all 19968
imp 19969 89
imp 19970 89
all 19971
imp 19972 89
spec 19882 51 1760
= 0 241
imp 19975 89
all 19976
imp 19977 89
imp 19978 89
imp 239 19979
imp 19980 89
= 0 280
imp 19982 89
all 19983
imp 19984 89
imp 19985 89
imp 277 19986
imp 19987 89
+ 1486 15362
s 19989
+ 19990 1
= 19991 19919
imp 19992 89
all 19993
imp 19994 89
+ 19924 19989
= 51 19996
imp 19997 89
all 19998
imp 19999 89
imp 20000 89
imp 19995 20001
imp 20002 89
+ 17 1230
s 20004
+ 20005 1
= 20006 316
imp 20007 89
all 20008
imp 20009 89
+ 321 20004
= 0 20011
imp 20012 89
all 20013
imp 20014 89
imp 20015 89
imp 20010 20016
imp 20017 89
imp 20018 89
imp 20003 20019
imp 20020 89
imp 19988 20021
imp 19914 20022
imp 254 20023
all 20024
all 20025
all 20026
imp 19981 89
imp 19899 20028
imp 20029 89
imp 20030 89
imp 20027 20031
imp 20032 89
imp 20033 89
imp 19981 20034
imp 20035 89
imp 20036 89
imp 19899 20037
imp 20038 89
imp 20039 89
all 20040
imp 20041 89
spec 19971 0 1760
= 233 19886
imp 20044 89
all 20045
imp 20046 89
+ 19891 0
= 0 20048
imp 20049 89
all 20050
imp 20051 89
imp 20052 89
imp 20047 20053
imp 20054 89
= 7 19901
imp 20056 89
all 20057
imp 20058 89
+ 19906 5
= 0 20060
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
imp 20059 20065
imp 20066 89
+ 16255 15709
s 20068
+ 20069 1
= 20070 19919
imp 20071 89
all 20072
imp 20073 89
+ 19924 20068
= 51 20075
imp 20076 89
all 20077
imp 20078 89
imp 20079 89
imp 20074 20080
imp 20081 89
+ 17 14698
s 20083
+ 20084 1
= 20085 19919
imp 20086 89
all 20087
imp 20088 89
+ 19924 20083
= 0 20090
imp 20091 89
all 20092
imp 20093 89
imp 20094 89
imp 20089 20095
imp 20096 89
imp 20097 89
imp 20082 20098
imp 20099 89
imp 20067 20100
imp 19914 20101
imp 254 20102
all 20103
all 20104
all 20105
imp 20055 89
imp 19899 20107
imp 20108 89
imp 20109 89
imp 20106 20110
imp 20111 89
imp 20112 89
imp 20055 20113
imp 20114 89
imp 20115 89
imp 19899 20116
imp 20117 89
spec 20040 51 1760
+ 216 0
= 20120 19886
spec 19888 0 1760
= 20120 1
= 1 19886
= 19886 1
= 19886 193
refl 19886
law 20127
subst 20126 17019 51 17034 20128
subst 20125 216 3492 3543 20129
subst 20124 19886 3492 20130 20128
+ 3492 0
add0 3492
law 20133
= 20120 17496
refl 20120
law 20136
subst 20135 216 3492 3543 20137
subst 20123 20132 3492 20134 20138
subst 20123 3492 19886 20131 20139
mp 20121 20122 20140
intro 20141
mp 19890 1760 20142
* 0 19886
+ 20144 51
= 51 20145
spec 19894 0 1760
= 1 20145
= 20145 1
+ 0 51
spec 3 51 1760
= 20145 17491
= 20144 1
* 0 3492
spec 49 3492 1760
= 20144 48
refl 20144
law 20157
subst 20156 19886 3492 20130 20158
subst 20153 20154 0 20155 20159
refl 20145
law 20161
subst 20152 20144 0 20160 20162
subst 20149 20150 51 20151 20163
subst 20148 20145 51 20164 20162
mp 20146 20147 20165
intro 20166
mp 19896 20143 20167
intro 20168
mp 19899 1760 20169
= 3492 19886
spec 20045 51 1760
mp 20171 20172 20131
intro 20173
mp 20047 1760 20174
+ 20144 0
= 0 20176
spec 20050 0 1760
= 1 20176
= 20176 1
+ 0 0
add0 0
law 20182
= 20176 17496
refl 20176
law 20185
subst 20184 20144 0 20160 20186
subst 20180 20181 0 20183 20187
subst 20179 20176 0 20188 20186
mp 20177 20178 20189
intro 20190
mp 20052 20175 20191
intro 20192
mp 20055 1760 20193
= 250 112
imp 20195 89
all 20196
imp 20197 89
spec 181 17 1760
= 2 112
imp 20200 89
all 20201
imp 20202 89
= 703 0
imp 20204 89
all 20205
imp 20206 89
imp 97 8623
imp 20207 20208
spec 8636 0 8637
spec 20209 17 20210
mp 254 20211 1760
spec 97 17 1760
mp 20203 20212 20213
mp 20198 20199 20214
intro 20215
dne 20216
intro 20217
intro 20218
intro 20219
gen 20220
gen 20221
gen 20222
mp 20106 1760 20223
mp 20055 20170 20193
intro 20225
mp 20109 20224 20226
intro 20227
mp 20112 20194 20228
intro 20229
mp 20115 20170 20230
intro 20231
mp 20118 20119 20232
intro 20233
mp 20042 20043 20234
intro 20235
mp 19973 19974 20236
intro 20237
mp 19884 19885 20238
intro 20239
gen 20240
gen 20241
mp 364 19811 20242
intro 20243
spec 12828 1 12829
spec 16490 5 20245
spec 13175 1 13176
mp 108 20247 1760
mp 187 20248 1760
mp 186 20246 20249
mp 204 20250 1760
mp 12814 12815 20251
intro 20252
dne 20253
intro 20254
intro 20255
gen 20256
gen 20257
mp 215 20244 20258
intro 20259
mp 192 19020 1760
= 703 112
imp 20262 89
all 20263
imp 20264 89
spec 20263 1 1760
+ 702 5
= 20267 1
= 1 133
refl 135
law 20270
subst 20269 135 17 1760 20271
subst 3225 17 135 20272 3233
= 20267 128
+ 51 12573
+ 112 193
+ 127 6
= 1 20277
= 20277 1
+ 112 233
+ 127 3518
= 20281 1
+ 51 113
+ 51 12369
= 20284 233
spec 15256 1 15257
refl 20283
law 20287
subst 20285 113 12573 20286 20288
+ 127 233
+ 51 128
= 20290 20291
spec 15268 51 15269
spec 20292 1 20293
subst 20282 20283 20275 20289 20294
= 20277 128
refl 20276
law 20297
subst 20296 193 233 17510 20298
subst 20279 20280 20275 20295 20299
subst 20278 20276 20275 20300 20298
+ 15653 1
+ 15010 5
= 20303 1
+ 15010 1
= 20305 20291
spec 16894 112 16895
spec 20306 1 20307
subst 20304 20283 20275 20289 20308
= 20267 13
refl 250
law 20311
subst 20310 249 15653 15879 20312
subst 20268 20302 20275 20309 20313
subst 20268 20275 20276 20301 20314
subst 20274 193 5 18259 20315
subst 20268 135 17 20273 20316
mp 16485 20266 20317
intro 20318
mp 20265 1760 20319
intro 20320
gen 20321
mp 196 20261 20322
intro 20323
dne 20324
mp 16488 1760 20325
intro 20326
= 112 113
= 1 15865
refl 17466
law 20330
subst 20329 17466 17 17879 20331
subst 20328 0 1 19027 20332
subst 6247 25 5 1760 20333
mp 37 1760 20334
intro 20335
dne 20336
mp 16488 1760 20337
intro 20338
mp 192 20327 20339
intro 20340
dne 20341
mp 16488 1760 20342
intro 20343
gen 20344
mp 107 1760 20345
intro 20346
dne 20347
intro 20348
intro 20349
gen 20350
gen 20351
mp 211 20260 20352
intro 20353
imp 186 89
= 8 168
imp 20356 89
all 20357
imp 20358 89
imp 20355 20359
all 20360
imp 206 20361
all 20362
imp 97 89
imp 20364 19356
all 20365
ind 206
mp 97 1760 16496
intro 20368
dne 20369
intro 20370
gen 20371
mp 20366 20367 20372
= 25 249
imp 20374 89
all 20375
imp 20376 89
spec 175 1 1760
spec 174 17 20378
imp 19417 510
spec 20380 1 1760
imp 764 11358
spec 175 17 1760
spec 20382 1 20383
mp 121 20384 1760
subst 8623 193 5 18259 20385
mp 16488 1760 20386
intro 20387
mp 420 20381 20388
mp 412 20379 20389
subst 19413 193 5 18259 20390
mp 20377 1760 20391
intro 20392
gen 20393
mp 196 20261 20394
intro 20395
dne 20396
mp 20359 1760 20397
intro 20398
spec 97 6 1760
subst 19339 0 1 19027 20400
mp 20359 1760 20401
intro 20402
mp 192 20399 20403
intro 20404
dne 20405
intro 20406
gen 20407
intro 20408
gen 20409
mp 20363 20373 20410
mp 207 20354 20411
intro 20412
= 193 0
imp 20414 89
= 6 193
imp 20416 89
all 20417
imp 20418 89
imp 20415 20419
imp 198 20420
all 20421
= 0 0
imp 20423 89
= 0 193
imp 20425 89
all 20426
imp 20427 89
imp 20424 20428
ind 198
refl 0
law 20431
mp 20423 1760 20432
intro 20433
dne 20434
intro 20435
mp 20429 20430 20436
= 193 193
spec 20417 1 1760
refl 193
law 20440
mp 20438 20439 20441
intro 20442
intro 20443
intro 20444
gen 20445
mp 20422 20437 20446
mp 199 20413 20447
intro 20448
mp 186 20246 1760
spec 110 1 1760
spec 109 5 20451
subst 1772 5 1 1760 2719
mp 4461 20452 20453
mp 204 20450 20454
mp 12814 12815 20455
intro 20456
intro 20457
gen 20458
gen 20459
mp 190 20449 20460
intro 20461
nz 1
law 20463
+ 5 193
= 20465 17464
+ 1 6
= 20467 17496
= 6 0
imp 20468 20469
+ 1 168
= 20471 13
= 168 5
imp 20472 20473
all 20474
spec 46 193 1760
spec 20475 0 20476
spec 20470 5 20477
+ 17 6
= 20479 1
= 1 17466
refl 17464
law 20482
subst 20481 17464 5 17470 20483
subst 17442 5 17464 20484 1760
+ 17 3518
= 20486 1
+ 17 233
= 20488 17452
spec 15110 51 15111
spec 20489 1 20490
subst 20487 16344 17439 17450 20491
= 20479 25
refl 20465
law 20494
subst 20493 193 233 17510 20495
subst 20480 16343 17439 20492 20496
subst 20480 17439 7 17485 20497
subst 20480 7 17464 20485 20498
mp 20466 20478 20499
mp 20414 20464 20500
mp 89 1760 20501
intro 20502
gen 20503
mp 179 1760 20504
intro 20505
dne 20506
intro 20507
gen 20508
mp 182 20462 20509
intro 20510
spec 19695 1 1760
+ 249 5
= 20513 193
= 1 135
refl 25
law 20516
subst 20515 25 5 1760 20517
subst 1772 5 25 20518 2719
= 20513 1
+ 51 42
s 25
s 135
= 1 20523
= 20523 1
+ 42 51
+ 5 112
+ 20527 51
= 20528 1
+ 1 17443
spec 16345 17 16347
+ 1 17461
+ 5 15861
= 20533 8
refl 20532
law 20535
subst 20534 17461 17443 17874 20536
+ 20527 1
= 20538 15108
spec 22 17 14813
spec 20539 51 20540
subst 20529 20532 20530 20537 20541
subst 20529 20530 20521 20531 20542
s 42
= 1 20528
+ 42 0
s 20546
+ 20527 0
s 20548
= 20549 193
add0 42
law 20551
refl 20547
law 20553
subst 20550 20546 42 20552 20554
addS 42 0
law 20556
subst 20529 20547 20544 20555 20557
refl 20526
law 20559
subst 20545 20526 20544 20558 20560
= 20523 193
spec 12574 1 12575
refl 20522
law 20564
subst 20562 25 42 20563 20565
subst 20525 20544 20526 20561 20566
subst 20525 20526 20521 20543 20567
subst 20524 20522 20521 20568 20565
+ 15653 5
= 20570 1
+ 51 135
= 20572 233
refl 17452
law 20574
subst 20573 25 42 20563 20575
= 20302 20283
spec 16894 17 16895
spec 20577 1 20578
subst 20571 17452 20521 20576 20579
= 20513 13
refl 169
law 20582
subst 20581 168 17443 17889 20583
subst 20520 17451 20521 20580 20584
subst 20520 20521 20522 20569 20585
subst 20514 25 5 20519 20586
mp 170 20512 20587
intro 20588
mp 19697 1760 20589
intro 20590
gen 20591
mp 107 1760 20592
intro 20593
dne 20594
intro 20595
gen 20596
gen 20597
mp 176 20511 20598
intro 20599
spec 130 1 1760
+ 113 5
= 20602 18
= 15576 113
= 12369 112
imp 20604 20605
= 12223 8
= 12222 5
imp 20607 20608
all 20609
spec 40 113 1760
spec 20610 17 20611
spec 20606 5 20612
+ 12369 17
= 20614 1
+ 1 20527
+ 133 5
= 1 20617
= 20617 1
+ 17 127
+ 20620 5
= 20621 1
+ 5 12573
spec 32 112 15126
+ 17 12369
= 20625 25
refl 15108
law 20627
subst 20626 113 12573 20286 20628
+ 20620 1
+ 17 128
= 20630 20631
spec 14770 112 14771
spec 20632 1 20633
subst 20622 15108 20623 20629 20634
subst 20622 20623 20616 20624 20635
= 20617 13
spec 15256 5 15257
refl 159
law 20639
subst 20637 135 20527 20638 20640
subst 20619 20538 20616 20636 20641
subst 20618 159 20616 20642 20640
+ 12573 5
+ 5 127
+ 20645 17
= 20646 1
+ 1 135
+ 5 133
= 20649 8
refl 20648
law 20651
subst 20650 135 20527 20638 20652
+ 20645 1
= 20654 15277
spec 22 112 14813
spec 20655 5 20656
subst 20647 20648 20616 20653 20657
= 20614 42
refl 20602
law 20660
subst 20659 113 12573 20286 20661
subst 20615 20644 20616 20658 20662
subst 20615 20616 159 20643 20663
subst 20615 159 18 1760 20664
mp 20603 20613 20665
mp 114 20601 20666
intro 20667
mp 132 1760 20668
intro 20669
gen 20670
mp 162 1760 20671
intro 20672
dne 20673
intro 20674
gen 20675
gen 20676
gen 20677
mp 167 20600 20678
intro 20679
* 278 112
+ 20681 1
= 20682 146
imp 20683 89
all 20684
imp 20685 89
* 255 127
+ 20687 1
= 20688 20681
imp 20689 89
all 20690
imp 20691 89
+ 15484 15360
+ 20681 20693
= 20694 146
spec 20690 20693 1760
+ 15509 64
+ 20687 20697
= 20698 16002
= 1 14656
refl 618
law 20701
subst 20700 618 127 1760 20702
subst 7361 127 618 20703 7363
* 14656 5
+ 15509 20705
+ 20687 20706
* 14656 1
= 20707 20708
= 1 12369
refl 113
law 20711
subst 20710 113 17 1760 20712
subst 3225 17 113 20713 3233
= 20707 1
+ 15484 15624
+ 3683 20716
+ 64 20717
* 618 113
* 14656 12369
= 1 20720
= 20720 1
* 1737 12573
+ 17 255
* 20724 20645
= 20725 1
+ 64 15484
+ 3683 15624
+ 20727 20728
+ 15508 15509
* 127 255
+ 1230 20731
+ 20730 20732
= 20733 1
+ 15484 20728
+ 64 20735
+ 15509 20732
+ 15508 20737
= 20738 15527
+ 15509 14740
+ 1230 16879
= 20740 20741
spec 17933 3683 17934
spec 20742 15624 20743
refl 20736
law 20745
subst 20739 20735 20717 20744 20746
+ 20730 1
+ 15508 16879
= 20748 20749
spec 15644 15484 15645
spec 20750 20728 20751
subst 20734 20736 20718 20747 20752
* 5 12573
* 278 12573
+ 20754 20755
* 17 20645
* 255 20645
+ 20757 20758
= 20759 1
+ 20727 20755
+ 20730 20758
= 20762 20748
= 20758 1
+ 1231 20681
+ 3401 20687
= 20766 1
+ 3683 20681
+ 1230 20687
= 20769 14740
spec 15341 112 15342
refl 20768
law 20772
subst 20770 20681 15624 20771 20773
+ 1 20687
= 20766 20775
refl 20765
law 20777
subst 20776 1231 3683 15343 20778
subst 20767 20768 20728 20774 20779
spec 4021 1 4022
spec 4912 112 20781
subst 20764 20765 20728 20780 20782
refl 20761
law 20784
subst 20763 20755 20728 20783 20785
+ 1 20758
= 20759 20787
= 20757 1
+ 59 15484
+ 69 15509
= 20791 17753
refl 20790
law 20793
subst 20792 59 64 16939 20794
spec 14881 1 14882
spec 72 112 20796
subst 20789 20790 20727 20795 20797
refl 20756
law 20799
subst 20788 20754 20727 20798 20800
subst 20760 20761 20729 20786 20801
* 20724 1
+ 70 3369
= 20803 20804
* 135 1
+ 386 59
= 20806 20807
all 20808
spec 80 5 1760
spec 20809 278 20810
spec 20805 12573 20811
subst 20726 20756 20729 20802 20812
subst 20726 20729 20718 20753 20813
* 1737 113
* 20724 12369
= 20816 20803
refl 20815
law 20818
subst 20817 113 12573 20286 20819
* 1 12369
= 20720 20821
spec 4392 5 4393
refl 20719
law 20824
subst 20822 618 1737 20823 20825
subst 20722 20815 20723 20820 20826
subst 20722 20723 20718 20814 20827
subst 20721 20719 20718 20828 20825
+ 3683 15484
+ 64 20830
+ 15624 20831
+ 1230 15509
+ 15508 20833
+ 20731 20834
= 20835 1
+ 15624 20830
+ 64 20837
+ 20731 20833
+ 15508 20839
= 20840 15527
= 20839 1
+ 15624 15484
+ 3683 20843
+ 20731 15509
+ 1230 20845
= 20846 14740
+ 20731 1
+ 1 20731
= 20848 20849
spec 15 15624 1760
spec 20850 15484 20851
refl 20844
law 20853
subst 20847 20843 20716 20852 20854
+ 20731 14740
+ 1230 20848
= 20856 20857
+ 3795 8
+ 3795 1
+ 5 20860
= 20859 20861
all 20862
spec 34 15624 1760
spec 20863 3683 20864
spec 20858 15484 20865
subst 20842 20844 20717 20855 20866
refl 20838
law 20868
subst 20841 20837 20717 20867 20869
+ 20731 15527
+ 15508 20848
= 20871 20872
spec 20863 64 20864
spec 20873 20830 20874
subst 20836 20838 20718 20870 20875
* 618 1
+ 15484 20877
+ 15624 20878
+ 20731 20706
= 20880 20848
= 20706 1
+ 64 3683
+ 15484 20883
+ 15508 1230
+ 15509 20885
= 20886 1
+ 15484 3683
+ 64 20888
+ 15509 1230
+ 15508 20890
= 20891 15527
spec 17754 3683 17755
refl 20889
law 20894
subst 20892 20888 20830 20893 20895
+ 15509 15527
= 20897 20749
spec 17933 64 17934
spec 20898 3683 20899
subst 20887 20889 20831 20896 20900
= 20706 16879
= 20705 1
* 1737 1
* 20724 5
= 20905 1
+ 59 1231
+ 69 3401
= 20908 1
+ 64 1231
+ 15508 3401
= 20911 15527
refl 20910
law 20913
subst 20912 1231 3683 15343 20914
= 20908 15347
refl 20907
law 20917
subst 20916 59 64 16939 20918
subst 20909 20910 20883 20915 20919
spec 20805 1 20811
subst 20906 20907 20883 20920 20921
= 20705 64
refl 20877
law 20924
subst 20923 618 1737 20823 20925
subst 20903 20904 20883 20922 20926
refl 20878
law 20928
subst 20902 20877 20883 20927 20929
subst 20882 20884 20831 20901 20930
refl 20879
law 20932
subst 20881 20878 20831 20931 20933
+ 1 20706
= 20707 20935
+ 20681 20878
refl 20937
law 20938
subst 20936 20681 15624 20771 20939
subst 20715 20879 20832 20934 20940
subst 20715 20832 20718 20876 20941
subst 20715 20718 20719 20829 20942
subst 20709 113 17 20714 20943
subst 20699 618 127 20704 20944
mp 20695 20696 20945
intro 20946
mp 20692 1760 20947
intro 20948
gen 20949
mp 116 1760 20950
intro 20951
dne 20952
mp 20686 1760 20953
intro 20954
gen 20955
mp 131 1760 20956
intro 20957
dne 20958
intro 20959
intro 20960
gen 20961
gen 20962
gen 20963
gen 20964
mp 158 20680 20965
intro 20966
+ 278 112
+ 20968 1
= 20969 133
imp 20970 89
all 20971
imp 20972 89
+ 255 127
+ 20974 1
= 20975 20968
imp 20976 89
all 20977
imp 20978 89
+ 20968 8
= 20980 133
spec 20977 8 1760
+ 20974 18
= 20983 12573
+ 14656 1
= 20983 20985
= 20983 1
+ 112 278
+ 5 20988
+ 1 20989
+ 618 113
+ 14656 12369
= 1 20992
= 20992 1
+ 1737 12573
+ 20724 20645
= 20996 1
+ 1 20988
+ 5 20998
spec 32 20988 15126
+ 278 12573
+ 5 21001
+ 255 20645
+ 17 21003
= 21004 25
= 21003 1
+ 1 20968
+ 5 20974
= 21008 8
spec 4392 112 4393
refl 21007
law 21011
subst 21009 20968 20988 21010 21012
+ 5 3750
= 4882 21014
spec 3833 1 3834
spec 21015 112 21016
subst 21006 21007 20998 21013 21017
refl 21002
law 21019
subst 21005 21001 20998 21018 21020
+ 20724 1
+ 17 3750
= 21022 21023
spec 14770 278 14771
spec 21024 12573 21025
subst 20997 21002 20999 21021 21026
subst 20997 20999 20990 21000 21027
+ 1737 113
+ 20724 12369
= 21030 21022
refl 21029
law 21032
subst 21031 113 12573 20286 21033
+ 1 12369
= 20992 21035
refl 20991
law 21037
subst 21036 618 1737 20823 21038
subst 20994 21029 20995 21034 21039
subst 20994 20995 20990 21028 21040
subst 20993 20991 20990 21041 21038
+ 20988 13
+ 127 255
+ 21044 14822
= 21045 1
+ 1 1737
+ 112 21047
+ 5 20724
+ 127 21049
= 21050 1
+ 112 1737
+ 1 21052
+ 127 20724
+ 5 21054
= 21055 8
+ 127 25
= 21057 20631
spec 15268 5 15269
spec 21058 278 21059
refl 21053
law 21061
subst 21056 21052 20989 21060 21062
spec 15278 1737 15279
subst 21051 21053 20990 21063 21064
+ 278 13
+ 112 21066
+ 255 14822
+ 127 21068
= 21069 128
= 21068 1
+ 1 618
+ 5 14656
= 21073 8
refl 21072
law 21075
subst 21074 618 1737 20823 21076
spec 21015 5 21016
subst 21071 21072 21047 21077 21078
refl 21067
law 21080
subst 21070 21066 21047 21079 21081
+ 21044 1
+ 127 3750
= 21083 21084
+ 618 1
= 21086 15265
all 21087
spec 23 112 1760
spec 21088 278 21089
spec 21085 13 21090
subst 21046 21067 21048 21082 21091
subst 21046 21048 20990 21065 21092
+ 20988 8
+ 21044 18
= 21095 21083
refl 21094
law 21097
subst 21096 8 13 15068 21098
+ 1 18
= 20983 21100
refl 20980
law 21102
subst 21101 20968 20988 21010 21103
subst 20987 21094 21043 21099 21104
subst 20987 21043 20990 21093 21105
subst 20987 20990 20991 21042 21106
subst 20986 113 17 20714 21107
subst 20984 618 127 20704 21108
mp 20981 20982 21109
intro 21110
mp 20979 1760 21111
intro 21112
gen 21113
mp 116 1760 21114
intro 21115
dne 21116
mp 20973 1760 21117
intro 21118
gen 21119
mp 131 1760 21120
intro 21121
dne 21122
intro 21123
intro 21124
gen 21125
gen 21126
gen 21127
gen 21128
mp 145 20967 21129
intro 21130
= 15276 17
spec 19610 8 1760
+ 278 18
= 21134 1
= 21134 13
= 1 12222
subst 21137 12369 112 1760 12376
subst 2729 112 12369 21138 3217
+ 1 20645
+ 12222 5
= 1 21141
= 21141 1
+ 12570 5
= 21144 1
+ 5 1741
spec 32 127 15126
+ 17 618
= 21148 25
spec 15033 1 15034
refl 15277
law 21151
subst 21149 128 1741 21150 21152
+ 12570 1
+ 17 4687
= 21154 21155
spec 14770 127 14771
spec 21156 1 21157
subst 21145 15277 21146 21153 21158
subst 21145 21146 21140 21147 21159
= 21141 13
spec 15033 5 15034
refl 15576
law 21163
subst 21161 12369 20645 21162 21164
subst 21143 20654 21140 21160 21165
subst 21142 15576 21140 21166 21164
+ 127 13
+ 278 14822
= 21169 1
+ 5 12222
= 21171 8
refl 21035
law 21173
subst 21172 12369 20645 21162 21174
all 21015
spec 34 127 1760
spec 21176 1 21177
spec 15267 5 21178
subst 21170 21035 21140 21175 21179
= 21134 4687
refl 15276
law 21182
subst 21181 8 13 15068 21183
subst 21135 21168 21140 21180 21184
subst 21135 21140 15576 21167 21185
subst 21136 12369 112 21139 21186
subst 21135 113 17 20714 21187
mp 21132 21133 21188
intro 21189
mp 19612 1760 21190
intro 21191
gen 21192
mp 116 1760 21193
intro 21194
dne 21195
mp 14346 1760 21196
intro 21197
gen 21198
mp 116 1760 21199
intro 21200
dne 21201
intro 21202
intro 21203
gen 21204
gen 21205
gen 21206
mp 126 21131 21207
intro 21208
= 17464 1
spec 106 0 1760
= 17466 1
subst 21212 5 1 1760 17470
mp 21210 21211 21213
intro 21214
intro 21215
gen 21216
gen 21217
mp 111 21209 21218
intro 21219
= 17491 193
spec 100 51 1760
= 1 6
subst 21223 193 233 17510 20441
subst 17495 233 193 21224 17493
mp 21221 21222 21225
intro 21226
gen 21227
mp 103 21220 21228
intro 21229
spec 95 1 1760
spec 3 1 1760
mp 3 21231 21232
intro 21233
gen 21234
mp 98 21230 21235
intro 21236
= 17496 1
spec 90 0 1760
mp 21238 21239 17500
intro 21240
gen 21241
mp 93 21237 21242
intro 21243
* 69 193
* 5 193
* 17 21246
= 21245 21247
imp 84 21248
all 21249
* 59 0
* 1 0
* 5 21252
= 21251 21253
ind 84
* 69 0
= 21256 1
* 5 0
* 17 0
= 21259 70
= 1 21258
mul0 1
law 21262
refl 21252
law 21264
subst 21261 21252 0 21263 21265
refl 21258
law 21267
subst 21260 0 21252 21266 21268
= 1 21259
mul0 5
law 21271
subst 21270 21258 0 21272 21268
subst 19021 21258 21253 21269 21273
mul0 59
law 21275
subst 21257 0 21253 21274 21276
mp 21254 21255 21277
* 495 6
= 21279 1
+ 82 69
* 495 5
+ 21282 495
= 21283 1
+ 83 69
+ 18181 495
= 21286 1
+ 59 5
* 17 21288
+ 69 17
* 112 21290
= 21291 386
* 17 6
= 1 21293
mulS 5 1
law 21295
refl 21246
law 21297
subst 21294 21246 21288 21296 21298
refl 21289
law 21300
subst 21292 21288 21246 21299 21301
= 1 21291
+ 69 1
* 112 21304
+ 18181 386
= 21305 21306
spec 15712 59 15713
spec 21307 5 21308
subst 21303 21289 21285 21309 21301
subst 21287 21289 21247 21302 21310
= 21283 17244
refl 21281
law 21313
subst 21312 82 83 1760 21314
subst 21284 21285 21247 21311 21315
mulS 69 1
law 21317
subst 21280 21281 21247 21316 21318
intro 21319
gen 21320
mp 21250 21278 21321
gen 21322
gen 21323
mp 87 21244 21324
intro 21325
+ 112 17
* 21327 5
= 21328 1
* 1 18
* 5 21327
= 21331 1
+ 16847 64
+ 15484 15508
= 21334 1
+ 70 64
+ 148 15508
+ 148 1
= 21337 21338
spec 66 1 1760
spec 65 5 21340
refl 21336
law 21342
subst 21339 64 59 21341 21343
+ 1 15508
= 21334 21345
spec 65 17 21340
refl 21333
law 21348
subst 21346 16847 70 21347 21349
subst 21335 21336 77 21344 21350
* 5 113
+ 15484 59
= 21352 21353
spec 73 17 14918
spec 21354 5 21355
subst 21332 21333 77 21351 21356
* 21327 1
* 1 21327
= 21358 21359
spec 66 18 1760
spec 21360 1 21361
subst 21329 21330 77 21357 21362
gen 21363
gen 21364
gen 21365
mp 81 21326 21366
intro 21367
* 17 20465
* 17 193
+ 69 21370
= 21369 21371
imp 72 21372
all 21373
* 5 17496
+ 59 21258
= 21375 21376
ind 72
* 17 17464
= 21379 1
= 69 1
+ 59 0
+ 69 0
= 21383 21304
refl 21382
law 21385
subst 21384 0 21258 21273 21386
= 1 21383
add0 59
law 21389
subst 21388 21382 59 21390 21386
subst 21381 21382 21376 21387 21391
= 21379 70
refl 21375
law 21394
subst 21393 17496 1 17500 21395
subst 21380 59 21376 21392 21396
mp 21377 21378 21397
* 112 20479
= 21399 1
* 17 9
s 18
* 112 21402
= 21403 1
+ 68 17
* 112 18
+ 21406 112
= 21407 1
+ 71 17
+ 495 148
+ 21410 112
= 21411 1
+ 70 17
+ 69 21413
+ 148 112
+ 495 21415
+ 495 1
= 21416 21417
* 112 6
= 1 21419
mulS 17 1
law 21421
refl 21370
law 21423
subst 21420 21370 21413 21422 21424
refl 21414
law 21426
subst 21418 21413 21370 21425 21427
+ 21410 1
+ 495 21338
= 21429 21430
+ 15479 5
+ 21432 1
+ 15479 8
= 21433 21434
all 21435
spec 23 69 1760
spec 21436 70 21437
spec 21431 17 21438
subst 21412 21414 21371 21428 21439
= 21407 12573
refl 21405
law 21442
subst 21441 68 71 1760 21443
subst 21408 21409 21371 21440 21444
mulS 17 8
law 21446
subst 21404 21405 21371 21445 21447
= 21399 386
addS 5 1
law 21450
refl 21369
law 21452
subst 21449 20465 9 21451 21453
subst 21400 21401 21371 21448 21454
intro 21455
gen 21456
mp 21374 21398 21457
gen 21458
gen 21459
mp 75 21368 21460
intro 21461
= 21246 19047
imp 65 21463
all 21464
= 21252 48
ind 65
= 21258 1
* 0 5
= 1 21469
spec 49 1 1760
refl 48
law 21472
subst 21470 48 0 21471 21473
subst 21468 0 48 21474 21263
mp 21466 21467 21475
= 21293 1
= 21290 1
+ 64 5
* 6 17
= 1 21480
spec 62 1 1760
spec 61 5 21482
refl 19047
law 21484
subst 21481 19047 21479 21483 21485
= 21290 42
refl 21288
law 21488
subst 21487 59 64 1760 21489
subst 21478 21479 19047 21486 21490
subst 21477 21288 19047 21491 21296
intro 21492
gen 21493
mp 21465 21476 21494
gen 21495
mp 67 21462 21496
intro 21497
* 6 193
+ 21246 193
= 21499 21500
imp 61 21501
all 21502
+ 21252 0
= 19163 21504
ind 61
= 19167 1
+ 21258 0
= 1 21508
add0 21252
law 21510
refl 21504
law 21512
subst 21509 21504 21252 21511 21513
subst 19021 21252 21504 21514 21266
subst 21507 0 21504 21515 19171
mp 21505 21506 21516
* 168 6
= 21518 1
+ 17718 168
= 21520 1
+ 60 6
+ 69 5
+ 21523 168
= 21524 1
+ 60 5
s 21526
+ 21523 17
s 21528
= 21529 1
+ 21288 1
s 21531
+ 21290 5
s 21533
= 21534 1
+ 21288 193
+ 21290 6
= 21537 20467
refl 21536
law 21539
subst 21538 21288 21246 21299 21540
= 1 21537
addS 21288 1
law 21543
subst 21542 21536 21532 21544 21540
subst 21535 21536 21500 21541 21545
= 21529 193
+ 21523 1
+ 21304 5
= 21548 21549
+ 589 1
+ 21417 5
= 21551 21552
all 21553
spec 29 59 1760
spec 21554 1 21555
spec 21550 5 21556
refl 21527
law 21558
subst 21547 21526 21531 21557 21559
subst 21530 21532 21500 21546 21560
addS 60 5
law 21562
subst 21525 21527 21500 21561 21563
= 21520 20471
subst 21565 58 60 1760 19293
subst 21521 21522 21500 21564 21566
mulS 6 1
law 21568
subst 21519 19291 21500 21567 21569
intro 21570
gen 21571
mp 21503 21517 21572
gen 21573
mp 63 21498 21574
intro 21575
* 51 193
= 21577 193
imp 56 21578
all 21579
* 51 0
= 21581 0
ind 56
mul0 51
law 21584
mp 21582 21583 21585
* 51 6
= 21587 1
+ 55 51
+ 234 51
= 21590 1
+ 55 0
s 21592
+ 234 0
s 21594
= 21595 1
s 55
= 235 193
refl 21597
law 21599
subst 21598 55 1 1760 21600
= 21595 193
add0 55
law 21603
refl 21593
law 21605
subst 21602 21592 55 21604 21606
subst 21596 21597 193 21601 21607
addS 55 0
law 21609
subst 21591 21593 193 21608 21610
mulS 51 1
law 21612
subst 21588 21589 193 21611 21613
intro 21614
gen 21615
mp 21580 21586 21616
mp 57 21576 21617
intro 21618
= 14864 1
+ 21252 1
+ 21258 5
= 21622 1
= 21622 13
refl 21621
law 21625
subst 21624 21252 0 21263 21626
subst 21623 2 1 21232 21627
mulS 1 0
law 21629
subst 21620 21621 1 21628 21630
gen 21631
mp 54 21619 21632
intro 21633
* 0 193
= 21635 0
imp 49 21636
all 21637
* 0 0
= 21639 0
ind 49
mul0 0
law 21642
mp 21640 21641 21643
* 0 6
= 21645 1
+ 48 0
+ 21469 0
= 21648 1
add0 48
law 21650
subst 21649 48 0 1760 21651
mulS 0 1
law 21653
subst 21646 21647 0 21652 21654
intro 21655
gen 21656
mp 21638 21644 21657
mp 50 21634 21658
intro 21659
= 113 25
imp 21661 13637
= 128 8
imp 21663 6105
all 21664
spec 40 17 1760
spec 21665 5 21666
spec 21662 1 21667
= 135 1
= 20527 1
spec 14 5 17492
subst 21670 13 8 21671 1760
subst 21669 42 8 21672 20563
mp 36 21668 21673
intro 21674
gen 21675
gen 21676
gen 21677
mp 47 21660 21678
intro 21679
+ 17 193
= 21681 20465
imp 21682 37
imp 38 21683
all 21684
= 17464 17496
imp 21686 104
ind 38
subst 21212 17496 1 17500 1760
subst 1405 17464 1 21689 20484
intro 21690
mp 21687 21688 21691
= 20522 9
inj 25 8
law 21694
+ 112 6
= 21696 1
subst 21697 20465 9 21451 1760
= 1 21696
addS 17 1
law 21700
refl 21681
law 21702
subst 21699 21681 20522 21701 21703
subst 20525 21681 9 21698 21704
mp 21693 21695 21705
mp 36 1760 21706
intro 21707
intro 21708
gen 21709
mp 21685 21692 21710
gen 21711
gen 21712
mp 41 21680 21713
intro 21714
+ 112 18
= 21716 1
+ 21327 5
= 21718 1
+ 14822 1
+ 17 112
+ 21721 1
= 21722 15554
spec 14770 17 14771
spec 21723 1 21724
= 21718 13
spec 12574 5 12575
refl 19
law 21728
subst 21726 18 14822 21727 21729
subst 21719 21720 31 21725 21730
= 1 21718
+ 21327 1
= 21733 15553
spec 15578 5 15579
spec 21734 1 21735
subst 21732 19 20 21736 21729
subst 21717 19 31 21731 21737
gen 21738
gen 21739
gen 21740
mp 35 21715 21741
intro 21742
+ 17 13
+ 135 17
= 1 21745
spec 15578 1 15579
spec 14769 5 21747
refl 26
law 21749
subst 21746 26 21744 21748 21750
= 21716 113
refl 20
law 21753
subst 21752 8 13 15068 21754
subst 21717 21744 26 21751 21755
subst 21719 20 26 21756 21736
gen 21757
gen 21758
gen 21759
mp 30 21743 21760
intro 21761
+ 18 193
+ 17 20465
= 21763 21764
imp 21 21765
all 21766
+ 8 0
+ 5 17496
= 21768 21769
ind 21
+ 18 0
= 21772 1
= 18 25
= 1 17464
refl 17496
law 21776
subst 21775 17496 1 17500 21777
refl 8
law 21779
subst 21774 1 17496 21778 21780
add0 8
law 21782
subst 21773 8 21769 21781 21783
mp 21770 21771 21784
+ 21327 6
= 21786 1
s 19
s 21718
= 21789 1
s 20
s 21716
= 21792 1
+ 17 9
+ 112 21402
= 21795 113
= 1 20479
subst 21797 20465 9 21451 20495
refl 21794
law 21799
subst 21796 9 20465 21798 21800
= 1 21795
addS 17 8
law 21803
subst 21802 21794 21791 21804 21800
subst 21793 21794 21764 21801 21805
= 21789 193
refl 21788
law 21808
subst 21807 19 20 1760 21809
subst 21790 21791 21764 21806 21810
addS 18 1
law 21812
subst 21787 21788 21764 21811 21813
intro 21814
gen 21815
mp 21767 21785 21816
gen 21817
gen 21818
mp 24 21762 21819
intro 21820
= 20465 17434
imp 14 21822
all 21823
= 17496 2
ind 14
+ 0 5
= 1 21827
refl 2
law 21829
subst 21828 2 1 21232 21830
subst 21210 1 2 21831 17500
mp 21825 21826 21832
= 21402 1
s 13
= 1 17437
spec 11 1 1760
spec 10 5 21837
subst 21836 17434 21835 21838 17512
= 21402 193
refl 9
law 21841
subst 21840 8 13 1760 21842
subst 21834 21835 17434 21839 21843
subst 20480 9 17434 21844 21451
intro 21845
gen 21846
mp 21824 21833 21847
gen 21848
mp 16 21821 21849
intro 21850
+ 6 193
s 20465
= 21852 21853
imp 10 21854
all 21855
+ 193 0
= 21857 17497
ind 10
+ 6 0
= 21860 1
subst 20416 1 17496 21778 20441
add0 193
law 21863
subst 21861 193 17497 21862 21864
mp 21858 21859 21865
+ 168 6
= 21867 1
s 7
s 17440
= 21870 1
s 9
s 21402
= 21873 193
refl 21872
law 21875
subst 21874 9 20465 21798 21876
= 21870 193
refl 21869
law 21879
subst 21878 7 9 1760 21880
subst 21871 21872 21853 21877 21881
addS 6 1
law 21883
subst 21868 21869 21853 21882 21884
intro 21885
gen 21886
mp 21856 21866 21887
gen 21888
mp 12 21851 21889
intro 21890
+ 0 193
= 21892 193
imp 3 21893
all 21894
= 20181 0
ind 3
mp 21896 21897 20183
+ 0 6
= 21899 1
s 2
s 21827
= 21902 193
refl 21901
law 21904
subst 21903 2 1 1760 21905
addS 0 1
law 21907
subst 21900 21901 193 21906 21908
intro 21909
gen 21910
mp 21895 21898 21911
mp 4 21891 21912"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ n13) * n10))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n15)) → False)) → False) → False)) → False) → ((((((∀ n16 : Nat, ((((Nat.succ ((n14 * n0) + (n1 * n15))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + ((n14 * n0) + (n1 * n15)))) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + (n15 * n0))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + (n15 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n13 : Nat, ((((Nat.succ n3) + n13) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n2) * n10))) + n3)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ n2)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ n13) * n10))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n15)) → False)) → False) → False)) → False) → ((((((∀ n16 : Nat, ((((Nat.succ ((n14 * n0) + (n1 * n15))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + ((n14 * n0) + (n1 * n15)))) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + (n15 * n0))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + (n15 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n13 : Nat, ((((Nat.succ n5) + n13) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n10))) + n5)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n6) + n13) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n12))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ (Nat.succ n2))) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ n13) * n10))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n15)) → False)) → False) → False)) → False) → ((((((∀ n16 : Nat, ((((Nat.succ ((n14 * n0) + (n1 * n15))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + ((n14 * n0) + (n1 * n15)))) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + (n15 * n0))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + (n15 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n13 : Nat, ((((Nat.succ n7) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n10))) + n7)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 + n3) = (((Nat.succ (Nat.succ 0)) * n0) * n5)) → (((n8 + n4) = (((Nat.succ (Nat.succ 0)) * n0) * n6)) → False)) → False)))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → ((∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ n13) * n10))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n15)))) → (((∃ n16 : Nat, (((Nat.succ ((n14 * n0) + (n1 * n15))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + ((n14 * n0) + (n1 * n15)))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + (n15 * n0))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + (n15 * n0))))))))))))) ∧ (((∃ n13 : Nat, (((Nat.succ n3) + n13) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n2) * n10))) + n3)))) ∧ ((∃ n13 : Nat, (((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n4)))))))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ n2))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ n13) * n10))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n15)))) → (((∃ n16 : Nat, (((Nat.succ ((n14 * n0) + (n1 * n15))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + ((n14 * n0) + (n1 * n15)))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + (n15 * n0))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + (n15 * n0))))))))))))) ∧ (((∃ n13 : Nat, (((Nat.succ n5) + n13) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n10))) + n5)))) ∧ ((∃ n13 : Nat, (((Nat.succ n6) + n13) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n12))) + n6)))))))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ (Nat.succ n2)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ n13) * n10))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n15)))) → (((∃ n16 : Nat, (((Nat.succ ((n14 * n0) + (n1 * n15))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + ((n14 * n0) + (n1 * n15)))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + (n15 * n0))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + (n15 * n0))))))))))))) ∧ (((∃ n13 : Nat, (((Nat.succ n7) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n10))) + n7)))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n12))) + n8)))))))))))) → (((n7 + n3) = (((Nat.succ (Nat.succ 0)) * n0) * n5)) ∧ ((n8 + n4) = (((Nat.succ (Nat.succ 0)) * n0) * n6))))))))))))))))) :=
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
