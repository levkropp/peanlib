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
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
s 4
= 10 3
v n1
* 10 12
+ 13 0
= 1 14
imp 11 15
+ 4 1
= 17 10
imp 18 6
all 19
imp 20 6
s 12
+ 22 1
= 23 10
imp 24 6
all 25
imp 26 6
* 10 1
+ 28 12
* 10 0
v n3
+ 30 31
= 29 32
imp 33 6
all 34
imp 35 6
imp 36 6
imp 27 37
imp 38 6
imp 21 39
imp 40 6
imp 16 41
imp 42 6
= 1 0
imp 43 44
all 45
imp 9 46
all 47
all 48"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 155 5
imp 169 89
all 170
imp 171 89
imp 99 89
imp 172 173
all 174
all 175
= 1 0
imp 177 89
s 1
= 5 179
imp 180 89
all 181
imp 182 89
imp 178 183
all 184
imp 103 89
= 8 17
imp 187 89
all 188
imp 189 89
imp 186 190
all 191
all 192
imp 173 172
imp 103 194
all 195
all 196
imp 190 99
imp 103 198
all 199
all 200
+ 51 1
= 202 5
imp 203 89
all 204
imp 205 89
imp 206 183
all 207
= 7 17
imp 209 89
all 210
imp 211 89
imp 186 212
all 213
all 214
s 122
+ 216 1
v n5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 216 5
+ 224 107
= 225 218
* 216 1
+ 227 17
= 228 218
imp 229 190
imp 226 230
imp 223 231
all 232
all 233
all 234
all 235
all 236
all 237
s 107
+ 239 1
= 240 218
imp 241 89
all 242
imp 243 89
* 122 107
+ 245 17
= 246 218
imp 247 89
imp 244 248
imp 249 89
= 7 218
imp 251 89
all 252
imp 253 89
* 122 5
+ 255 1
= 256 218
imp 257 89
imp 254 258
imp 259 89
= 107 5
= 17 1
imp 262 89
imp 261 263
imp 264 89
imp 260 265
imp 250 266
all 267
all 268
all 269
all 270
all 271
all 272
= 17 0
= 5 107
imp 274 275
= 202 107
imp 277 89
all 278
imp 279 89
= 155 107
imp 281 89
all 282
imp 283 89
* 107 1
+ 285 17
= 286 122
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
imp 280 293
imp 294 89
imp 276 295
imp 296 89
= 1 107
imp 274 298
= 7 107
imp 300 89
all 301
imp 302 89
+ 285 5
= 304 122
imp 305 89
all 306
imp 307 89
imp 308 89
imp 303 309
imp 310 89
imp 280 311
imp 312 89
imp 299 313
imp 314 89
imp 315 99
imp 297 316
all 317
all 318
all 319
all 320
+ 69 1
= 322 107
imp 323 89
imp 303 324
imp 325 89
imp 326 315
all 327
all 328
all 329
all 330
s 51
= 332 0
* 332 5
+ 334 17
= 17 335
imp 333 336
= 202 332
imp 338 89
all 339
imp 340 89
= 240 332
imp 342 89
all 343
imp 344 89
* 332 1
+ 346 107
* 332 17
+ 348 107
= 347 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 345 354
imp 355 89
imp 341 356
imp 357 89
imp 337 358
imp 359 89
= 1 335
imp 333 361
= 7 332
imp 363 89
all 364
imp 365 89
+ 346 5
= 367 349
imp 368 89
all 369
imp 370 89
imp 371 89
imp 366 372
imp 373 89
imp 341 374
imp 375 89
imp 362 376
imp 377 89
= 5 349
imp 333 379
= 155 332
imp 381 89
all 382
imp 383 89
+ 346 17
* 332 107
+ 386 122
= 385 387
imp 388 89
all 389
imp 390 89
imp 391 89
imp 384 392
imp 393 89
imp 341 394
imp 395 89
imp 380 396
imp 397 89
= 1 349
imp 333 399
= 367 387
imp 401 89
all 402
imp 403 89
imp 404 89
imp 366 405
imp 406 89
imp 341 407
imp 408 89
imp 400 409
imp 410 89
imp 411 99
imp 398 412
= 5 387
imp 333 414
* 332 122
+ 416 218
= 385 417
imp 418 89
all 419
imp 420 89
imp 421 89
imp 384 422
imp 423 89
imp 341 424
imp 425 89
imp 415 426
imp 427 89
= 1 387
imp 333 429
= 367 417
imp 431 89
all 432
imp 433 89
imp 434 89
imp 366 435
imp 436 89
imp 341 437
imp 438 89
imp 430 439
imp 440 89
imp 441 99
imp 428 442
all 443
= 5 417
imp 274 445
* 332 218
v n6
+ 447 448
= 286 449
imp 450 89
all 451
imp 452 89
imp 453 89
imp 284 454
imp 455 89
imp 280 456
imp 457 89
imp 446 458
imp 459 89
= 1 417
imp 274 461
= 304 449
imp 463 89
all 464
imp 465 89
imp 466 89
imp 303 467
imp 468 89
imp 280 469
imp 470 89
imp 462 471
imp 472 89
imp 473 99
imp 460 474
all 475
all 476
hyp
spec 320 335 478
spec 477 332 479
spec 444 1 480
spec 413 17 481
mp 378 482 478
= 335 335
imp 484 89
imp 345 485
imp 486 89
+ 348 1
= 488 349
imp 489 89
imp 366 490
imp 491 89
imp 492 411
+ 334 1
= 494 387
imp 495 89
imp 366 496
imp 497 89
imp 498 441
all 499
= 322 417
imp 501 89
imp 303 502
imp 503 89
imp 504 473
all 505
all 506
spec 330 335 478
spec 507 332 508
spec 500 5 509
spec 493 17 510
= 108 51
imp 512 89
all 513
imp 514 89
= 123 5
imp 516 89
all 517
imp 518 89
= 217 6
imp 520 89
all 521
imp 522 89
imp 519 523
spec 161 17 478
spec 524 51 525
mp 515 526 478
mp 345 478 527
refl 335
law 529
mp 484 528 530
intro 531
mp 487 511 532
mp 360 483 533
intro 534
gen 535
intro 536
gen 537
gen 538
intro 539
= 0 17
= 0 1
imp 542 89
imp 206 543
spec 175 0 478
spec 544 17 545
= 202 6
imp 547 89
all 548
imp 549 89
= 202 154
imp 551 89
all 552
imp 553 89
imp 172 206
imp 554 555
= 202 17
imp 557 89
all 558
imp 559 89
imp 103 206
imp 560 561
all 562
spec 120 51 478
spec 563 179 564
spec 556 17 565
imp 97 550
spec 161 0 478
spec 567 1 568
spec 97 1 478
mp 97 569 570
mp 550 566 571
mp 303 478 478
intro 573
intro 574
mp 325 478 575
intro 576
dne 577
mp 303 572 578
mp 280 546 579
refl 17
law 581
subst 298 17 0 478 582
mp 541 580 583
intro 584
dne 585
intro 586
mp 299 478 587
mp 303 478 578
spec 306 5 478
mp 323 478 478
intro 591
intro 592
mp 325 478 593
intro 594
dne 595
mp 323 590 596
intro 597
mp 308 589 598
intro 599
intro 600
mp 312 588 601
intro 602
intro 603
gen 604
gen 605
gen 606
gen 607
mp 331 540 608
intro 609
imp 274 89
= 240 122
imp 612 89
all 613
imp 614 89
imp 615 288
imp 616 89
= 155 122
imp 618 89
all 619
imp 620 89
* 122 1
+ 622 17
= 623 218
imp 624 89
all 625
imp 626 89
imp 627 89
imp 621 628
imp 629 89
= 107 17
imp 244 625
imp 632 89
imp 631 89
imp 99 634
= 217 218
imp 636 89
all 637
imp 638 89
+ 255 107
= 640 218
imp 641 89
imp 639 642
imp 643 89
+ 219 1
= 645 448
imp 646 89
all 647
imp 648 89
* 218 17
+ 650 122
= 651 448
imp 652 89
imp 649 653
imp 654 89
= 7 448
imp 656 89
all 657
imp 658 89
* 218 5
+ 660 1
= 661 448
imp 662 89
imp 659 663
imp 664 89
= 122 1
imp 666 89
imp 37 667
imp 668 89
imp 665 669
imp 655 670
s 448
+ 672 1
v n7
= 673 674
imp 675 89
all 676
imp 677 89
* 448 107
+ 679 218
= 680 674
imp 681 89
imp 678 682
imp 683 89
= 7 674
imp 685 89
all 686
imp 687 89
* 448 5
+ 689 1
= 690 674
imp 691 89
imp 688 692
imp 693 89
= 218 1
imp 695 89
imp 261 696
imp 697 89
imp 694 698
imp 684 699
all 700
v n8
= 240 702
imp 703 89
all 704
imp 705 89
* 674 122
+ 707 17
= 708 702
imp 709 89
imp 706 710
imp 711 89
= 7 702
imp 713 89
all 714
imp 715 89
* 674 5
+ 717 1
= 718 702
imp 719 89
imp 716 720
imp 721 89
= 122 5
imp 723 263
imp 724 89
imp 722 725
imp 712 726
all 727
all 728
v n9
= 240 730
imp 731 89
all 732
imp 733 89
* 702 107
+ 735 17
= 736 730
imp 737 89
imp 734 738
imp 739 89
= 7 730
imp 741 89
all 742
imp 743 89
* 702 5
+ 745 1
= 746 730
imp 747 89
imp 744 748
imp 749 89
imp 750 265
imp 740 751
all 752
all 753
all 754
v n10
= 246 756
imp 757 89
imp 244 758
imp 759 89
= 256 756
imp 761 89
imp 254 762
imp 763 89
imp 764 265
imp 760 765
all 766
all 767
all 768
all 769
spec 272 218 478
spec 770 122 771
spec 755 5 772
spec 729 107 773
spec 701 1 774
spec 671 17 775
mp 644 776 478
mp 633 777 478
mp 631 478 478
intro 779
intro 780
mp 635 778 781
intro 782
dne 783
intro 784
mp 244 478 478
mp 624 786 478
intro 787
mp 633 785 788
mp 631 478 789
intro 790
gen 791
mp 626 478 792
intro 793
dne 794
intro 795
mp 627 478 478
intro 797
intro 798
mp 629 478 799
intro 800
dne 801
mp 627 796 802
intro 803
mp 621 478 478
intro 805
intro 806
mp 629 478 807
intro 808
dne 809
mp 621 804 810
intro 811
= 202 122
imp 813 89
all 814
imp 815 89
= 107 0
= 5 122
imp 817 818
imp 816 630
imp 820 89
imp 819 821
mp 820 478 478
intro 823
intro 824
mp 822 478 825
intro 826
dne 827
= 0 107
imp 829 89
= 2 122
imp 831 89
all 832
imp 833 89
imp 543 206
imp 97 835
spec 196 0 478
spec 836 107 837
spec 97 107 478
mp 834 838 839
refl 0
law 841
subst 177 0 107 478 842
mp 817 478 843
intro 844
mp 830 840 845
mp 816 828 846
mp 630 812 847
intro 848
mp 615 478 478
mp 287 850 478
intro 851
mp 617 849 852
mp 37 478 853
intro 854
gen 855
mp 289 478 856
intro 857
dne 858
intro 859
mp 290 478 478
intro 861
intro 862
mp 292 478 863
intro 864
dne 865
mp 290 860 866
intro 867
mp 284 478 478
intro 869
intro 870
mp 292 478 871
intro 872
dne 873
mp 284 868 874
intro 875
mp 294 478 478
intro 877
intro 878
mp 296 478 879
intro 880
dne 881
imp 541 89
= 2 107
imp 884 89
all 885
imp 886 89
spec 836 17 837
spec 97 17 478
mp 887 888 889
subst 177 0 17 478 842
mp 274 478 891
intro 892
mp 883 890 893
mp 280 882 894
mp 293 876 895
mp 99 478 896
intro 897
= 1 5
mp 299 478 478
intro 900
intro 901
mp 314 478 902
intro 903
dne 904
mp 274 905 478
refl 1
law 907
subst 899 1 107 906 908
mp 276 478 478
intro 910
intro 911
mp 296 478 912
intro 913
dne 914
mp 274 915 478
subst 262 107 1 909 916
mp 99 478 917
intro 918
mp 611 898 919
intro 920
dne 921
intro 922
intro 923
gen 924
gen 925
gen 926
gen 927
mp 321 610 928
intro 929
= 218 179
imp 931 89
all 932
= 202 218
imp 934 89
all 935
imp 936 89
spec 207 122 478
= 202 239
imp 939 89
all 940
imp 941 89
= 202 216
imp 943 89
all 944
imp 945 89
= 217 5
imp 947 89
all 948
imp 949 89
imp 950 206
imp 946 951
spec 563 154 564
spec 952 122 953
spec 567 17 568
mp 887 955 889
mp 942 954 956
intro 786
intro 958
mp 249 478 959
intro 960
dne 961
mp 244 957 962
mp 937 938 963
= 122 17
imp 261 89
imp 965 966
imp 967 89
* 179 122
+ 969 107
= 970 448
imp 971 89
imp 523 972
imp 973 89
* 179 17
+ 975 5
= 976 448
imp 977 89
imp 159 978
imp 979 89
= 108 218
imp 981 89
all 982
imp 983 89
+ 218 1
= 985 107
imp 986 89
all 987
imp 988 89
+ 448 1
= 990 5
imp 991 89
all 992
imp 993 89
= 8 448
imp 995 89
all 996
imp 997 89
imp 998 695
imp 994 999
spec 200 122 478
spec 1000 17 1001
= 240 154
imp 1003 89
all 1004
imp 1005 89
* 6 107
+ 1007 17
= 1008 674
+ 58 122
= 1010 674
= 8 122
imp 1012 89
all 1013
imp 1014 89
imp 1011 1015
imp 1009 1016
imp 1006 1017
= 217 239
imp 1019 89
all 1020
imp 1021 89
* 154 5
+ 1023 107
= 1024 702
* 154 1
+ 1026 218
= 1027 702
imp 1028 190
imp 1025 1029
imp 1022 1030
all 1031
= 645 216
imp 1033 89
all 1034
imp 1035 89
* 239 5
+ 1037 122
= 1038 730
* 239 1
+ 1040 17
= 1041 730
imp 1042 190
imp 1039 1043
imp 1036 1044
all 1045
all 1046
= 225 756
= 228 756
imp 1049 190
imp 1048 1050
imp 223 1051
all 1052
all 1053
all 1054
v n11
= 225 1056
= 228 1056
imp 1058 190
imp 1057 1059
imp 223 1060
all 1061
all 1062
all 1063
all 1064
spec 237 448 478
spec 1065 1 1066
spec 1055 5 1067
spec 1047 107 1068
spec 1032 17 1069
spec 1018 122 1070
mp 159 1071 478
mp 977 1072 478
mp 971 1073 478
mp 989 1002 1074
= 645 154
imp 1076 89
all 1077
imp 1078 89
* 6 218
+ 1080 122
= 1081 674
+ 58 17
= 1083 674
imp 1084 998
imp 1082 1085
imp 1079 1086
= 673 239
imp 1088 89
all 1089
imp 1090 89
+ 1023 218
= 1092 702
+ 1026 107
= 1094 702
imp 1095 190
imp 1093 1096
imp 1091 1097
all 1098
s 674
+ 1100 1
= 1101 216
imp 1102 89
all 1103
imp 1104 89
+ 1037 448
= 1106 730
imp 1107 1043
imp 1105 1108
all 1109
all 1110
spec 1055 107 1067
spec 1111 5 1112
spec 1099 122 1113
spec 1087 17 1114
mp 523 1115 478
mp 971 1116 478
mp 977 1117 478
mp 984 1075 1118
mp 965 478 1119
+ 969 5
= 970 1121
+ 1 122
= 1123 42
imp 1124 965
+ 1 218
= 1126 13
= 218 5
imp 1127 1128
all 1129
spec 46 107 478
spec 1130 5 1131
spec 1125 969 1132
= 1081 1
= 674 1
= 1008 1083
= 1 218
refl 122
law 1138
subst 1137 122 17 1119 1139
refl 976
law 1141
subst 1136 17 122 1140 1142
= 1 1008
subst 1144 976 448 478 1142
subst 1135 976 1121 1143 1145
subst 1134 448 1121 1146 478
mp 1122 1133 1147
mp 261 1120 1148
intro 1149
intro 1150
mp 977 478 478
intro 1152
intro 1153
mp 979 478 1154
intro 1155
dne 1156
mp 977 1151 1157
intro 1158
mp 159 478 478
intro 1160
intro 1161
mp 979 478 1162
intro 1163
dne 1164
mp 159 1159 1165
intro 1166
= 240 5
imp 1168 89
all 1169
imp 1170 89
* 1 107
+ 1172 17
= 1173 674
imp 1174 89
imp 1171 1175
imp 1176 89
subst 1177 218 179 478 478
mp 980 1167 1178
intro 1179
mp 971 478 478
intro 1181
intro 1182
mp 973 478 1183
intro 1184
dne 1185
mp 971 1180 1186
intro 1187
mp 523 478 478
intro 1189
intro 1190
mp 973 478 1191
intro 1192
dne 1193
mp 523 1188 1194
intro 1195
= 645 5
imp 1197 89
all 1198
imp 1199 89
* 1 218
+ 1201 122
= 1202 674
imp 1203 89
imp 1200 1204
imp 1205 89
subst 1206 218 179 478 478
mp 974 1196 1207
mp 968 478 1208
intro 1209
gen 1210
mp 933 964 1211
intro 1212
dne 1213
intro 1214
intro 1215
gen 1216
gen 1217
gen 1218
gen 1219
gen 1220
gen 1221
mp 273 930 1222
intro 1223
* 219 17
+ 1225 122
s 1226
+ 1227 1
= 1228 1226
imp 1229 89
all 1230
imp 1231 89
spec 167 225 478
* 219 5
+ 1234 107
+ 1235 1
= 1236 1226
imp 1237 89
all 1238
imp 1239 89
= 1228 1235
imp 1241 89
all 1242
imp 1243 89
* 672 107
+ 1245 218
s 1246
+ 1247 1
* 672 17
+ 1249 122
= 1248 1250
imp 1251 89
all 1252
imp 1253 89
+ 1250 1
= 1255 5
imp 1256 89
all 1257
imp 1258 89
= 1248 5
imp 1260 89
all 1261
imp 1262 89
imp 1259 1263
imp 1254 1264
* 1100 122
+ 1266 448
s 1267
+ 1268 1
= 1269 17
imp 1270 89
all 1271
imp 1272 89
= 1269 5
imp 1274 89
all 1275
imp 1276 89
imp 103 1277
imp 1273 1278
all 1279
s 225
spec 120 1281 478
spec 1280 228 1282
spec 1265 225 1283
+ 1225 219
+ 1285 1
= 1286 1235
imp 1287 89
all 1288
imp 1289 89
= 1228 1285
imp 1291 89
all 1292
imp 1293 89
+ 1245 672
= 1248 1295
imp 1296 89
all 1297
imp 1298 89
+ 1295 1
= 1300 5
imp 1301 89
all 1302
imp 1303 89
imp 1304 1263
imp 1299 1305
+ 224 216
spec 1280 1307 1282
spec 1306 228 1308
+ 1225 216
+ 1310 1
= 1311 1285
imp 1312 89
all 1313
imp 1314 89
= 1228 1310
imp 1316 89
all 1317
imp 1318 89
+ 1245 219
= 1248 1320
imp 1321 89
all 1322
imp 1323 89
+ 1320 1
= 1325 5
imp 1326 89
all 1327
imp 1328 89
imp 1329 1263
imp 1324 1330
+ 224 239
spec 1280 1332 1282
spec 1331 1307 1333
= 1281 1332
= 1227 1
imp 1336 1263
spec 105 1281 478
spec 1337 1332 1338
= 1 1310
addS 224 107
law 1341
refl 1332
law 1343
subst 1340 1332 1281 1342 1344
mp 1335 1339 1345
mp 1319 1334 1346
+ 1225 1
= 1348 1225
imp 1349 89
all 1350
imp 1351 89
+ 1245 1
= 1353 1245
imp 1354 89
all 1355
imp 1356 89
+ 1245 5
= 1325 1358
imp 1359 89
all 1360
imp 1361 89
imp 1200 1362
imp 1357 1363
+ 1266 1
= 1365 1266
imp 1366 89
all 1367
imp 1368 89
+ 1266 17
+ 1370 1
+ 1266 5
= 1371 1372
imp 1373 89
all 1374
imp 1375 89
imp 103 1376
imp 1369 1377
all 1378
s 702
* 1380 218
+ 1381 1
= 1382 107
imp 1383 89
all 1384
imp 1385 89
+ 1381 17
+ 1387 1
= 1388 130
imp 1389 89
all 1390
imp 1391 89
imp 103 1392
imp 1386 1393
all 1394
all 1395
spec 139 224 478
spec 1396 224 1397
spec 1379 239 1398
spec 1364 216 1399
spec 92 224 478
mp 1352 1400 1401
mp 223 1402 478
mp 1315 1347 1403
mp 1294 1309 1404
+ 1234 1
= 1406 1235
imp 1407 89
all 1408
imp 1409 89
= 1286 1234
imp 1411 89
all 1412
imp 1413 89
= 1300 1249
imp 1415 89
all 1416
imp 1417 89
+ 1249 1
= 1419 5
imp 1420 89
all 1421
imp 1422 89
imp 1423 1304
imp 1418 1424
+ 1266 1100
+ 1426 1
= 1427 17
imp 1428 89
all 1429
imp 1430 89
= 1427 5
imp 1432 89
all 1433
imp 1434 89
imp 103 1435
imp 1431 1436
all 1437
spec 120 1307 478
spec 1438 227 1439
spec 1425 228 1440
* 219 154
+ 1442 1
= 1443 1234
imp 1444 89
all 1445
imp 1446 89
= 1286 1442
imp 1448 89
all 1449
imp 1450 89
* 672 239
= 1300 1452
imp 1453 89
all 1454
imp 1455 89
+ 1452 1
= 1457 5
imp 1458 89
all 1459
imp 1460 89
imp 1461 1304
imp 1456 1462
* 216 6
spec 1438 1464 1439
spec 1463 227 1465
= 1307 1464
= 1285 1
imp 1468 1304
spec 105 1307 478
spec 1469 1464 1470
= 1 1442
mulS 216 5
law 1473
refl 1464
law 1475
subst 1472 1464 1307 1474 1476
mp 1467 1471 1477
mp 1451 1466 1478
= 645 219
imp 1480 89
all 1481
imp 1482 89
= 673 672
imp 1484 89
all 1485
imp 1486 89
* 672 5
= 1457 1488
imp 1489 89
all 1490
imp 1491 89
imp 1171 1492
imp 1487 1493
= 1101 1100
imp 1495 89
all 1496
imp 1497 89
* 1100 17
+ 1499 1
* 1100 5
= 1500 1501
imp 1502 89
all 1503
imp 1504 89
imp 103 1505
imp 1498 1506
all 1507
+ 1380 1
= 1509 107
imp 1510 89
all 1511
imp 1512 89
* 1380 17
+ 1514 1
= 1515 143
imp 1516 89
all 1517
imp 1518 89
imp 103 1519
imp 1513 1520
all 1521
all 1522
spec 152 216 478
spec 1523 216 1524
spec 1508 6 1525
spec 1494 1 1526
spec 92 216 478
mp 1483 1527 1528
mp 172 1529 478
mp 1447 1479 1530
mp 1414 1441 1531
= 228 228
spec 1408 17 478
refl 228
law 1535
mp 1533 1534 1536
intro 1537
mp 1410 1532 1538
mp 1290 1405 1539
mp 1244 1284 1540
= 228 225
= 1235 1
imp 1543 1259
spec 105 228 478
spec 1544 225 1545
= 1 1226
refl 225
law 1548
subst 1547 225 218 478 1549
subst 1543 218 225 1550 478
mp 1542 1546 1551
mp 1240 1541 1552
mp 1232 1233 1553
intro 1554
imp 190 89
spec 214 1 478
spec 213 5 1557
mp 1556 1558 478
mp 172 1555 1559
intro 1560
dne 1561
intro 1562
intro 1563
intro 1564
gen 1565
gen 1566
gen 1567
gen 1568
gen 1569
gen 1570
mp 238 1224 1571
intro 1572
imp 899 89
spec 196 1 478
spec 195 5 1575
imp 116 89
= 8 107
imp 1578 89
all 1579
imp 1580 89
imp 1577 1581
spec 192 5 478
spec 1582 1 1583
mp 186 1584 478
mp 190 1576 1585
imp 262 116
spec 105 5 478
spec 1587 1 1588
subst 899 1 5 478 908
mp 99 1589 1590
mp 103 478 1591
intro 1592
mp 1574 1586 1593
intro 1594
gen 1595
gen 1596
mp 215 1573 1597
intro 1598
spec 184 1 478
spec 544 1 545
mp 206 1601 478
subst 899 1 0 478 908
mp 542 1602 1603
intro 1604
mp 178 1600 1605
intro 1606
gen 1607
mp 208 1599 1608
intro 1609
= 155 17
imp 1611 89
all 1612
imp 1613 89
spec 167 5 478
= 240 17
imp 1616 89
all 1617
imp 1618 89
imp 103 1171
imp 1619 1620
= 217 17
imp 1622 89
all 1623
imp 1624 89
imp 103 950
imp 1625 1626
all 1627
spec 120 6 478
spec 1628 1 1629
spec 1621 5 1630
imp 263 1171
imp 116 1632
spec 196 5 478
spec 1633 1 1634
mp 103 1635 478
mp 173 1636 478
mp 172 1631 1637
mp 190 1638 478
mp 1614 1615 1639
intro 1640
dne 1641
intro 1642
intro 1643
gen 1644
gen 1645
mp 201 1610 1646
intro 1647
mp 178 1600 478
= 217 107
imp 1650 89
all 1651
imp 1652 89
spec 1651 1 478
+ 216 5
= 1655 1
= 1 128
refl 130
law 1658
subst 1657 130 17 478 1659
subst 298 17 130 1660 582
= 1655 123
= 1 17
refl 5
law 1664
subst 1663 5 179 478 1665
+ 1 107
+ 51 1667
+ 107 179
+ 122 6
= 1 1670
= 1670 1
+ 107 202
+ 51 5
+ 122 1674
= 1675 1
+ 51 108
+ 122 5
+ 51 1678
= 1679 202
= 123 1123
spec 15 107 478
spec 1681 1 1682
refl 1677
law 1684
subst 1680 108 1667 1683 1685
+ 122 202
+ 51 123
= 1687 1688
+ 218 8
+ 5 985
= 1690 1691
all 1692
spec 34 107 478
spec 1693 51 1694
spec 1689 1 1695
subst 1676 1677 1668 1686 1696
= 1670 123
= 6 1
+ 1 51
spec 15 1 478
spec 14 51 1701
+ 5 51
= 1 1703
= 1703 1
+ 1 0
s 1706
+ 5 0
s 1708
= 1709 179
add0 1
law 1711
refl 1707
law 1713
subst 1710 1706 1 1712 1714
addS 1 0
law 1716
subst 1705 1707 179 1715 1717
refl 1700
law 1719
subst 1704 1700 179 1718 1720
subst 1699 1700 202 1702 1721
refl 1669
law 1723
subst 1698 179 202 1722 1724
subst 1672 1673 1668 1697 1725
subst 1671 1669 1668 1726 1724
+ 51 107
+ 1728 1
+ 51 122
+ 1730 5
= 1731 1
+ 1730 1
= 1733 1688
+ 1674 1
+ 51 8
= 1735 1736
all 1737
spec 23 51 478
spec 1738 107 1739
spec 1734 1 1740
subst 1732 1677 1668 1686 1741
= 1655 13
= 216 1
+ 107 51
spec 1681 51 1682
+ 122 51
= 1 1747
= 1747 1
+ 107 0
s 1750
+ 122 0
s 1752
= 1753 179
add0 107
law 1755
refl 1751
law 1757
subst 1754 1750 107 1756 1758
addS 107 0
law 1760
subst 1749 1751 239 1759 1761
refl 1745
law 1763
subst 1748 1745 239 1762 1764
subst 1744 1745 1728 1746 1765
refl 240
law 1767
subst 1743 239 1728 1766 1768
subst 1656 1729 1668 1742 1769
subst 1656 1668 1669 1727 1770
subst 1662 179 5 1666 1771
subst 1656 130 17 1661 1772
mp 1616 1654 1773
intro 1774
mp 1653 478 1775
intro 1776
gen 1777
mp 182 1649 1778
intro 1779
dne 1780
mp 1619 478 1781
intro 1782
= 107 1
= 107 108
= 1 1750
+ 17 0
add0 17
law 1788
refl 1787
law 1790
subst 1786 1787 17 1789 1791
subst 1785 0 1 1603 1792
subst 1784 25 5 478 1793
mp 37 478 1794
intro 1795
dne 1796
mp 1619 478 1797
intro 1798
mp 178 1783 1799
intro 1800
dne 1801
mp 1619 478 1802
intro 1803
gen 1804
mp 102 478 1805
intro 1806
dne 1807
intro 1808
intro 1809
gen 1810
gen 1811
mp 197 1648 1812
intro 1813
imp 172 89
= 8 154
imp 1816 89
all 1817
imp 1818 89
imp 1815 1819
all 1820
imp 192 1821
all 1822
imp 97 89
= 8 0
imp 1825 89
all 1826
imp 1827 89
imp 1824 1828
all 1829
ind 192
mp 97 478 570
intro 1832
dne 1833
intro 1834
gen 1835
mp 1830 1831 1836
= 25 239
imp 1838 89
all 1839
imp 1840 89
= 8 216
imp 1842 89
all 1843
imp 1844 89
spec 161 1 478
spec 160 17 1846
imp 519 89
imp 1848 1015
spec 1849 1 478
spec 524 1 525
mp 116 1851 478
subst 950 179 5 1666 1852
mp 1619 478 1853
intro 1854
mp 1577 1850 1855
mp 1581 1847 1856
subst 1845 179 5 1666 1857
mp 1841 478 1858
intro 1859
gen 1860
mp 182 1649 1861
intro 1862
dne 1863
mp 1819 478 1864
intro 1865
= 8 239
imp 1867 89
all 1868
imp 1869 89
spec 97 6 478
subst 1870 0 1 1603 1871
mp 1819 478 1872
intro 1873
mp 178 1866 1874
intro 1875
dne 1876
intro 1877
gen 1878
intro 1879
gen 1880
mp 1823 1837 1881
mp 193 1814 1882
intro 1883
= 179 0
imp 1885 89
= 6 179
imp 1887 89
all 1888
imp 1889 89
imp 1886 1890
imp 184 1891
all 1892
= 0 0
imp 1894 89
= 0 179
imp 1896 89
all 1897
imp 1898 89
imp 1895 1899
ind 184
mp 1894 478 842
intro 1902
dne 1903
intro 1904
mp 1900 1901 1905
= 179 179
spec 1888 1 478
refl 179
law 1909
mp 1907 1908 1910
intro 1911
intro 1912
intro 1913
gen 1914
mp 1893 1906 1915
mp 185 1884 1916
intro 1917
mp 172 1631 478
spec 105 1 478
spec 104 5 1920
subst 1663 5 1 478 1665
mp 899 1921 1922
mp 190 1919 1923
mp 1614 1615 1924
intro 1925
intro 1926
gen 1927
gen 1928
mp 176 1918 1929
intro 1930
nz 1
law 1932
+ 5 179
= 1934 1708
+ 1 6
= 1936 1706
= 6 0
imp 1937 1938
+ 1 154
= 1940 13
= 154 5
imp 1941 1942
all 1943
spec 46 179 478
spec 1944 0 1945
spec 1939 5 1946
+ 17 6
= 1948 1
+ 154 5
= 1950 1
= 1 1787
add0 5
law 1953
refl 1708
law 1955
subst 1952 1708 5 1954 1956
subst 1951 5 1708 1957 478
+ 51 13
= 1 1950
+ 51 17
+ 1961 5
= 1962 1
+ 51 18
= 1964 202
= 25 42
spec 15 5 478
spec 1966 1 1967
refl 1736
law 1969
subst 1965 8 13 1968 1970
+ 1961 1
+ 51 25
= 1972 1973
spec 1738 5 1739
spec 1974 1 1975
subst 1963 1736 1959 1971 1976
= 1950 13
= 154 1
spec 1966 51 1967
+ 17 51
= 1 1981
= 1981 1
s 1787
= 1984 179
refl 1709
law 1986
subst 1985 1708 5 1954 1987
addS 5 0
law 1989
subst 1983 1709 6 1988 1990
refl 1703
law 1992
subst 1982 1703 6 1991 1993
subst 1979 1703 1674 1980 1994
refl 7
law 1996
subst 1978 6 1674 1995 1997
subst 1951 1735 1959 1977 1998
subst 1960 7 1959 1999 1997
+ 5 202
+ 17 1674
= 2002 1
+ 17 202
= 2004 1973
+ 107 8
+ 5 108
= 2006 2007
all 2008
spec 34 5 478
spec 2009 51 2010
spec 2005 1 2011
subst 2003 1736 1959 1971 2012
= 1948 25
refl 1934
law 2015
subst 2014 179 202 1722 2016
subst 1949 2001 1959 2013 2017
subst 1949 1959 7 2000 2018
subst 1949 7 1708 1958 2019
mp 1935 1947 2020
mp 1885 1933 2021
mp 89 478 2022
intro 2023
gen 2024
mp 165 478 2025
intro 2026
dne 2027
intro 2028
gen 2029
mp 168 1931 2030
intro 2031
spec 1004 1 478
+ 239 5
= 2034 179
= 1 130
refl 25
law 2037
subst 2036 25 5 478 2038
subst 1663 5 25 2039 1665
= 2034 1
+ 51 42
s 25
s 130
= 1 2044
= 2044 1
+ 42 51
+ 5 107
+ 2048 51
= 2049 1
+ 1 1961
= 2001 1736
spec 34 1 478
spec 33 51 2053
spec 2052 17 2054
+ 1 1981
+ 5 1745
= 2057 8
= 108 1667
spec 15 17 478
spec 2059 51 2060
refl 2056
law 2062
subst 2058 1981 1961 2061 2063
+ 2048 1
= 2065 2007
spec 23 1 478
spec 22 17 2067
spec 2066 51 2068
subst 2050 2056 2051 2064 2069
subst 2050 2051 2042 2055 2070
s 42
= 1 2049
+ 42 0
s 2074
+ 2048 0
s 2076
= 2077 179
add0 42
law 2079
refl 2075
law 2081
subst 2078 2074 42 2080 2082
addS 42 0
law 2084
subst 2050 2075 2072 2083 2085
refl 2047
law 2087
subst 2073 2047 2072 2086 2088
= 2044 179
spec 2059 1 2060
refl 2043
law 2092
subst 2090 25 42 2091 2093
subst 2046 2072 2047 2089 2094
subst 2046 2047 2042 2071 2095
subst 2045 2043 2042 2096 2093
+ 1728 5
= 2098 1
+ 51 130
= 2100 202
refl 1973
law 2102
subst 2101 25 42 2091 2103
= 1729 1677
spec 1738 17 1739
spec 2105 1 2106
subst 2099 1973 2042 2104 2107
= 2034 13
= 239 1
= 1 1745
= 1745 1
= 1751 179
refl 1984
law 2114
subst 2113 1787 17 1789 2115
addS 17 0
law 2117
subst 2112 1984 154 2116 2118
refl 1981
law 2120
subst 2111 1981 154 2119 2121
subst 2110 1981 1961 2061 2122
refl 155
law 2124
subst 2109 154 1961 2123 2125
subst 2041 1972 2042 2108 2126
subst 2041 2042 2043 2097 2127
subst 2035 25 5 2040 2128
mp 156 2033 2129
intro 2130
mp 1006 478 2131
intro 2132
gen 2133
mp 102 478 2134
intro 2135
dne 2136
intro 2137
gen 2138
gen 2139
mp 162 2032 2140
intro 2141
* 218 107
+ 2143 1
= 2144 141
imp 2145 89
all 2146
imp 2147 89
* 448 122
+ 2149 1
= 2150 2143
imp 2151 89
all 2152
imp 2153 89
* 5 107
+ 2155 622
+ 2143 2156
= 2157 141
spec 2152 2156 478
* 17 122
+ 2160 64
+ 2149 2161
= 2162 1172
+ 218 5
+ 448 17
= 1 2165
refl 2164
law 2167
subst 2166 2164 122 478 2168
subst 1137 122 2164 2169 1139
* 2165 5
+ 2160 2171
+ 2149 2172
* 2165 1
= 2173 2174
= 1 1678
refl 108
law 2177
subst 2176 108 17 478 2178
subst 298 17 108 2179 582
= 2173 1
* 107 218
+ 2155 2182
+ 1201 2183
+ 64 2184
* 2164 108
* 2165 1678
= 1 2187
= 2187 1
+ 5 218
* 2190 1667
+ 17 448
+ 5 122
* 2192 2193
= 2194 1
+ 64 2155
+ 1201 2182
+ 2196 2197
* 5 17
+ 2199 2160
* 5 448
* 122 448
+ 2201 2202
+ 2200 2203
= 2204 1
+ 2155 2197
+ 64 2206
+ 2160 2203
+ 2199 2208
+ 2199 1
= 2209 2210
+ 2201 1
+ 2160 2212
+ 2160 1
+ 2201 2214
= 2213 2215
+ 2182 8
+ 2182 1
+ 5 2218
= 2217 2219
all 2220
spec 34 2155 478
spec 2221 1201 2222
spec 2216 2182 2223
refl 2207
law 2225
subst 2211 2206 2184 2224 2226
+ 2200 1
+ 2199 2214
= 2228 2229
* 17 107
+ 2231 5
+ 2232 1
+ 2231 8
= 2233 2234
all 2235
spec 23 64 478
spec 2236 2155 2237
spec 2230 2197 2238
subst 2205 2207 2185 2227 2239
* 5 1667
* 218 1667
+ 2241 2242
* 17 2193
* 448 2193
+ 2244 2245
= 2246 1
+ 2196 2242
+ 2200 2245
= 2249 2228
= 2245 1
* 218 1
+ 2252 2143
+ 689 2149
= 2254 1
+ 1201 2143
+ 2201 2149
= 2257 2212
* 448 1
* 1 448
= 2259 2260
spec 66 218 478
spec 2261 107 2262
refl 2256
law 2264
subst 2258 2143 2182 2263 2265
+ 1 2149
= 2254 2267
spec 2261 1 2262
refl 2253
law 2270
subst 2268 2252 1201 2269 2271
subst 2255 2256 2197 2266 2272
* 448 8
+ 689 2259
= 2274 2275
* 674 8
* 674 1
+ 717 2278
= 2277 2279
all 2280
spec 74 218 478
spec 2281 1 2282
spec 2276 107 2283
subst 2251 2253 2197 2273 2284
refl 2248
law 2286
subst 2250 2242 2197 2285 2287
+ 1 2245
= 2246 2289
= 2244 1
+ 59 2155
+ 69 2160
+ 1 2160
= 2293 2294
* 1 17
= 70 2296
spec 66 5 478
spec 2297 1 2298
refl 2292
law 2300
subst 2295 59 64 2299 2301
* 107 8
+ 143 285
= 2303 2304
all 2305
spec 74 5 478
spec 2306 1 2307
spec 72 107 2308
subst 2291 2292 2196 2302 2309
refl 2243
law 2311
subst 2290 2241 2196 2310 2312
subst 2247 2248 2198 2288 2313
* 2192 1
+ 70 2259
= 2315 2316
* 130 1
+ 285 59
= 2318 2319
all 2320
spec 80 5 478
spec 2321 218 2322
spec 2317 1667 2323
subst 2195 2243 2198 2314 2324
subst 2195 2198 2185 2240 2325
* 2190 108
* 2192 1678
= 2328 2315
refl 2327
law 2330
subst 2329 108 1667 1683 2331
* 1 1678
= 2187 2333
+ 1 448
= 990 2335
spec 15 218 478
spec 2336 5 2337
refl 2186
law 2339
subst 2334 2164 2190 2338 2340
subst 2189 2327 2191 2332 2341
subst 2189 2191 2185 2326 2342
subst 2188 2186 2185 2343 2340
+ 1201 2155
+ 64 2345
+ 2182 2346
+ 2201 2160
+ 2199 2348
+ 2202 2349
= 2350 1
+ 2182 2345
+ 64 2352
+ 2202 2348
+ 2199 2354
= 2355 2210
= 2354 1
+ 2182 2155
+ 1201 2358
+ 2202 2160
+ 2201 2360
= 2361 2212
+ 2202 1
+ 1 2202
= 2363 2364
spec 15 2182 478
spec 2365 2155 2366
refl 2359
law 2368
subst 2362 2358 2183 2367 2369
+ 2202 2212
+ 2201 2363
= 2371 2372
* 218 674
+ 2374 8
+ 2374 1
+ 5 2376
= 2375 2377
all 2378
spec 34 2182 478
spec 2379 1201 2380
spec 2373 2155 2381
subst 2357 2359 2184 2370 2382
refl 2353
law 2384
subst 2356 2352 2184 2383 2385
+ 2202 2210
+ 2199 2363
= 2387 2388
spec 2379 64 2380
spec 2389 2345 2390
subst 2351 2353 2185 2386 2391
* 2164 1
+ 2155 2393
+ 2182 2394
+ 2202 2172
= 2396 2363
= 2172 1
+ 64 1201
+ 2155 2399
+ 2199 2201
+ 2160 2401
= 2402 1
+ 2155 1201
+ 64 2404
+ 2160 2201
+ 2199 2406
= 2407 2210
= 2214 2294
spec 15 2155 478
spec 2409 1201 2410
refl 2405
law 2412
subst 2408 2404 2345 2411 2413
+ 2160 2210
= 2415 2229
spec 2221 64 2222
spec 2416 1201 2417
subst 2403 2405 2346 2414 2418
= 2172 2214
= 2171 1
* 2190 1
* 2192 5
= 2423 1
+ 59 2252
+ 69 689
= 2426 1
+ 64 2252
+ 2199 689
= 2429 2210
refl 2428
law 2431
subst 2430 2252 1201 2269 2432
+ 1 689
= 2426 2434
refl 2425
law 2436
subst 2435 59 64 2299 2437
subst 2427 2428 2399 2433 2438
spec 2317 1 2323
subst 2424 2425 2399 2439 2440
= 2171 64
refl 2393
law 2443
subst 2442 2164 2190 2338 2444
subst 2421 2422 2399 2441 2445
refl 2394
law 2447
subst 2420 2393 2399 2446 2448
subst 2398 2400 2346 2419 2449
refl 2395
law 2451
subst 2397 2394 2346 2450 2452
+ 1 2172
= 2173 2454
+ 2143 2394
refl 2456
law 2457
subst 2455 2143 2182 2263 2458
subst 2181 2395 2347 2453 2459
subst 2181 2347 2185 2392 2460
subst 2181 2185 2186 2344 2461
subst 2175 108 17 2180 2462
subst 2163 2164 122 2170 2463
mp 2158 2159 2464
intro 2465
mp 2154 478 2466
intro 2467
gen 2468
mp 111 478 2469
intro 2470
dne 2471
mp 2148 478 2472
intro 2473
gen 2474
mp 126 478 2475
intro 2476
dne 2477
intro 2478
intro 2479
gen 2480
gen 2481
gen 2482
gen 2483
mp 153 2142 2484
intro 2485
+ 218 107
+ 2487 1
= 2488 128
imp 2489 89
all 2490
imp 2491 89
+ 448 122
+ 2493 1
= 2494 2487
imp 2495 89
all 2496
imp 2497 89
+ 2487 8
= 2499 128
spec 2496 8 478
+ 2493 18
= 2502 1667
+ 2165 1
= 2502 2504
= 2502 1
+ 107 218
+ 5 2507
+ 1 2508
+ 2164 108
+ 2165 1678
= 1 2511
= 2511 1
+ 2190 1667
+ 2192 2193
= 2515 1
+ 1 2507
+ 5 2517
spec 2009 1 2010
spec 32 2507 2519
+ 218 1667
+ 5 2521
+ 448 2193
+ 17 2523
= 2524 25
= 2523 1
+ 1 2487
+ 5 2493
= 2528 8
spec 2336 107 2337
refl 2527
law 2531
subst 2529 2487 2507 2530 2532
+ 448 8
+ 5 990
= 2534 2535
+ 674 8
+ 674 1
+ 5 2538
= 2537 2539
all 2540
spec 34 218 478
spec 2541 1 2542
spec 2536 107 2543
subst 2526 2527 2517 2533 2544
refl 2522
law 2546
subst 2525 2521 2517 2545 2547
+ 2192 1
+ 17 990
= 2549 2550
+ 130 1
= 2552 2006
all 2553
spec 23 5 478
spec 2554 218 2555
spec 2551 1667 2556
subst 2516 2522 2518 2548 2557
subst 2516 2518 2509 2520 2558
+ 2190 108
+ 2192 1678
= 2561 2549
refl 2560
law 2563
subst 2562 108 1667 1683 2564
+ 1 1678
= 2511 2566
refl 2510
law 2568
subst 2567 2164 2190 2338 2569
subst 2513 2560 2514 2565 2570
subst 2513 2514 2509 2559 2571
subst 2512 2510 2509 2572 2569
+ 2507 13
+ 122 448
+ 5 17
+ 2575 2576
= 2577 1
+ 1 2190
+ 107 2579
+ 5 2192
+ 122 2581
= 2582 1
+ 107 2190
+ 1 2584
+ 122 2192
+ 5 2586
= 2587 8
+ 122 25
+ 17 123
= 2589 2590
spec 1693 5 1694
spec 2591 218 2592
refl 2585
law 2594
subst 2588 2584 2508 2593 2595
+ 122 8
+ 5 123
= 2597 2598
spec 1693 1 1694
spec 2599 2190 2600
subst 2583 2585 2509 2596 2601
+ 218 13
+ 107 2603
+ 448 2576
+ 122 2605
= 2606 123
= 2605 1
+ 1 2164
+ 5 2165
= 2610 8
refl 2609
law 2612
subst 2611 2164 2190 2338 2613
spec 2536 5 2543
subst 2608 2609 2579 2614 2615
refl 2604
law 2617
subst 2607 2603 2579 2616 2618
+ 2575 1
+ 122 990
= 2620 2621
+ 2164 1
= 2623 1690
all 2624
spec 23 107 478
spec 2625 218 2626
spec 2622 13 2627
subst 2578 2604 2580 2619 2628
subst 2578 2580 2509 2602 2629
+ 2507 8
+ 2575 18
= 2632 2620
refl 2631
law 2634
subst 2633 8 13 1968 2635
+ 1 18
= 2502 2637
refl 2499
law 2639
subst 2638 2487 2507 2530 2640
subst 2506 2631 2574 2636 2641
subst 2506 2574 2509 2630 2642
subst 2506 2509 2510 2573 2643
subst 2505 108 17 2180 2644
subst 2503 2164 122 2170 2645
mp 2500 2501 2646
intro 2647
mp 2498 478 2648
intro 2649
gen 2650
mp 111 478 2651
intro 2652
dne 2653
mp 2492 478 2654
intro 2655
gen 2656
mp 126 478 2657
intro 2658
dne 2659
intro 2660
intro 2661
gen 2662
gen 2663
gen 2664
gen 2665
mp 140 2486 2666
intro 2667
= 123 17
imp 2669 89
all 2670
imp 2671 89
= 2597 17
spec 987 8 478
+ 218 18
= 2675 1
= 2675 13
= 1 122
+ 218 17
= 1 2679
refl 1678
law 2681
subst 2680 1678 107 478 2682
refl 107
law 2684
subst 2678 107 1678 2683 2685
+ 1 2193
+ 1678 1
+ 2679 5
= 1 2689
= 2689 1
+ 2193 1
+ 17 218
+ 2693 5
= 2694 1
+ 5 1123
spec 32 122 2519
+ 17 2164
= 2698 25
= 985 1126
spec 15 122 478
spec 2700 1 2701
refl 2598
law 2703
subst 2699 123 1123 2702 2704
+ 2693 1
+ 17 985
= 2706 2707
spec 2554 122 2555
spec 2708 1 2709
subst 2695 2598 2696 2705 2710
subst 2695 2696 2687 2697 2711
= 2689 13
spec 2700 5 2701
refl 2688
law 2715
subst 2713 1678 2193 2714 2716
subst 2691 2692 2687 2712 2717
subst 2690 2688 2687 2718 2716
+ 122 13
+ 218 2576
= 2721 1
+ 5 2679
= 2723 8
refl 2566
law 2725
subst 2724 1678 2193 2714 2726
all 2536
spec 34 122 478
spec 2728 1 2729
spec 1692 5 2730
subst 2722 2566 2687 2727 2731
= 2675 985
refl 2597
law 2734
subst 2733 8 13 1968 2735
subst 2676 2720 2687 2732 2736
subst 2676 2687 2688 2719 2737
subst 2677 1678 107 2686 2738
subst 2676 108 17 2180 2739
mp 2673 2674 2740
intro 2741
mp 989 478 2742
intro 2743
gen 2744
mp 111 478 2745
intro 2746
dne 2747
mp 2672 478 2748
intro 2749
gen 2750
mp 111 478 2751
intro 2752
dne 2753
intro 2754
intro 2755
gen 2756
gen 2757
gen 2758
mp 121 2668 2759
intro 2760
= 1708 1
spec 101 0 478
= 1787 1
subst 2764 5 1 478 1954
mp 2762 2763 2765
intro 2766
intro 2767
gen 2768
gen 2769
mp 106 2761 2770
intro 2771
spec 95 1 478
spec 3 1 478
mp 3 2773 2774
intro 2775
gen 2776
mp 98 2772 2777
intro 2778
= 1706 1
spec 90 0 478
mp 2780 2781 1712
intro 2782
gen 2783
mp 93 2779 2784
intro 2785
* 69 179
* 5 179
* 17 2788
= 2787 2789
imp 84 2790
all 2791
* 59 0
* 1 0
* 5 2794
= 2793 2795
ind 84
* 69 0
= 2798 1
* 5 0
* 17 0
= 2801 70
= 1 2800
mul0 1
law 2804
refl 2794
law 2806
subst 2803 2794 0 2805 2807
refl 2800
law 2809
subst 2802 0 2794 2808 2810
= 1 2801
mul0 5
law 2813
subst 2812 2800 0 2814 2810
subst 542 2800 2795 2811 2815
mul0 59
law 2817
subst 2799 0 2795 2816 2818
mp 2796 2797 2819
* 107 17
* 2821 6
= 2822 1
+ 82 69
* 2821 5
+ 2825 2821
= 2826 1
+ 83 69
* 107 69
+ 2829 2821
= 2830 1
+ 59 5
* 17 2832
+ 69 17
* 107 2834
= 2835 285
* 17 6
= 1 2837
mulS 5 1
law 2839
refl 2788
law 2841
subst 2838 2788 2832 2840 2842
refl 2833
law 2844
subst 2836 2832 2788 2843 2845
= 1 2835
* 107 322
+ 2829 285
= 2848 2849
* 122 8
+ 255 622
= 2851 2852
all 2853
spec 74 17 478
spec 2854 59 2855
spec 2850 5 2856
subst 2847 2833 2828 2857 2845
subst 2831 2833 2789 2846 2858
+ 1 2821
= 2826 2860
refl 2824
law 2862
subst 2861 82 83 478 2863
subst 2827 2828 2789 2859 2864
mulS 69 1
law 2866
subst 2823 2824 2789 2865 2867
intro 2868
gen 2869
mp 2792 2820 2870
gen 2871
gen 2872
mp 87 2786 2873
intro 2874
+ 107 17
* 2876 5
= 2877 1
* 1 18
* 5 2876
= 2880 1
+ 2296 64
+ 2155 2199
= 2883 1
+ 70 64
+ 143 2199
+ 143 1
= 2886 2887
spec 66 1 478
spec 65 5 2889
refl 2885
law 2891
subst 2888 64 59 2890 2892
+ 1 2199
= 2883 2894
spec 65 17 2889
refl 2882
law 2897
subst 2895 2296 70 2896 2898
subst 2884 2885 77 2893 2899
* 5 108
+ 2155 59
= 2901 2902
spec 74 1 478
spec 73 17 2904
spec 2903 5 2905
subst 2881 2882 77 2900 2906
* 2876 1
* 1 2876
= 2908 2909
spec 66 18 478
spec 2910 1 2911
subst 2878 2879 77 2907 2912
gen 2913
gen 2914
gen 2915
mp 81 2875 2916
intro 2917
* 17 1934
* 17 179
+ 69 2920
= 2919 2921
imp 72 2922
all 2923
* 5 1706
+ 59 2800
= 2925 2926
ind 72
* 17 1708
= 2929 1
= 69 1
+ 59 0
+ 69 0
= 2933 322
refl 2932
law 2935
subst 2934 0 2800 2815 2936
= 1 2933
add0 59
law 2939
subst 2938 2932 59 2940 2936
subst 2931 2932 2926 2937 2941
= 2929 70
refl 2925
law 2944
subst 2943 1706 1 1712 2945
subst 2930 59 2926 2942 2946
mp 2927 2928 2947
* 107 1948
= 2949 1
* 17 9
s 18
* 107 2952
= 2953 1
+ 68 17
* 107 18
+ 2956 107
= 2957 1
+ 71 17
+ 2821 143
+ 2960 107
= 2961 1
+ 70 17
+ 69 2963
+ 143 107
+ 2821 2965
+ 2821 1
= 2966 2967
* 107 6
= 1 2969
mulS 17 1
law 2971
refl 2920
law 2973
subst 2970 2920 2963 2972 2974
refl 2964
law 2976
subst 2968 2963 2920 2975 2977
+ 2960 1
+ 2821 2887
= 2979 2980
+ 245 5
+ 2982 1
+ 245 8
= 2983 2984
all 2985
spec 23 69 478
spec 2986 70 2987
spec 2981 17 2988
subst 2962 2964 2921 2978 2989
= 2957 1667
refl 2955
law 2992
subst 2991 68 71 478 2993
subst 2958 2959 2921 2990 2994
mulS 17 8
law 2996
subst 2954 2955 2921 2995 2997
= 2949 285
addS 5 1
law 3000
refl 2919
law 3002
subst 2999 1934 9 3001 3003
subst 2950 2951 2921 2998 3004
intro 3005
gen 3006
mp 2924 2948 3007
gen 3008
gen 3009
mp 75 2918 3010
intro 3011
* 179 5
= 2788 3013
imp 65 3014
all 3015
= 2794 48
ind 65
= 2800 1
* 0 5
= 1 3020
spec 49 1 478
refl 48
law 3023
subst 3021 48 0 3022 3024
subst 3019 0 48 3025 2805
mp 3017 3018 3026
= 2837 1
= 2834 1
+ 64 5
* 6 17
= 1 3031
spec 62 1 478
spec 61 5 3033
refl 3013
law 3035
subst 3032 3013 3030 3034 3036
= 2834 42
refl 2832
law 3039
subst 3038 59 64 478 3040
subst 3029 3030 3013 3037 3041
subst 3028 2832 3013 3042 2840
intro 3043
gen 3044
mp 3016 3027 3045
gen 3046
mp 67 3012 3047
intro 3048
* 6 179
+ 2788 179
= 3050 3051
imp 61 3052
all 3053
* 179 0
+ 2794 0
= 3055 3056
ind 61
* 6 0
= 3059 1
+ 2800 0
= 1 3061
add0 2794
law 3063
refl 3056
law 3065
subst 3062 3056 2794 3064 3066
subst 542 2794 3056 3067 2808
mul0 179
law 3069
subst 3060 0 3056 3068 3070
mp 3057 3058 3071
* 154 6
= 3073 1
+ 58 6
+ 1023 154
= 3076 1
+ 60 6
+ 69 5
+ 3079 154
= 3080 1
+ 60 5
s 3082
+ 3079 17
s 3084
= 3085 1
+ 2832 1
s 3087
+ 2834 5
s 3089
= 3090 1
+ 2832 179
+ 2834 6
= 3093 1936
refl 3092
law 3095
subst 3094 2832 2788 2843 3096
= 1 3093
addS 2832 1
law 3099
subst 3098 3092 3088 3100 3096
subst 3091 3092 3051 3097 3101
= 3085 179
+ 3079 1
+ 322 5
= 3104 3105
+ 2821 5
+ 3107 1
+ 2967 5
= 3108 3109
all 3110
spec 29 59 478
spec 3111 1 3112
spec 3106 5 3113
refl 3083
law 3115
subst 3103 3082 3087 3114 3116
subst 3086 3088 3051 3102 3117
addS 60 5
law 3119
subst 3081 3083 3051 3118 3120
= 3076 1940
refl 3075
law 3123
subst 3122 58 60 478 3124
subst 3077 3078 3051 3121 3125
mulS 6 1
law 3127
subst 3074 3075 3051 3126 3128
intro 3129
gen 3130
mp 3054 3072 3131
gen 3132
mp 63 3049 3133
intro 3134
* 51 179
= 3136 179
imp 56 3137
all 3138
* 51 0
= 3140 0
ind 56
mul0 51
law 3143
mp 3141 3142 3144
* 51 6
= 3146 1
+ 55 51
* 51 5
+ 3149 51
= 3150 1
+ 55 0
s 3152
+ 3149 0
s 3154
= 3155 1
s 55
s 3149
= 3158 179
refl 3157
law 3160
subst 3159 55 1 478 3161
= 3155 179
add0 55
law 3164
refl 3153
law 3166
subst 3163 3152 55 3165 3167
subst 3156 3157 179 3162 3168
addS 55 0
law 3170
subst 3151 3153 179 3169 3171
mulS 51 1
law 3173
subst 3147 3148 179 3172 3174
intro 3175
gen 3176
mp 3139 3145 3177
mp 57 3135 3178
intro 3179
* 5 51
= 3181 1
+ 2794 1
+ 2800 5
= 3184 1
= 3184 13
refl 3183
law 3187
subst 3186 2794 0 2805 3188
subst 3185 2 1 2774 3189
mulS 1 0
law 3191
subst 3182 3183 1 3190 3192
gen 3193
mp 54 3180 3194
intro 3195
* 0 179
= 3197 0
imp 49 3198
all 3199
* 0 0
= 3201 0
ind 49
mul0 0
law 3204
mp 3202 3203 3205
* 0 6
= 3207 1
+ 48 0
+ 3020 0
= 3210 1
add0 48
law 3212
subst 3211 48 0 478 3213
mulS 0 1
law 3215
subst 3208 3209 0 3214 3216
intro 3217
gen 3218
mp 3200 3206 3219
mp 50 3196 3220
intro 3221
= 108 25
imp 3223 631
= 123 8
imp 3225 723
all 3226
spec 40 17 478
spec 3227 5 3228
spec 3224 1 3229
= 130 1
= 2048 1
spec 14 5 1701
subst 3232 13 8 3233 478
subst 3231 42 8 3234 2091
mp 36 3230 3235
intro 3236
gen 3237
gen 3238
gen 3239
mp 47 3222 3240
intro 3241
+ 17 179
= 3243 1934
imp 3244 37
imp 38 3245
all 3246
= 1708 1706
imp 3248 99
ind 38
subst 2764 1706 1 1712 478
subst 262 1708 1 3251 1957
intro 3252
mp 3249 3250 3253
= 2043 9
inj 25 8
law 3256
+ 107 6
= 3258 1
subst 3259 1934 9 3001 478
= 1 3258
addS 17 1
law 3262
refl 3243
law 3264
subst 3261 3243 2043 3263 3265
subst 2046 3243 9 3260 3266
mp 3255 3257 3267
mp 36 478 3268
intro 3269
intro 3270
gen 3271
mp 3247 3254 3272
gen 3273
gen 3274
mp 41 3242 3275
intro 3276
+ 107 18
= 3278 1
+ 2876 5
= 3280 1
+ 2576 1
+ 17 107
+ 3283 1
+ 17 108
= 3284 3285
spec 2554 17 2555
spec 3286 1 3287
= 3280 13
spec 2059 5 2060
refl 19
law 3291
subst 3289 18 2576 3290 3292
subst 3281 3282 31 3288 3293
= 1 3280
+ 2876 1
+ 107 25
= 3296 3297
= 2688 2597
all 3299
spec 23 17 478
spec 3300 5 3301
spec 3298 1 3302
subst 3295 19 20 3303 3292
subst 3279 19 31 3294 3304
gen 3305
gen 3306
gen 3307
mp 35 3277 3308
intro 3309
+ 17 13
+ 130 17
= 1 3312
spec 3300 1 3301
spec 2553 5 3314
refl 26
law 3316
subst 3313 26 3311 3315 3317
= 3278 108
refl 20
law 3320
subst 3319 8 13 1968 3321
subst 3279 3311 26 3318 3322
subst 3281 20 26 3323 3303
gen 3324
gen 3325
gen 3326
mp 30 3310 3327
intro 3328
+ 18 179
+ 17 1934
= 3330 3331
imp 21 3332
all 3333
+ 8 0
+ 5 1706
= 3335 3336
ind 21
+ 18 0
= 3339 1
= 18 25
= 1 1708
refl 1706
law 3343
subst 3342 1706 1 1712 3344
refl 8
law 3346
subst 3341 1 1706 3345 3347
add0 8
law 3349
subst 3340 8 3336 3348 3350
mp 3337 3338 3351
+ 2876 6
= 3353 1
s 19
s 3280
= 3356 1
s 20
s 3278
= 3359 1
+ 17 9
+ 107 2952
= 3362 108
= 1 1948
subst 3364 1934 9 3001 2016
refl 3361
law 3366
subst 3363 9 1934 3365 3367
= 1 3362
addS 17 8
law 3370
subst 3369 3361 3358 3371 3367
subst 3360 3361 3331 3368 3372
= 3356 179
refl 3355
law 3375
subst 3374 19 20 478 3376
subst 3357 3358 3331 3373 3377
addS 18 1
law 3379
subst 3354 3355 3331 3378 3380
intro 3381
gen 3382
mp 3334 3352 3383
gen 3384
gen 3385
mp 24 3329 3386
intro 3387
+ 179 5
= 1934 3389
imp 14 3390
all 3391
= 1706 2
ind 14
+ 0 5
= 1 3395
refl 2
law 3397
subst 3396 2 1 2774 3398
subst 2762 1 2 3399 1712
mp 3393 3394 3400
= 2952 1
s 13
+ 6 17
= 1 3404
spec 11 1 478
spec 10 5 3406
refl 3389
law 3408
subst 3405 3389 3403 3407 3409
= 2952 179
refl 9
law 3412
subst 3411 8 13 478 3413
subst 3402 3403 3389 3410 3414
subst 1949 9 3389 3415 3001
intro 3416
gen 3417
mp 3392 3401 3418
gen 3419
mp 16 3388 3420
intro 3421
+ 6 179
s 1934
= 3423 3424
imp 10 3425
all 3426
+ 179 0
= 3428 1707
ind 10
+ 6 0
= 3431 1
subst 1887 1 1706 3345 1910
add0 179
law 3434
subst 3432 179 1707 3433 3435
mp 3429 3430 3436
+ 154 6
= 3438 1
s 7
s 1950
= 3441 1
s 9
s 2952
= 3444 179
refl 3443
law 3446
subst 3445 9 1934 3365 3447
= 3441 179
refl 3440
law 3450
subst 3449 7 9 478 3451
subst 3442 3443 3424 3448 3452
addS 6 1
law 3454
subst 3439 3440 3424 3453 3455
intro 3456
gen 3457
mp 3427 3437 3458
gen 3459
mp 12 3422 3460
intro 3461
+ 0 179
= 3463 179
imp 3 3464
all 3465
+ 0 0
= 3467 0
ind 3
add0 0
law 3470
mp 3468 3469 3471
+ 0 6
= 3473 1
s 2
s 3395
= 3476 179
refl 3475
law 3478
subst 3477 2 1 478 3479
addS 0 1
law 3481
subst 3474 3475 179 3480 3482
intro 3483
gen 3484
mp 3466 3472 3485
mp 4 3462 3486"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (((Nat.succ (Nat.succ 0)) * n1) + n0))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = (((Nat.succ (Nat.succ 0)) * n1) + n0)) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (((Nat.succ (Nat.succ 0)) * n1) + n0))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = (((Nat.succ (Nat.succ 0)) * n1) + n0)))))) → (n2 = n0)))))) :=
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
