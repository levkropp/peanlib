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
v n7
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
s 39
+ 72 3
v n5
s 74
* 75 5
s 76
= 73 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 39
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 71 91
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
s 32
+ 103 3
= 104 77
imp 105 9
all 106
imp 107 9
+ 82 32
= 13 109
imp 110 9
all 111
imp 112 9
imp 113 9
imp 108 114
imp 115 9
imp 116 9
imp 71 117
imp 118 9
imp 119 9
imp 22 120
imp 121 9
imp 122 9
all 123
imp 124 9
imp 125 9
all 126
imp 127 9
= 5 3
imp 128 129
imp 102 130
all 131
all 132
all 133
= 13 1
= 5 1
imp 135 136
imp 135 9
= 4 13
imp 139 9
all 140
imp 141 9
* 13 3
= 143 32
imp 144 9
all 145
imp 146 9
= 4 5
imp 148 9
all 149
imp 150 9
= 31 32
imp 152 9
all 153
imp 154 9
* 5 3
= 156 39
imp 157 9
all 158
imp 159 9
imp 160 9
imp 155 161
imp 151 162
all 163
imp 164 9
imp 147 165
imp 166 9
imp 167 9
imp 142 168
imp 169 9
imp 138 170
imp 171 9
imp 137 172
imp 173 9
= 3 1
imp 135 175
= 156 32
imp 177 9
all 178
imp 179 9
= 31 13
imp 181 9
all 182
imp 183 9
imp 184 161
imp 151 185
all 186
imp 187 9
imp 180 188
imp 189 9
imp 190 9
imp 151 191
imp 192 9
imp 138 193
imp 194 9
imp 176 195
imp 196 9
imp 197 129
imp 174 198
all 199
all 200
all 201
imp 202 9
imp 134 203
imp 204 9"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
s 51
+ 329 1
* 51 5
s 331
= 330 332
imp 333 89
all 334
imp 335 89
* 1 332
+ 337 51
= 17 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
= 160 0
imp 346 89
all 347
imp 348 89
v n6
* 5 350
s 351
+ 352 1
s 159
* 354 112
s 355
= 353 356
imp 357 89
all 358
imp 359 89
* 1 356
+ 361 351
= 127 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 280 369
imp 349 370
all 371
all 372
+ 234 1
= 374 332
imp 375 89
all 376
imp 377 89
+ 337 112
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 378 384
imp 385 89
imp 386 89
imp 373 387
imp 388 89
imp 389 89
imp 345 390
imp 391 89
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
= 1 51
imp 398 399
all 400
all 401
+ 51 1
= 403 6
imp 404 89
all 405
imp 406 89
all 407
= 252 17
imp 409 89
all 410
imp 411 89
imp 412 89
imp 251 413
imp 414 89
imp 415 89
all 416
imp 417 89
all 418
all 419
imp 289 280
all 421
all 422
all 423
all 424
imp 280 89
all 426
imp 427 89
all 428
all 429
all 430
s 350
= 160 432
imp 433 89
all 434
imp 435 89
v n7
* 5 437
s 438
+ 439 1
= 440 356
imp 441 89
all 442
imp 443 89
+ 361 438
= 127 445
imp 446 89
all 447
imp 448 89
imp 449 89
imp 444 450
imp 451 89
imp 280 452
imp 436 453
all 454
all 455
s 211
* 457 5
s 458
= 374 459
imp 460 89
all 461
imp 462 89
* 1 459
+ 464 112
= 17 465
imp 466 89
all 467
imp 468 89
imp 469 89
imp 463 470
imp 471 89
imp 472 89
imp 456 473
imp 474 89
imp 475 89
imp 345 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 481 89
all 482
imp 483 89
= 160 437
imp 485 89
all 486
imp 487 89
v n8
* 5 489
s 490
+ 491 1
= 492 356
imp 493 89
all 494
imp 495 89
+ 361 490
= 127 497
imp 498 89
all 499
imp 500 89
imp 501 89
imp 496 502
imp 503 89
imp 280 504
imp 488 505
all 506
all 507
* 214 5
s 509
= 374 510
imp 511 89
all 512
imp 513 89
* 1 510
+ 515 112
= 17 516
imp 517 89
all 518
imp 519 89
imp 520 89
imp 514 521
imp 522 89
imp 523 89
imp 508 524
imp 525 89
imp 526 89
imp 345 527
imp 528 89
imp 529 89
all 530
imp 531 89
imp 532 89
all 533
imp 534 89
* 1 112
= 5 536
imp 537 89
imp 535 538
imp 539 89
imp 540 89
all 541
imp 542 89
imp 484 543
all 544
all 545
all 546
= 212 510
imp 548 89
all 549
imp 550 89
+ 515 127
= 17 552
imp 553 89
all 554
imp 555 89
imp 556 89
imp 551 557
imp 558 89
imp 559 89
imp 508 560
imp 561 89
imp 562 89
imp 345 563
imp 564 89
imp 565 89
all 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 535 104
imp 571 572
all 573
all 574
all 575
all 576
* 5 329
s 578
+ 579 1
= 580 356
imp 581 89
all 582
imp 583 89
+ 361 578
= 127 585
imp 586 89
all 587
imp 588 89
imp 589 89
imp 584 590
imp 591 89
imp 280 592
imp 488 593
all 594
all 595
imp 596 560
imp 597 89
imp 598 89
imp 345 599
imp 600 89
imp 601 89
all 602
imp 603 89
imp 604 89
all 605
imp 606 89
imp 596 524
imp 608 89
imp 609 89
imp 345 610
imp 611 89
imp 612 89
all 613
imp 614 89
imp 615 89
all 616
imp 617 89
imp 618 104
imp 607 619
all 620
all 621
all 622
imp 195 89
imp 624 187
all 625
all 626
= 330 17
imp 628 89
all 629
imp 630 89
= 70 112
imp 632 89
all 633
imp 634 89
= 330 5
imp 636 89
all 637
imp 638 89
= 7 112
imp 640 89
all 641
imp 642 89
= 59 127
imp 644 89
all 645
imp 646 89
imp 647 89
imp 643 648
imp 639 649
all 650
imp 651 89
imp 635 652
imp 653 89
imp 654 89
imp 631 655
imp 656 89
= 59 112
imp 658 89
all 659
imp 660 89
imp 207 648
imp 639 662
all 663
imp 664 89
imp 661 665
imp 666 89
imp 667 89
imp 639 668
imp 669 89
imp 670 104
imp 657 671
all 672
all 673
all 674
= 17 51
= 5 51
imp 676 677
imp 676 89
imp 679 657
imp 680 89
imp 678 681
imp 682 89
imp 676 399
imp 679 670
imp 685 89
imp 684 686
imp 687 89
imp 688 104
imp 683 689
all 690
all 691
all 692
hyp
mp 623 694 694
mp 693 695 694
intro 696
intro 697
= 330 112
imp 699 89
all 700
imp 701 89
* 112 1
= 703 127
imp 704 89
all 705
imp 706 89
= 7 127
imp 708 89
all 709
imp 710 89
= 59 213
imp 712 89
all 713
imp 714 89
imp 715 89
imp 711 716
imp 639 717
all 718
imp 719 89
imp 707 720
imp 721 89
imp 722 89
imp 702 723
imp 724 89
imp 207 716
imp 639 726
all 727
imp 728 89
imp 647 729
imp 730 89
imp 731 89
imp 639 732
imp 733 89
= 17 1
imp 734 735
imp 725 736
= 70 213
imp 738 89
all 739
imp 740 89
= 59 350
imp 742 89
all 743
imp 744 89
imp 745 89
imp 643 746
imp 639 747
all 748
imp 749 89
imp 741 750
imp 751 89
imp 752 89
imp 631 753
imp 754 89
imp 207 746
imp 639 756
all 757
imp 758 89
imp 715 759
imp 760 89
imp 761 89
imp 639 762
imp 763 89
imp 764 104
imp 755 765
all 766
spec 674 17 694
spec 767 5 768
spec 737 1 769
mp 680 694 694
intro 771
intro 772
mp 682 694 773
intro 774
dne 775
mp 679 776 694
mp 657 770 777
mp 685 694 694
intro 779
intro 780
mp 687 694 781
intro 782
dne 783
mp 679 784 694
mp 670 778 785
mp 104 694 786
intro 787
= 1 5
mp 684 694 694
intro 790
intro 791
mp 687 694 792
intro 793
dne 794
mp 676 795 694
refl 1
law 797
subst 789 1 51 796 798
mp 678 694 694
intro 800
intro 801
mp 682 694 802
intro 803
dne 804
mp 676 805 694
subst 735 51 1 799 806
mp 104 694 807
intro 808
mp 679 788 809
intro 810
dne 811
intro 812
intro 813
gen 814
gen 815
gen 816
mp 693 698 817
intro 818
imp 207 89
= 8 112
imp 821 89
all 822
imp 823 89
imp 824 735
imp 121 825
spec 202 5 694
spec 826 1 827
spec 626 1 694
spec 625 5 829
mp 820 830 694
mp 108 828 831
= 374 5
imp 833 89
all 834
imp 835 89
imp 836 89
imp 837 824
spec 626 5 694
spec 838 1 839
mp 624 840 694
mp 187 832 841
mp 104 694 842
intro 843
mp 654 694 694
intro 845
intro 846
mp 656 694 847
intro 848
dne 849
mp 651 694 694
intro 851
intro 852
mp 653 850 853
intro 854
dne 855
spec 650 1 856
mp 639 694 694
intro 858
intro 859
mp 669 694 860
intro 861
dne 862
mp 639 857 863
mp 207 864 694
mp 667 694 694
intro 866
intro 867
mp 669 694 868
intro 869
dne 870
mp 661 694 694
intro 872
intro 873
mp 666 871 874
intro 875
dne 876
mp 661 865 877
intro 878
dne 879
mp 104 694 880
intro 881
mp 820 844 882
intro 883
dne 884
mp 104 694 885
intro 886
mp 664 694 694
intro 888
intro 889
mp 666 871 890
intro 891
dne 892
spec 663 5 893
mp 631 694 694
intro 895
intro 896
mp 656 694 897
intro 898
dne 899
mp 631 894 900
mp 195 901 694
mp 635 694 694
intro 903
intro 904
mp 653 850 905
intro 906
dne 907
mp 635 902 908
intro 909
dne 910
mp 104 694 911
intro 912
mp 624 887 913
intro 914
dne 915
intro 916
intro 917
gen 918
gen 919
gen 920
mp 675 819 921
intro 922
imp 187 89
spec 209 1 694
spec 208 5 925
mp 924 926 694
mp 195 694 927
intro 928
dne 929
intro 930
gen 931
gen 932
mp 627 923 933
intro 934
= 160 489
imp 936 89
all 937
imp 938 89
imp 939 593
all 940
all 941
+ 214 1
* 432 5
s 944
= 943 945
imp 946 89
all 947
imp 948 89
* 1 945
+ 950 213
= 17 951
imp 952 89
all 953
imp 954 89
imp 955 89
imp 949 956
imp 957 89
imp 958 89
imp 942 959
imp 960 89
imp 961 89
imp 345 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
= 374 945
imp 971 89
all 972
imp 973 89
+ 950 112
= 17 975
imp 976 89
all 977
imp 978 89
imp 979 89
imp 974 980
imp 981 89
imp 982 89
imp 942 983
imp 984 89
imp 985 89
imp 345 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 735
imp 970 995
v n9
= 160 997
imp 998 89
all 999
imp 1000 89
imp 1001 593
all 1002
all 1003
s 437
* 1005 5
s 1006
= 212 1007
imp 1008 89
all 1009
imp 1010 89
* 1 1007
+ 1012 127
= 17 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1011 1018
imp 1019 89
imp 1020 89
imp 1004 1021
imp 1022 89
imp 1023 89
imp 345 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
= 374 1007
imp 1033 89
all 1034
imp 1035 89
+ 1012 112
= 17 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1036 1042
imp 1043 89
imp 1044 89
imp 1004 1045
imp 1046 89
imp 1047 89
imp 345 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1056 104
imp 1032 1057
all 1058
spec 576 329 694
spec 622 17 1060
spec 1059 5 1061
spec 996 1 1062
mp 607 1063 694
mp 618 1064 694
intro 1065
intro 1066
gen 1067
gen 1068
gen 1069
mp 623 935 1070
intro 1071
= 160 1005
imp 1073 89
all 1074
imp 1075 89
imp 1076 505
all 1077
all 1078
s 214
* 1080 5
s 1081
= 212 1082
imp 1083 89
all 1084
imp 1085 89
* 1 1082
+ 1087 127
= 17 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 1086 1093
imp 1094 89
imp 1095 89
imp 1079 1096
imp 1097 89
imp 1098 89
imp 345 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
= 374 1082
imp 1108 89
all 1109
imp 1110 89
+ 1087 112
= 17 1112
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
imp 1111 1117
imp 1118 89
imp 1119 89
imp 1079 1120
imp 1121 89
imp 1122 89
imp 345 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 104
imp 1107 1132
all 1133
all 1134
imp 575 1135
all 1136
imp 349 453
all 1138
all 1139
= 212 332
imp 1141 89
all 1142
imp 1143 89
+ 337 127
= 17 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1144 1150
imp 1151 89
imp 1152 89
imp 1140 1153
imp 1154 89
imp 1155 89
imp 345 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1140 387
imp 1165 89
imp 1166 89
imp 345 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1175 104
imp 1164 1176
all 1177
all 1178
ind 575
imp 349 505
all 1181
all 1182
imp 1183 387
imp 1184 89
imp 1185 89
imp 345 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 399
spec 401 17 694
spec 1195 1 1196
mp 1175 1197 694
subst 789 1 51 1198 798
spec 1195 5 1196
mp 1164 1200 694
subst 735 51 1 1199 1201
intro 1202
intro 1203
gen 1204
gen 1205
mp 1179 1180 1206
* 5 997
s 1208
+ 1209 1
= 1210 356
imp 1211 89
all 1212
imp 1213 89
+ 361 1208
= 127 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
imp 1214 1220
imp 1221 89
imp 280 1222
imp 939 1223
all 1224
all 1225
imp 1226 983
imp 1227 89
imp 1228 89
imp 345 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
* 1 127
= 17 1238
imp 1239 89
imp 1237 1240
imp 1241 89
imp 1242 89
all 1243
s 489
= 160 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 1223
all 1250
all 1251
s 432
* 1253 5
s 1254
= 374 1255
imp 1256 89
all 1257
imp 1258 89
* 1 1255
+ 1260 112
= 17 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1259 1266
imp 1267 89
imp 1268 89
imp 1252 1269
imp 1270 89
imp 1271 89
imp 345 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
v n10
* 5 1281
s 1282
+ 1283 1
= 1284 356
imp 1285 89
all 1286
imp 1287 89
+ 361 1282
= 127 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1288 1294
imp 1295 89
imp 280 1296
imp 1001 1297
all 1298
all 1299
imp 1300 1045
imp 1301 89
imp 1302 89
imp 345 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
* 1 213
= 5 1312
imp 1313 89
imp 1311 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 1280 1319
imp 436 1297
all 1321
all 1322
imp 1323 473
imp 1324 89
imp 1325 89
imp 345 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
v n11
* 5 1335
s 1336
+ 1337 1
= 1338 356
imp 1339 89
all 1340
imp 1341 89
+ 361 1336
= 127 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1342 1348
imp 1349 89
imp 280 1350
imp 488 1351
all 1352
all 1353
imp 1354 524
imp 1355 89
imp 1356 89
imp 345 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
* 1 350
= 5 1366
imp 1367 89
imp 1365 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 1334 1373
all 1374
spec 546 112 694
spec 1375 17 1376
spec 1320 5 1377
mp 1107 1378 694
= 17 1312
imp 1380 89
imp 1311 1381
imp 1382 89
imp 1383 89
all 1384
= 212 1255
imp 1386 89
all 1387
imp 1388 89
+ 1260 127
= 17 1390
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 1389 1395
imp 1396 89
imp 1397 89
imp 1252 1398
imp 1399 89
imp 1400 89
imp 345 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
s 997
= 160 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 1297
all 1415
all 1416
s 1005
* 1418 5
s 1419
= 374 1420
imp 1421 89
all 1422
imp 1423 89
* 1 1420
+ 1425 112
= 17 1426
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
imp 1424 1431
imp 1432 89
imp 1433 89
imp 1417 1434
imp 1435 89
imp 1436 89
imp 345 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
= 160 1281
imp 1446 89
all 1447
imp 1448 89
imp 1449 1351
all 1450
all 1451
* 1245 5
s 1453
= 374 1454
imp 1455 89
all 1456
imp 1457 89
* 1 1454
+ 1459 112
= 17 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1458 1465
imp 1466 89
imp 1467 89
imp 1452 1468
imp 1469 89
imp 1470 89
imp 345 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 1368
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1445 1484
imp 436 1351
all 1486
all 1487
imp 1488 473
imp 1489 89
imp 1490 89
imp 345 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
v n12
* 5 1500
s 1501
+ 1502 1
= 1503 356
imp 1504 89
all 1505
imp 1506 89
+ 361 1501
= 127 1508
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 1507 1513
imp 1514 89
imp 280 1515
imp 488 1516
all 1517
all 1518
imp 1519 524
imp 1520 89
imp 1521 89
imp 345 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
* 1 437
= 5 1531
imp 1532 89
imp 1530 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1499 1538
all 1539
spec 546 127 694
spec 1540 112 1541
spec 1485 5 1542
mp 1409 1543 694
= 112 17
= 127 1
* 5 213
* 17 350
= 1548 1
= 1 112
mp 1380 694 694
intro 1551
intro 1552
mp 1382 694 1553
intro 1554
dne 1555
refl 17
law 1557
subst 1550 17 1312 1556 1558
= 1548 1366
imp 1300 1021
imp 1561 89
imp 1562 89
imp 345 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
= 943 1454
imp 1572 89
all 1573
imp 1574 89
+ 1459 213
= 17 1576
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 1575 1581
imp 1582 89
imp 1583 89
imp 1452 1584
imp 1585 89
imp 1586 89
imp 345 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1479 735
imp 1595 1596
= 160 1335
imp 1598 89
all 1599
imp 1600 89
imp 1601 1516
all 1602
all 1603
* 1410 5
s 1605
= 212 1606
imp 1607 89
all 1608
imp 1609 89
* 1 1606
+ 1611 127
= 17 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1610 1617
imp 1618 89
imp 1619 89
imp 1604 1620
imp 1621 89
imp 1622 89
imp 345 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
= 374 1606
imp 1632 89
all 1633
imp 1634 89
+ 1611 112
= 17 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1635 1641
imp 1642 89
imp 1643 89
imp 1604 1644
imp 1645 89
imp 1646 89
imp 345 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 104
imp 1631 1656
all 1657
spec 1658 5 694
spec 1597 1 1659
= 112 1547
imp 1661 89
imp 1571 1662
mp 1571 694 694
intro 1664
intro 1665
mp 1663 694 1666
intro 1667
dne 1668
mp 1571 1660 1669
mp 1311 694 694
intro 1671
intro 1672
mp 1382 694 1673
intro 1674
dne 1675
mp 1311 1670 1676
refl 1547
law 1678
subst 1560 5 1 1677 1679
subst 1549 1312 17 1559 1680
mp 1661 694 694
intro 1682
intro 1683
mp 1663 694 1684
intro 1685
dne 1686
subst 1546 1547 17 1681 1687
mp 1545 694 1688
intro 1689
gen 1690
mp 1385 1544 1691
intro 1692
dne 1693
mp 37 694 1694
intro 1695
gen 1696
mp 1244 1379 1697
intro 1698
dne 1699
intro 1700
intro 1701
gen 1702
gen 1703
intro 1704
gen 1705
mp 1137 1207 1706
gen 1707
mp 577 1072 1708
intro 1709
imp 1244 89
= 112 1312
imp 1712 89
imp 1311 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
* 214 17
s 1719
= 7 1720
imp 1721 89
all 1722
imp 1723 89
* 1 1720
+ 1725 5
= 112 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1724 1731
imp 1732 89
imp 1733 89
all 1734
= 213 273
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 271 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
all 1745
spec 430 5 694
spec 1746 1 1747
spec 428 112 1748
= 127 1366
imp 1750 89
imp 1479 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
spec 1754 1 694
= 127 338
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 336 1762
imp 1763 89
= 350 273
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 271 1769
imp 1770 89
= 350 1215
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 1214 1776
imp 1777 89
imp 1771 1778
imp 939 1779
all 1780
all 1781
= 160 945
imp 1783 89
all 1784
imp 1785 89
+ 950 17
= 127 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1786 1792
imp 1793 89
imp 1794 89
imp 1782 1795
imp 1796 89
imp 1797 89
imp 1764 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
spec 1309 17 694
* 51 17
s 1805
= 330 1806
imp 1807 89
all 1808
imp 1809 89
* 1 1806
+ 1811 51
= 112 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 1810 1817
imp 1818 89
* 159 127
s 1820
= 7 1821
imp 1822 89
all 1823
imp 1824 89
* 1 1821
+ 1826 5
= 213 1827
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 1825 1832
imp 1833 89
* 354 127
s 1835
= 492 1836
imp 1837 89
all 1838
imp 1839 89
* 1 1836
+ 1841 490
= 213 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1840 1847
imp 1848 89
imp 1834 1849
imp 488 1850
all 1851
all 1852
imp 1853 1734
imp 1854 89
imp 1855 89
imp 1819 1856
imp 1857 89
spec 1801 5 694
mp 1819 694 694
= 374 1245
imp 1861 89
all 1862
imp 1863 89
* 234 213
s 1865
= 7 1866
imp 1867 89
all 1868
imp 1869 89
* 1 1866
+ 1871 5
= 350 1872
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
imp 1870 1877
imp 1878 89
s 234
* 1880 213
s 1881
= 1210 1882
imp 1883 89
all 1884
imp 1885 89
* 1 1882
+ 1887 1208
= 350 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1886 1893
imp 1894 89
imp 1879 1895
imp 1864 1896
* 159 350
s 1898
= 7 1899
imp 1900 89
all 1901
imp 1902 89
* 1 1899
+ 1904 5
= 437 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1903 1910
imp 1911 89
* 354 350
s 1913
= 1284 1914
imp 1915 89
all 1916
imp 1917 89
* 1 1914
+ 1919 1282
= 437 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1918 1925
imp 1926 89
imp 1912 1927
imp 1414 1928
all 1929
spec 1930 5 694
spec 1897 1 1931
+ 437 1
= 1933 1005
imp 1934 89
all 1935
imp 1936 89
= 374 489
imp 1938 89
all 1939
imp 1940 89
+ 489 1
= 1942 5
imp 1943 89
all 1944
imp 1945 89
imp 1946 836
imp 1941 1947
= 212 17
imp 1949 89
all 1950
imp 1951 89
= 212 5
imp 1953 89
all 1954
imp 1955 89
imp 108 1956
imp 1952 1957
all 1958
spec 125 6 694
spec 1959 350 1960
spec 1948 432 1961
mp 488 1962 694
spec 102 350 694
mp 1937 1963 1964
mp 1076 1932 1965
mp 1834 1966 694
intro 1967
intro 1968
gen 1969
gen 1970
mp 1853 694 1971
mp 1733 1972 694
intro 1973
mp 1855 1860 1974
intro 1975
mp 1858 1859 1976
intro 1977
mp 1803 1804 1978
intro 1979
mp 1311 694 1980
* 1080 17
s 1982
= 353 1983
imp 1984 89
all 1985
imp 1986 89
* 1 1983
+ 1988 351
= 112 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1987 1994
imp 1995 89
= 212 1983
imp 1997 89
all 1998
imp 1999 89
+ 1988 127
= 112 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 2000 2006
imp 2007 89
* 1253 112
s 2009
= 943 2010
imp 2011 89
all 2012
imp 2013 89
* 1 2010
+ 2015 213
= 127 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 2014 2021
imp 2022 89
= 7 2010
imp 2024 89
all 2025
imp 2026 89
+ 2015 5
= 127 2028
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
imp 2027 2033
imp 2034 89
imp 2035 1546
imp 2023 2036
* 1418 127
s 2038
= 160 2039
imp 2040 89
all 2041
imp 2042 89
* 1 2039
+ 2044 17
= 213 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2043 2050
imp 2051 89
= 7 2039
imp 2053 89
all 2054
imp 2055 89
+ 2044 5
= 213 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 2056 2062
imp 2063 89
imp 2064 104
imp 2052 2065
all 2066
= 160 1866
imp 2068 89
all 2069
imp 2070 89
+ 1871 17
= 350 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 2071 2077
imp 2078 89
imp 1879 104
imp 2079 2080
all 2081
all 2082
= 437 302
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 300 2088
imp 2089 89
= 437 314
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 313 2095
imp 2096 89
imp 2097 104
imp 2090 2098
all 2099
all 2100
all 2101
spec 327 17 694
spec 2102 5 2103
spec 2083 211 2104
spec 2067 112 2105
spec 2037 1312 2106
mp 2008 2107 694
= 943 214
imp 2109 89
all 2110
imp 2111 89
+ 432 1
= 2113 432
imp 2114 89
all 2115
imp 2116 89
* 432 112
s 2118
= 7 2119
imp 2120 89
all 2121
imp 2122 89
* 1 2119
+ 2124 5
= 127 2125
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 2123 2130
imp 2131 89
= 440 2010
imp 2133 89
all 2134
imp 2135 89
+ 2015 438
= 127 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2136 2142
imp 2143 89
imp 2132 2144
imp 2117 2145
imp 1076 1850
all 2147
spec 2148 127 694
spec 2146 1 2149
spec 92 211 694
mp 2112 2150 2151
mp 1733 2152 694
mp 1996 2108 2153
mp 1712 1981 2154
intro 2155
mp 1715 1757 2156
intro 2157
mp 1756 694 2158
intro 2159
gen 2160
mp 1735 1749 2161
intro 2162
dne 2163
intro 2164
mp 472 694 694
intro 2166
intro 2167
mp 474 694 2168
intro 2169
dne 2170
mp 472 2165 2171
intro 2172
mp 456 694 694
intro 2174
intro 2175
mp 474 694 2176
intro 2177
dne 2178
mp 456 2173 2179
intro 2180
mp 475 694 694
intro 2182
intro 2183
mp 477 694 2184
intro 2185
dne 2186
mp 475 2181 2187
intro 2188
mp 345 694 694
intro 2190
intro 2191
mp 477 694 2192
intro 2193
dne 2194
mp 345 2189 2195
intro 2196
mp 478 2197 694
mp 1718 694 2198
intro 2199
gen 2200
mp 480 694 2201
intro 2202
dne 2203
mp 1711 694 2204
intro 2205
gen 2206
mp 483 694 2207
intro 2208
dne 2209
intro 2210
gen 2211
gen 2212
gen 2213
mp 547 1710 2214
intro 2215
imp 289 89
all 2217
* 296 1
+ 2219 5
= 2220 17
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
imp 313 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
* 176 5
spec 419 2231 694
spec 2230 17 2232
imp 321 89
all 2234
imp 2235 89
spec 2234 1 694
= 2220 213
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 313 2242
imp 2243 89
imp 2244 321
* 159 213
s 2246
= 7 2247
imp 2248 89
all 2249
imp 2250 89
* 2247 1
+ 2252 5
= 2253 350
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2251 2258
imp 2259 89
* 1 2247
+ 2261 5
= 350 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2251 2267
imp 2268 89
imp 2260 2269
all 2270
= 282 437
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 271 2276
imp 2277 89
= 437 273
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 271 2283
imp 2284 89
imp 2278 2285
all 2286
all 2287
spec 424 112 694
spec 2288 17 2289
spec 2271 5 2290
spec 2245 1 2291
mp 289 2292 694
mp 280 2237 2293
intro 2294
mp 2236 694 2295
intro 2296
gen 2297
mp 2218 2233 2298
intro 2299
dne 2300
gen 2301
gen 2302
gen 2303
mp 431 2216 2304
intro 2305
mp 271 694 694
intro 2307
intro 2308
mp 288 694 2309
intro 2310
dne 2311
mp 271 694 2312
mp 286 694 694
intro 2314
intro 2315
mp 288 694 2316
intro 2317
dne 2318
spec 304 1 694
= 213 1
* 296 5
+ 2322 17
= 2323 42
= 2219 301
spec 66 267 694
spec 2325 1 2326
refl 282
law 2328
subst 2324 281 272 2327 2329
= 1 2323
subst 2331 282 127 694 2329
subst 2321 282 273 2330 2332
mp 274 2320 2333
intro 2334
mp 306 694 2335
intro 2336
gen 2337
mp 285 2319 2338
intro 2339
dne 2340
mp 277 2313 2341
intro 2342
intro 2343
gen 2344
gen 2345
gen 2346
gen 2347
mp 425 2306 2348
intro 2349
= 252 159
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 251 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 418 2360
all 2361
= 7 159
imp 2363 89
all 2364
imp 2365 89
* 159 1
+ 2367 5
= 2368 0
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2366 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
ind 418
+ 58 0
= 2380 0
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 407 2385
imp 2386 89
spec 2376 0 694
spec 407 1 694
mp 407 694 2389
* 176 0
+ 2391 0
= 2392 0
spec 2382 0 694
* 6 0
+ 2395 0
= 2396 1
mul0 176
law 2398
add0 2391
law 2400
subst 2397 2391 0 2399 2401
mp 2393 2394 2402
intro 2403
mp 2384 2390 2404
intro 2405
mp 2387 2388 2406
intro 2407
mp 2378 2379 2408
= 7 211
imp 2410 89
all 2411
imp 2412 89
+ 222 5
= 2414 234
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 2413 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
mp 412 694 694
intro 2425
intro 2426
mp 414 694 2427
intro 2428
dne 2429
= 7 214
imp 2431 89
all 2432
imp 2433 89
* 214 1
+ 2435 5
= 2436 211
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2434 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
= 6 234
imp 2447 89
+ 354 1
= 2449 211
imp 2450 89
all 2451
imp 2452 89
+ 222 159
= 2454 234
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2453 2459
imp 2460 89
spec 2444 6 694
= 160 211
imp 2463 89
all 2464
imp 2465 89
= 159 1
imp 2467 89
+ 1880 1
= 2469 5
imp 2470 89
all 2471
imp 2472 89
imp 2468 2473
imp 836 2474
spec 198 6 694
spec 2475 234 2476
mp 2466 2477 694
mp 2448 2478 694
mp 2453 694 2479
+ 239 6
= 2481 159
spec 2456 1 694
+ 219 159
= 2484 1
s 252
+ 219 17
s 2487
= 2488 176
refl 2486
law 2490
subst 2489 252 17 694 2491
addS 239 5
law 2493
subst 2485 2486 159 2492 2494
mp 2482 2483 2495
intro 2496
mp 2458 2480 2497
intro 2498
mp 2461 2462 2499
intro 2500
mp 2446 694 2501
intro 2502
= 403 211
imp 2504 89
all 2505
imp 2506 89
+ 222 0
= 2508 234
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2507 2513
imp 2514 89
spec 2444 0 694
spec 407 112 694
mp 2507 694 2517
* 234 176
+ 2519 0
= 2520 159
spec 2510 176 694
* 211 6
+ 2523 0
= 2524 1
+ 239 234
+ 219 211
= 2527 1
+ 64 1
+ 64 159
= 2529 2530
= 1 211
= 1 159
refl 6
law 2534
subst 2533 6 234 694 2535
refl 234
law 2537
subst 2532 234 6 2536 2538
+ 58 6
refl 2540
law 2541
subst 2531 6 234 2539 2542
subst 2528 2481 159 2495 2543
mulS 234 1
law 2545
add0 2519
law 2547
subst 2525 2519 2526 2546 2548
subst 2525 2526 159 2544 2549
mp 2521 2522 2550
intro 2551
mp 2512 2518 2552
intro 2553
mp 2515 2516 2554
intro 2555
mp 2446 694 2556
intro 2557
mp 2448 2503 2558
intro 2559
dne 2560
mp 2446 694 2561
intro 2562
gen 2563
mp 411 2430 2564
intro 2565
dne 2566
intro 2567
mp 251 694 694
intro 2569
intro 2570
mp 414 694 2571
intro 2572
dne 2573
mp 251 2568 2574
mp 2424 694 2575
intro 2576
gen 2577
mp 417 694 2578
intro 2579
dne 2580
intro 2581
gen 2582
mp 2362 2409 2583
gen 2584
mp 420 2350 2585
intro 2586
imp 97 407
spec 166 0 694
spec 2588 1 2589
spec 97 1 694
mp 97 2590 2591
gen 2592
mp 408 2587 2593
intro 2594
= 212 1806
imp 2596 89
all 2597
imp 2598 89
+ 1811 127
= 112 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2599 2605
imp 2606 89
= 7 1806
imp 2608 89
all 2609
imp 2610 89
+ 1811 5
= 112 2612
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
imp 2611 2617
imp 2618 89
= 112 1
imp 2619 2620
imp 2607 2621
* 51 112
s 2623
= 160 2624
imp 2625 89
all 2626
imp 2627 89
* 1 2624
+ 2629 17
= 127 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2628 2635
imp 2636 89
= 7 2624
imp 2638 89
all 2639
imp 2640 89
+ 2629 5
= 127 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2641 2647
imp 2648 89
imp 2649 104
imp 2637 2650
all 2651
= 350 302
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 300 2657
imp 2658 89
= 350 314
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 313 2664
imp 2665 89
imp 2666 104
imp 2659 2667
all 2668
all 2669
all 2670
spec 327 5 694
spec 2671 1 2672
spec 325 0 2673
spec 2652 17 2674
spec 2622 51 2675
mp 386 2676 694
mp 345 2677 694
intro 2678
mp 386 694 694
intro 2680
intro 2681
mp 388 694 2682
intro 2683
dne 2684
mp 386 2679 2685
intro 2686
mp 373 694 694
intro 2688
intro 2689
mp 388 694 2690
intro 2691
dne 2692
mp 373 2687 2693
intro 2694
mp 389 694 694
intro 2696
intro 2697
mp 391 694 2698
intro 2699
dne 2700
mp 389 2695 2701
intro 2702
mp 391 694 2192
intro 2704
dne 2705
mp 345 2703 2706
intro 2707
mp 392 2708 694
mp 676 694 2709
intro 2710
gen 2711
mp 394 694 2712
intro 2713
dne 2714
mp 677 694 2715
intro 2716
gen 2717
mp 397 694 2718
intro 2719
dne 2720
intro 2721
gen 2722
gen 2723
mp 402 2595 2724
intro 2725
+ 2219 17
= 2727 213
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 300 2732
imp 2733 89
* 211 213
s 2735
= 374 2736
imp 2737 89
all 2738
imp 2739 89
* 2736 1
+ 2741 112
= 2742 350
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2740 2747
imp 2748 89
= 7 2736
imp 2750 89
all 2751
imp 2752 89
+ 2741 5
= 2754 350
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2753 2759
imp 2760 89
imp 2761 735
imp 2749 2762
* 214 350
s 2764
= 160 2765
imp 2766 89
all 2767
imp 2768 89
* 2765 1
+ 2770 17
= 2771 437
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 2769 2776
imp 2777 89
= 7 2765
imp 2779 89
all 2780
imp 2781 89
+ 2770 5
= 2783 437
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2782 2788
imp 2789 89
imp 2790 104
imp 2778 2791
all 2792
= 240 489
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 238 2798
imp 2799 89
= 252 489
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 251 2805
imp 2806 89
imp 2807 104
imp 2800 2808
all 2809
all 2810
spec 264 127 694
spec 2811 266 2812
spec 2793 5 2813
spec 2763 1 2814
* 1 2736
+ 2816 5
= 350 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2753 2822
imp 2823 89
imp 2824 2761
* 1899 1
+ 2826 5
= 2827 437
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 1903 2832
imp 2833 89
imp 1912 2834
all 2835
= 489 273
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 271 2841
imp 2842 89
= 282 489
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 271 2848
imp 2849 89
imp 2843 2850
all 2851
all 2852
spec 293 127 694
spec 2853 112 2854
spec 2836 17 2855
spec 2825 5 2856
mp 309 2857 694
mp 2734 2815 2858
spec 2825 1 2856
mp 321 2860 694
mp 2244 2859 2861
intro 2862
intro 2863
gen 2864
gen 2865
gen 2866
gen 2867
gen 2868
mp 328 2726 2869
intro 2870
mp 279 694 2309
intro 2872
dne 2873
mp 271 694 2874
mp 277 694 694
intro 2876
intro 2877
mp 279 694 2878
intro 2879
dne 2880
spec 2729 1 694
= 2323 1
= 1 213
refl 127
law 2885
subst 2884 127 273 694 2886
subst 2883 273 127 2887 2330
mp 283 2882 2888
intro 2889
mp 2731 694 2890
intro 2891
gen 2892
mp 276 2881 2893
intro 2894
dne 2895
mp 286 2875 2896
intro 2897
intro 2898
gen 2899
gen 2900
gen 2901
gen 2902
mp 294 2871 2903
intro 2904
imp 224 89
all 2906
= 220 2487
+ 1 127
+ 1 112
= 2909 2910
= 127 112
imp 2911 2912
+ 1 213
= 2914 13
= 213 5
imp 2915 2916
all 2917
spec 46 112 694
spec 2918 17 2919
spec 2913 219 2920
+ 1719 127
= 2922 1
= 350 1
+ 2435 112
+ 1719 112
= 2925 2926
= 1 17
= 374 214
imp 2929 89
all 2930
imp 2931 89
= 212 432
imp 2933 89
all 2934
imp 2935 89
+ 509 112
= 2937 350
+ 2435 127
= 2939 350
imp 2940 187
imp 2938 2941
imp 2936 2942
= 943 1005
imp 2944 89
all 2945
imp 2946 89
+ 944 127
= 2948 437
* 432 1
+ 2950 213
= 2951 437
imp 2952 187
imp 2949 2953
imp 2947 2954
all 2955
= 2113 1245
imp 2957 89
all 2958
imp 2959 89
+ 1006 213
= 2961 489
* 1005 1
+ 2963 17
= 2964 489
imp 2965 187
imp 2962 2966
imp 2960 2967
all 2968
all 2969
= 212 1410
imp 2971 89
all 2972
imp 2973 89
+ 1453 112
= 2975 997
* 1245 1
+ 2977 17
= 2978 997
imp 2979 187
imp 2976 2980
imp 2974 2981
all 2982
all 2983
all 2984
= 220 1281
= 223 1281
imp 2987 187
imp 2986 2988
imp 218 2989
all 2990
all 2991
all 2992
all 2993
spec 232 213 694
spec 2994 127 2995
spec 2985 17 2996
spec 2970 112 2997
spec 2956 1 2998
spec 2943 5 2999
mp 2932 3000 694
mp 224 3001 694
mp 221 3002 694
mp 108 828 3003
= 943 432
imp 3005 89
all 3006
imp 3007 89
= 2922 350
= 2925 350
imp 3010 824
imp 3009 3011
imp 3008 3012
= 2113 1005
imp 3014 89
all 3015
imp 3016 89
+ 944 213
= 3018 437
+ 2950 127
= 3020 437
imp 3021 187
imp 3019 3022
imp 3017 3023
all 3024
+ 1005 1
= 3026 1245
imp 3027 89
all 3028
imp 3029 89
+ 1006 350
= 3031 489
imp 3032 2966
imp 3030 3033
all 3034
all 3035
spec 2985 112 2996
spec 3036 17 3037
spec 3025 5 3038
spec 3013 1 3039
mp 218 3040 694
mp 221 3041 694
mp 224 3042 694
mp 187 3004 3043
refl 5
law 3045
subst 2928 5 1 3044 3046
subst 789 1 5 3047 798
refl 2487
law 3049
subst 2927 5 1 3048 3050
= 1 2937
refl 223
law 3053
subst 3052 223 213 694 3054
subst 2924 223 2487 3051 3055
subst 2923 213 2487 3056 694
mp 2908 2921 3057
mp 1545 694 3058
intro 3059
gen 3060
mp 2907 694 3061
intro 3062
dne 3063
mp 37 694 3064
intro 3065
gen 3066
mp 243 694 3067
intro 3068
dne 3069
intro 3070
mp 256 694 694
intro 3072
intro 3073
mp 258 694 3074
intro 3075
dne 3076
mp 256 3071 3077
intro 3078
mp 258 694 2571
intro 3080
dne 3081
mp 251 3079 3082
intro 3083
mp 259 3084 694
intro 3085
mp 244 694 694
intro 3087
intro 3088
mp 246 694 3089
intro 3090
dne 3091
mp 244 3086 3092
intro 3093
mp 238 694 694
intro 3095
intro 3096
mp 246 694 3097
intro 3098
dne 3099
mp 238 3094 3100
intro 3101
mp 247 3102 694
intro 3103
intro 3104
gen 3105
gen 3106
gen 3107
gen 3108
mp 265 2905 3109
intro 3110
s 2922
+ 3112 1
= 3113 2922
imp 3114 89
all 3115
imp 3116 89
spec 172 220 694
+ 2937 1
= 3119 2922
imp 3120 89
all 3121
imp 3122 89
= 3113 2937
imp 3124 89
all 3125
imp 3126 89
+ 2118 213
s 3128
+ 3129 1
* 432 17
+ 3131 127
= 3130 3132
imp 3133 89
all 3134
imp 3135 89
+ 3132 1
= 3137 5
imp 3138 89
all 3139
imp 3140 89
= 3130 5
imp 3142 89
all 3143
imp 3144 89
imp 3141 3145
imp 3136 3146
* 1005 127
+ 3148 350
s 3149
+ 3150 1
= 3151 17
imp 3152 89
all 3153
imp 3154 89
= 3151 5
imp 3156 89
all 3157
imp 3158 89
imp 108 3159
imp 3155 3160
all 3161
s 220
spec 125 3163 694
spec 3162 223 3164
spec 3147 220 3165
+ 1719 214
+ 3167 1
= 3168 2937
imp 3169 89
all 3170
imp 3171 89
= 3113 3167
imp 3173 89
all 3174
imp 3175 89
+ 2118 432
= 3130 3177
imp 3178 89
all 3179
imp 3180 89
+ 3177 1
= 3182 5
imp 3183 89
all 3184
imp 3185 89
imp 3186 3145
imp 3181 3187
spec 3162 2527 3164
spec 3188 223 3189
+ 1719 211
+ 3191 1
= 3192 3167
imp 3193 89
all 3194
imp 3195 89
= 3113 3191
imp 3197 89
all 3198
imp 3199 89
+ 2118 214
= 3130 3201
imp 3202 89
all 3203
imp 3204 89
+ 3201 1
= 3206 5
imp 3207 89
all 3208
imp 3209 89
imp 3210 3145
imp 3205 3211
+ 219 234
spec 3162 3213 3164
spec 3212 2527 3214
= 3163 3213
= 3112 1
imp 3217 3145
spec 110 3163 694
spec 3218 3213 3219
= 1 3191
addS 219 112
law 3222
refl 3213
law 3224
subst 3221 3213 3163 3223 3225
mp 3216 3220 3226
mp 3200 3215 3227
+ 1719 1
= 3229 1719
imp 3230 89
all 3231
imp 3232 89
+ 2118 1
= 3234 2118
imp 3235 89
all 3236
imp 3237 89
= 943 5
imp 3239 89
all 3240
imp 3241 89
+ 2118 5
= 3206 3243
imp 3244 89
all 3245
imp 3246 89
imp 3242 3247
imp 3238 3248
+ 3148 1
= 3250 3148
imp 3251 89
all 3252
imp 3253 89
+ 3148 17
+ 3255 1
+ 3148 5
= 3256 3257
imp 3258 89
all 3259
imp 3260 89
imp 108 3261
imp 3254 3262
all 3263
* 1245 213
+ 3265 1
= 3266 112
imp 3267 89
all 3268
imp 3269 89
+ 3265 17
+ 3271 1
= 3272 135
imp 3273 89
all 3274
imp 3275 89
imp 108 3276
imp 3270 3277
all 3278
all 3279
spec 144 219 694
spec 3280 219 3281
spec 3264 234 3282
spec 3249 211 3283
spec 92 219 694
mp 3233 3284 3285
mp 218 3286 694
mp 3196 3228 3287
mp 3176 3190 3288
+ 509 1
= 3290 2937
imp 3291 89
all 3292
imp 3293 89
= 3168 509
imp 3295 89
all 3296
imp 3297 89
= 3182 3131
imp 3299 89
all 3300
imp 3301 89
+ 3131 1
= 3303 5
imp 3304 89
all 3305
imp 3306 89
imp 3307 3186
imp 3302 3308
+ 3148 1005
+ 3310 1
= 3311 17
imp 3312 89
all 3313
imp 3314 89
= 3311 5
imp 3316 89
all 3317
imp 3318 89
imp 108 3319
imp 3315 3320
all 3321
spec 125 2527 694
spec 3322 222 3323
spec 3309 223 3324
* 214 159
+ 3326 1
= 3327 509
imp 3328 89
all 3329
imp 3330 89
= 3168 3326
imp 3332 89
all 3333
imp 3334 89
* 432 234
= 3182 3336
imp 3337 89
all 3338
imp 3339 89
+ 3336 1
= 3341 5
imp 3342 89
all 3343
imp 3344 89
imp 3345 3186
imp 3340 3346
spec 3322 2523 3323
spec 3347 222 3348
= 2527 2523
= 3167 1
imp 3351 3186
spec 110 2527 694
spec 3352 2523 3353
= 1 3326
mulS 211 5
law 3356
refl 2523
law 3358
subst 3355 2523 2527 3357 3359
mp 3350 3354 3360
mp 3335 3349 3361
= 3341 944
imp 3363 89
all 3364
imp 3365 89
imp 836 3366
imp 2117 3367
= 3026 1005
imp 3369 89
all 3370
imp 3371 89
* 1005 17
+ 3373 1
= 3374 1006
imp 3375 89
all 3376
imp 3377 89
imp 108 3378
imp 3372 3379
all 3380
+ 1245 1
= 3382 112
imp 3383 89
all 3384
imp 3385 89
* 1245 17
+ 3387 1
= 3388 148
imp 3389 89
all 3390
imp 3391 89
imp 108 3392
imp 3386 3393
all 3394
all 3395
spec 157 211 694
spec 3396 211 3397
spec 3381 6 3398
spec 3368 1 3399
mp 2112 3400 2151
mp 195 3401 694
mp 3331 3362 3402
mp 3298 3325 3403
= 223 223
spec 3292 17 694
mp 3405 3406 3054
intro 3407
mp 3294 3404 3408
mp 3172 3289 3409
mp 3127 3166 3410
= 223 220
= 2937 1
imp 3413 3141
spec 110 223 694
spec 3414 220 3415
= 1 2922
refl 220
law 3418
subst 3417 220 213 694 3419
subst 3413 213 220 3420 694
mp 3412 3416 3421
mp 3123 3411 3422
mp 3117 3118 3423
intro 3424
mp 195 3425 927
intro 3426
dne 3427
intro 3428
intro 3429
intro 3430
gen 3431
gen 3432
gen 3433
gen 3434
gen 3435
gen 3436
mp 233 3111 3437
intro 3438
imp 789 89
spec 198 1 694
spec 197 5 3441
imp 121 89
imp 3443 824
spec 189 5 694
spec 3444 1 3445
mp 183 3446 694
mp 187 3442 3447
imp 735 121
spec 110 5 694
spec 3449 1 3450
subst 789 1 5 694 798
mp 104 3451 3452
mp 108 694 3453
intro 3454
mp 3440 3448 3455
intro 3456
gen 3457
gen 3458
mp 210 3439 3459
intro 3460
= 160 17
imp 3462 89
all 3463
imp 3464 89
spec 172 5 694
= 374 17
imp 3467 89
all 3468
imp 3469 89
imp 108 836
imp 3470 3471
spec 1959 1 1960
spec 3472 5 3473
imp 735 89
imp 3475 836
imp 121 3476
spec 198 5 694
spec 3477 1 3478
mp 108 3479 694
mp 191 3480 694
mp 195 3474 3481
mp 187 3482 694
mp 3465 3466 3483
intro 3484
dne 3485
intro 3486
intro 3487
gen 3488
gen 3489
mp 203 3461 3490
intro 3491
spec 181 1 694
mp 175 3493 694
= 212 112
imp 3495 89
all 3496
imp 3497 89
spec 3496 1 694
+ 211 5
= 3500 1
= 1 133
refl 135
law 3503
subst 3502 135 17 694 3504
subst 1550 17 135 3505 1558
= 3500 128
subst 2928 5 176 694 3046
+ 51 2910
+ 112 176
+ 127 6
= 1 3511
= 3511 1
+ 112 403
+ 51 5
+ 127 3515
= 3516 1
+ 51 113
+ 127 5
+ 51 3519
= 3520 403
= 128 2909
spec 15 112 694
spec 3522 1 3523
refl 3518
law 3525
subst 3521 113 2910 3524 3526
+ 127 403
+ 51 128
= 3528 3529
+ 213 8
+ 213 1
+ 5 3532
= 3531 3533
all 3534
spec 34 112 694
spec 3535 51 3536
spec 3530 1 3537
subst 3517 3518 3509 3527 3538
= 3511 128
= 6 1
+ 1 51
spec 15 1 694
spec 14 51 3543
+ 5 51
= 1 3545
= 3545 1
+ 1 0
s 3548
+ 5 0
s 3550
= 3551 176
add0 1
law 3553
refl 3549
law 3555
subst 3552 3548 1 3554 3556
addS 1 0
law 3558
subst 3547 3549 176 3557 3559
refl 3542
law 3561
subst 3546 3542 176 3560 3562
subst 3541 3542 403 3544 3563
refl 3510
law 3565
subst 3540 176 403 3564 3566
subst 3513 3514 3509 3539 3567
subst 3512 3510 3509 3568 3566
+ 51 112
+ 3570 1
+ 51 127
+ 3572 5
= 3573 1
+ 3572 1
= 3575 3529
+ 3515 1
+ 51 8
= 3577 3578
all 3579
spec 23 51 694
spec 3580 112 3581
spec 3576 1 3582
subst 3574 3518 3509 3527 3583
= 3500 13
= 211 1
+ 112 51
spec 3522 51 3523
+ 127 51
= 1 3589
= 3589 1
+ 112 0
s 3592
+ 127 0
s 3594
= 3595 176
add0 112
law 3597
refl 3593
law 3599
subst 3596 3592 112 3598 3600
addS 112 0
law 3602
subst 3591 3593 234 3601 3603
refl 3587
law 3605
subst 3590 3587 234 3604 3606
subst 3586 3587 3570 3588 3607
refl 374
law 3609
subst 3585 234 3570 3608 3610
subst 3501 3571 3509 3584 3611
subst 3501 3509 3510 3569 3612
subst 3507 176 5 3508 3613
subst 3501 135 17 3506 3614
mp 3467 3499 3615
intro 3616
mp 3498 694 3617
intro 3618
gen 3619
mp 179 3494 3620
intro 3621
dne 3622
mp 3470 694 3623
intro 3624
= 112 113
subst 789 1 0 694 798
= 1 3592
+ 17 0
add0 17
law 3630
refl 3629
law 3632
subst 3628 3629 17 3631 3633
subst 3626 0 1 3627 3634
subst 2620 25 5 694 3635
mp 37 694 3636
intro 3637
dne 3638
mp 3470 694 3639
intro 3640
mp 175 3625 3641
intro 3642
dne 3643
mp 3470 694 3644
intro 3645
gen 3646
mp 107 694 3647
intro 3648
dne 3649
intro 3650
intro 3651
gen 3652
gen 3653
mp 199 3492 3654
intro 3655
= 8 159
imp 3657 89
all 3658
imp 3659 89
imp 624 3660
all 3661
imp 189 3662
all 3663
imp 97 89
= 8 0
imp 3666 89
all 3667
imp 3668 89
imp 3665 3669
all 3670
ind 189
mp 97 694 2591
intro 3673
dne 3674
intro 3675
gen 3676
mp 3671 3672 3677
= 25 234
imp 3679 89
all 3680
imp 3681 89
= 8 211
imp 3683 89
all 3684
imp 3685 89
spec 166 1 694
spec 165 17 3687
= 128 5
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
= 8 127
imp 3694 89
all 3695
imp 3696 89
imp 3693 3697
spec 3698 1 694
= 212 6
imp 3700 89
all 3701
imp 3702 89
imp 3692 3703
spec 166 17 694
spec 3704 1 3705
mp 121 3706 694
subst 1956 176 5 3508 3707
mp 3470 694 3708
intro 3709
mp 3443 3699 3710
mp 824 3688 3711
subst 3686 176 5 3508 3712
mp 3682 694 3713
intro 3714
gen 3715
mp 179 3494 3716
intro 3717
dne 3718
mp 3660 694 3719
intro 3720
= 8 234
imp 3722 89
all 3723
imp 3724 89
spec 97 6 694
subst 3725 0 1 3627 3726
mp 3660 694 3727
intro 3728
mp 175 3721 3729
intro 3730
dne 3731
intro 3732
gen 3733
intro 3734
gen 3735
mp 3664 3678 3736
mp 190 3656 3737
intro 3738
= 176 0
imp 3740 89
= 6 176
imp 3742 89
all 3743
imp 3744 89
imp 3741 3745
imp 181 3746
all 3747
= 0 0
imp 3749 89
= 0 176
imp 3751 89
all 3752
imp 3753 89
imp 3750 3754
ind 181
refl 0
law 3757
mp 3749 694 3758
intro 3759
dne 3760
intro 3761
mp 3755 3756 3762
= 176 176
spec 3743 1 694
refl 176
law 3766
mp 3764 3765 3767
intro 3768
intro 3769
intro 3770
gen 3771
mp 3748 3763 3772
mp 182 3739 3773
intro 3774
nz 1
law 3776
+ 5 176
= 3778 3550
+ 1 6
= 3780 3548
= 6 0
imp 3781 3782
+ 1 159
= 3784 13
= 159 5
imp 3785 3786
all 3787
spec 46 176 694
spec 3788 0 3789
spec 3783 5 3790
+ 17 6
= 3792 1
+ 159 5
= 3794 1
= 1 3629
add0 5
law 3797
refl 3550
law 3799
subst 3796 3550 5 3798 3800
subst 3795 5 3550 3801 694
+ 51 13
= 1 3794
+ 51 17
+ 3805 5
= 3806 1
+ 51 18
= 3808 403
= 25 42
spec 15 5 694
spec 3810 1 3811
refl 3578
law 3813
subst 3809 8 13 3812 3814
+ 3805 1
+ 51 25
= 3816 3817
spec 3580 5 3581
spec 3818 1 3819
subst 3807 3578 3803 3815 3820
= 3794 13
spec 3810 51 3811
+ 17 51
= 1 3824
= 3824 1
s 3629
= 3827 176
refl 3551
law 3829
subst 3828 3550 5 3798 3830
addS 5 0
law 3832
subst 3826 3551 6 3831 3833
refl 3545
law 3835
subst 3825 3545 6 3834 3836
subst 2467 3545 3515 3823 3837
refl 7
law 3839
subst 3822 6 3515 3838 3840
subst 3795 3577 3803 3821 3841
subst 3804 7 3803 3842 3840
+ 5 403
+ 17 3515
= 3845 1
+ 17 403
= 3847 3817
+ 112 8
+ 5 113
= 3849 3850
all 3851
spec 34 5 694
spec 3852 51 3853
spec 3848 1 3854
subst 3846 3578 3803 3815 3855
= 3792 25
refl 3778
law 3858
subst 3857 176 403 3564 3859
subst 3793 3844 3803 3856 3860
subst 3793 3803 7 3843 3861
subst 3793 7 3550 3802 3862
mp 3779 3791 3863
mp 3740 3777 3864
mp 89 694 3865
intro 3866
gen 3867
mp 170 694 3868
intro 3869
dne 3870
intro 3871
gen 3872
mp 173 3775 3873
intro 3874
= 374 159
imp 3876 89
all 3877
imp 3878 89
spec 3877 1 694
+ 234 5
= 3881 176
= 1 135
refl 25
law 3884
subst 3883 25 5 694 3885
subst 2928 5 25 3886 3046
= 3881 1
+ 51 42
s 25
s 135
= 1 3891
= 3891 1
+ 42 51
+ 5 112
+ 3895 51
= 3896 1
+ 1 3805
= 3844 3578
spec 34 1 694
spec 33 51 3900
spec 3899 17 3901
+ 1 3824
+ 5 3587
= 3904 8
= 113 2910
spec 15 17 694
spec 3906 51 3907
refl 3903
law 3909
subst 3905 3824 3805 3908 3910
+ 3895 1
= 3912 3850
spec 23 1 694
spec 22 17 3914
spec 3913 51 3915
subst 3897 3903 3898 3911 3916
subst 3897 3898 3889 3902 3917
s 42
= 1 3896
+ 42 0
s 3921
+ 3895 0
s 3923
= 3924 176
add0 42
law 3926
refl 3922
law 3928
subst 3925 3921 42 3927 3929
addS 42 0
law 3931
subst 3897 3922 3919 3930 3932
refl 3894
law 3934
subst 3920 3894 3919 3933 3935
= 3891 176
spec 3906 1 3907
refl 3890
law 3939
subst 3937 25 42 3938 3940
subst 3893 3919 3894 3936 3941
subst 3893 3894 3889 3918 3942
subst 3892 3890 3889 3943 3940
+ 3570 5
= 3945 1
+ 51 135
= 3947 403
refl 3817
law 3949
subst 3948 25 42 3938 3950
= 3571 3518
spec 3580 17 3581
spec 3952 1 3953
subst 3946 3817 3889 3951 3954
= 3881 13
= 234 1
= 1 3587
= 3587 1
= 3593 176
refl 3827
law 3961
subst 3960 3629 17 3631 3962
addS 17 0
law 3964
subst 3959 3827 159 3963 3965
refl 3824
law 3967
subst 3958 3824 159 3966 3968
subst 3957 3824 3805 3908 3969
refl 160
law 3971
subst 3956 159 3805 3970 3972
subst 3888 3816 3889 3955 3973
subst 3888 3889 3890 3944 3974
subst 3882 25 5 3887 3975
mp 161 3880 3976
intro 3977
mp 3879 694 3978
intro 3979
gen 3980
mp 107 694 3981
intro 3982
dne 3983
intro 3984
gen 3985
gen 3986
mp 167 3875 3987
intro 3988
* 213 112
+ 3990 1
= 3991 146
imp 3992 89
all 3993
imp 3994 89
* 350 127
+ 3996 1
= 3997 3990
imp 3998 89
all 3999
imp 4000 89
* 5 112
* 127 1
+ 4002 4003
+ 3990 4004
= 4005 146
spec 3999 4004 694
* 17 127
+ 4008 64
+ 3996 4009
= 4010 536
+ 213 5
+ 350 17
= 1 4013
refl 4012
law 4015
subst 4014 4012 127 694 4016
subst 2884 127 4012 4017 2886
* 4013 5
+ 4008 4019
+ 3996 4020
* 4013 1
= 4021 4022
= 1 3519
refl 113
law 4025
subst 4024 113 17 694 4026
subst 1550 17 113 4027 1558
= 4021 1
* 112 213
+ 4002 4030
+ 1312 4031
+ 64 4032
* 4012 113
* 4013 3519
= 1 4035
= 4035 1
+ 5 213
* 4038 2910
+ 17 350
+ 5 127
* 4040 4041
= 4042 1
+ 64 4002
+ 1312 4030
+ 4044 4045
* 5 17
+ 4047 4008
* 127 350
+ 351 4049
+ 4048 4050
= 4051 1
+ 4002 4045
+ 64 4053
+ 4008 4050
+ 4047 4055
+ 4047 1
= 4056 4057
+ 351 1
+ 4008 4059
+ 4008 1
+ 351 4061
= 4060 4062
+ 4030 8
+ 4030 1
+ 5 4065
= 4064 4066
all 4067
spec 34 4002 694
spec 4068 1312 4069
spec 4063 4030 4070
refl 4054
law 4072
subst 4058 4053 4032 4071 4073
+ 4048 1
+ 4047 4061
= 4075 4076
* 17 112
+ 4078 5
+ 4079 1
+ 4078 8
= 4080 4081
all 4082
spec 23 64 694
spec 4083 4002 4084
spec 4077 4045 4085
subst 4052 4054 4033 4074 4086
* 5 2910
* 213 2910
+ 4088 4089
* 17 4041
* 350 4041
+ 4091 4092
= 4093 1
+ 4044 4089
+ 4048 4092
= 4096 4075
= 4092 1
* 213 1
+ 4099 3990
* 350 5
+ 4101 3996
= 4102 1
+ 1312 3990
+ 351 3996
= 4105 4059
* 350 1
= 4107 1366
spec 66 213 694
spec 4108 112 4109
refl 4104
law 4111
subst 4106 3990 4030 4110 4112
+ 1 3996
= 4102 4114
spec 4108 1 4109
refl 4100
law 4117
subst 4115 4099 1312 4116 4118
subst 4103 4104 4045 4113 4119
* 350 8
+ 4101 4107
= 4121 4122
* 437 8
* 437 5
* 437 1
+ 4125 4126
= 4124 4127
all 4128
spec 74 213 694
spec 4129 1 4130
spec 4123 112 4131
subst 4098 4100 4045 4120 4132
refl 4095
law 4134
subst 4097 4089 4045 4133 4135
+ 1 4092
= 4093 4137
= 4091 1
+ 59 4002
+ 69 4008
+ 1 4008
= 4141 4142
* 1 17
= 70 4144
spec 66 5 694
spec 4145 1 4146
refl 4140
law 4148
subst 4143 59 64 4147 4149
* 112 8
+ 148 703
= 4151 4152
all 4153
spec 74 5 694
spec 4154 1 4155
spec 72 112 4156
subst 4139 4140 4044 4150 4157
refl 4090
law 4159
subst 4138 4088 4044 4158 4160
subst 4094 4095 4046 4136 4161
* 4040 1
+ 70 4107
= 4163 4164
* 135 1
+ 703 59
= 4166 4167
all 4168
spec 80 5 694
spec 4169 213 4170
spec 4165 2910 4171
subst 4043 4090 4046 4162 4172
subst 4043 4046 4033 4087 4173
* 4038 113
* 4040 3519
= 4176 4163
refl 4175
law 4178
subst 4177 113 2910 3524 4179
* 1 3519
= 4035 4181
+ 350 1
+ 1 350
= 4183 4184
spec 15 213 694
spec 4185 5 4186
refl 4034
law 4188
subst 4182 4012 4038 4187 4189
subst 4037 4175 4039 4180 4190
subst 4037 4039 4033 4174 4191
subst 4036 4034 4033 4192 4189
+ 1312 4002
+ 64 4194
+ 4030 4195
+ 351 4008
+ 4047 4197
+ 4049 4198
= 4199 1
+ 4030 4194
+ 64 4201
+ 4049 4197
+ 4047 4203
= 4204 4057
= 4203 1
+ 4030 4002
+ 1312 4207
+ 4049 4008
+ 351 4209
= 4210 4059
+ 4049 1
+ 1 4049
= 4212 4213
spec 15 4030 694
spec 4214 4002 4215
refl 4208
law 4217
subst 4211 4207 4031 4216 4218
+ 4049 4059
+ 351 4212
= 4220 4221
* 213 437
+ 4223 8
+ 4223 1
+ 5 4225
= 4224 4226
all 4227
spec 34 4030 694
spec 4228 1312 4229
spec 4222 4002 4230
subst 4206 4208 4032 4219 4231
refl 4202
law 4233
subst 4205 4201 4032 4232 4234
+ 4049 4057
+ 4047 4212
= 4236 4237
spec 4228 64 4229
spec 4238 4194 4239
subst 4200 4202 4033 4235 4240
* 4012 1
+ 4002 4242
+ 4030 4243
+ 4049 4020
= 4245 4212
= 4020 1
+ 64 1312
+ 4002 4248
+ 4047 351
+ 4008 4250
= 4251 1
+ 4002 1312
+ 64 4253
+ 4008 351
+ 4047 4255
= 4256 4057
= 4061 4142
spec 15 4002 694
spec 4258 1312 4259
refl 4254
law 4261
subst 4257 4253 4194 4260 4262
+ 4008 4057
= 4264 4076
spec 4068 64 4069
spec 4265 1312 4266
subst 4252 4254 4195 4263 4267
= 4020 4061
= 4019 1
* 4038 1
* 4040 5
= 4272 1
+ 59 4099
+ 69 4101
= 4275 1
+ 64 4099
+ 4047 4101
= 4278 4057
refl 4277
law 4280
subst 4279 4099 1312 4116 4281
+ 1 4101
= 4275 4283
refl 4274
law 4285
subst 4284 59 64 4147 4286
subst 4276 4277 4248 4282 4287
spec 4165 1 4171
subst 4273 4274 4248 4288 4289
= 4019 64
refl 4242
law 4292
subst 4291 4012 4038 4187 4293
subst 4270 4271 4248 4290 4294
refl 4243
law 4296
subst 4269 4242 4248 4295 4297
subst 4247 4249 4195 4268 4298
refl 4244
law 4300
subst 4246 4243 4195 4299 4301
+ 1 4020
= 4021 4303
+ 3990 4243
refl 4305
law 4306
subst 4304 3990 4030 4110 4307
subst 4029 4244 4196 4302 4308
subst 4029 4196 4033 4241 4309
subst 4029 4033 4034 4193 4310
subst 4023 113 17 4028 4311
subst 4011 4012 127 4018 4312
mp 4006 4007 4313
intro 4314
mp 4001 694 4315
intro 4316
gen 4317
mp 116 694 4318
intro 4319
dne 4320
mp 3995 694 4321
intro 4322
gen 4323
mp 131 694 4324
intro 4325
dne 4326
intro 4327
intro 4328
gen 4329
gen 4330
gen 4331
gen 4332
mp 158 3989 4333
intro 4334
+ 213 112
+ 4336 1
= 4337 133
imp 4338 89
all 4339
imp 4340 89
+ 350 127
+ 4342 1
= 4343 4336
imp 4344 89
all 4345
imp 4346 89
+ 4336 8
= 4348 133
spec 4345 8 694
+ 4342 18
= 4351 2910
+ 4013 1
= 4351 4353
= 4351 1
+ 112 213
+ 5 4356
+ 1 4357
+ 4012 113
+ 4013 3519
= 1 4360
= 4360 1
+ 4038 2910
+ 4040 4041
= 4364 1
+ 1 4356
+ 5 4366
spec 3852 1 3853
spec 32 4356 4368
+ 213 2910
+ 5 4370
+ 350 4041
+ 17 4372
= 4373 25
= 4372 1
+ 1 4336
+ 5 4342
= 4377 8
spec 4185 112 4186
refl 4376
law 4380
subst 4378 4336 4356 4379 4381
+ 350 8
+ 5 4183
= 4383 4384
+ 437 8
+ 5 1933
= 4386 4387
all 4388
spec 34 213 694
spec 4389 1 4390
spec 4385 112 4391
subst 4375 4376 4366 4382 4392
refl 4371
law 4394
subst 4374 4370 4366 4393 4395
+ 4040 1
+ 17 4183
= 4397 4398
+ 135 1
= 4400 3849
all 4401
spec 23 5 694
spec 4402 213 4403
spec 4399 2910 4404
subst 4365 4371 4367 4396 4405
subst 4365 4367 4358 4369 4406
+ 4038 113
+ 4040 3519
= 4409 4397
refl 4408
law 4411
subst 4410 113 2910 3524 4412
+ 1 3519
= 4360 4414
refl 4359
law 4416
subst 4415 4012 4038 4187 4417
subst 4362 4408 4363 4413 4418
subst 4362 4363 4358 4407 4419
subst 4361 4359 4358 4420 4417
+ 4356 13
+ 127 350
+ 5 17
+ 4423 4424
= 4425 1
+ 1 4038
+ 112 4427
+ 5 4040
+ 127 4429
= 4430 1
+ 112 4038
+ 1 4432
+ 127 4040
+ 5 4434
= 4435 8
+ 127 25
+ 17 128
= 4437 4438
spec 3535 5 3536
spec 4439 213 4440
refl 4433
law 4442
subst 4436 4432 4357 4441 4443
+ 127 8
+ 5 128
= 4445 4446
spec 3535 1 3536
spec 4447 4038 4448
subst 4431 4433 4358 4444 4449
+ 213 13
+ 112 4451
+ 350 4424
+ 127 4453
= 4454 128
= 4453 1
+ 1 4012
+ 5 4013
= 4458 8
refl 4457
law 4460
subst 4459 4012 4038 4187 4461
spec 4385 5 4391
subst 4456 4457 4427 4462 4463
refl 4452
law 4465
subst 4455 4451 4427 4464 4466
+ 4423 1
+ 127 4183
= 4468 4469
+ 4012 1
= 4471 3531
all 4472
spec 23 112 694
spec 4473 213 4474
spec 4470 13 4475
subst 4426 4452 4428 4467 4476
subst 4426 4428 4358 4450 4477
+ 4356 8
+ 4423 18
= 4480 4468
refl 4479
law 4482
subst 4481 8 13 3812 4483
+ 1 18
= 4351 4485
refl 4348
law 4487
subst 4486 4336 4356 4379 4488
subst 4355 4479 4422 4484 4489
subst 4355 4422 4358 4478 4490
subst 4355 4358 4359 4421 4491
subst 4354 113 17 4028 4492
subst 4352 4012 127 4018 4493
mp 4349 4350 4494
intro 4495
mp 4347 694 4496
intro 4497
gen 4498
mp 116 694 4499
intro 4500
dne 4501
mp 4341 694 4502
intro 4503
gen 4504
mp 131 694 4505
intro 4506
dne 4507
intro 4508
intro 4509
gen 4510
gen 4511
gen 4512
gen 4513
mp 145 4335 4514
intro 4515
= 128 17
imp 4517 89
all 4518
imp 4519 89
= 3532 112
imp 4521 89
all 4522
imp 4523 89
= 4445 17
spec 4522 8 694
+ 213 18
= 4527 1
= 4527 13
= 1 127
+ 213 17
= 1 4531
refl 3519
law 4533
subst 4532 3519 112 694 4534
refl 112
law 4536
subst 4530 112 3519 4535 4537
+ 1 4041
+ 3519 1
+ 4531 5
= 1 4541
= 4541 1
+ 4041 1
+ 17 213
+ 4545 5
= 4546 1
+ 5 2909
spec 32 127 4368
+ 17 4012
= 4550 25
= 3532 2914
spec 15 127 694
spec 4552 1 4553
refl 4446
law 4555
subst 4551 128 2909 4554 4556
+ 4545 1
+ 17 3532
= 4558 4559
spec 4402 127 4403
spec 4560 1 4561
subst 4547 4446 4548 4557 4562
subst 4547 4548 4539 4549 4563
= 4541 13
spec 4552 5 4553
refl 4540
law 4567
subst 4565 3519 4041 4566 4568
subst 4543 4544 4539 4564 4569
subst 4542 4540 4539 4570 4568
+ 127 13
+ 213 4424
= 4573 1
+ 5 4531
= 4575 8
refl 4414
law 4577
subst 4576 3519 4041 4566 4578
all 4385
spec 34 127 694
spec 4580 1 4581
spec 3534 5 4582
subst 4574 4414 4539 4579 4583
= 4527 3532
refl 4445
law 4586
subst 4585 8 13 3812 4587
subst 4528 4572 4539 4584 4588
subst 4528 4539 4540 4571 4589
subst 4529 3519 112 4538 4590
subst 4528 113 17 4028 4591
mp 4525 4526 4592
intro 4593
mp 4524 694 4594
intro 4595
gen 4596
mp 116 694 4597
intro 4598
dne 4599
mp 4520 694 4600
intro 4601
gen 4602
mp 116 694 4603
intro 4604
dne 4605
intro 4606
intro 4607
gen 4608
gen 4609
gen 4610
mp 126 4516 4611
intro 4612
= 3550 1
spec 106 0 694
= 3629 1
subst 4616 5 1 694 3798
mp 4614 4615 4617
intro 4618
intro 4619
gen 4620
gen 4621
mp 111 4613 4622
intro 4623
= 3542 176
spec 100 51 694
= 1 6
subst 4627 176 403 3564 3767
subst 3547 403 176 4628 3544
mp 4625 4626 4629
intro 4630
gen 4631
mp 103 4624 4632
intro 4633
spec 95 1 694
spec 3 1 694
mp 3 4635 4636
intro 4637
gen 4638
mp 98 4634 4639
intro 4640
= 3548 1
spec 90 0 694
mp 4642 4643 3554
intro 4644
gen 4645
mp 93 4641 4646
intro 4647
* 69 176
* 5 176
* 17 4650
= 4649 4651
imp 84 4652
all 4653
* 59 0
* 1 0
* 5 4656
= 4655 4657
ind 84
* 69 0
= 4660 1
= 0 1
* 5 0
* 17 0
= 4664 70
= 1 4663
mul0 1
law 4667
refl 4656
law 4669
subst 4666 4656 0 4668 4670
refl 4663
law 4672
subst 4665 0 4656 4671 4673
= 1 4664
mul0 5
law 4676
subst 4675 4663 0 4677 4673
subst 4662 4663 4657 4674 4678
mul0 59
law 4680
subst 4661 0 4657 4679 4681
mp 4658 4659 4682
* 112 17
* 4684 6
= 4685 1
+ 82 69
* 4684 5
+ 4688 4684
= 4689 1
+ 83 69
* 112 69
+ 4692 4684
= 4693 1
+ 59 5
* 17 4695
+ 69 17
* 112 4697
= 4698 703
* 17 6
= 1 4700
mulS 5 1
law 4702
refl 4650
law 4704
subst 4701 4650 4695 4703 4705
refl 4696
law 4707
subst 4699 4695 4650 4706 4708
= 1 4698
+ 69 1
* 112 4711
+ 4692 703
= 4712 4713
* 127 8
* 127 5
+ 4716 4003
= 4715 4717
all 4718
spec 74 17 694
spec 4719 59 4720
spec 4714 5 4721
subst 4710 4696 4691 4722 4708
subst 4694 4696 4651 4709 4723
+ 1 4684
= 4689 4725
refl 4687
law 4727
subst 4726 82 83 694 4728
subst 4690 4691 4651 4724 4729
mulS 69 1
law 4731
subst 4686 4687 4651 4730 4732
intro 4733
gen 4734
mp 4654 4683 4735
gen 4736
gen 4737
mp 87 4648 4738
intro 4739
+ 112 17
* 4741 5
= 4742 1
* 1 18
* 5 4741
= 4745 1
+ 4144 64
+ 4002 4047
= 4748 1
+ 70 64
+ 148 4047
+ 148 1
= 4751 4752
spec 66 1 694
spec 65 5 4754
refl 4750
law 4756
subst 4753 64 59 4755 4757
+ 1 4047
= 4748 4759
spec 65 17 4754
refl 4747
law 4762
subst 4760 4144 70 4761 4763
subst 4749 4750 77 4758 4764
* 5 113
+ 4002 59
= 4766 4767
spec 74 1 694
spec 73 17 4769
spec 4768 5 4770
subst 4746 4747 77 4765 4771
* 4741 1
* 1 4741
= 4773 4774
spec 66 18 694
spec 4775 1 4776
subst 4743 4744 77 4772 4777
gen 4778
gen 4779
gen 4780
mp 81 4740 4781
intro 4782
* 17 3778
* 17 176
+ 69 4785
= 4784 4786
imp 72 4787
all 4788
* 5 3548
+ 59 4663
= 4790 4791
ind 72
* 17 3550
= 4794 1
= 69 1
+ 59 0
+ 69 0
= 4798 4711
refl 4797
law 4800
subst 4799 0 4663 4678 4801
= 1 4798
add0 59
law 4804
subst 4803 4797 59 4805 4801
subst 4796 4797 4791 4802 4806
= 4794 70
refl 4790
law 4809
subst 4808 3548 1 3554 4810
subst 4795 59 4791 4807 4811
mp 4792 4793 4812
* 112 3792
= 4814 1
* 17 9
s 18
* 112 4817
= 4818 1
+ 68 17
* 112 18
+ 4821 112
= 4822 1
+ 71 17
+ 4684 148
+ 4825 112
= 4826 1
+ 70 17
+ 69 4828
+ 148 112
+ 4684 4830
+ 4684 1
= 4831 4832
* 112 6
= 1 4834
mulS 17 1
law 4836
refl 4785
law 4838
subst 4835 4785 4828 4837 4839
refl 4829
law 4841
subst 4833 4828 4785 4840 4842
+ 4825 1
+ 4684 4752
= 4844 4845
* 127 112
+ 4847 5
+ 4848 1
+ 4847 8
= 4849 4850
all 4851
spec 23 69 694
spec 4852 70 4853
spec 4846 17 4854
subst 4827 4829 4786 4843 4855
= 4822 2910
refl 4820
law 4858
subst 4857 68 71 694 4859
subst 4823 4824 4786 4856 4860
mulS 17 8
law 4862
subst 4819 4820 4786 4861 4863
= 4814 703
addS 5 1
law 4866
refl 4784
law 4868
subst 4865 3778 9 4867 4869
subst 4815 4816 4786 4864 4870
intro 4871
gen 4872
mp 4789 4813 4873
gen 4874
gen 4875
mp 75 4783 4876
intro 4877
= 4650 2231
imp 65 4879
all 4880
= 4656 48
ind 65
= 4663 1
* 0 5
= 1 4885
spec 49 1 694
refl 48
law 4888
subst 4886 48 0 4887 4889
subst 4884 0 48 4890 4668
mp 4882 4883 4891
= 4700 1
= 4697 1
+ 64 5
* 6 17
= 1 4896
spec 62 1 694
spec 61 5 4898
refl 2231
law 4900
subst 4897 2231 4895 4899 4901
= 4697 42
refl 4695
law 4904
subst 4903 59 64 694 4905
subst 4894 4895 2231 4902 4906
subst 4893 4695 2231 4907 4703
intro 4908
gen 4909
mp 4881 4892 4910
gen 4911
mp 67 4878 4912
intro 4913
* 6 176
+ 4650 176
= 4915 4916
imp 61 4917
all 4918
+ 4656 0
= 2391 4920
ind 61
= 2395 1
+ 4663 0
= 1 4924
add0 4656
law 4926
refl 4920
law 4928
subst 4925 4920 4656 4927 4929
subst 4662 4656 4920 4930 4671
subst 4923 0 4920 4931 2399
mp 4921 4922 4932
* 159 6
= 4934 1
* 159 5
+ 4936 159
= 4937 1
+ 60 6
+ 69 5
+ 4940 159
= 4941 1
+ 60 5
s 4943
+ 4940 17
s 4945
= 4946 1
+ 4695 1
s 4948
+ 4697 5
s 4950
= 4951 1
+ 4695 176
+ 4697 6
= 4954 3780
refl 4953
law 4956
subst 4955 4695 4650 4706 4957
= 1 4954
addS 4695 1
law 4960
subst 4959 4953 4949 4961 4957
subst 4952 4953 4916 4958 4962
= 4946 176
+ 4940 1
+ 4711 5
= 4965 4966
+ 4684 5
+ 4968 1
+ 4832 5
= 4969 4970
all 4971
spec 29 59 694
spec 4972 1 4973
spec 4967 5 4974
refl 4944
law 4976
subst 4964 4943 4948 4975 4977
subst 4947 4949 4916 4963 4978
addS 60 5
law 4980
subst 4942 4944 4916 4979 4981
= 4937 3784
subst 4983 58 60 694 2542
subst 4938 4939 4916 4982 4984
mulS 6 1
law 4986
subst 4935 2540 4916 4985 4987
intro 4988
gen 4989
mp 4919 4933 4990
gen 4991
mp 63 4914 4992
intro 4993
* 51 176
= 4995 176
imp 56 4996
all 4997
* 51 0
= 4999 0
ind 56
mul0 51
law 5002
mp 5000 5001 5003
* 51 6
= 5005 1
+ 55 51
+ 331 51
= 5008 1
+ 55 0
s 5010
+ 331 0
s 5012
= 5013 1
s 55
= 332 176
refl 5015
law 5017
subst 5016 55 1 694 5018
= 5013 176
add0 55
law 5021
refl 5011
law 5023
subst 5020 5010 55 5022 5024
subst 5014 5015 176 5019 5025
addS 55 0
law 5027
subst 5009 5011 176 5026 5028
mulS 51 1
law 5030
subst 5006 5007 176 5029 5031
intro 5032
gen 5033
mp 4998 5004 5034
mp 57 4994 5035
intro 5036
* 5 51
= 5038 1
+ 4656 1
+ 4663 5
= 5041 1
= 5041 13
refl 5040
law 5044
subst 5043 4656 0 4668 5045
subst 5042 2 1 4636 5046
mulS 1 0
law 5048
subst 5039 5040 1 5047 5049
gen 5050
mp 54 5037 5051
intro 5052
* 0 176
= 5054 0
imp 49 5055
all 5056
* 0 0
= 5058 0
ind 49
mul0 0
law 5061
mp 5059 5060 5062
* 0 6
= 5064 1
+ 48 0
+ 4885 0
= 5067 1
add0 48
law 5069
subst 5068 48 0 694 5070
mulS 0 1
law 5072
subst 5065 5066 0 5071 5073
intro 5074
gen 5075
mp 5057 5063 5076
mp 50 5053 5077
intro 5078
= 113 25
imp 5080 1545
= 128 8
= 127 5
imp 5082 5083
all 5084
spec 40 17 694
spec 5085 5 5086
spec 5081 1 5087
= 135 1
= 3895 1
spec 14 5 3543
subst 5090 13 8 5091 694
subst 5089 42 8 5092 3938
mp 36 5088 5093
intro 5094
gen 5095
gen 5096
gen 5097
mp 47 5079 5098
intro 5099
+ 17 176
= 5101 3778
imp 5102 37
imp 38 5103
all 5104
= 3550 3548
imp 5106 104
ind 38
subst 4616 3548 1 3554 694
subst 735 3550 1 5109 3801
intro 5110
mp 5107 5108 5111
= 3890 9
inj 25 8
law 5114
+ 112 6
= 5116 1
subst 5117 3778 9 4867 694
= 1 5116
addS 17 1
law 5120
refl 5101
law 5122
subst 5119 5101 3890 5121 5123
subst 3893 5101 9 5118 5124
mp 5113 5115 5125
mp 36 694 5126
intro 5127
intro 5128
gen 5129
mp 5105 5112 5130
gen 5131
gen 5132
mp 41 5100 5133
intro 5134
+ 112 18
= 5136 1
+ 4741 5
= 5138 1
+ 4424 1
+ 17 112
+ 5141 1
+ 17 113
= 5142 5143
spec 4402 17 4403
spec 5144 1 5145
= 5138 13
spec 3906 5 3907
refl 19
law 5149
subst 5147 18 4424 5148 5150
subst 5139 5140 31 5146 5151
= 1 5138
+ 4741 1
+ 112 25
= 5154 5155
= 4540 4445
all 5157
spec 23 17 694
spec 5158 5 5159
spec 5156 1 5160
subst 5153 19 20 5161 5150
subst 5137 19 31 5152 5162
gen 5163
gen 5164
gen 5165
mp 35 5135 5166
intro 5167
+ 17 13
+ 135 17
= 1 5170
spec 5158 1 5159
spec 4401 5 5172
refl 26
law 5174
subst 5171 26 5169 5173 5175
= 5136 113
refl 20
law 5178
subst 5177 8 13 3812 5179
subst 5137 5169 26 5176 5180
subst 5139 20 26 5181 5161
gen 5182
gen 5183
gen 5184
mp 30 5168 5185
intro 5186
+ 18 176
+ 17 3778
= 5188 5189
imp 21 5190
all 5191
+ 8 0
+ 5 3548
= 5193 5194
ind 21
+ 18 0
= 5197 1
= 18 25
= 1 3550
refl 3548
law 5201
subst 5200 3548 1 3554 5202
refl 8
law 5204
subst 5199 1 3548 5203 5205
add0 8
law 5207
subst 5198 8 5194 5206 5208
mp 5195 5196 5209
+ 4741 6
= 5211 1
s 19
s 5138
= 5214 1
s 20
s 5136
= 5217 1
+ 17 9
+ 112 4817
= 5220 113
= 1 3792
subst 5222 3778 9 4867 3859
refl 5219
law 5224
subst 5221 9 3778 5223 5225
= 1 5220
addS 17 8
law 5228
subst 5227 5219 5216 5229 5225
subst 5218 5219 5189 5226 5230
= 5214 176
refl 5213
law 5233
subst 5232 19 20 694 5234
subst 5215 5216 5189 5231 5235
addS 18 1
law 5237
subst 5212 5213 5189 5236 5238
intro 5239
gen 5240
mp 5192 5210 5241
gen 5242
gen 5243
mp 24 5187 5244
intro 5245
+ 176 5
= 3778 5247
imp 14 5248
all 5249
= 3548 2
ind 14
+ 0 5
= 1 5253
refl 2
law 5255
subst 5254 2 1 4636 5256
subst 4614 1 2 5257 3554
mp 5251 5252 5258
= 4817 1
s 13
+ 6 17
= 1 5262
spec 11 1 694
spec 10 5 5264
refl 5247
law 5266
subst 5263 5247 5261 5265 5267
= 4817 176
refl 9
law 5270
subst 5269 8 13 694 5271
subst 5260 5261 5247 5268 5272
subst 3793 9 5247 5273 4867
intro 5274
gen 5275
mp 5250 5259 5276
gen 5277
mp 16 5246 5278
intro 5279
+ 6 176
s 3778
= 5281 5282
imp 10 5283
all 5284
+ 176 0
= 5286 3549
ind 10
+ 6 0
= 5289 1
subst 3742 1 3548 5203 3767
add0 176
law 5292
subst 5290 176 3549 5291 5293
mp 5287 5288 5294
+ 159 6
= 5296 1
s 7
s 3794
= 5299 1
s 9
s 4817
= 5302 176
refl 5301
law 5304
subst 5303 9 3778 5223 5305
= 5299 176
refl 5298
law 5308
subst 5307 7 9 694 5309
subst 5300 5301 5282 5306 5310
addS 6 1
law 5312
subst 5297 5298 5282 5311 5313
intro 5314
gen 5315
mp 5285 5295 5316
gen 5317
mp 12 5280 5318
intro 5319
+ 0 176
= 5321 176
imp 3 5322
all 5323
+ 0 0
= 5325 0
ind 3
add0 0
law 5328
mp 5326 5327 5329
+ 0 6
= 5331 1
s 2
s 5253
= 5334 176
refl 5333
law 5336
subst 5335 2 1 694 5337
addS 0 1
law 5339
subst 5332 5333 176 5338 5340
intro 5341
gen 5342
mp 5324 5330 5343
mp 4 5320 5344"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n2)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n2)))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (n1 = n2)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ ((∃ n3 : Nat, ((n1 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → False)))))))) → ((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → False)))))))) → (n1 = n2))))))) :=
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
