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
= 32 4
imp 82 10
all 83
imp 84 10
* 24 40
s 86
= 32 87
imp 88 10
all 89
imp 90 10
v n9
* 2 87
+ 93 6
= 92 94
imp 95 10
all 96
imp 97 10
imp 98 10
imp 91 99
imp 100 10
imp 101 10
all 102
imp 103 10
imp 85 104
all 105
+ 6 2
= 107 4
imp 108 10
all 109
imp 110 10
* 24 26
s 112
= 32 113
imp 114 10
all 115
imp 116 10
* 2 113
+ 118 6
= 33 119
imp 120 10
all 121
imp 122 10
imp 123 10
imp 117 124
imp 125 10
imp 126 10
all 127
imp 128 10
imp 111 129
all 130
z
s 132
s 133
+ 134 2
* 133 4
s 136
= 135 137
imp 138 10
all 139
imp 140 10
v n5
* 2 137
+ 143 133
= 142 144
imp 145 10
all 146
imp 147 10
imp 148 10
imp 141 149
imp 150 10
= 3 26
imp 152 10
all 153
imp 154 10
* 1 33
s 156
= 25 157
imp 158 10
all 159
imp 160 10
* 2 157
+ 162 14
= 40 163
imp 164 10
all 165
imp 166 10
imp 167 10
imp 161 168
imp 169 10
* 1 92
s 171
= 32 172
imp 173 10
all 174
imp 175 10
v n10
* 2 172
+ 178 6
= 177 179
imp 180 10
all 181
imp 182 10
imp 183 10
imp 176 184
imp 185 10
* 14 6
s 187
+ 188 2
s 1
* 190 33
s 191
= 189 192
imp 193 10
all 194
imp 195 10
* 2 192
+ 197 187
= 40 198
imp 199 10
all 200
imp 201 10
imp 202 10
imp 196 203
imp 204 10
imp 186 205
imp 170 206
imp 155 207
all 208
all 209
all 210
* 1 4
s 212
= 32 213
imp 214 10
all 215
imp 216 10
* 2 213
+ 218 6
= 142 219
imp 220 10
all 221
imp 222 10
imp 223 10
imp 217 224
imp 225 10
= 25 142
imp 227 10
all 228
imp 229 10
* 6 2
= 231 14
imp 232 10
all 233
imp 234 10
= 231 142
imp 236 10
all 237
imp 238 10
= 2 133
imp 239 240
imp 235 241
all 242
imp 101 243
imp 230 244
all 245
all 246
= 231 0
imp 248 10
all 249
imp 250 10
imp 251 240
imp 235 252
all 253
imp 247 254
imp 254 247
imp 256 10
imp 255 257
imp 258 10
imp 226 259
imp 211 260
imp 151 261
imp 131 262
imp 106 263
all 264
all 265
all 266
all 267
all 268
all 269
all 270
imp 235 240
imp 251 272
all 273
imp 274 254
all 275
all 276
imp 277 10
imp 271 278
imp 279 10
imp 280 10
imp 81 281
imp 282 10"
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
= 70 5
imp 747 89
all 748
imp 749 89
imp 207 123
imp 750 751
all 752
all 753
= 48 5
imp 755 89
all 756
imp 757 89
imp 758 206
all 759
imp 298 119
imp 750 761
all 762
all 763
= 59 51
imp 765 89
all 766
imp 767 89
= 1 51
imp 768 769
all 770
imp 298 769
imp 768 772
all 773
imp 89 89
imp 774 775
imp 775 774
imp 777 89
imp 776 778
imp 779 89
all 780
imp 231 89
all 782
imp 783 89
imp 784 206
all 785
imp 298 298
imp 102 787
all 788
imp 789 89
imp 92 790
imp 791 89
imp 792 89
imp 102 793
imp 794 89
all 795
+ 69 1
= 797 127
imp 798 89
imp 453 799
imp 800 89
imp 801 89
all 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 259 807
all 808
all 809
= 17 0
= 1 127
imp 811 812
+ 268 5
= 814 142
imp 815 89
all 816
imp 817 89
imp 818 89
imp 453 819
imp 820 89
imp 523 821
imp 822 89
imp 813 823
imp 824 89
imp 801 825
all 826
all 827
all 828
all 829
= 5 0
= 1 17
imp 831 832
+ 70 5
= 834 127
imp 835 89
all 836
imp 837 89
imp 838 89
imp 409 839
imp 840 89
imp 255 841
imp 842 89
imp 833 843
imp 844 89
imp 845 89
all 846
imp 847 89
all 848
all 849
imp 446 298
imp 527 851
all 852
imp 853 89
imp 298 854
imp 855 89
imp 856 89
imp 446 857
imp 858 89
imp 527 298
imp 446 860
all 861
imp 862 89
imp 446 863
imp 864 89
imp 865 89
imp 298 866
imp 867 89
imp 859 868
all 869
all 870
all 871
= 268 18
imp 873 89
all 874
imp 875 89
= 268 5
imp 877 89
all 878
imp 879 89
imp 876 880
imp 272 881
all 882
all 883
all 884
imp 876 272
imp 880 886
all 887
all 888
all 889
+ 17 163
+ 0 268
= 891 892
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 899 750
all 900
all 901
* 394 5
+ 142 903
* 394 1
+ 127 905
= 904 906
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
+ 127 903
+ 17 905
= 914 915
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
= 904 915
imp 923 89
all 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 922 929
imp 913 930
all 931
all 932
all 933
all 934
* 142 5
+ 127 936
* 142 1
+ 17 938
= 937 939
imp 940 89
all 941
imp 942 89
imp 943 89
all 944
imp 945 89
+ 17 936
+ 127 938
= 947 948
imp 949 89
all 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 946 955
all 956
all 957
all 958
= 938 127
imp 960 89
all 961
imp 962 89
imp 946 922
imp 963 964
all 965
all 966
all 967
all 968
imp 750 899
all 970
all 971
imp 398 298
imp 527 973
all 974
imp 975 89
imp 527 976
imp 977 89
imp 978 89
imp 446 979
imp 980 89
imp 446 973
all 982
imp 983 89
imp 527 984
imp 985 89
imp 986 89
imp 298 987
imp 988 89
imp 981 989
imp 913 990
all 991
all 992
all 993
all 994
imp 811 831
= 7 142
imp 997 89
all 998
imp 999 89
+ 378 1
= 1001 142
imp 1002 89
imp 1000 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 523 1008
imp 1009 89
imp 996 1010
imp 1011 89
imp 801 1012
all 1013
all 1014
all 1015
all 1016
imp 831 206
imp 255 804
imp 1019 89
imp 1018 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
all 1025
all 1026
= 695 394
imp 1028 89
all 1029
imp 1030 89
* 142 127
+ 1032 17
= 1033 394
imp 1034 89
imp 1031 1035
imp 1036 89
= 7 394
imp 1038 89
all 1039
imp 1040 89
+ 936 1
= 1042 394
imp 1043 89
imp 1041 1044
imp 1045 89
= 127 5
= 17 1
imp 1048 89
imp 1047 1049
imp 1050 89
imp 1046 1051
imp 1037 1052
all 1053
all 1054
all 1055
all 1056
all 1057
all 1058
imp 825 801
imp 1012 1060
imp 523 1061
all 1062
all 1063
all 1064
all 1065
imp 825 798
imp 1012 1067
all 1068
all 1069
all 1070
all 1071
+ 142 268
= 891 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 845 1080
all 1081
all 1082
all 1083
= 127 0
= 5 17
imp 1085 1086
= 184 142
imp 1088 89
all 1089
imp 1090 89
+ 938 17
= 1092 127
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 389 1099
imp 1100 89
imp 1087 1101
imp 1102 89
imp 398 860
all 1104
imp 1105 89
imp 446 1106
imp 1107 89
imp 1108 89
imp 527 1109
imp 1110 89
imp 989 1111
imp 1103 1112
all 1113
all 1114
all 1115
all 1116
imp 859 89
all 1118
imp 1119 89
imp 405 1120
all 1121
all 1122
all 1123
all 1120
all 1125
imp 750 880
imp 272 1127
all 1128
all 1129
all 1130
* 378 1
= 1132 163
imp 1133 89
all 1134
imp 1135 89
imp 750 1136
all 1137
all 1138
all 1139
imp 811 89
imp 1136 750
imp 1141 1142
all 1143
all 1144
all 1145
= 268 394
imp 1147 89
all 1148
imp 1149 89
= 268 142
imp 1151 89
all 1152
imp 1153 89
= 59 542
imp 1155 89
all 1156
imp 1157 89
imp 398 527
imp 1158 1159
all 1160
imp 1161 89
imp 1154 1162
imp 1163 89
imp 1164 89
imp 1150 1165
imp 1166 89
* 17 394
= 59 1168
imp 1169 89
all 1170
imp 1171 89
* 17 142
= 59 1173
imp 1174 89
all 1175
imp 1176 89
* 17 127
= 59 1178
imp 1179 89
all 1180
imp 1181 89
imp 1177 1182
imp 1172 1183
imp 1167 1184
all 1185
all 1186
all 1187
all 1188
all 1189
imp 119 750
all 1191
all 1192
imp 446 772
all 1194
= 55 17
imp 1196 89
all 1197
imp 1198 89
imp 298 768
imp 446 1200
all 1201
imp 1202 89
imp 97 1203
imp 1204 89
imp 1205 89
imp 1199 1206
imp 1207 89
imp 1195 1208
all 1209
all 1210
imp 446 769
imp 298 1212
all 1213
= 59 378
imp 1215 89
all 1216
imp 1217 89
imp 1218 446
imp 446 1218
imp 1220 89
imp 1219 1221
imp 1222 89
imp 1214 1223
all 1224
all 1225
all 1226
imp 527 769
imp 298 1228
all 1229
imp 1218 298
imp 298 1218
imp 1232 89
imp 1231 1233
imp 1234 89
imp 1230 1235
all 1236
all 1237
all 1238
imp 527 772
all 1240
imp 1195 1241
imp 272 1242
all 1243
all 1244
all 1245
imp 1195 1214
all 1247
all 1248
= 59 1032
imp 1250 89
all 1251
imp 1252 89
imp 1253 772
all 1254
imp 1195 1255
imp 1241 1256
all 1257
all 1258
all 1259
imp 729 89
all 1261
imp 1262 89
imp 453 1263
all 1264
= 7 411
imp 1266 89
all 1267
imp 1268 89
* 1 411
+ 1270 5
= 542 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1269 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 294 1281
all 1282
s 51
+ 1284 1
* 51 127
s 1286
= 1285 1287
imp 1288 89
all 1289
imp 1290 89
* 1 1287
+ 1292 51
= 142 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
imp 1291 1298
imp 1299 89
* 313 542
s 1301
= 184 1302
imp 1303 89
all 1304
imp 1305 89
* 1 1302
+ 1307 17
= 549 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1306 1313
imp 1314 89
* 313 720
s 1316
= 7 1317
imp 1318 89
all 1319
imp 1320 89
v n9
* 1 1317
+ 1323 5
= 1322 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
imp 1321 1329
imp 1330 89
+ 437 1
s 313
* 1333 542
s 1334
= 1332 1335
imp 1336 89
all 1337
imp 1338 89
* 1 1335
+ 1340 69
= 549 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1339 1346
imp 1347 89
imp 1331 1348
imp 1315 1349
imp 1031 1350
all 1351
all 1352
all 1353
= 25 142
imp 1355 89
all 1356
imp 1357 89
* 183 1322
s 1359
= 7 1360
imp 1361 89
all 1362
imp 1363 89
v n10
* 1 1360
+ 1366 5
= 1365 1367
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 1364 1372
imp 1373 89
imp 1158 769
imp 298 1375
all 1376
imp 1374 1377
imp 1091 1378
all 1379
all 1380
imp 1381 1230
imp 1230 1381
imp 1383 89
imp 1382 1384
imp 1385 89
imp 1278 1386
imp 1358 1387
all 1388
all 1389
imp 1354 1390
imp 1300 1391
imp 1283 1392
imp 1265 1393
all 1394
all 1395
all 1396
all 1397
all 1398
all 1399
* 183 720
s 1401
= 7 1402
imp 1403 89
all 1404
imp 1405 89
* 1 1402
+ 1407 5
= 1322 1408
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 1406 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1000 1418
all 1419
imp 558 89
all 1421
imp 1422 89
imp 393 1423
all 1424
* 51 142
s 1426
= 1285 1427
imp 1428 89
all 1429
imp 1430 89
* 1 1427
+ 1432 51
= 394 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 1431 1438
imp 1439 89
= 695 542
imp 1441 89
all 1442
imp 1443 89
* 313 549
s 1445
= 184 1446
imp 1447 89
all 1448
imp 1449 89
* 1 1446
+ 1451 17
= 720 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 1450 1457
imp 1458 89
* 313 1322
s 1460
= 7 1461
imp 1462 89
all 1463
imp 1464 89
* 1 1461
+ 1466 5
= 1365 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1465 1472
imp 1473 89
* 1333 549
s 1475
= 1332 1476
imp 1477 89
all 1478
imp 1479 89
* 1 1476
+ 1481 69
= 720 1482
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 1480 1487
imp 1488 89
imp 1474 1489
imp 1459 1490
imp 1444 1491
all 1492
all 1493
all 1494
imp 398 769
imp 298 1496
all 1497
imp 1415 1498
imp 541 1499
all 1500
all 1501
imp 1502 1214
imp 1214 1502
imp 1504 89
imp 1503 1505
imp 1506 89
imp 654 1507
imp 1495 1508
imp 1440 1509
imp 1425 1510
imp 1420 1511
all 1512
all 1513
all 1514
all 1515
all 1516
all 1517
all 1518
imp 1249 89
imp 1519 1520
imp 1521 89
hyp
mp 746 1523 1523
mp 1519 1523 1523
mp 1249 1525 1523
intro 1526
mp 1522 1524 1527
intro 1528
intro 1529
= 128 127
imp 1531 89
all 1532
imp 1533 89
= 143 142
imp 1535 89
all 1536
imp 1537 89
* 591 394
s 1539
= 7 1540
imp 1541 89
all 1542
imp 1543 89
* 1 1540
+ 1545 5
= 542 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1544 1551
imp 1552 89
imp 713 1378
all 1554
all 1555
imp 1556 1230
imp 1230 1556
imp 1558 89
imp 1557 1559
imp 1560 89
imp 1553 1561
imp 1538 1562
= 25 394
imp 1564 89
all 1565
imp 1566 89
* 183 1365
s 1568
= 7 1569
imp 1570 89
all 1571
imp 1572 89
v n11
* 1 1569
+ 1575 5
= 1574 1576
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 1573 1581
imp 1582 89
= 59 549
imp 1584 89
all 1585
imp 1586 89
imp 1587 769
imp 298 1588
all 1589
imp 1583 1590
imp 1091 1591
all 1592
all 1593
imp 1594 1498
imp 1498 1594
imp 1596 89
imp 1595 1597
imp 1598 89
imp 558 1599
imp 1567 1600
all 1601
imp 1374 89
all 1603
imp 1604 89
imp 1041 1605
all 1606
= 8 394
imp 1608 89
all 1609
imp 1610 89
imp 1611 1263
all 1612
* 51 394
s 1614
= 1285 1615
imp 1616 89
all 1617
imp 1618 89
* 1 1615
+ 1620 51
= 542 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1619 1626
imp 1627 89
= 695 549
imp 1629 89
all 1630
imp 1631 89
= 184 1317
imp 1633 89
all 1634
imp 1635 89
+ 1323 17
= 1322 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 1636 1642
imp 1643 89
* 313 1365
s 1645
= 7 1646
imp 1647 89
all 1648
imp 1649 89
* 1 1646
+ 1651 5
= 1574 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 1650 1657
imp 1658 89
* 1333 720
s 1660
= 1332 1661
imp 1662 89
all 1663
imp 1664 89
* 1 1661
+ 1666 69
= 1322 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1665 1672
imp 1673 89
imp 1659 1674
imp 1644 1675
imp 1632 1676
all 1677
all 1678
all 1679
= 25 542
imp 1681 89
all 1682
imp 1683 89
* 183 1574
s 1685
= 7 1686
imp 1687 89
all 1688
imp 1689 89
v n12
* 1 1686
+ 1692 5
= 1691 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1690 1698
imp 1699 89
imp 1700 1377
imp 1091 1701
all 1702
all 1703
imp 1704 1230
imp 1230 1704
imp 1706 89
imp 1705 1707
imp 1708 89
imp 729 1709
imp 1684 1710
all 1711
all 1712
imp 1680 1713
imp 1628 1714
imp 1613 1715
imp 1607 1716
imp 1583 89
all 1718
imp 1719 89
imp 453 1720
all 1721
imp 294 1418
all 1723
* 51 542
s 1725
= 1285 1726
imp 1727 89
all 1728
imp 1729 89
* 1 1726
+ 1731 51
= 549 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1730 1737
imp 1738 89
= 184 1461
imp 1740 89
all 1741
imp 1742 89
+ 1466 17
= 1365 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1743 1749
imp 1750 89
* 313 1574
s 1752
= 7 1753
imp 1754 89
all 1755
imp 1756 89
* 1 1753
+ 1758 5
= 1691 1759
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
imp 1757 1764
imp 1765 89
* 1333 1322
s 1767
= 1332 1768
imp 1769 89
all 1770
imp 1771 89
* 1 1768
+ 1773 69
= 1365 1774
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
imp 1772 1779
imp 1780 89
imp 1766 1781
imp 1751 1782
imp 1031 1783
all 1784
all 1785
all 1786
* 183 1691
s 1788
= 7 1789
imp 1790 89
all 1791
imp 1792 89
v n13
* 1 1789
+ 1795 5
= 1794 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1793 1801
imp 1802 89
imp 1803 1377
imp 1091 1804
all 1805
all 1806
imp 1807 1230
imp 1230 1807
imp 1809 89
imp 1808 1810
imp 1811 89
imp 1415 1812
imp 1358 1813
all 1814
all 1815
imp 1787 1816
imp 1739 1817
imp 1724 1818
imp 1722 1819
all 1820
imp 1700 89
all 1822
imp 1823 89
imp 453 1824
all 1825
= 1365 1271
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1269 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 294 1836
all 1837
= 720 1293
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1291 1843
imp 1844 89
= 1574 1308
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
imp 1306 1850
imp 1851 89
* 313 1691
s 1853
= 7 1854
imp 1855 89
all 1856
imp 1857 89
* 1 1854
+ 1859 5
= 1794 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 1858 1865
imp 1866 89
= 1574 1341
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1339 1872
imp 1873 89
imp 1867 1874
imp 1852 1875
imp 1031 1876
all 1877
all 1878
all 1879
* 183 1794
s 1881
= 7 1882
imp 1883 89
all 1884
imp 1885 89
v n14
* 1 1882
+ 1888 5
= 1887 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1886 1894
imp 1895 89
imp 1896 1377
imp 1091 1897
all 1898
all 1899
imp 1900 1230
imp 1230 1900
imp 1902 89
imp 1901 1903
imp 1904 89
imp 1833 1905
imp 1358 1906
all 1907
all 1908
imp 1880 1909
imp 1845 1910
imp 1838 1911
imp 1826 1912
all 1913
all 1914
imp 1803 89
all 1916
imp 1917 89
imp 453 1918
all 1919
* 313 1794
s 1921
= 7 1922
imp 1923 89
all 1924
imp 1925 89
* 1 1922
+ 1927 5
= 1887 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1926 1933
imp 1934 89
imp 1935 1348
imp 1315 1936
imp 1031 1937
all 1938
all 1939
all 1940
* 183 1887
s 1942
= 7 1943
imp 1944 89
all 1945
imp 1946 89
v n15
* 1 1943
+ 1949 5
= 1948 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1947 1955
imp 1956 89
imp 1957 1377
imp 1091 1958
all 1959
all 1960
imp 1961 1230
imp 1230 1961
imp 1963 89
imp 1962 1964
imp 1965 89
imp 1278 1966
imp 1358 1967
all 1968
all 1969
imp 1941 1970
imp 1300 1971
imp 1283 1972
imp 1920 1973
all 1974
all 1975
all 1976
= 1887 722
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 719 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 453 1987
all 1988
= 1948 1324
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1321 1994
imp 1995 89
imp 1996 1348
imp 1315 1997
imp 1031 1998
all 1999
all 2000
all 2001
v n16
= 2003 1367
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 1364 2008
imp 2009 89
imp 2010 1377
imp 1091 2011
all 2012
all 2013
imp 2014 1230
imp 1230 2014
imp 2016 89
imp 2015 2017
imp 2018 89
imp 1278 2019
imp 1358 2020
all 2021
all 2022
imp 2002 2023
imp 1300 2024
imp 1283 2025
imp 1989 2026
all 2027
all 2028
all 2029
all 2030
spec 1399 542 1523
spec 2031 394 2032
spec 1977 142 2033
spec 1915 127 2034
spec 1821 17 2035
spec 1717 5 2036
mp 1420 2037 1523
mp 1425 2038 1523
mp 1440 2039 1523
mp 1495 2040 1523
spec 1602 17 2041
spec 1563 1 2042
spec 107 17 1523
mp 1534 2043 2044
mp 654 2045 1523
intro 2046
intro 2047
intro 2048
intro 2049
intro 2050
gen 2051
gen 2052
gen 2053
gen 2054
gen 2055
gen 2056
gen 2057
mp 1519 1530 2058
intro 2059
s 183
* 2061 394
s 2062
= 7 2063
imp 2064 89
all 2065
imp 2066 89
* 1 2063
+ 2068 5
= 542 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2067 2074
imp 2075 89
= 184 591
imp 2077 89
all 2078
imp 2079 89
imp 2080 1378
all 2081
all 2082
imp 2083 1230
imp 1230 2083
imp 2085 89
imp 2084 2086
imp 2087 89
imp 2076 2088
imp 1091 2089
all 2090
imp 1389 2091
all 2092
= 2 127
imp 2094 89
all 2095
imp 2096 89
= 7 1427
imp 2098 89
all 2099
imp 2100 89
+ 1432 5
= 394 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2101 2107
imp 2108 89
= 184 0
imp 2110 89
all 2111
imp 2112 89
imp 2113 1499
all 2114
all 2115
imp 2116 1214
imp 1214 2116
imp 2118 89
imp 2117 2119
imp 2120 89
imp 2109 2121
imp 2097 2122
all 2123
ind 1389
= 1 5
= 184 1615
imp 2127 89
all 2128
imp 2129 89
+ 1620 17
= 542 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2130 2136
imp 2137 89
= 7 1615
imp 2139 89
all 2140
imp 2141 89
+ 1620 5
= 542 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2142 2148
imp 2149 89
imp 2150 119
imp 2138 2151
= 184 1726
imp 2153 89
all 2154
imp 2155 89
+ 1731 17
= 549 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2156 2162
imp 2163 89
= 7 1726
imp 2165 89
all 2166
imp 2167 89
+ 1731 5
= 549 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2168 2174
imp 2175 89
imp 2176 119
imp 2164 2177
all 2178
= 7 1446
imp 2180 89
all 2181
imp 2182 89
+ 1451 5
= 720 2184
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
imp 2183 2189
imp 2190 89
imp 2191 119
imp 1459 2192
all 2193
all 2194
= 1322 492
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 490 2200
imp 2201 89
= 1322 647
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 646 2207
imp 2208 89
imp 2209 119
imp 2202 2210
all 2211
all 2212
all 2213
spec 660 142 1523
spec 2214 127 2215
spec 2195 0 2216
spec 2179 1 2217
spec 2152 51 2218
mp 2109 2219 1523
mp 1440 2220 1523
refl 1
law 2222
subst 2126 1 51 2221 2223
imp 768 1212
all 2225
imp 2226 775
imp 775 2226
imp 2228 89
imp 2227 2229
spec 780 5 1523
mp 2228 1523 1523
intro 2232
intro 2233
mp 2230 2231 2234
intro 2235
dne 2236
intro 1523
mp 775 2237 2238
subst 1230 51 1 2224 2239
intro 2240
mp 2117 1523 2241
= 184 17
imp 2243 89
all 2244
imp 2245 89
spec 196 5 1523
= 2 17
imp 2248 89
all 2249
imp 2250 89
= 695 0
imp 2252 89
all 2253
imp 2254 89
= 695 5
imp 2256 89
all 2257
imp 2258 89
imp 112 2259
imp 2255 2260
= 592 17
imp 2262 89
all 2263
imp 2264 89
= 592 5
imp 2266 89
all 2267
imp 2268 89
imp 123 2269
imp 2265 2270
all 2271
spec 140 6 1523
spec 2272 0 2273
spec 2261 5 2274
mp 2113 2275 1523
spec 112 5 1523
mp 2251 2276 2277
mp 2246 2247 2278
intro 2279
dne 2280
intro 2281
intro 2282
gen 2283
gen 2284
intro 2285
mp 2118 2242 2286
intro 2287
intro 2288
intro 2289
gen 2290
mp 2124 2125 2291
= 7 1302
imp 2293 89
all 2294
imp 2295 89
+ 1307 5
= 549 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2296 2302
imp 2303 89
imp 2304 89
all 2305
spec 1612 5 1523
= 25 183
imp 2308 89
all 2309
imp 2310 89
= 128 313
imp 2312 89
all 2313
imp 2314 89
imp 2259 136
imp 2315 2316
= 143 17
imp 2318 89
all 2319
imp 2320 89
imp 123 665
imp 2321 2322
all 2323
spec 140 5 1523
spec 2324 6 2325
spec 2317 127 2326
spec 117 5 1523
mp 2311 2327 2328
mp 1091 2329 1523
mp 1358 2307 2330
= 184 593
imp 2332 89
all 2333
imp 2334 89
imp 2335 1591
all 2336
all 2337
imp 446 1496
all 2339
imp 2338 2340
imp 2340 2338
imp 2342 89
imp 2341 2343
imp 2344 89
* 591 1322
s 2346
= 7 2347
imp 2348 89
all 2349
imp 2350 89
* 1 2347
+ 2352 5
= 1365 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 2351 2358
imp 2359 89
imp 2360 89
all 2361
= 7 542
imp 2363 89
all 2364
imp 2365 89
imp 2366 1720
spec 2367 17 1523
mp 1031 2368 1523
s 542
= 184 2370
imp 2371 89
all 2372
imp 2373 89
= 59 720
imp 2375 89
all 2376
imp 2377 89
imp 2378 769
imp 298 2379
all 2380
imp 1700 2381
imp 2374 2382
all 2383
all 2384
imp 527 1375
all 2386
imp 2385 2387
imp 2387 2385
imp 2389 89
imp 2388 2390
imp 2391 89
s 591
* 2393 549
s 2394
= 1332 2395
imp 2396 89
all 2397
imp 2398 89
* 1 2395
+ 2400 69
= 720 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2399 2406
imp 2407 89
= 695 2395
imp 2409 89
all 2410
imp 2411 89
+ 2400 127
= 720 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2412 2418
imp 2419 89
s 593
* 2421 720
s 2422
= 592 2423
imp 2424 89
all 2425
imp 2426 89
* 1 2423
+ 2428 142
= 1322 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2427 2434
imp 2435 89
= 7 2423
imp 2437 89
all 2438
imp 2439 89
+ 2428 5
= 1322 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2440 2446
imp 2447 89
= 127 1
imp 2448 2449
imp 2436 2450
s 2370
* 2452 1322
s 2453
= 184 2454
imp 2455 89
all 2456
imp 2457 89
* 1 2454
+ 2459 17
= 1365 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2458 2465
imp 2466 89
= 7 2454
imp 2468 89
all 2469
imp 2470 89
+ 2459 5
= 1365 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2471 2477
imp 2478 89
imp 2479 119
imp 2467 2480
all 2481
= 184 1646
imp 2483 89
all 2484
imp 2485 89
+ 1651 17
= 1574 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2486 2492
imp 2493 89
imp 1659 119
imp 2494 2495
all 2496
all 2497
= 1691 492
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 490 2503
imp 2504 89
= 1691 647
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 646 2510
imp 2511 89
imp 2512 119
imp 2505 2513
all 2514
all 2515
all 2516
spec 660 549 1523
spec 2517 542 2518
spec 2498 313 2519
spec 2482 17 2520
spec 2451 59 2521
mp 2420 2522 1523
* 591 549
s 2524
= 184 2525
imp 2526 89
all 2527
imp 2528 89
* 1 2525
+ 2530 17
= 720 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2529 2536
imp 2537 89
= 592 542
imp 2539 89
all 2540
imp 2541 89
+ 593 1
= 2543 549
imp 2544 89
all 2545
imp 2546 89
* 593 720
s 2548
= 695 2549
imp 2550 89
all 2551
imp 2552 89
* 1 2549
+ 2554 127
= 1322 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2553 2560
imp 2561 89
* 593 1365
s 2563
= 7 2564
imp 2565 89
all 2566
imp 2567 89
* 1 2564
+ 2569 5
= 1574 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2568 2575
imp 2576 89
s 163
+ 2578 1
= 2579 2423
imp 2580 89
all 2581
imp 2582 89
+ 2428 163
= 1322 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2583 2589
imp 2590 89
imp 2577 2591
imp 2562 2592
imp 2547 2593
+ 2370 1
= 2595 720
imp 2596 89
all 2597
imp 2598 89
* 2370 1322
s 2600
= 184 2601
imp 2602 89
all 2603
imp 2604 89
* 1 2601
+ 2606 17
= 1365 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 2605 2612
imp 2613 89
* 2370 1574
s 2615
= 7 2616
imp 2617 89
all 2618
imp 2619 89
* 1 2616
+ 2621 5
= 1691 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2620 2627
imp 2628 89
= 1332 2454
imp 2630 89
all 2631
imp 2632 89
+ 2459 69
= 1365 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2633 2639
imp 2640 89
imp 2629 2641
imp 2614 2642
imp 2599 2643
all 2644
= 695 1322
imp 2646 89
all 2647
imp 2648 89
* 1333 1365
s 2650
= 1332 2651
imp 2652 89
all 2653
imp 2654 89
* 1 2651
+ 2656 69
= 1574 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2655 2662
imp 2663 89
imp 1867 2664
imp 2494 2665
imp 2649 2666
all 2667
all 2668
spec 2669 127 1523
spec 2645 5 2670
spec 2594 1 2671
mp 2542 2672 1523
mp 2538 2673 1523
mp 2360 2674 1523
mp 2408 2523 2675
refl 17
law 2677
subst 812 17 59 2676 2678
imp 446 1375
all 2680
imp 398 772
all 2682
* 394 127
= 59 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 772
all 2689
imp 1195 2690
imp 2683 2691
all 2692
spec 1259 5 1523
spec 2693 1 2694
spec 1257 142 2695
imp 713 2382
all 2697
all 2698
imp 2699 2681
imp 2681 2699
imp 2701 89
imp 2700 2702
= 143 542
imp 2704 89
all 2705
imp 2706 89
+ 394 1
= 2708 549
imp 2709 89
all 2710
imp 2711 89
= 7 2549
imp 2713 89
all 2714
imp 2715 89
+ 2554 5
= 1322 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2716 2722
imp 2723 89
= 184 549
imp 2725 89
all 2726
imp 2727 89
= 59 1322
imp 2729 89
all 2730
imp 2731 89
imp 2732 769
imp 298 2733
all 2734
imp 1803 2735
imp 2728 2736
all 2737
all 2738
imp 2739 1590
imp 1590 2739
imp 2741 89
imp 2740 2742
imp 2743 89
imp 2724 2744
imp 2712 2745
spec 2746 5 1523
= 143 591
imp 2748 89
all 2749
imp 2750 89
= 2708 593
imp 2752 89
all 2753
imp 2754 89
= 2543 5
imp 2756 89
all 2757
imp 2758 89
= 2708 5
imp 2760 89
all 2761
imp 2762 89
imp 2759 2763
imp 2755 2764
+ 542 1
= 2766 17
imp 2767 89
all 2768
imp 2769 89
= 2766 5
imp 2771 89
all 2772
imp 2773 89
imp 123 2774
imp 2770 2775
all 2776
spec 140 127 1523
spec 2777 313 2778
spec 2765 394 2779
spec 117 127 1523
mp 2751 2780 2781
mp 2542 2782 1523
mp 2707 2747 2783
mp 2538 2784 1523
mp 2700 1523 1523
intro 2786
intro 2787
mp 2703 2785 2788
intro 2789
dne 2790
s 549
= 695 2792
imp 2793 89
all 2794
imp 2795 89
imp 1867 2735
imp 2796 2797
s 720
= 184 2799
imp 2800 89
all 2801
imp 2802 89
= 59 1365
imp 2804 89
all 2805
imp 2806 89
imp 2807 769
imp 298 2808
all 2809
imp 1896 2810
imp 2803 2811
all 2812
spec 2813 5 1523
spec 2798 1 2814
= 2766 2370
imp 2816 89
all 2817
imp 2818 89
+ 549 1
= 2820 5
imp 2821 89
all 2822
imp 2823 89
imp 2824 2259
imp 1632 2825
spec 2272 394 2273
spec 2826 593 2827
mp 713 2828 1523
spec 117 394 1523
mp 2819 2829 2830
mp 2374 2815 2831
mp 1700 2832 1523
intro 2833
intro 2834
gen 2835
gen 2836
mp 2699 2791 2837
mp 2681 2696 2838
= 592 591
imp 2840 89
all 2841
imp 2842 89
= 2543 593
imp 2844 89
all 2845
imp 2846 89
imp 2577 1590
imp 2847 2848
spec 2384 127 1523
spec 2849 1 2850
spec 107 313 1523
mp 2843 2851 2852
mp 2360 2853 1523
mp 1377 2839 2854
subst 1590 59 17 2679 2855
intro 2856
mp 2388 1523 2857
= 5 394
imp 2859 89
imp 1632 2797
= 184 720
imp 2862 89
all 2863
imp 2864 89
imp 2865 2811
all 2866
imp 398 2379
all 2868
all 2867
imp 2870 2869
imp 2869 2870
imp 2872 89
imp 2871 2873
= 592 2601
imp 2875 89
all 2876
imp 2877 89
+ 2606 142
= 1365 2879
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 2878 2884
imp 2885 89
= 2766 720
imp 2887 89
all 2888
imp 2889 89
= 2820 1322
imp 2891 89
all 2892
imp 2893 89
* 2792 1365
s 2895
= 7 2896
imp 2897 89
all 2898
imp 2899 89
* 1 2896
+ 2901 5
= 1574 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2900 2907
imp 2908 89
= 184 1322
imp 2910 89
all 2911
imp 2912 89
= 59 1574
imp 2914 89
all 2915
imp 2916 89
imp 2917 769
imp 298 2918
all 2919
imp 1957 2920
imp 2913 2921
all 2922
all 2923
imp 2924 2735
imp 2735 2924
imp 2926 89
imp 2925 2927
imp 2928 89
imp 2909 2929
imp 2894 2930
spec 2931 127 1523
= 2820 2792
imp 2933 89
all 2934
imp 2935 89
+ 2792 1
= 2937 5
imp 2938 89
all 2939
imp 2940 89
imp 2941 2824
imp 2936 2942
+ 720 1
= 2944 17
imp 2945 89
all 2946
imp 2947 89
= 2944 5
imp 2949 89
all 2950
imp 2951 89
imp 123 2952
imp 2948 2953
all 2954
spec 140 394 1523
spec 2955 593 2956
spec 2943 549 2957
mp 2819 2958 2830
mp 2599 2959 1523
mp 2890 2932 2960
mp 2886 2961 1523
mp 2872 1523 1523
intro 2963
intro 2964
mp 2874 2962 2965
intro 2966
dne 2967
* 394 142
= 59 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 2379
all 2974
= 938 1032
imp 2976 89
all 2977
imp 2978 89
= 905 2969
imp 2980 89
all 2981
imp 2982 89
* 542 394
= 59 2984
imp 2985 89
all 2986
imp 2987 89
imp 2988 772
all 2989
imp 1158 772
all 2991
imp 2990 2992
imp 2983 2993
* 542 1
= 2995 17
imp 2996 89
all 2997
imp 2998 89
imp 1587 772
all 3000
imp 1195 3001
imp 2999 3002
all 3003
spec 1245 127 1523
spec 3004 378 3005
spec 2994 542 3006
= 378 378
spec 2977 17 1523
refl 378
law 3010
mp 3008 3009 3011
intro 3012
mp 2979 3007 3013
s 1032
+ 3015 1
= 3016 2454
imp 3017 89
all 3018
imp 3019 89
+ 2459 1032
= 1365 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3020 3026
imp 3027 89
= 2543 2454
imp 3029 89
all 3030
imp 3031 89
+ 2459 394
= 1365 3033
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 3032 3038
imp 3039 89
s 2792
* 3041 1365
s 3042
= 2595 3043
imp 3044 89
all 3045
imp 3046 89
* 1 3043
+ 3048 542
= 1574 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 3047 3054
imp 3055 89
= 7 3043
imp 3057 89
all 3058
imp 3059 89
+ 3048 5
= 1574 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3060 3066
imp 3067 89
= 394 1
imp 3068 3069
imp 3056 3070
s 2799
* 3072 1574
s 3073
= 184 3074
imp 3075 89
all 3076
imp 3077 89
* 1 3074
+ 3079 17
= 1691 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
imp 3078 3085
imp 3086 89
= 7 3074
imp 3088 89
all 3089
imp 3090 89
+ 3079 5
= 1691 3092
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 3091 3097
imp 3098 89
imp 3099 119
imp 3087 3100
all 3101
= 184 1854
imp 3103 89
all 3104
imp 3105 89
+ 1859 17
= 1794 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 3106 3112
imp 3113 89
imp 1867 119
imp 3114 3115
all 3116
all 3117
= 1887 492
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 490 3123
imp 3124 89
= 1887 647
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 646 3130
imp 3131 89
imp 3132 119
imp 3125 3133
all 3134
all 3135
all 3136
spec 660 1322 1523
spec 3137 720 3138
spec 3118 593 3139
spec 3102 142 3140
spec 3071 378 3141
mp 3040 3142 1523
= 695 2616
imp 3144 89
all 3145
imp 3146 89
+ 2621 127
= 1691 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3147 3153
imp 3154 89
= 2937 1322
imp 3156 89
all 3157
imp 3158 89
= 2543 2896
imp 3160 89
all 3161
imp 3162 89
+ 2901 394
= 1574 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3163 3169
imp 3170 89
* 2792 1691
s 3172
= 7 3173
imp 3174 89
all 3175
imp 3176 89
* 1 3173
+ 3178 5
= 1794 3179
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 3177 3184
imp 3185 89
s 903
+ 3187 1
= 3188 3043
imp 3189 89
all 3190
imp 3191 89
+ 3048 903
= 1574 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
imp 3192 3198
imp 3199 89
imp 3186 3200
imp 3171 3201
imp 3159 3202
+ 2799 1
= 3204 1365
imp 3205 89
all 3206
imp 3207 89
* 2799 1574
s 3209
= 184 3210
imp 3211 89
all 3212
imp 3213 89
* 1 3210
+ 3215 17
= 1691 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
imp 3214 3221
imp 3222 89
* 2799 1794
s 3224
= 7 3225
imp 3226 89
all 3227
imp 3228 89
* 1 3225
+ 3230 5
= 1887 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3229 3236
imp 3237 89
= 1332 3074
imp 3239 89
all 3240
imp 3241 89
+ 3079 69
= 1691 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3242 3248
imp 3249 89
imp 3238 3250
imp 3223 3251
imp 3208 3252
all 3253
= 695 1574
imp 3255 89
all 3256
imp 3257 89
* 313 1887
s 3259
= 7 3260
imp 3261 89
all 3262
imp 3263 89
* 1 3260
+ 3265 5
= 1948 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3264 3271
imp 3272 89
* 1333 1691
s 3274
= 1332 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 69
= 1794 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
imp 3273 3288
imp 3114 3289
imp 3258 3290
all 3291
all 3292
spec 3293 394 1523
spec 3254 127 3294
spec 3203 17 3295
mp 2599 3296 1523
mp 2886 3297 1523
mp 3155 3298 1523
mp 3028 3143 3299
subst 2735 142 378 3300 1523
mp 2975 3014 3301
mp 2869 2968 3302
spec 2867 5 3303
spec 2861 1 3304
imp 1049 2259
imp 136 3306
spec 225 5 1523
spec 3307 394 3308
= 695 6
imp 3310 89
all 3311
imp 3312 89
imp 3313 136
spec 282 5 1523
spec 3314 394 3315
mp 2374 3316 1523
mp 1684 3309 3317
mp 2860 3318 1523
mp 713 3305 3319
mp 1700 3320 1523
mp 2381 1523 3321
intro 3322
= 592 3173
imp 3324 89
all 3325
imp 3326 89
+ 3178 142
= 1794 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3327 3333
imp 3334 89
imp 3186 2449
imp 3335 3336
= 184 3225
imp 3338 89
all 3339
imp 3340 89
+ 3230 17
= 1887 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 3238 119
imp 3349 3350
all 3351
= 184 3260
imp 3353 89
all 3354
imp 3355 89
+ 3265 17
= 1948 3357
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 3356 3362
imp 3363 89
imp 3273 119
imp 3364 3365
all 3366
all 3367
= 2003 492
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 490 3373
imp 3374 89
= 2003 647
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 646 3380
imp 3381 89
imp 3382 119
imp 3375 3383
all 3384
all 3385
all 3386
spec 660 1574 1523
spec 3387 1365 3388
spec 3368 394 3389
spec 3352 17 3390
spec 3337 1 3391
mp 3155 3392 1523
* 6 1691
s 3394
= 184 3395
imp 3396 89
all 3397
imp 3398 89
* 1 3395
+ 3400 17
= 1794 3401
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 3399 3406
imp 3407 89
subst 3408 5 394 1523 1523
mp 2629 3393 3409
= 268 1032
imp 3411 89
all 3412
imp 3413 89
= 938 2969
imp 3415 89
all 3416
imp 3417 89
imp 2990 2683
imp 3418 3419
= 905 17
imp 3421 89
all 3422
imp 3423 89
imp 1195 2992
imp 3424 3425
all 3426
spec 1245 17 1523
spec 3427 378 3428
spec 3420 542 3429
= 1178 378
spec 3412 127 1523
= 1 1032
* 1 142
= 938 3434
spec 66 127 1523
spec 3435 17 3436
subst 3433 378 1178 3437 3011
mp 3431 3432 3438
intro 3439
mp 3414 3430 3440
mp 2975 3441 3301
subst 2735 17 1 3410 3442
mp 2381 1523 3443
intro 3444
mp 2860 3323 3445
intro 3446
dne 3447
intro 3448
intro 3449
gen 3450
gen 3451
intro 3452
mp 2389 2858 3453
intro 3454
mp 2392 1523 3455
intro 3456
gen 3457
mp 2362 2369 3458
intro 3459
dne 3460
mp 2345 1523 3461
intro 3462
gen 3463
mp 2306 2331 3464
intro 3465
dne 3466
intro 3467
intro 3468
gen 3469
intro 3470
gen 3471
mp 2093 2292 3472
intro 3473
intro 3474
intro 3475
intro 3476
gen 3477
gen 3478
gen 3479
gen 3480
gen 3481
gen 3482
mp 1400 2060 3483
intro 3484
imp 527 1212
spec 3486 1 1523
imp 1253 446
imp 446 1253
imp 3489 89
imp 3488 3490
imp 2973 527
imp 527 2973
imp 3493 89
imp 3492 3494
imp 3495 89
imp 1377 3496
* 542 17
= 59 3498
imp 3499 89
all 3500
imp 3501 89
imp 3502 298
imp 298 3502
imp 3504 89
imp 3503 3505
imp 3506 89
imp 1590 3507
all 3508
spec 1238 127 1523
spec 3509 17 3510
spec 3497 1 3511
= 70 127
imp 3513 89
all 3514
imp 3515 89
imp 1241 1195
imp 3516 3517
spec 1245 1 1523
spec 1244 5 3519
spec 3518 127 3520
mp 298 3521 1523
imp 398 1212
all 3523
imp 2992 1377
spec 1248 127 1523
spec 3525 5 3526
mp 3524 3527 1523
mp 2340 3522 3528
mp 1498 3512 3529
mp 3488 1523 1523
intro 3531
intro 3532
mp 3491 3530 3533
intro 3534
dne 3535
mp 1253 3536 1523
mp 446 3487 3537
mp 298 3538 1523
intro 3539
intro 3540
gen 3541
intro 3542
intro 3543
gen 3544
gen 3545
gen 3546
mp 1260 3485 3547
intro 3548
mp 446 3487 1523
mp 298 3550 1523
intro 3551
intro 3552
gen 3553
intro 3554
gen 3555
gen 3556
mp 1249 3549 3557
intro 3558
= 70 394
imp 3560 89
all 3561
imp 3562 89
= 905 5
imp 3564 89
all 3565
imp 3566 89
imp 3567 750
imp 3563 3568
spec 1130 1 1523
spec 1129 127 3570
spec 3569 17 3571
mp 527 3572 1523
mp 963 3573 1523
mp 446 3487 3574
mp 298 3575 1523
intro 3576
intro 3577
gen 3578
intro 3579
intro 3580
gen 3581
gen 3582
gen 3583
mp 1246 3559 3584
intro 3585
imp 1182 298
imp 298 1182
imp 3588 89
imp 3587 3589
* 127 142
= 59 3591
imp 3592 89
all 3593
imp 3594 89
imp 3595 446
imp 446 3595
imp 3597 89
imp 3596 3598
imp 3599 89
imp 1498 3600
= 59 161
imp 3602 89
all 3603
imp 3604 89
imp 3605 527
imp 527 3605
imp 3607 89
imp 3606 3608
imp 3609 89
imp 1214 3610
all 3611
spec 1226 5 1523
spec 3612 17 3613
spec 3601 1 3614
mp 1230 3615 1523
mp 3587 1523 1523
intro 3617
intro 3618
mp 3590 3616 3619
intro 3620
dne 3621
* 5 17
* 1 127
= 268 3624
spec 66 17 1523
spec 3625 5 3626
subst 750 69 3623 3627 1523
mp 1182 3622 3628
intro 3629
mp 1231 1523 3630
= 1 378
refl 69
law 3633
subst 3632 69 3623 3627 3634
= 70 163
imp 3636 89
all 3637
imp 3638 89
imp 3516 3639
spec 279 1 1523
spec 278 5 3641
spec 3640 17 3642
mp 298 3643 1523
subst 750 3623 69 3635 3644
intro 3645
mp 1232 3631 3646
intro 3647
intro 3648
gen 3649
gen 3650
gen 3651
mp 1239 3586 3652
intro 3653
* 17 51
spec 53 17 1523
= 59 163
imp 3657 89
all 3658
imp 3659 89
imp 446 768
imp 298 3661
all 3662
imp 3663 89
imp 1199 3664
imp 3665 89
imp 3666 89
imp 97 3667
imp 3668 89
= 55 127
imp 3670 89
all 3671
imp 3672 89
imp 527 768
imp 446 3674
all 3675
imp 3676 89
imp 3673 3677
imp 3678 89
imp 3679 89
imp 1199 3680
imp 3681 89
* 142 51
= 59 3683
imp 3684 89
all 3685
imp 3686 89
imp 1253 3687
imp 3605 3688
imp 3682 3689
= 55 142
imp 3691 89
all 3692
imp 3693 89
imp 398 768
imp 527 3695
all 3696
imp 3697 89
imp 3694 3698
imp 3699 89
imp 3700 89
imp 3673 3701
imp 3702 89
= 59 3655
imp 3704 89
all 3705
imp 3706 89
imp 1177 3707
imp 1182 3708
imp 3703 3709
all 3710
imp 1158 527
imp 398 3712
all 3713
imp 3714 89
imp 1150 3715
imp 3716 89
imp 3717 89
imp 1154 3718
imp 3719 89
imp 1172 1182
imp 1177 3721
imp 3720 3722
all 3723
all 3724
spec 1189 1 1523
spec 1188 5 3726
spec 3725 51 3727
spec 3711 17 3728
spec 3690 1 3729
spec 1210 1 1523
spec 1209 5 3731
mp 1214 3732 1523
mp 3669 3730 3733
* 1 17
= 3735 70
spec 3658 17 1523
= 1 163
spec 3625 1 3626
refl 70
law 3740
subst 3738 70 3735 3739 3741
mp 3736 3737 3742
intro 3743
mp 3660 3734 3744
mp 1218 3745 1523
subst 750 3655 17 3656 3746
intro 3747
mp 1219 1523 3748
= 70 142
imp 3750 89
all 3751
imp 3752 89
= 70 936
imp 3754 89
all 3755
imp 3756 89
imp 3753 3757
spec 278 17 3641
spec 3758 5 3759
mp 446 3760 1523
intro 3761
mp 1220 3749 3762
intro 3763
intro 3764
gen 3765
gen 3766
gen 3767
mp 1227 3654 3768
intro 3769
spec 97 5 1523
mp 1199 1523 3771
spec 97 1 1523
mp 97 1523 3773
spec 1192 1 1523
spec 1191 51 3775
mp 769 3776 3551
intro 3777
intro 3778
gen 3779
mp 1202 3774 3780
intro 3781
mp 1205 3772 3782
intro 3783
intro 3784
gen 3785
gen 3786
mp 1211 3770 3787
intro 3788
spec 92 5 1523
subst 880 5 1 1523 3790
intro 3791
gen 3792
gen 3793
mp 1193 3789 3794
intro 3795
imp 831 89
* 127 542
= 59 3798
imp 3799 89
all 3800
imp 3801 89
* 127 394
= 59 3803
imp 3804 89
all 3805
imp 3806 89
* 142 549
= 59 3808
imp 3809 89
all 3810
imp 3811 89
* 142 542
= 59 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 298
imp 3812 3818
all 3819
imp 3820 89
imp 3807 3821
imp 3822 89
imp 3823 89
imp 3802 3824
imp 3825 89
imp 3826 89
all 3827
* 394 720
= 59 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 851
all 3834
imp 3835 89
imp 298 3836
imp 3837 89
imp 3838 89
imp 3812 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
* 5 127
* 5 142
spec 1125 3846 1523
spec 3844 3845 3847
= 70 3591
imp 3849 89
all 3850
imp 3851 89
= 268 3803
imp 3853 89
all 3854
imp 3855 89
= 268 3798
imp 3857 89
all 3858
imp 3859 89
mp 3823 1523 1523
intro 3861
intro 3862
mp 3825 1523 3863
intro 3864
dne 3865
mp 3820 1523 1523
intro 3867
intro 3868
mp 3822 3866 3869
intro 3870
dne 3871
spec 3819 17 3872
= 1168 1168
spec 3858 394 1523
refl 1168
law 3876
mp 3874 3875 3877
intro 3878
mp 3860 3873 3879
= 1173 1173
spec 3854 142 1523
refl 1173
law 3883
mp 3881 3882 3884
intro 3885
mp 3856 3880 3886
* 142 394
= 268 3888
imp 3889 89
all 3890
imp 3891 89
= 70 3888
imp 3893 89
all 3894
imp 3895 89
= 938 5
imp 3897 89
all 3898
imp 3899 89
imp 880 3900
imp 963 3901
imp 750 3567
imp 3424 3903
all 3904
spec 1130 17 1523
spec 3905 5 3906
spec 3902 3591 3907
= 268 3813
imp 3909 89
all 3910
imp 3911 89
= 268 3808
imp 3913 89
all 3914
imp 3915 89
* 394 549
= 59 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 446
imp 3833 3922
= 70 3813
imp 3924 89
all 3925
imp 3926 89
all 3923
imp 3928 89
imp 3927 3929
= 70 3808
imp 3931 89
all 3932
imp 3933 89
imp 3930 89
imp 3935 89
imp 3934 3936
mp 3935 1523 1523
intro 3938
intro 3939
mp 3937 1523 3940
intro 3941
dne 3942
mp 3928 1523 1523
intro 3944
intro 3945
mp 3930 3943 3946
intro 3947
dne 3948
spec 3923 17 3949
mp 3916 3950 1523
mp 3912 3951 1523
mp 272 3908 3952
* 394 542
= 59 3954
imp 3955 89
all 3956
imp 3957 89
* 394 17
* 3959 1
= 3960 903
imp 3961 89
all 3962
imp 3963 89
imp 750 3964
* 3498 1
* 542 5
= 3966 3967
imp 3968 89
all 3969
imp 3970 89
imp 750 3971
all 3972
spec 1139 127 1523
spec 3973 1 3974
spec 3965 142 3975
imp 1587 1158
imp 2378 3977
= 905 542
imp 3979 89
all 3980
imp 3981 89
all 3978
imp 3983 89
imp 3982 3984
= 905 549
imp 3986 89
all 3987
imp 3988 89
imp 3985 89
imp 3990 89
imp 3989 3991
mp 3990 1523 1523
intro 3993
intro 3994
mp 3992 1523 3995
intro 3996
dne 3997
mp 3983 1523 1523
intro 3999
intro 4000
mp 3985 3998 4001
intro 4002
dne 4003
spec 3978 1 4004
* 936 1
= 4006 3808
imp 4007 89
all 4008
imp 4009 89
imp 1085 89
= 142 0
imp 4012 89
imp 3964 750
imp 4013 4014
= 394 0
imp 4016 89
imp 3971 750
imp 4017 4018
all 4019
spec 1145 127 1523
spec 4020 1 4021
spec 4015 542 4022
mp 4011 4023 1523
= 1 936
refl 268
law 4026
subst 4025 268 5 1523 4027
mp 3934 1523 1523
intro 4029
intro 4030
mp 3937 1523 4031
intro 4032
dne 4033
subst 3833 5 268 4028 4034
mp 4010 4024 4035
mp 1587 4005 4036
= 4006 3813
imp 4038 89
all 4039
imp 4040 89
spec 4015 394 4022
mp 4011 4042 1523
mp 3927 1523 1523
intro 4044
intro 4045
mp 3930 3943 4046
intro 4047
dne 4048
subst 3921 5 268 4028 4049
mp 4041 4043 4050
mp 1158 4037 4051
mp 398 3976 4052
subst 3958 268 5 1523 4053
mp 3896 3953 4054
mp 3892 1523 4055
intro 4056
gen 4057
mp 879 3887 4058
intro 4059
dne 4060
mp 3852 1523 4061
intro 4062
gen 4063
mp 3828 3848 4064
intro 4065
dne 4066
mp 1182 1523 4067
intro 4068
= 1 1178
= 3624 0
refl 5
law 4072
subst 832 5 0 1523 4073
spec 49 17 1523
subst 4071 0 5 4074 4075
refl 3623
law 4077
subst 4070 3623 0 4076 4078
spec 102 1 1523
subst 750 0 3623 4079 4080
mp 1182 1523 4081
intro 4082
mp 3797 4069 4083
intro 4084
dne 4085
intro 4086
intro 4087
intro 4088
gen 4089
gen 4090
gen 4091
gen 4092
gen 4093
mp 1190 3796 4094
intro 4095
spec 270 1 1523
= 142 208
imp 4098 89
all 4099
spec 213 127 1523
mp 4011 4101 1523
= 163 17
* 163 208
= 4104 235
* 161 208
* 127 208
= 4106 4107
= 161 127
imp 4108 4109
* 2684 208
= 4111 236
= 2684 5
imp 4112 4113
all 4114
spec 244 163 1523
spec 4115 17 4116
spec 4110 1 4117
* 161 1
= 4119 268
* 161 394
= 4121 1
* 1032 5
* 2969 17
= 4124 1
* 1 394
= 905 4126
spec 66 142 1523
spec 4127 17 4128
subst 4125 161 1173 4129 1523
* 5 3591
= 1 4124
* 3591 5
* 3888 17
= 4134 1
* 127 3846
* 142 1168
= 4137 1
* 3845 142
* 1173 1
* 17 938
= 4140 4141
* 163 1
* 127 59
= 4143 4144
all 4145
spec 86 5 1523
spec 4146 127 4147
spec 4142 142 4148
* 163 142
= 4121 4126
spec 3435 5 3436
refl 4150
law 4153
subst 4151 163 3845 4152 4154
= 1 4121
* 142 70
= 4119 4157
* 903 1
* 394 59
= 4159 4160
all 4161
spec 86 127 1523
spec 4162 5 4163
spec 4158 142 4164
subst 4156 4150 4136 4165 4154
subst 4138 4150 4139 4155 4166
subst 4138 4139 4131 4149 4167
* 127 936
* 142 3959
= 4170 938
spec 4127 5 4128
refl 4169
law 4173
subst 4171 936 3846 4172 4174
* 3888 1
* 142 905
= 4176 4177
spec 4162 142 4163
spec 4178 5 4179
subst 4135 4169 4136 4175 4180
subst 4135 4136 4131 4168 4181
= 4124 3735
spec 4127 127 4128
refl 4123
law 4185
subst 4183 1032 3591 4184 4186
subst 4125 4133 4131 4182 4187
subst 4132 4123 4131 4188 4186
subst 4122 4139 4131 4149 4155
subst 4122 4131 4123 4189 4190
subst 4122 4123 1173 4130 4191
subst 4120 142 208 1523 4192
mp 4105 4118 4193
mp 4103 1523 4194
intro 4195
gen 4196
mp 4100 4102 4197
intro 4198
dne 4199
mp 747 4097 4200
intro 4201
mp 272 1523 4202
intro 4203
gen 4204
mp 1135 1523 4205
intro 4206
dne 4207
intro 4208
intro 4209
gen 4210
gen 4211
gen 4212
mp 1146 4096 4213
intro 4214
* 1032 1
= 4216 161
imp 4217 89
all 4218
imp 4219 89
spec 4218 1 1523
= 4123 1
* 127 70
* 142 163
= 4224 938
refl 4223
law 4226
subst 4225 70 5 1523 4227
* 1 1178
= 1 4224
= 4224 1
* 127 3735
* 142 3845
= 4233 1
* 1 378
* 5 1032
= 4236 59
refl 4235
law 4238
subst 4237 378 1178 3437 4239
* 3624 17
* 3846 1
* 5 938
= 4242 4243
spec 86 1 1523
spec 85 127 4245
spec 4244 17 4246
* 268 17
* 936 127
= 4249 3624
spec 3435 1 3436
refl 4248
law 4252
subst 4250 268 3624 4251 4253
= 1 4249
* 142 59
= 4006 4256
spec 4162 1 4163
spec 4257 17 4258
subst 4255 4248 4232 4259 4253
subst 4234 4248 4241 4254 4260
subst 4234 4241 4235 4247 4261
subst 4234 4235 4229 4240 4262
subst 4225 70 3735 3739 4227
subst 4231 4232 4229 4263 4264
subst 4230 4223 4229 4265 4227
* 1178 1
= 4133 1
* 17 3624
= 4136 1
* 3735 127
* 3845 1
* 5 268
= 4272 4273
spec 85 17 4245
spec 4274 127 4275
* 70 127
= 4150 3434
refl 4277
law 4279
subst 4278 70 3735 3739 4280
= 1 4150
all 4257
spec 86 17 1523
spec 4283 1 4284
spec 4145 127 4285
subst 4282 4277 4269 4286 4280
subst 4270 4277 4271 4281 4287
subst 4270 4271 4229 4276 4288
* 17 268
= 4169 268
refl 4290
law 4292
subst 4291 268 3624 4251 4293
* 3591 1
* 127 938
= 4295 4296
spec 4283 127 4284
spec 4297 1 4298
subst 4268 4290 4269 4294 4299
subst 4268 4269 4229 4289 4300
= 4123 64
refl 1132
law 4303
subst 4302 378 1178 3437 4304
subst 4222 4267 4229 4301 4305
subst 4222 4229 4223 4266 4306
subst 4222 4223 163 4228 4307
mp 1133 4221 4308
intro 4309
mp 4220 1523 4310
intro 4311
gen 4312
mp 749 1523 4313
intro 4314
dne 4315
intro 4316
gen 4317
gen 4318
gen 4319
mp 1140 4215 4320
intro 4321
= 938 17
imp 4323 89
all 4324
imp 4325 89
= 905 127
imp 4327 89
all 4328
imp 4329 89
= 4256 17
spec 4328 59 1523
* 394 69
= 4333 1
* 3959 5
= 4335 1
= 4335 64
refl 4006
law 4338
subst 4337 936 127 1523 4339
subst 4336 268 17 1523 4340
= 1 4335
* 394 70
= 3960 4343
* 3967 1
* 542 59
= 4345 4346
all 4347
spec 86 142 1523
spec 4348 5 4349
spec 4344 1 4350
subst 4342 4006 4256 4351 4339
subst 4334 4006 17 4341 4352
mp 4331 4332 4353
intro 4354
mp 4330 1523 4355
intro 4356
gen 4357
mp 271 1523 4358
intro 4359
dne 4360
mp 4326 1523 4361
intro 4362
gen 4363
mp 271 1523 4364
intro 4365
dne 4366
intro 4367
intro 4368
gen 4369
gen 4370
gen 4371
mp 1131 4322 4372
intro 4373
= 25 17
imp 4375 89
all 4376
imp 4377 89
imp 398 851
all 4379
imp 4380 89
imp 298 4381
imp 4382 89
imp 4383 89
imp 527 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 1534 4389
imp 1358 1120
all 4391
spec 1123 5 1523
spec 4392 5 4393
spec 4390 1 4394
spec 107 5 1523
mp 4378 4395 4396
gen 4397
gen 4398
mp 1126 4374 4399
intro 4400
= 25 313
imp 4402 89
all 4403
imp 4404 89
imp 4405 1120
all 4406
all 4407
imp 1123 4408
all 4409
= 25 0
imp 4411 89
all 4412
imp 4413 89
imp 4414 1120
all 4415
all 4416
ind 1123
imp 446 787
all 4419
imp 4420 89
imp 92 4421
imp 4422 89
imp 4423 89
imp 298 4424
imp 4425 89
spec 1118 1 1523
= 70 17
imp 4428 89
all 4429
imp 4430 89
imp 446 446
imp 298 4432
all 4433
imp 4434 89
imp 4431 4435
imp 4436 89
imp 4437 89
imp 750 4438
imp 4439 89
spec 785 5 1523
mp 4414 4441 1523
subst 832 5 0 4442 4073
spec 795 1 1523
subst 4440 0 5 4443 4444
mp 4426 4427 4445
intro 4446
intro 4447
gen 4448
gen 4449
mp 4417 4418 4450
imp 811 2126
= 814 17
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 453 4457
imp 4458 89
imp 523 4459
imp 4460 89
imp 4452 4461
imp 4462 89
imp 4463 89
all 4464
spec 849 1 1523
spec 848 5 4466
imp 1111 89
all 4468
imp 4469 89
imp 989 89
all 4471
imp 1567 1120
imp 1684 1120
all 4474
spec 4475 1 1523
spec 4473 17 4476
= 7 591
imp 4478 89
all 4479
imp 4480 89
spec 282 1 1523
spec 281 127 4482
= 128 591
imp 4484 89
all 4485
imp 4486 89
imp 665 201
imp 1091 4488
= 695 17
imp 4490 89
all 4491
imp 4492 89
imp 123 2259
imp 4493 4494
all 4495
spec 140 208 1523
spec 4496 17 4497
spec 4489 313 4498
mp 4460 1523 1523
intro 4500
intro 4501
mp 4462 1523 4502
intro 4503
dne 4504
= 0 17
imp 4506 89
= 0 1
imp 4508 89
imp 4509 259
imp 112 4510
spec 225 0 1523
spec 4511 17 4512
spec 112 17 1523
mp 2097 4513 4514
refl 0
law 4516
subst 206 0 17 1523 4517
mp 811 1523 4518
intro 4519
mp 4507 4515 4520
mp 523 4505 4521
mp 453 1523 1523
intro 4523
intro 4524
mp 4458 4522 4525
intro 4526
dne 4527
mp 453 4499 4528
mp 4487 4529 1523
mp 4481 4483 4530
mp 393 4477 4531
imp 1158 973
all 4533
imp 4534 89
imp 527 4535
imp 4536 89
imp 4537 89
imp 398 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
spec 4541 1 1523
= 17 127
imp 4012 4545
= 246 394
imp 4547 89
all 4548
imp 4549 89
+ 905 127
= 4551 142
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 1031 4556
imp 4557 89
imp 4550 4558
imp 4559 89
imp 4546 4560
imp 4561 89
imp 1158 298
imp 527 4563
all 4564
imp 4565 89
imp 398 4566
imp 4567 89
imp 4568 89
imp 446 4569
imp 4570 89
imp 4571 4540
imp 4562 4572
= 5 142
imp 4016 4574
= 246 542
imp 4576 89
all 4577
imp 4578 89
+ 2995 17
= 4580 394
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 713 4585
imp 4586 89
imp 4579 4587
imp 4588 89
imp 4575 4589
imp 4590 89
imp 1587 298
imp 446 4592
all 4593
imp 4594 89
imp 1158 4595
imp 4596 89
imp 4597 89
imp 298 4598
imp 4599 89
imp 1587 4563
all 4601
imp 4602 89
imp 398 4603
imp 4604 89
imp 4605 89
imp 1158 4606
imp 4607 89
imp 4600 4608
imp 4591 4609
all 4610
= 542 0
imp 4612 1086
= 246 549
imp 4614 89
all 4615
imp 4616 89
* 549 1
+ 4618 17
= 4619 127
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 2728 4624
imp 4625 89
imp 4617 4626
imp 4627 89
imp 4613 4628
imp 4629 89
imp 2378 298
imp 446 4631
all 4632
imp 4633 89
imp 1587 4634
imp 4635 89
imp 4636 89
imp 298 4637
imp 4638 89
imp 2378 860
all 4640
imp 4641 89
imp 446 4642
imp 4643 89
imp 4644 89
imp 1587 4645
imp 4646 89
imp 4639 4647
imp 4630 4648
all 4649
all 4650
spec 1116 127 1523
spec 4651 17 4652
spec 4611 5 4653
spec 4573 1 4654
mp 1103 4655 1523
mp 989 4656 1523
mp 1111 4544 4657
intro 4658
mp 4543 1523 4659
intro 4660
gen 4661
mp 4472 4532 4662
intro 4663
dne 4664
mp 4470 1523 4665
intro 4666
gen 4667
mp 4465 4467 4668
intro 4669
dne 4670
mp 1120 1523 4671
intro 4672
subst 4440 0 5 4074 4444
mp 4426 4427 4674
intro 4675
mp 1120 1523 4676
intro 4677
mp 3797 4673 4678
intro 4679
dne 4680
intro 4681
gen 4682
gen 4683
intro 4684
gen 4685
mp 4410 4451 4686
mp 1124 4401 4687
intro 4688
imp 398 4563
all 4690
imp 4691 89
imp 398 4692
imp 4693 89
imp 4694 89
imp 527 4695
imp 4696 89
imp 4697 4540
imp 1158 851
all 4699
imp 4700 89
imp 298 4701
imp 4702 89
imp 4703 89
imp 398 4704
imp 4705 89
imp 446 4563
all 4707
imp 4708 89
imp 398 4709
imp 4710 89
imp 4711 89
imp 298 4712
imp 4713 89
imp 4706 4714
all 4715
spec 871 17 1523
spec 4716 127 4717
spec 4698 1 4718
+ 142 905
= 914 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
+ 142 3967
+ 394 2995
= 4728 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4571 4697
imp 4736 4737
* 549 5
+ 394 4739
+ 127 4618
= 4740 4741
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 398 4592
all 4749
imp 4750 89
imp 1158 4751
imp 4752 89
imp 4753 89
imp 527 4754
imp 4755 89
imp 4756 4600
imp 4748 4757
all 4758
* 720 5
+ 142 4760
* 720 1
+ 127 4762
= 4761 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 527 4631
all 4771
imp 4772 89
imp 1587 4773
imp 4774 89
imp 4775 89
imp 446 4776
imp 4777 89
imp 4778 4639
imp 4770 4779
all 4780
all 4781
spec 994 127 1523
spec 4782 5 4783
spec 4759 17 4784
spec 4738 1 4785
imp 4012 812
+ 905 5
= 4788 142
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 1041 4793
imp 4794 89
imp 4550 4795
imp 4796 89
imp 4787 4797
imp 4798 89
+ 17 3967
= 4800 4729
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4799 4807
= 1 142
imp 831 4809
= 834 394
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 409 4815
imp 4816 89
imp 255 4817
imp 4818 89
imp 4810 4819
imp 4820 89
+ 542 268
= 891 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4821 4829
all 4830
spec 1083 17 1523
spec 4831 127 4832
spec 4808 5 4833
mp 1103 4834 1523
mp 4727 4786 4835
mp 989 4836 1523
mp 981 4719 4837
intro 4838
intro 4839
gen 4840
gen 4841
gen 4842
gen 4843
mp 1117 4689 4844
intro 4845
imp 811 206
+ 163 1
= 4848 142
imp 4849 89
imp 1000 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 523 4855
imp 4856 89
imp 4847 4857
imp 4858 89
imp 4859 89
all 4860
= 797 394
imp 4862 89
imp 453 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 255 4868
imp 4869 89
imp 1018 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
spec 1026 17 1523
spec 4875 5 4876
+ 394 938
= 937 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
spec 4883 1 1523
+ 5 70
* 17 0
+ 127 4888
= 4887 4889
spec 1075 0 1523
= 891 1
+ 163 17
= 4893 1
* 127 0
+ 142 4895
= 1 4896
= 4896 1
+ 127 0
add0 127
law 4900
= 4896 143
mul0 17
law 4903
refl 4889
law 4905
subst 4902 4888 0 4904 4906
subst 4898 4899 127 4901 4907
subst 4897 4889 127 4908 4906
= 5 127
imp 811 4910
= 184 127
imp 4912 89
all 4913
imp 4914 89
+ 268 17
= 4916 142
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 4915 4921
imp 4922 89
imp 523 4923
imp 4924 89
imp 4911 4925
imp 4926 89
imp 1085 831
= 162 394
imp 4929 89
imp 1041 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 389 4935
imp 4936 89
imp 4928 4937
imp 4938 89
imp 1085 4809
+ 938 5
= 4941 394
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
imp 1000 4946
imp 4947 89
imp 389 4948
imp 4949 89
imp 4940 4950
imp 4951 89
imp 4952 4849
imp 4939 4953
imp 4012 831
+ 3959 1
= 4956 542
imp 4957 89
imp 2366 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4550 4963
imp 4964 89
imp 4955 4965
imp 4966 89
= 1 394
imp 4012 4968
= 4788 542
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
imp 1041 4974
imp 4975 89
imp 4550 4976
imp 4977 89
imp 4969 4978
imp 4979 89
imp 4980 1043
imp 4967 4981
all 4982
= 1001 549
imp 4984 89
imp 1000 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 523 4990
imp 4991 89
imp 996 4992
imp 4993 89
= 1 542
imp 811 4995
= 814 549
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 453 5001
imp 5002 89
imp 523 5003
imp 5004 89
imp 4996 5005
imp 5006 89
= 797 542
imp 5007 5008
imp 4994 5009
all 5010
all 5011
spec 1071 127 1523
spec 5012 17 5013
spec 4983 1 5014
spec 4954 5 5015
mp 4859 5016 1523
mp 4927 5017 1523
subst 4894 127 4889 4909 5018
+ 3735 5
= 1 4893
= 4893 42
refl 834
law 5023
subst 5022 70 3735 3739 5024
subst 5021 834 5020 5025 5024
+ 5 3735
= 25 42
spec 15 5 1523
spec 5028 3735 5029
= 891 25
refl 4887
law 5032
subst 5031 70 3735 3739 5033
subst 4892 5027 5020 5030 5034
subst 4892 5020 834 5026 5035
subst 4892 834 4889 5019 5036
mp 4890 4891 5037
intro 5038
mp 1077 4886 5039
intro 5040
mp 4885 1523 5041
intro 5042
gen 5043
mp 4861 4877 5044
intro 5045
dne 5046
intro 5047
gen 5048
gen 5049
gen 5050
mp 1084 4846 5051
intro 5052
imp 1085 811
+ 1032 1
= 5055 394
imp 5056 89
imp 1041 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 389 5062
imp 5063 89
imp 5054 5064
imp 5065 89
imp 4952 1005
imp 5066 5067
imp 389 5068
imp 4980 1046
imp 4967 5070
imp 4550 5071
all 5072
imp 5008 89
imp 453 5074
imp 5075 89
imp 5007 5076
imp 4994 5077
imp 523 5078
all 5079
all 5080
spec 1065 127 1523
spec 5081 17 5082
spec 5073 5 5083
spec 5069 1 5084
mp 523 5085 4521
mp 1012 5086 1523
mp 825 5087 1523
mp 798 1523 1523
intro 5089
intro 5090
mp 800 5088 5091
intro 5092
dne 5093
mp 798 1523 5094
intro 5095
= 475 1
mp 813 1523 1523
intro 5098
intro 5099
mp 824 1523 5100
intro 5101
dne 5102
mp 811 5103 1523
spec 3 1 1523
= 475 13
= 378 1
* 0 5
spec 49 5 1523
= 378 3735
subst 5110 17 0 1523 3634
subst 5107 5108 0 5109 5111
refl 797
law 5113
subst 5106 69 0 5112 5114
subst 5097 2 1 5105 5115
subst 5097 1 127 5104 5116
mp 798 1523 5117
intro 5118
mp 1141 5096 5119
intro 5120
dne 5121
intro 5122
intro 5123
gen 5124
gen 5125
gen 5126
gen 5127
mp 1072 5053 5128
intro 5129
mp 1009 1523 1523
intro 5131
intro 5132
mp 1011 1523 5133
intro 5134
dne 5135
mp 523 5136 1523
= 475 142
imp 5138 89
imp 1091 5139
imp 5140 89
= 1092 394
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
imp 1091 5146
imp 5147 89
imp 1031 5143
imp 5149 89
+ 2969 1
= 5151 542
imp 5152 89
imp 2366 5153
imp 5154 89
imp 1086 89
imp 2449 5156
+ 1032 5
= 5158 394
imp 5159 89
imp 541 5160
imp 5161 89
+ 2969 17
= 5163 542
imp 5164 89
imp 1444 5165
imp 5166 89
+ 903 1
= 5168 542
imp 5169 89
imp 2366 5170
imp 5171 89
= 142 5
imp 5173 1049
imp 5174 89
imp 5172 5175
imp 5167 5176
= 592 549
imp 5178 89
all 5179
imp 5180 89
+ 2984 127
= 5182 549
imp 5183 89
imp 5181 5184
imp 5185 89
= 7 549
imp 5187 89
all 5188
imp 5189 89
+ 3967 1
= 5191 549
imp 5192 89
imp 5190 5193
imp 5194 89
= 394 5
imp 2449 89
imp 5196 5197
imp 5198 89
imp 5195 5199
imp 5186 5200
all 5201
= 695 720
imp 5203 89
all 5204
imp 5205 89
* 549 542
+ 5207 17
= 5208 720
imp 5209 89
imp 5206 5210
imp 5211 89
= 7 720
imp 5213 89
all 5214
imp 5215 89
+ 4739 1
= 5217 720
imp 5218 89
imp 5216 5219
imp 5220 89
= 542 5
imp 5222 1049
imp 5223 89
imp 5221 5224
imp 5212 5225
all 5226
all 5227
* 720 127
+ 5229 17
= 5230 1322
imp 5231 89
imp 2649 5232
imp 5233 89
= 7 1322
imp 5235 89
all 5236
imp 5237 89
+ 4760 1
= 5239 1322
imp 5240 89
imp 5238 5241
imp 5242 89
imp 5243 1051
imp 5234 5244
all 5245
all 5246
all 5247
= 1033 1365
imp 5249 89
imp 1031 5250
imp 5251 89
= 1042 1365
imp 5253 89
imp 1041 5254
imp 5255 89
imp 5256 1051
imp 5252 5257
all 5258
all 5259
all 5260
all 5261
spec 1058 394 1523
spec 5262 142 5263
spec 5248 127 5264
spec 5228 5 5265
spec 5202 1 5266
spec 5177 17 5267
mp 5162 5268 1523
mp 5150 5269 1523
mp 1086 1523 1523
intro 5271
intro 5272
mp 5157 5270 5273
intro 5274
dne 5275
subst 5155 5 17 5276 1523
intro 5277
mp 1031 1523 1523
mp 5142 5279 1523
intro 5280
mp 5150 5278 5281
mp 1037 1523 5282
intro 5283
gen 5284
mp 5144 1523 5285
intro 5286
dne 5287
intro 5288
mp 5145 1523 1523
intro 5290
intro 5291
mp 5147 1523 5292
intro 5293
dne 5294
mp 5145 5289 5295
intro 5296
mp 1091 1523 1523
intro 5298
intro 5299
mp 5147 1523 5300
intro 5301
dne 5302
mp 1091 5297 5303
intro 5304
imp 1085 4574
imp 389 5148
imp 5307 89
imp 5306 5308
mp 5307 1523 1523
intro 5310
intro 5311
mp 5309 1523 5312
intro 5313
dne 5314
mp 389 5315 1523
mp 5148 5305 5316
intro 5317
mp 1002 1523 1523
intro 5319
intro 5320
mp 1004 1523 5321
intro 5322
dne 5323
mp 1002 5318 5324
intro 5325
mp 1000 1523 1523
intro 5327
intro 5328
mp 1004 1523 5329
intro 5330
dne 5331
mp 1000 5326 5332
intro 5333
mp 1005 5334 1523
mp 5141 1523 5335
intro 5336
gen 5337
mp 1007 5137 5338
intro 5339
dne 5340
intro 5341
intro 5342
intro 5343
gen 5344
gen 5345
gen 5346
gen 5347
mp 1066 5130 5348
intro 5349
= 394 208
imp 5351 89
all 5352
spec 367 142 1523
= 246 313
imp 5355 89
all 5356
imp 5357 89
= 246 591
imp 5359 89
all 5360
imp 5361 89
imp 2269 259
imp 5362 5363
imp 123 259
imp 255 5365
all 5366
spec 140 51 1523
spec 5367 183 5368
spec 5364 142 5369
imp 112 250
spec 190 0 1523
spec 5371 17 5372
mp 2097 5373 4514
mp 5358 5370 5374
intro 5279
intro 5376
mp 1036 1523 5377
intro 5378
dne 5379
mp 1031 5375 5380
mp 4550 5354 5381
= 142 17
imp 1047 89
imp 5383 5384
imp 5385 89
= 592 6
imp 5387 89
all 5388
imp 5389 89
* 208 142
+ 5391 127
= 5392 542
imp 5393 89
imp 5390 5394
imp 5395 89
* 208 17
+ 5397 5
= 5398 542
imp 5399 89
imp 188 5400
imp 5401 89
= 128 394
imp 5403 89
all 5404
imp 5405 89
= 2708 127
imp 5407 89
all 5408
imp 5409 89
= 8 542
imp 5411 89
all 5412
imp 5413 89
imp 5414 3069
imp 2774 5415
spec 229 142 1523
spec 5416 17 5417
= 695 183
imp 5419 89
all 5420
imp 5421 89
* 6 127
+ 5423 17
= 5424 549
+ 58 142
= 5426 549
imp 5427 393
imp 5425 5428
imp 5422 5429
= 592 313
imp 5431 89
all 5432
imp 5433 89
* 183 5
+ 5435 127
= 5436 720
* 183 1
+ 5438 394
= 5439 720
imp 5440 219
imp 5437 5441
imp 5434 5442
all 5443
= 2543 591
imp 5445 89
all 5446
imp 5447 89
* 313 5
+ 5449 142
= 5450 1322
= 617 1322
imp 5452 219
imp 5451 5453
imp 5448 5454
all 5455
all 5456
= 599 1365
= 602 1365
imp 5459 219
imp 5458 5460
imp 597 5461
all 5462
all 5463
all 5464
= 599 1574
= 602 1574
imp 5467 219
imp 5466 5468
imp 597 5469
all 5470
all 5471
all 5472
all 5473
spec 611 542 1523
spec 5474 1 5475
spec 5465 5 5476
spec 5457 127 5477
spec 5444 17 5478
spec 5430 142 5479
mp 188 5480 1523
mp 5399 5481 1523
mp 5393 5482 1523
mp 5410 5418 5483
= 2543 183
imp 5485 89
all 5486
imp 5487 89
* 6 394
+ 5489 142
= 5490 549
+ 58 17
= 5492 549
imp 5493 5414
imp 5491 5494
imp 5488 5495
= 2595 313
imp 5497 89
all 5498
imp 5499 89
+ 5435 394
= 5501 720
+ 5438 127
= 5503 720
imp 5504 219
imp 5502 5505
imp 5500 5506
all 5507
= 2937 591
imp 5509 89
all 5510
imp 5511 89
+ 5449 542
= 5513 1322
imp 5514 5453
imp 5512 5515
all 5516
all 5517
spec 5465 127 5476
spec 5518 5 5519
spec 5508 142 5520
spec 5496 17 5521
mp 5390 5522 1523
mp 5393 5523 1523
mp 5399 5524 1523
mp 5406 5484 5525
mp 5383 1523 5526
+ 5391 5
= 5392 5528
+ 1 142
= 5530 42
imp 5531 5383
+ 1 394
= 5533 13
imp 5534 5196
all 5535
spec 46 127 1523
spec 5536 5 5537
spec 5532 5391 5538
= 5490 1
= 549 1
= 5424 5492
refl 142
law 5543
subst 4968 142 17 5526 5544
refl 5398
law 5546
subst 5542 17 142 5545 5547
= 1 5424
subst 5549 5398 542 1523 5547
subst 5541 5398 5528 5548 5550
subst 5540 542 5528 5551 1523
mp 5529 5539 5552
mp 1047 5527 5553
intro 5554
intro 5555
mp 5399 1523 1523
intro 5557
intro 5558
mp 5401 1523 5559
intro 5560
dne 5561
mp 5399 5556 5562
intro 5563
mp 188 1523 1523
intro 5565
intro 5566
mp 5401 1523 5567
intro 5568
dne 5569
mp 188 5564 5570
intro 5571
+ 3624 17
= 5573 549
imp 5574 89
imp 2259 5575
imp 5576 89
subst 5577 394 208 1523 1523
mp 5402 5572 5578
intro 5579
mp 5393 1523 1523
intro 5581
intro 5582
mp 5395 1523 5583
intro 5584
dne 5585
mp 5393 5580 5586
intro 5587
mp 5390 1523 1523
intro 5589
intro 5590
mp 5395 1523 5591
intro 5592
dne 5593
mp 5390 5588 5594
intro 5595
+ 4126 142
= 5597 549
imp 5598 89
imp 2759 5599
imp 5600 89
subst 5601 394 208 1523 1523
mp 5396 5596 5602
mp 5386 1523 5603
intro 5604
gen 5605
mp 5353 5382 5606
intro 5607
dne 5608
intro 5609
intro 5610
gen 5611
gen 5612
gen 5613
gen 5614
gen 5615
gen 5616
mp 1059 5350 5617
intro 5618
= 797 142
imp 5620 89
imp 453 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 259 5629
spec 809 5 1523
spec 5630 1 5631
spec 4511 1 4512
spec 112 1 1523
mp 112 5633 5634
subst 206 0 1 1523 4517
mp 206 1523 5636
intro 5637
mp 4509 5635 5638
mp 259 5632 5639
imp 4861 89
imp 1085 206
imp 1046 89
all 5643
imp 5644 89
imp 389 5645
imp 5646 89
imp 5642 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
spec 5650 5 1523
imp 1005 5066
imp 1046 4967
all 5655
imp 5076 4994
all 5657
all 5658
spec 1016 127 1523
spec 5659 17 5660
spec 5656 5 5661
spec 5654 1 5662
mp 801 5663 1523
mp 1012 5653 5664
intro 5665
mp 5652 1523 5666
intro 5667
gen 5668
mp 803 1523 5669
intro 5670
dne 5671
mp 5641 1523 5672
intro 5673
gen 5674
mp 806 5640 5675
intro 5676
dne 5677
mp 1025 1523 5678
intro 5679
= 0 0
imp 206 5681
* 5 0
+ 5683 1
= 5684 17
imp 5685 89
imp 409 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 259 5691
imp 5692 89
imp 5682 5693
imp 5694 89
spec 1023 0 1523
intro 4517
mp 5682 1523 5697
imp 259 4509
spec 204 0 1523
spec 5699 1 5700
mp 259 5701 1523
subst 2126 1 0 1523 2223
mp 4508 5702 5703
intro 5704
dne 5705
intro 5706
mp 5692 5698 5707
intro 5708
mp 5695 5696 5709
intro 5710
mp 1025 1523 5711
intro 5712
mp 207 5680 5713
intro 5714
dne 5715
gen 5716
gen 5717
mp 1027 5619 5718
intro 5719
spec 5699 17 5700
= 246 183
imp 5722 89
all 5723
imp 5724 89
imp 201 259
imp 5725 5726
spec 5367 208 5368
spec 5727 17 5728
spec 5371 1 5372
mp 112 5730 5634
mp 250 5729 5731
mp 800 1523 4525
intro 5733
dne 5734
mp 453 5732 5735
mp 523 5721 5736
subst 812 17 0 1523 2678
mp 4506 5737 5738
intro 5739
dne 5740
intro 5741
mp 996 1523 5742
spec 1006 1 1523
mp 801 5744 1523
intro 5745
intro 5746
mp 1009 5743 5747
intro 5748
intro 5749
gen 5750
gen 5751
gen 5752
gen 5753
mp 1017 5720 5754
intro 5755
+ 127 69
+ 0 70
= 5757 5758
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
spec 901 1 1523
spec 900 5 5766
+ 142 69
= 5768 5758
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
+ 142 70
= 5757 5776
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
+ 142 163
+ 394 268
= 5784 5785
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
+ 394 163
+ 17 268
= 5793 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
= 5784 5794
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5801 5808
imp 5792 5809
+ 394 936
= 5811 948
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
= 5811 939
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 946 5825
imp 5818 5826
all 5827
spec 934 1 1523
spec 933 5 5829
spec 5828 17 5830
spec 5810 0 5831
+ 127 70
= 5768 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
= 891 5785
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5801 5847
spec 958 1 1523
spec 957 17 5849
spec 5848 5 5850
+ 394 3967
+ 17 2995
= 5852 5853
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5860 5801
imp 3563 5861
= 268 542
imp 5863 89
all 5864
imp 5865 89
+ 127 4739
+ 17 4618
= 5867 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5875 946
imp 5866 5876
all 5877
spec 968 1 1523
spec 967 127 5879
spec 5878 17 5880
spec 5862 5 5881
mp 978 1523 1523
intro 5883
intro 5884
mp 980 1523 5885
intro 5886
dne 5887
mp 527 1523 1523
intro 5889
intro 5890
mp 977 5888 5891
intro 5892
dne 5893
mp 527 5882 5894
mp 913 5895 1523
mp 5840 5851 5896
mp 5783 5832 5897
spec 971 1 1523
spec 970 17 5899
mp 446 1523 1523
intro 5901
intro 5902
mp 980 1523 5903
intro 5904
dne 5905
mp 446 5900 5906
mp 5775 5898 5907
mp 5765 5767 5908
mp 298 1523 5909
mp 527 1523 5894
imp 1158 446
imp 398 5912
all 5913
imp 5914 89
imp 3563 5915
imp 5916 89
imp 5917 89
imp 3753 5918
mp 5917 1523 1523
intro 5920
intro 5921
mp 5919 1523 5922
intro 5923
dne 5924
mp 5914 1523 1523
intro 5926
intro 5927
mp 5916 5925 5928
intro 5929
dne 5930
spec 5913 1 5931
+ 394 69
= 5933 5758
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
spec 900 127 5766
= 5933 5776
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
+ 542 163
= 5949 5785
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
= 5949 5794
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5801 5963
imp 5956 5964
+ 549 936
= 5966 948
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
= 5966 939
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 946 5980
imp 5973 5981
all 5982
spec 933 127 5829
spec 5983 17 5984
spec 5965 0 5985
+ 394 70
= 5768 5987
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
spec 5848 127 5850
= 70 542
imp 5996 89
all 5997
imp 5998 89
= 4740 5868
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 6006 5801
imp 5999 6007
= 268 549
imp 6009 89
all 6010
imp 6011 89
+ 127 4760
+ 17 4762
= 6013 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 946
imp 6012 6022
all 6023
spec 967 142 5879
spec 6024 17 6025
spec 6008 127 6026
mp 398 6027 1523
+ 142 2995
= 5852 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
+ 542 4739
= 6037 5868
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
+ 17 4739
+ 542 4618
= 6045 6046
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 6044 6053
+ 17 4760
= 6055 4763
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6021 6062
all 6063
spec 958 142 1523
spec 6064 127 6065
spec 6054 17 6066
mp 6036 6067 1523
mp 4736 6028 6068
mp 5994 5995 6069
mp 5948 5986 6070
mp 446 5900 1523
mp 5775 6071 6072
mp 5940 5941 6073
mp 527 5932 6074
mp 398 6075 1523
intro 6076
intro 6077
gen 6078
mp 983 5911 6079
intro 6080
mp 986 5910 6081
intro 6082
intro 6083
intro 6084
gen 6085
gen 6086
gen 6087
gen 6088
mp 995 5756 6089
intro 6090
+ 0 938
= 937 6092
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
+ 17 4895
= 6100 892
imp 6101 89
all 6102
imp 6103 89
spec 6097 0 1523
+ 5 4888
= 6106 5758
spec 6102 1 1523
= 6100 1
= 163 1
+ 0 163
= 1 6111
= 6111 1
+ 0 3735
spec 3 3735 1523
= 6111 2
refl 5758
law 6117
subst 6116 70 3735 3739 6118
subst 6113 6114 3735 6115 6119
subst 6112 5758 3735 6120 6118
subst 6110 3735 5758 6121 3739
subst 3738 70 5 1523 3741
subst 1048 70 5758 6122 6123
+ 5 0
add0 5
law 6126
= 6100 25
refl 6106
law 6129
subst 6128 4888 0 4904 6130
subst 6109 6125 5 6127 6131
subst 6109 5 5758 6124 6132
mp 6107 6108 6133
intro 6134
mp 6104 6105 6135
intro 6136
mp 6099 1523 6137
intro 6138
gen 6139
mp 749 1523 6140
intro 6141
dne 6142
intro 6143
gen 6144
gen 6145
mp 972 6091 6146
intro 6147
+ 127 2995
= 4728 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
+ 142 4618
= 4740 6157
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
+ 542 4760
+ 394 4762
= 6165 6166
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
* 549 378
+ 394 6174
= 6175 6157
imp 6176 89
all 6177
imp 6178 89
spec 6171 69 1523
* 542 69
+ 142 6181
* 542 70
+ 127 6183
= 6182 6184
spec 6177 70 1523
= 6175 1
* 3498 5
+ 142 6188
* 549 127
* 6190 17
+ 394 6191
= 6192 1
+ 394 3498
= 6194 1
= 4728 1
+ 127 3966
* 6190 5
+ 142 6198
= 6199 1
* 17 542
* 1 6201
+ 6202 127
* 549 163
+ 142 6204
= 1 6205
= 6205 1
+ 127 6202
= 143 5530
spec 15 127 1523
spec 6209 6202 6210
= 6205 143
= 6204 1
* 542 3735
* 549 3845
= 6215 1
* 1 3498
* 5 6190
= 6218 59
* 1 549
= 4618 6220
spec 66 542 1523
spec 6221 17 6222
refl 6217
law 6224
subst 6219 3498 6201 6223 6225
* 1 542
* 6227 17
* 5 549
* 6229 1
* 5 4618
= 6230 6231
spec 85 542 4245
spec 6232 17 6233
* 2995 17
* 4739 127
= 6236 3624
spec 6221 1 6222
refl 6235
law 6239
subst 6237 2995 6227 6238 6240
= 1 6236
* 4739 1
* 549 59
= 6243 6244
* 4760 1
* 720 59
= 6246 6247
all 6248
spec 86 542 1523
spec 6249 1 6250
spec 6245 17 6251
subst 6242 6235 6214 6252 6240
subst 6216 6235 6228 6241 6253
subst 6216 6228 6217 6234 6254
subst 6216 6217 6202 6226 6255
= 6204 4618
refl 6183
law 6258
subst 6257 70 3735 3739 6259
subst 6213 6214 6202 6256 6260
refl 6184
law 6262
subst 6212 6183 6202 6261 6263
subst 6207 6208 6203 6211 6264
subst 6206 6184 6203 6265 6263
= 6199 143
= 6198 1
* 6201 1
* 127 549
* 6270 5
= 6271 1
* 17 6227
* 127 6229
= 6274 1
* 3735 542
spec 4274 542 4275
* 70 542
* 163 549
= 6279 6220
refl 6278
law 6281
subst 6280 70 3735 3739 6282
= 1 6279
spec 4145 542 4285
subst 6284 6278 6273 6285 6282
subst 6275 6278 6276 6283 6286
subst 6275 6276 6202 6277 6287
* 17 2995
* 127 4739
= 6290 268
refl 6289
law 6292
subst 6291 2995 6227 6238 6293
* 6270 1
* 127 4618
= 6295 6296
spec 4283 542 4284
spec 6297 1 6298
subst 6272 6289 6273 6294 6299
subst 6272 6273 6202 6288 6300
= 6198 64
refl 3966
law 6303
subst 6302 3498 6201 6223 6304
subst 6268 6269 6202 6301 6305
refl 6197
law 6307
subst 6267 3966 6202 6306 6308
subst 6200 6208 6203 6211 6309
subst 6200 6203 6184 6266 6310
+ 142 64
= 4728 6312
= 1 6190
refl 3498
law 6315
subst 6314 3498 394 1523 6316
refl 906
law 6318
subst 6313 394 3498 6317 6319
subst 6196 6197 6184 6311 6320
subst 6195 906 6184 6321 1523
+ 394 3735
= 6192 6323
refl 6189
law 6325
subst 6324 3498 394 1523 6326
subst 6193 904 6184 6322 6327
* 5 6201
+ 6329 142
= 1 6192
+ 142 6329
= 2708 5533
spec 15 142 1523
spec 6333 6329 6334
= 6192 2708
= 6191 1
* 6201 5
* 6270 17
= 6339 1
* 5 542
* 17 6341
* 17 549
* 127 6343
= 6344 1
* 3623 542
= 4267 4290
spec 4146 17 4147
spec 6347 542 6348
* 69 542
* 378 549
= 6351 6220
refl 6350
law 6353
subst 6352 69 3623 3627 6354
= 1 6351
= 1132 4223
spec 4283 5 4284
spec 6357 542 6358
subst 6356 6350 6342 6359 6354
subst 6345 6350 6346 6355 6360
subst 6345 6346 6329 6349 6361
* 17 3967
* 549 17
* 127 6364
= 6365 268
spec 6221 5 6222
refl 6363
law 6368
subst 6366 3967 6341 6367 6369
spec 6297 5 6298
subst 6340 6363 6342 6370 6371
subst 6340 6342 6329 6362 6372
= 6191 3735
refl 6188
law 6375
subst 6374 3498 6201 6223 6376
subst 6337 6338 6329 6373 6377
subst 6336 6188 6329 6378 6326
subst 6193 6332 6330 6335 6379
subst 6331 6189 6330 6380 6326
= 6175 2708
= 6174 1
* 542 3623
* 549 1178
= 6385 1
* 5 3498
* 17 6190
= 6388 70
refl 6387
law 6390
subst 6389 3498 6201 6223 6391
* 6341 17
* 6343 1
* 17 4618
= 6394 6395
spec 4146 542 4147
spec 6396 17 6397
* 3967 17
* 6364 127
= 6400 3624
refl 6399
law 6402
subst 6401 3967 6341 6367 6403
= 1 6400
* 6364 1
* 549 70
= 6406 6407
spec 6249 5 6250
spec 6408 17 6409
subst 6405 6399 6384 6410 6403
subst 6386 6399 6393 6404 6411
subst 6386 6393 6387 6398 6412
subst 6386 6387 6329 6392 6413
= 6174 4618
refl 6181
law 6416
subst 6415 69 3623 3627 6417
subst 6383 6384 6329 6414 6418
refl 6182
law 6420
subst 6382 6181 6329 6419 6421
subst 6187 6332 6330 6335 6422
subst 6187 6330 6189 6381 6423
subst 6187 6189 6184 6328 6424
mp 6185 6186 6425
intro 6426
mp 6179 6180 6427
intro 6428
mp 6173 1523 6429
intro 6430
gen 6431
mp 909 1523 6432
intro 6433
dne 6434
mp 6164 1523 6435
intro 6436
gen 6437
mp 912 1523 6438
intro 6439
dne 6440
mp 6156 1523 6441
intro 6442
gen 6443
mp 962 1523 6444
intro 6445
dne 6446
intro 6447
intro 6448
gen 6449
gen 6450
gen 6451
gen 6452
mp 969 6148 6453
intro 6454
spec 4734 1 1523
= 939 937
spec 4722 5 1523
+ 142 3959
= 1 6459
refl 937
law 6461
subst 6460 937 939 1523 6462
mp 6457 6458 6463
intro 6464
mp 4724 6456 6465
intro 6466
mp 4736 1523 6467
intro 6468
gen 6469
mp 942 1523 6470
intro 6471
dne 6472
mp 4727 1523 6473
intro 6474
gen 6475
mp 945 1523 6476
intro 6477
dne 6478
intro 6479
gen 6480
gen 6481
gen 6482
mp 959 6455 6483
intro 6484
= 5852 6149
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
= 6037 6157
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
+ 549 4760
= 6500 6166
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
* 1322 5
+ 720 6508
* 1322 1
+ 542 6510
= 6509 6511
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
* 720 148
+ 549 6519
= 6520 6166
imp 6521 89
all 6522
imp 6523 89
spec 6516 150 1523
* 549 150
+ 542 6526
* 549 25
+ 142 6528
= 6527 6529
spec 6522 25 1523
= 6520 1
+ 542 6190
+ 6533 4739
* 720 142
+ 549 6535
* 720 17
+ 6536 6537
= 6538 1
+ 394 6364
+ 6540 4739
+ 542 5229
+ 6542 6537
= 6543 1
+ 4740 6364
+ 542 6537
+ 6546 5229
= 6547 1
+ 6157 6364
+ 394 4760
+ 6550 5229
= 6551 1
+ 6343 142
+ 6220 6553
* 720 150
+ 394 6555
= 1 6556
= 6556 1
+ 6220 6343
+ 142 6559
* 5 720
* 127 720
+ 6561 6562
+ 394 6563
= 6564 1
+ 142 6343
+ 6220 6566
+ 394 6562
+ 6561 6568
+ 6561 1
= 6569 6570
spec 6333 6343 6334
refl 6567
law 6573
subst 6571 6566 6553 6572 6574
+ 394 6570
+ 6561 2708
= 6576 6577
+ 542 8
+ 5 2766
= 6579 6580
all 6581
spec 34 142 1523
spec 6582 6220 6583
spec 6578 6343 6584
subst 6565 6567 6554 6575 6585
= 6556 2708
= 6555 1
* 549 42
+ 5 127
* 720 6590
= 6591 1
+ 4618 6364
+ 4760 5229
= 6594 1
+ 6220 6364
+ 6561 5229
= 6597 6570
* 1 720
= 4762 6599
spec 66 549 1523
spec 6600 17 6601
refl 6596
law 6603
subst 6598 6364 6343 6602 6604
+ 1 5229
= 6594 6606
spec 6600 1 6601
refl 6593
law 6609
subst 6607 4618 6220 6608 6610
subst 6595 6596 6559 6605 6611
* 720 8
+ 4760 4762
= 6613 6614
* 1322 8
+ 6508 6510
= 6616 6617
all 6618
spec 74 549 1523
spec 6619 1 6620
spec 6615 17 6621
subst 6592 6593 6559 6612 6622
= 6555 4762
+ 1 127
= 128 6625
spec 15 17 1523
spec 6626 1 6627
refl 6528
law 6629
subst 6624 25 42 6628 6630
subst 6588 6589 6559 6623 6631
refl 6529
law 6633
subst 6587 6528 6559 6632 6634
subst 6558 6560 6554 6586 6635
subst 6557 6529 6554 6636 6634
+ 6220 142
+ 6638 6343
+ 6561 394
+ 6640 6562
= 6641 1
+ 6640 1
= 6643 6577
* 17 1322
+ 6645 5
+ 6646 1
+ 6645 8
= 6647 6648
all 6649
spec 23 6220 1523
spec 6650 142 6651
spec 6644 6343 6652
subst 6642 6567 6554 6575 6653
+ 6638 6364
+ 6640 5229
= 6656 6643
refl 6655
law 6658
subst 6657 6364 6343 6602 6659
= 6551 6606
= 6550 1
+ 142 6220
spec 6333 6220 6334
= 6550 2708
refl 6157
law 6666
subst 6665 4618 6220 6608 6667
subst 6662 6663 6638 6664 6668
refl 6549
law 6670
subst 6661 6157 6638 6669 6671
subst 6552 6655 6639 6660 6672
subst 6552 6639 6554 6654 6673
subst 6552 6554 6529 6637 6674
= 6547 6606
refl 6545
law 6677
subst 6676 4740 6157 1523 6678
subst 6548 6549 6529 6675 6679
+ 6343 394
+ 6229 6681
= 1 6547
+ 6229 394
+ 6684 6343
* 17 720
+ 6686 542
+ 6687 6562
= 6688 1
+ 394 6343
+ 6229 6690
+ 542 6562
+ 6686 6692
+ 6686 1
= 6693 6694
+ 1 542
= 2766 6696
spec 15 394 1523
spec 6697 6343 6698
refl 6691
law 6700
subst 6695 6690 6681 6699 6701
+ 6687 1
+ 6686 2766
= 6703 6704
* 127 1322
+ 6706 5
+ 6707 1
+ 6706 8
= 6708 6709
all 6710
spec 23 6229 1523
spec 6711 394 6712
spec 6705 6343 6713
subst 6689 6691 6682 6702 6714
+ 6684 6364
+ 6687 5229
= 6717 6703
refl 6716
law 6719
subst 6718 6364 6343 6602 6720
= 6546 1
+ 394 6229
spec 6697 6229 6698
= 6546 2766
spec 6600 5 6601
refl 4740
law 6727
subst 6725 4739 6229 6726 6728
subst 6722 6723 6684 6724 6729
subst 6676 4740 6684 6730 6678
subst 6548 6716 6685 6721 6731
subst 6548 6685 6682 6715 6732
subst 6683 6545 6682 6733 6678
+ 6681 6229
+ 6562 542
+ 6736 6686
= 6737 1
+ 6343 6684
+ 6562 6694
+ 6562 1
+ 6686 6741
= 6740 6742
* 142 1322
+ 6744 8
+ 6744 1
+ 5 6746
= 6745 6747
all 6748
spec 34 6343 1523
spec 6749 6229 6750
spec 6743 394 6751
+ 6343 6723
+ 542 6686
+ 6562 6754
= 6755 6741
refl 6753
law 6757
subst 6756 6723 6684 6724 6758
+ 6736 1
+ 6562 2766
= 6760 6761
+ 6744 5
+ 6763 1
= 6764 6745
all 6765
spec 23 6343 1523
spec 6766 394 6767
spec 6762 6229 6768
subst 6738 6753 6739 6759 6769
subst 6738 6739 6682 6752 6770
+ 6681 4739
+ 6736 6537
= 6773 6760
refl 6772
law 6775
subst 6774 4739 6229 6726 6776
+ 1 6537
= 6543 6778
= 6542 1
= 6542 2766
refl 6540
law 6782
subst 6781 6364 6343 6602 6783
subst 6780 6690 6681 6699 6784
refl 6541
law 6786
subst 6779 6540 6681 6785 6787
subst 6544 6772 6735 6777 6788
subst 6544 6735 6682 6771 6789
subst 6544 6682 6545 6734 6790
subst 6544 6545 6529 6680 6791
= 6538 6778
refl 6534
law 6794
subst 6793 6533 6540 1523 6795
subst 6539 6541 6529 6792 6796
+ 6270 542
+ 6229 6798
= 1 6538
+ 6798 6229
* 142 720
+ 6802 549
+ 6803 6686
= 6804 1
+ 6229 542
+ 6270 6806
+ 6802 6694
+ 6802 1
+ 6686 6809
= 6808 6810
* 394 1322
+ 6812 8
+ 6812 1
+ 5 6814
= 6813 6815
all 6816
spec 34 6270 1523
spec 6817 6229 6818
spec 6811 542 6819
+ 542 6229
+ 6270 6821
+ 549 6686
+ 6802 6823
= 6824 6809
+ 1 549
= 2820 6826
spec 15 542 1523
spec 6827 6229 6828
refl 6822
law 6830
subst 6825 6821 6806 6829 6831
+ 6803 1
+ 6802 2820
= 6833 6834
+ 6812 5
+ 6836 1
= 6837 6813
all 6838
spec 23 6270 1523
spec 6839 542 6840
spec 6835 6229 6841
subst 6805 6822 6807 6832 6842
subst 6805 6807 6799 6820 6843
+ 6798 4739
+ 6803 6537
= 6846 6833
refl 6845
law 6848
subst 6847 4739 6229 6726 6849
= 6536 1
+ 542 6270
spec 6827 6270 6828
= 6536 2820
spec 6600 127 6601
refl 6533
law 6856
subst 6854 6190 6270 6855 6857
subst 6851 6852 6798 6853 6858
subst 6793 6533 6798 6859 6795
subst 6539 6845 6801 6850 6860
subst 6539 6801 6799 6844 6861
subst 6800 6534 6799 6862 6795
+ 6229 6270
+ 542 6864
+ 6686 6802
+ 549 6866
= 6867 1
+ 6229 6852
+ 549 6802
+ 6686 6870
= 6871 6694
refl 6869
law 6873
subst 6872 6852 6798 6853 6874
+ 549 6694
+ 6686 2820
= 6876 6877
+ 720 8
+ 5 2944
= 6879 6880
all 6881
spec 34 542 1523
spec 6882 6229 6883
spec 6878 6270 6884
subst 6868 6869 6799 6875 6885
= 6520 2820
= 6519 1
* 549 6590
+ 17 142
* 720 6890
= 6891 1
+ 4739 6190
+ 6537 6535
= 6894 1
+ 6229 6190
+ 6686 6535
= 6897 6694
refl 6896
law 6899
subst 6898 6190 6270 6855 6900
+ 1 6535
= 6894 6902
refl 6893
law 6904
subst 6903 4739 6229 6726 6905
subst 6895 6896 6864 6901 6906
* 720 25
+ 6537 4762
= 6908 6909
spec 6619 5 6620
spec 6910 127 6911
subst 6892 6893 6864 6907 6912
= 6519 4762
spec 6209 5 6210
refl 6526
law 6916
subst 6914 150 6590 6915 6917
subst 6888 6889 6864 6913 6918
refl 6527
law 6920
subst 6887 6526 6864 6919 6921
subst 6532 6865 6799 6886 6922
subst 6532 6799 6534 6863 6923
subst 6532 6534 6529 6797 6924
mp 6530 6531 6925
intro 6926
mp 6524 6525 6927
intro 6928
mp 6518 1523 6929
intro 6930
gen 6931
mp 6160 1523 6932
intro 6933
dne 6934
mp 6507 1523 6935
intro 6936
gen 6937
mp 6163 1523 6938
intro 6939
dne 6940
mp 6499 1523 6941
intro 6942
gen 6943
mp 909 1523 6944
intro 6945
dne 6946
mp 6492 1523 6947
intro 6948
gen 6949
mp 912 1523 6950
intro 6951
dne 6952
intro 6953
intro 6954
gen 6955
gen 6956
gen 6957
gen 6958
mp 935 6485 6959
intro 6960
+ 127 161
= 938 6962
imp 6963 89
all 6964
imp 6965 89
= 938 161
imp 6967 89
all 6968
imp 6969 89
+ 142 5
= 905 6971
imp 6972 89
all 6973
imp 6974 89
= 905 142
imp 6976 89
all 6977
imp 6978 89
imp 6975 6979
imp 3567 6980
= 2995 5
imp 6982 89
all 6983
imp 6984 89
= 2995 18
imp 6986 89
all 6987
imp 6988 89
imp 6989 2999
imp 6985 6990
all 6991
spec 889 127 1523
spec 6992 17 6993
spec 6981 163 6994
= 163 163
spec 6968 5 1523
refl 163
law 6998
mp 6996 6997 6999
intro 7000
mp 6970 6995 7001
= 268 891
spec 6964 1 1523
= 936 1
= 1 6962
refl 891
law 7007
subst 7006 891 892 1523 7008
+ 0 936
= 1 7010
= 7010 1
+ 0 3624
spec 3 3624 1523
= 7010 2
refl 892
law 7016
subst 7015 268 3624 4251 7017
subst 7012 7013 3624 7014 7018
subst 7011 892 3624 7019 7017
subst 7005 3624 892 7020 4251
subst 7005 892 891 7009 7021
mp 7003 7004 7022
intro 7023
mp 6966 7002 7024
mp 963 1523 7025
intro 7026
gen 7027
mp 895 1523 7028
intro 7029
dne 7030
mp 272 1523 7031
intro 7032
gen 7033
mp 898 1523 7034
intro 7035
dne 7036
intro 7037
gen 7038
gen 7039
mp 902 6961 7040
intro 7041
+ 5 17
= 268 7043
imp 7044 89
all 7045
imp 7046 89
= 938 18
imp 7048 89
all 7049
imp 7050 89
imp 7051 3900
imp 4326 7052
= 905 18
imp 7054 89
all 7055
imp 7056 89
imp 7057 3567
imp 3424 7058
all 7059
spec 884 17 1523
spec 7060 1 7061
spec 7053 5 7062
mp 880 7063 1523
spec 5028 1 5029
subst 3900 8 13 7065 1523
mp 7047 7064 7066
intro 7067
intro 7068
gen 7069
gen 7070
gen 7071
mp 890 7042 7072
intro 7073
+ 127 17
= 938 7075
imp 7076 89
all 7077
+ 142 127
+ 7079 1
= 7080 142
imp 7081 89
all 7082
imp 7083 89
spec 102 142 1523
subst 6985 0 17 5738 7085
intro 7086
= 128 0
imp 7088 89
all 7089
imp 7090 89
spec 785 17 1523
+ 127 142
+ 7093 1
+ 0 142
= 7094 7095
imp 7096 89
all 7097
imp 7098 89
+ 6971 1
+ 0 5
= 7100 7101
imp 7102 89
all 7103
imp 7104 89
= 143 0
imp 7106 89
all 7107
imp 7108 89
imp 7105 7109
+ 505 1
= 7111 18
imp 7112 89
all 7113
imp 7114 89
= 2708 17
imp 7116 89
all 7117
imp 7118 89
imp 7115 7119
all 7120
spec 181 17 1523
spec 7121 0 7122
spec 7110 127 7123
= 7080 7095
imp 7125 89
all 7126
imp 7127 89
= 7094 7079
imp 7129 89
all 7130
imp 7131 89
+ 142 394
+ 7133 1
+ 394 142
= 7134 7135
imp 7136 89
all 7137
imp 7138 89
+ 7135 1
= 7140 5
imp 7141 89
all 7142
imp 7143 89
= 7134 5
imp 7145 89
all 7146
imp 7147 89
imp 7144 7148
imp 7139 7149
+ 0 127
+ 394 542
+ 7152 1
= 7153 17
imp 7154 89
all 7155
imp 7156 89
= 7153 5
imp 7158 89
all 7159
imp 7160 89
imp 123 7161
imp 7157 7162
all 7163
+ 17 127
spec 140 7165 1523
spec 7164 7075 7166
spec 7150 7151 7167
= 7165 7075
= 7093 1
imp 7170 7148
spec 125 7165 1523
spec 7171 7075 7172
= 1 7079
spec 6209 17 6210
refl 7075
law 7176
subst 7174 7075 7165 7175 7177
mp 7169 7173 7178
mp 7132 7168 7179
= 143 7095
imp 7181 89
all 7182
imp 7183 89
= 7140 394
imp 7185 89
all 7186
imp 7187 89
imp 2763 7144
imp 7188 7189
+ 542 394
+ 7191 1
= 7192 17
imp 7193 89
all 7194
imp 7195 89
= 7192 5
imp 7197 89
all 7198
imp 7199 89
imp 123 7200
imp 7196 7201
all 7202
spec 140 7075 1523
spec 7203 127 7204
spec 7190 7151 7205
mp 7084 7206 1523
= 127 7151
= 142 1
imp 7209 2763
spec 125 127 1523
spec 7210 7151 7211
= 1 7095
spec 3 127 1523
refl 7151
law 7215
subst 7213 7151 127 7214 7216
mp 7208 7212 7217
mp 7184 7207 7218
mp 7128 7180 7219
mp 7099 7124 7220
mp 7091 7092 7221
mp 811 7087 7222
intro 7223
= 5168 142
imp 7225 89
all 7226
imp 7227 89
= 7080 903
imp 7229 89
all 7230
imp 7231 89
= 7140 3498
imp 7233 89
all 7234
imp 7235 89
+ 3498 1
= 7237 5
imp 7238 89
all 7239
imp 7240 89
imp 7241 7144
imp 7236 7242
spec 7203 938 7204
spec 7243 127 7244
= 7075 938
= 7079 1
imp 7247 7144
spec 125 7075 1523
spec 7248 938 7249
= 1 903
refl 938
law 7252
subst 7251 938 7075 1523 7253
mp 7246 7250 7254
mp 7232 7245 7255
= 4956 142
imp 7257 89
all 7258
imp 7259 89
= 5168 3959
imp 7261 89
all 7262
imp 7263 89
* 542 127
= 7237 7265
imp 7266 89
all 7267
imp 7268 89
+ 7265 1
= 7270 5
imp 7271 89
all 7272
imp 7273 89
imp 7274 7241
imp 7269 7275
+ 6190 1
= 7277 17
imp 7278 89
all 7279
imp 7280 89
= 7277 5
imp 7282 89
all 7283
imp 7284 89
imp 123 7285
imp 7281 7286
all 7287
spec 140 938 1523
spec 7288 936 7289
spec 7276 127 7290
= 2708 394
imp 7292 89
all 7293
imp 7294 89
= 2766 542
imp 7296 89
all 7297
imp 7298 89
= 7237 3967
imp 7300 89
all 7301
imp 7302 89
imp 123 7303
imp 7299 7304
= 2820 549
imp 7306 89
all 7307
imp 7308 89
+ 6364 1
= 7310 4739
imp 7311 89
all 7312
imp 7313 89
imp 123 7314
imp 7309 7315
all 7316
= 2944 127
imp 7318 89
all 7319
imp 7320 89
+ 6537 1
= 7322 163
imp 7323 89
all 7324
imp 7325 89
imp 123 7326
imp 7321 7327
all 7328
all 7329
spec 172 142 1523
spec 7330 142 7331
spec 7317 1 7332
spec 7305 5 7333
spec 107 142 1523
mp 7295 7334 7335
imp 302 294
spec 221 5 1523
spec 7337 1 7338
mp 215 7339 1523
mp 219 7336 7340
mp 7264 7291 7341
= 936 127
= 3959 1
imp 7344 7274
spec 125 936 1523
spec 7345 127 7346
mp 7343 7347 1523
mp 7260 7342 7348
mp 7228 7256 7349
mp 7084 7224 7350
mp 4330 1523 7351
intro 7352
= 2995 142
imp 7354 89
all 7355
imp 7356 89
spec 7355 1 1523
= 4720 7079
+ 1 3967
= 7360 5530
= 3967 142
imp 7361 7362
+ 1 6364
= 7364 13
= 6364 5
imp 7365 7366
all 7367
spec 46 905 1523
spec 7368 127 7369
spec 7363 142 7370
= 5852 1
+ 3959 905
+ 7265 3967
= 7374 1
* 394 25
* 542 150
= 7377 1
= 7377 2995
refl 7376
law 7380
subst 7379 25 5 1523 7381
subst 7378 903 7079 1523 7382
= 1 7377
* 542 128
+ 7265 2995
= 7385 7386
* 549 8
+ 4739 4618
= 7388 7389
all 7390
spec 74 394 1523
spec 7391 17 7392
spec 7387 1 7393
subst 7384 7376 7373 7394 7381
subst 7375 7376 7079 7383 7395
= 5852 7360
= 1 7265
refl 3959
law 7399
subst 7398 3959 142 1523 7400
refl 4720
law 7402
subst 7397 142 3959 7401 7403
subst 7372 7373 7079 7396 7404
mp 7359 7371 7405
mp 4327 7358 7406
intro 7407
mp 7357 1523 7408
intro 7409
gen 7410
mp 122 1523 7411
intro 7412
dne 7413
mp 4330 1523 7414
intro 7415
mp 215 7353 7416
intro 7417
dne 7418
mp 4330 1523 7419
intro 7420
gen 7421
mp 7078 1523 7422
intro 7423
dne 7424
mp 4326 1523 7425
intro 7426
gen 7427
mp 271 1523 7428
intro 7429
dne 7430
intro 7431
intro 7432
gen 7433
gen 7434
gen 7435
mp 885 7074 7436
intro 7437
mp 856 1523 1523
intro 7439
intro 7440
mp 858 1523 7441
intro 7442
dne 7443
mp 298 1523 1523
intro 7445
intro 7446
mp 855 7444 7447
intro 7448
dne 7449
mp 298 1523 7450
mp 858 1523 5903
intro 7452
dne 7453
mp 446 1523 7454
imp 527 446
imp 398 7456
all 7457
imp 7458 89
imp 3516 7459
imp 7460 89
imp 7461 89
imp 3753 7462
mp 7461 1523 1523
intro 7464
intro 7465
mp 7463 1523 7466
intro 7467
dne 7468
mp 7458 1523 1523
intro 7470
intro 7471
mp 7460 7469 7472
intro 7473
dne 7474
spec 7457 1 7475
mp 527 7476 1523
mp 446 7477 1523
intro 7478
intro 7479
gen 7480
mp 862 7455 7481
intro 7482
mp 865 7451 7483
intro 7484
intro 7485
gen 7486
gen 7487
gen 7488
mp 872 7438 7489
intro 7490
imp 825 89
all 7492
imp 7493 89
imp 4952 89
all 7495
imp 7496 89
spec 7495 1 1523
imp 1005 4952
imp 1046 4980
all 7500
imp 5076 5007
all 7502
all 7503
spec 829 127 1523
spec 7504 17 7505
spec 7501 5 7506
spec 7499 1 7507
mp 801 7508 1523
mp 825 7498 7509
intro 7510
mp 7497 1523 7511
intro 7512
gen 7513
mp 803 1523 7514
intro 7515
dne 7516
mp 7494 1523 7517
intro 7518
gen 7519
mp 806 5640 7520
intro 7521
dne 7522
mp 848 1523 7523
intro 7524
= 5 5
imp 206 7526
+ 59 17
= 7528 17
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 201 7533
imp 7534 89
imp 259 7535
imp 7536 89
imp 7527 7537
imp 7538 89
spec 846 5 1523
intro 4073
mp 7527 1523 7541
mp 7536 7542 5707
intro 7543
mp 7539 7540 7544
intro 7545
mp 848 1523 7546
intro 7547
mp 207 7525 7548
intro 7549
dne 7550
gen 7551
gen 7552
mp 850 7491 7553
intro 7554
mp 813 1523 5742
mp 453 1523 5735
spec 816 5 1523
mp 800 1523 5091
intro 7559
dne 7560
mp 798 7558 7561
intro 7562
mp 818 7557 7563
intro 7564
intro 7565
mp 822 7556 7566
intro 7567
intro 7568
gen 7569
gen 7570
gen 7571
gen 7572
mp 830 7555 7573
intro 7574
spec 367 1 1523
mp 259 7576 1523
imp 4855 89
all 7578
imp 7579 89
imp 4868 89
all 7581
imp 7582 89
subst 832 5 208 1523 4073
= 7 183
imp 7585 89
all 7586
imp 7587 89
+ 5438 5
= 7589 142
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7588 7594
imp 7595 89
imp 7596 89
all 7597
spec 330 1 1523
spec 329 17 7599
+ 5449 1
= 7601 394
imp 7602 89
imp 4481 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
= 7 593
imp 7612 89
all 7613
imp 7614 89
+ 598 1
= 7616 542
imp 7617 89
imp 7615 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
spec 7624 1 1523
imp 616 7591
imp 7628 89
spec 7606 5 1523
mp 616 1523 1523
mp 7590 7631 1523
intro 7632
mp 7629 7630 7633
intro 7634
mp 7608 7627 7635
intro 7636
mp 7626 1523 7637
intro 7638
gen 7639
mp 7592 1523 7640
intro 7641
dne 7642
intro 7643
mp 7593 1523 1523
intro 7645
intro 7646
mp 7595 1523 7647
intro 7648
dne 7649
mp 7593 7644 7650
intro 7651
mp 7588 1523 1523
intro 7653
intro 7654
mp 7595 1523 7655
intro 7656
dne 7657
mp 7588 7652 7658
intro 7659
mp 7596 7660 1523
mp 7611 1523 7661
intro 7662
gen 7663
mp 7598 7600 7664
intro 7665
dne 7666
subst 7583 208 5 7584 7667
mp 7580 1523 7668
intro 7669
gen 7670
mp 211 7577 7671
intro 7672
dne 7673
intro 7674
gen 7675
gen 7676
mp 810 7575 7677
intro 7678
mp 102 1523 4080
spec 92 1 1523
mp 92 1523 7681
intro 2238
gen 7683
mp 789 7682 7684
intro 7685
mp 792 7680 7686
intro 7687
gen 7688
mp 796 7679 7689
intro 7690
spec 229 1 1523
spec 228 0 7692
mp 784 7693 1523
mp 112 7694 5634
intro 7695
gen 7696
mp 786 7691 7697
intro 7698
mp 776 1523 7683
spec 770 1 1523
mp 768 7701 1523
intro 7702
intro 7703
gen 7704
intro 7705
mp 777 7700 7706
intro 7707
gen 7708
mp 781 7699 7709
intro 7710
spec 763 1 1523
spec 762 51 7712
mp 768 7713 1523
mp 97 7714 3773
intro 7715
gen 7716
mp 771 7711 7717
intro 7718
imp 294 1048
imp 136 7720
spec 229 5 1523
spec 7721 1 7722
imp 207 136
imp 880 7724
spec 753 5 1523
spec 7725 1 7726
mp 750 7727 1523
mp 207 7728 1523
mp 123 7723 7729
spec 753 1 1523
spec 752 5 7731
mp 298 7732 1523
mp 3797 7733 1523
mp 219 7730 7734
mp 119 1523 7735
intro 7736
subst 119 0 5 4074 1523
intro 7738
= 48 17
imp 7740 89
all 7741
imp 7742 89
spec 759 5 1523
subst 446 1 0 1523 1523
mp 7743 7744 7745
mp 831 7739 7746
subst 2126 1 5 7747 2223
mp 119 1523 7748
intro 7749
mp 207 7737 7750
intro 7751
dne 7752
mp 119 1523 7753
intro 7754
subst 1048 0 1 5703 1523
intro 7756
spec 759 1 1523
subst 298 5 0 1523 1523
mp 758 7758 7759
mp 206 7757 7760
mp 119 1523 7761
intro 7762
mp 3797 7755 7763
intro 7764
dne 7765
intro 7766
intro 7767
gen 7768
gen 7769
mp 764 7719 7770
intro 7771
spec 49 1 1523
= 1 5108
refl 48
law 7775
subst 7774 48 5 1523 7776
subst 1048 48 0 7773 7777
mp 831 1523 7778
intro 7779
gen 7780
mp 757 1523 7781
intro 7782
dne 7783
intro 7784
gen 7785
mp 760 7772 7786
intro 7787
= 4848 17
imp 7789 89
all 7790
imp 7791 89
= 128 163
imp 7793 89
all 7794
imp 7795 89
= 143 161
imp 7797 89
all 7798
imp 7799 89
= 162 5
imp 7801 89
all 7802
imp 7803 89
imp 7804 665
imp 7800 7805
imp 123 2763
imp 7119 7807
all 7808
spec 140 17 1523
spec 7809 70 7810
spec 7806 5 7811
= 143 936
imp 7813 89
all 7814
imp 7815 89
imp 259 7816
spec 289 17 1523
spec 7817 1 7818
mp 259 7819 5639
mp 7796 7812 7820
imp 6110 7804
spec 125 70 1523
spec 7822 5 7823
mp 747 7824 1523
mp 7792 7821 7825
intro 7826
= 163 268
subst 7828 1 0 1523 3741
subst 6110 4888 0 4904 7829
subst 1048 70 0 7830 6123
mp 831 1523 7831
intro 7832
mp 207 7827 7833
mp 132 1523 7834
intro 7835
gen 7836
mp 749 1523 7837
intro 7838
dne 7839
intro 7840
intro 7841
gen 7842
gen 7843
mp 754 7788 7844
intro 7845
imp 393 298
imp 259 7847
all 7848
+ 394 17
+ 7850 1
= 7851 5
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 7849 7856
imp 7857 89
imp 7858 89
imp 259 7859
imp 7860 89
imp 7861 89
all 7862
+ 542 127
+ 7864 1
= 7865 5
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 301 7870
imp 7871 89
imp 7872 89
imp 259 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
spec 311 128 1523
spec 7878 5 7879
* 593 5
s 7881
= 592 7882
imp 7883 89
all 7884
imp 7885 89
* 1 7882
+ 7887 142
= 17 7888
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
imp 7886 7893
imp 7894 89
imp 1415 355
imp 2728 7896
all 7897
all 7898
imp 7899 89
imp 7895 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 729 680
imp 713 7909
all 7910
all 7911
imp 7912 89
all 7913
imp 1611 298
imp 259 7915
all 7916
imp 1415 680
imp 2728 7918
all 7919
all 7920
imp 7921 89
all 7922
imp 7923 89
imp 2774 7924
imp 7917 7925
imp 259 7926
imp 1374 680
imp 541 7928
all 7929
all 7930
imp 7931 89
all 7932
imp 7933 89
imp 2824 7934
imp 301 7935
imp 259 7936
all 7937
= 1574 551
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 548 7943
imp 7944 89
imp 7945 680
imp 541 7946
all 7947
all 7948
imp 7949 89
all 7950
imp 7951 89
imp 2952 7952
imp 301 7953
imp 259 7954
all 7955
all 7956
spec 693 142 1523
spec 7957 127 7958
spec 7938 17 7959
spec 7927 1 7960
mp 259 7961 1523
mp 7849 7962 1523
= 2708 7850
imp 7964 89
all 7965
imp 7966 89
= 2766 7864
imp 7968 89
all 7969
imp 7970 89
imp 7869 2774
imp 7971 7972
= 2820 17
imp 7974 89
all 7975
imp 7976 89
imp 123 2824
imp 7977 7978
all 7979
spec 140 142 1523
spec 7980 6971 7981
spec 7973 1 7982
= 6971 6971
spec 7965 5 1523
refl 6971
law 7986
mp 7984 7985 7987
intro 7988
mp 7967 7983 7989
mp 7855 7990 1523
mp 2763 7963 7991
* 2370 5
s 7993
= 2543 7994
imp 7995 89
all 7996
imp 7997 89
* 1 7994
+ 7999 394
= 17 8000
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 7998 8005
imp 8006 89
imp 1374 355
imp 2865 8008
all 8009
all 8010
imp 8011 89
imp 8007 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
* 593 127
s 8021
= 592 8022
imp 8023 89
all 8024
imp 8025 89
* 1 8022
+ 8027 142
= 5 8028
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 8026 8033
imp 8034 89
= 142 1271
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 1269 8040
imp 8041 89
= 127 1271
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 1269 8047
imp 8048 89
imp 8042 8049
imp 2728 8050
all 8051
all 8052
imp 8053 89
imp 8035 8054
imp 8055 89
imp 8056 89
all 8057
imp 1611 446
imp 259 8059
all 8060
imp 5414 527
imp 259 8062
all 8063
* 2370 142
s 8065
= 184 8066
imp 8067 89
all 8068
imp 8069 89
* 1 8066
+ 8071 17
= 5 8072
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
imp 8070 8077
imp 8078 89
= 394 551
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
imp 548 8084
imp 8085 89
imp 8086 565
imp 2865 8087
all 8088
all 8089
imp 8090 89
imp 8079 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 294 8096
imp 8064 8097
imp 523 8098
imp 294 398
imp 259 8100
all 8101
= 184 414
imp 8103 89
all 8104
imp 8105 89
* 1 414
+ 8107 17
= 5 8108
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
imp 8106 8113
imp 8114 89
= 542 722
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
imp 719 8120
imp 8121 89
= 127 722
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
imp 719 8127
imp 8128 89
imp 8122 8129
imp 541 8130
all 8131
all 8132
imp 8133 89
imp 8115 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
imp 393 8139
imp 8102 8140
imp 389 8141
all 8142
spec 581 1 1523
spec 580 5 8144
spec 8143 127 8145
spec 8099 17 8146
mp 255 8147 1523
mp 8061 8148 1523
= 7865 17
imp 8150 89
all 8151
imp 8152 89
= 128 7864
imp 8154 89
all 8155
imp 8156 89
+ 549 142
= 143 8158
imp 8159 89
all 8160
imp 8161 89
+ 8158 1
= 8163 5
imp 8164 89
all 8165
imp 8166 89
imp 8167 665
imp 8162 8168
spec 7809 7850 7810
spec 8169 5 8170
+ 17 394
= 8172 7850
spec 8155 394 1523
spec 6626 394 6627
mp 8173 8174 8175
intro 8176
mp 8157 8171 8177
mp 8153 8178 1523
mp 132 8149 8179
* 2792 5
s 8181
= 2595 8182
imp 8183 89
all 8184
imp 8185 89
* 1 8182
+ 8187 542
= 17 8188
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 8186 8193
imp 8194 89
imp 1583 355
imp 2913 8196
all 8197
all 8198
imp 8199 89
imp 8195 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
spec 8206 1 1523
imp 1415 8049
imp 2728 8210
all 8211
all 8212
imp 8213 89
imp 8035 8214
imp 8215 89
spec 8015 17 1523
mp 8035 1523 1523
= 394 2297
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 2296 8223
imp 8224 89
= 142 2297
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
imp 2296 8230
imp 8231 89
imp 8225 8232
imp 5206 8233
= 394 722
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
imp 719 8239
imp 8240 89
imp 8122 8241
imp 2913 8242
all 8243
spec 8244 5 1523
spec 8234 1 8245
mp 2728 8246 1523
imp 1474 8225
imp 5206 8248
imp 1583 8122
imp 2913 8250
all 8251
spec 8252 5 1523
spec 8249 1 8253
mp 2728 8254 1523
mp 1415 8255 1523
mp 8042 8247 8256
intro 8257
intro 8258
gen 8259
gen 8260
mp 8213 8218 8261
intro 8262
mp 8216 8217 8263
intro 8264
mp 8017 8209 8265
intro 8266
intro 8267
mp 8053 1523 1523
intro 8269
intro 8270
mp 8055 1523 8271
intro 8272
dne 8273
mp 8053 8268 8274
intro 8275
intro 8218
intro 8277
mp 8055 1523 8278
intro 8279
dne 8280
mp 8035 8276 8281
intro 8282
mp 8056 8283 1523
mp 8208 1523 8284
intro 8285
gen 8286
mp 8058 8180 8287
intro 8288
dne 8289
mp 8020 1523 8290
intro 8291
gen 8292
mp 7914 7992 8293
intro 8294
dne 8295
intro 8296
mp 7855 1523 1523
intro 8298
intro 8299
mp 7857 1523 8300
intro 8301
dne 8302
mp 7855 8297 8303
intro 8304
mp 7849 1523 1523
intro 8306
intro 8307
mp 7857 1523 8308
intro 8309
dne 8310
mp 7849 8305 8311
intro 8312
mp 7858 1523 1523
intro 8314
intro 8315
mp 7860 1523 8316
intro 8317
dne 8318
mp 7858 8313 8319
intro 8320
mp 259 1523 1523
intro 8322
intro 8323
mp 7860 1523 8324
intro 8325
dne 8326
mp 259 8321 8327
intro 8328
mp 7861 8329 1523
mp 7908 1523 8330
intro 8331
gen 8332
mp 7863 7880 8333
intro 8334
dne 8335
gen 8336
gen 8337
gen 8338
gen 8339
mp 746 7846 8340
intro 8341
imp 729 8049
imp 1091 8343
all 8344
all 8345
imp 8346 89
all 8347
imp 8348 89
imp 294 8349
all 8350
spec 8350 5 1523
mp 4378 8352 4396
intro 8353
imp 2080 8343
all 8355
all 8356
imp 8357 89
all 8358
imp 8359 89
imp 453 8360
imp 8350 8361
all 8362
imp 2113 681
all 8364
all 8365
imp 8366 89
all 8367
imp 8368 89
imp 2251 8369
ind 8350
= 0 348
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
imp 337 8376
imp 8377 89
imp 1278 8378
imp 2113 8379
all 8380
all 8381
spec 8367 0 1523
mp 8382 8383 2285
intro 8384
intro 8385
mp 8370 8371 8386
mp 294 1523 1523
imp 1415 565
imp 2335 8389
all 8390
all 8391
imp 8392 89
all 8393
imp 8394 89
= 1322 348
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 337 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
all 8405
spec 365 394 1523
spec 8406 142 8407
spec 1263 5 8408
imp 1374 8129
imp 2374 8410
all 8411
all 8412
imp 8413 89
all 8414
imp 8415 89
= 184 1540
imp 8417 89
all 8418
imp 8419 89
+ 1545 17
= 5 8421
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
imp 8420 8426
imp 8427 89
imp 8241 8129
imp 713 8429
all 8430
all 8431
imp 8432 89
imp 8428 8433
imp 8434 89
imp 8435 89
all 8436
imp 1611 1158
imp 259 8438
all 8439
* 593 542
s 8441
= 184 8442
imp 8443 89
all 8444
imp 8445 89
* 1 8442
+ 8447 17
= 5 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 8446 8453
imp 8454 89
= 542 1408
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
imp 1406 8460
imp 8461 89
= 127 1408
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
imp 1406 8467
imp 8468 89
imp 8462 8469
imp 2728 8470
all 8471
all 8472
imp 8473 89
imp 8455 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
imp 1611 8479
imp 8440 8480
imp 4550 8481
imp 294 1587
imp 259 8483
all 8484
= 5 1452
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
imp 1450 8490
imp 8491 89
= 549 1367
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 1364 8497
imp 8498 89
= 127 1367
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
imp 1364 8504
imp 8505 89
imp 8499 8506
imp 541 8507
all 8508
all 8509
imp 8510 89
imp 8492 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 5414 8516
imp 8485 8517
imp 4579 8518
all 8519
= 720 551
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
imp 548 8525
imp 8526 89
imp 8527 565
imp 541 8528
all 8529
all 8530
imp 8531 89
imp 537 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 294 8537
imp 530 8538
imp 523 8539
all 8540
all 8541
spec 581 5 1523
spec 8542 127 8543
spec 8520 17 8544
spec 8482 1 8545
mp 389 8546 1523
= 8 549
imp 8548 89
all 8549
imp 8550 89
imp 8551 1158
imp 259 8552
spec 8553 1 1523
mp 259 8554 1523
imp 2763 123
imp 1567 8556
spec 140 1 1523
spec 139 127 8558
spec 8557 394 8559
mp 393 8560 1523
mp 2707 8561 1523
mp 5414 8555 8562
intro 8563
intro 8564
gen 8565
mp 401 8547 8566
= 2820 142
imp 8568 89
all 8569
imp 8570 89
= 25 720
imp 8572 89
all 8573
imp 8574 89
imp 2952 123
imp 8575 8576
spec 139 542 8558
spec 8577 127 8578
= 7 2525
imp 8580 89
all 8581
imp 8582 89
+ 2530 5
= 720 8584
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 8583 8589
imp 8590 89
= 8 720
imp 8592 89
all 8593
imp 8594 89
imp 8591 8595
= 8 1322
imp 8597 89
all 8598
imp 8599 89
imp 1415 8600
all 8601
= 1365 348
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
imp 337 8607
imp 8608 89
= 8 1365
imp 8610 89
all 8611
imp 8612 89
imp 8609 8613
all 8614
all 8615
spec 586 542 1523
spec 8616 394 8617
spec 8602 17 8618
spec 8596 1 8619
mp 2304 8620 1523
mp 8551 8579 8621
mp 8571 8622 1523
mp 393 8567 8623
= 184 2792
imp 8625 89
all 8626
imp 8627 89
imp 1583 8469
imp 8628 8629
all 8630
all 8631
imp 8632 89
all 8633
imp 8634 89
spec 8633 1 1523
= 542 1324
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
imp 1321 8641
imp 8642 89
= 142 1324
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
imp 1321 8648
imp 8649 89
imp 8643 8650
imp 1632 8651
= 394 1367
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 1364 8657
imp 8658 89
imp 8499 8659
imp 2865 8660
all 8661
spec 8662 5 1523
spec 8652 1 8663
mp 713 8664 1523
imp 1659 8643
imp 1632 8666
imp 1700 8499
imp 2865 8668
all 8669
spec 8670 5 1523
spec 8667 1 8671
mp 713 8672 1523
mp 1374 8673 1523
mp 8241 8665 8674
intro 8675
mp 713 8676 3319
mp 8129 1523 8677
intro 8678
* 6 720
s 8680
= 184 8681
imp 8682 89
all 8683
imp 8684 89
* 1 8681
+ 8686 17
= 142 8687
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
imp 8685 8692
imp 8693 89
subst 832 5 394 1523 4073
= 7 2601
imp 8696 89
all 8697
imp 8698 89
+ 2606 5
= 1365 8700
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 8699 8705
imp 8706 89
* 2792 720
s 8708
= 7 8709
imp 8710 89
all 8711
imp 8712 89
* 1 8709
+ 8714 5
= 142 8715
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
imp 8713 8720
imp 8721 89
imp 2909 7209
imp 3171 8723
= 7 3210
imp 8725 89
all 8726
imp 8727 89
+ 3215 5
= 1691 8729
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
imp 8728 8734
imp 8735 89
imp 8736 119
imp 3223 8737
all 8738
spec 3118 394 3139
spec 8739 127 8740
spec 8724 1 8741
mp 2886 8742 1523
mp 8707 8743 1523
subst 8722 127 1 8744 1523
intro 8745
* 6 1365
s 8747
= 184 8748
imp 8749 89
all 8750
imp 8751 89
* 1 8748
+ 8753 17
= 1574 8754
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
imp 8752 8759
imp 8760 89
refl 394
law 8762
subst 4995 394 5 8695 8763
subst 8761 5 394 8764 1523
mp 8707 8746 8765
subst 8694 394 5 8695 8766
mp 8129 1523 8767
intro 8768
mp 2860 8679 8769
intro 8770
dne 8771
intro 8772
intro 8773
gen 8774
gen 8775
mp 8413 8636 8776
intro 8777
intro 8778
mp 8432 1523 1523
intro 8780
intro 8781
mp 8434 1523 8782
intro 8783
dne 8784
mp 8432 8779 8785
intro 8786
mp 8428 1523 1523
intro 8788
intro 8789
mp 8434 1523 8790
intro 8791
dne 8792
mp 8428 8787 8793
intro 8794
mp 8435 8795 1523
mp 8635 1523 8796
intro 8797
gen 8798
mp 8437 8624 8799
intro 8800
dne 8801
mp 8416 1523 8802
intro 8803
gen 8804
mp 2306 8409 8805
intro 8806
dne 8807
mp 8395 1523 8808
intro 8809
gen 8810
mp 8348 8388 8811
intro 8812
dne 8813
intro 8814
imp 201 123
imp 2311 8816
spec 139 208 8558
spec 8817 17 8818
spec 117 1 1523
mp 117 8819 8820
mp 453 8821 1523
mp 294 8815 8822
intro 8823
intro 8824
gen 8825
mp 8363 8387 8826
mp 8351 8354 8827
intro 8828
intro 8829
intro 8830
gen 8831
gen 8832
gen 8833
gen 8834
mp 694 8342 8835
intro 8836
+ 500 5
= 8838 394
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 646 8843
imp 8844 89
+ 500 17
= 8846 394
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
imp 490 8851
imp 8852 89
= 695 1540
imp 8854 89
all 8855
imp 8856 89
* 1540 1
+ 8858 127
= 8859 542
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 8857 8864
imp 8865 89
+ 8858 5
= 8867 542
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
imp 1544 8872
imp 8873 89
imp 8874 1048
imp 8866 8875
* 8442 1
+ 8877 17
= 8878 549
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
imp 8446 8883
imp 8884 89
= 7 8442
imp 8886 89
all 8887
imp 8888 89
+ 8877 5
= 8890 549
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
imp 8889 8895
imp 8896 89
imp 8897 119
imp 8885 8898
all 8899
= 617 720
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 616 8905
imp 8906 89
= 319 720
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 317 8912
imp 8913 89
imp 8914 119
imp 8907 8915
all 8916
all 8917
spec 636 142 1523
spec 8918 332 8919
spec 8900 5 8920
spec 8876 1 8921
imp 1553 8874
* 544 1
+ 8924 5
= 8925 549
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
imp 548 8930
imp 8931 89
imp 558 8932
all 8933
= 720 348
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 337 8939
imp 8940 89
= 339 720
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
imp 337 8946
imp 8947 89
imp 8941 8948
all 8949
all 8950
spec 641 142 1523
spec 8951 127 8952
spec 8934 17 8953
spec 8923 5 8954
mp 499 8955 1523
mp 8853 8922 8956
spec 8923 1 8954
mp 654 8958 1523
mp 8845 8957 8959
intro 8960
intro 8961
gen 8962
gen 8963
gen 8964
gen 8965
gen 8966
mp 661 8837 8967
intro 8968
mp 337 1523 1523
intro 8970
intro 8971
mp 354 1523 8972
intro 8973
dne 8974
mp 337 1523 8975
mp 352 1523 1523
intro 8977
intro 8978
mp 354 1523 8979
intro 8980
dne 8981
spec 8848 1 1523
* 458 5
+ 8984 17
= 8985 1
subst 4968 142 348 1523 5544
= 8985 42
= 500 491
spec 66 333 1523
spec 8989 1 8990
refl 339
law 8992
subst 8988 338 347 8991 8993
subst 8986 348 142 8987 8994
mp 340 8983 8995
intro 8996
mp 8850 1523 8997
intro 8998
gen 8999
mp 351 8982 9000
intro 9001
dne 9002
mp 343 8976 9003
intro 9004
intro 9005
gen 9006
gen 9007
gen 9008
gen 9009
mp 642 8969 9010
intro 9011
imp 603 89
all 9013
= 127 17
+ 598 17
= 599 9016
= 5530 6625
= 142 127
imp 9018 9019
spec 5536 17 5537
spec 9020 598 9021
* 593 17
+ 9023 142
= 9024 1
= 542 1
* 593 1
+ 9027 127
+ 9023 127
= 9028 9029
= 695 593
imp 9031 89
all 9032
imp 9033 89
= 592 2370
imp 9035 89
all 9036
imp 9037 89
+ 7881 127
= 9039 542
+ 9027 142
= 9041 542
imp 9042 219
imp 9040 9043
imp 9038 9044
= 2543 2792
imp 9046 89
all 9047
imp 9048 89
+ 7993 142
= 9050 549
* 2370 1
+ 9052 394
= 9053 549
imp 9054 219
imp 9051 9055
imp 9049 9056
all 9057
= 2595 2799
imp 9059 89
all 9060
imp 9061 89
+ 8181 394
= 9063 720
* 2792 1
+ 9065 17
= 9066 720
imp 9067 219
imp 9064 9068
imp 9062 9069
all 9070
all 9071
s 1322
= 592 9073
imp 9074 89
all 9075
imp 9076 89
* 2799 5
+ 9078 127
= 9079 1322
* 2799 1
+ 9081 17
= 9082 1322
imp 9083 219
imp 9080 9084
imp 9077 9085
all 9086
all 9087
all 9088
all 5465
spec 611 394 1523
spec 9090 142 9091
spec 9089 17 9092
spec 9072 127 9093
spec 9058 1 9094
spec 9045 5 9095
mp 9034 9096 1523
mp 603 9097 1523
mp 600 9098 1523
mp 123 7723 9099
= 2543 2370
imp 9101 89
all 9102
imp 9103 89
= 9024 542
= 9028 542
imp 9106 294
imp 9105 9107
imp 9104 9108
= 2595 2792
imp 9110 89
all 9111
imp 9112 89
+ 7993 394
= 9114 549
+ 9052 142
= 9116 549
imp 9117 219
imp 9115 9118
imp 9113 9119
all 9120
= 2937 2799
imp 9122 89
all 9123
imp 9124 89
+ 8181 542
= 9126 720
imp 9127 9068
imp 9125 9128
all 9129
all 9130
spec 9089 127 9092
spec 9131 17 9132
spec 9121 5 9133
spec 9109 1 9134
mp 597 9135 1523
mp 600 9136 1523
mp 603 9137 1523
mp 219 9100 9138
subst 832 5 1 9139 4073
subst 2126 1 5 9140 2223
refl 9016
law 9142
subst 9030 5 1 9141 9143
= 1 9039
refl 602
law 9146
subst 9145 602 394 1523 9147
subst 9026 602 9016 9144 9148
subst 9025 394 9016 9149 1523
mp 9017 9022 9150
mp 9015 1523 9151
intro 9152
gen 9153
mp 9014 1523 9154
intro 9155
dne 9156
mp 37 1523 9157
intro 9158
gen 9159
mp 620 1523 9160
intro 9161
dne 9162
intro 9163
mp 628 1523 1523
intro 9165
intro 9166
mp 630 1523 9167
intro 9168
dne 9169
mp 628 9164 9170
intro 9171
mp 317 1523 1523
intro 9173
intro 9174
mp 630 1523 9175
intro 9176
dne 9177
mp 317 9172 9178
intro 9179
mp 631 9180 1523
intro 9181
mp 621 1523 1523
intro 9183
intro 9184
mp 623 1523 9185
intro 9186
dne 9187
mp 621 9182 9188
intro 9189
intro 7631
intro 9191
mp 623 1523 9192
intro 9193
dne 9194
mp 616 9190 9195
intro 9196
mp 624 9197 1523
intro 9198
intro 9199
gen 9200
gen 9201
gen 9202
gen 9203
mp 637 9012 9204
intro 9205
s 9024
+ 9207 1
= 9208 9024
imp 9209 89
all 9210
imp 9211 89
spec 196 599 1523
+ 9039 1
= 9214 9024
imp 9215 89
all 9216
imp 9217 89
= 9208 9039
imp 9219 89
all 9220
imp 9221 89
* 2370 127
+ 9223 394
s 9224
+ 9225 1
* 2370 17
+ 9227 142
= 9226 9228
imp 9229 89
all 9230
imp 9231 89
+ 9228 1
= 9233 5
imp 9234 89
all 9235
imp 9236 89
= 9226 5
imp 9238 89
all 9239
imp 9240 89
imp 9237 9241
imp 9232 9242
* 2792 142
+ 9244 542
s 9245
+ 9246 1
= 9247 17
imp 9248 89
all 9249
imp 9250 89
= 9247 5
imp 9252 89
all 9253
imp 9254 89
imp 123 9255
imp 9251 9256
all 9257
s 599
spec 140 9259 1523
spec 9258 602 9260
spec 9243 599 9261
+ 9023 593
+ 9263 1
= 9264 9039
imp 9265 89
all 9266
imp 9267 89
= 9208 9263
imp 9269 89
all 9270
imp 9271 89
+ 9223 2370
= 9226 9273
imp 9274 89
all 9275
imp 9276 89
+ 9273 1
= 9278 5
imp 9279 89
all 9280
imp 9281 89
imp 9282 9241
imp 9277 9283
+ 598 591
spec 9258 9285 9260
spec 9284 602 9286
+ 9023 591
+ 9288 1
= 9289 9263
imp 9290 89
all 9291
imp 9292 89
= 9208 9288
imp 9294 89
all 9295
imp 9296 89
+ 9223 593
= 9226 9298
imp 9299 89
all 9300
imp 9301 89
+ 9298 1
= 9303 5
imp 9304 89
all 9305
imp 9306 89
imp 9307 9241
imp 9302 9308
+ 598 313
spec 9258 9310 9260
spec 9309 9285 9311
= 9259 9310
= 9207 1
imp 9314 9241
spec 125 9259 1523
spec 9315 9310 9316
= 1 9288
addS 598 127
law 9319
refl 9310
law 9321
subst 9318 9310 9259 9320 9322
mp 9313 9317 9323
mp 9297 9312 9324
+ 9023 1
= 9326 9023
imp 9327 89
all 9328
imp 9329 89
+ 9223 1
= 9331 9223
imp 9332 89
all 9333
imp 9334 89
+ 9223 5
= 9303 9336
imp 9337 89
all 9338
imp 9339 89
imp 2759 9340
imp 9335 9341
+ 9244 1
= 9343 9244
imp 9344 89
all 9345
imp 9346 89
+ 9244 17
+ 9348 1
+ 9244 5
= 9349 9350
imp 9351 89
all 9352
imp 9353 89
imp 123 9354
imp 9347 9355
all 9356
* 2799 394
+ 9358 1
= 9359 127
imp 9360 89
all 9361
imp 9362 89
+ 9358 17
+ 9364 1
= 9365 150
imp 9366 89
all 9367
imp 9368 89
imp 123 9369
imp 9363 9370
all 9371
all 9372
spec 159 598 1523
spec 9373 598 9374
spec 9357 313 9375
spec 9342 591 9376
spec 107 598 1523
mp 9330 9377 9378
mp 597 9379 1523
mp 9293 9325 9380
mp 9272 9287 9381
+ 7881 1
= 9383 9039
imp 9384 89
all 9385
imp 9386 89
= 9264 7881
imp 9388 89
all 9389
imp 9390 89
= 9278 9227
imp 9392 89
all 9393
imp 9394 89
+ 9227 1
= 9396 5
imp 9397 89
all 9398
imp 9399 89
imp 9400 9282
imp 9395 9401
+ 9244 2792
+ 9403 1
= 9404 17
imp 9405 89
all 9406
imp 9407 89
= 9404 5
imp 9409 89
all 9410
imp 9411 89
imp 123 9412
imp 9408 9413
all 9414
spec 140 9285 1523
spec 9415 601 9416
spec 9402 602 9417
* 593 183
+ 9419 1
= 9420 7881
imp 9421 89
all 9422
imp 9423 89
= 9264 9419
imp 9425 89
all 9426
imp 9427 89
* 2370 313
= 9278 9429
imp 9430 89
all 9431
imp 9432 89
+ 9429 1
= 9434 5
imp 9435 89
all 9436
imp 9437 89
imp 9438 9282
imp 9433 9439
* 591 6
spec 9415 9441 9416
spec 9440 601 9442
= 9285 9441
= 9263 1
imp 9445 9282
spec 125 9285 1523
spec 9446 9441 9447
= 1 9419
mulS 591 5
law 9450
refl 9441
law 9452
subst 9449 9441 9285 9451 9453
mp 9444 9448 9454
mp 9428 9443 9455
= 2595 2370
imp 9457 89
all 9458
imp 9459 89
= 9434 7993
imp 9461 89
all 9462
imp 9463 89
imp 2259 9464
imp 9460 9465
= 2937 2792
imp 9467 89
all 9468
imp 9469 89
* 2792 17
+ 9471 1
= 9472 8181
imp 9473 89
all 9474
imp 9475 89
imp 123 9476
imp 9470 9477
all 9478
= 3204 127
imp 9480 89
all 9481
imp 9482 89
* 2799 17
+ 9484 1
= 9485 163
imp 9486 89
all 9487
imp 9488 89
imp 123 9489
imp 9483 9490
all 9491
all 9492
spec 172 591 1523
spec 9493 591 9494
spec 9479 6 9495
spec 9466 1 9496
spec 107 591 1523
mp 2847 9497 9498
mp 201 9499 1523
mp 9424 9456 9500
mp 9391 9418 9501
= 602 602
spec 9385 17 1523
mp 9503 9504 9147
intro 9505
mp 9387 9502 9506
mp 9268 9382 9507
mp 9222 9262 9508
= 602 599
= 9039 1
imp 9511 9237
spec 125 602 1523
spec 9512 599 9513
= 1 9024
refl 599
law 9516
subst 9515 599 394 1523 9517
subst 9511 394 599 9518 1523
mp 9510 9514 9519
mp 9218 9509 9520
mp 9212 9213 9521
intro 9522
imp 219 89
spec 589 1 1523
spec 588 5 9525
mp 9524 9526 1523
mp 201 9523 9527
intro 9528
dne 9529
intro 9530
intro 9531
intro 9532
gen 9533
gen 9534
gen 9535
gen 9536
gen 9537
gen 9538
mp 612 9206 9539
intro 9540
imp 2126 89
spec 225 1 1523
spec 224 5 9543
mp 219 9544 7340
imp 1048 136
spec 125 5 1523
spec 9546 1 9547
subst 2126 1 5 1523 2223
mp 119 9548 9549
mp 123 1523 9550
intro 9551
mp 9542 9545 9552
intro 9553
gen 9554
gen 9555
mp 590 9541 9556
intro 9557
+ 5 347
= 9559 142
spec 1565 347 1523
* 5 458
+ 17 9562
= 9563 1
spec 5028 347 5029
subst 9564 348 142 8987 9565
mp 9560 9561 9566
intro 9567
mp 1567 1523 9568
intro 9569
gen 9570
mp 351 8982 9571
intro 9572
dne 9573
intro 9574
gen 9575
gen 9576
gen 9577
gen 9578
mp 587 9558 9579
intro 9580
s 5489
* 9582 1
* 1540 17
s 9584
= 9583 9585
imp 9586 89
all 9587
imp 9588 89
imp 1000 9589
all 9590
imp 9591 89
all 9592
imp 219 398
imp 259 9594
all 9595
* 6 542
s 9597
* 9598 1
* 1302 17
s 9600
= 9599 9601
imp 9602 89
all 9603
imp 9604 89
imp 453 9605
all 9606
imp 9607 89
all 9608
imp 9609 89
imp 9596 9610
imp 389 9611
spec 472 17 1523
spec 9612 5 9613
mp 523 9614 1523
mp 530 9615 1523
+ 1545 127
= 5 9617
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
imp 8857 9622
imp 9623 89
imp 729 8129
imp 713 9625
all 9626
all 9627
imp 9628 89
imp 9624 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
s 8984
* 457 394
+ 9636 17
* 9635 9637
+ 394 9638
= 9639 492
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
imp 490 9644
imp 9645 89
* 8442 127
s 9647
* 8441 549
+ 9649 142
* 9648 9650
+ 549 9651
= 9652 551
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
imp 548 9657
imp 9658 89
imp 558 9659
imp 541 9660
all 9661
all 9662
imp 9663 89
imp 9646 9664
imp 9665 89
s 338
* 332 142
+ 9668 5
* 9667 9669
+ 142 9670
spec 9632 9671 1523
= 25 457
imp 9673 89
all 9674
imp 9675 89
imp 136 3313
spec 190 5 1523
spec 9677 332 9678
= 143 457
imp 9680 89
all 9681
imp 9682 89
imp 2763 136
imp 5406 9684
spec 2324 127 2325
spec 9685 332 9686
mp 1358 9687 1523
+ 1426 1
= 9689 457
imp 9690 89
all 9691
imp 9692 89
= 143 1426
imp 9694 89
all 9695
imp 9696 89
= 2708 1614
imp 9698 89
all 9699
imp 9700 89
+ 1614 1
= 9702 5
imp 9703 89
all 9704
imp 9705 89
imp 9706 2763
imp 9701 9707
spec 2777 1286 2778
spec 9708 332 9709
= 127 1286
spec 7210 1286 7211
= 1 1426
spec 56 127 1523
refl 1286
law 9715
subst 9713 1286 127 9714 9716
mp 9711 9712 9717
mp 9697 9710 9718
= 9702 598
imp 9720 89
all 9721
imp 9722 89
imp 2763 9723
imp 5362 9724
= 246 593
imp 9726 89
all 9727
imp 9728 89
* 51 17
+ 9730 1
= 9731 7881
imp 9732 89
all 9733
imp 9734 89
imp 123 9735
imp 9729 9736
all 9737
= 9731 163
imp 9739 89
all 9740
imp 9741 89
imp 123 9742
imp 523 9743
all 9744
all 9745
spec 172 51 1523
spec 9746 183 9747
spec 9738 127 9748
spec 9725 127 9749
spec 250 17 1523
mp 5358 9750 9751
spec 107 127 1523
mp 1538 9752 9753
mp 9693 9719 9754
mp 9683 9688 9755
mp 9676 9679 9756
mp 490 1523 9757
* 1 9669
+ 9759 142
* 9760 333
+ 9761 5
= 9671 9762
spec 9641 9760 1523
s 500
* 9765 9637
+ 394 9766
* 1 9637
+ 9768 394
* 9769 458
+ 9770 17
= 9767 9771
s 8858
* 1539 542
+ 9774 5
* 9773 9775
+ 542 9776
* 1 9775
+ 9778 542
* 9779 1540
+ 9780 5
= 9777 9781
all 9782
s 8877
* 8441 17
+ 9785 5
* 9784 9786
+ 17 9787
* 1 9786
+ 9789 17
* 9790 8442
+ 9791 5
= 9788 9792
all 9793
all 9794
spec 485 332 1523
spec 9795 142 9796
spec 9783 5 9797
spec 9772 1 9798
mp 9763 9764 9799
intro 9800
mp 9643 9758 9801
intro 9802
mp 9646 1523 9803
= 8924 9651
imp 9805 89
all 9806
imp 9807 89
* 1446 1
= 9809 5
imp 9810 89
all 9811
imp 9812 89
+ 720 5
= 9814 1452
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
imp 1450 9819
imp 9820 89
imp 9813 9821
imp 1459 9822
+ 9774 127
* 9585 9824
* 591 720
s 9826
= 184 9827
imp 9828 89
all 9829
imp 9830 89
* 1 9827
+ 9832 17
= 1322 9833
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
imp 9831 9838
imp 9839 89
* 9827 1
= 9841 5
imp 9842 89
all 9843
imp 9844 89
+ 1322 5
= 9846 9833
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 9831 9851
imp 9852 89
imp 9845 9853
imp 9840 9854
all 9855
* 1461 1
= 9857 5
imp 9858 89
all 9859
imp 9860 89
+ 1365 5
= 9862 1744
imp 9863 89
all 9864
imp 9865 89
imp 9866 89
imp 1743 9867
imp 9868 89
imp 9861 9869
imp 1751 9870
all 9871
all 9872
= 1574 492
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
imp 490 9878
imp 9879 89
+ 1574 5
= 9881 492
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
imp 490 9886
imp 9887 89
imp 504 9888
imp 9880 9889
all 9890
all 9891
all 9892
spec 518 542 1523
spec 9893 394 9894
spec 9873 5 9895
spec 9856 1 9896
spec 9823 9825 9897
mp 558 9898 1523
= 8924 9648
imp 9900 89
all 9901
imp 9902 89
* 2370 549
s 9904
* 9905 142
s 9906
= 9809 9907
imp 9908 89
all 9909
imp 9910 89
* 9907 5
= 9809 9912
imp 9913 89
all 9914
imp 9915 89
imp 9911 9916
= 9841 17
imp 9918 89
all 9919
imp 9920 89
= 9841 69
imp 9922 89
all 9923
imp 9924 89
imp 9921 9925
all 9926
spec 279 9582 1523
spec 9927 9585 9928
spec 9917 9824 9929
* 6 549
s 9931
* 9932 1
= 9933 9907
imp 9934 89
all 9935
imp 9936 89
imp 2366 9937
spec 9938 5 1523
mp 541 9939 1523
mp 9903 9930 9940
mp 9808 9899 9941
intro 9942
intro 9943
gen 9944
gen 9945
mp 9663 9804 9946
intro 9947
mp 9666 9672 9948
intro 9949
mp 9634 1523 9950
intro 9951
gen 9952
mp 9593 9616 9953
intro 9954
dne 9955
intro 9956
intro 9957
intro 9958
gen 9959
gen 9960
gen 9961
gen 9962
mp 582 9581 9963
intro 9964
mp 490 1523 1523
intro 9966
intro 9967
mp 498 1523 9968
intro 9969
dne 9970
mp 490 1523 9971
mp 496 1523 1523
intro 9973
intro 9974
mp 498 1523 9975
intro 9976
dne 9977
+ 542 17
= 9979 9617
imp 9980 89
all 9981
imp 9982 89
= 8858 17
imp 9984 89
all 9985
+ 549 127
+ 8447 142
= 9987 9988
imp 9989 89
all 9990
imp 9991 89
* 8 1540
+ 9993 127
= 9979 9994
spec 9990 8 1523
* 18 8442
+ 9997 142
= 6625 9998
* 5 1540
+ 10000 127
= 1 549
refl 542
law 10003
subst 10002 542 10001 1523 10004
* 17 8442
+ 10006 142
+ 10007 1
= 10008 9998
* 8442 5
= 1 10010
refl 8858
law 10012
subst 10011 8858 17 1523 10013
subst 812 17 8858 10014 2678
+ 10007 10010
= 10016 1
* 1 3888
* 5 3888
* 5 394
+ 10020 127
+ 10019 10021
+ 5 10022
+ 4126 10023
+ 10018 10024
+ 1 10025
= 1 9998
= 9998 1
+ 10019 10020
+ 5 10029
+ 4126 10030
+ 10018 10031
+ 1 10032
+ 10033 127
* 5 3954
* 17 3954
+ 10036 6201
+ 17 10037
+ 6341 10038
+ 10035 10039
+ 5 10040
+ 10041 142
= 10042 1
+ 10032 127
+ 1 10044
+ 10040 142
+ 5 10046
= 10047 8
= 10046 1
+ 10031 127
+ 10018 10050
+ 10039 142
+ 10035 10052
+ 10035 1
= 10053 10054
= 10052 1
+ 10030 127
+ 4126 10057
+ 10038 142
+ 6341 10059
+ 6341 1
= 10060 10061
= 10059 1
+ 10029 127
+ 5 10064
+ 10037 142
+ 17 10066
= 10067 25
+ 10037 1
+ 6201 1
+ 10036 10070
= 10069 10071
* 542 549
* 127 10073
+ 10074 5
+ 10075 1
+ 10074 8
= 10076 10077
all 10078
spec 23 10019 1523
spec 10079 10020 10080
spec 10072 127 10081
refl 10065
law 10083
subst 10068 10064 10022 10082 10084
+ 10038 1
+ 17 10069
= 10086 10087
+ 127 8
= 174 10089
all 10090
spec 23 5 1523
spec 10091 10029 10092
spec 10088 127 10093
subst 10063 10065 10023 10085 10094
refl 10058
law 10096
subst 10062 10057 10023 10095 10097
+ 10039 1
+ 6341 10086
= 10099 10100
+ 6343 5
+ 10102 1
+ 6343 8
= 10103 10104
all 10105
spec 23 4126 1523
spec 10106 10030 10107
spec 10101 127 10108
subst 10056 10058 10024 10098 10109
refl 10051
law 10111
subst 10055 10050 10024 10110 10112
+ 10040 1
+ 10035 10099
= 10114 10115
* 17 10073
+ 10117 5
+ 10118 1
+ 10117 8
= 10119 10120
all 10121
spec 23 10018 1523
spec 10122 10031 10123
spec 10116 127 10124
subst 10049 10051 10025 10113 10125
refl 10045
law 10127
subst 10048 10044 10025 10126 10128
+ 10041 1
+ 5 10114
= 10130 10131
spec 23 1 1523
spec 22 10032 10133
spec 10132 127 10134
subst 10043 10045 10026 10129 10135
= 9998 5530
= 9997 1
+ 3888 394
+ 51 10139
* 13 10140
+ 3954 542
+ 51 10142
* 7043 10143
= 10144 1
+ 10018 4126
+ 1 10146
+ 10147 10030
+ 10035 6341
+ 5 10149
+ 10150 10038
= 10151 1
+ 10146 10030
+ 1 10153
+ 10149 10038
+ 5 10155
= 10156 8
+ 10149 1
+ 10035 10061
= 10158 10159
spec 10122 4126 10123
spec 10160 10030 10161
refl 10154
law 10163
subst 10157 10153 10032 10162 10164
+ 10150 1
+ 5 10158
= 10166 10167
spec 22 10146 10133
spec 10168 10030 10169
subst 10152 10154 10033 10165 10170
* 1 10140
* 5 10140
+ 10172 10173
* 5 10143
* 17 10143
+ 10175 10176
= 10177 1
+ 10147 10173
+ 10150 10176
= 10180 10166
= 10176 1
* 5 51
* 5 10139
+ 10183 10184
* 17 10142
+ 3655 10186
= 10187 1
+ 5 10184
+ 17 10186
= 10190 25
+ 3954 1
* 17 10192
+ 10036 70
= 10193 10194
* 127 8
+ 163 268
= 10196 10197
all 10198
spec 74 5 1523
spec 10199 3888 10200
spec 10195 394 10201
refl 10189
law 10203
subst 10191 10184 10029 10202 10204
+ 1 10186
= 10187 10206
spec 53 5 1523
refl 10185
law 10209
subst 10207 10183 5 10208 10210
subst 10188 10189 10030 10205 10211
* 17 246
+ 3655 70
= 10213 10214
spec 10199 51 10200
spec 10215 10139 10216
subst 10182 10185 10030 10212 10217
refl 10179
law 10219
subst 10181 10173 10030 10218 10220
+ 1 10176
= 10177 10222
= 10175 1
* 1 10139
+ 52 10225
* 5 10142
+ 10183 10227
= 10228 1
+ 1 10225
+ 5 10227
= 10231 8
* 5 10192
+ 10035 59
= 10233 10234
spec 74 1 1523
spec 73 3888 10236
spec 10235 394 10237
refl 10230
law 10239
subst 10232 10225 10146 10238 10240
+ 1 10227
= 10228 10242
spec 53 1 1523
refl 10226
law 10245
subst 10243 52 1 10244 10246
subst 10229 10230 10147 10241 10247
* 5 246
+ 10183 59
= 10249 10250
spec 73 51 10236
spec 10251 10139 10252
subst 10224 10226 10147 10248 10253
refl 10174
law 10255
subst 10223 10172 10147 10254 10256
subst 10178 10179 10148 10221 10257
* 7043 1
+ 59 70
= 10259 10260
spec 80 1 1523
spec 79 5 10262
spec 10261 10140 10263
subst 10145 10174 10148 10258 10264
subst 10145 10148 10033 10171 10265
* 13 1540
* 7043 8442
= 10268 10259
= 8442 1
+ 10139 51
+ 10142 51
= 10272 1
+ 51 394
+ 3888 10274
+ 3954 246
+ 51 10192
= 10276 10277
+ 10073 8
+ 10073 1
+ 5 10280
= 10279 10281
all 10282
spec 34 3888 1523
spec 10283 51 10284
spec 10278 394 10285
+ 394 51
+ 3888 10287
+ 542 51
+ 3954 10289
= 10290 10192
spec 6697 51 6698
refl 10288
law 10293
subst 10291 10287 10274 10292 10294
+ 10142 1
+ 3954 2766
= 10296 10297
+ 10073 5
+ 10299 1
= 10300 10279
all 10301
spec 23 3888 1523
spec 10302 394 10303
spec 10298 51 10304
subst 10273 10288 10275 10295 10305
subst 10273 10275 10140 10286 10306
s 10139
= 1 10272
+ 10139 0
s 10310
+ 10142 0
s 10312
= 10313 208
add0 10139
law 10315
refl 10311
law 10317
subst 10314 10310 10139 10316 10318
addS 10139 0
law 10320
subst 10273 10311 10308 10319 10321
refl 10271
law 10323
subst 10309 10271 10308 10322 10324
= 8442 208
= 8441 1
+ 51 142
* 10328 394
* 10274 542
= 10330 1
+ 394 3888
spec 6697 3888 6698
+ 1614 3888
+ 1725 3954
+ 1 3954
= 10335 10336
spec 56 394 1523
refl 10334
law 10339
subst 10337 1614 394 10338 10340
* 10274 1
+ 55 905
= 10342 10343
+ 51 5
* 10345 1
+ 55 59
= 10346 10347
all 10348
spec 80 51 1523
spec 10349 142 10350
spec 10344 394 10351
subst 10331 10334 10332 10341 10352
subst 10331 10332 10139 10333 10353
= 8441 6227
= 593 1
+ 142 51
spec 6333 51 6334
= 1 10287
= 10287 1
+ 142 0
s 10361
+ 394 0
s 10363
= 10364 208
add0 142
law 10366
refl 10362
law 10368
subst 10365 10361 142 10367 10369
addS 142 0
law 10371
subst 10360 10362 591 10370 10372
refl 10357
law 10374
subst 10359 10357 591 10373 10375
subst 10356 10357 10328 10358 10376
refl 1539
law 10378
subst 10355 591 10328 10377 10379
subst 10327 10329 10139 10354 10380
refl 1540
law 10382
subst 10326 1539 10139 10381 10383
subst 10270 10308 10271 10325 10384
subst 10270 10271 10140 10307 10385
refl 10267
law 10387
subst 10269 1540 10140 10386 10388
= 9997 8447
refl 9993
law 10391
subst 10390 8 13 7065 10392
subst 10138 10267 10141 10389 10393
subst 10138 10141 10033 10266 10394
refl 9994
law 10396
subst 10137 9993 10033 10395 10397
subst 10028 10034 10026 10136 10398
subst 10027 9994 10026 10399 10397
+ 10023 10147
+ 6201 142
+ 10036 10402
+ 17 10403
+ 10404 10150
= 10405 1
+ 4126 10022
+ 10018 10407
+ 1 10408
+ 5 10409
+ 6341 10403
+ 10035 10411
+ 5 10412
+ 17 10413
= 10414 1
+ 5 10408
+ 1 10416
+ 17 10412
+ 5 10418
= 10419 8
= 10418 1
+ 5 10407
+ 10018 10422
+ 17 10411
+ 10035 10424
= 10425 10054
+ 17 10061
+ 6341 25
= 10427 10428
+ 5 128
= 10089 10430
all 10431
spec 34 5 1523
spec 10432 4126 10433
spec 10429 10022 10434
refl 10423
law 10436
subst 10426 10422 10024 10435 10437
+ 17 10054
+ 10035 25
= 10439 10440
spec 10432 10018 10433
spec 10441 10407 10442
subst 10421 10423 10025 10438 10443
refl 10417
law 10445
subst 10420 10416 10025 10444 10446
spec 10432 1 10433
spec 32 10408 10448
subst 10415 10417 10026 10447 10449
+ 10022 10147
+ 5 10451
+ 10403 10150
+ 17 10453
= 10454 25
= 10453 1
+ 4126 10021
+ 10018 10457
+ 1 10458
+ 10019 10459
+ 6341 10402
+ 10035 10461
+ 5 10462
+ 10036 10463
= 10464 1
+ 10019 10458
+ 1 10466
+ 10036 10462
+ 5 10468
= 10469 8
= 10468 1
+ 10019 10457
+ 10018 10472
+ 10036 10461
+ 10035 10474
= 10475 10054
+ 10036 10061
+ 10036 1
+ 6341 10478
= 10477 10479
+ 10074 1
+ 5 10481
= 10077 10482
all 10483
spec 34 10019 1523
spec 10484 4126 10485
spec 10480 10021 10486
refl 10473
law 10488
subst 10476 10472 10407 10487 10489
+ 10036 10054
+ 10035 10478
= 10491 10492
spec 10484 10018 10485
spec 10493 10457 10494
subst 10471 10473 10408 10490 10495
refl 10467
law 10497
subst 10470 10466 10408 10496 10498
+ 10036 8
+ 5 10478
= 10500 10501
spec 10484 1 10485
spec 10502 10458 10503
subst 10465 10467 10409 10499 10504
+ 10021 10147
+ 10019 10506
+ 10402 10150
+ 10036 10508
= 10509 10478
= 10508 1
+ 4126 127
+ 10018 10512
+ 1 10513
+ 10020 10514
+ 6341 142
+ 10035 10516
+ 5 10517
+ 6201 10518
= 10519 1
+ 10020 10513
+ 1 10521
+ 6201 10517
+ 5 10523
= 10524 8
= 10523 1
+ 10020 10512
+ 10018 10527
+ 6201 10516
+ 10035 10529
= 10530 10054
+ 6201 10061
+ 6341 10070
= 10532 10533
+ 6270 8
+ 6270 1
+ 5 10536
= 10535 10537
all 10538
spec 34 10020 1523
spec 10539 4126 10540
spec 10534 127 10541
refl 10528
law 10543
subst 10531 10527 10457 10542 10544
+ 6201 10054
+ 10035 10070
= 10546 10547
spec 10539 10018 10540
spec 10548 10512 10549
subst 10526 10528 10458 10545 10550
refl 10522
law 10552
subst 10525 10521 10458 10551 10553
+ 6201 8
+ 5 10070
= 10555 10556
spec 10539 1 10540
spec 10557 10513 10558
subst 10520 10522 10459 10554 10559
+ 127 10147
+ 10020 10561
+ 142 10150
+ 6201 10563
= 10564 10070
= 10563 1
+ 127 10146
+ 1 10567
+ 142 10149
+ 5 10569
= 10570 8
= 10569 1
+ 127 4126
+ 10018 10573
+ 142 6341
+ 10035 10575
= 10576 10054
spec 6209 4126 6210
refl 10574
law 10579
subst 10577 10573 10512 10578 10580
+ 142 10054
+ 10035 143
= 10582 10583
+ 394 8
+ 5 2708
= 10585 10586
all 10587
spec 34 127 1523
spec 10588 10018 10589
spec 10584 4126 10590
subst 10572 10574 10513 10581 10591
refl 10568
law 10593
subst 10571 10567 10513 10592 10594
+ 142 8
+ 5 143
= 10596 10597
spec 10588 1 10589
spec 10598 10146 10599
subst 10566 10568 10514 10595 10600
refl 10562
law 10602
subst 10565 10561 10514 10601 10603
+ 10402 1
+ 6201 143
= 10605 10606
+ 6270 5
+ 10608 1
= 10609 10535
all 10610
spec 23 10020 1523
spec 10611 127 10612
spec 10607 10147 10613
subst 10511 10562 10515 10604 10614
subst 10511 10515 10459 10560 10615
refl 10507
law 10617
subst 10510 10506 10459 10616 10618
+ 10403 1
+ 10036 10605
= 10620 10621
spec 10079 10021 10080
spec 10622 10147 10623
subst 10456 10507 10460 10619 10624
subst 10456 10460 10409 10505 10625
refl 10452
law 10627
subst 10455 10451 10409 10626 10628
+ 10404 1
+ 17 10620
= 10630 10631
spec 10091 10022 10092
spec 10632 10147 10633
subst 10406 10452 10410 10629 10634
subst 10406 10410 10026 10450 10635
+ 10023 8858
+ 10404 10010
= 10638 10630
= 10010 1
* 10140 1
* 10143 5
= 10642 1
* 10139 1
+ 55 10644
* 51 5
* 10142 5
+ 10646 10647
= 10648 1
+ 1 10644
+ 5 10647
= 10651 8
= 10647 1
+ 4176 905
* 3954 5
+ 10655 3967
= 10656 1
+ 10018 905
+ 10035 3967
= 10659 10054
= 2995 6227
spec 66 394 1523
spec 10661 1 10662
refl 10658
law 10664
subst 10660 905 4126 10663 10665
= 10656 7360
= 10655 1
* 142 4126
* 394 6341
= 10670 1
* 3434 394
* 10020 1
* 5 905
= 10673 10674
spec 85 142 4245
spec 10675 394 10676
* 938 394
* 903 542
= 10679 6227
spec 4127 1 4128
refl 10678
law 10682
subst 10680 938 3434 10681 10683
= 1 10679
spec 4348 1 4349
spec 4161 394 10686
subst 10685 10678 10669 10687 10683
subst 10671 10678 10672 10684 10688
subst 10671 10672 10018 10677 10689
* 394 3967
= 10691 905
refl 4177
law 10693
subst 10692 905 4126 10663 10694
* 3954 1
* 394 2995
= 10696 10697
spec 4348 394 4349
spec 10698 1 10699
subst 10668 4177 10669 10695 10700
subst 10668 10669 10018 10690 10701
refl 10654
law 10703
subst 10667 4176 10018 10702 10704
subst 10657 10658 10146 10666 10705
* 10142 1
+ 10696 2995
= 10707 10708
* 10299 1
* 10073 1
+ 10711 59
= 10710 10712
all 10713
spec 80 3888 1523
spec 10714 394 10715
spec 10709 1 10716
subst 10653 10654 10146 10706 10717
refl 10650
law 10719
subst 10652 10644 10146 10718 10720
+ 1 10647
= 10648 10722
spec 56 1 1523
refl 10645
law 10725
subst 10723 55 1 10724 10726
subst 10649 10650 10147 10721 10727
* 10143 1
+ 55 10707
= 10729 10730
spec 10349 10139 10350
spec 10731 1 10732
subst 10643 10645 10147 10728 10733
= 10010 64
subst 10735 1540 10140 10386 10013
subst 10640 10641 10147 10734 10736
refl 10637
law 10738
subst 10639 8858 10147 10737 10739
+ 1 10010
= 10016 10741
= 10007 1
= 10007 5530
= 10006 1
= 10006 70
refl 10000
law 10747
subst 10746 1540 10140 10386 10748
subst 10745 10173 10030 10218 10749
refl 10001
law 10751
subst 10744 10000 10030 10750 10752
subst 10743 10057 10023 10095 10753
+ 10001 8858
refl 10755
law 10756
subst 10742 10001 10023 10754 10757
subst 10017 10637 10401 10740 10758
subst 10017 10401 10026 10636 10759
subst 10017 10026 9994 10400 10760
subst 10009 8858 17 10015 10761
subst 9999 10001 542 10005 10762
mp 9995 9996 10763
intro 10764
mp 9992 1523 10765
intro 10766
gen 10767
mp 9986 1523 10768
intro 10769
dne 10770
mp 9983 1523 10771
intro 10772
gen 10773
mp 495 9978 10774
intro 10775
dne 10776
mp 509 9972 10777
intro 10778
intro 10779
intro 10780
gen 10781
gen 10782
gen 10783
gen 10784
gen 10785
mp 519 9965 10786
intro 10787
* 696 1033
+ 127 10789
= 10790 1
* 1 3845
* 127 127
* 17 10793
* 1 10794
+ 17 1178
+ 5 10796
+ 10795 10797
+ 4229 10798
+ 10792 10799
+ 64 10800
* 5 1033
+ 10802 127
* 10803 591
+ 10804 17
= 1 10805
= 10805 1
+ 10795 10796
+ 4229 10808
+ 10792 10809
+ 64 10810
+ 10811 5
* 5 1173
* 142 142
* 127 10814
* 5 10815
+ 127 3591
+ 10816 10817
+ 4131 10818
+ 10813 10819
+ 3623 10820
+ 10821 17
= 10822 1
+ 10810 5
+ 64 10824
+ 10820 17
+ 3623 10826
+ 3623 1
= 10827 10828
= 10826 1
+ 10809 5
+ 10792 10831
+ 10819 17
+ 10813 10833
+ 10813 1
= 10834 10835
= 10833 1
+ 10808 5
+ 4229 10838
+ 10818 17
+ 4131 10840
+ 4131 1
= 10841 10842
= 10840 1
+ 10796 5
+ 10795 10845
+ 10817 17
+ 10816 10847
+ 10816 1
= 10848 10849
= 10847 1
+ 5 1178
+ 17 10852
+ 127 25
+ 17 128
= 10854 10855
all 10598
spec 34 17 1523
spec 10857 5 10858
spec 10856 1178 10859
+ 1178 5
+ 17 10861
+ 3591 17
+ 127 10863
= 10864 128
+ 3591 1
+ 1 3591
= 10866 10867
spec 15 1178 1523
spec 10868 5 10869
refl 10862
law 10871
subst 10865 10861 10852 10870 10872
+ 10817 1
+ 127 10866
= 10874 10875
= 7100 10596
all 10877
spec 23 17 1523
spec 10878 1178 10879
spec 10876 5 10880
subst 10851 10862 10853 10873 10881
subst 10851 10853 10797 10860 10882
refl 10846
law 10884
subst 10850 10845 10797 10883 10885
+ 10818 1
+ 10816 10874
= 10887 10888
* 394 394
* 142 10890
* 17 10891
+ 10892 5
+ 10893 1
+ 10892 8
= 10894 10895
all 10896
spec 23 10795 1523
spec 10897 10796 10898
spec 10889 5 10899
subst 10844 10846 10798 10886 10900
refl 10839
law 10902
subst 10843 10838 10798 10901 10903
+ 10819 1
+ 4131 10887
= 10905 10906
* 17 3888
+ 10908 5
+ 10909 1
+ 10908 8
= 10910 10911
all 10912
spec 23 4229 1523
spec 10913 10808 10914
spec 10907 5 10915
subst 10837 10839 10799 10904 10916
refl 10832
law 10918
subst 10836 10831 10799 10917 10919
+ 10820 1
+ 10813 10905
= 10921 10922
* 17 3803
+ 10924 5
+ 10925 1
+ 10924 8
= 10926 10927
all 10928
spec 23 10792 1523
spec 10929 10809 10930
spec 10923 5 10931
subst 10830 10832 10800 10920 10932
refl 10825
law 10934
subst 10829 10824 10800 10933 10935
+ 10821 1
+ 3623 10921
= 10937 10938
+ 10861 1
+ 1178 8
= 10940 10941
all 10942
spec 23 64 1523
spec 10943 10810 10944
spec 10939 5 10945
subst 10823 10825 10801 10936 10946
= 10805 42
= 10804 1
+ 4229 17
+ 64 10950
+ 51 127
* 10951 10952
+ 4131 127
+ 3623 10954
* 10955 10328
= 10956 1
+ 64 10792
+ 10958 10809
+ 3623 10813
+ 10960 1
+ 3623 10835
= 10961 10962
spec 10943 10792 10944
spec 10963 10809 10964
* 64 10952
* 10950 10952
+ 10966 10967
* 3623 10328
* 10954 10328
+ 10969 10970
= 10971 1
+ 10958 10967
+ 10960 10970
= 10974 10961
= 10970 1
+ 4229 10795
+ 10977 10796
+ 4131 10816
+ 10979 1
+ 4131 10849
= 10980 10981
spec 10913 10795 10914
spec 10982 10796 10983
* 4229 10952
* 17 10952
+ 10985 10986
* 4131 10328
* 127 10328
+ 10988 10989
= 10990 1
+ 10977 10986
+ 10979 10989
= 10993 10980
= 10989 1
+ 3655 1178
* 127 51
+ 10997 3591
= 10998 10867
refl 10996
law 11000
subst 10999 3655 17 3656 11001
* 127 246
+ 10997 268
= 11003 11004
* 142 8
+ 936 938
= 11006 11007
all 11008
spec 74 17 1523
spec 11009 51 11010
spec 11005 127 11011
subst 10995 10996 10796 11002 11012
refl 10992
law 11014
subst 10994 10986 10796 11013 11015
+ 1 10989
= 10990 11017
= 10988 1
* 4229 51
* 4229 127
+ 11020 11021
* 4131 51
* 4131 142
+ 11023 11024
= 11025 1
+ 4229 11021
+ 4131 11024
= 11028 10842
= 11024 1
* 1178 127
* 1 11031
* 3591 142
* 5 11033
= 11034 59
spec 4297 127 4298
refl 11032
law 11037
subst 11035 11031 10794 11036 11038
* 4131 1
* 5 4295
= 11040 11041
spec 85 1178 4245
spec 11042 127 11043
subst 11030 11032 10795 11039 11044
refl 11027
law 11046
subst 11029 11021 10795 11045 11047
+ 1 11024
= 11025 11049
spec 53 4229 1523
refl 11022
law 11052
subst 11050 11020 4229 11051 11053
subst 11026 11027 10977 11048 11054
* 4131 246
+ 11023 11040
= 11056 11057
* 10908 8
* 10908 5
* 10908 1
+ 11060 11061
= 11059 11062
all 11063
spec 74 4229 1523
spec 11064 51 11065
spec 11058 127 11066
subst 11019 11022 10977 11055 11067
refl 10987
law 11069
subst 11018 10985 10977 11068 11070
subst 10991 10992 10978 11016 11071
* 10954 1
+ 11040 268
= 11073 11074
* 10909 1
+ 11061 59
= 11076 11077
all 11078
spec 80 4229 1523
spec 11079 17 11080
spec 11075 10952 11081
subst 10976 10987 10978 11072 11082
subst 10976 10978 10809 10984 11083
refl 10973
law 11085
subst 10975 10967 10809 11084 11086
+ 1 10970
= 10971 11088
= 10969 1
* 64 51
* 64 127
+ 11091 11092
* 3623 51
* 3623 142
+ 11094 11095
= 11096 1
+ 64 11092
+ 3623 11095
= 11099 10828
* 3623 1
* 5 70
= 11101 11102
spec 85 5 4245
spec 11103 127 11104
refl 11098
law 11106
subst 11100 11092 10792 11105 11107
+ 1 11095
= 11096 11109
spec 53 64 1523
refl 11093
law 11112
subst 11110 11091 64 11111 11113
subst 11097 11098 10958 11108 11114
* 3623 246
+ 11094 11101
= 11116 11117
* 1178 8
* 1178 5
+ 11120 4267
= 11119 11121
all 11122
spec 74 64 1523
spec 11123 51 11124
spec 11118 127 11125
subst 11090 11093 10958 11115 11126
refl 10968
law 11128
subst 11089 10966 10958 11127 11129
subst 10972 10973 10959 11087 11130
* 10955 1
+ 11101 11073
= 11132 11133
* 10861 1
+ 4267 59
= 11135 11136
all 11137
spec 80 64 1523
spec 11138 10950 11139
spec 11134 10952 11140
subst 10957 10968 10959 11131 11141
subst 10957 10959 10811 10965 11142
* 10951 313
* 10955 591
= 11145 11132
= 591 1
+ 127 51
spec 6209 51 6210
= 1 10357
= 10357 1
s 4899
= 10362 208
refl 11152
law 11154
subst 11153 4899 127 4901 11155
addS 127 0
law 11157
subst 11151 11152 313 11156 11158
refl 11148
law 11160
subst 11150 11148 313 11159 11161
subst 11147 11148 10952 11149 11162
refl 11144
law 11164
subst 11146 313 10952 11163 11165
* 1 591
= 10804 11167
= 10803 1
+ 64 4229
+ 11170 17
+ 3623 4131
+ 11172 1
+ 3623 10842
= 11173 11174
spec 10943 4229 10944
spec 11175 17 11176
= 10803 6625
= 10802 1
* 1 10852
* 5 25
+ 3623 59
= 11181 11182
spec 73 5 10236
spec 11183 1178 11184
= 10802 59
= 1033 1
= 1033 42
refl 475
law 11189
subst 11188 378 1178 3437 11190
subst 11187 10861 10852 10870 11191
refl 478
law 11193
subst 11186 475 10852 11192 11194
subst 11179 11180 11170 11185 11195
refl 479
law 11197
subst 11178 478 11170 11196 11198
subst 11169 11171 10951 11177 11199
refl 480
law 11201
subst 11168 479 10951 11200 11202
subst 10949 11144 10953 11166 11203
subst 10949 10953 10811 11143 11204
refl 481
law 11206
subst 10948 480 10811 11205 11207
subst 10807 10812 10801 10947 11208
subst 10806 481 10801 11209 11207
+ 10795 10852
+ 4229 11211
+ 10792 11212
+ 64 11213
+ 17 11214
+ 17 3591
+ 10816 11216
+ 4131 11217
+ 10813 11218
+ 3623 11219
+ 127 11220
= 11221 1
+ 17 11213
+ 64 11223
+ 127 11219
+ 3623 11225
= 11226 10828
= 11225 1
+ 17 11212
+ 10792 11229
+ 127 11218
+ 10813 11231
= 11232 10835
= 11231 1
+ 17 11211
+ 4229 11235
+ 127 11217
+ 4131 11237
= 11238 10842
= 11237 1
+ 10795 10853
+ 127 11216
+ 10816 11242
= 11243 10849
refl 11241
law 11245
subst 11244 10853 10797 10860 11246
+ 127 10849
+ 10816 128
= 11248 11249
spec 10857 10795 10858
spec 11250 10852 11251
subst 11240 11241 10798 11247 11252
refl 11236
law 11254
subst 11239 11235 10798 11253 11255
+ 127 10842
+ 4131 128
= 11257 11258
spec 10857 4229 10858
spec 11259 11211 11260
subst 11234 11236 10799 11256 11261
refl 11230
law 11263
subst 11233 11229 10799 11262 11264
+ 127 10835
+ 10813 128
= 11266 11267
spec 10857 10792 10858
spec 11268 11212 11269
subst 11228 11230 10800 11265 11270
refl 11224
law 11272
subst 11227 11223 10800 11271 11273
+ 127 10828
+ 3623 128
= 11275 11276
spec 10857 64 10858
spec 11277 11213 11278
subst 11222 11224 10801 11274 11279
= 10790 128
= 10789 1
+ 1 3624
+ 51 11283
* 11284 10852
+ 5 3846
+ 51 11286
* 11287 11216
= 11288 1
+ 10792 10977
+ 64 11290
+ 10852 11291
+ 10813 10979
+ 3623 11293
+ 11216 11294
= 11295 1
+ 10795 1178
+ 4229 11297
+ 10792 11298
+ 64 11299
+ 5 11300
+ 10816 3591
+ 4131 11302
+ 10813 11303
+ 3623 11304
+ 17 11305
= 11306 1
+ 5 11299
+ 64 11308
+ 17 11304
+ 3623 11310
= 11311 10828
= 11310 1
+ 5 11298
+ 10792 11314
+ 17 11303
+ 10813 11316
= 11317 10835
= 11316 1
+ 5 11297
+ 4229 11320
+ 17 11302
+ 4131 11322
= 11323 10842
+ 17 10849
+ 10816 25
= 11325 11326
spec 10432 10795 10433
spec 11327 1178 11328
refl 11321
law 11330
subst 11324 11320 11211 11329 11331
+ 17 10842
+ 4131 25
= 11333 11334
spec 10432 4229 10433
spec 11335 11297 11336
subst 11319 11321 11212 11332 11337
refl 11315
law 11339
subst 11318 11314 11212 11338 11340
+ 17 10835
+ 10813 25
= 11342 11343
spec 10432 10792 10433
spec 11344 11298 11345
subst 11313 11315 11213 11341 11346
refl 11309
law 11348
subst 11312 11308 11213 11347 11349
+ 17 10828
+ 3623 25
= 11351 11352
spec 10432 64 10433
spec 11353 11299 11354
subst 11307 11309 11214 11350 11355
+ 1178 11291
+ 5 11357
+ 3591 11294
+ 17 11359
= 11360 25
= 11359 1
+ 1178 11290
+ 64 11363
+ 3591 11293
+ 3623 11365
= 11366 10828
= 11365 1
+ 1178 10977
+ 10792 11369
+ 3591 10979
+ 10813 11371
= 11372 10835
= 11371 1
+ 1178 10795
+ 4229 11375
+ 3591 10816
+ 4131 11377
= 11378 10842
spec 10868 10795 10869
refl 11376
law 11381
subst 11379 11375 11297 11380 11382
+ 3591 10842
+ 4131 10866
= 11384 11385
+ 3888 8
+ 3888 1
+ 5 11388
= 11387 11389
all 11390
spec 34 1178 1523
spec 11391 4229 11392
spec 11386 10795 11393
subst 11374 11376 11298 11383 11394
refl 11370
law 11396
subst 11373 11369 11298 11395 11397
+ 3591 10835
+ 10813 10866
= 11399 11400
spec 11391 10792 11392
spec 11401 10977 11402
subst 11368 11370 11299 11398 11403
refl 11364
law 11405
subst 11367 11363 11299 11404 11406
+ 3591 10828
+ 3623 10866
= 11408 11409
spec 11391 64 11392
spec 11410 11290 11411
subst 11362 11364 11300 11407 11412
refl 11358
law 11414
subst 11361 11357 11300 11413 11415
+ 11216 1
+ 17 10866
= 11417 11418
spec 10091 1178 10092
spec 11419 11291 11420
subst 11296 11358 11301 11416 11421
subst 11296 11301 11214 11356 11422
* 51 10852
* 11283 10852
+ 11424 11425
* 51 11216
* 11286 11216
+ 11427 11428
= 11429 1
+ 10852 11425
+ 11216 11428
= 11432 11417
= 11428 1
+ 10792 10795
+ 11170 11435
+ 10813 10816
+ 11172 11437
= 11438 1
+ 4229 11435
+ 64 11440
+ 4131 11437
+ 3623 11442
= 11443 10828
+ 4131 10835
+ 10813 10842
= 11445 11446
+ 10908 1
+ 5 11448
= 10911 11449
all 11450
spec 34 4229 1523
spec 11451 10792 11452
spec 11447 10795 11453
refl 11441
law 11455
subst 11444 11440 11290 11454 11456
spec 11175 11435 11176
subst 11439 11441 11291 11457 11458
* 3624 10852
+ 11180 11460
* 5 11216
* 3846 11216
+ 11462 11463
= 11464 1
+ 11170 11460
+ 11172 11463
= 11467 11173
= 11463 1
* 3624 5
* 3624 1178
+ 11470 11471
* 3846 17
* 3846 3591
+ 11473 11474
= 11475 1
+ 10792 11471
+ 10813 11474
= 11478 10835
= 11474 1
* 127 1178
* 1 11481
* 142 3591
* 5 11483
= 11484 59
= 11483 1
* 378 127
* 1032 142
= 11488 3434
refl 11487
law 11490
subst 11489 378 1178 3437 11491
= 1 11488
* 142 268
= 4216 11494
spec 4162 17 4163
spec 11495 127 11496
subst 11493 11487 11481 11497 11491
subst 11486 11487 11031 11492 11498
subst 11486 11031 10794 11036 11499
refl 11482
law 11501
subst 11485 11481 10794 11500 11502
spec 4244 1178 4246
subst 11480 11482 10795 11503 11504
refl 11477
law 11506
subst 11479 11471 10795 11505 11507
+ 1 11474
= 11475 11509
= 11473 1
* 1 163
* 5 161
= 11513 59
refl 11512
law 11515
subst 11514 163 3845 4152 11516
spec 4244 5 4246
subst 11511 11512 10792 11517 11518
refl 11472
law 11520
subst 11510 11470 10792 11519 11521
subst 11476 11477 11435 11508 11522
* 3846 25
+ 11473 4242
= 11524 11525
* 1168 8
* 1168 5
* 1168 1
+ 11528 11529
= 11527 11530
all 11531
spec 74 3624 1523
spec 11532 5 11533
spec 11526 1178 11534
subst 11469 11472 11435 11523 11535
refl 11466
law 11537
subst 11468 11460 11435 11536 11538
+ 1 11463
= 11464 11540
refl 11461
law 11542
subst 11541 11180 11170 11185 11543
subst 11465 11466 11436 11539 11544
* 11286 1
+ 59 4242
= 11546 11547
spec 79 3624 10262
spec 11548 10852 11549
subst 11434 11461 11436 11545 11550
subst 11434 11436 11291 11459 11551
refl 11431
law 11553
subst 11433 11425 11291 11552 11554
+ 1 11428
= 11429 11556
= 11427 1
* 51 1178
+ 10646 11559
* 51 3591
+ 9730 11561
= 11562 1
+ 5 11559
+ 17 11561
= 11565 25
spec 56 1178 1523
refl 11564
law 11568
subst 11566 11559 1178 11567 11569
+ 1 11561
= 11562 11571
spec 56 5 1523
refl 11560
law 11574
subst 11572 10646 5 11573 11575
subst 11563 11564 10852 11570 11576
* 51 25
+ 9730 55
= 11578 11579
* 51 8
+ 10646 55
= 11581 11582
all 11583
spec 74 51 1523
spec 11584 5 11585
spec 11580 1178 11586
subst 11558 11560 10852 11577 11587
refl 11426
law 11589
subst 11557 11424 10852 11588 11590
subst 11430 11431 11292 11555 11591
* 11287 1
+ 55 11546
= 11593 11594
spec 10349 11283 10350
spec 11595 10852 11596
subst 11289 11426 11292 11592 11597
subst 11289 11292 11214 11423 11598
* 11284 475
* 11287 1033
= 11601 11593
refl 11600
law 11603
subst 11602 475 10852 11192 11604
* 1 1033
= 10789 11606
= 696 1
+ 11283 51
+ 11286 51
= 11610 1
+ 51 3624
+ 1 11612
+ 5 246
+ 51 8
= 11614 11615
spec 34 1 1523
spec 33 51 11617
spec 11616 3624 11618
+ 3624 51
+ 1 11620
+ 3846 51
+ 5 11622
= 11623 8
+ 3846 1
+ 1 3846
= 11625 11626
spec 15 3624 1523
spec 11627 51 11628
refl 11621
law 11630
subst 11624 11620 11612 11629 11631
+ 11286 1
+ 5 11625
= 11633 11634
spec 22 3624 10133
spec 11635 51 11636
subst 11611 11621 11613 11632 11637
subst 11611 11613 11284 11619 11638
s 11283
= 1 11610
+ 11283 0
s 11642
+ 11286 0
s 11644
= 11645 208
add0 11283
law 11647
refl 11643
law 11649
subst 11646 11642 11283 11648 11650
addS 11283 0
law 11652
subst 11611 11643 11640 11651 11653
refl 11609
law 11655
subst 11641 11609 11640 11654 11656
= 696 208
= 598 1
* 10952 1
* 10328 5
= 11661 1
+ 55 268
+ 10646 936
= 11664 1
+ 1 268
+ 5 936
= 11667 8
refl 11666
law 11669
subst 11668 268 3624 4251 11670
+ 1 936
= 11664 11672
refl 11663
law 11674
subst 11673 55 1 10724 11675
subst 11665 11666 11283 11671 11676
* 10328 1
+ 55 938
= 11678 11679
spec 10349 127 10350
spec 11680 1 11681
subst 11662 11663 11283 11677 11682
= 598 64
refl 318
law 11685
subst 11684 313 10952 11163 11686
subst 11659 11660 11283 11683 11687
refl 474
law 11689
subst 11658 318 11283 11688 11690
subst 11608 11640 11609 11657 11691
subst 11608 11609 11284 11639 11692
refl 476
law 11694
subst 11607 474 11284 11693 11695
subst 11282 11600 11285 11605 11696
subst 11282 11285 11214 11599 11697
refl 477
law 11699
subst 11281 476 11214 11698 11700
subst 10791 11215 10801 11280 11701
subst 10791 10801 481 11210 11702
gen 11703
gen 11704
gen 11705
gen 11706
mp 486 10788 11707
intro 11708
imp 453 9589
all 11710
imp 11711 89
all 11712
imp 11713 89
imp 219 11714
all 11715
spec 11715 1 1523
spec 107 1 1523
mp 107 11717 11718
intro 11719
imp 317 9589
all 11721
imp 11722 89
all 11723
imp 11724 89
imp 409 11725
imp 11715 11726
all 11727
= 7 0
imp 11729 89
all 11730
imp 11731 89
imp 11732 464
all 11733
imp 11734 89
all 11735
imp 11736 89
imp 112 11737
ind 11715
s 5423
* 11740 1
* 333 0
s 11742
= 11741 11743
imp 11744 89
all 11745
imp 11746 89
imp 11732 11747
all 11748
spec 11735 0 1523
spec 196 1 1523
imp 112 201
imp 2113 11752
spec 4496 0 4497
spec 11753 1 11754
mp 11732 11755 1523
mp 112 11756 5634
mp 195 11751 11757
intro 11758
dne 11759
intro 11760
gen 11761
mp 11749 11750 11762
intro 11763
intro 11764
mp 11738 11739 11765
spec 8817 5 8818
mp 117 11767 8820
mp 409 11768 1523
mp 219 1523 11769
* 8442 17
s 11771
= 9599 11772
imp 11773 89
all 11774
imp 11775 89
imp 4481 11776
all 11777
imp 11778 89
all 11779
imp 11780 89
* 414 5
= 11782 9773
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
all 11787
* 544 5
= 11789 9784
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 1000 11796
imp 1538 11797
imp 8440 11798
imp 4550 11799
imp 5414 1587
imp 259 11801
all 11802
* 715 5
s 9809
= 11804 11805
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
imp 409 11812
imp 1567 11813
imp 11803 11814
imp 4579 11815
all 11816
imp 393 2378
imp 259 11818
all 11819
* 1402 5
* 1317 1
s 11822
= 11821 11823
imp 11824 89
all 11825
imp 11826 89
imp 11827 89
all 11828
imp 11829 89
imp 409 11830
imp 405 11831
imp 11820 11832
imp 4617 11833
all 11834
all 11835
spec 430 127 1523
spec 11836 17 11837
spec 11817 17 11838
spec 11800 5 11839
mp 389 11840 1523
mp 401 11841 1523
mp 1534 11842 2044
mp 4915 11843 1523
* 9905 17
s 11845
= 9933 11846
imp 11847 89
all 11848
imp 11849 89
imp 7615 11850
all 11851
imp 11852 89
all 11853
imp 11854 89
= 7 2370
imp 11856 89
all 11857
imp 11858 89
* 8681 1
* 8709 17
s 11861
= 11860 11862
imp 11863 89
all 11864
imp 11865 89
imp 11859 11866
all 11867
imp 11868 89
all 11869
imp 11870 89
* 142 11846
+ 11872 17
* 9905 11873
s 11874
= 9933 11875
imp 11876 89
all 11877
imp 11878 89
imp 7615 11879
all 11880
* 17 9773
+ 11882 1
spec 11869 11883 1523
* 1402 1
= 11885 5
imp 11886 89
all 11887
imp 11888 89
s 10010
* 9648 11890
* 127 11890
+ 11892 5
* 8442 11893
s 11894
= 1 11875
* 9905 1
s 11897
* 142 11898
+ 11899 1
* 9905 11900
s 11901
* 9907 11898
= 11902 11903
* 8709 1
s 11905
* 5 11906
+ 11907 1
* 8709 11908
s 11909
* 8709 5
s 11911
* 11912 11906
= 11910 11913
all 11914
spec 441 8442 1523
spec 11915 127 11916
spec 11904 5 11917
refl 11895
law 11919
subst 11896 11895 11891 11918 11920
imp 4809 89
* 9907 11846
= 9933 11923
imp 11924 89
all 11925
imp 11926 89
* 8709 394
s 11928
= 11885 11929
imp 11930 89
all 11931
imp 11932 89
* 11929 5
= 11885 11934
imp 11935 89
all 11936
imp 11937 89
imp 11933 11938
= 9857 17
imp 11940 89
all 11941
imp 11942 89
= 9857 69
imp 11944 89
all 11945
imp 11946 89
imp 11943 11947
all 11948
* 208 542
s 11950
spec 279 11951 1523
spec 11949 9648 11952
spec 11939 11890 11953
= 11860 11929
imp 11955 89
all 11956
imp 11957 89
imp 2366 11958
spec 11959 1 1523
spec 224 142 9543
spec 281 142 4482
mp 7615 11962 1523
mp 1611 11961 11963
mp 11922 11964 1523
mp 1041 11960 11965
mp 9937 11954 11966
mp 11927 1523 11967
intro 11968
* 8709 127
s 11970
* 11929 11971
= 11860 11972
imp 11973 89
all 11974
imp 11975 89
subst 2126 1 142 1523 2223
* 2370 720
s 11978
* 11979 1
= 11980 5
imp 11981 89
all 11982
imp 11983 89
* 11890 9648
= 1 11923
* 9907 1
* 1 9907
= 11987 11988
spec 66 9648 1523
spec 11989 11890 11990
refl 11891
law 11992
subst 11986 11891 11985 11991 11993
* 593 549
s 11995
* 11996 1
= 11997 11846
imp 11998 89
all 11999
imp 12000 89
= 11980 11971
imp 12002 89
all 12003
imp 12004 89
* 11971 5
= 11980 12006
imp 12007 89
all 12008
imp 12009 89
imp 12005 12010
* 2792 1322
s 12012
* 12013 1
= 12014 17
imp 12015 89
all 12016
imp 12017 89
= 12014 69
imp 12019 89
all 12020
imp 12021 89
imp 12018 12022
all 12023
* 591 542
s 12025
spec 279 12026 1523
spec 12024 11890 12027
spec 12011 9648 12028
* 12026 17
= 12030 11890
spec 11999 17 1523
mp 12031 12032 1523
intro 12033
mp 12001 12029 12034
subst 11984 11985 11891 11994 12035
subst 11976 142 1 11977 12036
mp 11927 1523 12037
intro 12038
mp 11922 11969 12039
intro 12040
dne 12041
subst 11889 11891 11895 11921 12042
intro 12043
gen 12044
mp 11881 11884 12045
intro 12046
mp 11871 1523 12047
intro 12048
gen 12049
mp 11785 1523 12050
intro 12051
dne 12052
mp 11855 1523 12053
intro 12054
gen 12055
mp 11788 11844 12056
intro 12057
dne 12058
mp 11781 1523 12059
intro 12060
gen 12061
mp 11713 11770 12062
intro 12063
dne 12064
intro 12065
intro 12066
gen 12067
mp 11728 11766 12068
mp 11716 11720 12069
intro 12070
intro 12071
gen 12072
gen 12073
mp 473 11709 12074
intro 12075
* 17 2578
+ 12077 5
* 127 12078
s 12079
= 12080 1
* 17 17
* 5 12082
* 1 12083
+ 3735 3623
+ 12084 12085
+ 51 12086
s 378
* 12088 2578
= 1 12089
= 12089 1
+ 51 3623
+ 51 3735
* 12092 12093
+ 51 1178
+ 51 3845
* 12095 12096
= 12097 1
+ 12084 3623
+ 12093 12099
* 5 10794
+ 12101 1178
+ 12096 12102
= 12103 1
+ 3735 12099
+ 51 12105
+ 3845 12102
+ 51 12107
= 12108 246
+ 12101 1
+ 3845 12110
+ 3845 1
+ 12101 12112
= 12111 12113
+ 1173 8
+ 1173 1
+ 5 12116
= 12115 12117
all 12118
spec 34 3735 1523
spec 12119 12084 12120
spec 12114 3623 12121
refl 12106
law 12123
subst 12109 12105 12086 12122 12124
+ 12096 1
+ 51 12112
= 12126 12127
+ 10345 1
= 12129 11615
all 12130
spec 23 51 1523
spec 12131 3735 12132
spec 12128 12099 12133
subst 12104 12106 12087 12125 12134
* 51 12093
* 3623 12093
+ 12136 12137
* 51 12096
* 1178 12096
+ 12139 12140
= 12141 1
+ 12093 12137
+ 12096 12140
= 12144 12126
= 12140 1
+ 3623 12084
+ 1178 1
+ 1 1178
= 12148 12149
spec 15 3623 1523
spec 12150 12084 12151
* 3623 3735
+ 11094 12153
* 1178 51
* 1178 3845
+ 12155 12156
= 12157 1
+ 3623 12153
+ 1178 12156
= 12160 12148
= 12156 1
* 1 12082
* 5 12163
* 5 10793
* 17 12165
= 12166 1
* 64 12082
spec 11103 12082 11104
* 59 12082
* 69 10793
* 1 10793
= 12171 12172
= 70 3735
spec 66 5 1523
spec 12174 1 12175
refl 12170
law 12177
subst 12173 59 64 12176 12178
= 1 12171
spec 4146 1 4147
spec 84 12082 12181
subst 12180 12170 12164 12182 12178
subst 12167 12170 12168 12179 12183
subst 12167 12168 12084 12169 12184
* 17 3735
* 5 12186
* 127 3845
* 17 12188
= 12189 70
= 12188 1
* 3735 17
spec 4274 17 4275
* 70 17
* 163 127
= 12195 3624
refl 12194
law 12197
subst 12196 70 3735 3739 12198
= 1 12195
spec 4145 17 4285
subst 12200 12194 12186 12201 12198
subst 12191 12194 12192 12199 12202
subst 12191 12192 12163 12193 12203
refl 12187
law 12205
subst 12190 12186 12163 12204 12206
spec 6347 3735 6348
subst 12162 12187 12164 12207 12208
subst 12162 12164 12084 12185 12209
refl 12159
law 12211
subst 12161 12153 12084 12210 12212
+ 1 12156
= 12157 12214
spec 53 3623 1523
refl 12154
law 12217
subst 12215 11094 3623 12216 12218
subst 12158 12159 12147 12213 12219
* 1178 246
+ 12155 4267
= 12221 12222
* 3591 8
+ 4133 4295
= 12224 12225
all 12226
spec 74 3623 1523
spec 12227 51 12228
spec 12223 3735 12229
subst 12146 12154 12147 12220 12230
subst 12146 12147 12099 12152 12231
refl 12143
law 12233
subst 12145 12137 12099 12232 12234
+ 1 12140
= 12141 12236
= 12139 1
* 51 51
* 51 3735
+ 12239 12240
* 51 3845
+ 12239 12242
= 12243 1
+ 51 12240
+ 51 12242
= 12246 246
spec 56 3735 1523
refl 12245
law 12249
subst 12247 12240 3735 12248 12250
+ 1 12242
= 12243 12252
spec 56 51 1523
refl 12241
law 12255
subst 12253 12239 51 12254 12256
subst 12244 12245 12093 12251 12257
* 51 246
+ 12239 55
= 12259 12260
spec 11584 51 11585
spec 12261 3735 12262
subst 12238 12241 12093 12258 12263
refl 12138
law 12265
subst 12237 12136 12093 12264 12266
subst 12142 12143 12100 12235 12267
* 12095 1
+ 55 4267
= 12269 12270
spec 10349 3623 10350
spec 12271 12093 12272
subst 12098 12138 12100 12268 12273
subst 12098 12100 12087 12135 12274
* 12092 432
* 12095 2578
= 12277 12269
= 2578 1
+ 3735 51
+ 1 3845
= 12112 12281
spec 15 3735 1523
spec 12282 51 12283
s 3735
+ 3845 51
= 1 12286
= 12286 1
+ 3735 0
s 12289
+ 3845 0
s 12291
= 12292 208
add0 3735
law 12294
refl 12290
law 12296
subst 12293 12289 3735 12295 12297
addS 3735 0
law 12299
subst 12288 12290 12285 12298 12300
refl 12280
law 12302
subst 12287 12280 12285 12301 12303
= 2578 208
refl 432
law 12306
subst 12305 70 3735 3739 12307
subst 12279 12285 12280 12304 12308
subst 12279 12280 12093 12284 12309
refl 12276
law 12311
subst 12278 432 12093 12310 12312
* 1 2578
= 12089 12314
= 12088 1
+ 3623 51
spec 12150 51 12151
s 3623
+ 1178 51
= 1 12320
= 12320 1
+ 3623 0
s 12323
+ 1178 0
s 12325
= 12326 208
add0 3623
law 12328
refl 12324
law 12330
subst 12327 12323 3623 12329 12331
addS 3623 0
law 12333
subst 12322 12324 12319 12332 12334
refl 12317
law 12336
subst 12321 12317 12319 12335 12337
= 12088 208
refl 437
law 12340
subst 12339 69 3623 3627 12341
subst 12316 12319 12317 12338 12342
subst 12316 12317 12092 12318 12343
refl 438
law 12345
subst 12315 437 12092 12344 12346
subst 12091 12276 12094 12313 12347
subst 12091 12094 12087 12275 12348
subst 12090 438 12087 12349 12346
+ 12086 51
+ 3845 1178
+ 12101 12352
+ 12353 51
= 12354 1
+ 51 12085
+ 12084 12356
+ 12101 246
+ 51 12110
= 12358 12359
* 17 10815
+ 12361 8
+ 12361 1
+ 5 12363
= 12362 12364
all 12365
spec 34 12084 1523
spec 12366 51 12367
spec 12360 12085 12368
+ 12085 51
+ 12084 12370
+ 12352 51
+ 12101 12372
= 12373 12110
= 12372 1
+ 3735 12092
+ 3845 246
= 12377 12127
spec 12119 51 12120
spec 12378 3623 12379
+ 3735 12317
+ 3845 12320
= 12382 12112
refl 12381
law 12384
subst 12383 12317 12092 12318 12385
+ 12352 1
+ 3845 12148
= 12387 12388
+ 1173 5
+ 12390 1
= 12391 12115
all 12392
spec 23 3735 1523
spec 12393 3623 12394
spec 12389 51 12395
subst 12375 12381 12376 12386 12396
subst 12375 12376 12356 12380 12397
refl 12371
law 12399
subst 12374 12370 12356 12398 12400
+ 12353 1
+ 12101 12387
= 12402 12403
+ 12361 5
+ 12405 1
= 12406 12362
all 12407
spec 23 12084 1523
spec 12408 12085 12409
spec 12404 51 12410
subst 12355 12371 12357 12401 12411
subst 12355 12357 12087 12369 12412
s 12086
= 1 12354
+ 12086 0
s 12416
+ 12353 0
s 12418
= 12419 208
add0 12086
law 12421
refl 12417
law 12423
subst 12420 12416 12086 12422 12424
addS 12086 0
law 12426
subst 12355 12417 12414 12425 12427
refl 12351
law 12429
subst 12415 12351 12414 12428 12430
= 12080 208
= 12079 1
* 1 3623
+ 12434 5
+ 1 12435
* 17 12436
* 5 1178
+ 12438 17
+ 5 12439
* 127 12440
= 12441 1
* 17 12435
+ 70 12443
* 127 12439
+ 163 12445
= 12446 1
+ 3735 12443
+ 3845 12445
= 12449 12112
= 12445 1
* 17 12434
+ 12452 69
* 127 12438
+ 12454 378
= 12455 1
+ 12084 69
+ 12101 378
= 12458 12110
refl 12457
law 12460
subst 12459 69 3623 3627 12461
+ 1 378
= 12455 12463
= 12454 1
* 17 3623
* 1 12466
* 5 11481
= 12468 59
= 11481 1
* 3623 17
spec 6347 17 6348
* 69 17
= 11487 3624
refl 12473
law 12475
subst 12474 69 3623 3627 12476
= 1 11487
spec 6357 17 6358
subst 12478 12473 12466 12479 12476
subst 12470 12473 12471 12477 12480
subst 12470 12471 12083 12472 12481
refl 12467
law 12483
subst 12469 12466 12083 12482 12484
* 3735 3623
spec 4274 3623 4275
* 70 3623
* 163 1178
= 12489 4229
refl 12488
law 12491
subst 12490 70 3735 3739 12492
= 1 12489
spec 4145 3623 4285
subst 12494 12488 12452 12495 12492
subst 12465 12488 12486 12493 12496
subst 12465 12486 12467 12487 12497
subst 12465 12467 12084 12485 12498
refl 12453
law 12500
subst 12464 12452 12084 12499 12501
subst 12456 12457 12099 12462 12502
+ 12438 1
* 127 12504
+ 12454 268
= 12505 12506
spec 11009 12434 11010
spec 12507 5 12508
subst 12451 12453 12099 12503 12509
refl 12448
law 12511
subst 12450 12443 12099 12510 12512
+ 1 12445
= 12446 12514
refl 12444
law 12516
subst 12515 70 3735 3739 12517
subst 12447 12448 12105 12513 12518
spec 11009 1 11010
spec 10198 12435 12520
subst 12442 12444 12105 12519 12521
subst 12442 12105 12086 12122 12522
= 12079 268
= 12078 1
+ 12435 1
+ 12439 5
= 12527 1
+ 12434 13
+ 12438 8
+ 5 12504
= 12530 12531
* 17 3591
+ 12533 8
+ 12533 1
+ 5 12535
= 12534 12536
all 12537
spec 34 12434 1523
spec 12538 1 12539
spec 12532 5 12540
+ 12434 8
+ 12438 18
= 12543 12504
refl 12542
law 12545
subst 12544 8 13 7065 12546
+ 12439 1
+ 12438 25
= 12548 12549
+ 12533 5
+ 12551 1
= 12552 12534
all 12553
spec 23 12434 1523
spec 12554 5 12555
spec 12550 1 12556
subst 12528 12542 12529 12547 12557
subst 12528 12529 12436 12541 12558
= 12078 13
= 12077 1
* 5 12093
* 17 12096
= 12563 1
+ 5 12434
spec 5028 12434 5029
* 5 3735
+ 10183 12567
* 17 3845
+ 3655 12569
= 12570 1
+ 5 12567
+ 17 12569
= 12573 25
= 12569 1
* 64 17
spec 11103 17 11104
* 59 17
* 69 127
= 12579 3624
refl 12578
law 12581
subst 12580 59 64 12176 12582
= 1 12579
spec 84 17 12181
subst 12584 12578 12567 12585 12582
subst 12575 12578 12576 12583 12586
subst 12575 12576 12434 12577 12587
refl 12572
law 12589
subst 12574 12567 12434 12588 12590
+ 1 12569
= 12570 12592
refl 12568
law 12594
subst 12593 10183 5 10208 12595
subst 12571 12572 12565 12591 12596
spec 10215 3735 10216
subst 12564 12568 12565 12597 12598
subst 12564 12565 12435 12566 12599
= 12077 70
refl 433
law 12602
subst 12601 432 12093 12310 12603
subst 12561 12562 12435 12600 12604
refl 434
law 12606
subst 12560 433 12435 12605 12607
subst 12525 12526 12436 12559 12608
refl 435
law 12610
subst 12524 434 12436 12609 12611
subst 12433 12437 12086 12523 12612
refl 436
law 12614
subst 12432 435 12086 12613 12615
subst 12081 12414 12351 12431 12616
subst 12081 12351 12087 12413 12617
subst 12081 12087 438 12350 12618
gen 12619
gen 12620
gen 12621
mp 442 12076 12622
intro 12623
* 1302 5
* 12026 1
s 12626
= 12625 12627
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
all 12632
imp 12633 89
= 58 394
imp 12635 89
all 12636
spec 8439 208 1523
spec 250 1 1523
mp 250 12638 12639
= 128 142
imp 12641 89
all 12642
imp 12643 89
spec 4489 127 4498
+ 208 5
= 12646 17
spec 451 5 1523
+ 6 17
= 12649 1
+ 51 13
+ 183 5
= 1 12652
= 12652 1
+ 51 17
+ 12655 5
= 12656 1
+ 51 18
= 12658 246
refl 11615
law 12660
subst 12659 8 13 7065 12661
+ 12655 1
+ 51 25
= 12663 12664
spec 12131 5 12132
spec 12665 1 12666
subst 12657 11615 12651 12662 12667
= 12652 13
= 183 1
+ 5 51
spec 5028 51 5029
+ 17 51
= 1 12673
= 12673 1
s 6125
+ 17 0
s 12677
= 12678 208
refl 12676
law 12680
subst 12679 6125 5 6127 12681
addS 5 0
law 12683
subst 12675 12676 6 12682 12684
refl 12671
law 12686
subst 12674 12671 6 12685 12687
subst 12670 12671 10345 12672 12688
refl 7
law 12690
subst 12669 6 10345 12689 12691
subst 12654 12129 12651 12668 12692
subst 12653 7 12651 12693 12691
+ 246 5
spec 12131 1 12132
spec 12130 5 12696
= 12649 42
= 6 1
+ 1 51
spec 15 1 1523
spec 14 51 12701
= 1 12671
= 12671 1
+ 1 0
s 12705
= 12676 208
add0 1
law 12708
refl 12706
law 12710
subst 12707 12705 1 12709 12711
addS 1 0
law 12713
subst 12704 12706 208 12712 12714
refl 12700
law 12716
subst 12703 12700 208 12715 12717
subst 12699 12700 246 12702 12718
refl 12646
law 12720
subst 12698 208 246 12719 12721
subst 12650 12695 12651 12697 12722
subst 12650 12651 7 12694 12723
subst 12650 7 17 1523 12724
mp 12647 12648 12725
intro 12726
mp 453 12645 12727
mp 12644 12728 1523
mp 1000 12640 12729
* 2525 5
s 11997
= 12731 12732
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
* 1302 1
* 1301 1301
* 1301 12741
s 12742
= 12740 12743
imp 12744 89
all 12745
= 246 1301
imp 12747 89
all 12748
imp 12749 89
spec 376 410 1523
= 246 598
imp 12752 89
all 12753
imp 12754 89
imp 259 12755
imp 5362 12756
spec 266 183 1523
spec 12757 394 12758
mp 5358 12759 9751
mp 4579 12760 1523
mp 12750 12751 12761
* 2549 5
s 11980
= 12763 12764
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
* 591 17
* 591 2524
* 12772 12773
+ 12774 5
* 2525 12775
= 12776 12732
imp 12777 89
all 12778
imp 12779 89
* 313 1301
* 5449 12781
+ 12782 1
spec 12769 12783 1523
* 1302 12783
* 12026 12782
s 12786
= 12785 12787
spec 12778 12782 1523
= 12776 1
* 1302 12782
+ 12791 12740
* 2525 12774
+ 12793 12731
= 12794 1
+ 12791 12743
* 2524 2524
* 2524 12797
s 12798
+ 12793 12799
= 12800 1
* 543 12782
s 12802
+ 12791 12803
* 1445 12774
s 12805
+ 12793 12806
= 12807 1
+ 1302 543
* 12809 12782
s 12810
+ 2525 1445
* 12812 12774
s 12813
* 1 12774
s 12815
= 12814 12816
= 1 11996
= 11996 1
+ 313 183
* 12820 542
s 12821
+ 591 313
* 12823 549
s 12824
= 12825 1
+ 1301 543
s 12827
= 1 12812
+ 2525 1
+ 2524 1
s 12831
= 12830 12832
spec 11 1301 1523
spec 12833 543 12834
refl 12809
law 12836
subst 12829 12809 12828 12835 12837
= 12825 208
* 12823 1
+ 601 318
= 12840 12841
+ 593 5
* 12843 1
+ 9027 59
= 12844 12845
all 12846
spec 80 313 1523
spec 12847 183 12848
spec 12842 542 12849
refl 12822
law 12851
subst 12839 12821 12827 12850 12852
subst 12826 12828 12809 12838 12853
s 6220
= 11996 12855
+ 313 17
s 12857
= 1 12823
addS 313 17
law 12860
refl 12820
law 12862
subst 12859 12820 12858 12861 12863
= 593 208
+ 591 127
= 1 12866
refl 12857
law 12868
subst 12867 12857 142 1523 12869
refl 591
law 12871
subst 12865 142 12857 12870 12872
subst 10356 12858 12820 12864 12873
refl 12026
law 12875
subst 12856 591 12820 12874 12876
subst 12819 12822 12809 12854 12877
subst 12818 12026 12809 12878 12876
refl 12811
law 12880
subst 12817 12809 12026 12879 12881
+ 12791 12802
s 12883
+ 12793 12805
s 12885
= 12886 208
= 1 12813
* 12812 1
* 2525 1
* 1445 1
+ 12890 12891
= 12889 12892
+ 2549 5
* 12894 1
* 2549 1
+ 12896 59
= 12895 12897
all 12898
spec 80 1302 1523
spec 12899 543 12900
spec 12893 12782 12901
refl 12810
law 12903
subst 12888 12810 12883 12902 12904
refl 12884
law 12906
subst 12887 12883 12810 12905 12907
addS 12791 12802
law 12909
subst 12808 12884 12811 12908 12910
subst 12808 12811 12787 12882 12911
+ 12793 208
= 12800 12913
= 1 12805
= 12805 1
* 183 5449
* 542 12781
* 12917 12918
* 549 12773
* 1 12920
= 12921 12798
* 313 12772
= 1 12923
= 12923 1
* 313 5435
* 313 17
* 591 12927
= 12928 601
refl 12926
law 12930
subst 12929 5435 542 1523 12931
+ 12438 3845
+ 3623 12933
+ 5 12934
= 1 12928
= 12928 1
+ 5 3623
* 10952 12938
* 10328 10796
= 12940 1
+ 12938 12933
+ 10796 1
+ 17 12148
= 12943 12944
spec 10091 3623 10092
spec 12945 12933 12946
* 51 12938
* 127 12938
+ 12948 12949
* 51 10796
* 142 10796
+ 12951 12952
= 12953 1
+ 12938 12949
+ 10796 12952
= 12956 12943
= 12952 1
+ 3845 12438
+ 1 1173
= 12116 12960
spec 15 3845 1523
spec 12961 12438 12962
* 127 3623
+ 163 12964
* 142 1178
+ 161 12966
= 12967 1
+ 3845 12964
+ 1173 12966
= 12970 12116
= 12966 1
* 5 378
* 17 1032
= 12974 70
refl 12973
law 12976
subst 12975 378 1178 3437 12977
* 3845 17
spec 4142 17 4148
* 163 17
* 161 127
= 12982 3624
refl 12981
law 12984
subst 12983 163 3845 4152 12985
= 1 12982
spec 4158 17 4164
subst 12987 12981 12964 12988 12985
subst 12972 12981 12979 12986 12989
subst 12972 12979 12973 12980 12990
subst 12972 12973 12438 12978 12991
refl 12969
law 12993
subst 12971 12964 12438 12992 12994
+ 1 12966
= 12967 12996
refl 12965
law 12998
subst 12997 163 3845 4152 12999
subst 12968 12969 12959 12995 13000
* 142 25
+ 161 938
= 13002 13003
* 394 8
+ 903 905
= 13005 13006
all 13007
spec 74 127 1523
spec 13008 5 13009
spec 13004 3623 13010
subst 12958 12965 12959 13001 13011
subst 12958 12959 12933 12963 13012
refl 12955
law 13014
subst 12957 12949 12933 13013 13015
+ 1 12952
= 12953 13017
= 12951 1
* 51 3623
+ 10646 13020
+ 9730 11559
= 13022 1
+ 5 13020
+ 17 11559
= 13025 25
spec 56 3623 1523
refl 13024
law 13028
subst 13026 13020 3623 13027 13029
+ 1 11559
= 13022 13031
refl 13021
law 13033
subst 13032 10646 5 11573 13034
subst 13023 13024 12938 13030 13035
spec 11580 3623 11586
subst 13019 13021 12938 13036 13037
refl 12950
law 13039
subst 13018 12948 12938 13038 13040
subst 12954 12955 12942 13016 13041
spec 11680 12938 11681
subst 12941 12950 12942 13042 13043
subst 12941 12942 12935 12947 13044
* 10952 5435
* 10328 12927
= 13047 11678
= 12927 1
* 12655 5
* 10952 17
= 13051 1
+ 10646 69
+ 9730 378
= 13054 1
+ 5 69
+ 17 378
= 13057 25
refl 13056
law 13059
subst 13058 69 3623 3627 13060
= 13054 12463
refl 13053
law 13063
subst 13062 10646 5 11573 13064
subst 13055 13056 12938 13061 13065
= 11660 11663
spec 10349 17 10350
spec 13067 5 13068
subst 13052 13053 12938 13066 13069
= 12927 3735
= 313 1
spec 6626 51 6627
= 1 11148
= 11148 1
= 11152 208
add0 17
law 13077
refl 12678
law 13079
subst 13076 12677 17 13078 13080
addS 17 0
law 13082
subst 13075 12678 183 13081 13083
refl 12673
law 13085
subst 13074 12673 183 13084 13086
subst 13072 12673 12655 13073 13087
refl 5435
law 13089
subst 13071 183 12655 13088 13090
subst 13049 13050 12938 13070 13091
refl 13046
law 13093
subst 13048 5435 12938 13092 13094
* 1 12927
= 12928 13096
subst 13097 313 10952 11163 12931
subst 12937 13046 12939 13095 13098
subst 12937 12939 12935 13045 13099
subst 12936 12926 12935 13100 12931
+ 5 3845
* 12655 13102
+ 17 1173
* 10952 13104
= 13105 1
+ 3623 12438
+ 13102 13107
+ 1178 12533
+ 13104 13109
= 13110 1
+ 3845 13107
+ 5 13112
+ 1173 13109
+ 17 13114
= 13115 25
= 13114 1
+ 3623 12959
+ 1173 12533
+ 1178 13119
= 13120 12148
refl 13118
law 13122
subst 13121 12959 12933 12963 13123
+ 1173 12148
+ 1178 12116
= 13125 13126
+ 3803 8
+ 3803 1
+ 5 13129
= 13128 13130
all 13131
spec 34 3845 1523
spec 13132 3623 13133
spec 13127 12438 13134
subst 13117 13118 12934 13124 13135
refl 13113
law 13137
subst 13116 13112 12934 13136 13138
+ 13104 1
+ 17 12116
= 13140 13141
spec 10091 3845 10092
spec 13142 13107 13143
subst 13111 13113 12935 13139 13144
* 51 13102
* 17 13102
+ 13146 13147
* 51 13104
* 127 13104
+ 13149 13150
= 13151 1
+ 13102 13147
+ 13104 13150
= 13154 13140
= 13150 1
+ 69 12569
* 127 1173
+ 378 13158
= 13159 1
+ 3623 12569
+ 1178 13158
= 13162 12148
= 13158 1
* 3623 127
spec 6347 127 6348
* 378 142
= 13167 3434
refl 12579
law 13169
subst 13168 69 3623 3627 13170
= 1 13167
spec 6357 127 6358
subst 13172 12579 12569 13173 13170
subst 13164 12579 13165 13171 13174
subst 13164 13165 12438 13166 13175
refl 13161
law 13177
subst 13163 12569 12438 13176 13178
+ 1 13158
= 13159 13180
refl 13157
law 13182
subst 13181 69 3623 3627 13183
subst 13160 13161 13107 13179 13184
* 127 25
+ 378 268
= 13186 13187
spec 11009 5 11010
spec 13188 3845 13189
subst 13156 13157 13107 13185 13190
refl 13153
law 13192
subst 13155 13147 13107 13191 13193
+ 1 13150
= 13151 13195
= 13149 1
+ 10646 12242
* 51 1173
+ 9730 13199
= 13200 1
+ 5 12242
+ 17 13199
= 13203 25
spec 56 3845 1523
refl 13202
law 13206
subst 13204 12242 3845 13205 13207
+ 1 13199
= 13200 13209
refl 13198
law 13211
subst 13210 10646 5 11573 13212
subst 13201 13202 13102 13208 13213
spec 11580 3845 11586
subst 13197 13198 13102 13214 13215
refl 13148
law 13217
subst 13196 13146 13102 13216 13218
subst 13152 13153 13108 13194 13219
spec 13067 13102 13068
subst 13106 13148 13108 13220 13221
subst 13106 13108 12935 13145 13222
* 12655 5449
* 10952 12772
= 13225 11660
= 12772 1
* 10952 5
* 10328 17
= 13229 1
+ 10646 163
+ 9730 161
= 13232 1
+ 5 163
+ 17 161
= 13235 25
refl 13234
law 13237
subst 13236 163 3845 4152 13238
+ 1 161
= 13232 13240
refl 13231
law 13242
subst 13241 10646 5 11573 13243
subst 13233 13234 13102 13239 13244
spec 11680 5 11681
subst 13230 13231 13102 13245 13246
= 12772 3735
refl 5449
law 13249
subst 13248 313 10952 11163 13250
subst 13227 13228 13102 13247 13251
refl 13224
law 13253
subst 13226 5449 13102 13252 13254
* 1 12772
= 12923 13256
refl 12917
law 13258
subst 13257 183 12655 13088 13259
subst 12925 13224 13103 13255 13260
subst 12925 13103 12935 13223 13261
subst 12925 12935 12926 13101 13262
subst 12925 12926 1301 12932 13263
subst 12924 12917 1301 13264 13259
* 2524 1
= 13266 12798
= 1 12920
= 12920 1
* 542 313
* 13270 1301
* 549 591
* 13272 2524
* 1 2524
= 13273 13274
spec 6221 313 6222
refl 13271
law 13277
subst 13275 13270 1301 13276 13278
= 1 13273
* 13272 1
* 549 601
= 13281 13282
spec 6249 313 6250
spec 13283 1301 13284
subst 13280 13271 12918 13285 13278
subst 13269 13271 12741 13279 13286
refl 12918
law 13288
subst 13268 12918 12741 13287 13289
refl 12742
law 13291
subst 13267 12741 12918 13290 13292
subst 12922 1301 12917 13265 13293
* 12772 1
* 1445 13295
* 12923 4618
= 13296 13297
* 9826 59
* 598 4762
= 13299 13300
all 13301
* 9023 59
* 7881 70
= 13303 13304
all 13305
all 13306
spec 384 183 1523
spec 13307 542 13308
spec 13302 5449 13309
spec 13298 12781 13310
subst 12916 12919 12742 13294 13311
refl 12802
law 13313
subst 12915 12802 12742 13312 13314
refl 12796
law 13316
subst 12914 12742 12802 13315 13317
subst 12801 12804 12787 12912 13318
+ 12793 1
= 12794 13320
refl 12792
law 13322
subst 13321 12740 12743 1523 13323
subst 12795 12796 12787 13319 13324
+ 12774 1
* 2525 13326
+ 12793 12890
= 13327 13328
* 2549 8
+ 12763 12896
= 13330 13331
all 13332
spec 74 1302 1523
spec 13333 12782 13334
spec 13329 1 13335
subst 12790 12792 12787 13325 13336
mp 12788 12789 13337
intro 13338
mp 12780 12784 13339
intro 13340
mp 12771 1523 13341
intro 13342
gen 13343
mp 12746 12762 13344
intro 13345
dne 13346
mp 12739 1523 13347
intro 13348
gen 13349
mp 12637 12730 13350
intro 13351
dne 13352
mp 12634 1523 13353
intro 13354
gen 13355
mp 408 1523 13356
intro 13357
dne 13358
intro 13359
intro 13360
intro 13361
intro 13362
gen 13363
gen 13364
gen 13365
gen 13366
mp 431 12624 13367
intro 13368
* 1032 69
= 13370 1
* 127 83
* 127 69
* 142 13373
= 13374 1
* 127 11102
* 161 163
= 1 13377
spec 4158 70 4164
refl 380
law 13380
subst 13378 380 13376 13379 13381
= 13374 938
= 13373 1
* 17 163
= 1 13385
= 13385 1
= 13385 70
refl 11102
law 13389
subst 13388 70 3735 3739 13390
subst 13387 12567 12434 12588 13391
subst 13386 11102 12434 13392 13390
* 17 64
= 12964 1
* 1 69
= 12973 59
refl 13396
law 13398
subst 13397 69 3623 3627 13399
* 3735 5
spec 4274 5 4275
* 70 5
= 12981 3735
refl 13403
law 13405
subst 13404 70 3735 3739 13406
= 1 12981
spec 4145 5 4285
subst 13408 13403 13394 13409 13406
subst 13395 13403 13401 13407 13410
subst 13395 13401 13396 13402 13411
subst 13395 13396 12434 13400 13412
= 13373 268
refl 83
law 13415
subst 13414 59 64 12176 13416
subst 13384 13394 12434 13413 13417
subst 13384 12434 11102 13393 13418
refl 13372
law 13420
subst 13383 83 11102 13419 13421
subst 13375 13376 380 13382 13422
spec 11495 59 11496
subst 13371 13372 380 13423 13424
gen 13425
gen 13426
gen 13427
gen 13428
mp 385 13369 13429
intro 13430
* 17 12082
s 13432
= 5438 13433
imp 13434 89
all 13435
imp 13436 89
s 59
* 6 13438
= 13439 371
spec 13435 13438 1523
s 64
* 208 13442
* 1 1
* 1 13444
s 13445
= 13443 13446
s 6
* 6 5
s 13449
* 13448 13450
= 13451 1
+ 13444 13445
+ 13444 13453
+ 13444 13454
+ 1 13455
+ 1 13456
+ 1 13457
+ 51 13458
+ 51 13459
* 208 208
* 208 13461
s 13462
* 6 6
* 6 13464
s 13465
= 1 13466
= 13466 1
+ 13459 51
+ 369 370
+ 369 13470
+ 369 13471
+ 5 13472
+ 5 13473
+ 5 13474
+ 51 13475
+ 13476 51
= 13477 1
+ 13458 51
+ 51 13479
+ 13475 51
+ 51 13481
= 13482 246
= 13481 1
+ 51 13457
+ 1 13485
spec 11616 13457 11618
+ 13457 51
+ 1 13488
+ 13474 51
+ 5 13490
= 13491 8
= 13490 1
+ 51 13456
+ 1 13494
spec 11616 13456 11618
+ 13456 51
+ 1 13497
+ 13473 51
+ 5 13499
= 13500 8
= 13499 1
+ 51 13455
+ 1 13503
spec 11616 13455 11618
+ 13455 51
+ 1 13506
+ 13472 51
+ 5 13508
= 13509 8
= 13508 1
+ 51 13454
+ 13444 13512
+ 369 246
+ 369 1
+ 51 13515
= 13514 13516
+ 12082 8
+ 12082 1
+ 5 13519
= 13518 13520
all 13521
spec 34 13444 1523
spec 13522 51 13523
spec 13517 13454 13524
+ 13454 51
+ 13444 13526
+ 13471 51
+ 369 13528
= 13529 13515
= 13528 1
+ 51 13453
+ 13444 13532
spec 13517 13453 13524
+ 13453 51
+ 13444 13535
+ 13470 51
+ 369 13537
= 13538 13515
= 13537 1
+ 51 13445
+ 13444 13541
spec 13517 13445 13524
+ 13445 51
+ 13444 13544
+ 370 51
+ 369 13546
= 13547 13515
+ 370 1
+ 1 370
= 13549 13550
spec 15 13445 1523
spec 13551 51 13552
refl 13545
law 13554
subst 13548 13544 13541 13553 13555
+ 13470 1
+ 369 13549
= 13557 13558
+ 12082 5
+ 13560 1
= 13561 13518
all 13562
spec 23 13444 1523
spec 13563 13445 13564
spec 13559 51 13565
subst 13540 13545 13542 13556 13566
subst 13540 13542 13532 13543 13567
refl 13536
law 13569
subst 13539 13535 13532 13568 13570
+ 13471 1
+ 369 13557
= 13572 13573
spec 13563 13453 13564
spec 13574 51 13575
subst 13531 13536 13533 13571 13576
subst 13531 13533 13512 13534 13577
refl 13527
law 13579
subst 13530 13526 13512 13578 13580
+ 13472 1
+ 369 13572
= 13582 13583
spec 13563 13454 13564
spec 13584 51 13585
subst 13511 13527 13513 13581 13586
subst 13511 13513 13503 13525 13587
refl 13507
law 13589
subst 13510 13506 13503 13588 13590
+ 13473 1
+ 5 13582
= 13592 13593
spec 22 13455 10133
spec 13594 51 13595
subst 13502 13507 13504 13591 13596
subst 13502 13504 13494 13505 13597
refl 13498
law 13599
subst 13501 13497 13494 13598 13600
+ 13474 1
+ 5 13592
= 13602 13603
spec 22 13456 10133
spec 13604 51 13605
subst 13493 13498 13495 13601 13606
subst 13493 13495 13485 13496 13607
refl 13489
law 13609
subst 13492 13488 13485 13608 13610
+ 13475 1
+ 5 13602
= 13612 13613
spec 22 13457 10133
spec 13614 51 13615
subst 13484 13489 13486 13611 13616
subst 13484 13486 13459 13487 13617
refl 13480
law 13619
subst 13483 13479 13459 13618 13620
+ 13476 1
+ 51 13612
= 13622 13623
spec 12131 13458 12132
spec 13624 51 13625
subst 13478 13480 13460 13621 13626
s 13459
= 1 13477
+ 13459 0
s 13630
+ 13476 0
s 13632
= 13633 208
add0 13459
law 13635
refl 13631
law 13637
subst 13634 13630 13459 13636 13638
addS 13459 0
law 13640
subst 13478 13631 13628 13639 13641
refl 13469
law 13643
subst 13629 13469 13628 13642 13644
= 13466 208
= 13465 1
+ 1 13444
+ 1 13648
+ 51 13649
* 246 13650
+ 5 369
+ 5 13652
+ 51 13653
* 10345 13654
= 13655 1
+ 1 13454
+ 13650 13657
+ 5 13471
+ 13654 13659
= 13660 1
+ 13649 13657
+ 51 13662
+ 13653 13659
+ 51 13664
= 13665 246
= 13664 1
+ 13648 13657
+ 1 13668
+ 13652 13659
+ 5 13670
= 13671 8
= 13670 1
+ 13444 13657
+ 1 13674
+ 369 13659
+ 5 13676
= 13677 8
+ 369 8
+ 5 13515
= 13679 13680
spec 13522 1 13523
spec 13681 13454 13682
refl 13675
law 13684
subst 13678 13674 13456 13683 13685
+ 13652 1
= 13687 13680
spec 22 13444 10133
spec 13688 13657 13689
subst 13673 13675 13457 13686 13690
refl 13669
law 13692
subst 13672 13668 13457 13691 13693
+ 13653 1
+ 5 13687
= 13695 13696
spec 22 13648 10133
spec 13697 13657 13698
subst 13667 13669 13458 13694 13699
refl 13663
law 13701
subst 13666 13662 13458 13700 13702
+ 13654 1
+ 51 13695
= 13704 13705
spec 12131 13649 12132
spec 13706 13657 13707
subst 13661 13663 13459 13703 13708
* 51 13650
* 1 13650
+ 13710 13711
* 51 13654
* 5 13654
+ 13713 13714
= 13715 1
+ 13650 13711
+ 13654 13714
= 13718 13704
= 13714 1
* 1 13649
+ 52 13721
* 5 13653
+ 10183 13723
= 13724 1
+ 1 13721
+ 5 13723
= 13727 8
= 13723 1
* 1 13648
+ 13444 13730
* 5 13652
+ 369 13732
= 13733 13515
* 5 8
+ 369 59
= 13735 13736
spec 73 1 10236
spec 13737 13444 13738
refl 13731
law 13740
subst 13734 13730 13453 13739 13741
spec 13737 13648 13738
subst 13729 13731 13454 13742 13743
refl 13726
law 13745
subst 13728 13721 13454 13744 13746
+ 1 13723
= 13724 13748
refl 13722
law 13750
subst 13749 52 1 10244 13751
subst 13725 13726 13657 13747 13752
spec 10251 13649 10252
subst 13720 13722 13657 13753 13754
refl 13717
law 13756
subst 13719 13711 13657 13755 13757
+ 1 13714
= 13715 13759
= 13713 1
* 51 13649
+ 12239 13762
* 51 13653
+ 12239 13764
= 13765 1
+ 51 13762
+ 51 13764
= 13768 246
= 13764 1
* 51 13648
+ 55 13771
* 51 13652
+ 10646 13773
= 13774 1
+ 1 13771
+ 5 13773
= 13777 8
= 13773 1
* 51 13444
+ 55 13780
* 51 369
+ 10646 13782
= 13783 1
+ 1 13780
+ 5 13782
= 13786 8
spec 56 13444 1523
refl 13785
law 13789
subst 13787 13780 13444 13788 13790
+ 1 13782
= 13783 13792
refl 13781
law 13794
subst 13793 55 1 10724 13795
subst 13784 13785 13648 13791 13796
spec 11584 1 11585
spec 11583 13444 13798
subst 13779 13781 13648 13797 13799
refl 13776
law 13801
subst 13778 13771 13648 13800 13802
+ 1 13773
= 13774 13804
refl 13772
law 13806
subst 13805 55 1 10724 13807
subst 13775 13776 13649 13803 13808
spec 11583 13648 13798
subst 13770 13772 13649 13809 13810
refl 13767
law 13812
subst 13769 13762 13649 13811 13813
+ 1 13764
= 13765 13815
refl 13763
law 13817
subst 13816 12239 51 12254 13818
subst 13766 13767 13650 13814 13819
spec 12261 13649 12262
subst 13761 13763 13650 13820 13821
refl 13712
law 13823
subst 13760 13710 13650 13822 13824
subst 13716 13717 13658 13758 13825
spec 10349 1 10350
spec 10348 13650 13827
subst 13656 13712 13658 13826 13828
subst 13656 13658 13459 13709 13829
* 246 13461
* 10345 13464
= 13832 10346
= 13464 1
* 246 246
* 10345 10345
= 13836 1
+ 246 13648
spec 12130 13648 12696
* 1 246
+ 12259 13840
* 51 10345
* 5 10345
+ 13842 13843
= 13844 1
+ 246 13840
+ 10345 13843
= 13847 12129
= 13843 1
+ 52 13444
+ 10183 369
+ 1 369
= 13851 13852
refl 13850
law 13854
subst 13853 52 1 10244 13855
spec 10251 1 10252
subst 13849 13850 13648 13856 13857
refl 13846
law 13859
subst 13848 13840 13648 13858 13860
+ 1 13843
= 13844 13862
= 13842 1
+ 12239 10646
= 13865 1
+ 51 55
+ 51 10646
= 13868 246
refl 13867
law 13870
subst 13869 55 1 10724 13871
+ 1 10646
= 13865 13873
refl 12260
law 13875
subst 13874 12239 51 12254 13876
subst 13866 13867 246 13872 13877
spec 12261 1 12262
subst 13864 12260 246 13878 13879
refl 13841
law 13881
subst 13863 12259 246 13880 13882
subst 13845 13846 13838 13861 13883
spec 10348 246 13827
subst 13837 13841 13838 13884 13885
subst 13837 13838 13650 13839 13886
* 246 208
* 10345 6
= 13889 10346
refl 13888
law 13891
subst 13890 208 246 12719 13892
* 1 6
= 13464 13894
refl 13461
law 13896
subst 13895 208 246 12719 13897
subst 13834 13888 13835 13893 13898
subst 13834 13835 13650 13887 13899
refl 13831
law 13901
subst 13833 13461 13650 13900 13902
* 1 13464
= 13465 13904
refl 13462
law 13906
subst 13905 208 246 12719 13907
subst 13647 13831 13651 13903 13908
subst 13647 13651 13459 13830 13909
refl 13463
law 13911
subst 13646 13462 13459 13910 13912
subst 13468 13628 13469 13645 13913
subst 13468 13469 13460 13627 13914
subst 13467 13463 13460 13915 13912
+ 51 246
+ 51 13648
* 13917 13918
+ 51 10345
+ 51 13652
* 13920 13921
= 13922 1
+ 1 13657
+ 51 13924
+ 13918 13925
+ 5 13659
+ 51 13927
+ 13921 13928
= 13929 1
+ 13648 13925
+ 51 13931
+ 13652 13928
+ 51 13933
= 13934 246
= 13933 1
+ 13444 13925
+ 1 13937
+ 369 13928
+ 5 13939
= 13940 8
= 13939 1
+ 13444 13924
+ 51 13943
+ 369 13927
+ 51 13945
= 13946 246
= 13945 1
spec 13681 13657 13682
subst 13948 13675 13457 13686 13949
refl 13944
law 13951
subst 13947 13943 13457 13950 13952
spec 13517 13924 13524
subst 13942 13944 13485 13953 13954
refl 13938
law 13956
subst 13941 13937 13485 13955 13957
spec 13688 13925 13689
subst 13936 13938 13486 13958 13959
subst 13936 13486 13459 13487 13960
refl 13932
law 13962
subst 13935 13931 13459 13961 13963
+ 13921 1
+ 51 13687
= 13965 13966
spec 12131 13648 12132
spec 13967 13925 13968
subst 13930 13932 13460 13964 13969
* 51 13918
* 246 13918
+ 13971 13972
* 51 13921
* 10345 13921
+ 13974 13975
= 13976 1
+ 13918 13972
+ 13921 13975
= 13979 13965
= 13975 1
+ 1 13453
+ 13918 13982
+ 5 13470
+ 13921 13984
= 13985 1
+ 13648 13982
+ 51 13987
+ 13652 13984
+ 51 13989
= 13990 246
= 13989 1
+ 13444 13982
+ 1 13993
+ 369 13984
+ 5 13995
= 13996 8
spec 13681 13453 13682
refl 13994
law 13999
subst 13997 13993 13657 13998 14000
spec 13688 13982 13689
subst 13992 13994 13924 14001 14002
refl 13988
law 14004
subst 13991 13987 13924 14003 14005
spec 13967 13982 13968
subst 13986 13988 13925 14006 14007
* 1 13918
+ 13971 14009
* 5 13921
+ 13974 14011
= 14012 1
+ 13918 14009
+ 13921 14011
= 14015 13965
= 14011 1
+ 52 13730
+ 10183 13732
= 14019 1
+ 1 13730
+ 5 13732
= 14022 8
refl 14021
law 14024
subst 14023 13730 13453 13739 14025
+ 1 13732
= 14019 14027
refl 14018
law 14029
subst 14028 52 1 10244 14030
subst 14020 14021 13982 14026 14031
spec 10251 13648 10252
subst 14017 14018 13982 14032 14033
refl 14014
law 14035
subst 14016 14009 13982 14034 14036
+ 1 14011
= 14012 14038
= 13974 1
+ 12239 13771
+ 12239 13773
= 14042 1
+ 51 13771
+ 51 13773
= 14045 246
refl 14044
law 14047
subst 14046 13771 13648 13800 14048
= 14042 13804
refl 14041
law 14051
subst 14050 12239 51 12254 14052
subst 14043 14044 13918 14049 14053
spec 12261 13648 12262
subst 14040 14041 13918 14054 14055
refl 14010
law 14057
subst 14039 13971 13918 14056 14058
subst 14013 14014 13983 14037 14059
spec 10348 13918 13827
subst 13981 14010 13983 14060 14061
subst 13981 13983 13925 14008 14062
refl 13978
law 14064
subst 13980 13972 13925 14063 14065
+ 1 13975
= 13976 14067
refl 13973
law 14069
subst 14068 13971 13918 14056 14070
subst 13977 13978 13926 14066 14071
* 13920 1
+ 55 10346
= 14073 14074
spec 10349 246 10350
spec 14075 13918 14076
subst 13923 13973 13926 14072 14077
subst 13923 13926 13460 13970 14078
* 208 1
s 14080
* 13917 14081
* 13920 13450
= 14083 14073
= 13450 1
+ 13648 51
+ 13652 51
= 14087 1
+ 51 13444
+ 1 14089
spec 11616 13444 11618
+ 13444 51
+ 1 14092
+ 369 51
+ 5 14094
= 14095 8
= 13515 13852
spec 15 13444 1523
spec 14097 51 14098
refl 14093
law 14100
subst 14096 14092 14089 14099 14101
spec 13688 51 13689
subst 14088 14093 14090 14102 14103
subst 14088 14090 13918 14091 14104
s 13648
= 1 14087
+ 13648 0
s 14108
+ 13652 0
s 14110
= 14111 208
add0 13648
law 14113
refl 14109
law 14115
subst 14112 14108 13648 14114 14116
addS 13648 0
law 14118
subst 14088 14109 14106 14117 14119
refl 14086
law 14121
subst 14107 14086 14106 14120 14122
= 13450 208
= 13449 1
* 246 1
* 10345 5
= 14127 1
+ 55 13444
+ 10646 369
= 14130 13852
refl 14129
law 14132
subst 14131 55 1 10724 14133
spec 10348 1 13827
subst 14128 14129 13648 14134 14135
= 13449 64
refl 14080
law 14138
subst 14137 208 246 12719 14139
subst 14125 14126 13648 14136 14140
refl 14081
law 14142
subst 14124 14080 13648 14141 14143
subst 14085 14106 14086 14123 14144
subst 14085 14086 13918 14105 14145
refl 14082
law 14147
subst 14084 14081 13918 14146 14148
* 1 13450
= 13451 14150
s 208
= 13448 1
+ 246 51
+ 10345 51
= 14155 1
+ 51 12700
+ 51 12671
= 14158 246
refl 14157
law 14160
subst 14159 12700 246 12702 14161
spec 12130 51 12696
subst 14156 14157 13917 14162 14163
s 246
= 1 14155
+ 246 0
s 14167
+ 10345 0
s 14169
= 14170 208
add0 246
law 14172
refl 14168
law 14174
subst 14171 14167 246 14173 14175
addS 246 0
law 14177
subst 14156 14168 14165 14176 14178
refl 14154
law 14180
subst 14166 14154 14165 14179 14181
= 13448 208
refl 14152
law 14184
subst 14183 208 246 12719 14185
subst 14153 14165 14154 14182 14186
subst 14153 14154 13917 14164 14187
* 14152 14081
refl 14189
law 14190
subst 14151 14152 13917 14188 14191
subst 13452 14082 13919 14149 14192
subst 13452 13919 13460 14079 14193
subst 13452 13460 13463 13916 14194
subst 13447 208 5 7584 14195
mp 13440 13441 14196
intro 14197
mp 13437 1523 14198
intro 14199
gen 14200
mp 211 7577 14201
intro 14202
dne 14203
intro 14204
gen 14205
mp 377 13431 14206
intro 14207
spec 213 1 1523
mp 207 14209 5705
intro 14210
gen 14211
mp 368 14208 14212
intro 14213
imp 346 89
all 14215
= 8838 17
imp 14217 89
all 14218
imp 14219 89
imp 14220 89
imp 646 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
* 208 5
spec 330 14227 1523
spec 14226 17 14228
imp 654 89
all 14230
imp 14231 89
spec 14230 1 1523
imp 8845 654
* 411 1
+ 14235 5
= 14236 542
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
imp 1269 14241
imp 14242 89
imp 14243 1278
all 14244
= 339 549
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
imp 337 14250
imp 14251 89
= 549 348
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
imp 337 14257
imp 14258 89
imp 14252 14259
all 14260
all 14261
spec 359 127 1523
spec 14262 17 14263
spec 14245 5 14264
spec 14234 1 14265
mp 346 14266 1523
mp 355 14233 14267
intro 14268
mp 14232 1523 14269
intro 14270
gen 14271
mp 14216 14229 14272
intro 14273
dne 14274
gen 14275
gen 14276
gen 14277
mp 366 14214 14278
intro 14279
mp 345 1523 8972
intro 14281
dne 14282
mp 337 1523 14283
mp 343 1523 1523
intro 14285
intro 14286
mp 345 1523 14287
intro 14288
dne 14289
spec 494 1 1523
= 1 8985
subst 14292 339 142 1523 8993
subst 3069 339 348 8994 14293
mp 349 14291 14294
intro 14295
mp 496 1523 14296
intro 14297
gen 14298
mp 342 14290 14299
intro 14300
dne 14301
mp 352 14284 14302
intro 14303
intro 14304
gen 14305
gen 14306
gen 14307
gen 14308
mp 360 14280 14309
intro 14310
= 319 183
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
imp 317 14316
imp 14317 89
imp 14318 89
all 14319
imp 14320 89
imp 329 14321
all 14322
= 7589 0
imp 14324 89
all 14325
imp 14326 89
imp 14327 89
imp 7588 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
ind 329
+ 58 0
= 14335 0
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
imp 250 14340
imp 14341 89
spec 14331 0 1523
mp 250 1523 12639
* 208 0
+ 14345 0
= 14346 0
spec 14337 0 1523
* 6 0
+ 14349 0
= 14350 1
mul0 208
law 14352
add0 14345
law 14354
subst 14351 14345 0 14353 14355
mp 14347 14348 14356
intro 14357
mp 14339 14344 14358
intro 14359
mp 14342 14343 14360
intro 14361
mp 14333 14334 14362
+ 601 5
= 14364 313
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
imp 4481 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
mp 323 1523 1523
intro 14375
intro 14376
mp 325 1523 14377
intro 14378
dne 14379
+ 9027 5
= 14381 591
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
imp 7615 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
= 6 313
imp 14392 89
+ 2061 1
= 14394 591
imp 14395 89
all 14396
imp 14397 89
+ 601 183
= 14399 313
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
imp 14398 14404
imp 14405 89
spec 14389 6 1523
imp 12670 89
+ 1333 1
= 14409 5
imp 14410 89
all 14411
imp 14412 89
imp 14408 14413
imp 2259 14414
spec 225 6 1523
spec 14415 313 14416
mp 2080 14417 1523
mp 14393 14418 1523
mp 14398 1523 14419
+ 318 6
= 14421 183
spec 14401 1 1523
+ 598 183
= 14424 1
s 319
s 9016
= 14427 208
refl 14426
law 14429
subst 14428 319 17 1523 14430
addS 318 5
law 14432
subst 14425 14426 183 14431 14433
mp 14422 14423 14434
intro 14435
mp 14403 14420 14436
intro 14437
mp 14406 14407 14438
intro 14439
mp 14391 1523 14440
intro 14441
+ 601 0
= 14443 313
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
imp 5362 14448
imp 14449 89
spec 14389 0 1523
spec 250 127 1523
mp 5362 1523 14452
* 313 208
+ 14454 0
= 14455 183
spec 14445 208 1523
+ 9441 0
= 14458 1
+ 318 313
= 9285 1
+ 64 1
+ 64 183
= 14462 14463
= 1 591
= 1 183
refl 6
law 14467
subst 14466 6 313 1523 14468
refl 313
law 14470
subst 14465 313 6 14469 14471
+ 58 6
refl 14473
law 14474
subst 14464 6 313 14472 14475
subst 14461 14421 183 14434 14476
mulS 313 1
law 14478
add0 14454
law 14480
subst 14459 14454 14460 14479 14481
subst 14459 14460 183 14477 14482
mp 14456 14457 14483
intro 14484
mp 14447 14453 14485
intro 14486
mp 14450 14451 14487
intro 14488
mp 14391 1523 14489
intro 14490
mp 14393 14442 14491
intro 14492
dne 14493
mp 14391 1523 14494
intro 14495
gen 14496
mp 322 14380 14497
intro 14498
dne 14499
intro 14500
mp 325 1523 9175
intro 14502
dne 14503
mp 317 14501 14504
mp 14374 1523 14505
intro 14506
gen 14507
mp 328 1523 14508
intro 14509
dne 14510
intro 14511
gen 14512
mp 14323 14363 14513
gen 14514
mp 331 14311 14515
intro 14516
= 8 313
imp 14518 89
all 14519
imp 14520 89
imp 14521 298
imp 259 14522
all 14523
imp 14524 302
imp 14525 89
imp 14526 89
imp 259 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
imp 310 14532
all 14533
imp 784 298
imp 259 14535
all 14536
imp 14537 215
imp 14538 89
imp 14539 89
imp 259 14540
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
ind 310
= 59 183
imp 14547 89
all 14548
imp 14549 89
imp 784 14550
imp 259 14551
all 14552
imp 117 89
imp 14553 14554
imp 14555 89
imp 14556 89
imp 250 14557
imp 14558 89
spec 14543 208 1523
= 246 0
imp 14561 89
all 14562
imp 14563 89
spec 196 0 1523
spec 5367 1 5368
spec 5366 0 14566
mp 259 14567 1523
mp 784 14568 1523
mp 14564 14565 14569
intro 14570
dne 14571
intro 14572
intro 14573
gen 14574
mp 14553 1523 14575
mp 117 14576 8820
intro 14577
mp 14556 14344 14578
intro 14579
mp 14559 14560 14580
intro 14581
mp 14545 14546 14582
= 8 591
imp 14584 89
all 14585
imp 14586 89
imp 14587 298
imp 259 14588
all 14589
imp 665 89
imp 14590 14591
imp 14592 89
imp 14593 89
imp 259 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
* 5 183
= 246 14600
imp 14601 89
all 14602
imp 14603 89
* 17 313
= 59 14605
imp 14606 89
all 14607
imp 14608 89
imp 14521 14609
imp 259 14610
all 14611
= 128 14600
imp 14613 89
all 14614
imp 14615 89
imp 14616 89
imp 14612 14617
imp 14618 89
imp 14619 89
imp 14604 14620
imp 14621 89
spec 14597 13894 1523
spec 266 1 1523
spec 265 6 14624
mp 259 14625 1523
spec 250 5 1523
mp 5725 14626 14627
mp 14604 1523 14628
imp 14466 89
spec 3640 183 3642
imp 393 446
imp 259 14632
spec 14633 1 1523
mp 259 14634 1523
spec 281 17 4482
spec 224 183 9543
mp 14521 14637 1523
mp 14630 14638 1523
mp 317 14636 14639
mp 294 14635 14640
mp 298 14631 14641
mp 14609 1523 14642
intro 14643
= 64 14600
spec 14607 5 1523
= 3735 14605
subst 2126 1 183 1523 2223
* 1 313
= 318 14649
spec 66 183 1523
spec 14650 5 14651
subst 14647 183 1 14648 14652
mp 14645 14646 14653
intro 14654
mp 14609 1523 14655
intro 14656
mp 14630 14644 14657
intro 14658
dne 14659
intro 14660
intro 14661
gen 14662
mp 14612 1523 14663
= 8 14600
imp 14665 89
all 14666
imp 14667 89
spec 7809 1 7810
spec 2323 13894 14669
mp 136 14670 1523
spec 289 1 1523
spec 288 6 14672
mp 5725 14673 14627
mp 14668 14671 14674
mp 14616 14664 14675
intro 14676
mp 14619 14629 14677
intro 14678
mp 14622 14623 14679
intro 14680
intro 14681
mp 136 1523 1523
intro 14683
intro 14684
mp 303 1523 14685
intro 14686
dne 14687
mp 136 14682 14688
intro 14689
mp 301 1523 1523
intro 14691
intro 14692
mp 303 1523 14693
intro 14694
dne 14695
mp 301 14690 14696
intro 14697
mp 304 1523 1523
intro 14699
intro 14700
mp 306 1523 14701
intro 14702
dne 14703
mp 304 14698 14704
intro 14705
mp 306 1523 8324
intro 14707
dne 14708
mp 259 14706 14709
intro 14710
mp 307 14711 1523
mp 14599 1523 14712
intro 14713
gen 14714
mp 309 1523 14715
intro 14716
dne 14717
intro 14718
gen 14719
mp 14534 14583 14720
gen 14721
mp 312 14517 14722
intro 14723
+ 3655 1
= 14725 69
imp 14726 89
all 14727
imp 14728 89
= 25 3655
imp 14730 89
all 14731
imp 14732 89
= 128 10997
imp 14734 89
all 14735
imp 14736 89
+ 10997 1
= 14738 5
imp 14739 89
all 14740
imp 14741 89
imp 14742 136
imp 14737 14743
spec 2324 10183 2325
spec 14744 59 14745
= 5 10183
spec 9546 10183 9547
= 1 3655
refl 10183
law 14750
subst 14749 10183 5 10208 14751
mp 14747 14748 14752
mp 14733 14746 14753
= 14738 163
imp 14755 89
all 14756
imp 14757 89
imp 259 14758
imp 1534 14759
= 162 936
imp 14761 89
all 14762
imp 14763 89
imp 123 14764
imp 1538 14765
all 14766
= 4956 163
imp 14768 89
all 14769
imp 14770 89
imp 123 14771
imp 5410 14772
all 14773
all 14774
spec 172 5 1523
spec 14775 5 14776
spec 14767 51 14777
spec 14760 1 14778
mp 4378 14779 4396
mp 259 14780 1523
mp 14729 14754 14781
intro 14782
gen 14783
gen 14784
mp 290 14724 14785
intro 14786
+ 12673 1
= 14788 12671
imp 14789 89
all 14790
imp 14791 89
= 7100 18
imp 14793 89
all 14794
imp 14795 89
imp 14796 2321
all 14797
spec 181 5 1523
spec 14798 1 14799
spec 179 51 14800
= 184 12671
imp 14802 89
all 14803
imp 14804 89
= 14788 183
imp 14806 89
all 14807
imp 14808 89
+ 11148 1
= 14810 313
imp 14811 89
all 14812
imp 14813 89
= 14810 5
imp 14815 89
all 14816
imp 14817 89
imp 2259 14818
imp 14814 14819
+ 10357 1
= 14821 17
imp 14822 89
all 14823
imp 14824 89
= 14821 5
imp 14826 89
all 14827
imp 14828 89
imp 123 14829
imp 14825 14830
all 14831
spec 140 12671 1523
spec 14832 6 14833
spec 14820 12700 14834
= 12671 6
imp 12675 14818
spec 125 12671 1523
spec 14837 6 14838
subst 14466 6 10345 12689 14468
subst 12675 10345 6 14840 12672
mp 14836 14839 14841
mp 14809 14835 14842
= 7 12671
imp 14844 89
all 14845
imp 14846 89
imp 201 2259
imp 5422 14848
spec 2272 208 2273
spec 14849 12700 14850
mp 188 14851 1523
= 208 12700
imp 12699 201
spec 125 208 1523
spec 14854 12700 14855
subst 12703 12700 246 12702 12717
subst 12699 246 12700 14857 12719
mp 14853 14856 14858
mp 14847 14852 14859
mp 14805 14843 14860
mp 14792 14801 14861
intro 14862
gen 14863
gen 14864
mp 283 14787 14865
intro 14866
= 938 378
imp 14868 89
all 14869
imp 14870 89
* 127 64
= 14872 69
spec 14869 64 1523
* 142 3623
= 14875 1
* 268 5
* 936 17
= 14878 3735
refl 14877
law 14880
subst 14879 268 17 1523 14881
= 1 14878
spec 4257 5 4258
subst 14883 14877 14872 14884 14881
subst 14876 14877 69 14882 14885
mp 14873 14874 14886
intro 14887
mp 14871 1523 14888
intro 14889
gen 14890
mp 271 1523 14891
intro 14892
dne 14893
intro 14894
gen 14895
gen 14896
gen 14897
mp 280 14867 14898
intro 14899
+ 12239 1
= 14901 69
imp 14902 89
all 14903
imp 14904 89
= 246 12239
imp 14906 89
all 14907
imp 14908 89
= 14901 5
imp 14910 89
all 14911
imp 14912 89
imp 14913 259
imp 14909 14914
spec 5367 12239 5368
spec 14915 59 14916
= 51 12239
= 51 1
imp 14919 259
spec 125 51 1523
spec 14920 12239 14921
= 1 12239
refl 12239
law 14924
subst 14923 12239 51 12254 14925
mp 14918 14922 14926
mp 14909 14917 14927
= 14901 163
imp 14929 89
all 14930
imp 14931 89
imp 259 14932
imp 523 14933
= 9731 936
imp 14935 89
all 14936
imp 14937 89
imp 123 14938
imp 389 14939
all 14940
spec 9746 5 9747
spec 14941 51 14942
spec 14934 1 14943
mp 255 14944 1523
mp 259 14945 1523
mp 14905 14928 14946
intro 14947
intro 14948
gen 14949
gen 14950
mp 267 14900 14951
intro 14952
gen 5731
mp 251 14953 14954
intro 14955
imp 132 89
= 236 235
= 235 4107
imp 14959 4545
imp 12644 14960
= 4107 236
imp 14962 1047
imp 2321 14963
all 14964
spec 241 5 1523
spec 14965 17 14966
spec 14961 1 14967
imp 14591 393
spec 221 17 1523
spec 14969 5 14970
mp 14957 14971 1523
mp 405 14968 14972
* 127 6
= 1 14974
refl 235
law 14976
subst 14975 235 236 1523 14977
mp 14958 14973 14978
subst 832 5 17 14979 4073
mp 37 1523 14980
intro 14981
= 4107 235
imp 14983 9015
imp 147 14984
* 142 208
= 14986 236
imp 14987 5173
imp 7119 14988
all 14989
spec 241 17 1523
spec 14990 5 14991
spec 14985 1 14992
mp 132 14993 1523
mp 237 14994 1523
mp 37 1523 14995
intro 14996
mp 14957 14982 14997
intro 14998
dne 14999
intro 15000
gen 15001
gen 15002
gen 15003
mp 245 14956 15004
intro 15005
= 13894 0
= 142 143
= 1 10361
refl 4899
law 15010
subst 15009 4899 127 4901 15011
subst 15008 0 1 5703 15012
subst 7209 128 17 1523 15013
intro 15014
= 14462 0
= 10828 0
imp 15017 206
spec 233 64 1523
spec 15018 1 15019
+ 3623 5
= 15021 1
= 1 14600
mulS 1 5
law 15024
refl 13894
law 15026
subst 15023 13894 14462 15025 15027
subst 15022 13894 0 1523 15028
mp 15016 15020 15029
mp 206 15015 15030
intro 15031
+ 14974 13894
+ 14974 0
= 15033 15034
+ 1 14600
= 15036 12705
= 14600 0
imp 15037 15038
+ 1 14605
= 15040 13
= 14605 5
imp 15041 15042
all 15043
spec 46 13894 1523
spec 15044 0 15045
spec 15039 14974 15046
* 142 183
+ 15048 14600
= 15049 1
* 128 6
* 6971 183
= 15052 1
* 17 6
* 127 183
= 15055 1
+ 15048 0
= 1 15057
add0 14974
law 15059
refl 15034
law 15061
subst 15058 15034 14974 15060 15062
= 1 15048
refl 14974
law 15065
subst 15064 14974 15054 1523 15066
subst 15056 14974 15034 15063 15067
* 1 183
= 15052 15069
refl 15051
law 15071
subst 15070 128 17 1523 15072
subst 15053 15054 15034 15068 15073
+ 3845 127
+ 64 15075
+ 1 15076
= 1 15052
* 6625 10345
+ 5 142
* 15080 12655
= 15081 1
+ 1 64
+ 15083 15075
+ 12938 1
+ 5 10828
= 15085 15086
spec 22 64 10133
spec 15087 15075 15088
* 1 10345
* 127 10345
+ 15090 15091
* 5 12655
* 142 12655
+ 15093 15094
= 15095 1
+ 15083 15091
+ 12938 15094
= 15098 15085
= 15094 1
+ 127 3845
spec 6209 3845 6210
+ 10997 163
+ 3683 161
= 15104 1
+ 127 163
+ 142 161
= 15107 143
refl 15106
law 15109
subst 15108 163 3845 4152 15110
= 15104 13240
spec 53 127 1523
refl 15103
law 15114
subst 15112 10997 127 15113 15115
subst 15105 15106 15101 15111 15116
* 142 246
+ 3683 938
= 15118 15119
spec 13008 51 13009
spec 15120 5 15121
subst 15100 15103 15101 15117 15122
subst 15100 15101 15075 15102 15123
refl 15097
law 15125
subst 15099 15091 15075 15124 15126
+ 1 15094
= 15095 15128
= 15093 1
+ 52 64
+ 10183 3623
+ 1 3623
= 15132 15133
refl 15131
law 15135
subst 15134 52 1 10244 15136
spec 10251 5 10252
subst 15130 15131 15083 15137 15138
refl 15092
law 15140
subst 15129 15090 15083 15139 15141
subst 15096 15097 15084 15127 15142
* 15080 1
+ 59 938
= 15144 15145
spec 79 127 10262
spec 15146 10345 15147
subst 15082 15092 15084 15143 15148
subst 15082 15084 15077 15089 15149
* 6625 6
* 15080 183
= 15152 15144
refl 15151
law 15154
subst 15153 6 10345 12689 15155
spec 6209 1 6210
subst 15070 128 6625 15157 15072
subst 15053 15151 15079 15156 15158
subst 15053 15079 15077 15150 15159
subst 15078 15051 15077 15160 15072
+ 15075 15083
+ 1173 142
+ 15163 12938
= 15164 1
+ 64 127
+ 1 15166
+ 3845 15167
+ 3623 142
+ 5 15169
+ 1173 15170
= 15171 1
+ 3845 15166
+ 1 15173
+ 1173 15169
+ 5 15175
= 15176 8
+ 1173 10828
+ 3623 12116
= 15178 15179
spec 13132 64 13133
spec 15180 127 15181
refl 15174
law 15183
subst 15177 15173 15076 15182 15184
spec 13132 1 13133
spec 12118 15166 15186
subst 15172 15174 15077 15185 15187
+ 127 15083
+ 3845 15189
+ 142 12938
+ 1173 15191
= 15192 12116
= 15191 1
+ 127 64
+ 1 15195
+ 142 3623
+ 5 15197
= 15198 8
spec 6209 64 6210
refl 15196
law 15201
subst 15199 15195 15166 15200 15202
spec 10598 64 10599
subst 15194 15196 15167 15203 15204
refl 15190
law 15206
subst 15193 15189 15167 15205 15207
+ 15163 1
+ 1173 143
= 15209 15210
+ 3803 5
+ 15212 1
= 15213 13128
all 15214
spec 23 3845 1523
spec 15215 127 15216
spec 15211 15083 15217
subst 15165 15190 15168 15208 15218
subst 15165 15168 15077 15188 15219
+ 15075 13894
+ 15163 14600
= 15222 15209
= 14600 1
= 14600 59
subst 15225 6 10345 12689 15027
subst 15224 15090 15083 15139 15226
refl 15221
law 15228
subst 15223 13894 15083 15227 15229
= 15049 15036
= 15048 1
= 15048 938
subst 15233 6 10345 12689 15066
subst 15232 15091 15075 15124 15234
refl 15033
law 15236
subst 15231 14974 15075 15235 15237
subst 15050 15221 15162 15230 15238
subst 15050 15162 15077 15220 15239
subst 15050 15077 15051 15161 15240
subst 15050 15051 15034 15074 15241
mp 15035 15047 15242
mp 15007 15032 15243
mp 9015 1523 15244
intro 15245
gen 15246
mp 131 1523 15247
intro 15248
dne 15249
intro 15250
intro 15251
gen 15252
gen 15253
gen 15254
mp 242 15006 15255
intro 15256
+ 5 208
= 15258 0
= 208 0
imp 15259 15260
imp 232 15261
all 15262
= 12705 0
imp 15264 5681
ind 232
mp 15265 15266 5697
= 9 0
nz 8
law 15269
s 18
= 15271 1
+ 17 6
= 1 15273
addS 5 1
law 15275
refl 15258
law 15277
subst 15274 15258 9 15276 15278
subst 15272 15258 0 1523 15279
mp 15268 15270 15280
intro 15281
dne 15282
intro 15283
intro 15284
gen 15285
mp 15263 15267 15286
gen 15287
mp 234 15257 15288
intro 15289
spec 2272 1 2273
spec 4495 5 15291
spec 3307 1 3308
mp 123 15293 1523
mp 202 15294 1523
mp 201 15292 15295
mp 219 15296 1523
mp 2246 2247 15297
intro 15298
dne 15299
intro 15300
intro 15301
gen 15302
gen 15303
mp 230 15290 15304
intro 15305
mp 207 14209 1523
= 592 127
imp 15308 89
all 15309
imp 15310 89
spec 15309 1 1523
+ 591 5
= 15313 1
= 1 148
refl 150
law 15316
subst 15315 150 17 1523 15317
subst 812 17 150 15318 2678
= 15313 143
+ 51 6625
+ 127 208
+ 142 6
= 1 15323
= 15323 1
+ 127 246
+ 142 10345
= 15327 1
+ 51 128
+ 51 6971
= 15330 246
refl 15329
law 15332
subst 15331 128 6625 15157 15333
+ 142 246
+ 51 143
= 15335 15336
spec 10588 51 10589
spec 15337 1 15338
subst 15328 15329 15321 15334 15339
= 15323 143
refl 15322
law 15342
subst 15341 208 246 12719 15343
subst 15325 15326 15321 15340 15344
subst 15324 15322 15321 15345 15343
+ 10952 1
+ 10328 5
= 15348 1
+ 10328 1
= 15350 15336
spec 12131 127 12132
spec 15351 1 15352
subst 15349 15329 15321 15334 15353
= 15313 13
refl 695
law 15356
subst 15355 313 10952 11163 15357
subst 15314 15347 15321 15354 15358
subst 15314 15321 15322 15346 15359
subst 15320 208 5 7584 15360
subst 15314 150 17 15319 15361
mp 4490 15312 15362
intro 15363
mp 15311 1523 15364
intro 15365
gen 15366
mp 211 15307 15367
intro 15368
dne 15369
mp 4493 1523 15370
intro 15371
= 127 128
= 1 4899
refl 12677
law 15375
subst 15374 12677 17 13078 15376
subst 15373 0 1 5703 15377
subst 2449 25 5 1523 15378
mp 37 1523 15379
intro 15380
dne 15381
mp 4493 1523 15382
intro 15383
mp 207 15372 15384
intro 15385
dne 15386
mp 4493 1523 15387
intro 15388
gen 15389
mp 122 1523 15390
intro 15391
dne 15392
intro 15393
intro 15394
gen 15395
gen 15396
mp 226 15306 15397
intro 15398
imp 201 89
= 8 183
imp 15401 89
all 15402
imp 15403 89
imp 15400 15404
all 15405
imp 221 15406
all 15407
imp 112 89
imp 15409 784
all 15410
ind 221
mp 112 1523 5634
intro 15413
dne 15414
intro 15415
gen 15416
mp 15411 15412 15417
spec 190 1 1523
spec 189 17 15419
spec 14969 1 1523
imp 665 5390
spec 190 17 1523
spec 15422 1 15423
mp 136 15424 1523
subst 2269 208 5 7584 15425
mp 4493 1523 15426
intro 15427
mp 302 15421 15428
mp 294 15420 15429
subst 14587 208 5 7584 15430
mp 4405 1523 15431
intro 15432
gen 15433
mp 211 15307 15434
intro 15435
dne 15436
mp 15404 1523 15437
intro 15438
spec 112 6 1523
subst 14521 0 1 5703 15440
mp 15404 1523 15441
intro 15442
mp 207 15439 15443
intro 15444
dne 15445
intro 15446
gen 15447
intro 15448
gen 15449
mp 15408 15418 15450
mp 222 15399 15451
intro 15452
imp 15260 89
= 6 208
imp 15455 89
all 15456
imp 15457 89
imp 15454 15458
imp 213 15459
all 15460
imp 5681 89
= 0 208
imp 15463 89
all 15464
imp 15465 89
imp 15462 15466
ind 213
mp 5681 1523 4517
intro 15469
dne 15470
intro 15471
mp 15467 15468 15472
= 208 208
spec 15456 1 1523
refl 208
law 15476
mp 15474 15475 15477
intro 15478
intro 15479
intro 15480
gen 15481
mp 15461 15473 15482
mp 214 15453 15483
intro 15484
mp 201 15292 1523
spec 125 1 1523
spec 124 5 15487
subst 832 5 1 1523 4073
mp 2126 15488 15489
mp 219 15486 15490
mp 2246 2247 15491
intro 15492
intro 15493
gen 15494
gen 15495
mp 205 15485 15496
intro 15497
nz 1
law 15499
= 15258 6125
+ 1 6
= 15502 12705
= 6 0
imp 15503 15504
+ 1 183
= 15506 13
= 183 5
imp 15507 15508
all 15509
spec 46 208 1523
spec 15510 0 15511
spec 15505 5 15512
= 15273 1
= 1 12677
refl 6125
law 15516
subst 15515 6125 5 6127 15517
subst 12654 5 6125 15518 1523
+ 17 10345
= 15520 1
+ 17 246
= 15522 12664
spec 10432 51 10433
spec 15523 1 15524
subst 15521 11615 12651 12662 15525
= 15273 25
subst 15527 208 246 12719 15278
subst 15514 11614 12651 15526 15528
subst 15514 12651 7 12694 15529
subst 15514 7 6125 15519 15530
mp 15501 15513 15531
mp 15260 15500 15532
mp 89 1523 15533
intro 15534
gen 15535
mp 194 1523 15536
intro 15537
dne 15538
intro 15539
gen 15540
mp 197 15498 15541
intro 15542
spec 5420 1 1523
+ 313 5
= 15545 208
= 1 150
refl 25
law 15548
subst 15547 25 5 1523 15549
subst 832 5 25 15550 4073
= 15545 1
+ 51 42
s 25
s 150
= 1 15555
= 15555 1
+ 42 51
+ 6590 51
= 15559 1
+ 1 12655
spec 11616 17 11618
+ 1 12673
+ 5 11148
= 15564 8
refl 15563
law 15566
subst 15565 12673 12655 13073 15567
+ 6590 1
= 15569 10430
spec 22 17 10133
spec 15570 51 15571
subst 15560 15563 15561 15568 15572
subst 15560 15561 15553 15562 15573
s 42
= 1 15559
+ 42 0
s 15577
+ 6590 0
s 15579
= 15580 208
add0 42
law 15582
refl 15578
law 15584
subst 15581 15577 42 15583 15585
addS 42 0
law 15587
subst 15560 15578 15575 15586 15588
refl 15558
law 15590
subst 15576 15558 15575 15589 15591
= 15555 208
refl 15554
law 15594
subst 15593 25 42 6628 15595
subst 15557 15575 15558 15592 15596
subst 15557 15558 15553 15574 15597
subst 15556 15554 15553 15598 15595
+ 10952 5
= 15600 1
+ 51 150
= 15602 246
refl 12664
law 15604
subst 15603 25 42 6628 15605
= 15347 15329
spec 12131 17 12132
spec 15607 1 15608
subst 15601 12664 15553 15606 15609
= 15545 13
refl 184
law 15612
subst 15611 183 12655 13088 15613
subst 15552 12663 15553 15610 15614
subst 15552 15553 15554 15599 15615
subst 15546 25 5 15551 15616
mp 185 15544 15617
intro 15618
mp 5422 1523 15619
intro 15620
gen 15621
mp 122 1523 15622
intro 15623
dne 15624
intro 15625
gen 15626
gen 15627
mp 191 15543 15628
intro 15629
spec 145 1 1523
+ 128 5
= 15632 18
= 7100 128
= 6971 127
imp 15634 15635
= 7851 8
= 7850 5
imp 15637 15638
all 15639
spec 40 128 1523
spec 15640 17 15641
spec 15636 5 15642
+ 6971 17
= 15644 1
+ 1 6590
+ 148 5
= 1 15647
= 15647 1
+ 6890 5
= 15650 1
+ 5 6625
spec 32 127 10448
+ 17 6971
= 15654 25
refl 10430
law 15656
subst 15655 128 6625 15157 15657
+ 6890 1
+ 17 143
= 15659 15660
spec 10091 127 10092
spec 15661 1 15662
subst 15651 10430 15652 15658 15663
subst 15651 15652 15646 15653 15664
= 15647 13
refl 174
law 15667
subst 15666 150 6590 6915 15668
subst 15649 15569 15646 15665 15669
subst 15648 174 15646 15670 15668
+ 6625 5
+ 15080 17
= 15673 1
+ 1 150
+ 5 148
= 15676 8
refl 15675
law 15678
subst 15677 150 6590 6915 15679
+ 15080 1
= 15681 10597
spec 22 127 10133
spec 15682 5 15683
subst 15674 15675 15646 15680 15684
= 15644 42
refl 15632
law 15687
subst 15686 128 6625 15157 15688
subst 15645 15672 15646 15685 15689
subst 15645 15646 174 15671 15690
subst 15645 174 18 1523 15691
mp 15633 15643 15692
mp 129 15631 15693
intro 15694
mp 147 1523 15695
intro 15696
gen 15697
mp 177 1523 15698
intro 15699
dne 15700
intro 15701
gen 15702
gen 15703
gen 15704
mp 182 15630 15705
intro 15706
+ 2684 1
= 15708 161
imp 15709 89
all 15710
imp 15711 89
* 542 142
+ 15713 1
= 15714 2684
imp 15715 89
all 15716
imp 15717 89
+ 3845 938
+ 2684 15719
= 15720 161
spec 15716 15719 1523
+ 1173 64
+ 15713 15723
= 15724 3624
= 1 9979
refl 505
law 15727
subst 15726 505 142 1523 15728
subst 4968 142 505 15729 5544
* 9979 5
+ 1173 15731
+ 15713 15732
* 9979 1
= 15733 15734
= 1 6971
refl 128
law 15737
subst 15736 128 17 1523 15738
subst 812 17 128 15739 2678
= 15733 1
+ 3845 3803
+ 4126 15742
+ 64 15743
* 505 128
* 9979 6971
= 1 15746
= 15746 1
+ 5 394
* 15749 6625
+ 17 542
* 15751 15080
= 15752 1
+ 64 3845
+ 4126 3803
+ 15754 15755
+ 3623 1173
+ 6341 3813
+ 15757 15758
= 15759 1
+ 3845 15755
+ 64 15761
+ 1173 15758
+ 3623 15763
= 15764 10828
+ 1173 10061
+ 6341 12116
= 15766 15767
spec 13132 4126 13133
spec 15768 3803 15769
refl 15762
law 15771
subst 15765 15761 15743 15770 15772
+ 15757 1
= 15774 15179
spec 10943 3845 10944
spec 15775 15755 15776
subst 15760 15762 15744 15773 15777
* 5 6625
* 394 6625
+ 15779 15780
* 17 15080
* 542 15080
+ 15782 15783
= 15784 1
+ 15754 15780
+ 15757 15783
= 15787 15774
= 15783 1
+ 905 2684
+ 3967 15713
= 15791 1
+ 4126 2684
+ 6341 15713
= 15794 10061
spec 10661 127 10662
refl 15793
law 15797
subst 15795 2684 3803 15796 15798
+ 1 15713
= 15791 15800
refl 15790
law 15802
subst 15801 905 4126 10663 15803
subst 15792 15793 15755 15799 15804
* 542 8
+ 3967 2995
= 15806 15807
spec 7391 1 7392
spec 15808 127 15809
subst 15789 15790 15755 15805 15810
refl 15786
law 15812
subst 15788 15780 15755 15811 15813
+ 1 15783
= 15784 15815
= 15782 1
+ 59 3845
+ 69 1173
= 15819 12960
refl 15818
law 15821
subst 15820 59 64 12176 15822
spec 10199 1 10200
spec 72 127 15824
subst 15817 15818 15754 15823 15825
refl 15781
law 15827
subst 15816 15779 15754 15826 15828
subst 15785 15786 15756 15814 15829
* 15751 1
+ 70 2995
= 15831 15832
* 150 1
+ 268 59
= 15834 15835
all 15836
spec 80 5 1523
spec 15837 394 15838
spec 15833 6625 15839
subst 15753 15781 15756 15830 15840
subst 15753 15756 15744 15778 15841
* 15749 128
* 15751 6971
= 15844 15831
refl 15843
law 15846
subst 15845 128 6625 15157 15847
* 1 6971
= 15746 15849
spec 6697 5 6698
refl 15745
law 15852
subst 15850 505 15749 15851 15853
subst 15748 15843 15750 15848 15854
subst 15748 15750 15744 15842 15855
subst 15747 15745 15744 15856 15853
+ 4126 3845
+ 64 15858
+ 3803 15859
+ 6341 1173
+ 3623 15861
+ 3813 15862
= 15863 1
+ 3803 15858
+ 64 15865
+ 3813 15861
+ 3623 15867
= 15868 10828
= 15867 1
+ 3803 3845
+ 4126 15871
+ 3813 1173
+ 6341 15873
= 15874 10061
+ 3813 1
+ 1 3813
= 15876 15877
spec 15 3803 1523
spec 15878 3845 15879
refl 15872
law 15881
subst 15875 15871 15742 15880 15882
+ 3813 10061
+ 6341 15876
= 15884 15885
+ 3917 8
+ 3917 1
+ 5 15888
= 15887 15889
all 15890
spec 34 3803 1523
spec 15891 4126 15892
spec 15886 3845 15893
subst 15870 15872 15743 15883 15894
refl 15866
law 15896
subst 15869 15865 15743 15895 15897
+ 3813 10828
+ 3623 15876
= 15899 15900
spec 15891 64 15892
spec 15901 15858 15902
subst 15864 15866 15744 15898 15903
* 505 1
+ 3845 15905
+ 3803 15906
+ 3813 15732
= 15908 15876
= 15732 1
+ 64 4126
+ 3845 15911
+ 3623 6341
+ 1173 15913
= 15914 1
+ 3845 4126
+ 64 15916
+ 1173 6341
+ 3623 15918
= 15919 10828
spec 12961 4126 12962
refl 15917
law 15922
subst 15920 15916 15858 15921 15923
spec 15180 4126 15181
subst 15915 15917 15859 15924 15925
= 15732 12116
= 15731 1
* 15749 1
* 15751 5
= 15930 1
+ 59 905
+ 69 3967
= 15933 1
+ 64 905
+ 3623 3967
= 15936 10828
refl 15935
law 15938
subst 15937 905 4126 10663 15939
= 15933 7360
refl 15932
law 15942
subst 15941 59 64 12176 15943
subst 15934 15935 15911 15940 15944
spec 15833 1 15839
subst 15931 15932 15911 15945 15946
= 15731 64
refl 15905
law 15949
subst 15948 505 15749 15851 15950
subst 15928 15929 15911 15947 15951
refl 15906
law 15953
subst 15927 15905 15911 15952 15954
subst 15910 15912 15859 15926 15955
refl 15907
law 15957
subst 15909 15906 15859 15956 15958
+ 1 15732
= 15733 15960
+ 2684 15906
refl 15962
law 15963
subst 15961 2684 3803 15796 15964
subst 15741 15907 15860 15959 15965
subst 15741 15860 15744 15904 15966
subst 15741 15744 15745 15857 15967
subst 15735 128 17 15740 15968
subst 15725 505 142 15730 15969
mp 15721 15722 15970
intro 15971
mp 15718 1523 15972
intro 15973
gen 15974
mp 131 1523 15975
intro 15976
dne 15977
mp 15712 1523 15978
intro 15979
gen 15980
mp 146 1523 15981
intro 15982
dne 15983
intro 15984
intro 15985
gen 15986
gen 15987
gen 15988
gen 15989
mp 173 15707 15990
intro 15991
+ 394 127
+ 15993 1
= 15994 148
imp 15995 89
all 15996
imp 15997 89
+ 542 142
+ 15999 1
= 16000 15993
imp 16001 89
all 16002
imp 16003 89
+ 15993 8
= 16005 148
spec 16002 8 1523
+ 15999 18
= 16008 6625
+ 9979 1
= 16008 16010
= 16008 1
+ 127 394
+ 5 16013
+ 1 16014
+ 505 128
+ 9979 6971
= 1 16017
= 16017 1
+ 15749 6625
+ 15751 15080
= 16021 1
+ 1 16013
+ 5 16023
spec 32 16013 10448
+ 394 6625
+ 5 16026
+ 542 15080
+ 17 16028
= 16029 25
= 16028 1
+ 1 15993
+ 5 15999
= 16033 8
spec 6697 127 6698
refl 16032
law 16036
subst 16034 15993 16013 16035 16037
+ 549 8
+ 5 2820
= 16039 16040
all 16041
spec 34 394 1523
spec 16042 1 16043
spec 6581 127 16044
subst 16031 16032 16023 16038 16045
refl 16027
law 16047
subst 16030 16026 16023 16046 16048
+ 15751 1
+ 17 2766
= 16050 16051
spec 10091 394 10092
spec 16052 6625 16053
subst 16022 16027 16024 16049 16054
subst 16022 16024 16015 16025 16055
+ 15749 128
+ 15751 6971
= 16058 16050
refl 16057
law 16060
subst 16059 128 6625 15157 16061
+ 1 6971
= 16017 16063
refl 16016
law 16065
subst 16064 505 15749 15851 16066
subst 16019 16057 16020 16062 16067
subst 16019 16020 16015 16056 16068
subst 16018 16016 16015 16069 16066
+ 16013 13
+ 142 542
+ 16072 7043
= 16073 1
+ 1 15749
+ 127 16075
+ 5 15751
+ 142 16077
= 16078 1
+ 127 15749
+ 1 16080
+ 142 15751
+ 5 16082
= 16083 8
+ 142 25
= 16085 15660
spec 10588 5 10589
spec 16086 394 16087
refl 16081
law 16089
subst 16084 16080 16014 16088 16090
spec 10598 15749 10599
subst 16079 16081 16015 16091 16092
+ 394 13
+ 127 16094
+ 542 7043
+ 142 16096
= 16097 143
= 16096 1
+ 1 505
+ 5 9979
= 16101 8
refl 16100
law 16103
subst 16102 505 15749 15851 16104
spec 6581 5 16044
subst 16099 16100 16075 16105 16106
refl 16095
law 16108
subst 16098 16094 16075 16107 16109
+ 16072 1
+ 142 2766
= 16111 16112
= 7111 10585
all 16114
spec 23 127 1523
spec 16115 394 16116
spec 16113 13 16117
subst 16074 16095 16076 16110 16118
subst 16074 16076 16015 16093 16119
+ 16013 8
+ 16072 18
= 16122 16111
refl 16121
law 16124
subst 16123 8 13 7065 16125
+ 1 18
= 16008 16127
refl 16005
law 16129
subst 16128 15993 16013 16035 16130
subst 16012 16121 16071 16126 16131
subst 16012 16071 16015 16120 16132
subst 16012 16015 16016 16070 16133
subst 16011 128 17 15740 16134
subst 16009 505 142 15730 16135
mp 16006 16007 16136
intro 16137
mp 16004 1523 16138
intro 16139
gen 16140
mp 131 1523 16141
intro 16142
dne 16143
mp 15998 1523 16144
intro 16145
gen 16146
mp 146 1523 16147
intro 16148
dne 16149
intro 16150
intro 16151
gen 16152
gen 16153
gen 16154
gen 16155
mp 160 15992 16156
intro 16157
= 10596 17
spec 5408 8 1523
+ 394 18
= 16161 1
= 16161 13
= 1 7850
subst 16164 6971 127 1523 7987
refl 127
law 16166
subst 4809 127 6971 16165 16167
+ 1 15080
+ 7850 5
= 1 16170
= 16170 1
+ 8172 5
= 16173 1
+ 5 5530
spec 32 142 10448
+ 17 505
= 16177 25
spec 6333 1 6334
refl 10597
law 16180
subst 16178 143 5530 16179 16181
+ 8172 1
+ 17 2708
= 16183 16184
spec 10091 142 10092
spec 16185 1 16186
subst 16174 10597 16175 16182 16187
subst 16174 16175 16169 16176 16188
= 16170 13
spec 6333 5 6334
refl 7100
law 16192
subst 16190 6971 15080 16191 16193
subst 16172 15681 16169 16189 16194
subst 16171 7100 16169 16195 16193
+ 142 13
+ 394 7043
= 16198 1
+ 5 7850
= 16200 8
refl 16063
law 16202
subst 16201 6971 15080 16191 16203
spec 6582 1 6583
spec 10587 5 16205
subst 16199 16063 16169 16204 16206
= 16161 2708
refl 10596
law 16209
subst 16208 8 13 7065 16210
subst 16162 16197 16169 16207 16211
subst 16162 16169 7100 16196 16212
subst 16163 6971 127 16168 16213
subst 16162 128 17 15740 16214
mp 16159 16160 16215
intro 16216
mp 5410 1523 16217
intro 16218
gen 16219
mp 131 1523 16220
intro 16221
dne 16222
mp 2321 1523 16223
intro 16224
gen 16225
mp 131 1523 16226
intro 16227
dne 16228
intro 16229
intro 16230
gen 16231
gen 16232
gen 16233
mp 141 16158 16234
intro 16235
= 6125 1
spec 121 0 1523
= 12677 1
subst 16239 5 1 1523 6127
mp 16237 16238 16240
intro 16241
intro 16242
gen 16243
gen 16244
mp 126 16236 16245
intro 16246
= 12700 208
spec 115 51 1523
= 1 6
subst 16250 208 246 12719 15477
subst 12704 246 208 16251 12702
mp 16248 16249 16252
intro 16253
gen 16254
mp 118 16247 16255
intro 16256
spec 110 1 1523
mp 3 16258 5105
intro 16259
gen 16260
mp 113 16257 16261
intro 16262
= 12705 1
spec 105 0 1523
mp 16264 16265 12709
intro 16266
gen 16267
mp 108 16263 16268
intro 16269
* 1 0
= 16271 0
spec 100 0 1523
mul0 1
law 16274
mp 16272 16273 16275
intro 16276
gen 16277
mp 103 16270 16278
intro 16279
spec 95 1 1523
mp 56 16281 10724
intro 16282
gen 16283
mp 98 16280 16284
intro 16285
spec 90 51 1523
mp 53 16287 10244
intro 16288
gen 16289
mp 93 16286 16290
intro 16291
* 69 208
* 17 236
= 16293 16294
imp 84 16295
all 16296
* 59 0
* 5 16271
= 16298 16299
ind 84
* 69 0
= 16302 1
= 4888 70
= 1 5683
refl 16271
law 16306
subst 16305 16271 0 16275 16307
refl 5683
law 16309
subst 16304 0 16271 16308 16310
= 1 4888
mul0 5
law 16313
subst 16312 5683 0 16314 16310
subst 4508 5683 16299 16311 16315
mul0 59
law 16317
subst 16303 0 16299 16316 16318
mp 16300 16301 16319
* 378 6
= 16321 1
+ 82 69
* 378 5
+ 16324 378
= 16325 1
+ 83 69
+ 13373 378
= 16328 1
+ 59 5
* 17 16330
+ 69 17
* 127 16332
= 16333 268
= 1 15054
mulS 5 1
law 16336
refl 236
law 16338
subst 16335 236 16330 16337 16339
refl 16331
law 16341
subst 16334 16330 236 16340 16342
= 1 16333
* 127 797
+ 13373 268
= 16345 16346
spec 11009 59 11010
spec 16347 5 16348
subst 16344 16331 16327 16349 16342
subst 16329 16331 16294 16343 16350
= 16325 12463
refl 16323
law 16353
subst 16352 82 83 1523 16354
subst 16326 16327 16294 16351 16355
mulS 69 1
law 16357
subst 16322 16323 16294 16356 16358
intro 16359
gen 16360
mp 16297 16320 16361
gen 16362
gen 16363
mp 87 16292 16364
intro 16365
* 7075 5
= 16367 1
* 1 18
* 5 7075
= 16370 1
+ 3735 64
+ 3845 3623
= 16373 1
+ 70 64
+ 163 3623
= 16376 4848
spec 66 1 1523
spec 65 5 16378
refl 16375
law 16380
subst 16377 64 59 16379 16381
= 16373 15133
spec 65 17 16378
refl 16372
law 16385
subst 16383 3735 70 16384 16386
subst 16374 16375 77 16382 16387
* 5 128
+ 3845 59
= 16389 16390
spec 73 17 10236
spec 16391 5 16392
subst 16371 16372 77 16388 16393
* 7075 1
* 1 7075
= 16395 16396
spec 66 18 1523
spec 16397 1 16398
subst 16368 16369 77 16394 16399
gen 16400
gen 16401
gen 16402
mp 81 16366 16403
intro 16404
* 17 15258
+ 69 235
= 16406 16407
imp 72 16408
all 16409
* 5 12705
+ 59 5683
= 16411 16412
ind 72
* 17 6125
= 16415 1
= 69 1
+ 59 0
+ 69 0
= 16419 797
refl 16418
law 16421
subst 16420 0 5683 16315 16422
= 1 16419
add0 59
law 16425
subst 16424 16418 59 16426 16422
subst 16417 16418 16412 16423 16427
= 16415 70
refl 16411
law 16430
subst 16429 12705 1 12709 16431
subst 16416 59 16412 16428 16432
mp 16413 16414 16433
* 127 15273
= 16435 1
* 17 9
* 127 15271
= 16438 1
+ 68 17
* 127 18
+ 16441 127
= 16442 1
+ 71 17
+ 378 163
+ 16445 127
= 16446 1
+ 70 17
+ 69 16448
+ 163 127
+ 378 16450
= 16451 1001
mulS 17 1
law 16453
subst 14975 235 16448 16454 14977
refl 16449
law 16456
subst 16452 16448 235 16455 16457
+ 16445 1
+ 378 4848
= 16459 16460
+ 5158 1
+ 1032 8
= 16462 16463
all 16464
spec 23 69 1523
spec 16465 70 16466
spec 16461 17 16467
subst 16447 16449 16407 16458 16468
= 16442 6625
refl 16440
law 16471
subst 16470 68 71 1523 16472
subst 16443 16444 16407 16469 16473
mulS 17 8
law 16475
subst 16439 16440 16407 16474 16476
= 16435 268
refl 16406
law 16479
subst 16478 15258 9 15276 16480
subst 16436 16437 16407 16477 16481
intro 16482
gen 16483
mp 16410 16434 16484
gen 16485
gen 16486
mp 75 16405 16487
intro 16488
= 236 14227
imp 65 16490
all 16491
= 16271 48
ind 65
= 5683 1
subst 7774 48 0 7773 7776
subst 16495 0 48 16496 16275
mp 16493 16494 16497
= 15054 1
= 16332 1
+ 64 5
* 6 17
= 1 16502
spec 62 1 1523
spec 61 5 16504
refl 14227
law 16506
subst 16503 14227 16501 16505 16507
= 16332 42
refl 16330
law 16510
subst 16509 59 64 1523 16511
subst 16500 16501 14227 16508 16512
subst 16499 16330 14227 16513 16337
intro 16514
gen 16515
mp 16492 16498 16516
gen 16517
mp 67 16489 16518
intro 16519
* 6 208
+ 236 208
= 16521 16522
imp 61 16523
all 16524
+ 16271 0
= 14345 16526
ind 61
= 14349 1
+ 5683 0
= 1 16530
add0 16271
law 16532
refl 16526
law 16534
subst 16531 16526 16271 16533 16535
subst 4508 16271 16526 16536 16308
subst 16529 0 16526 16537 14353
mp 16527 16528 16538
* 183 6
= 16540 1
+ 5435 183
= 16542 1
+ 60 6
+ 69 5
+ 16545 183
= 16546 1
+ 60 5
s 16548
+ 16545 17
s 16550
= 16551 1
+ 16330 1
s 16553
+ 16332 5
s 16555
= 16556 1
+ 16330 208
+ 16332 6
= 16559 15502
refl 16558
law 16561
subst 16560 16330 236 16340 16562
= 1 16559
addS 16330 1
law 16565
subst 16564 16558 16554 16566 16562
subst 16557 16558 16522 16563 16567
= 16551 208
+ 16545 1
+ 797 5
= 16570 16571
+ 475 1
+ 1001 5
= 16573 16574
all 16575
spec 29 59 1523
spec 16576 1 16577
spec 16572 5 16578
refl 16549
law 16580
subst 16569 16548 16553 16579 16581
subst 16552 16554 16522 16568 16582
addS 60 5
law 16584
subst 16547 16549 16522 16583 16585
= 16542 15506
subst 16587 58 60 1523 14475
subst 16543 16544 16522 16586 16588
mulS 6 1
law 16590
subst 16541 14473 16522 16589 16591
intro 16592
gen 16593
mp 16525 16539 16594
gen 16595
mp 63 16520 16596
intro 16597
* 51 208
= 16599 208
imp 56 16600
all 16601
* 51 0
= 16603 0
ind 56
mul0 51
law 16606
mp 16604 16605 16607
* 51 6
= 16609 1
+ 55 51
+ 10646 51
= 16612 1
+ 55 0
s 16614
+ 10646 0
s 16616
= 16617 1
s 55
s 10646
= 16620 208
refl 16619
law 16622
subst 16621 55 1 1523 16623
= 16617 208
add0 55
law 16626
refl 16615
law 16628
subst 16625 16614 55 16627 16629
subst 16618 16619 208 16624 16630
addS 55 0
law 16632
subst 16613 16615 208 16631 16633
mulS 51 1
law 16635
subst 16610 16611 208 16634 16636
intro 16637
gen 16638
mp 16602 16608 16639
mp 57 16598 16640
intro 16641
= 10183 1
+ 16271 1
+ 5683 5
= 16645 1
= 16645 13
refl 16644
law 16648
subst 16647 16271 0 16275 16649
subst 16646 2 1 5105 16650
mulS 1 0
law 16652
subst 16643 16644 1 16651 16653
gen 16654
mp 54 16642 16655
intro 16656
* 0 208
= 16658 0
imp 49 16659
all 16660
* 0 0
= 16662 0
ind 49
mul0 0
law 16665
mp 16663 16664 16666
* 0 6
= 16668 1
+ 48 0
+ 5108 0
= 16671 1
add0 48
law 16673
subst 16672 48 0 1523 16674
mulS 0 1
law 16676
subst 16669 16670 0 16675 16677
intro 16678
gen 16679
mp 16661 16667 16680
mp 50 16657 16681
intro 16682
= 128 25
imp 16684 9015
= 143 8
imp 16686 5173
all 16687
spec 40 17 1523
spec 16688 5 16689
spec 16685 1 16690
= 150 1
= 6590 1
spec 14 5 12701
subst 16693 13 8 16694 1523
subst 16692 42 8 16695 6628
mp 36 16691 16696
intro 16697
gen 16698
gen 16699
gen 16700
mp 47 16683 16701
intro 16702
+ 17 208
= 16704 15258
imp 16705 37
imp 38 16706
all 16707
= 6125 12705
imp 16709 119
ind 38
subst 16239 12705 1 12709 1523
subst 1048 6125 1 16712 15518
intro 16713
mp 16710 16711 16714
= 15554 9
inj 25 8
law 16717
+ 127 6
= 16719 1
subst 16720 15258 9 15276 1523
= 1 16719
addS 17 1
law 16723
refl 16704
law 16725
subst 16722 16704 15554 16724 16726
subst 15557 16704 9 16721 16727
mp 16716 16718 16728
mp 36 1523 16729
intro 16730
intro 16731
gen 16732
mp 16708 16715 16733
gen 16734
gen 16735
mp 41 16703 16736
intro 16737
+ 127 18
= 16739 1
+ 7075 5
= 16741 1
+ 7043 1
+ 7165 1
= 16744 10855
spec 10091 17 10092
spec 16745 1 16746
= 16741 13
spec 6626 5 6627
refl 19
law 16750
subst 16748 18 7043 16749 16751
subst 16742 16743 31 16747 16752
= 1 16741
+ 7075 1
= 16755 10854
spec 10878 5 10879
spec 16756 1 16757
subst 16754 19 20 16758 16751
subst 16740 19 31 16753 16759
gen 16760
gen 16761
gen 16762
mp 35 16738 16763
intro 16764
+ 17 13
+ 150 17
= 1 16767
spec 10878 1 10879
spec 10090 5 16769
refl 26
law 16771
subst 16768 26 16766 16770 16772
= 16739 128
refl 20
law 16775
subst 16774 8 13 7065 16776
subst 16740 16766 26 16773 16777
subst 16742 20 26 16778 16758
gen 16779
gen 16780
gen 16781
mp 30 16765 16782
intro 16783
+ 18 208
+ 17 15258
= 16785 16786
imp 21 16787
all 16788
+ 8 0
+ 5 12705
= 16790 16791
ind 21
+ 18 0
= 16794 1
= 18 25
= 1 6125
refl 12705
law 16798
subst 16797 12705 1 12709 16799
refl 8
law 16801
subst 16796 1 12705 16800 16802
add0 8
law 16804
subst 16795 8 16791 16803 16805
mp 16792 16793 16806
+ 7075 6
= 16808 1
s 19
s 16741
= 16811 1
s 20
s 16739
= 16814 1
+ 17 9
+ 127 15271
= 16817 128
refl 16816
law 16819
subst 16818 9 15258 15279 16820
= 1 16817
addS 17 8
law 16823
subst 16822 16816 16813 16824 16820
subst 16815 16816 16786 16821 16825
= 16811 208
refl 16810
law 16828
subst 16827 19 20 1523 16829
subst 16812 16813 16786 16826 16830
addS 18 1
law 16832
subst 16809 16810 16786 16831 16833
intro 16834
gen 16835
mp 16789 16807 16836
gen 16837
gen 16838
mp 24 16784 16839
intro 16840
= 15258 12646
imp 14 16842
all 16843
= 12705 2
ind 14
= 1 7101
refl 2
law 16848
subst 16847 2 1 5105 16849
subst 16237 1 2 16850 12709
mp 16845 16846 16851
s 13
= 1 12649
spec 11 1 1523
spec 10 5 16855
subst 16854 12646 16853 16856 12721
= 15271 208
refl 9
law 16859
subst 16858 8 13 1523 16860
subst 15272 16853 12646 16857 16861
subst 15514 9 12646 16862 15276
intro 16863
gen 16864
mp 16844 16852 16865
gen 16866
mp 16 16841 16867
intro 16868
+ 6 208
s 15258
= 16870 16871
imp 10 16872
all 16873
+ 208 0
= 16875 12706
ind 10
+ 6 0
= 16878 1
subst 15455 1 12705 16800 15477
add0 208
law 16881
subst 16879 208 12706 16880 16882
mp 16876 16877 16883
+ 183 6
= 16885 1
s 7
s 12652
= 16888 1
s 9
s 15271
= 16891 208
refl 16890
law 16893
subst 16892 9 15258 15279 16894
= 16888 208
refl 16887
law 16897
subst 16896 7 9 1523 16898
subst 16889 16890 16871 16895 16899
addS 6 1
law 16901
subst 16886 16887 16871 16900 16902
intro 16903
gen 16904
mp 16874 16884 16905
gen 16906
mp 12 16869 16907
intro 16908
+ 0 208
= 16910 208
imp 3 16911
all 16912
+ 0 0
= 16914 0
ind 3
add0 0
law 16917
mp 16915 16916 16918
+ 0 6
= 16920 1
s 2
s 7101
= 16923 208
refl 16922
law 16925
subst 16924 2 1 1523 16926
addS 0 1
law 16928
subst 16921 16922 208 16927 16929
intro 16930
gen 16931
mp 16913 16919 16932
mp 4 16909 16933"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 + n8) = n4) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → False)) → False))) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + (n8 * n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n5) → False)) → False) → (n9 = (Nat.succ 0))))))))) → (∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0)))))) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n5) → False)) → False) → (n9 = (Nat.succ 0)))))))))) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (n2 = (Nat.succ 0)))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8))))))) → ((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 + n8) = n4)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8))))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + (n8 * n9))))))))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → (((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → ((∃ n10 : Nat, ((n9 * n10) = n5)) → (n9 = (Nat.succ 0))))))))) → (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0)))))) ∧ ((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → ((∃ n10 : Nat, ((n9 * n10) = n5)) → (n9 = (Nat.succ 0))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (n2 = (Nat.succ 0)))))))))) :=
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
