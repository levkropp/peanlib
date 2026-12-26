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
  peanis_table% "v n1
z
= 0 1
bot
imp 2 3
v n0
* 0 5
v n2
= 6 7
imp 8 3
all 9
imp 10 3
imp 11 3
imp 4 12
imp 13 3
s 1
+ 15 5
= 16 0
imp 17 3
all 18
imp 19 3
+ 0 5
= 21 7
imp 22 3
all 23
imp 24 3
imp 25 12
imp 26 3
imp 27 3
imp 20 28
imp 29 3
imp 14 30
all 31
all 32
imp 30 14
all 34
all 35
v n3
= 21 37
imp 38 3
all 39
imp 40 3
= 6 37
imp 42 3
all 43
imp 44 3
imp 45 3
imp 41 46
imp 47 3
imp 48 3
imp 20 49
imp 50 3
imp 51 30
imp 30 51
imp 53 3
imp 52 54
imp 55 3
all 56
= 0 5
imp 57 58
all 59
all 60
imp 58 57
imp 62 3
imp 59 63
imp 64 3
all 65
all 66
imp 51 12
imp 68 3
imp 69 30
imp 30 69
imp 71 3
imp 70 72
imp 73 3
all 74
imp 11 75
imp 4 76
all 77
all 78
imp 79 3
imp 67 80
imp 81 3
imp 82 3
imp 61 83
imp 84 3
imp 85 3
imp 36 86
imp 87 3
imp 88 3
imp 33 89
imp 90 3"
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
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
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
* 127 17
+ 133 1
* 112 5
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
= 7 5
imp 146 89
all 147
imp 148 89
imp 149 89
all 150
= 1 0
imp 152 89
s 1
= 5 154
imp 155 89
all 156
imp 157 89
imp 153 158
all 159
imp 104 89
s 17
+ 162 1
= 163 5
imp 164 89
all 165
imp 166 89
imp 161 167
imp 108 168
all 169
all 170
= 8 17
imp 172 89
all 173
imp 174 89
imp 175 104
imp 108 176
all 177
all 178
= 48 5
imp 180 89
all 181
imp 182 89
imp 183 152
all 184
+ 51 1
= 186 5
imp 187 89
all 188
imp 189 89
= 25 69
imp 191 89
all 192
imp 193 89
imp 190 194
all 195
all 196
= 70 5
imp 198 89
all 199
imp 200 89
imp 153 108
imp 201 202
all 203
all 204
= 5 0
imp 206 89
= 59 17
imp 208 89
all 209
imp 210 89
imp 211 89
imp 207 212
imp 213 89
imp 175 212
imp 215 89
imp 216 89
imp 190 217
imp 218 89
imp 214 219
all 220
all 221
imp 219 214
all 223
all 224
imp 211 104
imp 201 226
all 227
all 228
= 8 112
imp 230 89
all 231
imp 232 89
= 59 112
imp 234 89
all 235
imp 236 89
imp 237 89
imp 233 238
imp 239 89
imp 240 89
imp 190 241
imp 242 89
imp 243 219
imp 219 243
imp 245 89
imp 244 246
imp 247 89
all 248
imp 249 104
all 250
all 251
imp 104 249
imp 253 89
imp 250 254
imp 255 89
all 256
all 257
* 112 1
= 259 17
imp 260 89
all 261
imp 262 89
= 259 5
imp 264 89
all 265
imp 266 89
imp 201 267
imp 263 268
all 269
all 270
all 271
imp 243 212
imp 273 89
imp 274 219
imp 219 274
imp 276 89
imp 275 277
imp 278 89
all 279
imp 211 280
imp 207 281
all 282
all 283
imp 284 89
imp 258 285
imp 286 89
imp 287 89
imp 252 288
imp 289 89
imp 290 89
imp 225 291
imp 292 89
hyp
mp 222 294 294
mp 225 294 294
mp 252 294 294
mp 258 294 294
mp 284 298 294
intro 299
mp 287 297 300
intro 301
mp 290 296 302
intro 303
mp 293 295 304
intro 305
intro 306
= 17 0
imp 308 89
imp 309 238
imp 310 89
imp 311 243
spec 221 5 294
spec 312 1 313
= 48 112
imp 315 89
all 316
imp 317 89
spec 184 17 294
= 59 127
imp 320 89
all 321
imp 322 89
subst 323 5 0 294 294
mp 318 319 324
mp 308 294 325
intro 326
mp 207 294 327
mp 211 294 294
intro 329
intro 330
mp 273 294 331
intro 332
dne 333
mp 211 328 334
intro 335
mp 214 314 336
intro 337
mp 275 294 338
= 112 0
imp 340 89
imp 323 89
imp 341 342
imp 343 89
= 8 127
imp 345 89
all 346
imp 347 89
imp 348 342
imp 349 89
imp 350 89
imp 190 351
imp 352 89
imp 344 353
spec 221 17 294
spec 354 1 355
mp 309 294 294
= 70 112
imp 358 89
all 359
imp 360 89
imp 267 201
imp 361 362
spec 271 1 294
spec 270 5 364
spec 363 17 365
mp 211 366 294
mp 361 367 294
mp 237 357 368
intro 369
mp 311 356 370
mp 243 294 371
mp 211 372 294
intro 373
intro 374
mp 213 294 331
intro 376
dne 377
mp 211 375 378
intro 379
imp 243 311
spec 224 5 294
spec 381 1 382
mp 219 383 294
mp 214 380 384
intro 385
mp 276 339 386
intro 387
gen 388
intro 389
intro 390
gen 391
gen 392
mp 284 307 393
intro 394
* 127 1
= 396 17
imp 397 89
all 398
imp 399 89
v n5
* 401 1
= 402 112
imp 403 89
all 404
imp 405 89
* 127 59
= 407 17
spec 404 59 294
* 401 69
= 410 1
* 127 5
* 412 1
* 401 17
* 414 5
= 415 1
= 415 64
refl 413
law 418
subst 417 412 112 294 419
subst 416 259 17 294 420
= 1 415
* 414 1
* 401 70
= 423 424
v n6
* 426 5
* 427 1
* 426 59
= 428 429
all 430
spec 86 127 294
spec 431 5 432
spec 425 1 433
subst 422 413 407 434 419
subst 411 413 17 421 435
mp 408 409 436
intro 437
mp 406 294 438
intro 439
gen 440
mp 262 294 441
intro 442
dne 443
mp 400 294 444
intro 445
gen 446
mp 262 294 447
intro 448
dne 449
intro 450
intro 451
gen 452
gen 453
gen 454
mp 272 395 455
intro 456
imp 353 219
imp 219 353
imp 459 89
imp 458 460
imp 461 89
all 462
= 17 1
imp 463 464
spec 251 5 294
spec 465 1 466
mp 249 467 294
intro 468
mp 250 294 469
imp 243 243
intro 294
mp 471 294 472
mp 471 473 472
intro 474
gen 475
subst 463 5 1 294 476
intro 477
mp 253 470 478
intro 479
gen 480
gen 481
mp 258 457 482
intro 483
imp 237 464
imp 267 485
spec 228 5 294
spec 486 1 487
imp 201 89
imp 153 489
= 186 17
imp 491 89
all 492
imp 493 89
imp 108 489
imp 495 89
imp 496 89
imp 494 497
imp 498 89
spec 224 1 294
spec 223 5 500
= 25 17
imp 502 89
all 503
imp 504 89
= 70 17
imp 506 89
all 507
imp 508 89
imp 509 89
imp 505 510
imp 511 89
imp 512 89
imp 494 513
imp 514 89
imp 515 499
imp 499 515
imp 517 89
imp 516 518
spec 248 5 294
mp 516 294 294
intro 521
intro 522
mp 519 520 523
intro 524
dne 525
imp 207 510
imp 527 89
spec 312 5 313
mp 207 294 294
spec 92 5 294
mp 509 530 531
intro 532
mp 528 529 533
mp 515 526 534
mp 499 501 535
mp 201 294 294
intro 537
intro 538
mp 490 536 539
intro 540
dne 541
mp 201 488 542
imp 92 89
imp 97 544
imp 545 89
imp 546 89
imp 190 547
imp 548 89
imp 219 549
imp 549 219
imp 551 89
imp 550 552
spec 248 1 294
mp 551 294 294
intro 555
intro 556
mp 553 554 557
intro 558
dne 559
imp 153 544
imp 561 89
spec 221 1 294
spec 220 1 563
mp 153 294 294
spec 92 1 294
mp 92 565 566
intro 567
mp 562 564 568
mp 549 560 569
mp 219 383 570
mp 213 571 331
intro 572
dne 573
mp 211 543 574
mp 104 294 575
intro 576
intro 565
intro 578
mp 490 536 579
intro 580
dne 581
mp 152 582 294
intro 583
dne 584
mp 104 294 585
intro 586
mp 153 577 587
intro 588
dne 589
mp 104 294 590
intro 591
intro 530
intro 593
mp 213 571 594
intro 595
dne 596
mp 206 597 294
intro 598
dne 599
mp 104 294 600
intro 601
= 1 5
refl 1
law 604
subst 603 1 0 294 605
subst 464 0 1 606 294
mp 104 294 607
intro 608
mp 153 602 609
intro 610
dne 611
mp 104 294 612
intro 613
mp 207 592 614
intro 615
dne 616
intro 617
gen 618
gen 619
mp 252 484 620
intro 621
imp 233 464
imp 121 623
spec 178 5 294
spec 624 1 625
imp 153 121
imp 267 627
spec 204 5 294
spec 628 1 629
mp 201 630 294
mp 153 631 294
mp 108 626 632
spec 204 1 294
spec 203 5 634
mp 211 635 294
mp 207 636 294
mp 175 633 637
mp 104 294 638
intro 639
= 1 17
refl 5
law 642
subst 641 5 0 294 643
subst 104 0 5 644 294
intro 645
= 48 17
imp 647 89
all 648
imp 649 89
spec 184 5 294
subst 237 1 0 294 294
mp 650 651 652
mp 206 646 653
subst 603 1 5 654 605
mp 104 294 655
intro 656
mp 153 640 657
intro 658
dne 659
mp 104 294 660
intro 661
intro 607
spec 184 1 294
subst 211 5 0 294 294
mp 183 664 665
mp 152 663 666
mp 104 294 667
intro 668
mp 207 662 669
intro 670
dne 671
intro 672
intro 673
gen 674
gen 675
mp 229 622 676
intro 677
= 186 0
imp 679 89
all 680
imp 681 89
spec 150 0 294
= 8 0
imp 684 89
all 685
imp 686 89
imp 108 190
imp 494 688
all 689
spec 125 51 294
spec 690 1 691
spec 689 0 692
mp 190 294 294
intro 694
intro 695
mp 218 294 696
intro 697
dne 698
mp 190 693 699
mp 216 294 294
intro 701
intro 702
mp 218 294 703
intro 704
dne 705
mp 175 294 294
intro 707
intro 708
mp 215 706 709
intro 710
dne 711
subst 108 5 0 294 712
mp 687 700 713
mp 682 683 714
intro 715
mp 207 294 716
mp 215 706 331
intro 718
dne 719
mp 211 717 720
intro 721
intro 722
gen 723
gen 724
mp 225 678 725
intro 726
= 0 1
imp 728 89
imp 729 190
imp 102 730
spec 170 0 294
spec 731 1 732
spec 102 1 294
mp 102 733 734
mp 206 294 653
intro 736
refl 0
law 738
subst 152 0 1 294 739
mp 152 737 740
intro 741
mp 729 735 742
mp 190 294 743
mp 175 294 637
mp 211 745 294
intro 746
mp 216 744 747
intro 748
intro 749
mp 211 750 378
intro 751
mp 213 294 594
intro 753
dne 754
mp 207 752 755
intro 756
gen 757
gen 758
mp 222 727 759
intro 760
+ 135 1
= 762 17
imp 763 89
all 764
imp 765 89
= 113 135
imp 767 89
all 768
imp 769 89
= 128 133
imp 771 89
all 772
imp 773 89
= 134 5
imp 775 89
all 776
imp 777 89
= 128 5
imp 779 89
all 780
imp 781 89
imp 778 782
imp 774 783
+ 401 1
= 785 17
imp 786 89
all 787
imp 788 89
= 785 5
imp 790 89
all 791
imp 792 89
imp 108 793
imp 789 794
all 795
spec 125 17 294
spec 796 70 797
spec 784 5 798
= 128 412
imp 800 89
all 801
imp 802 89
imp 190 803
spec 196 17 294
spec 804 1 805
mp 152 294 740
intro 807
mp 729 735 808
mp 190 806 809
mp 770 799 810
= 135 1
imp 812 778
spec 110 70 294
spec 813 5 814
mp 198 815 294
mp 766 811 816
intro 817
* 17 0
mul0 17
law 820
= 135 259
refl 70
law 823
subst 822 1 0 294 824
subst 812 819 0 821 825
= 1 135
subst 827 70 5 294 824
subst 464 70 0 826 828
mp 206 294 829
intro 830
mp 153 818 831
mp 117 294 832
intro 833
gen 834
mp 200 294 835
intro 836
dne 837
intro 838
intro 839
gen 840
gen 841
mp 205 761 842
intro 843
* 17 51
+ 845 1
= 846 69
imp 847 89
all 848
imp 849 89
= 25 845
imp 851 89
all 852
imp 853 89
* 112 51
= 113 855
imp 856 89
all 857
imp 858 89
+ 855 1
= 860 5
imp 861 89
all 862
imp 863 89
imp 864 121
imp 859 865
= 128 17
imp 867 89
all 868
imp 869 89
imp 108 782
imp 870 871
all 872
* 5 51
spec 125 5 294
spec 873 874 875
spec 866 59 876
= 5 874
imp 464 121
spec 110 5 294
spec 879 874 880
= 1 845
spec 53 5 294
refl 874
law 884
subst 882 874 5 883 885
mp 878 881 886
mp 854 877 887
= 113 112
imp 889 89
all 890
imp 891 89
= 860 135
imp 893 89
all 894
imp 895 89
imp 190 896
imp 892 897
= 128 127
imp 899 89
all 900
imp 901 89
= 134 412
imp 903 89
all 904
imp 905 89
imp 108 906
imp 902 907
all 908
= 785 112
imp 910 89
all 911
imp 912 89
+ 414 1
= 914 135
imp 915 89
all 916
imp 917 89
imp 108 918
imp 913 919
all 920
all 921
spec 144 5 294
spec 922 5 923
spec 909 51 924
spec 898 1 925
spec 97 5 294
mp 505 926 927
mp 190 928 294
mp 850 888 929
intro 930
gen 931
gen 932
mp 197 844 933
intro 934
spec 49 1 294
* 0 5
= 1 937
refl 48
law 939
subst 938 48 5 294 940
subst 464 48 0 936 941
mp 206 294 942
intro 943
gen 944
mp 182 294 945
intro 946
dne 947
intro 948
gen 949
mp 185 935 950
intro 951
= 163 17
imp 953 89
all 954
imp 955 89
spec 150 5 294
s 112
+ 958 1
= 959 17
imp 960 89
all 961
imp 962 89
= 959 5
imp 964 89
all 965
imp 966 89
imp 108 967
imp 963 968
s 127
+ 970 1
= 971 17
imp 972 89
all 973
imp 974 89
= 971 5
imp 976 89
all 977
imp 978 89
imp 108 979
imp 975 980
all 981
spec 125 6 294
spec 982 1 983
spec 969 5 984
imp 464 89
imp 986 967
imp 121 987
spec 170 5 294
spec 988 1 989
mp 108 990 294
mp 161 991 294
mp 167 985 992
mp 175 993 294
mp 956 957 994
intro 995
dne 996
intro 997
intro 998
gen 999
gen 1000
mp 179 952 1001
intro 1002
spec 159 1 294
mp 153 1004 294
= 971 112
imp 1006 89
all 1007
imp 1008 89
spec 1007 1 294
+ 970 5
= 1011 1
+ 112 5
= 1 112
+ 127 17
= 1 1015
refl 1013
law 1017
subst 1016 1013 17 294 1018
refl 17
law 1020
subst 1014 17 1013 1019 1021
= 1011 128
subst 641 5 154 294 643
+ 1 112
+ 51 1025
+ 112 154
+ 127 6
= 1 1028
= 1028 1
+ 112 186
+ 51 5
+ 127 1032
= 1033 1
+ 51 113
+ 127 5
+ 51 1036
= 1037 186
+ 1 127
= 128 1039
spec 15 112 294
spec 1040 1 1041
refl 1035
law 1043
subst 1038 113 1025 1042 1044
+ 127 186
+ 51 128
= 1046 1047
+ 401 8
+ 5 785
= 1049 1050
all 1051
spec 34 112 294
spec 1052 51 1053
spec 1048 1 1054
subst 1034 1035 1026 1045 1055
= 1028 128
= 6 1
+ 1 51
spec 15 1 294
spec 14 51 1060
+ 5 51
= 1 1062
= 1062 1
+ 1 0
s 1065
+ 5 0
s 1067
= 1068 154
add0 1
law 1070
refl 1066
law 1072
subst 1069 1065 1 1071 1073
addS 1 0
law 1075
subst 1064 1066 154 1074 1076
refl 1059
law 1078
subst 1063 1059 154 1077 1079
subst 1058 1059 186 1061 1080
refl 1027
law 1082
subst 1057 154 186 1081 1083
subst 1030 1031 1026 1056 1084
subst 1029 1027 1026 1085 1083
+ 51 112
+ 1087 1
+ 51 127
+ 1089 5
= 1090 1
+ 1089 1
= 1092 1047
+ 1032 1
+ 51 8
= 1094 1095
all 1096
spec 23 51 294
spec 1097 112 1098
spec 1093 1 1099
subst 1091 1035 1026 1045 1100
= 1011 13
= 970 1
+ 112 51
spec 1040 51 1041
+ 127 51
= 1 1106
= 1106 1
+ 112 0
s 1109
+ 127 0
s 1111
= 1112 154
add0 112
law 1114
refl 1110
law 1116
subst 1113 1109 112 1115 1117
addS 112 0
law 1119
subst 1108 1110 958 1118 1120
refl 1104
law 1122
subst 1107 1104 958 1121 1123
subst 1103 1104 1087 1105 1124
refl 959
law 1126
subst 1102 958 1087 1125 1127
subst 1012 1088 1026 1101 1128
subst 1012 1026 1027 1086 1129
subst 1023 154 5 1024 1130
subst 1012 1013 17 1022 1131
mp 960 1010 1132
intro 1133
mp 1009 294 1134
intro 1135
gen 1136
mp 157 1005 1137
intro 1138
dne 1139
mp 963 294 1140
intro 1141
= 112 1
= 112 113
= 1 1109
+ 17 0
add0 17
law 1147
refl 1146
law 1149
subst 1145 1146 17 1148 1150
subst 1144 0 1 606 1151
subst 1143 25 5 294 1152
mp 37 294 1153
intro 1154
dne 1155
mp 963 294 1156
intro 1157
mp 153 1142 1158
intro 1159
dne 1160
mp 963 294 1161
intro 1162
gen 1163
mp 107 294 1164
intro 1165
dne 1166
intro 1167
intro 1168
gen 1169
gen 1170
mp 171 1003 1171
intro 1172
= 154 0
imp 1174 89
= 6 154
imp 1176 89
all 1177
imp 1178 89
imp 1175 1179
imp 159 1180
all 1181
= 0 0
imp 1183 89
= 0 154
imp 1185 89
all 1186
imp 1187 89
imp 1184 1188
ind 159
mp 1183 294 739
intro 1191
dne 1192
intro 1193
mp 1189 1190 1194
= 154 154
spec 1177 1 294
refl 154
law 1198
mp 1196 1197 1199
intro 1200
intro 1201
intro 1202
gen 1203
mp 1182 1195 1204
mp 160 1173 1205
intro 1206
nz 1
law 1208
+ 5 154
= 1210 1067
+ 1 6
= 1212 1065
= 6 0
imp 1213 1214
+ 1 162
= 1216 13
= 162 5
imp 1217 1218
all 1219
spec 46 154 294
spec 1220 0 1221
spec 1215 5 1222
+ 17 6
= 1224 1
+ 162 5
= 1226 1
= 1 1146
add0 5
law 1229
refl 1067
law 1231
subst 1228 1067 5 1230 1232
subst 1227 5 1067 1233 294
+ 51 13
= 1 1226
+ 51 17
+ 1237 5
= 1238 1
+ 51 18
= 1240 186
= 25 42
spec 15 5 294
spec 1242 1 1243
refl 1095
law 1245
subst 1241 8 13 1244 1246
+ 1237 1
+ 51 25
= 1248 1249
spec 1097 5 1098
spec 1250 1 1251
subst 1239 1095 1235 1247 1252
= 1226 13
= 162 1
spec 1242 51 1243
+ 17 51
= 1 1257
= 1257 1
s 1146
= 1260 154
refl 1068
law 1262
subst 1261 1067 5 1230 1263
addS 5 0
law 1265
subst 1259 1068 6 1264 1266
refl 1062
law 1268
subst 1258 1062 6 1267 1269
subst 1255 1062 1032 1256 1270
refl 7
law 1272
subst 1254 6 1032 1271 1273
subst 1227 1094 1235 1253 1274
subst 1236 7 1235 1275 1273
+ 5 186
+ 17 1032
= 1278 1
+ 17 186
= 1280 1249
+ 112 8
+ 5 113
= 1282 1283
all 1284
spec 34 5 294
spec 1285 51 1286
spec 1281 1 1287
subst 1279 1095 1235 1247 1288
= 1224 25
refl 1210
law 1291
subst 1290 154 186 1081 1292
subst 1225 1277 1235 1289 1293
subst 1225 1235 7 1276 1294
subst 1225 7 1067 1234 1295
mp 1211 1223 1296
mp 1174 1209 1297
mp 89 294 1298
intro 1299
gen 1300
mp 148 294 1301
intro 1302
dne 1303
intro 1304
gen 1305
mp 151 1207 1306
intro 1307
* 401 112
+ 1309 1
= 1310 133
imp 1311 89
all 1312
imp 1313 89
* 426 127
+ 1315 1
= 1316 1309
imp 1317 89
all 1318
imp 1319 89
* 5 112
+ 1321 396
+ 1309 1322
= 1323 133
spec 1318 1322 294
* 17 127
+ 1326 64
+ 1315 1327
* 1 112
= 1328 1329
+ 401 5
= 1 401
+ 426 17
= 1 1333
refl 1331
law 1335
subst 1334 1331 127 294 1336
refl 127
law 1338
subst 1332 127 1331 1337 1339
* 1333 5
+ 1326 1341
+ 1315 1342
* 1333 1
= 1343 1344
= 1 1036
refl 113
law 1347
subst 1346 113 17 294 1348
subst 1014 17 113 1349 1021
= 1343 1
* 1 401
* 112 401
+ 1321 1353
+ 1352 1354
+ 64 1355
* 1331 113
* 1333 1036
= 1 1358
= 1358 1
+ 5 401
* 1361 1025
+ 17 426
+ 5 127
* 1363 1364
= 1365 1
+ 64 1321
+ 1352 1353
+ 1367 1368
* 5 17
+ 1370 1326
* 5 426
* 127 426
+ 1372 1373
+ 1371 1374
= 1375 1
+ 1321 1368
+ 64 1377
+ 1326 1374
+ 1370 1379
+ 1370 1
= 1380 1381
+ 1372 1
+ 1326 1383
+ 1326 1
+ 1372 1385
= 1384 1386
+ 1353 8
+ 1353 1
+ 5 1389
= 1388 1390
all 1391
spec 34 1321 294
spec 1392 1352 1393
spec 1387 1353 1394
refl 1378
law 1396
subst 1382 1377 1355 1395 1397
+ 1371 1
+ 1370 1385
= 1399 1400
* 17 112
+ 1402 5
+ 1403 1
+ 1402 8
= 1404 1405
all 1406
spec 23 64 294
spec 1407 1321 1408
spec 1401 1368 1409
subst 1376 1378 1356 1398 1410
* 5 1025
* 401 1025
+ 1412 1413
* 17 1364
* 426 1364
+ 1415 1416
= 1417 1
+ 1367 1413
+ 1371 1416
= 1420 1399
= 1416 1
+ 402 1309
+ 427 1315
= 1424 1
+ 1352 1309
+ 1372 1315
= 1427 1383
* 426 1
* 1 426
= 1429 1430
spec 66 401 294
spec 1431 112 1432
refl 1426
law 1434
subst 1428 1309 1353 1433 1435
+ 1 1315
= 1424 1437
spec 1431 1 1432
refl 1423
law 1440
subst 1438 402 1352 1439 1441
subst 1425 1426 1368 1436 1442
* 426 8
+ 427 1429
= 1444 1445
v n7
* 1447 8
* 1447 5
* 1447 1
+ 1449 1450
= 1448 1451
all 1452
spec 74 401 294
spec 1453 1 1454
spec 1446 112 1455
subst 1422 1423 1368 1443 1456
refl 1419
law 1458
subst 1421 1413 1368 1457 1459
+ 1 1416
= 1417 1461
= 1415 1
+ 59 1321
+ 69 1326
+ 1 1326
= 1465 1466
* 1 17
= 70 1468
spec 66 5 294
spec 1469 1 1470
refl 1464
law 1472
subst 1467 59 64 1471 1473
* 112 8
+ 135 259
= 1475 1476
all 1477
spec 74 5 294
spec 1478 1 1479
spec 72 112 1480
subst 1463 1464 1367 1474 1481
refl 1414
law 1483
subst 1462 1412 1367 1482 1484
subst 1418 1419 1369 1460 1485
* 1363 1
+ 70 1429
= 1487 1488
* 1013 1
+ 259 59
= 1490 1491
all 1492
spec 80 5 294
spec 1493 401 1494
spec 1489 1025 1495
subst 1366 1414 1369 1486 1496
subst 1366 1369 1356 1411 1497
* 1361 113
* 1363 1036
= 1500 1487
refl 1499
law 1502
subst 1501 113 1025 1042 1503
* 1 1036
= 1358 1505
+ 426 1
+ 1 426
= 1507 1508
spec 15 401 294
spec 1509 5 1510
refl 1357
law 1512
subst 1506 1331 1361 1511 1513
subst 1360 1499 1362 1504 1514
subst 1360 1362 1356 1498 1515
subst 1359 1357 1356 1516 1513
+ 1352 1321
+ 64 1518
+ 1353 1519
+ 1372 1326
+ 1370 1521
+ 1373 1522
= 1523 1
+ 1353 1518
+ 64 1525
+ 1373 1521
+ 1370 1527
= 1528 1381
= 1527 1
+ 1353 1321
+ 1352 1531
+ 1373 1326
+ 1372 1533
= 1534 1383
+ 1373 1
+ 1 1373
= 1536 1537
spec 15 1353 294
spec 1538 1321 1539
refl 1532
law 1541
subst 1535 1531 1354 1540 1542
+ 1373 1383
+ 1372 1536
= 1544 1545
* 401 1447
+ 1547 8
+ 1547 1
+ 5 1549
= 1548 1550
all 1551
spec 34 1353 294
spec 1552 1352 1553
spec 1546 1321 1554
subst 1530 1532 1355 1543 1555
refl 1526
law 1557
subst 1529 1525 1355 1556 1558
+ 1373 1381
+ 1370 1536
= 1560 1561
spec 1552 64 1553
spec 1562 1518 1563
subst 1524 1526 1356 1559 1564
* 1331 1
+ 1321 1566
+ 1353 1567
+ 1373 1342
= 1569 1536
= 1342 1
+ 64 1352
+ 1321 1572
+ 1370 1372
+ 1326 1574
= 1575 1
+ 1321 1352
+ 64 1577
+ 1326 1372
+ 1370 1579
= 1580 1381
= 1385 1466
spec 15 1321 294
spec 1582 1352 1583
refl 1578
law 1585
subst 1581 1577 1518 1584 1586
+ 1326 1381
= 1588 1400
spec 1392 64 1393
spec 1589 1352 1590
subst 1576 1578 1519 1587 1591
= 1342 1385
= 1341 1
* 1361 1
* 1363 5
= 1596 1
+ 59 402
+ 69 427
= 1599 1
+ 64 402
+ 1370 427
= 1602 1381
refl 1601
law 1604
subst 1603 402 1352 1439 1605
+ 1 427
= 1599 1607
refl 1598
law 1609
subst 1608 59 64 1471 1610
subst 1600 1601 1572 1606 1611
spec 1489 1 1495
subst 1597 1598 1572 1612 1613
= 1341 64
refl 1566
law 1616
subst 1615 1331 1361 1511 1617
subst 1594 1595 1572 1614 1618
refl 1567
law 1620
subst 1593 1566 1572 1619 1621
subst 1571 1573 1519 1592 1622
refl 1568
law 1624
subst 1570 1567 1519 1623 1625
+ 1 1342
= 1343 1627
+ 1309 1567
refl 1629
law 1630
subst 1628 1309 1353 1433 1631
subst 1351 1568 1520 1626 1632
subst 1351 1520 1356 1565 1633
subst 1351 1356 1357 1517 1634
subst 1345 113 17 1350 1635
subst 1330 1331 127 1340 1636
mp 1324 1325 1637
intro 1638
mp 1320 294 1639
intro 1640
gen 1641
mp 116 294 1642
intro 1643
dne 1644
mp 1314 294 1645
intro 1646
gen 1647
mp 131 294 1648
intro 1649
dne 1650
intro 1651
intro 1652
gen 1653
gen 1654
gen 1655
gen 1656
mp 145 1308 1657
intro 1658
+ 127 8
= 1660 17
spec 911 8 294
+ 401 18
= 1663 1
= 1663 13
= 1 127
+ 401 17
= 1 1667
refl 1036
law 1669
subst 1668 1036 112 294 1670
refl 112
law 1672
subst 1666 112 1036 1671 1673
+ 1 1364
+ 1036 1
+ 1667 5
= 1 1677
= 1677 1
+ 1364 1
+ 17 401
+ 1681 5
= 1682 1
+ 5 1039
spec 1285 1 1286
spec 32 127 1685
+ 5 128
+ 17 1331
= 1688 25
+ 1 401
= 785 1690
spec 15 127 294
spec 1691 1 1692
refl 1687
law 1694
subst 1689 128 1039 1693 1695
+ 1681 1
+ 17 785
= 1697 1698
+ 1013 1
= 1700 1282
all 1701
spec 23 5 294
spec 1702 127 1703
spec 1699 1 1704
subst 1683 1687 1684 1696 1705
subst 1683 1684 1675 1686 1706
= 1677 13
spec 1691 5 1692
refl 1676
law 1710
subst 1708 1036 1364 1709 1711
subst 1679 1680 1675 1707 1712
subst 1678 1676 1675 1713 1711
+ 127 13
+ 5 17
+ 401 1716
= 1717 1
+ 1 1036
+ 5 1667
= 1720 8
refl 1719
law 1722
subst 1721 1036 1364 1709 1723
+ 426 8
+ 5 1507
= 1725 1726
all 1727
spec 34 127 294
spec 1728 1 1729
spec 1051 5 1730
subst 1718 1719 1675 1724 1731
= 1663 785
refl 1660
law 1734
subst 1733 8 13 1244 1735
subst 1664 1715 1675 1732 1736
subst 1664 1675 1676 1714 1737
subst 1665 1036 112 1674 1738
subst 1664 113 17 1350 1739
mp 1661 1662 1740
intro 1741
mp 913 294 1742
intro 1743
gen 1744
mp 116 294 1745
intro 1746
dne 1747
mp 870 294 1748
intro 1749
gen 1750
mp 116 294 1751
intro 1752
dne 1753
intro 1754
intro 1755
gen 1756
gen 1757
gen 1758
mp 126 1659 1759
intro 1760
= 1067 1
spec 106 0 294
= 1146 1
subst 1764 5 1 294 1230
mp 1762 1763 1765
intro 1766
intro 1767
gen 1768
gen 1769
mp 111 1761 1770
intro 1771
spec 100 1 294
spec 3 1 294
mp 3 1773 1774
intro 1775
gen 1776
mp 103 1772 1777
intro 1778
= 1065 1
spec 95 0 294
mp 1780 1781 1071
intro 1782
gen 1783
mp 98 1779 1784
intro 1785
spec 90 51 294
spec 53 1 294
mp 53 1787 1788
intro 1789
gen 1790
mp 93 1786 1791
intro 1792
* 69 154
* 5 154
* 17 1795
= 1794 1796
imp 84 1797
all 1798
* 59 0
* 1 0
* 5 1801
= 1800 1802
ind 84
* 69 0
= 1805 1
* 5 0
= 819 70
= 1 1807
mul0 1
law 1810
refl 1801
law 1812
subst 1809 1801 0 1811 1813
refl 1807
law 1815
subst 1808 0 1801 1814 1816
= 1 819
mul0 5
law 1819
subst 1818 1807 0 1820 1816
subst 728 1807 1802 1817 1821
mul0 59
law 1823
subst 1806 0 1802 1822 1824
mp 1803 1804 1825
* 112 17
* 1827 6
= 1828 1
+ 82 69
* 1827 5
+ 1831 1827
= 1832 1
+ 83 69
* 112 69
+ 1835 1827
= 1836 1
+ 59 5
* 17 1838
+ 69 17
* 112 1840
= 1841 259
* 17 6
= 1 1843
mulS 5 1
law 1845
refl 1795
law 1847
subst 1844 1795 1838 1846 1848
refl 1839
law 1850
subst 1842 1838 1795 1849 1851
= 1 1841
+ 69 1
* 112 1854
+ 1835 259
= 1855 1856
* 127 8
+ 412 396
= 1858 1859
all 1860
spec 74 17 294
spec 1861 59 1862
spec 1857 5 1863
subst 1853 1839 1834 1864 1851
subst 1837 1839 1796 1852 1865
+ 1 1827
= 1832 1867
refl 1830
law 1869
subst 1868 82 83 294 1870
subst 1833 1834 1796 1866 1871
mulS 69 1
law 1873
subst 1829 1830 1796 1872 1874
intro 1875
gen 1876
mp 1799 1826 1877
gen 1878
gen 1879
mp 87 1793 1880
intro 1881
+ 112 17
* 1883 5
= 1884 1
* 1 18
* 5 1883
= 1887 1
+ 1468 64
+ 1321 1370
= 1890 1
+ 70 64
+ 135 1370
= 1893 762
spec 66 1 294
spec 65 5 1895
refl 1892
law 1897
subst 1894 64 59 1896 1898
+ 1 1370
= 1890 1900
spec 65 17 1895
refl 1889
law 1903
subst 1901 1468 70 1902 1904
subst 1891 1892 77 1899 1905
* 5 113
+ 1321 59
= 1907 1908
spec 74 1 294
spec 73 17 1910
spec 1909 5 1911
subst 1888 1889 77 1906 1912
* 1883 1
* 1 1883
= 1914 1915
spec 66 18 294
spec 1916 1 1917
subst 1885 1886 77 1913 1918
gen 1919
gen 1920
gen 1921
mp 81 1882 1922
intro 1923
* 17 1210
* 17 154
+ 69 1926
= 1925 1927
imp 72 1928
all 1929
* 5 1065
+ 59 1807
= 1931 1932
ind 72
* 17 1067
= 1935 1
= 69 1
+ 59 0
+ 69 0
= 1939 1854
refl 1938
law 1941
subst 1940 0 1807 1821 1942
= 1 1939
add0 59
law 1945
subst 1944 1938 59 1946 1942
subst 1937 1938 1932 1943 1947
= 1935 70
refl 1931
law 1950
subst 1949 1065 1 1071 1951
subst 1936 59 1932 1948 1952
mp 1933 1934 1953
* 112 1224
= 1955 1
* 17 9
s 18
* 112 1958
= 1959 1
+ 68 17
* 112 18
+ 1962 112
= 1963 1
+ 71 17
+ 1827 135
+ 1966 112
= 1967 1
+ 70 17
+ 69 1969
+ 135 112
+ 1827 1971
+ 1827 1
= 1972 1973
* 112 6
= 1 1975
mulS 17 1
law 1977
refl 1926
law 1979
subst 1976 1926 1969 1978 1980
refl 1970
law 1982
subst 1974 1969 1926 1981 1983
+ 1966 1
+ 1827 762
= 1985 1986
* 127 112
+ 1988 5
+ 1989 1
+ 1988 8
= 1990 1991
all 1992
spec 23 69 294
spec 1993 70 1994
spec 1987 17 1995
subst 1968 1970 1927 1984 1996
= 1963 1025
refl 1961
law 1999
subst 1998 68 71 294 2000
subst 1964 1965 1927 1997 2001
mulS 17 8
law 2003
subst 1960 1961 1927 2002 2004
= 1955 259
addS 5 1
law 2007
refl 1925
law 2009
subst 2006 1210 9 2008 2010
subst 1956 1957 1927 2005 2011
intro 2012
gen 2013
mp 1930 1954 2014
gen 2015
gen 2016
mp 75 1924 2017
intro 2018
* 154 5
= 1795 2020
imp 65 2021
all 2022
= 1801 48
ind 65
= 1807 1
subst 938 48 0 936 940
subst 2026 0 48 2027 1811
mp 2024 2025 2028
= 1843 1
= 1840 1
+ 64 5
* 6 17
= 1 2033
spec 62 1 294
spec 61 5 2035
refl 2020
law 2037
subst 2034 2020 2032 2036 2038
= 1840 42
refl 1838
law 2041
subst 2040 59 64 294 2042
subst 2031 2032 2020 2039 2043
subst 2030 1838 2020 2044 1846
intro 2045
gen 2046
mp 2023 2029 2047
gen 2048
mp 67 2019 2049
intro 2050
* 6 154
+ 1795 154
= 2052 2053
imp 61 2054
all 2055
* 154 0
+ 1801 0
= 2057 2058
ind 61
* 6 0
= 2061 1
+ 1807 0
= 1 2063
add0 1801
law 2065
refl 2058
law 2067
subst 2064 2058 1801 2066 2068
subst 728 1801 2058 2069 1814
mul0 154
law 2071
subst 2062 0 2058 2070 2072
mp 2059 2060 2073
* 162 6
= 2075 1
+ 58 6
* 162 5
+ 2078 162
= 2079 1
+ 60 6
+ 69 5
+ 2082 162
= 2083 1
+ 60 5
s 2085
+ 2082 17
s 2087
= 2088 1
+ 1838 1
s 2090
+ 1840 5
s 2092
= 2093 1
+ 1838 154
+ 1840 6
= 2096 1212
refl 2095
law 2098
subst 2097 1838 1795 1849 2099
= 1 2096
addS 1838 1
law 2102
subst 2101 2095 2091 2103 2099
subst 2094 2095 2053 2100 2104
= 2088 154
+ 2082 1
+ 1854 5
= 2107 2108
+ 1827 5
+ 2110 1
+ 1973 5
= 2111 2112
all 2113
spec 29 59 294
spec 2114 1 2115
spec 2109 5 2116
refl 2086
law 2118
subst 2106 2085 2090 2117 2119
subst 2089 2091 2053 2105 2120
addS 60 5
law 2122
subst 2084 2086 2053 2121 2123
= 2079 1216
refl 2077
law 2126
subst 2125 58 60 294 2127
subst 2080 2081 2053 2124 2128
mulS 6 1
law 2130
subst 2076 2077 2053 2129 2131
intro 2132
gen 2133
mp 2056 2074 2134
gen 2135
mp 63 2051 2136
intro 2137
* 51 154
= 2139 154
imp 56 2140
all 2141
* 51 0
= 2143 0
ind 56
mul0 51
law 2146
mp 2144 2145 2147
* 51 6
= 2149 1
+ 55 51
* 51 5
+ 2152 51
= 2153 1
+ 55 0
s 2155
+ 2152 0
s 2157
= 2158 1
s 55
s 2152
= 2161 154
refl 2160
law 2163
subst 2162 55 1 294 2164
= 2158 154
add0 55
law 2167
refl 2156
law 2169
subst 2166 2155 55 2168 2170
subst 2159 2160 154 2165 2171
addS 55 0
law 2173
subst 2154 2156 154 2172 2174
mulS 51 1
law 2176
subst 2150 2151 154 2175 2177
intro 2178
gen 2179
mp 2142 2148 2180
mp 57 2138 2181
intro 2182
= 874 1
+ 1801 1
+ 1807 5
= 2186 1
= 2186 13
refl 2185
law 2189
subst 2188 1801 0 1811 2190
subst 2187 2 1 1774 2191
mulS 1 0
law 2193
subst 2184 2185 1 2192 2194
gen 2195
mp 54 2183 2196
intro 2197
* 0 154
= 2199 0
imp 49 2200
all 2201
* 0 0
= 2203 0
ind 49
mul0 0
law 2206
mp 2204 2205 2207
* 0 6
= 2209 1
+ 48 0
+ 937 0
= 2212 1
add0 48
law 2214
subst 2213 48 0 294 2215
mulS 0 1
law 2217
subst 2210 2211 0 2216 2218
intro 2219
gen 2220
mp 2202 2208 2221
mp 50 2198 2222
intro 2223
= 113 25
= 112 17
imp 2225 2226
= 128 8
= 127 5
imp 2228 2229
all 2230
spec 40 17 294
spec 2231 5 2232
spec 2227 1 2233
= 1013 1
+ 5 112
= 2236 1
spec 14 5 1060
subst 2237 13 8 2238 294
= 113 1025
spec 15 17 294
spec 2240 1 2241
subst 2235 42 8 2239 2242
mp 36 2234 2243
intro 2244
gen 2245
gen 2246
gen 2247
mp 47 2224 2248
intro 2249
+ 17 154
= 2251 1210
imp 2252 37
imp 38 2253
all 2254
= 1067 1065
imp 2256 104
ind 38
subst 1764 1065 1 1071 294
subst 464 1067 1 2259 1233
intro 2260
mp 2257 2258 2261
s 25
= 2263 9
inj 25 8
law 2265
s 1013
= 2267 1
+ 112 6
= 2269 1
subst 2270 1210 9 2008 294
= 1 2269
addS 17 1
law 2273
refl 2251
law 2275
subst 2272 2251 2263 2274 2276
subst 2268 2251 9 2271 2277
mp 2264 2266 2278
mp 36 294 2279
intro 2280
intro 2281
gen 2282
mp 2255 2262 2283
gen 2284
gen 2285
mp 41 2250 2286
intro 2287
+ 112 18
= 2289 1
+ 1883 5
= 2291 1
+ 1716 1
+ 17 112
+ 2294 1
+ 17 113
= 2295 2296
spec 1702 17 1703
spec 2297 1 2298
= 2291 13
spec 2240 5 2241
refl 19
law 2302
subst 2300 18 1716 2301 2303
subst 2292 2293 31 2299 2304
= 1 2291
+ 1883 1
+ 112 25
= 2307 2308
= 1676 1660
all 2310
spec 23 17 294
spec 2311 5 2312
spec 2309 1 2313
subst 2306 19 20 2314 2303
subst 2290 19 31 2305 2315
gen 2316
gen 2317
gen 2318
mp 35 2288 2319
intro 2320
+ 17 13
+ 1013 17
= 1 2323
spec 2311 1 2312
spec 1701 5 2325
refl 26
law 2327
subst 2324 26 2322 2326 2328
= 2289 113
refl 20
law 2331
subst 2330 8 13 1244 2332
subst 2290 2322 26 2329 2333
subst 2292 20 26 2334 2314
gen 2335
gen 2336
gen 2337
mp 30 2321 2338
intro 2339
+ 18 154
+ 17 1210
= 2341 2342
imp 21 2343
all 2344
+ 8 0
+ 5 1065
= 2346 2347
ind 21
+ 18 0
= 2350 1
= 18 25
= 1 1067
refl 1065
law 2354
subst 2353 1065 1 1071 2355
refl 8
law 2357
subst 2352 1 1065 2356 2358
add0 8
law 2360
subst 2351 8 2347 2359 2361
mp 2348 2349 2362
+ 1883 6
= 2364 1
s 19
s 2291
= 2367 1
s 20
s 2289
= 2370 1
+ 17 9
+ 112 1958
= 2373 113
= 1 1224
subst 2375 1210 9 2008 1292
refl 2372
law 2377
subst 2374 9 1210 2376 2378
= 1 2373
addS 17 8
law 2381
subst 2380 2372 2369 2382 2378
subst 2371 2372 2342 2379 2383
= 2367 154
refl 2366
law 2386
subst 2385 19 20 294 2387
subst 2368 2369 2342 2384 2388
addS 18 1
law 2390
subst 2365 2366 2342 2389 2391
intro 2392
gen 2393
mp 2345 2363 2394
gen 2395
gen 2396
mp 24 2340 2397
intro 2398
+ 154 5
= 1210 2400
imp 14 2401
all 2402
= 1065 2
ind 14
+ 0 5
= 1 2406
refl 2
law 2408
subst 2407 2 1 1774 2409
subst 1762 1 2 2410 1071
mp 2404 2405 2411
= 1958 1
s 13
+ 6 17
= 1 2415
spec 11 1 294
spec 10 5 2417
refl 2400
law 2419
subst 2416 2400 2414 2418 2420
= 1958 154
refl 9
law 2423
subst 2422 8 13 294 2424
subst 2413 2414 2400 2421 2425
subst 1225 9 2400 2426 2008
intro 2427
gen 2428
mp 2403 2412 2429
gen 2430
mp 16 2399 2431
intro 2432
+ 6 154
s 1210
= 2434 2435
imp 10 2436
all 2437
+ 154 0
= 2439 1066
ind 10
+ 6 0
= 2442 1
subst 1176 1 1065 2356 1199
add0 154
law 2445
subst 2443 154 1066 2444 2446
mp 2440 2441 2447
+ 162 6
= 2449 1
s 7
s 1226
= 2452 1
s 9
s 1958
= 2455 154
refl 2454
law 2457
subst 2456 9 1210 2376 2458
= 2452 154
refl 2451
law 2461
subst 2460 7 9 294 2462
subst 2453 2454 2435 2459 2463
addS 6 1
law 2465
subst 2450 2451 2435 2464 2466
intro 2467
gen 2468
mp 2438 2448 2469
gen 2470
mp 12 2433 2471
intro 2472
+ 0 154
= 2474 154
imp 3 2475
all 2476
+ 0 0
= 2478 0
ind 3
add0 0
law 2481
mp 2479 2480 2482
+ 0 6
= 2484 1
s 2
s 2406
= 2487 154
refl 2486
law 2489
subst 2488 2 1 294 2490
addS 0 1
law 2492
subst 2485 2486 154 2491 2493
intro 2494
gen 2495
mp 2477 2483 2496
mp 4 2473 2497"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → ((((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False)) → False) → False)) → False)) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → (n0 = n1)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False)) → False) → False)) → False)) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → (n0 = n1)) → (((n0 = n1) → (∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False)) → False) → False)) → False)) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (∀ n2 : Nat, (((((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False)) → False) → False)) → False)) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False)) → False)) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → False) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))) → (((n0 = 0) → False) ∧ (∃ n2 : Nat, ((n1 * n2) = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (∃ n3 : Nat, ((n2 * n3) = n0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n1)) ∧ (∃ n3 : Nat, ((n2 * n3) = n1))))) ∧ (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n1)) ∧ (∃ n3 : Nat, ((n2 * n3) = n1)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (∃ n3 : Nat, ((n2 * n3) = n0))))))) → (n0 = n1)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (∃ n3 : Nat, ((n2 * n3) = n0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n1)) ∧ (∃ n3 : Nat, ((n2 * n3) = n1))))) ∧ (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n1)) ∧ (∃ n3 : Nat, ((n2 * n3) = n1)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (∃ n3 : Nat, ((n2 * n3) = n0))))))) → (n0 = n1)) ∧ ((n0 = n1) → (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (∃ n3 : Nat, ((n2 * n3) = n0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n1)) ∧ (∃ n3 : Nat, ((n2 * n3) = n1))))) ∧ (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n1)) ∧ (∃ n3 : Nat, ((n2 * n3) = n1)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (∃ n3 : Nat, ((n2 * n3) = n0))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (∀ n2 : Nat, (((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (∃ n3 : Nat, ((n2 * n3) = n0)))) ∧ (∃ n3 : Nat, ((n2 * n3) = n1))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n1)) ∧ (∃ n3 : Nat, ((n2 * n3) = n1))))) ∧ (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n1)) ∧ (∃ n3 : Nat, ((n2 * n3) = n1)))) → (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 + n3) = n0)) ∧ (∃ n3 : Nat, ((n2 * n3) = n0)))) ∧ (∃ n3 : Nat, ((n2 * n3) = n1)))))))))))))) :=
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
