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
v n8
* 2 108
= 24 109
imp 110 9
all 111
imp 112 9
s 2
s 114
s 115
s 116
s 117
s 118
s 119
s 120
* 5 121
s 122
+ 123 3
= 124 55
imp 125 9
all 126
imp 127 9
+ 60 122
= 39 129
imp 130 9
all 131
imp 132 9
imp 133 9
imp 128 134
imp 135 9
imp 48 136
imp 113 137
all 138
all 139
* 2 25
s 141
* 142 5
s 143
= 74 144
imp 145 9
all 146
imp 147 9
* 3 144
+ 149 32
= 13 150
imp 151 9
all 152
imp 153 9
imp 154 9
imp 148 155
imp 156 9
imp 157 9
imp 140 158
imp 159 9
imp 160 9
imp 22 161
imp 162 9
imp 163 9
all 164
imp 165 9
imp 166 9
all 167
imp 168 9
s 121
* 170 3
= 171 13
imp 172 9
all 173
imp 174 9
* 5 32
+ 13 176
* 121 177
+ 32 178
= 171 179
imp 180 9
all 181
imp 182 9
imp 175 183
imp 169 184
all 185
all 186
all 187
all 188
imp 189 9
imp 107 190
imp 191 9"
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
= 59 0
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
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
s 51
+ 221 1
* 51 5
s 223
= 222 224
imp 225 89
all 226
imp 227 89
* 1 224
+ 229 51
= 17 230
imp 231 89
all 232
imp 233 89
imp 234 89
imp 228 235
imp 236 89
= 174 0
imp 238 89
all 239
imp 240 89
* 173 117
s 242
= 7 243
imp 244 89
all 245
imp 246 89
* 1 243
+ 248 5
= 132 249
imp 250 89
all 251
imp 252 89
imp 253 89
imp 247 254
imp 255 89
v n5
* 5 257
s 258
+ 259 1
s 173
* 261 117
s 262
= 260 263
imp 264 89
all 265
imp 266 89
* 1 263
+ 268 258
= 132 269
imp 270 89
all 271
imp 272 89
imp 273 89
imp 267 274
imp 275 89
imp 256 276
imp 241 277
all 278
all 279
imp 237 89
imp 280 281
imp 282 89
imp 283 89
imp 237 284
imp 285 89
imp 286 89
all 287
imp 288 89
imp 289 89
all 290
imp 291 89
all 292
+ 51 1
= 294 6
imp 295 89
all 296
imp 297 89
all 298
= 294 17
imp 300 89
all 301
imp 302 89
= 294 5
imp 304 89
all 305
imp 306 89
= 294 69
imp 308 89
all 309
imp 310 89
imp 307 311
imp 303 312
all 313
all 314
* 117 1
= 316 17
imp 317 89
all 318
imp 319 89
= 316 69
imp 321 89
all 322
imp 323 89
imp 320 324
all 325
all 326
all 327
imp 178 113
all 329
all 330
= 25 69
imp 332 89
all 333
imp 334 89
imp 307 335
all 336
all 337
= 8 117
imp 339 89
all 340
imp 341 89
= 59 17
imp 343 89
all 344
imp 345 89
imp 342 346
imp 307 347
all 348
imp 126 89
imp 349 350
imp 351 89
imp 352 89
imp 307 353
imp 354 89
imp 355 89
all 356
imp 357 89
all 358
all 359
s 117
= 7 361
imp 362 89
all 363
imp 364 89
* 361 1
+ 366 5
= 367 17
imp 368 89
all 369
imp 370 89
imp 371 89
imp 365 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
* 243 1
+ 380 5
= 381 132
imp 382 89
all 383
imp 384 89
imp 385 89
imp 247 386
imp 387 89
imp 388 256
all 389
all 390
all 391
all 392
imp 256 89
all 394
imp 395 89
all 396
all 397
all 398
imp 307 202
all 400
* 5 5
* 5 402
s 403
= 58 404
imp 405 89
all 406
imp 407 89
imp 307 408
all 409
* 117 17
* 411 59
* 153 70
= 412 413
all 414
all 415
all 416
all 417
= 294 132
imp 419 89
all 420
imp 421 89
= 8 132
imp 423 89
all 424
imp 425 89
= 59 257
imp 427 89
all 428
imp 429 89
imp 426 430
imp 307 431
all 432
= 25 117
imp 434 89
all 435
imp 436 89
= 7 17
imp 438 89
all 439
imp 440 89
* 173 257
s 442
* 443 5
* 361 257
s 445
* 446 1
s 447
= 444 448
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
imp 441 455
imp 437 456
imp 433 457
imp 422 458
all 459
all 460
all 461
all 462
s 70
* 5 464
+ 465 1
* 17 466
s 467
s 69
* 469 464
= 468 470
all 471
all 472
all 473
= 59 117
imp 475 89
all 476
imp 477 89
imp 209 478
imp 307 479
all 480
= 7 117
imp 482 89
all 483
imp 484 89
* 6 132
s 486
* 487 1
* 361 132
s 489
* 490 17
s 491
= 488 492
imp 493 89
all 494
imp 495 89
imp 485 496
all 497
imp 498 89
all 499
imp 500 89
imp 481 501
imp 303 502
all 503
all 504
s 366
+ 411 5
* 506 507
+ 17 508
* 1 507
+ 510 17
* 511 361
+ 512 5
= 509 513
all 514
all 515
all 516
all 517
= 174 490
imp 519 89
all 520
imp 521 89
* 1 490
+ 523 17
= 257 524
imp 525 89
all 526
imp 527 89
imp 528 89
imp 522 529
imp 530 89
* 490 1
= 532 5
imp 533 89
all 534
imp 535 89
+ 257 5
= 537 524
imp 538 89
all 539
imp 540 89
imp 541 89
imp 522 542
imp 543 89
imp 536 544
imp 531 545
all 546
all 547
all 548
all 549
all 550
= 294 117
imp 552 89
all 553
imp 554 89
= 59 132
imp 556 89
all 557
imp 558 89
imp 342 559
imp 307 560
all 561
= 5 524
imp 563 89
all 564
imp 565 89
imp 566 89
imp 522 567
imp 568 89
= 174 257
imp 570 89
all 571
imp 572 89
v n6
* 173 574
s 575
= 7 576
imp 577 89
all 578
imp 579 89
v n7
* 1 576
+ 582 5
= 581 583
imp 584 89
all 585
imp 586 89
imp 587 89
imp 580 588
imp 589 89
= 117 583
imp 591 89
all 592
imp 593 89
imp 594 89
imp 580 595
imp 596 89
imp 590 597
imp 573 598
all 599
all 600
imp 601 89
imp 569 602
imp 603 89
imp 604 89
all 605
imp 606 89
imp 342 607
imp 562 608
imp 555 609
all 610
all 611
all 612
all 613
imp 256 426
all 615
all 616
all 617
all 618
imp 205 441
all 620
all 621
s 132
+ 623 1
s 257
= 624 625
imp 626 89
all 627
imp 628 89
* 623 5
+ 630 117
= 631 257
* 623 1
+ 633 17
= 634 257
imp 635 209
imp 632 636
imp 629 637
all 638
all 639
all 640
all 641
all 642
all 643
= 174 361
imp 645 89
all 646
imp 647 89
+ 366 17
= 649 132
imp 650 89
all 651
imp 652 89
imp 653 89
imp 648 654
imp 655 89
= 367 132
imp 657 89
all 658
imp 659 89
imp 660 89
imp 365 661
imp 662 89
imp 663 109
imp 656 664
all 665
all 666
all 667
all 668
imp 256 388
all 670
all 671
all 672
all 673
= 7 490
imp 675 89
all 676
imp 677 89
+ 523 5
= 257 679
imp 680 89
all 681
imp 682 89
imp 683 89
imp 678 684
imp 685 89
imp 686 109
imp 531 687
all 688
all 689
all 690
all 691
all 692
= 133 5
imp 694 89
all 695
imp 696 89
* 173 132
s 698
= 7 699
imp 700 89
all 701
imp 702 89
* 1 699
+ 704 5
= 117 705
imp 706 89
all 707
imp 708 89
imp 709 89
imp 703 710
imp 711 89
imp 590 712
imp 573 713
all 714
all 715
imp 716 89
all 717
imp 718 89
imp 697 719
imp 349 720
imp 307 721
all 722
all 723
all 724
all 725
+ 361 1
s 630
= 727 728
imp 729 89
all 730
imp 731 89
* 1 728
+ 733 117
= 17 734
imp 735 89
all 736
imp 737 89
imp 738 89
imp 732 739
imp 740 89
= 174 574
imp 742 89
all 743
imp 744 89
* 173 581
s 746
= 7 747
imp 748 89
all 749
imp 750 89
v n8
* 1 747
+ 753 5
= 752 754
imp 755 89
all 756
imp 757 89
imp 758 89
imp 751 759
imp 760 89
imp 761 256
imp 745 762
all 763
all 764
imp 765 89
imp 741 766
imp 767 89
imp 768 89
all 769
imp 770 89
imp 771 89
all 772
imp 773 89
all 774
all 775
all 776
all 777
* 173 752
s 779
= 7 780
imp 781 89
all 782
imp 783 89
v n9
* 1 780
+ 786 5
= 785 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 784 792
imp 793 89
imp 794 590
imp 573 795
all 796
all 797
= 174 117
imp 799 89
all 800
imp 801 89
= 257 705
imp 803 89
all 804
imp 805 89
imp 806 89
imp 703 807
imp 808 89
imp 809 590
imp 802 810
imp 798 811
all 812
all 813
all 814
all 815
all 816
all 817
all 818
* 5 581
s 820
+ 821 1
= 822 263
imp 823 89
all 824
imp 825 89
+ 268 820
= 132 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 826 832
imp 833 89
imp 256 834
imp 745 835
all 836
all 837
imp 741 89
imp 838 839
imp 840 89
imp 841 89
imp 237 842
imp 843 89
imp 844 89
all 845
imp 846 89
imp 847 89
all 848
imp 849 89
s 574
= 174 851
imp 852 89
all 853
imp 854 89
imp 855 835
all 856
all 857
* 117 257
s 859
+ 860 1
s 623
* 862 5
s 863
= 861 864
imp 865 89
all 866
imp 867 89
* 1 864
+ 869 859
= 17 870
imp 871 89
all 872
imp 873 89
imp 874 89
imp 868 875
imp 876 89
imp 877 89
imp 858 878
imp 879 89
imp 880 89
imp 237 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 850 889
all 890
all 891
all 892
imp 850 89
all 894
imp 895 89
all 896
all 897
= 8 0
imp 899 89
all 900
imp 901 89
imp 902 196
all 903
= 316 18
imp 905 89
all 906
imp 907 89
= 316 5
imp 909 89
all 910
imp 911 89
imp 908 912
imp 320 913
all 914
all 915
all 916
imp 908 320
imp 912 918
all 919
all 920
all 921
+ 17 153
+ 0 316
= 923 924
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
= 70 5
imp 932 89
all 933
imp 934 89
imp 931 935
all 936
all 937
* 257 5
+ 132 939
* 257 1
+ 117 941
= 940 942
imp 943 89
all 944
imp 945 89
imp 946 89
all 947
imp 948 89
+ 117 939
+ 17 941
= 950 951
imp 952 89
all 953
imp 954 89
imp 955 89
all 956
imp 957 89
= 940 951
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 958 965
imp 949 966
all 967
all 968
all 969
all 970
+ 17 132
+ 972 939
+ 17 117
+ 974 941
= 973 975
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 949 982
all 983
all 984
all 985
all 986
* 17 132
+ 988 939
* 17 117
+ 990 941
= 989 991
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
imp 949 998
all 999
all 1000
all 1001
all 1002
+ 138 939
+ 117 17
+ 1005 941
= 1004 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 949 1013
all 1014
all 1015
all 1016
all 1017
* 574 5
+ 257 1019
* 574 1
+ 132 1021
= 1020 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
+ 117 1019
+ 17 1021
= 1030 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
+ 257 117
+ 1039 1019
+ 138 1021
= 1040 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 1038 1048
imp 1029 1049
all 1050
all 1051
all 1052
all 1053
all 1054
imp 935 931
all 1056
all 1057
+ 151 939
+ 411 941
= 1059 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 949 1067
all 1068
all 1069
all 1070
all 1071
* 5 574
s 1073
+ 1074 1
= 1075 263
imp 1076 89
all 1077
imp 1078 89
+ 268 1073
= 132 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1079 1085
imp 1086 89
imp 256 1087
imp 241 1088
all 1089
all 1090
= 727 224
imp 1092 89
all 1093
imp 1094 89
+ 229 117
= 17 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
imp 1095 1101
imp 1102 89
imp 1103 89
imp 1091 1104
imp 1105 89
imp 1106 89
imp 237 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
= 1 51
imp 1115 1116
all 1117
all 1118
= 727 864
imp 1120 89
all 1121
imp 1122 89
+ 869 117
= 17 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1123 1129
imp 1130 89
imp 1131 89
imp 858 1132
imp 1133 89
imp 1134 89
imp 237 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
= 174 581
imp 1144 89
all 1145
imp 1146 89
* 5 752
s 1148
+ 1149 1
= 1150 263
imp 1151 89
all 1152
imp 1153 89
+ 268 1148
= 132 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1154 1160
imp 1161 89
imp 256 1162
imp 1147 1163
all 1164
all 1165
* 625 5
s 1167
= 727 1168
imp 1169 89
all 1170
imp 1171 89
* 1 1168
+ 1173 117
= 17 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
imp 1172 1179
imp 1180 89
imp 1181 89
imp 1166 1182
imp 1183 89
imp 1184 89
imp 237 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
* 1 117
= 5 1194
imp 1195 89
imp 1193 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1143 1201
all 1202
all 1203
all 1204
= 624 1168
imp 1206 89
all 1207
imp 1208 89
+ 1173 132
= 17 1210
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
imp 1209 1215
imp 1216 89
imp 1217 89
imp 1166 1218
imp 1219 89
imp 1220 89
imp 237 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1193 109
imp 1229 1230
all 1231
all 1232
all 1233
all 1234
* 5 785
s 1236
+ 1237 1
= 1238 263
imp 1239 89
all 1240
imp 1241 89
+ 268 1236
= 132 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1242 1248
imp 1249 89
imp 256 1250
imp 745 1251
all 1252
all 1253
imp 1254 839
imp 1255 89
imp 1256 89
imp 237 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
+ 752 574
= 174 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 1251
all 1271
all 1272
* 257 117
s 1274
+ 1275 1
+ 574 132
s 1277
* 1278 5
s 1279
= 1276 1280
imp 1281 89
all 1282
imp 1283 89
* 1 1280
+ 1285 1274
= 17 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
imp 1284 1291
imp 1292 89
imp 1293 89
imp 1273 1294
imp 1295 89
imp 1296 89
imp 237 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1265 1305
all 1306
all 1307
imp 850 1308
all 1309
all 1310
all 1311
* 752 574
= 174 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 1251
all 1318
all 1319
* 574 132
s 1321
* 1322 5
s 1323
= 727 1324
imp 1325 89
all 1326
imp 1327 89
* 1 1324
+ 1329 117
= 17 1330
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1328 1335
imp 1336 89
imp 1337 89
imp 1320 1338
imp 1339 89
imp 1340 89
imp 237 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 850 1349
all 1350
all 1351
imp 850 1352
all 1353
all 1354
all 1355
= 174 51
imp 1357 89
all 1358
imp 1359 89
imp 1360 277
all 1361
all 1362
* 221 5
s 1364
= 727 1365
imp 1366 89
all 1367
imp 1368 89
* 1 1365
+ 1370 117
= 17 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1369 1376
imp 1377 89
imp 1378 89
imp 1363 1379
imp 1380 89
imp 1381 89
imp 237 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
all 1390
= 174 221
imp 1392 89
all 1393
imp 1394 89
imp 1395 277
all 1396
all 1397
* 117 117
s 1399
+ 1400 1
s 221
* 1402 5
s 1403
= 1401 1404
imp 1405 89
all 1406
imp 1407 89
* 1 1404
+ 1409 1399
= 17 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 1408 1415
imp 1416 89
imp 1417 89
imp 1398 1418
imp 1419 89
imp 1420 89
imp 237 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
all 1429
s 581
= 174 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 1163
all 1436
all 1437
s 625
* 1439 5
s 1440
= 727 1441
imp 1442 89
all 1443
imp 1444 89
* 1 1441
+ 1446 117
= 17 1447
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 1445 1452
imp 1453 89
imp 1454 89
imp 1438 1455
imp 1456 89
imp 1457 89
imp 237 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
* 5 117
= 1 1467
imp 1466 1468
imp 1229 1469
all 1470
all 1471
all 1472
all 1473
+ 1274 1019
+ 151 1021
= 1475 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1038 1483
imp 1029 1484
all 1485
all 1486
all 1487
all 1488
all 1489
s 1402
s 1491
s 1492
s 1493
s 1494
s 1495
s 1496
* 1497 1497
* 5 1498
s 1499
+ 1500 1
= 1501 263
imp 1502 89
all 1503
imp 1504 89
+ 268 1499
= 132 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1505 1511
imp 1512 89
imp 256 1513
imp 745 1514
all 1515
all 1516
imp 1517 839
imp 1518 89
imp 1519 89
imp 237 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
s 1497
* 1529 5
+ 17 1530
* 1529 1
+ 51 1532
= 1531 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1528 1540
all 1541
all 1542
* 221 574
= 174 1544
imp 1545 89
all 1546
imp 1547 89
* 5 1497
s 1549
+ 1550 1
= 1551 263
imp 1552 89
all 1553
imp 1554 89
+ 268 1549
= 132 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1555 1561
imp 1562 89
imp 256 1563
imp 1548 1564
all 1565
all 1566
* 221 132
s 1568
* 1569 5
s 1570
= 727 1571
imp 1572 89
all 1573
imp 1574 89
* 1 1571
+ 1576 117
= 17 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1575 1582
imp 1583 89
imp 1584 89
imp 1567 1585
imp 1586 89
imp 1587 89
imp 237 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1596 1540
all 1597
all 1598
* 221 752
= 174 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 1564
all 1605
all 1606
s 1544
* 1608 5
s 1609
= 727 1610
imp 1611 89
all 1612
imp 1613 89
* 1 1610
+ 1615 117
= 17 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1614 1621
imp 1622 89
imp 1623 89
imp 1607 1624
imp 1625 89
imp 1626 89
imp 237 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
= 1532 17
imp 1636 89
all 1637
imp 1638 89
+ 17 1467
* 1497 1640
+ 117 1641
= 1532 1642
imp 1643 89
all 1644
imp 1645 89
imp 1639 1646
imp 1635 1647
all 1648
all 1649
all 1650
all 1651
hyp
mp 898 1653 1653
mp 1652 1654 1653
intro 1655
intro 1656
+ 117 988
* 1497 1658
+ 132 1659
+ 1660 1530
+ 0 1532
= 1661 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
= 1531 1662
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
= 1532 5
imp 1677 89
all 1678
imp 1679 89
imp 1676 1680
* 1 17
+ 5 1682
* 1497 1683
+ 17 1684
spec 937 1529 1653
spec 1681 1685 1686
* 1497 132
+ 132 1688
+ 1689 1530
= 1690 1662
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
+ 1689 1532
= 1661 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
+ 132 859
* 1497 1706
+ 257 1707
+ 1708 1530
* 1497 257
+ 257 1710
+ 1711 1532
= 1709 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
+ 1711 1530
+ 17 1532
= 1720 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
= 1709 1721
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1728 1735
imp 1719 1736
* 132 574
+ 257 1738
* 1497 1739
+ 574 1740
+ 1741 1530
+ 117 1532
= 1742 1743
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
+ 117 1530
= 1751 1721
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
= 1742 1721
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1758 1765
imp 1750 1766
all 1767
* 1497 17
+ 17 1769
+ 132 1530
= 1771 1743
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
= 1771 1721
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1758 1785
imp 1778 1786
all 1787
all 1788
spec 970 1529 1653
spec 1789 1685 1790
spec 1768 1770 1791
spec 1737 0 1792
+ 1659 1530
+ 1688 1532
= 1794 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
+ 1707 1530
+ 1710 1532
= 1803 1804
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
+ 17 1707
+ 1812 1530
+ 17 1710
+ 1814 1532
= 1813 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1811 1822
+ 1740 1530
= 1824 1743
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
+ 17 1740
+ 1832 1530
+ 974 1532
= 1833 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1831 1841
all 1842
+ 972 1530
= 1844 1834
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1778 1851
all 1852
all 1853
spec 986 1529 1653
spec 1854 1684 1855
spec 1843 1769 1856
spec 1823 17 1857
+ 1658 1530
+ 132 1532
= 1859 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
+ 1706 1530
+ 257 1532
= 1868 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
* 17 1706
+ 1877 1530
* 17 257
+ 1879 1532
= 1878 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1876 1887
+ 1739 1530
= 1889 1743
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
* 17 1739
+ 1897 1530
+ 990 1532
= 1898 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1896 1906
all 1907
+ 988 1530
= 1909 1899
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1778 1916
all 1917
all 1918
spec 1002 1529 1653
spec 1919 1683 1920
spec 1908 17 1921
spec 1888 1497 1922
= 1868 1721
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
+ 0 17
spec 3 17 1653
= 1909 1860
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
= 1751 1662
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
= 1771 1662
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
+ 859 1530
= 1954 1721
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
+ 1931 1532
= 1868 1962
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1961 1969
imp 1953 1970
+ 257 1530
= 1972 1662
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
+ 1039 1530
= 1980 1962
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1758 1987
imp 1979 1988
all 1989
+ 574 1530
= 1991 1860
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
+ 574 117
+ 1999 1530
+ 138 1532
= 2000 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 1758 2008
imp 1998 2009
all 2010
all 2011
= 1972 1860
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
= 1980 2001
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 1758 2026
imp 2019 2027
all 2028
all 2029
all 2030
spec 1054 1529 1653
spec 2031 5 2032
spec 2012 0 2033
spec 1990 1682 2034
spec 1971 17 2035
imp 1680 1676
spec 1057 1529 1653
spec 2037 5 2038
mp 1639 2039 1653
mp 1946 2036 2040
* 51 17
spec 56 17 1653
= 1751 1533
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
+ 411 1530
+ 2042 1532
= 2051 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2050 2059
+ 151 1530
+ 411 1532
= 2061 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 1778 2069
all 2070
all 2071
spec 1071 1529 1653
spec 2072 1 2073
spec 2071 51 2074
spec 2060 17 2075
* 221 785
= 174 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 1564
all 2082
all 2083
* 221 581
s 2085
* 2086 5
s 2087
= 727 2088
imp 2089 89
all 2090
imp 2091 89
* 1 2088
+ 2093 117
= 17 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2092 2099
imp 2100 89
imp 2101 89
imp 2084 2102
imp 2103 89
imp 2104 89
imp 237 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 1540
spec 1598 117 1653
spec 2114 1 2115
mp 1635 2116 1653
mp 1540 2076 2117
subst 1961 2042 17 2043 2118
mp 1939 2041 2119
subst 1930 1931 17 1932 2120
mp 1867 1923 2121
mp 1802 1858 2122
mp 1705 1793 2123
* 1497 117
+ 117 2125
= 1532 2126
imp 2127 89
all 2128
imp 2129 89
spec 2037 1770 2038
* 1529 17
= 2132 1770
spec 2128 17 1653
* 1529 117
= 2135 1
+ 17 17
+ 17 2137
+ 17 2138
+ 17 2139
+ 17 2140
+ 17 2141
+ 17 2142
+ 17 2143
+ 17 2144
+ 17 2145
= 1 2126
= 2126 118
= 2125 1
+ 51 51
+ 51 2150
+ 51 2151
+ 51 2152
+ 51 2153
+ 51 2154
+ 51 2155
+ 51 2156
+ 51 2157
* 2158 17
* 2158 117
= 2160 1
* 2157 17
+ 2042 2162
* 51 117
* 2157 117
+ 2164 2165
= 2166 1
+ 17 2162
+ 117 2165
= 2169 118
= 2165 1
* 2156 17
+ 2042 2172
* 2156 117
+ 2164 2174
= 2175 1
+ 17 2172
+ 117 2174
= 2178 118
= 2174 1
* 2155 17
+ 2042 2181
* 2155 117
+ 2164 2183
= 2184 1
+ 17 2181
+ 117 2183
= 2187 118
= 2183 1
* 2154 17
+ 2042 2190
* 2154 117
+ 2164 2192
= 2193 1
+ 17 2190
+ 117 2192
= 2196 118
= 2192 1
* 2153 17
+ 2042 2199
* 2153 117
+ 2164 2201
= 2202 1
+ 17 2199
+ 117 2201
= 2205 118
= 2201 1
* 2152 17
+ 2042 2208
* 2152 117
+ 2164 2210
= 2211 1
+ 17 2208
+ 117 2210
= 2214 118
= 2210 1
* 2151 17
+ 2042 2217
* 2151 117
+ 2164 2219
= 2220 1
+ 17 2217
+ 117 2219
= 2223 118
= 2219 1
* 2150 17
+ 2042 2226
* 2150 117
+ 2164 2228
= 2229 1
+ 17 2226
+ 117 2228
= 2232 118
= 2228 1
+ 2042 2042
+ 2164 2164
= 2236 1
+ 17 2042
+ 117 2164
= 2239 118
refl 2238
law 2241
subst 2240 2042 17 2043 2242
+ 1 2164
= 2236 2244
refl 2235
law 2246
subst 2245 2042 17 2043 2247
subst 2237 2238 2137 2243 2248
* 2150 1
+ 55 55
= 2250 2251
+ 51 5
* 2253 1
+ 55 59
= 2254 2255
all 2256
spec 80 51 1653
spec 2257 51 2258
spec 2252 17 2259
subst 2234 2235 2137 2249 2260
refl 2231
law 2262
subst 2233 2226 2137 2261 2263
+ 1 2228
= 2229 2265
refl 2227
law 2267
subst 2266 2042 17 2043 2268
subst 2230 2231 2138 2264 2269
* 2151 1
+ 55 2250
= 2271 2272
spec 2257 2150 2258
spec 2273 17 2274
subst 2225 2227 2138 2270 2275
refl 2222
law 2277
subst 2224 2217 2138 2276 2278
+ 1 2219
= 2220 2280
refl 2218
law 2282
subst 2281 2042 17 2043 2283
subst 2221 2222 2139 2279 2284
* 2152 1
+ 55 2271
= 2286 2287
spec 2257 2151 2258
spec 2288 17 2289
subst 2216 2218 2139 2285 2290
refl 2213
law 2292
subst 2215 2208 2139 2291 2293
+ 1 2210
= 2211 2295
refl 2209
law 2297
subst 2296 2042 17 2043 2298
subst 2212 2213 2140 2294 2299
* 2153 1
+ 55 2286
= 2301 2302
spec 2257 2152 2258
spec 2303 17 2304
subst 2207 2209 2140 2300 2305
refl 2204
law 2307
subst 2206 2199 2140 2306 2308
+ 1 2201
= 2202 2310
refl 2200
law 2312
subst 2311 2042 17 2043 2313
subst 2203 2204 2141 2309 2314
* 2154 1
+ 55 2301
= 2316 2317
spec 2257 2153 2258
spec 2318 17 2319
subst 2198 2200 2141 2315 2320
refl 2195
law 2322
subst 2197 2190 2141 2321 2323
+ 1 2192
= 2193 2325
refl 2191
law 2327
subst 2326 2042 17 2043 2328
subst 2194 2195 2142 2324 2329
* 2155 1
+ 55 2316
= 2331 2332
spec 2257 2154 2258
spec 2333 17 2334
subst 2189 2191 2142 2330 2335
refl 2186
law 2337
subst 2188 2181 2142 2336 2338
+ 1 2183
= 2184 2340
refl 2182
law 2342
subst 2341 2042 17 2043 2343
subst 2185 2186 2143 2339 2344
* 2156 1
+ 55 2331
= 2346 2347
spec 2257 2155 2258
spec 2348 17 2349
subst 2180 2182 2143 2345 2350
refl 2177
law 2352
subst 2179 2172 2143 2351 2353
+ 1 2174
= 2175 2355
refl 2173
law 2357
subst 2356 2042 17 2043 2358
subst 2176 2177 2144 2354 2359
* 2157 1
+ 55 2346
= 2361 2362
spec 2257 2156 2258
spec 2363 17 2364
subst 2171 2173 2144 2360 2365
refl 2168
law 2367
subst 2170 2162 2144 2366 2368
+ 1 2165
= 2166 2370
refl 2163
law 2372
subst 2371 2042 17 2043 2373
subst 2167 2168 2145 2369 2374
* 2158 1
+ 55 2361
= 2376 2377
spec 2257 2157 2258
spec 2378 17 2379
subst 2161 2163 2145 2375 2380
= 2125 1194
= 1497 1
+ 2157 51
= 2384 1
+ 2156 51
+ 51 2386
= 2387 294
= 2386 1
+ 2155 51
+ 51 2390
= 2391 294
= 2390 1
+ 2154 51
+ 51 2394
= 2395 294
= 2394 1
+ 2153 51
+ 51 2398
= 2399 294
= 2398 1
+ 2152 51
+ 51 2402
= 2403 294
= 2402 1
+ 2151 51
+ 51 2406
= 2407 294
= 2406 1
+ 2150 51
+ 51 2410
= 2411 294
+ 2150 1
+ 51 294
= 2413 2414
+ 2253 1
+ 51 8
= 2416 2417
all 2418
spec 23 51 1653
spec 2419 51 2420
spec 2415 51 2421
refl 2411
law 2423
subst 2412 2410 2151 2422 2424
+ 2151 1
+ 51 2413
= 2426 2427
spec 2419 2150 2420
spec 2428 51 2429
subst 2409 2411 2152 2425 2430
refl 2407
law 2432
subst 2408 2406 2152 2431 2433
+ 2152 1
+ 51 2426
= 2435 2436
spec 2419 2151 2420
spec 2437 51 2438
subst 2405 2407 2153 2434 2439
refl 2403
law 2441
subst 2404 2402 2153 2440 2442
+ 2153 1
+ 51 2435
= 2444 2445
spec 2419 2152 2420
spec 2446 51 2447
subst 2401 2403 2154 2443 2448
refl 2399
law 2450
subst 2400 2398 2154 2449 2451
+ 2154 1
+ 51 2444
= 2453 2454
spec 2419 2153 2420
spec 2455 51 2456
subst 2397 2399 2155 2452 2457
refl 2395
law 2459
subst 2396 2394 2155 2458 2460
+ 2155 1
+ 51 2453
= 2462 2463
spec 2419 2154 2420
spec 2464 51 2465
subst 2393 2395 2156 2461 2466
refl 2391
law 2468
subst 2392 2390 2156 2467 2469
+ 2156 1
+ 51 2462
= 2471 2472
spec 2419 2155 2420
spec 2473 51 2474
subst 2389 2391 2157 2470 2475
refl 2387
law 2477
subst 2388 2386 2157 2476 2478
+ 2157 1
+ 51 2471
= 2480 2481
spec 2419 2156 2420
spec 2482 51 2483
subst 2385 2387 2158 2479 2484
s 2157
= 1 2384
+ 2157 0
s 2488
= 2489 198
add0 2157
law 2491
refl 2489
law 2493
subst 2490 2488 2157 2492 2494
addS 2157 0
law 2496
subst 2385 2489 2486 2495 2497
refl 2384
law 2499
subst 2487 2384 2486 2498 2500
= 1497 198
= 1496 1
s 2156
= 1 2386
+ 2156 0
s 2506
= 2507 198
add0 2156
law 2509
refl 2507
law 2511
subst 2508 2506 2156 2510 2512
addS 2156 0
law 2514
subst 2389 2507 2504 2513 2515
refl 2386
law 2517
subst 2505 2386 2504 2516 2518
= 1496 198
= 1495 1
s 2155
= 1 2390
+ 2155 0
s 2524
= 2525 198
add0 2155
law 2527
refl 2525
law 2529
subst 2526 2524 2155 2528 2530
addS 2155 0
law 2532
subst 2393 2525 2522 2531 2533
refl 2390
law 2535
subst 2523 2390 2522 2534 2536
= 1495 198
= 1494 1
s 2154
= 1 2394
+ 2154 0
s 2542
= 2543 198
add0 2154
law 2545
refl 2543
law 2547
subst 2544 2542 2154 2546 2548
addS 2154 0
law 2550
subst 2397 2543 2540 2549 2551
refl 2394
law 2553
subst 2541 2394 2540 2552 2554
= 1494 198
= 1493 1
s 2153
= 1 2398
+ 2153 0
s 2560
= 2561 198
add0 2153
law 2563
refl 2561
law 2565
subst 2562 2560 2153 2564 2566
addS 2153 0
law 2568
subst 2401 2561 2558 2567 2569
refl 2398
law 2571
subst 2559 2398 2558 2570 2572
= 1493 198
= 1492 1
s 2152
= 1 2402
+ 2152 0
s 2578
= 2579 198
add0 2152
law 2581
refl 2579
law 2583
subst 2580 2578 2152 2582 2584
addS 2152 0
law 2586
subst 2405 2579 2576 2585 2587
refl 2402
law 2589
subst 2577 2402 2576 2588 2590
= 1492 198
= 1491 1
s 2151
= 1 2406
+ 2151 0
s 2596
= 2597 198
add0 2151
law 2599
refl 2597
law 2601
subst 2598 2596 2151 2600 2602
addS 2151 0
law 2604
subst 2409 2597 2594 2603 2605
refl 2406
law 2607
subst 2595 2406 2594 2606 2608
= 1491 198
= 1402 1
s 2150
= 1 2410
= 2410 1
+ 2150 0
s 2615
= 2616 198
add0 2150
law 2618
refl 2616
law 2620
subst 2617 2615 2150 2619 2621
addS 2150 0
law 2623
subst 2614 2616 2612 2622 2624
refl 2410
law 2626
subst 2613 2410 2612 2625 2627
= 1402 198
= 1 2150
= 2150 1
+ 51 0
s 2632
= 2633 198
add0 51
law 2635
refl 2633
law 2637
subst 2634 2632 51 2636 2638
addS 51 0
law 2640
subst 2631 2633 221 2639 2641
refl 2150
law 2643
subst 2630 2150 221 2642 2644
refl 1402
law 2646
subst 2629 221 2150 2645 2647
subst 2611 2612 2410 2628 2648
subst 2611 2410 2151 2422 2649
refl 1491
law 2651
subst 2610 1402 2151 2650 2652
subst 2593 2594 2406 2609 2653
subst 2593 2406 2152 2431 2654
refl 1492
law 2656
subst 2592 1491 2152 2655 2657
subst 2575 2576 2402 2591 2658
subst 2575 2402 2153 2440 2659
refl 1493
law 2661
subst 2574 1492 2153 2660 2662
subst 2557 2558 2398 2573 2663
subst 2557 2398 2154 2449 2664
refl 1494
law 2666
subst 2556 1493 2154 2665 2667
subst 2539 2540 2394 2555 2668
subst 2539 2394 2155 2458 2669
refl 1495
law 2671
subst 2538 1494 2155 2670 2672
subst 2521 2522 2390 2537 2673
subst 2521 2390 2156 2467 2674
refl 1496
law 2676
subst 2520 1495 2156 2675 2677
subst 2503 2504 2386 2519 2678
subst 2503 2386 2157 2476 2679
refl 1497
law 2681
subst 2502 1496 2157 2680 2682
subst 2383 2486 2384 2501 2683
subst 2383 2384 2158 2485 2684
refl 1769
law 2686
subst 2382 1497 2158 2685 2687
subst 2149 2159 2145 2381 2688
refl 1770
law 2690
subst 2148 1769 2145 2689 2691
subst 2147 1770 2146 2692 2691
+ 51 2158
* 2694 17
* 2694 117
= 2696 1
+ 2042 2159
+ 2164 2160
= 2699 1
+ 17 2159
+ 117 2160
= 2702 118
refl 2701
law 2704
subst 2703 2159 2145 2381 2705
+ 1 2160
= 2699 2707
refl 2698
law 2709
subst 2708 2042 17 2043 2710
subst 2700 2701 2146 2706 2711
* 2694 1
+ 55 2376
= 2713 2714
spec 2257 2158 2258
spec 2715 17 2716
subst 2697 2698 2146 2712 2717
= 2135 1194
= 1529 1
+ 2158 51
= 2721 1
+ 51 2384
= 2723 294
refl 2723
law 2725
subst 2724 2384 2158 2485 2726
+ 2158 1
+ 51 2480
= 2728 2729
spec 2419 2157 2420
spec 2730 51 2731
subst 2722 2723 2694 2727 2732
s 2158
= 1 2721
+ 2158 0
s 2736
= 2737 198
add0 2158
law 2739
refl 2737
law 2741
subst 2738 2736 2158 2740 2742
addS 2158 0
law 2744
subst 2722 2737 2734 2743 2745
refl 2721
law 2747
subst 2735 2721 2734 2746 2748
= 1529 198
refl 1529
law 2751
subst 2750 1497 2158 2685 2752
subst 2720 2734 2721 2749 2753
subst 2720 2721 2694 2733 2754
refl 2132
law 2756
subst 2719 1529 2694 2755 2757
subst 2136 2695 2146 2718 2758
subst 2136 2146 1770 2693 2759
mp 2133 2134 2760
intro 2761
mp 2130 2131 2762
mp 1697 2124 2763
mp 1669 1687 2764
intro 2765
intro 2766
gen 2767
gen 2768
gen 2769
gen 2770
mp 1652 1657 2771
intro 2772
imp 1147 1514
all 2774
all 2775
imp 2776 1182
imp 2777 89
imp 2778 89
imp 237 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 1528 89
all 2790
imp 2791 89
spec 897 1498 1653
spec 2792 5 2793
= 174 2085
imp 2795 89
all 2796
imp 2797 89
imp 2798 1564
all 2799
all 2800
* 221 257
s 2802
* 2803 5
s 2804
= 624 2805
imp 2806 89
all 2807
imp 2808 89
* 1 2805
+ 2810 132
= 17 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 2809 2816
imp 2817 89
imp 2818 89
imp 2801 2819
imp 2820 89
imp 2821 89
imp 237 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
= 727 2805
imp 2831 89
all 2832
imp 2833 89
+ 2810 117
= 17 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2834 2840
imp 2841 89
imp 2842 89
imp 2801 2843
imp 2844 89
imp 2845 89
imp 237 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
= 624 1610
imp 2855 89
all 2856
imp 2857 89
+ 1615 132
= 17 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 2858 2864
imp 2865 89
imp 2866 89
imp 1607 2867
imp 2868 89
imp 2869 89
imp 237 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 1635 109
imp 2878 2879
= 624 2088
imp 2881 89
all 2882
imp 2883 89
+ 2093 132
= 17 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 2884 2890
imp 2891 89
imp 2892 89
imp 2084 2893
imp 2894 89
imp 2895 89
imp 237 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2113 109
imp 2904 2905
all 2906
imp 1147 1564
all 2908
all 2909
imp 2910 1218
imp 2911 89
imp 2912 89
imp 237 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2910 1182
imp 2922 89
imp 2923 89
imp 237 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 109
imp 2921 2933
all 2934
all 2935
* 221 17
spec 1234 1497 1653
spec 2936 2937 2938
spec 2907 1 2939
spec 2880 5 2940
= 174 752
imp 2942 89
all 2943
imp 2944 89
imp 2945 1514
all 2946
all 2947
* 851 5
s 2949
= 727 2950
imp 2951 89
all 2952
imp 2953 89
* 1 2950
+ 2955 117
= 17 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
imp 2954 2961
imp 2962 89
imp 2963 89
imp 2948 2964
imp 2965 89
imp 2966 89
imp 237 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 1635
imp 1528 1596
all 2977
imp 1395 1564
all 2979
all 2980
s 1498
+ 2982 1
= 2983 1404
imp 2984 89
all 2985
imp 2986 89
+ 1409 1498
= 17 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2987 2993
imp 2994 89
imp 2995 89
imp 2981 2996
imp 2997 89
imp 2998 89
imp 237 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
= 727 1404
imp 3008 89
all 3009
imp 3010 89
+ 1409 117
= 17 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 3011 3017
imp 3018 89
imp 3019 89
imp 2981 3020
imp 3021 89
imp 3022 89
imp 237 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 850 1596
all 3032
all 3033
imp 3031 3034
imp 745 1564
all 3036
all 3037
imp 3038 839
imp 3039 89
imp 3040 89
imp 237 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 1317 1564
all 3050
all 3051
imp 3052 1338
imp 3053 89
imp 3054 89
imp 237 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 850 3063
all 3064
all 3065
imp 3049 3066
all 3067
spec 1355 1497 1653
spec 3068 221 3069
spec 3035 1498 3070
spec 1429 1497 1653
mp 3007 3071 3072
spec 2978 17 3073
spec 2976 1 3074
mp 2787 3075 1653
mp 2854 2941 3076
mp 2830 3077 1653
imp 2975 1540
spec 1542 17 1653
spec 3079 1 3080
mp 2787 3081 1653
subst 1540 1 5 3078 3082
mp 2050 1653 3083
intro 3084
gen 3085
mp 2789 2794 3086
intro 3087
dne 3088
intro 3089
gen 3090
gen 3091
mp 1599 2773 3092
intro 3093
imp 855 1514
all 3095
all 3096
imp 3097 1132
imp 3098 89
imp 3099 89
imp 237 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 1540
all 3109
imp 1542 3110
all 3111
imp 241 1514
all 3113
all 3114
imp 3115 1104
imp 3116 89
imp 3117 89
imp 237 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 1540
all 3127
ind 1542
= 1 5
imp 3126 1116
spec 1118 1498 1653
spec 3131 1 3132
mp 3126 3133 1653
refl 1
law 3135
subst 3130 1 51 3134 3136
* 1529 0
+ 51 3138
= 3139 1533
imp 3140 89
all 3141
imp 3142 89
+ 51 1530
= 3144 1533
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
spec 3149 0 1653
= 3139 3139
spec 3141 0 1653
refl 3139
law 3153
mp 3151 3152 3154
intro 3155
mp 3143 3150 3156
intro 3157
subst 1540 51 1 3137 3158
intro 3159
gen 3160
mp 3128 3129 3161
* 1 1498
= 1 17
imp 1435 1514
all 3165
all 3166
= 624 1441
imp 3168 89
all 3169
imp 3170 89
+ 1446 132
= 17 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3171 3177
imp 3178 89
imp 3179 89
imp 3167 3180
imp 3181 89
imp 3182 89
imp 237 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
= 624 2950
imp 3192 89
all 3193
imp 3194 89
+ 2955 132
= 17 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3195 3201
imp 3202 89
imp 3203 89
imp 2948 3204
imp 3205 89
imp 3206 89
imp 237 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
s 752
= 174 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 1514
all 3221
all 3222
s 851
* 3224 5
s 3225
= 727 3226
imp 3227 89
all 3228
imp 3229 89
* 1 3226
+ 3231 117
= 17 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 3230 3237
imp 3238 89
imp 3239 89
imp 3223 3240
imp 3241 89
imp 3242 89
imp 237 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
= 1 1499
imp 3251 3252
imp 3215 3253
= 174 785
imp 3255 89
all 3256
imp 3257 89
imp 3258 1514
all 3259
all 3260
* 1431 5
s 3262
= 624 3263
imp 3264 89
all 3265
imp 3266 89
* 1 3263
+ 3268 132
= 17 3269
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 3267 3274
imp 3275 89
imp 3276 89
imp 3261 3277
imp 3278 89
imp 3279 89
imp 237 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
s 785
= 174 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 1514
all 3294
all 3295
s 1431
* 3297 5
s 3298
= 727 3299
imp 3300 89
all 3301
imp 3302 89
* 1 3299
+ 3304 117
= 17 3305
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 3303 3310
imp 3311 89
imp 3312 89
imp 3296 3313
imp 3314 89
imp 3315 89
imp 237 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 3252
imp 3288 3325
all 3326
imp 2776 1218
imp 3328 89
imp 3329 89
imp 237 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3167 1455
imp 3339 89
imp 3340 89
imp 237 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 3252
imp 3338 3350
all 3351
all 3352
spec 1473 1498 1653
spec 3353 17 3354
spec 3327 1 3355
spec 3254 5 3356
mp 2787 3357 1653
mp 3191 3358 1653
refl 5
law 3360
subst 3164 5 3163 3359 3361
* 117 1498
+ 3363 1530
= 3364 1721
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
* 51 51
spec 56 51 1653
+ 1498 1530
= 3374 1533
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
= 3374 1721
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
= 3364 2052
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3388 3395
imp 2050 3396
= 1771 1533
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
* 132 117
+ 3405 1530
= 3406 2052
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 1758 3413
imp 3404 3414
all 3415
+ 1274 1530
+ 151 1532
= 3417 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 1758 3425
imp 2019 3426
all 3427
all 3428
all 3429
spec 1489 1529 1653
spec 3430 1 3431
spec 3429 51 3432
spec 3416 1498 3433
spec 3397 51 3434
spec 3079 1 1653
mp 2787 3436 1653
mp 1540 3435 3437
+ 1498 3138
= 3439 1533
imp 3440 89
all 3441
imp 3442 89
spec 3379 0 1653
* 1529 1496
+ 51 3445
= 3439 3446
spec 3441 1496 1653
= 3439 1
+ 51 2694
+ 51 3450
+ 51 3451
+ 51 3452
+ 51 3453
+ 51 3454
+ 51 3455
+ 51 3456
+ 51 3457
+ 51 3458
+ 51 3459
+ 51 3460
+ 51 3461
+ 51 3462
+ 51 3463
+ 51 3464
+ 51 3465
+ 51 3466
+ 51 3467
+ 51 3468
+ 51 3469
+ 51 3470
+ 51 3471
+ 51 3472
+ 51 3473
+ 51 3474
+ 51 3475
+ 51 3476
+ 51 3477
+ 51 3478
+ 51 3479
+ 51 3480
+ 51 3481
+ 51 3482
+ 51 3483
+ 51 3484
+ 51 3485
+ 51 3486
+ 51 3487
+ 51 3488
+ 51 3489
+ 51 3490
+ 51 3491
+ 51 3492
+ 51 3493
+ 51 3494
+ 51 3495
+ 51 3496
+ 51 3497
+ 51 3498
+ 51 3499
+ 51 3500
+ 51 3501
+ 51 3502
+ 51 3503
+ 51 3504
+ 51 3505
+ 51 3506
+ 51 3507
+ 51 3508
+ 51 3509
+ 51 3510
+ 51 3511
+ 51 3512
+ 51 3513
+ 51 3514
+ 51 3515
+ 51 3516
+ 51 3517
+ 51 3518
+ 51 3519
+ 51 3520
+ 51 3521
+ 51 3522
+ 51 3523
+ 51 3524
+ 51 3525
+ 51 3526
+ 51 3527
+ 51 3528
+ 51 3529
+ 51 3530
+ 51 3531
+ 51 3532
+ 51 3533
+ 51 3534
+ 51 3535
+ 51 3536
+ 51 3537
= 1 3446
= 3446 294
= 3445 1
* 2694 2157
= 3542 1
+ 2157 3528
= 3544 1
+ 2156 3528
+ 51 3546
= 3547 294
= 3546 1
+ 2155 3528
+ 51 3550
= 3551 294
= 3550 1
+ 2154 3528
+ 51 3554
= 3555 294
= 3554 1
+ 2153 3528
+ 51 3558
= 3559 294
= 3558 1
+ 2152 3528
+ 51 3562
= 3563 294
= 3562 1
+ 2151 3528
+ 51 3566
= 3567 294
= 3566 1
+ 2150 3528
+ 51 3570
= 3571 294
spec 2415 3528 2421
refl 3571
law 3574
subst 3572 3570 3530 3573 3575
spec 2428 3528 2429
subst 3569 3571 3531 3576 3577
refl 3567
law 3579
subst 3568 3566 3531 3578 3580
spec 2437 3528 2438
subst 3565 3567 3532 3581 3582
refl 3563
law 3584
subst 3564 3562 3532 3583 3585
spec 2446 3528 2447
subst 3561 3563 3533 3586 3587
refl 3559
law 3589
subst 3560 3558 3533 3588 3590
spec 2455 3528 2456
subst 3557 3559 3534 3591 3592
refl 3555
law 3594
subst 3556 3554 3534 3593 3595
spec 2464 3528 2465
subst 3553 3555 3535 3596 3597
refl 3551
law 3599
subst 3552 3550 3535 3598 3600
spec 2473 3528 2474
subst 3549 3551 3536 3601 3602
refl 3547
law 3604
subst 3548 3546 3536 3603 3605
spec 2482 3528 2483
subst 3545 3547 3537 3606 3607
* 51 2157
* 2158 2157
+ 3609 3610
= 3611 1
+ 2157 3610
= 3613 2480
= 3610 1
+ 2157 3519
= 3616 1
+ 2156 3519
+ 51 3618
= 3619 294
= 3618 1
+ 2155 3519
+ 51 3622
= 3623 294
= 3622 1
+ 2154 3519
+ 51 3626
= 3627 294
= 3626 1
+ 2153 3519
+ 51 3630
= 3631 294
= 3630 1
+ 2152 3519
+ 51 3634
= 3635 294
= 3634 1
+ 2151 3519
+ 51 3638
= 3639 294
= 3638 1
+ 2150 3519
+ 51 3642
= 3643 294
spec 2415 3519 2421
refl 3643
law 3646
subst 3644 3642 3521 3645 3647
spec 2428 3519 2429
subst 3641 3643 3522 3648 3649
refl 3639
law 3651
subst 3640 3638 3522 3650 3652
spec 2437 3519 2438
subst 3637 3639 3523 3653 3654
refl 3635
law 3656
subst 3636 3634 3523 3655 3657
spec 2446 3519 2447
subst 3633 3635 3524 3658 3659
refl 3631
law 3661
subst 3632 3630 3524 3660 3662
spec 2455 3519 2456
subst 3629 3631 3525 3663 3664
refl 3627
law 3666
subst 3628 3626 3525 3665 3667
spec 2464 3519 2465
subst 3625 3627 3526 3668 3669
refl 3623
law 3671
subst 3624 3622 3526 3670 3672
spec 2473 3519 2474
subst 3621 3623 3527 3673 3674
refl 3619
law 3676
subst 3620 3618 3527 3675 3677
spec 2482 3519 2483
subst 3617 3619 3528 3678 3679
* 2157 2157
+ 3609 3681
= 3682 1
+ 2157 3681
= 3684 2480
= 3681 1
+ 2157 3510
= 3687 1
+ 2156 3510
+ 51 3689
= 3690 294
= 3689 1
+ 2155 3510
+ 51 3693
= 3694 294
= 3693 1
+ 2154 3510
+ 51 3697
= 3698 294
= 3697 1
+ 2153 3510
+ 51 3701
= 3702 294
= 3701 1
+ 2152 3510
+ 51 3705
= 3706 294
= 3705 1
+ 2151 3510
+ 51 3709
= 3710 294
= 3709 1
+ 2150 3510
+ 51 3713
= 3714 294
spec 2415 3510 2421
refl 3714
law 3717
subst 3715 3713 3512 3716 3718
spec 2428 3510 2429
subst 3712 3714 3513 3719 3720
refl 3710
law 3722
subst 3711 3709 3513 3721 3723
spec 2437 3510 2438
subst 3708 3710 3514 3724 3725
refl 3706
law 3727
subst 3707 3705 3514 3726 3728
spec 2446 3510 2447
subst 3704 3706 3515 3729 3730
refl 3702
law 3732
subst 3703 3701 3515 3731 3733
spec 2455 3510 2456
subst 3700 3702 3516 3734 3735
refl 3698
law 3737
subst 3699 3697 3516 3736 3738
spec 2464 3510 2465
subst 3696 3698 3517 3739 3740
refl 3694
law 3742
subst 3695 3693 3517 3741 3743
spec 2473 3510 2474
subst 3692 3694 3518 3744 3745
refl 3690
law 3747
subst 3691 3689 3518 3746 3748
spec 2482 3510 2483
subst 3688 3690 3519 3749 3750
* 2156 2157
+ 3609 3752
= 3753 1
+ 2157 3752
= 3755 2480
= 3752 1
+ 2157 3501
= 3758 1
+ 2156 3501
+ 51 3760
= 3761 294
= 3760 1
+ 2155 3501
+ 51 3764
= 3765 294
= 3764 1
+ 2154 3501
+ 51 3768
= 3769 294
= 3768 1
+ 2153 3501
+ 51 3772
= 3773 294
= 3772 1
+ 2152 3501
+ 51 3776
= 3777 294
= 3776 1
+ 2151 3501
+ 51 3780
= 3781 294
= 3780 1
+ 2150 3501
+ 51 3784
= 3785 294
spec 2415 3501 2421
refl 3785
law 3788
subst 3786 3784 3503 3787 3789
spec 2428 3501 2429
subst 3783 3785 3504 3790 3791
refl 3781
law 3793
subst 3782 3780 3504 3792 3794
spec 2437 3501 2438
subst 3779 3781 3505 3795 3796
refl 3777
law 3798
subst 3778 3776 3505 3797 3799
spec 2446 3501 2447
subst 3775 3777 3506 3800 3801
refl 3773
law 3803
subst 3774 3772 3506 3802 3804
spec 2455 3501 2456
subst 3771 3773 3507 3805 3806
refl 3769
law 3808
subst 3770 3768 3507 3807 3809
spec 2464 3501 2465
subst 3767 3769 3508 3810 3811
refl 3765
law 3813
subst 3766 3764 3508 3812 3814
spec 2473 3501 2474
subst 3763 3765 3509 3815 3816
refl 3761
law 3818
subst 3762 3760 3509 3817 3819
spec 2482 3501 2483
subst 3759 3761 3510 3820 3821
* 2155 2157
+ 3609 3823
= 3824 1
+ 2157 3823
= 3826 2480
= 3823 1
+ 2157 3492
= 3829 1
+ 2156 3492
+ 51 3831
= 3832 294
= 3831 1
+ 2155 3492
+ 51 3835
= 3836 294
= 3835 1
+ 2154 3492
+ 51 3839
= 3840 294
= 3839 1
+ 2153 3492
+ 51 3843
= 3844 294
= 3843 1
+ 2152 3492
+ 51 3847
= 3848 294
= 3847 1
+ 2151 3492
+ 51 3851
= 3852 294
= 3851 1
+ 2150 3492
+ 51 3855
= 3856 294
spec 2415 3492 2421
refl 3856
law 3859
subst 3857 3855 3494 3858 3860
spec 2428 3492 2429
subst 3854 3856 3495 3861 3862
refl 3852
law 3864
subst 3853 3851 3495 3863 3865
spec 2437 3492 2438
subst 3850 3852 3496 3866 3867
refl 3848
law 3869
subst 3849 3847 3496 3868 3870
spec 2446 3492 2447
subst 3846 3848 3497 3871 3872
refl 3844
law 3874
subst 3845 3843 3497 3873 3875
spec 2455 3492 2456
subst 3842 3844 3498 3876 3877
refl 3840
law 3879
subst 3841 3839 3498 3878 3880
spec 2464 3492 2465
subst 3838 3840 3499 3881 3882
refl 3836
law 3884
subst 3837 3835 3499 3883 3885
spec 2473 3492 2474
subst 3834 3836 3500 3886 3887
refl 3832
law 3889
subst 3833 3831 3500 3888 3890
spec 2482 3492 2483
subst 3830 3832 3501 3891 3892
* 2154 2157
+ 3609 3894
= 3895 1
+ 2157 3894
= 3897 2480
= 3894 1
+ 2157 3483
= 3900 1
+ 2156 3483
+ 51 3902
= 3903 294
= 3902 1
+ 2155 3483
+ 51 3906
= 3907 294
= 3906 1
+ 2154 3483
+ 51 3910
= 3911 294
= 3910 1
+ 2153 3483
+ 51 3914
= 3915 294
= 3914 1
+ 2152 3483
+ 51 3918
= 3919 294
= 3918 1
+ 2151 3483
+ 51 3922
= 3923 294
= 3922 1
+ 2150 3483
+ 51 3926
= 3927 294
spec 2415 3483 2421
refl 3927
law 3930
subst 3928 3926 3485 3929 3931
spec 2428 3483 2429
subst 3925 3927 3486 3932 3933
refl 3923
law 3935
subst 3924 3922 3486 3934 3936
spec 2437 3483 2438
subst 3921 3923 3487 3937 3938
refl 3919
law 3940
subst 3920 3918 3487 3939 3941
spec 2446 3483 2447
subst 3917 3919 3488 3942 3943
refl 3915
law 3945
subst 3916 3914 3488 3944 3946
spec 2455 3483 2456
subst 3913 3915 3489 3947 3948
refl 3911
law 3950
subst 3912 3910 3489 3949 3951
spec 2464 3483 2465
subst 3909 3911 3490 3952 3953
refl 3907
law 3955
subst 3908 3906 3490 3954 3956
spec 2473 3483 2474
subst 3905 3907 3491 3957 3958
refl 3903
law 3960
subst 3904 3902 3491 3959 3961
spec 2482 3483 2483
subst 3901 3903 3492 3962 3963
* 2153 2157
+ 3609 3965
= 3966 1
+ 2157 3965
= 3968 2480
= 3965 1
+ 2157 3474
= 3971 1
+ 2156 3474
+ 51 3973
= 3974 294
= 3973 1
+ 2155 3474
+ 51 3977
= 3978 294
= 3977 1
+ 2154 3474
+ 51 3981
= 3982 294
= 3981 1
+ 2153 3474
+ 51 3985
= 3986 294
= 3985 1
+ 2152 3474
+ 51 3989
= 3990 294
= 3989 1
+ 2151 3474
+ 51 3993
= 3994 294
= 3993 1
+ 2150 3474
+ 51 3997
= 3998 294
spec 2415 3474 2421
refl 3998
law 4001
subst 3999 3997 3476 4000 4002
spec 2428 3474 2429
subst 3996 3998 3477 4003 4004
refl 3994
law 4006
subst 3995 3993 3477 4005 4007
spec 2437 3474 2438
subst 3992 3994 3478 4008 4009
refl 3990
law 4011
subst 3991 3989 3478 4010 4012
spec 2446 3474 2447
subst 3988 3990 3479 4013 4014
refl 3986
law 4016
subst 3987 3985 3479 4015 4017
spec 2455 3474 2456
subst 3984 3986 3480 4018 4019
refl 3982
law 4021
subst 3983 3981 3480 4020 4022
spec 2464 3474 2465
subst 3980 3982 3481 4023 4024
refl 3978
law 4026
subst 3979 3977 3481 4025 4027
spec 2473 3474 2474
subst 3976 3978 3482 4028 4029
refl 3974
law 4031
subst 3975 3973 3482 4030 4032
spec 2482 3474 2483
subst 3972 3974 3483 4033 4034
* 2152 2157
+ 3609 4036
= 4037 1
+ 2157 4036
= 4039 2480
= 4036 1
+ 2157 3465
= 4042 1
+ 2156 3465
+ 51 4044
= 4045 294
= 4044 1
+ 2155 3465
+ 51 4048
= 4049 294
= 4048 1
+ 2154 3465
+ 51 4052
= 4053 294
= 4052 1
+ 2153 3465
+ 51 4056
= 4057 294
= 4056 1
+ 2152 3465
+ 51 4060
= 4061 294
= 4060 1
+ 2151 3465
+ 51 4064
= 4065 294
= 4064 1
+ 2150 3465
+ 51 4068
= 4069 294
spec 2415 3465 2421
refl 4069
law 4072
subst 4070 4068 3467 4071 4073
spec 2428 3465 2429
subst 4067 4069 3468 4074 4075
refl 4065
law 4077
subst 4066 4064 3468 4076 4078
spec 2437 3465 2438
subst 4063 4065 3469 4079 4080
refl 4061
law 4082
subst 4062 4060 3469 4081 4083
spec 2446 3465 2447
subst 4059 4061 3470 4084 4085
refl 4057
law 4087
subst 4058 4056 3470 4086 4088
spec 2455 3465 2456
subst 4055 4057 3471 4089 4090
refl 4053
law 4092
subst 4054 4052 3471 4091 4093
spec 2464 3465 2465
subst 4051 4053 3472 4094 4095
refl 4049
law 4097
subst 4050 4048 3472 4096 4098
spec 2473 3465 2474
subst 4047 4049 3473 4099 4100
refl 4045
law 4102
subst 4046 4044 3473 4101 4103
spec 2482 3465 2483
subst 4043 4045 3474 4104 4105
* 2151 2157
+ 3609 4107
= 4108 1
+ 2157 4107
= 4110 2480
= 4107 1
+ 2157 3456
= 4113 1
+ 2156 3456
+ 51 4115
= 4116 294
= 4115 1
+ 2155 3456
+ 51 4119
= 4120 294
= 4119 1
+ 2154 3456
+ 51 4123
= 4124 294
= 4123 1
+ 2153 3456
+ 51 4127
= 4128 294
= 4127 1
+ 2152 3456
+ 51 4131
= 4132 294
= 4131 1
+ 2151 3456
+ 51 4135
= 4136 294
= 4135 1
+ 2150 3456
+ 51 4139
= 4140 294
spec 2415 3456 2421
refl 4140
law 4143
subst 4141 4139 3458 4142 4144
spec 2428 3456 2429
subst 4138 4140 3459 4145 4146
refl 4136
law 4148
subst 4137 4135 3459 4147 4149
spec 2437 3456 2438
subst 4134 4136 3460 4150 4151
refl 4132
law 4153
subst 4133 4131 3460 4152 4154
spec 2446 3456 2447
subst 4130 4132 3461 4155 4156
refl 4128
law 4158
subst 4129 4127 3461 4157 4159
spec 2455 3456 2456
subst 4126 4128 3462 4160 4161
refl 4124
law 4163
subst 4125 4123 3462 4162 4164
spec 2464 3456 2465
subst 4122 4124 3463 4165 4166
refl 4120
law 4168
subst 4121 4119 3463 4167 4169
spec 2473 3456 2474
subst 4118 4120 3464 4170 4171
refl 4116
law 4173
subst 4117 4115 3464 4172 4174
spec 2482 3456 2483
subst 4114 4116 3465 4175 4176
* 2150 2157
+ 3609 4178
= 4179 1
+ 2157 4178
= 4181 2480
= 4178 1
+ 2157 2157
= 4184 1
+ 2156 2157
+ 51 4186
= 4187 294
= 4186 1
+ 2155 2157
+ 51 4190
= 4191 294
= 4190 1
+ 2154 2157
+ 51 4194
= 4195 294
= 4194 1
+ 2153 2157
+ 51 4198
= 4199 294
= 4198 1
+ 2152 2157
+ 51 4202
= 4203 294
= 4202 1
+ 2151 2157
+ 51 4206
= 4207 294
= 4206 1
+ 2150 2157
+ 51 4210
= 4211 294
spec 2415 2157 2421
refl 4211
law 4214
subst 4212 4210 2694 4213 4215
spec 2428 2157 2429
subst 4209 4211 3450 4216 4217
refl 4207
law 4219
subst 4208 4206 3450 4218 4220
spec 2437 2157 2438
subst 4205 4207 3451 4221 4222
refl 4203
law 4224
subst 4204 4202 3451 4223 4225
spec 2446 2157 2447
subst 4201 4203 3452 4226 4227
refl 4199
law 4229
subst 4200 4198 3452 4228 4230
spec 2455 2157 2456
subst 4197 4199 3453 4231 4232
refl 4195
law 4234
subst 4196 4194 3453 4233 4235
spec 2464 2157 2465
subst 4193 4195 3454 4236 4237
refl 4191
law 4239
subst 4192 4190 3454 4238 4240
spec 2473 2157 2474
subst 4189 4191 3455 4241 4242
refl 4187
law 4244
subst 4188 4186 3455 4243 4245
spec 2482 2157 2483
subst 4185 4187 3456 4246 4247
+ 3609 3609
= 4249 1
+ 2157 3609
= 4251 2480
= 3609 1
* 51 2156
+ 3372 4254
= 4255 1
+ 51 4254
= 4257 294
= 4254 1
* 51 2155
+ 3372 4260
= 4261 1
+ 51 4260
= 4263 294
= 4260 1
* 51 2154
+ 3372 4266
= 4267 1
+ 51 4266
= 4269 294
= 4266 1
* 51 2153
+ 3372 4272
= 4273 1
+ 51 4272
= 4275 294
= 4272 1
* 51 2152
+ 3372 4278
= 4279 1
+ 51 4278
= 4281 294
= 4278 1
* 51 2151
+ 3372 4284
= 4285 1
+ 51 4284
= 4287 294
= 4284 1
* 51 2150
+ 3372 4290
= 4291 1
+ 51 4290
= 4293 294
= 4290 1
+ 3372 3372
= 4296 1
+ 51 3372
= 4298 294
refl 4298
law 4300
subst 4299 3372 51 3373 4301
+ 1 3372
= 4296 4303
refl 4296
law 4305
subst 4304 3372 51 3373 4306
subst 4297 4298 2150 4302 4307
* 51 294
+ 3372 55
= 4309 4310
* 51 8
+ 223 55
= 4312 4313
all 4314
spec 74 51 1653
spec 4315 51 4316
spec 4311 51 4317
subst 4295 4296 2150 4308 4318
refl 4293
law 4320
subst 4294 4290 2150 4319 4321
+ 1 4290
= 4291 4323
refl 4291
law 4325
subst 4324 3372 51 3373 4326
subst 4292 4293 2151 4322 4327
spec 4311 2150 4317
subst 4289 4291 2151 4328 4329
refl 4287
law 4331
subst 4288 4284 2151 4330 4332
+ 1 4284
= 4285 4334
refl 4285
law 4336
subst 4335 3372 51 3373 4337
subst 4286 4287 2152 4333 4338
spec 4311 2151 4317
subst 4283 4285 2152 4339 4340
refl 4281
law 4342
subst 4282 4278 2152 4341 4343
+ 1 4278
= 4279 4345
refl 4279
law 4347
subst 4346 3372 51 3373 4348
subst 4280 4281 2153 4344 4349
spec 4311 2152 4317
subst 4277 4279 2153 4350 4351
refl 4275
law 4353
subst 4276 4272 2153 4352 4354
+ 1 4272
= 4273 4356
refl 4273
law 4358
subst 4357 3372 51 3373 4359
subst 4274 4275 2154 4355 4360
spec 4311 2153 4317
subst 4271 4273 2154 4361 4362
refl 4269
law 4364
subst 4270 4266 2154 4363 4365
+ 1 4266
= 4267 4367
refl 4267
law 4369
subst 4368 3372 51 3373 4370
subst 4268 4269 2155 4366 4371
spec 4311 2154 4317
subst 4265 4267 2155 4372 4373
refl 4263
law 4375
subst 4264 4260 2155 4374 4376
+ 1 4260
= 4261 4378
refl 4261
law 4380
subst 4379 3372 51 3373 4381
subst 4262 4263 2156 4377 4382
spec 4311 2155 4317
subst 4259 4261 2156 4383 4384
refl 4257
law 4386
subst 4258 4254 2156 4385 4387
+ 1 4254
= 4255 4389
refl 4255
law 4391
subst 4390 3372 51 3373 4392
subst 4256 4257 2157 4388 4393
spec 4311 2156 4317
subst 4253 4255 2157 4394 4395
refl 4251
law 4397
subst 4252 3609 2157 4396 4398
+ 1 3609
= 4249 4400
refl 4249
law 4402
subst 4401 3609 2157 4396 4403
subst 4250 4251 4184 4399 4404
spec 2252 2157 2259
subst 4183 4249 4184 4405 4406
subst 4183 4184 3456 4248 4407
refl 4181
law 4409
subst 4182 4178 3456 4408 4410
+ 1 4178
= 4179 4412
refl 4179
law 4414
subst 4413 3609 2157 4396 4415
subst 4180 4181 4113 4411 4416
spec 2273 2157 2274
subst 4112 4179 4113 4417 4418
subst 4112 4113 3465 4177 4419
refl 4110
law 4421
subst 4111 4107 3465 4420 4422
+ 1 4107
= 4108 4424
refl 4108
law 4426
subst 4425 3609 2157 4396 4427
subst 4109 4110 4042 4423 4428
spec 2288 2157 2289
subst 4041 4108 4042 4429 4430
subst 4041 4042 3474 4106 4431
refl 4039
law 4433
subst 4040 4036 3474 4432 4434
+ 1 4036
= 4037 4436
refl 4037
law 4438
subst 4437 3609 2157 4396 4439
subst 4038 4039 3971 4435 4440
spec 2303 2157 2304
subst 3970 4037 3971 4441 4442
subst 3970 3971 3483 4035 4443
refl 3968
law 4445
subst 3969 3965 3483 4444 4446
+ 1 3965
= 3966 4448
refl 3966
law 4450
subst 4449 3609 2157 4396 4451
subst 3967 3968 3900 4447 4452
spec 2318 2157 2319
subst 3899 3966 3900 4453 4454
subst 3899 3900 3492 3964 4455
refl 3897
law 4457
subst 3898 3894 3492 4456 4458
+ 1 3894
= 3895 4460
refl 3895
law 4462
subst 4461 3609 2157 4396 4463
subst 3896 3897 3829 4459 4464
spec 2333 2157 2334
subst 3828 3895 3829 4465 4466
subst 3828 3829 3501 3893 4467
refl 3826
law 4469
subst 3827 3823 3501 4468 4470
+ 1 3823
= 3824 4472
refl 3824
law 4474
subst 4473 3609 2157 4396 4475
subst 3825 3826 3758 4471 4476
spec 2348 2157 2349
subst 3757 3824 3758 4477 4478
subst 3757 3758 3510 3822 4479
refl 3755
law 4481
subst 3756 3752 3510 4480 4482
+ 1 3752
= 3753 4484
refl 3753
law 4486
subst 4485 3609 2157 4396 4487
subst 3754 3755 3687 4483 4488
spec 2363 2157 2364
subst 3686 3753 3687 4489 4490
subst 3686 3687 3519 3751 4491
refl 3684
law 4493
subst 3685 3681 3519 4492 4494
+ 1 3681
= 3682 4496
refl 3682
law 4498
subst 4497 3609 2157 4396 4499
subst 3683 3684 3616 4495 4500
spec 2378 2157 2379
subst 3615 3682 3616 4501 4502
subst 3615 3616 3528 3680 4503
refl 3613
law 4505
subst 3614 3610 3528 4504 4506
+ 1 3610
= 3611 4508
refl 3611
law 4510
subst 4509 3609 2157 4396 4511
subst 3612 3613 3544 4507 4512
spec 2715 2157 2716
subst 3543 3611 3544 4513 4514
subst 3543 3544 3537 3608 4515
* 2694 1496
= 4517 2713
refl 4517
law 4519
subst 4518 1496 2157 2680 4520
* 1 1496
= 3445 4522
refl 3445
law 4524
subst 4523 1529 2694 2755 4525
subst 3541 4517 3542 4521 4526
subst 3541 3542 3537 4516 4527
refl 3446
law 4529
subst 3540 3445 3537 4528 4530
subst 3539 3446 3538 4531 4530
+ 3538 0
add0 3538
law 4534
+ 3538 3138
+ 3538 1
= 4536 4537
= 3138 1
* 2694 0
mul0 2694
law 4541
* 1 0
= 3138 4543
refl 3138
law 4545
subst 4544 1529 2694 2755 4546
subst 4539 4540 0 4542 4547
refl 4536
law 4549
subst 4538 3138 0 4548 4550
+ 1 3138
= 3439 4552
= 1498 1
* 2158 2158
= 4555 1
+ 2158 3528
= 4557 1
+ 51 3544
= 4559 294
refl 4559
law 4561
subst 4560 3544 3537 3608 4562
spec 2730 3528 2731
subst 4558 4559 3538 4563 4564
* 51 2158
* 2157 2158
+ 4566 4567
= 4568 1
+ 2158 4567
= 4570 2728
= 4567 1
+ 2158 3518
= 4573 1
+ 2157 3518
+ 51 4575
= 4576 294
= 4575 1
+ 2156 3518
+ 51 4579
= 4580 294
= 4579 1
+ 2155 3518
+ 51 4583
= 4584 294
= 4583 1
+ 2154 3518
+ 51 4587
= 4588 294
= 4587 1
+ 2153 3518
+ 51 4591
= 4592 294
= 4591 1
+ 2152 3518
+ 51 4595
= 4596 294
= 4595 1
+ 2151 3518
+ 51 4599
= 4600 294
= 4599 1
+ 2150 3518
+ 51 4603
= 4604 294
spec 2415 3518 2421
refl 4604
law 4607
subst 4605 4603 3520 4606 4608
spec 2428 3518 2429
subst 4602 4604 3521 4609 4610
refl 4600
law 4612
subst 4601 4599 3521 4611 4613
spec 2437 3518 2438
subst 4598 4600 3522 4614 4615
refl 4596
law 4617
subst 4597 4595 3522 4616 4618
spec 2446 3518 2447
subst 4594 4596 3523 4619 4620
refl 4592
law 4622
subst 4593 4591 3523 4621 4623
spec 2455 3518 2456
subst 4590 4592 3524 4624 4625
refl 4588
law 4627
subst 4589 4587 3524 4626 4628
spec 2464 3518 2465
subst 4586 4588 3525 4629 4630
refl 4584
law 4632
subst 4585 4583 3525 4631 4633
spec 2473 3518 2474
subst 4582 4584 3526 4634 4635
refl 4580
law 4637
subst 4581 4579 3526 4636 4638
spec 2482 3518 2483
subst 4578 4580 3527 4639 4640
refl 4576
law 4642
subst 4577 4575 3527 4641 4643
spec 2730 3518 2731
subst 4574 4576 3528 4644 4645
* 2156 2158
+ 4566 4647
= 4648 1
+ 2158 4647
= 4650 2728
= 4647 1
+ 2158 3508
= 4653 1
+ 2157 3508
+ 51 4655
= 4656 294
= 4655 1
+ 2156 3508
+ 51 4659
= 4660 294
= 4659 1
+ 2155 3508
+ 51 4663
= 4664 294
= 4663 1
+ 2154 3508
+ 51 4667
= 4668 294
= 4667 1
+ 2153 3508
+ 51 4671
= 4672 294
= 4671 1
+ 2152 3508
+ 51 4675
= 4676 294
= 4675 1
+ 2151 3508
+ 51 4679
= 4680 294
= 4679 1
+ 2150 3508
+ 51 4683
= 4684 294
spec 2415 3508 2421
refl 4684
law 4687
subst 4685 4683 3510 4686 4688
spec 2428 3508 2429
subst 4682 4684 3511 4689 4690
refl 4680
law 4692
subst 4681 4679 3511 4691 4693
spec 2437 3508 2438
subst 4678 4680 3512 4694 4695
refl 4676
law 4697
subst 4677 4675 3512 4696 4698
spec 2446 3508 2447
subst 4674 4676 3513 4699 4700
refl 4672
law 4702
subst 4673 4671 3513 4701 4703
spec 2455 3508 2456
subst 4670 4672 3514 4704 4705
refl 4668
law 4707
subst 4669 4667 3514 4706 4708
spec 2464 3508 2465
subst 4666 4668 3515 4709 4710
refl 4664
law 4712
subst 4665 4663 3515 4711 4713
spec 2473 3508 2474
subst 4662 4664 3516 4714 4715
refl 4660
law 4717
subst 4661 4659 3516 4716 4718
spec 2482 3508 2483
subst 4658 4660 3517 4719 4720
refl 4656
law 4722
subst 4657 4655 3517 4721 4723
spec 2730 3508 2731
subst 4654 4656 3518 4724 4725
* 2155 2158
+ 4566 4727
= 4728 1
+ 2158 4727
= 4730 2728
= 4727 1
+ 2158 3498
= 4733 1
+ 2157 3498
+ 51 4735
= 4736 294
= 4735 1
+ 2156 3498
+ 51 4739
= 4740 294
= 4739 1
+ 2155 3498
+ 51 4743
= 4744 294
= 4743 1
+ 2154 3498
+ 51 4747
= 4748 294
= 4747 1
+ 2153 3498
+ 51 4751
= 4752 294
= 4751 1
+ 2152 3498
+ 51 4755
= 4756 294
= 4755 1
+ 2151 3498
+ 51 4759
= 4760 294
= 4759 1
+ 2150 3498
+ 51 4763
= 4764 294
spec 2415 3498 2421
refl 4764
law 4767
subst 4765 4763 3500 4766 4768
spec 2428 3498 2429
subst 4762 4764 3501 4769 4770
refl 4760
law 4772
subst 4761 4759 3501 4771 4773
spec 2437 3498 2438
subst 4758 4760 3502 4774 4775
refl 4756
law 4777
subst 4757 4755 3502 4776 4778
spec 2446 3498 2447
subst 4754 4756 3503 4779 4780
refl 4752
law 4782
subst 4753 4751 3503 4781 4783
spec 2455 3498 2456
subst 4750 4752 3504 4784 4785
refl 4748
law 4787
subst 4749 4747 3504 4786 4788
spec 2464 3498 2465
subst 4746 4748 3505 4789 4790
refl 4744
law 4792
subst 4745 4743 3505 4791 4793
spec 2473 3498 2474
subst 4742 4744 3506 4794 4795
refl 4740
law 4797
subst 4741 4739 3506 4796 4798
spec 2482 3498 2483
subst 4738 4740 3507 4799 4800
refl 4736
law 4802
subst 4737 4735 3507 4801 4803
spec 2730 3498 2731
subst 4734 4736 3508 4804 4805
* 2154 2158
+ 4566 4807
= 4808 1
+ 2158 4807
= 4810 2728
= 4807 1
+ 2158 3488
= 4813 1
+ 2157 3488
+ 51 4815
= 4816 294
= 4815 1
+ 2156 3488
+ 51 4819
= 4820 294
= 4819 1
+ 2155 3488
+ 51 4823
= 4824 294
= 4823 1
+ 2154 3488
+ 51 4827
= 4828 294
= 4827 1
+ 2153 3488
+ 51 4831
= 4832 294
= 4831 1
+ 2152 3488
+ 51 4835
= 4836 294
= 4835 1
+ 2151 3488
+ 51 4839
= 4840 294
= 4839 1
+ 2150 3488
+ 51 4843
= 4844 294
spec 2415 3488 2421
refl 4844
law 4847
subst 4845 4843 3490 4846 4848
spec 2428 3488 2429
subst 4842 4844 3491 4849 4850
refl 4840
law 4852
subst 4841 4839 3491 4851 4853
spec 2437 3488 2438
subst 4838 4840 3492 4854 4855
refl 4836
law 4857
subst 4837 4835 3492 4856 4858
spec 2446 3488 2447
subst 4834 4836 3493 4859 4860
refl 4832
law 4862
subst 4833 4831 3493 4861 4863
spec 2455 3488 2456
subst 4830 4832 3494 4864 4865
refl 4828
law 4867
subst 4829 4827 3494 4866 4868
spec 2464 3488 2465
subst 4826 4828 3495 4869 4870
refl 4824
law 4872
subst 4825 4823 3495 4871 4873
spec 2473 3488 2474
subst 4822 4824 3496 4874 4875
refl 4820
law 4877
subst 4821 4819 3496 4876 4878
spec 2482 3488 2483
subst 4818 4820 3497 4879 4880
refl 4816
law 4882
subst 4817 4815 3497 4881 4883
spec 2730 3488 2731
subst 4814 4816 3498 4884 4885
* 2153 2158
+ 4566 4887
= 4888 1
+ 2158 4887
= 4890 2728
= 4887 1
+ 2158 3478
= 4893 1
+ 2157 3478
+ 51 4895
= 4896 294
= 4895 1
+ 2156 3478
+ 51 4899
= 4900 294
= 4899 1
+ 2155 3478
+ 51 4903
= 4904 294
= 4903 1
+ 2154 3478
+ 51 4907
= 4908 294
= 4907 1
+ 2153 3478
+ 51 4911
= 4912 294
= 4911 1
+ 2152 3478
+ 51 4915
= 4916 294
= 4915 1
+ 2151 3478
+ 51 4919
= 4920 294
= 4919 1
+ 2150 3478
+ 51 4923
= 4924 294
spec 2415 3478 2421
refl 4924
law 4927
subst 4925 4923 3480 4926 4928
spec 2428 3478 2429
subst 4922 4924 3481 4929 4930
refl 4920
law 4932
subst 4921 4919 3481 4931 4933
spec 2437 3478 2438
subst 4918 4920 3482 4934 4935
refl 4916
law 4937
subst 4917 4915 3482 4936 4938
spec 2446 3478 2447
subst 4914 4916 3483 4939 4940
refl 4912
law 4942
subst 4913 4911 3483 4941 4943
spec 2455 3478 2456
subst 4910 4912 3484 4944 4945
refl 4908
law 4947
subst 4909 4907 3484 4946 4948
spec 2464 3478 2465
subst 4906 4908 3485 4949 4950
refl 4904
law 4952
subst 4905 4903 3485 4951 4953
spec 2473 3478 2474
subst 4902 4904 3486 4954 4955
refl 4900
law 4957
subst 4901 4899 3486 4956 4958
spec 2482 3478 2483
subst 4898 4900 3487 4959 4960
refl 4896
law 4962
subst 4897 4895 3487 4961 4963
spec 2730 3478 2731
subst 4894 4896 3488 4964 4965
* 2152 2158
+ 4566 4967
= 4968 1
+ 2158 4967
= 4970 2728
= 4967 1
+ 2158 3468
= 4973 1
+ 2157 3468
+ 51 4975
= 4976 294
= 4975 1
+ 2156 3468
+ 51 4979
= 4980 294
= 4979 1
+ 2155 3468
+ 51 4983
= 4984 294
= 4983 1
+ 2154 3468
+ 51 4987
= 4988 294
= 4987 1
+ 2153 3468
+ 51 4991
= 4992 294
= 4991 1
+ 2152 3468
+ 51 4995
= 4996 294
= 4995 1
+ 2151 3468
+ 51 4999
= 5000 294
= 4999 1
+ 2150 3468
+ 51 5003
= 5004 294
spec 2415 3468 2421
refl 5004
law 5007
subst 5005 5003 3470 5006 5008
spec 2428 3468 2429
subst 5002 5004 3471 5009 5010
refl 5000
law 5012
subst 5001 4999 3471 5011 5013
spec 2437 3468 2438
subst 4998 5000 3472 5014 5015
refl 4996
law 5017
subst 4997 4995 3472 5016 5018
spec 2446 3468 2447
subst 4994 4996 3473 5019 5020
refl 4992
law 5022
subst 4993 4991 3473 5021 5023
spec 2455 3468 2456
subst 4990 4992 3474 5024 5025
refl 4988
law 5027
subst 4989 4987 3474 5026 5028
spec 2464 3468 2465
subst 4986 4988 3475 5029 5030
refl 4984
law 5032
subst 4985 4983 3475 5031 5033
spec 2473 3468 2474
subst 4982 4984 3476 5034 5035
refl 4980
law 5037
subst 4981 4979 3476 5036 5038
spec 2482 3468 2483
subst 4978 4980 3477 5039 5040
refl 4976
law 5042
subst 4977 4975 3477 5041 5043
spec 2730 3468 2731
subst 4974 4976 3478 5044 5045
* 2151 2158
+ 4566 5047
= 5048 1
+ 2158 5047
= 5050 2728
= 5047 1
+ 2158 3458
= 5053 1
+ 2157 3458
+ 51 5055
= 5056 294
= 5055 1
+ 2156 3458
+ 51 5059
= 5060 294
= 5059 1
+ 2155 3458
+ 51 5063
= 5064 294
= 5063 1
+ 2154 3458
+ 51 5067
= 5068 294
= 5067 1
+ 2153 3458
+ 51 5071
= 5072 294
= 5071 1
+ 2152 3458
+ 51 5075
= 5076 294
= 5075 1
+ 2151 3458
+ 51 5079
= 5080 294
= 5079 1
+ 2150 3458
+ 51 5083
= 5084 294
spec 2415 3458 2421
refl 5084
law 5087
subst 5085 5083 3460 5086 5088
spec 2428 3458 2429
subst 5082 5084 3461 5089 5090
refl 5080
law 5092
subst 5081 5079 3461 5091 5093
spec 2437 3458 2438
subst 5078 5080 3462 5094 5095
refl 5076
law 5097
subst 5077 5075 3462 5096 5098
spec 2446 3458 2447
subst 5074 5076 3463 5099 5100
refl 5072
law 5102
subst 5073 5071 3463 5101 5103
spec 2455 3458 2456
subst 5070 5072 3464 5104 5105
refl 5068
law 5107
subst 5069 5067 3464 5106 5108
spec 2464 3458 2465
subst 5066 5068 3465 5109 5110
refl 5064
law 5112
subst 5065 5063 3465 5111 5113
spec 2473 3458 2474
subst 5062 5064 3466 5114 5115
refl 5060
law 5117
subst 5061 5059 3466 5116 5118
spec 2482 3458 2483
subst 5058 5060 3467 5119 5120
refl 5056
law 5122
subst 5057 5055 3467 5121 5123
spec 2730 3458 2731
subst 5054 5056 3468 5124 5125
* 2150 2158
+ 4566 5127
= 5128 1
+ 2158 5127
= 5130 2728
= 5127 1
+ 2158 2158
= 5133 1
+ 2157 2158
+ 51 5135
= 5136 294
= 5135 1
+ 2156 2158
+ 51 5139
= 5140 294
= 5139 1
+ 2155 2158
+ 51 5143
= 5144 294
= 5143 1
+ 2154 2158
+ 51 5147
= 5148 294
= 5147 1
+ 2153 2158
+ 51 5151
= 5152 294
= 5151 1
+ 2152 2158
+ 51 5155
= 5156 294
= 5155 1
+ 2151 2158
+ 51 5159
= 5160 294
= 5159 1
+ 2150 2158
+ 51 5163
= 5164 294
spec 2415 2158 2421
refl 5164
law 5167
subst 5165 5163 3450 5166 5168
spec 2428 2158 2429
subst 5162 5164 3451 5169 5170
refl 5160
law 5172
subst 5161 5159 3451 5171 5173
spec 2437 2158 2438
subst 5158 5160 3452 5174 5175
refl 5156
law 5177
subst 5157 5155 3452 5176 5178
spec 2446 2158 2447
subst 5154 5156 3453 5179 5180
refl 5152
law 5182
subst 5153 5151 3453 5181 5183
spec 2455 2158 2456
subst 5150 5152 3454 5184 5185
refl 5148
law 5187
subst 5149 5147 3454 5186 5188
spec 2464 2158 2465
subst 5146 5148 3455 5189 5190
refl 5144
law 5192
subst 5145 5143 3455 5191 5193
spec 2473 2158 2474
subst 5142 5144 3456 5194 5195
refl 5140
law 5197
subst 5141 5139 3456 5196 5198
spec 2482 2158 2483
subst 5138 5140 3457 5199 5200
refl 5136
law 5202
subst 5137 5135 3457 5201 5203
spec 2730 2158 2731
subst 5134 5136 3458 5204 5205
+ 4566 4566
= 5207 1
+ 2158 4566
= 5209 2728
= 4566 1
+ 3372 3609
= 5212 1
+ 51 3609
= 5214 294
refl 5214
law 5216
subst 5215 3609 2157 4396 5217
= 5212 4400
refl 5212
law 5220
subst 5219 3372 51 3373 5221
subst 5213 5214 2158 5218 5222
spec 4311 2157 4317
subst 5211 5212 2158 5223 5224
refl 5209
law 5226
subst 5210 4566 2158 5225 5227
+ 1 4566
= 5207 5229
refl 5207
law 5231
subst 5230 4566 2158 5225 5232
subst 5208 5209 5133 5228 5233
spec 2252 2158 2259
subst 5132 5207 5133 5234 5235
subst 5132 5133 3458 5206 5236
refl 5130
law 5238
subst 5131 5127 3458 5237 5239
+ 1 5127
= 5128 5241
refl 5128
law 5243
subst 5242 4566 2158 5225 5244
subst 5129 5130 5053 5240 5245
spec 2273 2158 2274
subst 5052 5128 5053 5246 5247
subst 5052 5053 3468 5126 5248
refl 5050
law 5250
subst 5051 5047 3468 5249 5251
+ 1 5047
= 5048 5253
refl 5048
law 5255
subst 5254 4566 2158 5225 5256
subst 5049 5050 4973 5252 5257
spec 2288 2158 2289
subst 4972 5048 4973 5258 5259
subst 4972 4973 3478 5046 5260
refl 4970
law 5262
subst 4971 4967 3478 5261 5263
+ 1 4967
= 4968 5265
refl 4968
law 5267
subst 5266 4566 2158 5225 5268
subst 4969 4970 4893 5264 5269
spec 2303 2158 2304
subst 4892 4968 4893 5270 5271
subst 4892 4893 3488 4966 5272
refl 4890
law 5274
subst 4891 4887 3488 5273 5275
+ 1 4887
= 4888 5277
refl 4888
law 5279
subst 5278 4566 2158 5225 5280
subst 4889 4890 4813 5276 5281
spec 2318 2158 2319
subst 4812 4888 4813 5282 5283
subst 4812 4813 3498 4886 5284
refl 4810
law 5286
subst 4811 4807 3498 5285 5287
+ 1 4807
= 4808 5289
refl 4808
law 5291
subst 5290 4566 2158 5225 5292
subst 4809 4810 4733 5288 5293
spec 2333 2158 2334
subst 4732 4808 4733 5294 5295
subst 4732 4733 3508 4806 5296
refl 4730
law 5298
subst 4731 4727 3508 5297 5299
+ 1 4727
= 4728 5301
refl 4728
law 5303
subst 5302 4566 2158 5225 5304
subst 4729 4730 4653 5300 5305
spec 2348 2158 2349
subst 4652 4728 4653 5306 5307
subst 4652 4653 3518 4726 5308
refl 4650
law 5310
subst 4651 4647 3518 5309 5311
+ 1 4647
= 4648 5313
refl 4648
law 5315
subst 5314 4566 2158 5225 5316
subst 4649 4650 4573 5312 5317
spec 2363 2158 2364
subst 4572 4648 4573 5318 5319
subst 4572 4573 3528 4646 5320
refl 4570
law 5322
subst 4571 4567 3528 5321 5323
+ 1 4567
= 4568 5325
refl 4568
law 5327
subst 5326 4566 2158 5225 5328
subst 4569 4570 4557 5324 5329
spec 2378 2158 2379
subst 4556 4568 4557 5330 5331
subst 4556 4557 3538 4565 5332
* 2158 1497
= 5334 2376
refl 5334
law 5336
subst 5335 1497 2158 2685 5337
* 1 1497
= 1498 5339
refl 1498
law 5341
subst 5340 1497 2158 2685 5342
subst 4554 5334 4555 5338 5343
subst 4554 4555 3538 5333 5344
refl 3439
law 5346
subst 4553 1498 3538 5345 5347
subst 3449 4536 4533 4551 5348
subst 3449 4533 3538 4535 5349
subst 3449 3538 3446 4532 5350
mp 3447 3448 5351
intro 5352
mp 3443 3444 5353
intro 5354
mp 3381 3438 5355
subst 3371 3372 51 3373 5356
subst 1540 3163 5 3362 5357
mp 2050 1653 5358
intro 5359
gen 5360
mp 2789 2794 5361
intro 5362
dne 5363
intro 5364
gen 5365
intro 5366
gen 5367
mp 3112 3162 5368
mp 1543 3094 5369
intro 5370
+ 3405 1019
= 5372 1476
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
+ 3405 1021
= 1475 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
* 581 5
+ 1321 5388
* 257 132
* 581 1
+ 5390 5391
= 5389 5392
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
+ 5390 5388
+ 17 5391
= 5400 5401
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
= 5389 5401
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5408 5415
imp 5399 5416
* 581 257
* 752 5
+ 5418 5419
* 752 1
+ 117 5421
= 5420 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
+ 117 5419
+ 17 5421
= 5430 5431
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
= 5420 5431
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5438 5445
imp 5429 5446
all 5447
* 785 5
+ 132 5449
* 785 1
+ 117 5451
= 5450 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
+ 117 5449
+ 17 5451
= 5460 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
= 5450 5461
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5468 5475
imp 5459 5476
all 5477
all 5478
spec 970 132 1653
spec 5479 153 5480
spec 5448 69 5481
spec 5417 70 5482
+ 574 5388
+ 257 5391
= 5484 5485
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
* 574 17
+ 5493 5388
* 257 17
+ 5495 5391
= 5494 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5492 5503
+ 581 5419
= 5505 5422
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
* 581 17
+ 5513 5419
+ 411 5421
= 5514 5515
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5512 5522
all 5523
+ 151 5449
+ 411 5451
= 5525 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5459 5533
all 5534
all 5535
spec 1071 132 1653
spec 5536 117 5537
spec 5524 17 5538
spec 5504 5 5539
mp 1029 5540 1653
mp 5387 5483 5541
+ 132 5388
+ 117 5391
= 5543 5544
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
+ 988 5388
+ 990 5391
= 5552 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5551 5560
+ 257 5419
= 5562 5422
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
+ 1879 5419
+ 990 5421
= 5570 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5569 5578
all 5579
+ 988 5449
+ 990 5451
= 5581 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5459 5589
all 5590
all 5591
spec 1002 132 1653
spec 5592 5 5593
spec 5580 1 5594
spec 5561 17 5595
mp 1038 5596 1653
mp 5379 5542 5597
intro 5598
intro 5599
gen 5600
gen 5601
gen 5602
gen 5603
gen 5604
mp 1490 5371 5605
intro 5606
s 1738
+ 5608 1
= 5609 1441
imp 5610 89
all 5611
imp 5612 89
+ 1446 1738
= 17 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5613 5619
imp 5620 89
imp 5621 89
imp 1438 5622
imp 5623 89
imp 5624 89
imp 237 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 3220 1251
all 5634
all 5635
= 624 3226
imp 5637 89
all 5638
imp 5639 89
+ 3231 132
= 17 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5640 5646
imp 5647 89
imp 5648 89
imp 5636 5649
imp 5650 89
imp 5651 89
imp 237 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5636 3240
imp 5661 89
imp 5662 89
imp 237 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 109
imp 5660 5672
v n10
* 5 5674
s 5675
+ 5676 1
= 5677 263
imp 5678 89
all 5679
imp 5680 89
+ 268 5675
= 132 5682
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 5681 5687
imp 5688 89
imp 256 5689
imp 3293 5690
all 5691
all 5692
= 624 3299
imp 5694 89
all 5695
imp 5696 89
+ 3304 132
= 17 5698
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 5697 5703
imp 5704 89
imp 5705 89
imp 5693 5706
imp 5707 89
imp 5708 89
imp 237 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5693 3313
imp 5718 89
imp 5719 89
imp 237 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 109
imp 5717 5729
all 5730
v n11
* 5 5732
s 5733
+ 5734 1
= 5735 263
imp 5736 89
all 5737
imp 5738 89
+ 268 5733
= 132 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 5739 5745
imp 5746 89
imp 256 5747
imp 1147 5748
all 5749
all 5750
imp 5751 1218
imp 5752 89
imp 5753 89
imp 237 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5751 1182
imp 5763 89
imp 5764 89
imp 237 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 109
imp 5762 5774
all 5775
all 5776
spec 1234 117 1653
spec 5777 173 5778
spec 5731 1 5779
spec 5673 1467 5780
mp 1466 5781 1653
imp 2945 1251
all 5783
all 5784
imp 5785 2964
imp 5786 89
imp 5787 89
imp 237 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
* 117 581
s 5797
+ 5798 1
= 5799 3226
imp 5800 89
all 5801
imp 5802 89
+ 3231 5797
= 17 5804
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 5803 5809
imp 5810 89
imp 5811 89
imp 5636 5812
imp 5813 89
imp 5814 89
imp 237 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5796 5823
imp 745 5690
all 5825
all 5826
imp 5827 839
imp 5828 89
imp 5829 89
imp 237 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 855 5690
all 5839
all 5840
* 117 752
s 5842
+ 5843 1
= 5844 864
imp 5845 89
all 5846
imp 5847 89
+ 869 5842
= 17 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 5848 5854
imp 5855 89
imp 5856 89
imp 5841 5857
imp 5858 89
imp 5859 89
imp 237 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5838 5868
all 5869
spec 892 117 1653
spec 5870 17 5871
spec 5824 5 5872
mp 1229 5873 1653
mp 5633 5782 5874
intro 5875
intro 5876
gen 5877
gen 5878
gen 5879
gen 5880
mp 1474 5607 5881
intro 5882
imp 1360 1088
all 5884
all 5885
imp 5886 1379
imp 5887 89
imp 5888 89
imp 237 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 1395 1088
all 5898
all 5899
* 117 132
s 5901
+ 5902 1
= 5903 1404
imp 5904 89
all 5905
imp 5906 89
+ 1409 5901
= 17 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5907 5913
imp 5914 89
imp 5915 89
imp 5900 5916
imp 5917 89
imp 5918 89
imp 237 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5897 5927
spec 892 1 1653
spec 891 51 5929
spec 5928 1 5930
spec 1390 1 1653
mp 1390 5931 5932
gen 5933
mp 1430 5883 5934
intro 5935
spec 56 1 1653
= 5903 1365
imp 5938 89
all 5939
imp 5940 89
+ 1370 5901
= 17 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 5941 5947
imp 5948 89
imp 5949 89
imp 5886 5950
imp 5951 89
imp 5952 89
imp 237 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 1115 5961
spec 891 0 5929
spec 5962 51 5963
spec 292 1 1653
mp 292 5964 5965
subst 5897 55 1 5937 5966
gen 5967
mp 1391 5936 5968
intro 5969
* 752 851
= 174 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 1251
all 5976
all 5977
* 574 623
s 5979
* 5980 5
s 5981
= 727 5982
imp 5983 89
all 5984
imp 5985 89
* 1 5982
+ 5987 117
= 17 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
imp 5986 5993
imp 5994 89
imp 5995 89
imp 5978 5996
imp 5997 89
imp 5998 89
imp 237 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 1143 6007
all 6008
imp 1351 6009
all 6010
* 581 0
= 174 6012
imp 6013 89
all 6014
imp 6015 89
imp 6016 1163
all 6017
all 6018
* 257 0
s 6020
* 6021 5
s 6022
= 727 6023
imp 6024 89
all 6025
imp 6026 89
* 1 6023
+ 6028 117
= 17 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6027 6034
imp 6035 89
imp 6036 89
imp 6019 6037
imp 6038 89
imp 6039 89
imp 237 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 1115 6048
all 6049
ind 1351
* 752 0
= 174 6052
imp 6053 89
all 6054
imp 6055 89
imp 6056 1251
all 6057
all 6058
* 574 0
s 6060
* 6061 5
s 6062
= 727 6063
imp 6064 89
all 6065
imp 6066 89
* 1 6063
+ 6068 117
= 17 6069
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
imp 6067 6074
imp 6075 89
imp 6076 89
imp 6059 6077
imp 6078 89
imp 6079 89
imp 237 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 241 835
all 6089
all 6090
imp 6091 1104
imp 6092 89
imp 6093 89
imp 237 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 1116
spec 1118 5 1653
spec 6103 1 6104
mp 1115 6105 1653
subst 3130 1 51 6106 3136
imp 573 1251
all 6108
all 6109
* 361 5
s 6111
= 222 6112
imp 6113 89
all 6114
imp 6115 89
* 1 6112
+ 6117 51
= 17 6118
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 6116 6123
imp 6124 89
imp 6125 89
imp 6110 6126
imp 6127 89
imp 6128 89
imp 237 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
* 17 0
* 117 0
= 1 6139
mul0 17
law 6141
refl 6138
law 6143
subst 6140 6138 0 6142 6144
spec 292 117 1653
subst 6137 0 6138 6145 6146
subst 6088 51 1 6107 6147
intro 6148
gen 6149
mp 6050 6051 6150
* 1 132
= 5 6152
imp 6153 89
imp 5796 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 1466 6159
imp 855 1251
all 6161
all 6162
imp 6163 1132
imp 6164 89
imp 6165 89
imp 237 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 1147 5690
all 6175
all 6176
imp 6177 1182
imp 6178 89
imp 6179 89
imp 237 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
* 1 257
= 5 6189
imp 6190 89
imp 6188 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6174 6196
all 6197
spec 1204 17 1653
spec 6198 5 6199
spec 6160 1 6200
mp 1143 6201 1653
* 785 1431
= 174 6203
imp 6204 89
all 6205
imp 6206 89
imp 6207 5690
all 6208
all 6209
* 581 625
s 6211
* 6212 5
s 6213
= 624 6214
imp 6215 89
all 6216
imp 6217 89
* 1 6214
+ 6219 132
= 17 6220
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 6218 6225
imp 6226 89
imp 6227 89
imp 6210 6228
imp 6229 89
imp 6230 89
imp 237 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
* 5674 3216
= 174 6240
imp 6241 89
all 6242
imp 6243 89
imp 6244 5748
all 6245
all 6246
s 5971
* 6248 5
s 6249
= 727 6250
imp 6251 89
all 6252
imp 6253 89
* 1 6250
+ 6255 117
= 17 6256
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 6254 6261
imp 6262 89
imp 6263 89
imp 6247 6264
imp 6265 89
imp 6266 89
imp 237 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
subst 3164 5 1194 1653 3361
imp 573 5748
all 6277
all 6278
* 132 581
s 6280
+ 6281 1
= 6282 6112
imp 6283 89
all 6284
imp 6285 89
+ 6117 6280
= 17 6287
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 6286 6292
imp 6293 89
imp 6294 89
imp 6279 6295
imp 6296 89
imp 6297 89
imp 237 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
+ 151 132
* 132 173
+ 1274 257
= 6309 1
+ 988 132
* 257 361
= 1 6312
= 6312 1
+ 51 17
* 132 6315
+ 51 117
* 257 6317
= 6318 1
+ 132 988
+ 257 1
+ 1 257
= 6321 6322
spec 15 132 1653
spec 6323 988 6324
* 132 51
+ 6326 151
* 257 51
+ 6328 1274
= 6329 1
+ 132 151
+ 257 1274
= 6332 6321
= 941 6189
spec 66 132 1653
spec 6334 17 6335
refl 6331
law 6337
subst 6333 151 988 6336 6338
+ 1 1274
= 6329 6340
spec 53 132 1653
refl 6327
law 6343
subst 6341 6326 132 6342 6344
subst 6330 6331 6320 6339 6345
* 257 294
+ 6328 941
= 6347 6348
* 574 8
+ 1019 1021
= 6350 6351
all 6352
spec 74 132 1653
spec 6353 51 6354
spec 6349 17 6355
subst 6319 6327 6320 6346 6356
subst 6319 6320 6311 6325 6357
= 6312 941
= 361 1
+ 17 51
+ 1 117
= 118 6362
spec 15 17 1653
spec 6363 51 6364
+ 117 51
= 1 6366
= 6366 1
+ 17 0
s 6369
+ 117 0
s 6371
= 6372 198
add0 17
law 6374
refl 6370
law 6376
subst 6373 6369 17 6375 6377
addS 17 0
law 6379
subst 6368 6370 173 6378 6380
refl 6361
law 6382
subst 6367 6361 173 6381 6383
subst 6360 6361 6315 6365 6384
refl 6308
law 6386
subst 6359 173 6315 6385 6387
subst 6314 6316 6311 6358 6388
subst 6313 6308 6311 6389 6387
= 6309 6322
refl 6307
law 6392
subst 6391 151 988 6336 6393
subst 6310 6311 6308 6390 6394
imp 3258 5690
all 6396
all 6397
+ 851 1
= 6399 3263
imp 6400 89
all 6401
imp 6402 89
+ 3268 574
= 17 6404
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 6403 6409
imp 6410 89
imp 6411 89
imp 6398 6412
imp 6413 89
imp 6414 89
imp 237 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
= 174 5674
imp 6424 89
all 6425
imp 6426 89
imp 6427 5748
all 6428
all 6429
* 3216 5
s 6431
= 727 6432
imp 6433 89
all 6434
imp 6435 89
* 1 6432
+ 6437 117
= 17 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 6436 6443
imp 6444 89
imp 6445 89
imp 6430 6446
imp 6447 89
imp 6448 89
imp 237 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
* 5674 752
+ 6458 5674
= 174 6459
imp 6460 89
all 6461
imp 6462 89
imp 6463 5748
all 6464
all 6465
s 3405
+ 6467 1
+ 1313 752
s 6469
* 6470 5
s 6471
= 6468 6472
imp 6473 89
all 6474
imp 6475 89
* 1 6472
+ 6477 3405
= 17 6478
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 6476 6483
imp 6484 89
imp 6485 89
imp 6466 6486
imp 6487 89
imp 6488 89
imp 237 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6457 6497
v n12
* 5 6499
s 6500
+ 6501 1
= 6502 263
imp 6503 89
all 6504
imp 6505 89
+ 268 6500
= 132 6507
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 6506 6512
imp 6513 89
imp 256 6514
imp 745 6515
all 6516
all 6517
imp 6518 839
imp 6519 89
imp 6520 89
imp 237 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
* 5732 785
+ 6530 574
= 174 6531
imp 6532 89
all 6533
imp 6534 89
imp 6535 6515
all 6536
all 6537
* 785 581
+ 6539 132
s 6540
* 6541 5
s 6542
= 1276 6543
imp 6544 89
all 6545
imp 6546 89
* 1 6543
+ 6548 1274
= 17 6549
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
imp 6547 6554
imp 6555 89
imp 6556 89
imp 6538 6557
imp 6558 89
imp 6559 89
imp 237 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6529 6568
all 6569
= 174 6539
imp 6571 89
all 6572
imp 6573 89
imp 6574 5690
all 6575
all 6576
s 5418
* 6578 5
s 6579
= 727 6580
imp 6581 89
all 6582
imp 6583 89
* 1 6580
+ 6585 117
= 17 6586
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 6584 6591
imp 6592 89
imp 6593 89
imp 6577 6594
imp 6595 89
imp 6596 89
imp 237 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
= 174 6458
imp 6606 89
all 6607
imp 6608 89
imp 6609 5748
all 6610
all 6611
s 1313
* 6613 5
s 6614
= 727 6615
imp 6616 89
all 6617
imp 6618 89
* 1 6615
+ 6620 117
= 17 6621
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 6619 6626
imp 6627 89
imp 6628 89
imp 6612 6629
imp 6630 89
imp 6631 89
imp 237 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
v n13
* 5 6641
s 6642
+ 6643 1
= 6644 263
imp 6645 89
all 6646
imp 6647 89
+ 268 6642
= 132 6649
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 6648 6654
imp 6655 89
imp 256 6656
imp 745 6657
all 6658
all 6659
imp 6660 839
imp 6661 89
imp 6662 89
imp 237 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
* 6499 5674
+ 6672 574
= 174 6673
imp 6674 89
all 6675
imp 6676 89
imp 6677 6657
all 6678
all 6679
+ 6458 132
s 6681
* 6682 5
s 6683
= 1276 6684
imp 6685 89
all 6686
imp 6687 89
* 1 6684
+ 6689 1274
= 17 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6688 6695
imp 6696 89
imp 6697 89
imp 6680 6698
imp 6699 89
imp 6700 89
imp 237 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6671 6709
all 6710
all 6711
imp 6640 6712
v n14
* 5 6714
s 6715
+ 6716 1
= 6717 263
imp 6718 89
all 6719
imp 6720 89
+ 268 6715
= 132 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6721 6727
imp 6728 89
imp 256 6729
imp 745 6730
all 6731
all 6732
imp 6733 839
imp 6734 89
imp 6735 89
imp 237 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 1270 6730
all 6745
all 6746
imp 6747 1294
imp 6748 89
imp 6749 89
imp 237 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6744 6758
all 6759
all 6760
imp 6529 6761
all 6762
spec 1311 257 1653
spec 6763 151 6764
spec 6713 1 6765
imp 5796 6640
spec 6767 1 1653
mp 1193 6768 1653
mp 6605 6766 6769
spec 6570 132 6770
spec 6498 117 6771
mp 6423 6772 1653
subst 6306 6307 6308 6395 6773
subst 6275 1194 5 6276 6774
intro 6775
mp 1195 1653 1653
intro 6777
intro 6778
mp 1197 1653 6779
intro 6780
dne 6781
mp 1195 6776 6782
intro 6783
mp 1193 1653 1653
intro 6785
intro 6786
mp 1197 1653 6787
intro 6788
dne 6789
mp 1193 6784 6790
intro 6791
mp 1198 6792 1653
mp 6239 1653 6793
intro 6794
gen 6795
mp 1200 6202 6796
intro 6797
dne 6798
intro 6799
gen 6800
intro 6801
gen 6802
mp 6011 6151 6803
intro 6804
gen 6805
gen 6806
gen 6807
mp 1356 5970 6808
intro 6809
+ 752 851
= 174 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 1251
all 6816
all 6817
+ 574 623
s 6819
* 6820 5
s 6821
= 1276 6822
imp 6823 89
all 6824
imp 6825 89
* 1 6822
+ 6827 1274
= 17 6828
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
imp 6826 6833
imp 6834 89
imp 6835 89
imp 6818 6836
imp 6837 89
imp 6838 89
imp 237 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6174 6847
all 6848
imp 1307 6849
all 6850
imp 241 1163
all 6852
all 6853
imp 6854 1104
imp 6855 89
imp 6856 89
imp 237 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
+ 581 0
= 174 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 1163
all 6871
all 6872
+ 257 0
s 6874
* 6875 5
s 6876
= 6468 6877
imp 6878 89
all 6879
imp 6880 89
* 1 6877
+ 6882 3405
= 17 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 6881 6888
imp 6889 89
imp 6890 89
imp 6873 6891
imp 6892 89
imp 6893 89
imp 237 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 6865 6902
all 6903
ind 1307
+ 752 0
= 174 6906
imp 6907 89
all 6908
imp 6909 89
imp 6910 1251
all 6911
all 6912
+ 574 0
s 6914
* 6915 5
s 6916
= 727 6917
imp 6918 89
all 6919
imp 6920 89
* 1 6917
+ 6922 117
= 17 6923
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
imp 6921 6928
imp 6929 89
imp 6930 89
imp 6913 6931
imp 6932 89
imp 6933 89
imp 237 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
= 1 69
= 70 17
imp 241 1251
all 6945
all 6946
imp 6947 1104
imp 6948 89
imp 6949 89
imp 237 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6958 1116
spec 1118 117 1653
spec 6959 1 6960
mp 6865 6961 1653
subst 3130 1 51 6962 3136
spec 53 5 1653
subst 6944 51 1 6963 6964
refl 59
law 6966
subst 6943 59 5 6965 6967
+ 625 1
= 6969 6112
imp 6970 89
all 6971
imp 6972 89
+ 6117 257
= 17 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6973 6979
imp 6980 89
imp 6981 89
imp 6110 6982
imp 6983 89
imp 6984 89
imp 237 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
= 1 6371
refl 6369
law 6995
subst 6994 6369 17 6375 6996
subst 6993 17 6369 6997 1653
subst 6942 5 59 6968 6998
intro 6999
gen 7000
mp 6904 6905 7001
imp 1435 5690
all 7003
all 7004
imp 7005 1455
imp 7006 89
imp 7007 89
imp 237 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 2945 5748
all 7017
all 7018
imp 7019 2964
imp 7020 89
imp 7021 89
imp 237 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
* 1 574
= 5 7031
imp 7032 89
imp 7030 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7016 7038
imp 855 5748
all 7040
all 7041
imp 7042 1132
imp 7043 89
imp 7044 89
imp 237 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 1147 6515
all 7054
all 7055
imp 7056 1182
imp 7057 89
imp 7058 89
imp 237 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
* 1 581
= 5 7068
imp 7069 89
imp 7067 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7053 7075
all 7076
spec 1204 132 1653
spec 7077 5 7078
spec 7039 1 7079
mp 6174 7080 1653
+ 785 1431
= 174 7082
imp 7083 89
all 7084
imp 7085 89
imp 7086 5690
all 7087
all 7088
+ 1322 1
+ 581 625
s 7091
* 7092 5
s 7093
= 7090 7094
imp 7095 89
all 7096
imp 7097 89
* 1 7094
+ 7099 1321
= 17 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7098 7105
imp 7106 89
imp 7107 89
imp 7089 7108
imp 7109 89
imp 7110 89
imp 237 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
+ 5674 3216
= 174 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 5748
all 7125
all 7126
s 6811
* 7128 5
s 7129
= 727 7130
imp 7131 89
all 7132
imp 7133 89
* 1 7130
+ 7135 117
= 17 7136
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
imp 7134 7141
imp 7142 89
imp 7143 89
imp 7127 7144
imp 7145 89
imp 7146 89
imp 237 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
* 316 257
* 132 5
* 7157 574
= 7158 1
* 117 6189
* 132 1073
* 132 1
= 7161 7162
subst 3164 5 6189 1653 3361
refl 7160
law 7165
subst 7163 6189 5 7164 7166
* 1 859
= 1 7161
= 7161 1
* 1194 257
* 5 132
* 7172 1
* 5 7162
= 7173 7174
spec 86 1 1653
spec 85 117 7176
spec 7175 257 7177
= 7158 7031
= 7162 6152
spec 66 117 1653
spec 7180 1 7181
refl 7156
law 7183
subst 7179 316 1194 7182 7184
= 1 7158
* 7157 1
* 132 59
= 7187 7188
* 939 1
* 257 59
= 7190 7191
all 7192
spec 86 117 1653
spec 7193 1 7194
spec 7189 257 7195
subst 7186 7156 7160 7196 7184
subst 7170 7156 7171 7185 7197
subst 7170 7171 7168 7178 7198
subst 7169 7160 7168 7199 7166
subst 7159 7171 7168 7178 7185
subst 7159 7168 7160 7200 7201
subst 7159 7160 153 7167 7202
* 581 132
* 7204 785
s 7205
+ 7206 1
= 7207 6112
imp 7208 89
all 7209
imp 7210 89
+ 6117 7205
= 17 7212
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 7211 7217
imp 7218 89
imp 7219 89
imp 6279 7220
imp 7221 89
imp 7222 89
imp 237 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
s 138
+ 132 173
s 1039
= 7234 1
+ 51 972
+ 257 361
= 1 7237
= 7237 1
+ 132 6315
+ 257 6317
= 7241 1
+ 51 138
+ 51 1039
= 7244 294
spec 6323 17 6324
refl 7243
law 7247
subst 7245 138 972 7246 7248
+ 257 294
+ 51 6321
= 7250 7251
+ 574 8
+ 574 1
+ 5 7254
= 7253 7255
all 7256
spec 34 132 1653
spec 7257 51 7258
spec 7252 17 7259
subst 7242 7243 7236 7249 7260
= 7237 6321
refl 7233
law 7263
subst 7262 173 6315 6385 7264
subst 7239 7240 7236 7261 7265
subst 7238 7233 7236 7266 7264
+ 972 51
+ 117 257
+ 7269 51
= 7270 1
+ 51 132
+ 17 7272
+ 117 294
+ 51 118
= 7274 7275
+ 132 8
+ 5 133
= 7277 7278
all 7279
spec 34 17 1653
spec 7280 51 7281
spec 7276 132 7282
+ 132 51
+ 17 7284
+ 257 51
+ 117 7286
= 7287 118
spec 6323 51 6324
refl 7285
law 7290
subst 7288 7284 7272 7289 7291
+ 7269 1
+ 117 6321
= 7293 7294
+ 132 5
+ 7296 1
= 7297 7277
all 7298
spec 23 17 1653
spec 7299 132 7300
spec 7295 51 7301
subst 7271 7285 7273 7292 7302
subst 7271 7273 7236 7283 7303
s 972
= 1 7270
+ 972 0
s 7307
+ 7269 0
s 7309
= 7310 198
add0 972
law 7312
refl 7308
law 7314
subst 7311 7307 972 7313 7315
addS 972 0
law 7317
subst 7271 7308 7305 7316 7318
refl 7268
law 7320
subst 7306 7268 7305 7319 7321
= 7234 198
refl 7232
law 7324
subst 7323 138 972 7246 7325
subst 7235 7305 7268 7322 7326
subst 7235 7268 7236 7304 7327
subst 7235 7236 7233 7267 7328
+ 785 581
= 174 7330
imp 7331 89
all 7332
imp 7333 89
imp 7334 5690
all 7335
all 7336
* 574 117
s 7338
+ 7339 1
+ 581 257
s 7341
* 7342 5
s 7343
= 7340 7344
imp 7345 89
all 7346
imp 7347 89
* 1 7344
+ 7349 7338
= 17 7350
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 7348 7355
imp 7356 89
imp 7357 89
imp 7337 7358
imp 7359 89
imp 7360 89
imp 237 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
+ 5674 752
= 174 7370
imp 7371 89
all 7372
imp 7373 89
imp 7374 5748
all 7375
all 7376
s 1266
* 7378 5
s 7379
= 727 7380
imp 7381 89
all 7382
imp 7383 89
* 1 7380
+ 7385 117
= 17 7386
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 7384 7391
imp 7392 89
imp 7393 89
imp 7377 7394
imp 7395 89
imp 7396 89
imp 237 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
s 7370
= 174 7406
imp 7407 89
all 7408
imp 7409 89
imp 7410 5748
all 7411
all 7412
* 117 785
s 7414
+ 7415 1
s 7378
* 7417 5
s 7418
= 7416 7419
imp 7420 89
all 7421
imp 7422 89
* 1 7419
+ 7424 7414
= 17 7425
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
imp 7423 7430
imp 7431 89
imp 7432 89
imp 7413 7433
imp 7434 89
imp 7435 89
imp 237 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
imp 7405 7444
imp 855 6515
all 7446
all 7447
* 117 5674
s 7449
+ 7450 1
= 7451 864
imp 7452 89
all 7453
imp 7454 89
+ 869 7449
= 17 7456
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 7455 7461
imp 7462 89
imp 7463 89
imp 7448 7464
imp 7465 89
imp 7466 89
imp 237 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 6529 7475
all 7476
spec 892 257 1653
spec 7477 138 7478
spec 7445 316 7479
* 581 117
s 7481
+ 7482 1
= 7483 7380
imp 7484 89
all 7485
imp 7486 89
+ 7385 7481
= 17 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7487 7493
imp 7494 89
imp 7495 89
imp 7377 7496
imp 7497 89
imp 7498 89
imp 237 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7030 7507
spec 7508 1 1653
mp 6188 7509 1653
mp 7369 7480 7510
subst 7231 7232 7233 7329 7511
subst 7155 7156 153 7203 7512
intro 7513
mp 6190 1653 1653
intro 7515
intro 7516
mp 6192 1653 7517
intro 7518
dne 7519
mp 6190 7514 7520
intro 7521
mp 6188 1653 1653
intro 7523
intro 7524
mp 6192 1653 7525
intro 7526
dne 7527
mp 6188 7522 7528
intro 7529
mp 6193 7530 1653
mp 7119 1653 7531
intro 7532
gen 7533
mp 6195 7081 7534
intro 7535
dne 7536
intro 7537
gen 7538
intro 7539
gen 7540
mp 6851 7002 7541
intro 7542
gen 7543
gen 7544
gen 7545
mp 1312 6810 7546
intro 7547
imp 1438 3180
imp 7549 89
imp 7550 89
imp 237 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 1466 109
imp 7559 7560
all 7561
all 7562
imp 1233 7563
all 7564
= 624 224
imp 7566 89
all 7567
imp 7568 89
+ 229 132
= 17 7570
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 7569 7575
imp 7576 89
imp 7577 89
imp 6091 7578
imp 7579 89
imp 7580 89
imp 237 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 6102 109
imp 7589 7590
all 7591
all 7592
ind 1233
= 17 1
imp 6865 1116
spec 1118 17 1653
spec 7596 1 7597
mp 6102 7598 1653
subst 3130 1 51 7599 3136
spec 7596 5 7597
mp 7589 7601 1653
subst 7595 51 1 7600 7602
intro 7603
intro 7604
gen 7605
gen 7606
mp 7593 7594 7607
= 17 6152
imp 7609 89
imp 5796 7610
imp 7611 89
imp 7612 89
all 7613
= 727 3263
imp 7615 89
all 7616
imp 7617 89
+ 3268 117
= 17 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 7618 7624
imp 7625 89
imp 7626 89
imp 6398 7627
imp 7628 89
imp 7629 89
imp 237 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 6191
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 5671 7643
imp 5841 1132
imp 7645 89
imp 7646 89
imp 237 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 5773 7033
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7655 7660
all 7661
spec 1204 117 1653
spec 7662 17 7663
spec 7644 5 7664
mp 7559 7665 1653
= 17 6189
imp 7667 89
imp 7638 7668
imp 7669 89
imp 7670 89
all 7671
imp 6457 7033
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 5728 7677
spec 7077 117 7078
spec 7678 5 7679
mp 5660 7680 1653
= 117 17
= 132 1
* 17 574
= 7684 1
= 1 117
mp 7667 1653 1653
intro 7687
intro 7688
mp 7669 1653 7689
intro 7690
dne 7691
refl 17
law 7693
subst 7686 17 6189 7692 7694
= 7684 7031
imp 6398 3277
imp 7697 89
imp 7698 89
imp 237 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
= 6969 6432
imp 7708 89
all 7709
imp 7710 89
+ 6437 257
= 17 7712
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
imp 7711 7717
imp 7718 89
imp 7719 89
imp 6430 7720
imp 7721 89
imp 7722 89
imp 237 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 6457 7595
imp 7731 7732
= 174 5732
imp 7734 89
all 7735
imp 7736 89
imp 7737 6515
all 7738
all 7739
* 3289 5
s 7741
= 624 7742
imp 7743 89
all 7744
imp 7745 89
* 1 7742
+ 7747 132
= 17 7748
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
imp 7746 7753
imp 7754 89
imp 7755 89
imp 7740 7756
imp 7757 89
imp 7758 89
imp 237 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
= 727 7742
imp 7768 89
all 7769
imp 7770 89
+ 7747 117
= 17 7772
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
imp 7771 7777
imp 7778 89
imp 7779 89
imp 7740 7780
imp 7781 89
imp 7782 89
imp 237 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7791 109
imp 7767 7792
all 7793
spec 7794 5 1653
spec 7733 1 7795
= 117 258
imp 7797 89
imp 7707 7798
mp 7707 1653 1653
intro 7800
intro 7801
mp 7799 1653 7802
intro 7803
dne 7804
mp 7707 7796 7805
mp 7638 1653 1653
intro 7807
intro 7808
mp 7669 1653 7809
intro 7810
dne 7811
mp 7638 7806 7812
refl 258
law 7814
subst 7696 5 1 7813 7815
subst 7685 6189 17 7695 7816
mp 7797 1653 1653
intro 7818
intro 7819
mp 7799 1653 7820
intro 7821
dne 7822
subst 7683 258 17 7817 7823
mp 7682 1653 7824
intro 7825
gen 7826
mp 7672 7681 7827
intro 7828
dne 7829
mp 37 1653 7830
intro 7831
gen 7832
mp 7614 7666 7833
intro 7834
dne 7835
intro 7836
intro 7837
gen 7838
gen 7839
intro 7840
gen 7841
mp 7565 7608 7842
gen 7843
mp 1235 7548 7844
intro 7845
imp 7614 89
= 117 6189
imp 7848 89
imp 7638 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
* 625 17
s 7855
= 7 7856
imp 7857 89
all 7858
imp 7859 89
* 1 7856
+ 7861 5
= 117 7862
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 7860 7867
imp 7868 89
imp 7869 89
all 7870
= 257 249
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
imp 247 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
all 7881
spec 398 5 1653
spec 7882 1 7883
spec 396 117 7884
= 132 7031
imp 7886 89
imp 6457 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
spec 7890 1 1653
= 132 230
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
imp 228 7898
imp 7899 89
= 574 249
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
imp 247 7905
imp 7906 89
= 574 1243
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
imp 1242 7912
imp 7913 89
imp 7907 7914
imp 2945 7915
all 7916
all 7917
= 174 2950
imp 7919 89
all 7920
imp 7921 89
+ 2955 17
= 132 7923
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
imp 7922 7928
imp 7929 89
imp 7930 89
imp 7918 7931
imp 7932 89
imp 7933 89
imp 7900 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
spec 7636 17 1653
s 2042
= 222 7941
imp 7942 89
all 7943
imp 7944 89
* 1 7941
+ 7946 51
= 117 7947
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 7945 7952
imp 7953 89
* 261 132
s 7955
= 1150 7956
imp 7957 89
all 7958
imp 7959 89
* 1 7956
+ 7961 1148
= 257 7962
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 7960 7967
imp 7968 89
imp 809 7969
imp 1147 7970
all 7971
all 7972
imp 7973 7870
imp 7974 89
imp 7975 89
imp 7954 7976
imp 7977 89
spec 7937 5 1653
mp 7954 1653 1653
= 727 3216
imp 7981 89
all 7982
imp 7983 89
= 7 446
imp 7985 89
all 7986
imp 7987 89
* 1 446
+ 7989 5
= 574 7990
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
imp 7988 7995
imp 7996 89
s 361
* 7998 257
s 7999
= 1238 8000
imp 8001 89
all 8002
imp 8003 89
* 1 8000
+ 8005 1236
= 574 8006
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
imp 8004 8011
imp 8012 89
imp 7997 8013
imp 7984 8014
* 261 574
s 8016
= 5677 8017
imp 8018 89
all 8019
imp 8020 89
* 1 8017
+ 8022 5675
= 581 8023
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 8021 8028
imp 8029 89
imp 590 8030
imp 3293 8031
all 8032
spec 8033 5 1653
spec 8015 1 8034
+ 581 1
= 8036 1431
imp 8037 89
all 8038
imp 8039 89
= 727 752
imp 8041 89
all 8042
imp 8043 89
+ 752 1
= 8045 5
imp 8046 89
all 8047
imp 8048 89
= 727 5
imp 8050 89
all 8051
imp 8052 89
imp 8049 8053
imp 8044 8054
= 624 17
imp 8056 89
all 8057
imp 8058 89
= 624 5
imp 8060 89
all 8061
imp 8062 89
imp 113 8063
imp 8059 8064
all 8065
spec 130 6 1653
spec 8066 574 8067
spec 8055 851 8068
mp 1147 8069 1653
spec 107 574 1653
mp 8040 8070 8071
mp 1435 8035 8072
mp 809 8073 1653
intro 8074
intro 8075
gen 8076
gen 8077
mp 7973 1653 8078
mp 7869 8079 1653
intro 8080
mp 7975 7980 8081
intro 8082
mp 7978 7979 8083
intro 8084
mp 7939 7940 8085
intro 8086
mp 7638 1653 8087
* 1439 17
s 8089
= 1075 8090
imp 8091 89
all 8092
imp 8093 89
* 1 8090
+ 8095 1073
= 117 8096
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
imp 8094 8101
imp 8102 89
= 624 8090
imp 8104 89
all 8105
imp 8106 89
+ 8095 132
= 117 8108
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
imp 8107 8113
imp 8114 89
* 3224 117
s 8116
= 6969 8117
imp 8118 89
all 8119
imp 8120 89
* 1 8117
+ 8122 257
= 132 8123
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
imp 8121 8128
imp 8129 89
= 7 8117
imp 8131 89
all 8132
imp 8133 89
+ 8122 5
= 132 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8134 8140
imp 8141 89
imp 8142 7683
imp 8130 8143
* 3297 132
s 8145
= 174 8146
imp 8147 89
all 8148
imp 8149 89
* 1 8146
+ 8151 17
= 257 8152
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
imp 8150 8157
imp 8158 89
= 7 8146
imp 8160 89
all 8161
imp 8162 89
+ 8151 5
= 257 8164
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
imp 8163 8169
imp 8170 89
imp 8171 109
imp 8159 8172
all 8173
= 174 446
imp 8175 89
all 8176
imp 8177 89
+ 7989 17
= 574 8179
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 8178 8184
imp 8185 89
imp 7997 109
imp 8186 8187
all 8188
all 8189
= 581 524
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 522 8195
imp 8196 89
= 581 679
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 678 8202
imp 8203 89
imp 8204 109
imp 8197 8205
all 8206
all 8207
all 8208
spec 692 17 1653
spec 8209 5 8210
spec 8190 623 8211
spec 8174 117 8212
spec 8144 6189 8213
mp 8115 8214 1653
= 6969 625
imp 8216 89
all 8217
imp 8218 89
= 6399 851
imp 8220 89
all 8221
imp 8222 89
* 851 117
s 8224
= 7 8225
imp 8226 89
all 8227
imp 8228 89
* 1 8225
+ 8230 5
= 132 8231
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 8229 8236
imp 8237 89
= 822 8117
imp 8239 89
all 8240
imp 8241 89
+ 8122 820
= 132 8243
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
imp 8242 8248
imp 8249 89
imp 8238 8250
imp 8223 8251
imp 1435 7970
all 8253
spec 8254 132 1653
spec 8252 1 8255
spec 97 623 1653
mp 8219 8256 8257
mp 7869 8258 1653
mp 8103 8215 8259
mp 7848 8088 8260
intro 8261
mp 7851 7893 8262
intro 8263
mp 7892 1653 8264
intro 8265
gen 8266
mp 7871 7885 8267
intro 8268
dne 8269
intro 8270
mp 1131 1653 1653
intro 8272
intro 8273
mp 1133 1653 8274
intro 8275
dne 8276
mp 1131 8271 8277
intro 8278
mp 858 1653 1653
intro 8280
intro 8281
mp 1133 1653 8282
intro 8283
dne 8284
mp 858 8279 8285
intro 8286
mp 1134 1653 1653
intro 8288
intro 8289
mp 1136 1653 8290
intro 8291
dne 8292
mp 1134 8287 8293
intro 8294
mp 237 1653 1653
intro 8296
intro 8297
mp 1136 1653 8298
intro 8299
dne 8300
mp 237 8295 8301
intro 8302
mp 1137 8303 1653
mp 7854 1653 8304
intro 8305
gen 8306
mp 1139 1653 8307
intro 8308
dne 8309
mp 7847 1653 8310
intro 8311
gen 8312
mp 1142 1653 8313
intro 8314
dne 8315
intro 8316
gen 8317
gen 8318
gen 8319
mp 1205 7846 8320
intro 8321
= 5 51
= 17 51
= 624 7941
imp 8325 89
all 8326
imp 8327 89
+ 7946 132
= 117 8329
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
imp 8328 8334
imp 8335 89
= 7 7941
imp 8337 89
all 8338
imp 8339 89
+ 7946 5
= 117 8341
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
imp 8340 8346
imp 8347 89
= 117 1
imp 8348 8349
imp 8336 8350
s 2164
= 174 8352
imp 8353 89
all 8354
imp 8355 89
* 1 8352
+ 8357 17
= 132 8358
imp 8359 89
all 8360
imp 8361 89
imp 8362 89
imp 8356 8363
imp 8364 89
= 7 8352
imp 8366 89
all 8367
imp 8368 89
+ 8357 5
= 132 8370
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 8369 8375
imp 8376 89
imp 8377 109
imp 8365 8378
all 8379
= 574 524
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
imp 522 8385
imp 8386 89
= 574 679
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 678 8392
imp 8393 89
imp 8394 109
imp 8387 8395
all 8396
all 8397
all 8398
spec 692 5 1653
spec 8399 1 8400
spec 690 0 8401
spec 8380 17 8402
spec 8351 51 8403
mp 1103 8404 1653
mp 237 8405 1653
intro 8406
mp 1103 1653 1653
intro 8408
intro 8409
mp 1105 1653 8410
intro 8411
dne 8412
mp 1103 8407 8413
intro 8414
mp 1091 1653 1653
intro 8416
intro 8417
mp 1105 1653 8418
intro 8419
dne 8420
mp 1091 8415 8421
intro 8422
mp 1106 1653 1653
intro 8424
intro 8425
mp 1108 1653 8426
intro 8427
dne 8428
mp 1106 8423 8429
intro 8430
mp 1108 1653 8298
intro 8432
dne 8433
mp 237 8431 8434
intro 8435
mp 1109 8436 1653
mp 8324 1653 8437
intro 8438
gen 8439
mp 1111 1653 8440
intro 8441
dne 8442
mp 8323 1653 8443
intro 8444
gen 8445
mp 1114 1653 8446
intro 8447
dne 8448
intro 8449
gen 8450
gen 8451
mp 1119 8322 8452
intro 8453
* 574 411
+ 1274 8455
= 8456 5380
imp 8457 89
all 8458
imp 8459 89
spec 5397 69 1653
* 257 69
+ 151 8462
* 257 70
+ 411 8464
= 8463 8465
spec 8458 70 1653
= 8456 1
* 940 17
+ 257 5493
* 8470 117
= 8471 1
* 942 17
+ 132 1019
* 8474 117
= 8475 1
* 1 1879
+ 8477 990
* 574 153
+ 3405 8479
= 1 8480
= 8480 1
+ 990 8477
+ 5901 1
+ 1 5901
= 8484 8485
spec 15 990 1653
spec 8486 8477 8487
+ 990 8464
+ 5901 8479
= 8490 8484
= 8479 1
* 257 1682
* 574 1467
= 8494 1
* 1 5495
* 5 7338
= 8497 59
= 1021 7031
spec 66 257 1653
spec 8499 17 8500
refl 8496
law 8502
subst 8498 5495 1879 8501 8503
* 6189 17
* 1073 1
* 5 1021
= 8506 8507
spec 85 257 7176
spec 8508 17 8509
* 941 17
* 1019 117
= 8512 1194
spec 8499 1 8500
refl 8511
law 8515
subst 8513 941 6189 8514 8516
= 1 8512
* 1019 1
* 574 59
= 8519 8520
* 5388 1
* 581 59
= 8522 8523
all 8524
spec 86 257 1653
spec 8525 1 8526
spec 8521 17 8527
subst 8518 8511 8493 8528 8516
subst 8495 8511 8505 8517 8529
subst 8495 8505 8496 8510 8530
subst 8495 8496 8477 8504 8531
= 8479 1021
= 316 1194
spec 66 17 1653
spec 8534 1 8535
refl 8464
law 8537
subst 8533 70 1682 8536 8538
subst 8492 8493 8477 8532 8539
refl 8489
law 8541
subst 8491 8464 8477 8540 8542
+ 1 8479
= 8480 8544
spec 7180 17 7181
refl 8465
law 8547
subst 8545 411 990 8546 8548
subst 8482 8489 8483 8543 8549
subst 8482 8483 8478 8488 8550
subst 8481 8465 8478 8551 8548
+ 6189 117
* 8553 17
+ 1073 132
* 8555 117
= 8556 1
+ 8505 411
* 1073 117
+ 8559 3405
= 8560 1
+ 8477 411
* 117 574
* 5 8563
+ 8564 3405
+ 8564 1
= 8565 8566
refl 8562
law 8568
subst 8567 411 990 8546 8569
+ 1 3405
= 8560 8571
= 8559 1
subst 8573 8496 8477 8504 8510
refl 8558
law 8575
subst 8572 8505 8477 8574 8576
subst 8561 8562 8478 8570 8577
* 8555 1
+ 8506 7162
= 8579 8580
* 17 581
+ 8582 5
* 8583 1
* 8582 1
+ 8585 59
= 8584 8586
all 8587
spec 80 6189 1653
spec 8588 117 8589
spec 8581 17 8590
subst 8557 8558 8478 8578 8591
= 8475 1194
= 8474 1
+ 117 6189
+ 1 132
= 133 8596
spec 15 117 1653
spec 8597 6189 8598
= 8474 133
refl 942
law 8601
subst 8600 941 6189 8514 8602
subst 8594 8595 8553 8599 8603
refl 8473
law 8605
subst 8593 942 8553 8604 8606
subst 8476 8554 8478 8592 8607
subst 8476 8478 8465 8552 8608
= 8471 1194
refl 8469
law 8611
subst 8610 940 942 1653 8612
subst 8472 8473 8465 8609 8613
* 5 1879
+ 8615 988
= 1 8471
+ 258 132
* 8618 17
+ 7684 257
* 8620 117
= 8621 1
* 258 17
+ 8623 151
* 7684 117
+ 8625 1274
= 8626 1
+ 8615 151
* 17 8563
+ 8629 1274
+ 8629 1
= 8630 8631
refl 8628
law 8633
subst 8632 151 988 6336 8634
= 8626 6340
= 8625 1
* 5 5495
* 17 7338
= 8639 70
refl 8638
law 8641
subst 8640 5495 1879 8501 8642
* 7684 1
* 17 1021
= 8644 8645
* 153 1
* 117 59
= 8647 8648
all 8649
spec 86 5 1653
spec 8650 257 8651
spec 8646 17 8652
subst 8637 8638 8615 8643 8653
refl 8624
law 8655
subst 8636 8623 8615 8654 8656
subst 8627 8628 8616 8635 8657
* 8620 1
+ 8644 941
= 8659 8660
+ 5797 5
* 8662 1
* 5797 1
+ 8664 59
= 8663 8665
all 8666
spec 80 258 1653
spec 8667 132 8668
spec 8661 17 8669
subst 8622 8624 8616 8658 8670
= 8470 1
+ 132 258
spec 6323 258 6324
= 8470 6321
spec 8499 5 8500
refl 940
law 8677
subst 8675 939 258 8676 8678
subst 8672 8673 8618 8674 8679
subst 8610 940 8618 8680 8612
subst 8472 8619 8616 8671 8681
subst 8617 8469 8616 8682 8612
+ 988 8615
+ 859 1
+ 1 859
= 8685 8686
spec 15 988 1653
spec 8687 8615 8688
+ 988 8462
+ 859 8455
= 8691 8685
= 8455 1
* 5 17
* 257 8694
* 574 990
= 8696 1
* 939 17
* 5493 117
= 8699 1194
refl 8698
law 8701
subst 8700 939 258 8676 8702
= 1 8699
* 5493 1
* 574 70
= 8705 8706
spec 8525 5 8526
spec 8707 17 8708
subst 8704 8698 8695 8709 8702
subst 8697 8698 8623 8703 8710
subst 8697 8623 8638 8653 8711
subst 8697 8638 8615 8643 8712
= 8455 1021
spec 8534 5 8535
refl 8462
law 8716
subst 8714 69 8694 8715 8717
subst 8693 8695 8615 8713 8718
refl 8690
law 8720
subst 8692 8462 8615 8719 8721
+ 1 8455
= 8456 8723
refl 8463
law 8725
subst 8724 151 988 6336 8726
subst 8468 8690 8684 8722 8727
subst 8468 8684 8616 8689 8728
subst 8468 8616 8469 8683 8729
subst 8468 8469 8465 8614 8730
mp 8466 8467 8731
intro 8732
mp 8460 8461 8733
intro 8734
mp 5399 1653 8735
intro 8736
gen 8737
mp 945 1653 8738
intro 8739
dne 8740
mp 5387 1653 8741
intro 8742
gen 8743
mp 948 1653 8744
intro 8745
dne 8746
intro 8747
gen 8748
gen 8749
gen 8750
gen 8751
mp 1072 8454 8752
intro 8753
+ 117 7157
+ 0 7162
= 8755 8756
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
+ 17 6139
= 8764 924
imp 8765 89
all 8766
imp 8767 89
spec 8761 0 1653
+ 5 6138
+ 0 70
= 8770 8771
spec 8766 1 1653
= 8764 1
= 153 1
+ 0 153
= 1 8776
= 8776 1
+ 0 1682
spec 3 1682 1653
= 8776 2
refl 8771
law 8782
subst 8781 70 1682 8536 8783
subst 8778 8779 1682 8780 8784
subst 8777 8771 1682 8785 8783
subst 8775 1682 8771 8786 8536
= 1 153
refl 70
law 8789
subst 8788 70 5 1653 8790
subst 7595 70 8771 8787 8791
+ 5 0
add0 5
law 8794
= 8764 25
refl 8770
law 8797
subst 8796 6138 0 6142 8798
subst 8774 8793 5 8795 8799
subst 8774 5 8771 8792 8800
mp 8772 8773 8801
intro 8802
mp 8768 8769 8803
intro 8804
mp 8763 1653 8805
intro 8806
gen 8807
mp 934 1653 8808
intro 8809
dne 8810
intro 8811
gen 8812
gen 8813
mp 1058 8754 8814
intro 8815
+ 132 117
+ 8817 1019
= 8818 1041
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
+ 8817 1021
= 1040 8826
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
+ 1277 5388
+ 257 132
+ 8835 5391
= 8834 8836
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
+ 8835 5388
= 8844 5401
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
= 8834 5401
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8851 8858
imp 8843 8859
+ 7341 5419
= 8861 5422
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
= 8861 5431
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 5438 8875
imp 8868 8876
all 8877
spec 5479 140 5480
spec 8878 18 8879
spec 8860 25 8880
+ 574 17
+ 8882 5388
+ 257 17
+ 8884 5391
= 8883 8885
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
imp 5492 8892
+ 581 17
+ 8894 5419
+ 1005 5421
= 8895 8896
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 5512 8903
all 8904
+ 138 5449
+ 1005 5451
= 8906 8907
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 5459 8914
all 8915
all 8916
spec 1017 132 1653
spec 8917 117 8918
spec 8905 17 8919
spec 8893 5 8920
mp 1029 8921 1653
mp 8833 8881 8922
+ 972 5388
+ 974 5391
= 8924 8925
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
imp 5551 8932
+ 17 257
+ 8934 5419
+ 974 5421
= 8935 8936
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 5569 8943
all 8944
+ 972 5449
+ 974 5451
= 8946 8947
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 5459 8954
all 8955
all 8956
spec 986 132 1653
spec 8957 5 8958
spec 8945 1 8959
spec 8933 17 8960
mp 1038 8961 1653
mp 8825 8923 8962
intro 8963
intro 8964
gen 8965
gen 8966
gen 8967
gen 8968
gen 8969
mp 1055 8816 8970
intro 8971
+ 1039 5493
= 8973 8826
imp 8974 89
all 8975
imp 8976 89
spec 8841 5 1653
spec 8975 1 1653
= 8973 1
+ 940 17
+ 8470 117
= 8982 1
+ 942 17
+ 8474 117
= 8985 1
+ 6189 974
= 1 8818
= 8818 1
+ 974 6189
+ 117 132
+ 8991 1073
= 8992 1
+ 17 8553
+ 1073 1
+ 117 8995
+ 1073 118
= 8996 8997
spec 7280 6189 7281
spec 8998 117 8999
+ 17 8595
+ 132 1073
+ 117 9002
= 9003 118
refl 9001
law 9005
subst 9004 8595 8553 8599 9006
+ 8991 1
+ 117 133
= 9008 9009
spec 7299 117 7300
spec 9010 6189 9011
subst 8993 9001 8994 9007 9012
subst 8993 8994 8987 9000 9013
+ 8991 1019
= 9015 9008
refl 975
law 9017
subst 9016 941 6189 8514 9018
+ 1 1019
= 8818 9020
spec 8597 17 8598
refl 1006
law 9023
subst 9021 1005 974 9022 9024
subst 8989 975 8990 9019 9025
subst 8989 8990 8987 9014 9026
subst 8988 1006 8987 9027 9024
+ 8553 17
+ 8555 117
= 9030 1
+ 6189 1005
+ 1073 8817
= 9033 8995
refl 9032
law 9035
subst 9034 1005 974 9022 9036
+ 8555 1
+ 1073 133
= 9038 9039
+ 8583 1
+ 8582 8
= 9041 9042
all 9043
spec 23 6189 1653
spec 9044 117 9045
spec 9040 17 9046
subst 9031 9032 8987 9037 9047
= 8985 6362
refl 8984
law 9050
subst 9049 942 8553 8604 9051
subst 8986 9029 8987 9048 9052
subst 8986 8987 1006 9028 9053
= 8982 6362
refl 8981
law 9056
subst 9055 940 942 1653 9057
subst 8983 8984 1006 9054 9058
+ 258 972
= 1 8982
+ 8618 17
+ 8620 117
= 9063 1
+ 258 138
+ 7684 1039
+ 7684 1
= 9066 9067
refl 9065
law 9069
subst 9068 138 972 7246 9070
+ 8620 1
+ 7684 6321
= 9072 9073
+ 8662 1
+ 5797 8
= 9075 9076
all 9077
spec 23 258 1653
spec 9078 132 9079
spec 9074 17 9080
subst 9064 9065 9060 9071 9081
subst 9055 940 8618 8680 9057
subst 8983 9062 9060 9082 9083
subst 9061 8981 9060 9084 9057
+ 972 258
+ 7269 7684
= 9087 1
+ 17 8618
+ 117 9067
+ 7684 118
= 9090 9091
spec 7280 258 7281
spec 9092 132 9093
+ 17 8673
+ 257 7684
+ 117 9096
= 9097 118
refl 9095
law 9099
subst 9098 8673 8618 8674 9100
spec 7295 258 7301
subst 9088 9095 9089 9101 9102
subst 9088 9089 9060 9094 9103
+ 7269 5493
= 9105 7293
refl 973
law 9107
subst 9106 939 258 8676 9108
+ 1 5493
= 8973 9110
refl 1004
law 9112
subst 9111 138 972 7246 9113
subst 8980 973 9086 9109 9114
subst 8980 9086 9060 9104 9115
subst 8980 9060 8981 9085 9116
subst 8980 8981 1006 9059 9117
mp 1007 8979 9118
intro 9119
mp 8977 8978 9120
intro 9121
mp 8843 1653 9122
intro 9123
gen 9124
mp 945 1653 9125
intro 9126
dne 9127
mp 8833 1653 9128
intro 9129
gen 9130
mp 948 1653 9131
intro 9132
dne 9133
intro 9134
gen 9135
gen 9136
gen 9137
gen 9138
mp 1018 8972 9139
intro 9140
+ 859 1019
+ 5901 1021
= 9142 9143
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
+ 1738 5388
* 132 257
+ 9152 5391
= 9151 9153
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
= 8691 9143
imp 9161 89
all 9162
imp 9163 89
spec 9158 69 1653
= 8690 8489
spec 9162 70 1653
= 8691 1
* 17 940
* 117 8470
= 9170 1
* 17 942
* 117 8474
= 9173 1
= 1 8490
= 8490 1
subst 9176 8483 8478 8488 8543
subst 9175 8489 8478 9177 8542
* 17 8553
* 117 8555
= 9180 1
* 17 6189
+ 9182 990
* 117 1073
+ 9184 5901
= 9185 8485
= 9184 1
* 1682 257
* 1467 1
* 5 316
= 9189 9190
spec 85 17 7176
spec 9191 257 9192
* 70 257
* 153 574
= 9195 7031
refl 9194
law 9197
subst 9196 70 1682 8536 9198
= 1 9195
all 7189
spec 86 17 1653
spec 9201 1 9202
spec 8649 257 9203
subst 9200 9194 9182 9204 9198
subst 9187 9194 9188 9199 9205
subst 9187 9188 8477 9193 9206
refl 9183
law 9208
subst 9186 9182 8477 9207 9209
* 117 8995
+ 9184 316
= 9211 9212
* 132 8
+ 7157 7162
= 9214 9215
all 9216
spec 74 17 1653
spec 9217 6189 9218
spec 9213 117 9219
subst 9181 9183 8478 9210 9220
= 9173 316
refl 9172
law 9223
subst 9222 942 8553 8604 9224
subst 9174 9179 8478 9221 9225
subst 9174 8478 8489 9178 9226
= 9170 316
refl 9169
law 9229
subst 9228 940 942 1653 9230
subst 9171 9172 8489 9227 9231
= 1 9170
* 17 8618
* 117 8620
= 9235 1
* 17 258
+ 9237 988
* 117 7684
+ 9239 859
= 9240 8686
= 9239 1
* 8694 257
* 990 1
* 17 316
= 9244 9245
spec 8650 17 8651
spec 9246 257 9247
* 69 257
* 411 574
= 9250 7031
refl 9249
law 9252
subst 9251 69 8694 8715 9253
= 1 9250
* 411 1
* 117 70
= 9256 9257
spec 9201 5 9202
spec 9258 257 9259
subst 9255 9249 9237 9260 9253
subst 9242 9249 9243 9254 9261
subst 9242 9243 8615 9248 9262
refl 9238
law 9264
subst 9241 9237 8615 9263 9265
* 117 9067
+ 9239 316
= 9267 9268
spec 9217 258 9218
spec 9269 132 9270
subst 9236 9238 8616 9266 9271
subst 9228 940 8618 8680 9230
subst 9171 9234 8616 9272 9273
subst 9233 9169 8616 9274 9230
subst 9168 8684 8616 8689 8722
subst 9168 8616 9169 9275 9276
subst 9168 9169 8489 9232 9277
mp 9166 9167 9278
intro 9279
mp 9164 9165 9280
intro 9281
mp 9160 1653 9282
intro 9283
gen 9284
mp 945 1653 9285
intro 9286
dne 9287
mp 9150 1653 9288
intro 9289
gen 9290
mp 948 1653 9291
intro 9292
dne 9293
intro 9294
gen 9295
gen 9296
gen 9297
gen 9298
mp 1003 9141 9299
intro 9300
+ 7269 1019
+ 8991 1021
= 9302 9303
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
+ 132 574
+ 9311 5388
+ 132 257
+ 9313 5391
= 9312 9314
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
= 9105 9303
imp 9322 89
all 9323
imp 9324 89
spec 9319 5 1653
spec 9323 1 1653
= 9105 1
+ 17 940
+ 117 8470
= 9330 1
+ 17 942
+ 117 8474
= 9333 1
= 1 9015
= 9015 1
subst 9336 8990 8987 9014 9019
subst 9335 975 8987 9337 9018
= 9333 118
refl 9332
law 9340
subst 9339 942 8553 8604 9341
subst 9334 8994 8987 9000 9342
subst 9334 8987 975 9338 9343
= 9330 118
refl 9329
law 9346
subst 9345 940 942 1653 9347
subst 9331 9332 975 9344 9348
= 1 9330
subst 9345 940 8618 8680 9347
subst 9331 9089 9060 9094 9351
subst 9350 9329 9060 9352 9347
subst 9328 9086 9060 9104 9109
subst 9328 9060 9329 9353 9354
subst 9328 9329 975 9349 9355
mp 976 9327 9356
intro 9357
mp 9325 9326 9358
intro 9359
mp 9321 1653 9360
intro 9361
gen 9362
mp 945 1653 9363
intro 9364
dne 9365
mp 9310 1653 9366
intro 9367
gen 9368
mp 948 1653 9369
intro 9370
dne 9371
intro 9372
gen 9373
gen 9374
gen 9375
gen 9376
mp 987 9301 9377
intro 9378
+ 117 1021
= 1020 9380
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
+ 132 5391
= 5484 9388
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
+ 257 5388
= 9396 9388
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
all 9401
+ 257 5421
= 5505 9403
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
+ 752 5449
+ 574 5451
= 9411 9412
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
* 752 138
+ 581 9420
= 9421 9403
imp 9422 89
all 9423
imp 9424 89
spec 9417 140 1653
* 581 140
+ 574 9427
* 581 25
+ 132 9429
= 9428 9430
spec 9423 25 1653
= 9421 1
+ 574 7481
+ 9434 5388
* 752 132
+ 581 9436
* 752 17
+ 9437 9438
= 9439 1
+ 257 5513
+ 9441 5388
* 752 117
+ 574 9443
+ 9444 9438
= 9445 1
+ 9396 5513
+ 574 9438
+ 9448 9443
= 9449 1
+ 9388 5513
+ 5562 9443
= 9452 1
+ 8582 132
+ 7068 9454
* 752 140
+ 257 9456
= 1 9457
= 9457 1
+ 7068 8582
+ 132 9460
+ 1148 5842
+ 257 9462
= 9463 1
+ 132 8582
+ 7068 9465
+ 257 5842
+ 1148 9467
+ 1148 1
= 9468 9469
spec 6323 8582 6324
refl 9466
law 9472
subst 9470 9465 9454 9471 9473
+ 257 9469
+ 1148 6321
= 9475 9476
spec 7257 7068 7258
spec 9477 8582 9478
subst 9464 9466 9455 9474 9479
= 9457 6321
= 9456 1
* 581 42
+ 5 117
* 752 9484
= 9485 1
+ 5391 5513
+ 5419 9443
= 9488 1
+ 7068 5513
+ 1148 9443
= 9491 9469
* 1 752
= 5421 9493
spec 66 581 1653
spec 9494 17 9495
refl 9490
law 9497
subst 9492 5513 8582 9496 9498
+ 1 9443
= 9488 9500
spec 9494 1 9495
refl 9487
law 9503
subst 9501 5391 7068 9502 9504
subst 9489 9490 9460 9499 9505
* 752 8
+ 5419 5421
= 9507 9508
* 785 8
+ 5449 5451
= 9510 9511
all 9512
spec 74 581 1653
spec 9513 1 9514
spec 9509 17 9515
subst 9486 9487 9460 9506 9516
= 9456 5421
spec 6363 1 6364
refl 9429
law 9520
subst 9518 25 42 9519 9521
subst 9482 9483 9460 9517 9522
refl 9430
law 9524
subst 9481 9429 9460 9523 9525
subst 9459 9461 9455 9480 9526
subst 9458 9430 9455 9527 9525
+ 7068 132
+ 9529 8582
+ 1148 257
+ 9531 5842
= 9532 1
+ 9531 1
= 9534 9476
* 17 785
+ 9536 5
+ 9537 1
+ 9536 8
= 9538 9539
all 9540
spec 23 7068 1653
spec 9541 132 9542
spec 9535 8582 9543
subst 9533 9466 9455 9474 9544
+ 9529 5513
+ 9531 9443
= 9547 9534
refl 9546
law 9549
subst 9548 5513 8582 9496 9550
= 9452 9500
= 5562 1
+ 132 7068
spec 6323 7068 6324
= 5562 6321
refl 9388
law 9557
subst 9556 5391 7068 9502 9558
subst 9553 9554 9529 9555 9559
refl 9451
law 9561
subst 9552 9388 9529 9560 9562
subst 9453 9546 9530 9551 9563
subst 9453 9530 9455 9545 9564
subst 9453 9455 9430 9528 9565
= 9449 9500
refl 9447
law 9568
subst 9567 9396 9388 1653 9569
subst 9450 9451 9430 9566 9570
+ 8582 257
+ 820 9572
= 1 9449
+ 820 257
+ 9575 8582
* 17 752
+ 9577 574
+ 9578 5842
= 9579 1
+ 257 8582
+ 820 9581
+ 574 5842
+ 9577 9583
+ 9577 1
= 9584 9585
+ 1 574
= 7254 9587
spec 15 257 1653
spec 9588 8582 9589
refl 9582
law 9591
subst 9586 9581 9572 9590 9592
+ 9578 1
+ 9577 7254
= 9594 9595
+ 7414 5
+ 9597 1
+ 7414 8
= 9598 9599
all 9600
spec 23 820 1653
spec 9601 257 9602
spec 9596 8582 9603
subst 9580 9582 9573 9593 9604
+ 9575 5513
+ 9578 9443
= 9607 9594
refl 9606
law 9609
subst 9608 5513 8582 9496 9610
= 9448 1
+ 257 820
spec 9588 820 9589
= 9448 7254
spec 9494 5 9495
refl 9396
law 9617
subst 9615 5388 820 9616 9618
subst 9612 9613 9575 9614 9619
subst 9567 9396 9575 9620 9569
subst 9450 9606 9576 9611 9621
subst 9450 9576 9573 9605 9622
subst 9574 9447 9573 9623 9569
+ 9572 820
+ 5842 574
+ 9626 9577
= 9627 1
+ 8582 9575
+ 5842 9585
+ 5842 1
+ 9577 9631
= 9630 9632
* 132 785
+ 9634 8
+ 9634 1
+ 5 9636
= 9635 9637
all 9638
spec 34 8582 1653
spec 9639 820 9640
spec 9633 257 9641
+ 8582 9613
+ 574 9577
+ 5842 9644
= 9645 9631
refl 9643
law 9647
subst 9646 9613 9575 9614 9648
+ 9626 1
+ 5842 7254
= 9650 9651
+ 9634 5
+ 9653 1
= 9654 9635
all 9655
spec 23 8582 1653
spec 9656 257 9657
spec 9652 820 9658
subst 9628 9643 9629 9649 9659
subst 9628 9629 9573 9642 9660
+ 9572 5388
+ 9626 9438
= 9663 9650
refl 9662
law 9665
subst 9664 5388 820 9616 9666
+ 1 9438
= 9445 9668
= 9444 1
= 9444 7254
refl 9441
law 9672
subst 9671 5513 8582 9496 9673
subst 9670 9581 9572 9590 9674
refl 9442
law 9676
subst 9669 9441 9572 9675 9677
subst 9446 9662 9625 9667 9678
subst 9446 9625 9573 9661 9679
subst 9446 9573 9447 9624 9680
subst 9446 9447 9430 9571 9681
= 9439 9668
refl 9435
law 9684
subst 9683 9434 9441 1653 9685
subst 9440 9442 9430 9682 9686
+ 5797 574
+ 820 9688
= 1 9439
+ 9688 820
* 132 752
+ 9692 581
+ 9693 9577
= 9694 1
+ 820 574
+ 5797 9696
+ 9692 9585
+ 9692 1
+ 9577 9699
= 9698 9700
* 257 785
+ 9702 8
+ 9702 1
+ 5 9704
= 9703 9705
all 9706
spec 34 5797 1653
spec 9707 820 9708
spec 9701 574 9709
+ 574 820
+ 5797 9711
+ 581 9577
+ 9692 9713
= 9714 9699
+ 1 581
= 8036 9716
spec 15 574 1653
spec 9717 820 9718
refl 9712
law 9720
subst 9715 9711 9696 9719 9721
+ 9693 1
+ 9692 8036
= 9723 9724
+ 9702 5
+ 9726 1
= 9727 9703
all 9728
spec 23 5797 1653
spec 9729 574 9730
spec 9725 820 9731
subst 9695 9712 9697 9722 9732
subst 9695 9697 9689 9710 9733
+ 9688 5388
+ 9693 9438
= 9736 9723
refl 9735
law 9738
subst 9737 5388 820 9616 9739
= 9437 1
+ 574 5797
spec 9717 5797 9718
= 9437 8036
spec 9494 117 9495
refl 9434
law 9746
subst 9744 7481 5797 9745 9747
subst 9741 9742 9688 9743 9748
subst 9683 9434 9688 9749 9685
subst 9440 9735 9691 9740 9750
subst 9440 9691 9689 9734 9751
subst 9690 9435 9689 9752 9685
+ 820 5797
+ 574 9754
+ 9577 9692
+ 581 9756
= 9757 1
+ 820 9742
+ 581 9692
+ 9577 9760
= 9761 9585
refl 9759
law 9763
subst 9762 9742 9688 9743 9764
+ 581 9585
+ 9577 8036
= 9766 9767
+ 752 8
+ 5 8045
= 9769 9770
all 9771
spec 34 574 1653
spec 9772 820 9773
spec 9768 5797 9774
subst 9758 9759 9689 9765 9775
= 9421 8036
= 9420 1
* 581 9484
* 752 972
= 9780 1
+ 5388 7481
+ 9438 9436
= 9783 1
+ 820 7481
+ 9577 9436
= 9786 9585
refl 9785
law 9788
subst 9787 7481 5797 9745 9789
+ 1 9436
= 9783 9791
refl 9782
law 9793
subst 9792 5388 820 9616 9794
subst 9784 9785 9754 9790 9795
* 752 25
+ 9438 5421
= 9797 9798
spec 9513 5 9514
spec 9799 117 9800
subst 9781 9782 9754 9796 9801
= 9420 5421
spec 8597 5 8598
refl 9427
law 9805
subst 9803 140 9484 9804 9806
subst 9778 9779 9754 9802 9807
refl 9428
law 9809
subst 9777 9427 9754 9808 9810
subst 9433 9755 9689 9776 9811
subst 9433 9689 9435 9753 9812
subst 9433 9435 9430 9687 9813
mp 9431 9432 9814
intro 9815
mp 9425 9426 9816
intro 9817
mp 9419 1653 9818
intro 9819
gen 9820
mp 9399 1653 9821
intro 9822
dne 9823
mp 9410 1653 9824
intro 9825
gen 9826
mp 9402 1653 9827
intro 9828
dne 9829
mp 9395 1653 9830
intro 9831
gen 9832
mp 945 1653 9833
intro 9834
dne 9835
mp 9387 1653 9836
intro 9837
gen 9838
mp 948 1653 9839
intro 9840
dne 9841
intro 9842
intro 9843
gen 9844
gen 9845
gen 9846
gen 9847
mp 971 9379 9848
intro 9849
= 7162 117
imp 9851 89
all 9852
imp 9853 89
+ 117 151
= 7162 9855
imp 9856 89
all 9857
imp 9858 89
= 7162 151
imp 9860 89
all 9861
imp 9862 89
= 941 5
imp 9864 89
all 9865
imp 9866 89
= 941 7296
imp 9868 89
all 9869
imp 9870 89
= 941 132
imp 9872 89
all 9873
imp 9874 89
imp 9871 9875
imp 9867 9876
= 1021 5
imp 9878 89
all 9879
imp 9880 89
= 1021 18
imp 9882 89
all 9883
imp 9884 89
= 1021 17
imp 9886 89
all 9887
imp 9888 89
imp 9885 9889
imp 9881 9890
all 9891
spec 921 117 1653
spec 9892 17 9893
spec 9877 153 9894
= 153 153
spec 9861 5 1653
refl 153
law 9898
mp 9896 9897 9899
intro 9900
mp 9863 9895 9901
= 316 923
spec 9857 1 1653
= 7157 1
= 1 9855
refl 923
law 9907
subst 9906 923 924 1653 9908
+ 0 7157
= 1 9910
= 9910 1
+ 0 1194
spec 3 1194 1653
= 9910 2
refl 924
law 9916
subst 9915 316 1194 7182 9917
subst 9912 9913 1194 9914 9918
subst 9911 924 1194 9919 9917
subst 9905 1194 924 9920 7182
subst 9905 924 923 9909 9921
mp 9903 9904 9922
intro 9923
mp 9859 9902 9924
mp 9854 1653 9925
intro 9926
gen 9927
mp 927 1653 9928
intro 9929
dne 9930
mp 320 1653 9931
intro 9932
gen 9933
mp 930 1653 9934
intro 9935
dne 9936
intro 9937
gen 9938
gen 9939
mp 938 9850 9940
intro 9941
+ 5 17
= 316 9943
imp 9944 89
all 9945
imp 9946 89
= 7162 17
imp 9948 89
all 9949
imp 9950 89
= 7162 18
imp 9952 89
all 9953
imp 9954 89
= 7162 5
imp 9956 89
all 9957
imp 9958 89
imp 9955 9959
imp 9951 9960
= 941 17
imp 9962 89
all 9963
imp 9964 89
= 941 18
imp 9966 89
all 9967
imp 9968 89
imp 9969 9867
imp 9965 9970
all 9971
spec 916 17 1653
spec 9972 1 9973
spec 9961 5 9974
mp 912 9975 1653
= 25 42
spec 15 5 1653
spec 9977 1 9978
subst 9959 8 13 9979 1653
mp 9947 9976 9980
intro 9981
intro 9982
gen 9983
gen 9984
gen 9985
mp 922 9942 9986
intro 9987
= 7162 1005
imp 9989 89
all 9990
= 941 117
imp 9992 89
all 9993
imp 9994 89
+ 8817 1
= 9996 132
imp 9997 89
all 9998
imp 9999 89
= 17 0
subst 7686 17 0 1653 7694
spec 92 132 1653
subst 9881 0 17 10002 10003
intro 10004
= 118 0
imp 10006 89
all 10007
imp 10008 89
spec 903 17 1653
+ 0 132
= 9008 10011
imp 10012 89
all 10013
imp 10014 89
+ 0 5
= 7297 10016
imp 10017 89
all 10018
imp 10019 89
= 133 0
imp 10021 89
all 10022
imp 10023 89
imp 10020 10024
+ 537 1
= 10026 18
imp 10027 89
all 10028
imp 10029 89
= 6321 17
imp 10031 89
all 10032
imp 10033 89
imp 10030 10034
all 10035
spec 171 17 1653
spec 10036 0 10037
spec 10025 117 10038
= 9996 10011
imp 10040 89
all 10041
imp 10042 89
= 9008 8817
imp 10044 89
all 10045
imp 10046 89
+ 9313 1
= 10048 8835
imp 10049 89
all 10050
imp 10051 89
+ 8835 1
= 10053 5
imp 10054 89
all 10055
imp 10056 89
= 10048 5
imp 10058 89
all 10059
imp 10060 89
imp 10057 10061
imp 10052 10062
+ 0 117
+ 257 574
+ 10065 1
= 10066 17
imp 10067 89
all 10068
imp 10069 89
= 10066 5
imp 10071 89
all 10072
imp 10073 89
imp 113 10074
imp 10070 10075
all 10076
spec 130 974 1653
spec 10077 1005 10078
spec 10063 10064 10079
= 974 1005
= 8991 1
imp 10082 10061
spec 115 974 1653
spec 10083 1005 10084
= 1 8817
refl 1005
law 10087
subst 10086 1005 974 9022 10088
mp 10081 10085 10089
mp 10047 10080 10090
= 133 10011
imp 10092 89
all 10093
imp 10094 89
= 10053 257
imp 10096 89
all 10097
imp 10098 89
= 6321 5
imp 10100 89
all 10101
imp 10102 89
imp 10103 10057
imp 10099 10104
+ 574 257
+ 10106 1
= 10107 17
imp 10108 89
all 10109
imp 10110 89
= 10107 5
imp 10112 89
all 10113
imp 10114 89
imp 113 10115
imp 10111 10116
all 10117
spec 130 1005 1653
spec 10118 117 10119
spec 10105 10064 10120
mp 10000 10121 1653
= 117 10064
imp 7683 10103
spec 115 117 1653
spec 10124 10064 10125
= 1 10011
spec 3 117 1653
refl 10064
law 10129
subst 10127 10064 117 10128 10130
mp 10123 10126 10131
mp 10095 10122 10132
mp 10043 10091 10133
mp 10015 10039 10134
mp 10009 10010 10135
mp 10001 10005 10136
intro 10137
+ 939 1
= 10139 132
imp 10140 89
all 10141
imp 10142 89
= 9996 939
imp 10144 89
all 10145
imp 10146 89
= 10053 5493
imp 10148 89
all 10149
imp 10150 89
+ 5493 1
= 10152 5
imp 10153 89
all 10154
imp 10155 89
imp 10156 10057
imp 10151 10157
spec 10118 7162 10119
spec 10158 117 10159
= 1005 7162
= 8817 1
imp 10162 10057
spec 115 1005 1653
spec 10163 7162 10164
= 1 939
refl 7162
law 10167
subst 10166 7162 1005 1653 10168
mp 10161 10165 10169
mp 10147 10160 10170
+ 5495 1
= 10172 132
imp 10173 89
all 10174
imp 10175 89
= 10139 5495
imp 10177 89
all 10178
imp 10179 89
= 10152 7338
imp 10181 89
all 10182
imp 10183 89
+ 7338 1
= 10185 5
imp 10186 89
all 10187
imp 10188 89
imp 10189 10156
imp 10184 10190
+ 7481 1
= 10192 17
imp 10193 89
all 10194
imp 10195 89
= 10192 5
imp 10197 89
all 10198
imp 10199 89
imp 113 10200
imp 10196 10201
all 10202
spec 130 7162 1653
spec 10203 7157 10204
spec 10191 117 10205
= 6321 257
imp 10207 89
all 10208
imp 10209 89
= 7254 574
imp 10211 89
all 10212
imp 10213 89
= 10152 1019
imp 10215 89
all 10216
imp 10217 89
imp 113 10218
imp 10214 10219
= 8036 581
imp 10221 89
all 10222
imp 10223 89
+ 5513 1
= 10225 5388
imp 10226 89
all 10227
imp 10228 89
imp 113 10229
imp 10224 10230
all 10231
= 8045 117
imp 10233 89
all 10234
imp 10235 89
+ 9438 1
= 10237 153
imp 10238 89
all 10239
imp 10240 89
imp 113 10241
imp 10236 10242
all 10243
all 10244
spec 162 132 1653
spec 10245 132 10246
spec 10232 1 10247
spec 10220 5 10248
spec 97 132 1653
mp 10210 10249 10250
imp 350 342
spec 211 5 1653
spec 10252 1 10253
mp 205 10254 1653
mp 209 10251 10255
mp 10180 10206 10256
= 7157 117
= 5495 1
imp 10259 10189
spec 115 7157 1653
spec 10260 117 10261
mp 10258 10262 1653
mp 10176 10257 10263
mp 10143 10171 10264
mp 10000 10138 10265
mp 9995 1653 10266
intro 10267
= 1021 132
imp 10269 89
all 10270
imp 10271 89
spec 10270 1 1653
+ 132 941
= 10274 8817
= 9020 8596
= 1019 132
imp 10276 10277
+ 1 5513
= 10279 13
= 5513 5
imp 10280 10281
all 10282
spec 46 941 1653
spec 10283 117 10284
spec 10278 132 10285
= 1020 1
+ 5495 941
+ 7338 1019
= 10289 1
* 257 25
* 574 140
= 10292 1
= 10292 1021
refl 10291
law 10295
subst 10294 25 5 1653 10296
subst 10293 939 8817 1653 10297
= 1 10292
* 574 118
+ 7338 1021
= 10300 10301
* 581 8
+ 5388 5391
= 10303 10304
all 10305
spec 74 257 1653
spec 10306 17 10307
spec 10302 1 10308
subst 10299 10291 10288 10309 10296
subst 10290 10291 8817 10298 10310
= 1020 9020
= 1 7338
refl 5495
law 10314
subst 10313 5495 132 1653 10315
refl 10274
law 10317
subst 10312 132 5495 10316 10318
subst 10287 10288 8817 10311 10319
mp 10275 10286 10320
mp 9992 10273 10321
intro 10322
mp 10272 1653 10323
intro 10324
gen 10325
mp 112 1653 10326
intro 10327
dne 10328
mp 9995 1653 10329
intro 10330
mp 205 10268 10331
intro 10332
dne 10333
mp 9995 1653 10334
intro 10335
gen 10336
mp 9991 1653 10337
intro 10338
dne 10339
mp 9951 1653 10340
intro 10341
gen 10342
mp 319 1653 10343
intro 10344
dne 10345
intro 10346
intro 10347
gen 10348
gen 10349
gen 10350
mp 917 9988 10351
intro 10352
spec 219 1 1653
spec 218 0 10354
mp 902 10355 1653
spec 102 1 1653
mp 102 10356 10357
intro 10358
gen 10359
mp 904 10353 10360
intro 10361
imp 1143 89
all 10363
imp 10364 89
imp 896 10365
all 10366
imp 1115 89
all 10368
imp 10369 89
ind 896
spec 10368 51 1653
mp 292 10372 5965
intro 10373
mp 10370 10371 10374
imp 1466 89
all 10376
imp 10377 89
spec 10376 1682 1653
s 8563
+ 10380 1
= 10381 1441
imp 10382 89
all 10383
imp 10384 89
+ 1446 8563
= 17 10386
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
imp 10385 10391
imp 10392 89
imp 10393 89
imp 1438 10394
imp 10395 89
imp 10396 89
imp 237 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 1193 10405
= 5799 864
imp 10407 89
all 10408
imp 10409 89
+ 869 5797
= 17 10411
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
imp 10410 10416
imp 10417 89
imp 10418 89
imp 6163 10419
imp 10420 89
imp 10421 89
imp 237 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 1265 10430
all 10431
spec 892 17 1653
spec 10432 5 10433
spec 10406 1 10434
mp 850 10435 1653
mp 889 10379 10436
intro 10437
mp 10378 1653 10438
intro 10439
gen 10440
mp 895 1653 10441
intro 10442
dne 10443
intro 10444
gen 10445
mp 10367 10375 10446
gen 10447
mp 898 10362 10448
intro 10449
* 257 581
s 10451
+ 10452 1
= 10453 3226
imp 10454 89
all 10455
imp 10456 89
+ 3231 10451
= 17 10458
imp 10459 89
all 10460
imp 10461 89
imp 10462 89
imp 10457 10463
imp 10464 89
imp 10465 89
imp 5636 10466
imp 10467 89
imp 10468 89
imp 237 10469
imp 10470 89
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
all 10475
imp 10476 89
= 7 443
imp 10478 89
all 10479
imp 10480 89
* 1 443
+ 10482 5
= 574 10483
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
imp 10481 10488
imp 10489 89
imp 10490 256
imp 3220 10491
all 10492
all 10493
imp 10494 89
imp 10465 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
all 10501
imp 590 256
imp 3293 10503
all 10504
all 10505
imp 10506 89
imp 3312 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
= 785 754
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
imp 751 10520
imp 10521 89
imp 10522 256
imp 745 10523
all 10524
all 10525
imp 10526 89
imp 741 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
all 10535
all 10536
spec 777 5 1653
spec 10537 1 10538
spec 775 361 10539
spec 10515 988 10540
* 574 752
s 10542
+ 10543 1
= 10544 3299
imp 10545 89
all 10546
imp 10547 89
+ 3304 10542
= 17 10549
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
imp 10548 10554
imp 10555 89
imp 10556 89
imp 5693 10557
imp 10558 89
imp 10559 89
imp 237 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
s 5674
= 174 10569
imp 10570 89
all 10571
imp 10572 89
imp 10573 5748
all 10574
all 10575
* 581 785
s 10577
+ 10578 1
s 3216
* 10580 5
s 10581
= 10579 10582
imp 10583 89
all 10584
imp 10585 89
* 1 10582
+ 10587 10577
= 17 10588
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
imp 10586 10593
imp 10594 89
imp 10595 89
imp 10576 10596
imp 10597 89
imp 10598 89
imp 237 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
= 117 230
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
imp 228 10612
imp 10613 89
= 257 5682
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
imp 5681 10619
imp 10620 89
imp 7878 10621
imp 3293 10622
all 10623
all 10624
= 117 10549
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
imp 10548 10630
imp 10631 89
imp 10632 89
imp 10625 10633
imp 10634 89
imp 10635 89
imp 10614 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
spec 10605 5 1653
spec 10639 1 1653
= 222 8352
imp 10644 89
all 10645
imp 10646 89
+ 8357 51
= 132 10648
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
imp 10647 10653
imp 10654 89
= 294 851
imp 10656 89
all 10657
imp 10658 89
= 294 1431
imp 10660 89
all 10661
imp 10662 89
* 51 132
s 10664
= 7 10665
imp 10666 89
all 10667
imp 10668 89
* 1 10665
+ 10670 5
= 257 10671
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
imp 10669 10676
imp 10677 89
imp 10678 8348
imp 10663 10679
spec 10493 0 1653
spec 10680 51 10681
spec 298 257 1653
mp 10659 10682 10683
mp 10655 10684 1653
mp 237 1653 10685
= 5 581
imp 10687 89
* 261 257
s 10689
= 1238 10690
imp 10691 89
all 10692
imp 10693 89
* 1 10690
+ 10695 1236
= 574 10696
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
imp 10694 10701
imp 10702 89
+ 261 1
= 10704 3216
imp 10705 89
all 10706
imp 10707 89
+ 7998 1
= 10709 3289
imp 10710 89
all 10711
imp 10712 89
* 7998 574
s 10714
= 7 10715
imp 10716 89
all 10717
imp 10718 89
* 1 10715
+ 10720 5
= 581 10721
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
imp 10719 10726
imp 10727 89
* 7998 132
s 10729
= 7 10730
imp 10731 89
all 10732
imp 10733 89
* 1 10730
+ 10735 5
= 257 10736
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
imp 10734 10741
imp 10742 89
imp 10728 10743
imp 10713 10744
imp 761 10490
imp 10573 10746
all 10747
spec 10748 6 1653
spec 10745 9493 10749
= 10709 6
imp 10751 89
all 10752
imp 10753 89
imp 8053 10754
spec 180 6 1653
spec 10755 581 10756
mp 2945 10757 1653
mp 10708 10750 10758
= 727 785
imp 10760 89
all 10761
imp 10762 89
* 361 574
s 10764
= 7 10765
imp 10766 89
all 10767
imp 10768 89
* 1 10765
+ 10770 5
= 581 10771
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
imp 10769 10776
imp 10777 89
= 5677 10715
imp 10779 89
all 10780
imp 10781 89
+ 10720 5675
= 581 10783
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 10782 10788
imp 10789 89
imp 10778 10790
imp 10763 10791
* 261 581
s 10793
= 5735 10794
imp 10795 89
all 10796
imp 10797 89
* 1 10794
+ 10799 5733
= 752 10800
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
imp 10798 10805
imp 10806 89
imp 761 10807
imp 6427 10808
all 10809
spec 10810 5 1653
spec 10792 1 10811
mp 2945 10812 1653
all 10748
s 5732
= 174 10815
imp 10816 89
all 10817
imp 10818 89
imp 10819 795
all 10820
all 10821
= 727 3289
imp 10823 89
all 10824
imp 10825 89
imp 686 10778
imp 10826 10827
imp 10822 10828
s 6499
= 174 10830
imp 10831 89
all 10832
imp 10833 89
* 173 785
s 10835
= 7 10836
imp 10837 89
all 10838
imp 10839 89
* 1 10836
+ 10841 5
= 5674 10842
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
imp 10840 10847
imp 10848 89
imp 10849 761
imp 10834 10850
all 10851
all 10852
imp 10490 761
imp 10573 10854
imp 10853 10855
all 10856
* 173 5674
s 10858
= 7 10859
imp 10860 89
all 10861
imp 10862 89
* 1 10859
+ 10864 5
= 5732 10865
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
imp 10863 10870
imp 10871 89
imp 10872 794
imp 573 10873
all 10874
all 10875
imp 590 794
imp 802 10877
imp 10876 10878
all 10879
all 10880
* 173 5732
s 10882
= 7 10883
imp 10884 89
all 10885
imp 10886 89
* 1 10883
+ 10888 5
= 6499 10889
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
imp 10887 10894
imp 10895 89
= 5674 583
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
imp 580 10901
imp 10902 89
imp 10896 10903
imp 573 10904
all 10905
all 10906
= 752 705
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
imp 703 10912
imp 10913 89
imp 10914 10849
imp 802 10915
imp 10907 10916
all 10917
all 10918
all 10919
* 173 6499
s 10921
= 7 10922
imp 10923 89
all 10924
imp 10925 89
* 1 10922
+ 10927 5
= 6641 10928
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
imp 10926 10933
imp 10934 89
imp 10935 590
imp 573 10936
all 10937
all 10938
imp 809 10872
imp 802 10940
imp 10939 10941
all 10942
all 10943
all 10944
all 10945
= 6714 787
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
imp 784 10951
imp 10952 89
imp 10953 590
imp 573 10954
all 10955
all 10956
= 6499 583
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
imp 580 10962
imp 10963 89
imp 809 10964
imp 802 10965
imp 10957 10966
all 10967
all 10968
all 10969
all 10970
all 10971
spec 818 257 1653
spec 10972 132 10973
spec 10946 117 10974
spec 10920 17 10975
spec 10881 1431 10976
spec 10857 5 10977
spec 10829 1 10978
mp 10814 10979 1653
mp 3220 10980 1653
mp 256 10981 1653
mp 10490 10813 10982
mp 10703 10759 10983
intro 10984
= 25 752
imp 10986 89
all 10987
imp 10988 89
imp 7595 89
imp 10990 8053
imp 126 10991
spec 215 5 1653
spec 10992 581 10993
= 727 6
imp 10995 89
all 10996
imp 10997 89
imp 10998 126
spec 330 5 1653
spec 10999 581 11000
mp 3220 11001 1653
mp 10989 10994 11002
mp 10688 11003 1653
mp 2945 10985 11004
mp 1250 1653 11005
intro 11006
* 17 5674
s 11008
+ 11009 1
s 6
* 11011 132
s 11012
= 11010 11013
imp 11014 89
all 11015
imp 11016 89
* 1 11013
+ 11018 11008
= 257 11019
imp 11020 89
all 11021
imp 11022 89
imp 11023 89
imp 11017 11024
imp 11025 89
subst 3164 5 581 1653 3361
s 3289
* 11028 132
s 11029
= 5677 11030
imp 11031 89
all 11032
imp 11033 89
* 1 11030
+ 11035 5675
= 257 11036
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
imp 11034 11041
imp 11042 89
* 3216 117
s 11044
= 7 11045
imp 11046 89
all 11047
imp 11048 89
* 1 11045
+ 11050 5
= 132 11051
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
imp 11049 11056
imp 11057 89
+ 1431 1
= 11059 11045
imp 11060 89
all 11061
imp 11062 89
+ 11050 581
= 132 11064
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
imp 11063 11069
imp 11070 89
+ 3216 1
* 3289 132
s 11073
= 11072 11074
imp 11075 89
all 11076
imp 11077 89
* 1 11074
+ 11079 752
= 257 11080
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
imp 11078 11085
imp 11086 89
= 7 11074
imp 11088 89
all 11089
imp 11090 89
+ 11079 5
= 257 11092
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
imp 11091 11097
imp 11098 89
= 581 1
imp 11099 11100
imp 11087 11101
* 10569 257
s 11103
= 174 11104
imp 11105 89
all 11106
imp 11107 89
* 1 11104
+ 11109 17
= 574 11110
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
imp 11108 11115
imp 11116 89
= 7 11104
imp 11118 89
all 11119
imp 11120 89
+ 11109 5
= 574 11122
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
imp 11121 11127
imp 11128 89
imp 11129 109
imp 11117 11130
all 11131
= 174 10765
imp 11133 89
all 11134
imp 11135 89
+ 10770 17
= 581 11137
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
imp 11136 11142
imp 11143 89
imp 10778 109
imp 11144 11145
all 11146
all 11147
= 752 524
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
imp 522 11153
imp 11154 89
= 752 679
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
imp 678 11160
imp 11161 89
imp 11162 109
imp 11155 11163
all 11164
all 11165
all 11166
spec 692 117 1653
spec 11167 17 11168
spec 11148 581 11169
spec 11132 574 11170
spec 11102 1 11171
* 3216 257
s 11173
= 11059 11174
imp 11175 89
all 11176
imp 11177 89
* 1 11174
+ 11179 581
= 574 11180
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
imp 11178 11185
imp 11186 89
= 11072 3216
imp 11188 89
all 11189
imp 11190 89
+ 3289 1
= 11192 3289
imp 11193 89
all 11194
imp 11195 89
* 3289 574
s 11197
= 7 11198
imp 11199 89
all 11200
imp 11201 89
* 1 11198
+ 11203 5
= 581 11204
imp 11205 89
all 11206
imp 11207 89
imp 11208 89
imp 11202 11209
imp 11210 89
imp 11211 11099
imp 11196 11212
spec 10748 581 1653
spec 11213 574 11214
spec 97 1431 1653
mp 11191 11215 11216
mp 11187 11217 1653
mp 11071 11172 11218
= 174 487
imp 11220 89
all 11221
imp 11222 89
* 1 487
+ 11224 17
= 257 11225
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 11223 11230
imp 11231 89
subst 11232 5 581 1653 1653
mp 11058 11219 11233
subst 11043 574 1 11234 1653
subst 11026 581 5 11027 11235
mp 1250 1653 11236
intro 11237
mp 10688 11007 11238
intro 11239
dne 11240
intro 11241
intro 11242
gen 11243
gen 11244
mp 5636 1653 11245
mp 10465 11246 1653
intro 11247
mp 10468 10686 11248
intro 11249
mp 10471 10643 11250
intro 11251
mp 10641 10642 11252
intro 11253
intro 11254
mp 10494 1653 1653
intro 11256
intro 11257
mp 10496 1653 11258
intro 11259
dne 11260
mp 10494 11255 11261
intro 11262
mp 10465 1653 1653
intro 11264
intro 11265
mp 10496 1653 11266
intro 11267
dne 11268
mp 10465 11263 11269
intro 11270
mp 10497 11271 1653
mp 10607 1653 11272
intro 11273
gen 11274
mp 10499 1653 11275
intro 11276
dne 11277
mp 10568 1653 11278
intro 11279
gen 11280
mp 10502 10541 11281
intro 11282
dne 11283
intro 11284
mp 741 1653 1653
intro 11286
intro 11287
mp 840 1653 11288
intro 11289
dne 11290
mp 741 11285 11291
intro 11292
mp 838 1653 1653
intro 11294
intro 11295
mp 840 1653 11296
intro 11297
dne 11298
mp 838 11293 11299
intro 11300
mp 841 1653 1653
intro 11302
intro 11303
mp 843 1653 11304
intro 11305
dne 11306
mp 841 11301 11307
intro 11308
mp 843 1653 8298
intro 11310
dne 11311
mp 237 11309 11312
intro 11313
mp 844 11314 1653
mp 10477 1653 11315
intro 11316
gen 11317
mp 846 1653 11318
intro 11319
dne 11320
mp 5633 1653 11321
intro 11322
gen 11323
mp 849 1653 11324
intro 11325
dne 11326
intro 11327
gen 11328
gen 11329
gen 11330
mp 893 10450 11331
intro 11332
* 361 581
s 11334
= 7 11335
imp 11336 89
all 11337
imp 11338 89
* 1 11335
+ 11340 5
= 752 11341
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
imp 11339 11346
imp 11347 89
imp 11348 89
all 11349
imp 794 89
all 11351
imp 11352 89
= 5674 249
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
imp 247 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
all 11363
spec 398 574 1653
spec 11364 257 11365
spec 11353 5 11366
= 174 11335
imp 11368 89
all 11369
imp 11370 89
+ 11340 17
= 752 11372
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
imp 11371 11377
imp 11378 89
* 623 752
s 11380
= 7 11381
imp 11382 89
all 11383
imp 11384 89
* 1 11381
+ 11386 5
= 785 11387
imp 11388 89
all 11389
imp 11390 89
imp 11391 89
imp 11385 11392
imp 11393 89
* 623 574
s 11395
= 174 11396
imp 11397 89
all 11398
imp 11399 89
* 1 11396
+ 11401 17
= 581 11402
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
imp 11400 11407
imp 11408 89
= 7 11396
imp 11410 89
all 11411
imp 11412 89
+ 11401 5
= 581 11414
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 11413 11419
imp 11420 89
imp 11421 109
imp 11409 11422
* 625 581
s 11424
= 174 11425
imp 11426 89
all 11427
imp 11428 89
* 1 11425
+ 11430 17
= 752 11431
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
imp 11429 11436
imp 11437 89
= 7 11425
imp 11439 89
all 11440
imp 11441 89
+ 11430 5
= 752 11443
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
imp 11442 11448
imp 11449 89
imp 11450 109
imp 11438 11451
all 11452
* 361 752
s 11454
= 174 11455
imp 11456 89
all 11457
imp 11458 89
* 1 11455
+ 11460 17
= 785 11461
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 11459 11466
imp 11467 89
= 7 11455
imp 11469 89
all 11470
imp 11471 89
+ 11460 5
= 785 11473
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
imp 11472 11478
imp 11479 89
imp 11480 109
imp 11468 11481
all 11482
all 11483
= 5674 524
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
imp 522 11489
imp 11490 89
= 5674 679
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
imp 678 11496
imp 11497 89
imp 11498 109
imp 11491 11499
all 11500
all 11501
all 11502
spec 692 257 1653
spec 11503 132 11504
spec 11484 17 11505
spec 11453 1 11506
spec 11423 5 11507
= 727 132
imp 11509 89
all 11510
imp 11511 89
= 624 257
imp 11513 89
all 11514
imp 11515 89
imp 11394 11421
imp 11516 11517
imp 745 10850
all 11519
spec 11520 17 1653
spec 11518 1 11521
mp 11512 11522 1653
mp 11348 11523 1653
mp 7997 11508 11524
mp 8186 11525 1653
subst 11394 1 5 11526 1653
mp 11379 1653 11527
intro 11528
gen 11529
mp 11350 11367 11530
intro 11531
dne 11532
intro 11533
intro 11534
intro 11535
gen 11536
gen 11537
gen 11538
gen 11539
gen 11540
gen 11541
gen 11542
mp 819 11333 11543
intro 11544
imp 426 346
imp 307 11546
all 11547
+ 8884 1
= 11549 5
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
imp 11548 11554
imp 11555 89
imp 11556 89
imp 307 11557
imp 11558 89
imp 11559 89
all 11560
+ 1999 1
= 11562 5
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
imp 349 11567
imp 11568 89
imp 11569 89
imp 307 11570
imp 11571 89
imp 11572 89
all 11573
imp 11574 89
spec 359 118 1653
spec 11575 5 11576
imp 794 256
imp 1147 11578
all 11579
all 11580
imp 11581 89
imp 1217 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 761 712
imp 745 11591
all 11592
all 11593
imp 11594 89
all 11595
= 8 257
imp 11597 89
all 11598
imp 11599 89
imp 11600 346
imp 307 11601
all 11602
= 7254 5
imp 11604 89
all 11605
imp 11606 89
imp 794 712
imp 1147 11608
all 11609
all 11610
imp 11611 89
all 11612
imp 11613 89
imp 11607 11614
imp 11603 11615
imp 307 11616
= 8036 5
imp 11618 89
all 11619
imp 11620 89
imp 10849 712
imp 573 11622
all 11623
all 11624
imp 11625 89
all 11626
imp 11627 89
imp 11621 11628
imp 349 11629
imp 307 11630
all 11631
= 5732 583
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
imp 580 11637
imp 11638 89
imp 11639 712
imp 573 11640
all 11641
all 11642
imp 11643 89
all 11644
imp 11645 89
imp 8049 11646
imp 349 11647
imp 307 11648
all 11649
all 11650
spec 725 132 1653
spec 11651 117 11652
spec 11632 17 11653
spec 11617 1 11654
mp 307 11655 1653
mp 11548 11656 1653
= 6321 8884
imp 11658 89
all 11659
imp 11660 89
= 7254 1999
imp 11662 89
all 11663
imp 11664 89
imp 11566 11607
imp 11665 11666
= 8036 17
imp 11668 89
all 11669
imp 11670 89
imp 113 11621
imp 11671 11672
all 11673
spec 130 132 1653
spec 11674 7296 11675
spec 11667 1 11676
= 7296 7296
spec 11659 5 1653
refl 7296
law 11680
mp 11678 11679 11681
intro 11682
mp 11661 11677 11683
mp 11553 11684 1653
mp 10103 11657 11685
= 6969 2950
imp 11687 89
all 11688
imp 11689 89
+ 2955 257
= 17 11691
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
imp 11690 11696
imp 11697 89
imp 10849 256
imp 2945 11699
all 11700
all 11701
imp 11702 89
imp 11698 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
* 625 117
s 11712
= 624 11713
imp 11714 89
all 11715
imp 11716 89
* 1 11713
+ 11718 132
= 5 11719
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
imp 11717 11724
imp 11725 89
= 132 10483
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
imp 10481 11731
imp 11732 89
= 117 10483
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
imp 10481 11738
imp 11739 89
imp 11733 11740
imp 1147 11741
all 11742
all 11743
imp 11744 89
imp 11726 11745
imp 11746 89
imp 11747 89
all 11748
imp 11600 478
imp 307 11750
all 11751
= 8 574
imp 11753 89
all 11754
imp 11755 89
imp 11756 559
imp 307 11757
all 11758
* 851 132
s 11760
= 174 11761
imp 11762 89
all 11763
imp 11764 89
* 1 11761
+ 11766 17
= 5 11767
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
imp 11765 11772
imp 11773 89
= 257 583
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
imp 580 11779
imp 11780 89
imp 11781 597
imp 2945 11782
all 11783
all 11784
imp 11785 89
imp 11774 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
imp 342 11791
imp 11759 11792
imp 555 11793
imp 342 430
imp 307 11795
all 11796
= 5 8179
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
imp 8178 11802
imp 11803 89
= 574 754
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
imp 751 11809
imp 11810 89
= 117 754
imp 11812 89
all 11813
imp 11814 89
imp 11815 89
imp 751 11816
imp 11817 89
imp 11811 11818
imp 573 11819
all 11820
all 11821
imp 11822 89
imp 11804 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 426 11828
imp 11797 11829
imp 422 11830
all 11831
spec 613 1 1653
spec 612 5 11833
spec 11832 117 11834
spec 11794 17 11835
mp 303 11836 1653
mp 11752 11837 1653
= 11562 17
imp 11839 89
all 11840
imp 11841 89
= 118 1999
imp 11843 89
all 11844
imp 11845 89
+ 581 132
= 133 11847
imp 11848 89
all 11849
imp 11850 89
+ 11847 1
= 11852 5
imp 11853 89
all 11854
imp 11855 89
imp 11856 697
imp 11851 11857
imp 113 10103
imp 10034 11859
all 11860
spec 130 17 1653
spec 11861 8884 11862
spec 11858 5 11863
= 8934 8884
spec 11844 257 1653
spec 6363 257 6364
mp 11865 11866 11867
intro 11868
mp 11846 11864 11869
mp 11842 11870 1653
mp 122 11838 11871
imp 10872 256
imp 3258 11873
all 11874
all 11875
imp 11876 89
imp 6411 11877
imp 11878 89
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
spec 11883 1 1653
imp 794 11740
imp 1147 11887
all 11888
all 11889
imp 11890 89
imp 11726 11891
imp 11892 89
spec 11706 17 1653
mp 11726 1653 1653
= 257 10771
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
imp 10769 11900
imp 11901 89
= 132 10771
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
imp 10769 11907
imp 11908 89
imp 11902 11909
imp 8044 11910
= 257 754
imp 11912 89
all 11913
imp 11914 89
imp 11915 89
imp 751 11916
imp 11917 89
imp 11811 11918
imp 3258 11919
all 11920
spec 11921 5 1653
spec 11911 1 11922
mp 1147 11923 1653
* 361 785
s 11925
= 7 11926
imp 11927 89
all 11928
imp 11929 89
* 1 11926
+ 11931 5
= 5674 11932
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
imp 11930 11937
imp 11938 89
imp 11939 11902
imp 8044 11940
imp 10872 11811
imp 3258 11942
all 11943
spec 11944 5 1653
spec 11941 1 11945
mp 1147 11946 1653
mp 794 11947 1653
mp 11733 11924 11948
intro 11949
intro 11950
gen 11951
gen 11952
mp 11890 11895 11953
intro 11954
mp 11893 11894 11955
intro 11956
mp 11708 11886 11957
intro 11958
intro 11959
mp 11744 1653 1653
intro 11961
intro 11962
mp 11746 1653 11963
intro 11964
dne 11965
mp 11744 11960 11966
intro 11967
intro 11895
intro 11969
mp 11746 1653 11970
intro 11971
dne 11972
mp 11726 11968 11973
intro 11974
mp 11747 11975 1653
mp 11885 1653 11976
intro 11977
gen 11978
mp 11749 11872 11979
intro 11980
dne 11981
mp 11711 1653 11982
intro 11983
gen 11984
mp 11596 11686 11985
intro 11986
dne 11987
intro 11988
mp 11553 1653 1653
intro 11990
intro 11991
mp 11555 1653 11992
intro 11993
dne 11994
mp 11553 11989 11995
intro 11996
mp 11548 1653 1653
intro 11998
intro 11999
mp 11555 1653 12000
intro 12001
dne 12002
mp 11548 11997 12003
intro 12004
mp 11556 1653 1653
intro 12006
intro 12007
mp 11558 1653 12008
intro 12009
dne 12010
mp 11556 12005 12011
intro 12012
mp 307 1653 1653
intro 12014
intro 12015
mp 11558 1653 12016
intro 12017
dne 12018
mp 307 12013 12019
intro 12020
mp 11559 12021 1653
mp 11590 1653 12022
intro 12023
gen 12024
mp 11561 11577 12025
intro 12026
dne 12027
gen 12028
gen 12029
gen 12030
gen 12031
mp 778 11545 12032
intro 12033
= 174 132
imp 12035 89
all 12036
imp 12037 89
imp 761 11740
imp 12038 12039
all 12040
all 12041
imp 12042 89
all 12043
imp 12044 89
imp 342 12045
all 12046
= 25 17
imp 12048 89
all 12049
imp 12050 89
spec 12046 5 1653
spec 97 5 1653
mp 12051 12052 12053
intro 12054
= 174 623
imp 12056 89
all 12057
imp 12058 89
imp 12059 12039
all 12060
all 12061
imp 12062 89
all 12063
imp 12064 89
imp 485 12065
imp 12046 12066
all 12067
= 2 17
imp 12069 89
all 12070
imp 12071 89
imp 241 713
all 12073
all 12074
imp 12075 89
all 12076
imp 12077 89
imp 12072 12078
ind 12046
= 0 249
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
imp 247 12085
imp 12086 89
imp 10490 12087
imp 241 12088
all 12089
all 12090
spec 12076 0 1653
= 174 17
imp 12093 89
all 12094
imp 12095 89
spec 186 5 1653
= 727 0
imp 12098 89
all 12099
imp 12100 89
imp 102 8053
imp 12101 12102
spec 8066 0 8067
spec 12103 5 12104
mp 241 12105 1653
spec 102 5 1653
mp 12072 12106 12107
mp 12096 12097 12108
intro 12109
dne 12110
intro 12111
intro 12112
gen 12113
gen 12114
mp 12091 12092 12115
intro 12116
intro 12117
mp 12079 12080 12118
mp 342 1653 1653
= 174 625
imp 12121 89
all 12122
imp 12123 89
imp 794 597
imp 12124 12125
all 12126
all 12127
imp 12128 89
all 12129
imp 12130 89
imp 10778 89
all 12132
imp 761 89
all 12134
imp 12135 89
= 785 249
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
imp 247 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
all 12146
spec 398 257 1653
spec 12147 132 12148
spec 12136 5 12149
imp 10849 11818
imp 855 12151
all 12152
all 12153
imp 12154 89
all 12155
imp 12156 89
* 623 257
s 12158
= 174 12159
imp 12160 89
all 12161
imp 12162 89
* 1 12159
+ 12164 17
= 5 12165
imp 12166 89
all 12167
imp 12168 89
imp 12169 89
imp 12163 12170
imp 12171 89
imp 11918 11818
imp 745 12173
all 12174
all 12175
imp 12176 89
imp 12172 12177
imp 12178 89
imp 12179 89
all 12180
= 294 257
imp 12182 89
all 12183
imp 12184 89
= 59 574
imp 12186 89
all 12187
imp 12188 89
imp 11600 12189
imp 307 12190
all 12191
* 625 574
s 12193
= 174 12194
imp 12195 89
all 12196
imp 12197 89
* 1 12194
+ 12199 17
= 5 12200
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
imp 12198 12205
imp 12206 89
= 574 787
imp 12208 89
all 12209
imp 12210 89
imp 12211 89
imp 784 12212
imp 12213 89
= 117 787
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
imp 784 12219
imp 12220 89
imp 12214 12221
imp 1147 12222
all 12223
all 12224
imp 12225 89
imp 12207 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
imp 11600 12231
imp 12192 12232
imp 12185 12233
= 294 574
imp 12235 89
all 12236
imp 12237 89
= 59 581
imp 12239 89
all 12240
imp 12241 89
imp 342 12242
imp 307 12243
all 12244
= 5 11372
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
imp 11371 12250
imp 12251 89
= 581 10842
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
imp 10840 12257
imp 12258 89
= 117 10842
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
imp 10840 12264
imp 12265 89
imp 12259 12266
imp 573 12267
all 12268
all 12269
imp 12270 89
imp 12252 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
imp 11756 12276
imp 12245 12277
imp 12238 12278
all 12279
= 752 583
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
imp 580 12285
imp 12286 89
imp 12287 597
imp 573 12288
all 12289
all 12290
imp 12291 89
imp 569 12292
imp 12293 89
imp 12294 89
all 12295
imp 12296 89
imp 342 12297
imp 562 12298
imp 555 12299
all 12300
all 12301
spec 613 5 1653
spec 12302 117 12303
spec 12280 17 12304
spec 12234 1 12305
mp 422 12306 1653
= 8 581
imp 12308 89
all 12309
imp 12310 89
imp 12311 12189
imp 307 12312
spec 12313 1 1653
mp 307 12314 1653
= 133 574
imp 12316 89
all 12317
imp 12318 89
= 25 257
imp 12320 89
all 12321
imp 12322 89
imp 10103 113
imp 12323 12324
spec 130 1 1653
spec 129 117 12326
spec 12325 257 12327
mp 426 12328 1653
mp 12319 12329 1653
mp 11756 12315 12330
intro 12331
intro 12332
gen 12333
mp 433 12307 12334
= 8036 132
imp 12336 89
all 12337
imp 12338 89
imp 8049 113
imp 10989 12340
spec 129 574 12326
spec 12341 117 12342
* 623 581
s 12344
= 7 12345
imp 12346 89
all 12347
imp 12348 89
* 1 12345
+ 12350 5
= 752 12351
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
imp 12349 12356
imp 12357 89
= 8 752
imp 12359 89
all 12360
imp 12361 89
imp 12358 12362
= 8 785
imp 12364 89
all 12365
imp 12366 89
imp 794 12367
all 12368
= 8 5674
imp 12370 89
all 12371
imp 12372 89
imp 11360 12373
all 12374
all 12375
spec 618 574 1653
spec 12376 257 12377
spec 12369 17 12378
spec 12363 1 12379
mp 10778 12380 1653
mp 12311 12343 12381
mp 12339 12382 1653
mp 426 12335 12383
imp 10872 12221
imp 1435 12385
all 12386
all 12387
imp 12388 89
all 12389
imp 12390 89
spec 12389 1 1653
= 5 257
imp 12393 89
= 727 581
imp 12395 89
all 12396
imp 12397 89
= 574 11473
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
imp 11472 12403
imp 12404 89
= 132 11473
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
imp 11472 12410
imp 12411 89
imp 12405 12412
imp 12398 12413
= 257 10842
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
imp 10840 12419
imp 12420 89
imp 12259 12421
imp 2945 12422
all 12423
spec 12424 5 1653
spec 12414 1 12425
mp 745 12426 1653
* 361 5674
s 12428
= 7 12429
imp 12430 89
all 12431
imp 12432 89
* 1 12429
+ 12434 5
= 5732 12435
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
imp 12433 12440
imp 12441 89
imp 12442 12405
imp 12398 12443
imp 10896 12259
imp 2945 12445
all 12446
spec 12447 5 1653
spec 12444 1 12448
mp 745 12449 1653
mp 10849 12450 1653
mp 11918 12427 12451
intro 12452
= 25 574
imp 12454 89
all 12455
imp 12456 89
spec 10992 257 10993
spec 10999 257 11000
mp 855 12459 1653
mp 12457 12458 12460
mp 12394 12461 1653
mp 745 12453 12462
mp 11818 1653 12463
intro 12464
* 6 752
s 12466
= 174 12467
imp 12468 89
all 12469
imp 12470 89
* 1 12467
+ 12472 17
= 132 12473
imp 12474 89
all 12475
imp 12476 89
imp 12477 89
imp 12471 12478
imp 12479 89
subst 3164 5 257 1653 3361
* 851 785
s 12482
= 7 12483
imp 12484 89
all 12485
imp 12486 89
* 1 12483
+ 12488 5
= 5674 12489
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
imp 12487 12494
imp 12495 89
* 1431 752
s 12497
= 7 12498
imp 12499 89
all 12500
imp 12501 89
* 1 12498
+ 12503 5
= 132 12504
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
imp 12502 12509
imp 12510 89
= 624 12483
imp 12512 89
all 12513
imp 12514 89
+ 12488 132
= 5674 12516
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
imp 12515 12521
imp 12522 89
* 1431 5674
s 12524
= 6969 12525
imp 12526 89
all 12527
imp 12528 89
* 1 12525
+ 12530 257
= 5732 12531
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
imp 12529 12536
imp 12537 89
= 7 12525
imp 12539 89
all 12540
imp 12541 89
+ 12530 5
= 5732 12543
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
imp 12542 12548
imp 12549 89
imp 12550 7683
imp 12538 12551
* 3216 5732
s 12553
= 174 12554
imp 12555 89
all 12556
imp 12557 89
* 1 12554
+ 12559 17
= 6499 12560
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
imp 12558 12565
imp 12566 89
= 7 12554
imp 12568 89
all 12569
imp 12570 89
+ 12559 5
= 6499 12572
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
imp 12571 12577
imp 12578 89
imp 12579 109
imp 12567 12580
all 12581
* 361 6499
s 12583
= 174 12584
imp 12585 89
all 12586
imp 12587 89
* 1 12584
+ 12589 17
= 6641 12590
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
imp 12588 12595
imp 12596 89
= 7 12584
imp 12598 89
all 12599
imp 12600 89
+ 12589 5
= 6641 12602
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
imp 12601 12607
imp 12608 89
imp 12609 109
imp 12597 12610
all 12611
all 12612
= 6714 524
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
imp 522 12618
imp 12619 89
= 6714 679
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
imp 678 12625
imp 12626 89
imp 12627 109
imp 12620 12628
all 12629
all 12630
all 12631
spec 692 785 1653
spec 12632 752 12633
spec 12613 257 12634
spec 12582 117 12635
spec 12552 1 12636
mp 12523 12637 1653
mp 12496 12638 1653
subst 12511 117 1 12639 1653
intro 12640
* 6 5674
s 12642
= 174 12643
imp 12644 89
all 12645
imp 12646 89
* 1 12643
+ 12648 17
= 5732 12649
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
imp 12647 12654
imp 12655 89
= 1 574
refl 257
law 12658
subst 12657 257 5 12481 12659
subst 12656 5 257 12660 1653
mp 12496 12641 12661
subst 12480 257 5 12481 12662
mp 11818 1653 12663
intro 12664
mp 12394 12465 12665
intro 12666
dne 12667
intro 12668
intro 12669
gen 12670
gen 12671
mp 12154 12392 12672
intro 12673
intro 12674
mp 12176 1653 1653
intro 12676
intro 12677
mp 12178 1653 12678
intro 12679
dne 12680
mp 12176 12675 12681
intro 12682
mp 12172 1653 1653
intro 12684
intro 12685
mp 12178 1653 12686
intro 12687
dne 12688
mp 12172 12683 12689
intro 12690
mp 12179 12691 1653
mp 12391 1653 12692
intro 12693
gen 12694
mp 12181 12384 12695
intro 12696
dne 12697
mp 12157 1653 12698
intro 12699
gen 12700
mp 12133 12150 12701
intro 12702
dne 12703
mp 12131 1653 12704
intro 12705
gen 12706
mp 12044 12120 12707
intro 12708
dne 12709
intro 12710
= 25 173
imp 12712 89
all 12713
imp 12714 89
imp 191 113
imp 12715 12716
spec 129 198 12326
spec 12717 17 12718
spec 107 1 1653
mp 107 12719 12720
mp 485 12721 1653
mp 342 12711 12722
intro 12723
intro 12724
gen 12725
mp 12068 12119 12726
mp 12047 12055 12727
intro 12728
intro 12729
intro 12730
gen 12731
gen 12732
gen 12733
gen 12734
mp 726 12034 12735
intro 12736
+ 532 5
= 12738 257
imp 12739 89
all 12740
imp 12741 89
imp 12742 89
imp 678 12743
imp 12744 89
+ 532 17
= 12746 257
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
imp 522 12751
imp 12752 89
= 727 12159
imp 12754 89
all 12755
imp 12756 89
* 12159 1
+ 12758 117
= 12759 574
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
imp 12757 12764
imp 12765 89
= 7 12159
imp 12767 89
all 12768
imp 12769 89
+ 12758 5
= 12771 574
imp 12772 89
all 12773
imp 12774 89
imp 12775 89
imp 12770 12776
imp 12777 89
imp 12778 7595
imp 12766 12779
* 12194 1
+ 12781 17
= 12782 581
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
imp 12198 12787
imp 12788 89
= 7 12194
imp 12790 89
all 12791
imp 12792 89
+ 12781 5
= 12794 581
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
imp 12793 12799
imp 12800 89
imp 12801 109
imp 12789 12802
all 12803
= 649 752
imp 12805 89
all 12806
imp 12807 89
imp 12808 89
imp 648 12809
imp 12810 89
= 367 752
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
imp 365 12816
imp 12817 89
imp 12818 109
imp 12811 12819
all 12820
all 12821
spec 668 132 1653
spec 12822 242 12823
spec 12804 5 12824
spec 12780 1 12825
+ 12164 5
= 574 12827
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
imp 12770 12832
imp 12833 89
imp 12834 12778
* 576 1
+ 12836 5
= 12837 581
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
imp 580 12842
imp 12843 89
imp 590 12844
all 12845
= 752 249
imp 12847 89
all 12848
imp 12849 89
imp 12850 89
imp 247 12851
imp 12852 89
= 381 752
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
imp 247 12858
imp 12859 89
imp 12853 12860
all 12861
all 12862
spec 673 132 1653
spec 12863 117 12864
spec 12846 17 12865
spec 12835 5 12866
mp 531 12867 1653
mp 12753 12826 12868
spec 12835 1 12866
mp 686 12870 1653
mp 12745 12869 12871
intro 12872
intro 12873
gen 12874
gen 12875
gen 12876
gen 12877
gen 12878
mp 693 12737 12879
intro 12880
mp 247 1653 1653
intro 12882
intro 12883
mp 255 1653 12884
intro 12885
dne 12886
mp 247 1653 12887
mp 253 1653 1653
intro 12889
intro 12890
mp 255 1653 12891
intro 12892
dne 12893
spec 12748 1 1653
* 490 5
+ 12896 17
= 12897 1
= 1 257
refl 132
law 12900
subst 12899 132 249 1653 12901
= 12897 42
= 532 523
spec 66 243 1653
spec 12904 1 12905
refl 381
law 12907
subst 12903 380 248 12906 12908
subst 12898 249 132 12902 12909
mp 382 12895 12910
intro 12911
mp 12750 1653 12912
intro 12913
gen 12914
mp 252 12894 12915
intro 12916
dne 12917
mp 385 12888 12918
intro 12919
intro 12920
gen 12921
gen 12922
gen 12923
gen 12924
mp 674 12881 12925
intro 12926
imp 635 89
all 12928
+ 630 17
= 631 12930
= 8596 6362
= 132 117
imp 12932 12933
= 6322 13
= 257 5
imp 12935 12936
all 12937
spec 46 117 1653
spec 12938 17 12939
spec 12934 630 12940
+ 7855 132
= 12942 1
= 574 1
* 625 1
+ 12945 117
+ 7855 117
= 12946 12947
imp 342 7595
imp 126 12949
spec 219 5 1653
spec 12950 1 12951
= 727 625
imp 12953 89
all 12954
imp 12955 89
= 624 851
imp 12957 89
all 12958
imp 12959 89
+ 1167 117
= 12961 574
+ 12945 132
= 12963 574
imp 12964 209
imp 12962 12965
imp 12960 12966
= 6969 1431
imp 12968 89
all 12969
imp 12970 89
+ 2949 132
= 12972 581
* 851 1
+ 12974 257
= 12975 581
imp 12976 209
imp 12973 12977
imp 12971 12978
all 12979
= 6399 3216
imp 12981 89
all 12982
imp 12983 89
+ 3262 257
= 12985 752
* 1431 1
+ 12987 17
= 12988 752
imp 12989 209
imp 12986 12990
imp 12984 12991
all 12992
all 12993
= 624 3289
imp 12995 89
all 12996
imp 12997 89
+ 6431 117
= 12999 785
* 3216 1
+ 13001 17
= 13002 785
imp 13003 209
imp 13000 13004
imp 12998 13005
all 13006
all 13007
all 13008
= 631 5674
= 634 5674
imp 13011 209
imp 13010 13012
imp 629 13013
all 13014
all 13015
all 13016
all 13017
spec 643 257 1653
spec 13018 132 13019
spec 13009 17 13020
spec 12994 117 13021
spec 12980 1 13022
spec 12967 5 13023
mp 12956 13024 1653
mp 635 13025 1653
mp 632 13026 1653
mp 113 12952 13027
= 6969 851
imp 13029 89
all 13030
imp 13031 89
= 12942 574
= 12946 574
imp 13034 342
imp 13033 13035
imp 13032 13036
= 6399 1431
imp 13038 89
all 13039
imp 13040 89
+ 2949 257
= 13042 581
+ 12974 132
= 13044 581
imp 13045 209
imp 13043 13046
imp 13041 13047
all 13048
= 11059 3216
imp 13050 89
all 13051
imp 13052 89
+ 3262 574
= 13054 752
imp 13055 12990
imp 13053 13056
all 13057
all 13058
spec 13009 117 13020
spec 13059 17 13060
spec 13049 5 13061
spec 13037 1 13062
mp 629 13063 1653
mp 632 13064 1653
mp 635 13065 1653
mp 209 13028 13066
subst 3164 5 1 13067 3361
subst 3130 1 5 13068 3136
refl 12930
law 13070
subst 12948 5 1 13069 13071
= 1 12961
refl 634
law 13074
subst 13073 634 257 1653 13075
subst 12944 634 12930 13072 13076
subst 12943 257 12930 13077 1653
mp 12931 12941 13078
mp 7682 1653 13079
intro 13080
gen 13081
mp 12929 1653 13082
intro 13083
dne 13084
mp 37 1653 13085
intro 13086
gen 13087
mp 652 1653 13088
intro 13089
dne 13090
intro 13091
mp 660 1653 1653
intro 13093
intro 13094
mp 662 1653 13095
intro 13096
dne 13097
mp 660 13092 13098
intro 13099
mp 365 1653 1653
intro 13101
intro 13102
mp 662 1653 13103
intro 13104
dne 13105
mp 365 13100 13106
intro 13107
mp 663 13108 1653
intro 13109
mp 653 1653 1653
intro 13111
intro 13112
mp 655 1653 13113
intro 13114
dne 13115
mp 653 13110 13116
intro 13117
mp 648 1653 1653
intro 13119
intro 13120
mp 655 1653 13121
intro 13122
dne 13123
mp 648 13118 13124
intro 13125
mp 656 13126 1653
intro 13127
intro 13128
gen 13129
gen 13130
gen 13131
gen 13132
mp 669 12927 13133
intro 13134
s 12942
+ 13136 1
= 13137 12942
imp 13138 89
all 13139
imp 13140 89
spec 186 631 1653
+ 12961 1
= 13143 12942
imp 13144 89
all 13145
imp 13146 89
= 13137 12961
imp 13148 89
all 13149
imp 13150 89
+ 8224 257
s 13152
+ 13153 1
* 851 17
+ 13155 132
= 13154 13156
imp 13157 89
all 13158
imp 13159 89
+ 13156 1
= 13161 5
imp 13162 89
all 13163
imp 13164 89
= 13154 5
imp 13166 89
all 13167
imp 13168 89
imp 13165 13169
imp 13160 13170
* 1431 132
+ 13172 574
s 13173
+ 13174 1
= 13175 17
imp 13176 89
all 13177
imp 13178 89
= 13175 5
imp 13180 89
all 13181
imp 13182 89
imp 113 13183
imp 13179 13184
all 13185
s 631
spec 130 13187 1653
spec 13186 634 13188
spec 13171 631 13189
+ 7855 625
+ 13191 1
= 13192 12961
imp 13193 89
all 13194
imp 13195 89
= 13137 13191
imp 13197 89
all 13198
imp 13199 89
+ 8224 851
= 13154 13201
imp 13202 89
all 13203
imp 13204 89
+ 13201 1
= 13206 5
imp 13207 89
all 13208
imp 13209 89
imp 13210 13169
imp 13205 13211
+ 630 623
spec 13186 13213 13188
spec 13212 634 13214
+ 7855 623
+ 13216 1
= 13217 13191
imp 13218 89
all 13219
imp 13220 89
= 13137 13216
imp 13222 89
all 13223
imp 13224 89
+ 8224 625
= 13154 13226
imp 13227 89
all 13228
imp 13229 89
+ 13226 1
= 13231 5
imp 13232 89
all 13233
imp 13234 89
imp 13235 13169
imp 13230 13236
+ 630 361
spec 13186 13238 13188
spec 13237 13213 13239
= 13187 13238
= 13136 1
imp 13242 13169
spec 115 13187 1653
spec 13243 13238 13244
= 1 13216
addS 630 117
law 13247
refl 13238
law 13249
subst 13246 13238 13187 13248 13250
mp 13241 13245 13251
mp 13225 13240 13252
+ 7855 1
= 13254 7855
imp 13255 89
all 13256
imp 13257 89
+ 8224 1
= 13259 8224
imp 13260 89
all 13261
imp 13262 89
= 6969 5
imp 13264 89
all 13265
imp 13266 89
+ 8224 5
= 13231 13268
imp 13269 89
all 13270
imp 13271 89
imp 13267 13272
imp 13263 13273
+ 13172 1
= 13275 13172
imp 13276 89
all 13277
imp 13278 89
+ 13172 17
+ 13280 1
+ 13172 5
= 13281 13282
imp 13283 89
all 13284
imp 13285 89
imp 113 13286
imp 13279 13287
all 13288
+ 11173 1
= 13290 117
imp 13291 89
all 13292
imp 13293 89
+ 11173 17
+ 13295 1
= 13296 140
imp 13297 89
all 13298
imp 13299 89
imp 113 13300
imp 13294 13301
all 13302
all 13303
spec 149 630 1653
spec 13304 630 13305
spec 13289 361 13306
spec 13274 623 13307
spec 97 630 1653
mp 13258 13308 13309
mp 629 13310 1653
mp 13221 13253 13311
mp 13200 13215 13312
+ 1167 1
= 13314 12961
imp 13315 89
all 13316
imp 13317 89
= 13192 1167
imp 13319 89
all 13320
imp 13321 89
= 13206 13155
imp 13323 89
all 13324
imp 13325 89
+ 13155 1
= 13327 5
imp 13328 89
all 13329
imp 13330 89
imp 13331 13210
imp 13326 13332
+ 13172 1431
+ 13334 1
= 13335 17
imp 13336 89
all 13337
imp 13338 89
= 13335 5
imp 13340 89
all 13341
imp 13342 89
imp 113 13343
imp 13339 13344
all 13345
spec 130 13213 1653
spec 13346 633 13347
spec 13333 634 13348
* 625 173
+ 13350 1
= 13351 1167
imp 13352 89
all 13353
imp 13354 89
= 13192 13350
imp 13356 89
all 13357
imp 13358 89
* 851 361
= 13206 13360
imp 13361 89
all 13362
imp 13363 89
+ 13360 1
= 13365 5
imp 13366 89
all 13367
imp 13368 89
imp 13369 13210
imp 13364 13370
* 623 6
spec 13346 13372 13347
spec 13371 633 13373
= 13213 13372
= 13191 1
imp 13376 13210
spec 115 13213 1653
spec 13377 13372 13378
= 1 13350
mulS 623 5
law 13381
refl 13372
law 13383
subst 13380 13372 13213 13382 13384
mp 13375 13379 13385
mp 13359 13374 13386
= 13365 2949
imp 13388 89
all 13389
imp 13390 89
imp 8053 13391
imp 8223 13392
= 11059 1431
imp 13394 89
all 13395
imp 13396 89
* 1431 17
+ 13398 1
= 13399 3262
imp 13400 89
all 13401
imp 13402 89
imp 113 13403
imp 13397 13404
all 13405
= 11072 117
imp 13407 89
all 13408
imp 13409 89
* 3216 17
+ 13411 1
= 13412 153
imp 13413 89
all 13414
imp 13415 89
imp 113 13416
imp 13410 13417
all 13418
all 13419
spec 162 623 1653
spec 13420 623 13421
spec 13406 6 13422
spec 13393 1 13423
mp 8219 13424 8257
mp 191 13425 1653
mp 13355 13387 13426
mp 13322 13349 13427
= 634 634
spec 13316 17 1653
mp 13429 13430 13075
intro 13431
mp 13318 13428 13432
mp 13196 13313 13433
mp 13151 13190 13434
= 634 631
= 12961 1
imp 13437 13165
spec 115 634 1653
spec 13438 631 13439
= 1 12942
refl 631
law 13442
subst 13441 631 257 1653 13443
subst 13437 257 631 13444 1653
mp 13436 13440 13445
mp 13147 13435 13446
mp 13141 13142 13447
intro 13448
imp 209 89
spec 621 1 1653
spec 620 5 13451
mp 13450 13452 1653
mp 191 13449 13453
intro 13454
dne 13455
intro 13456
intro 13457
intro 13458
gen 13459
gen 13460
gen 13461
gen 13462
gen 13463
gen 13464
mp 644 13135 13465
intro 13466
imp 3130 89
spec 215 1 1653
spec 214 5 13469
mp 209 13470 10255
imp 7595 126
spec 115 5 1653
spec 13472 1 13473
subst 3130 1 5 1653 3136
mp 109 13474 13475
mp 113 1653 13476
intro 13477
mp 13468 13471 13478
intro 13479
gen 13480
gen 13481
mp 622 13467 13482
intro 13483
+ 5 248
= 13485 132
spec 12321 248 1653
* 5 490
+ 17 13488
= 13489 1
spec 9977 248 9978
subst 13490 249 132 12902 13491
mp 13486 13487 13492
intro 13493
mp 12323 1653 13494
intro 13495
gen 13496
mp 252 12894 13497
intro 13498
dne 13499
intro 13500
gen 13501
gen 13502
gen 13503
gen 13504
mp 619 13484 13505
intro 13506
= 7 132
imp 13508 89
all 13509
imp 13510 89
* 6 257
s 13512
* 13513 1
* 12159 17
s 13515
= 13514 13516
imp 13517 89
all 13518
imp 13519 89
imp 13511 13520
all 13521
imp 13522 89
all 13523
imp 209 430
imp 307 13525
all 13526
* 6 574
s 13528
* 13529 1
* 10765 17
s 13531
= 13530 13532
imp 13533 89
all 13534
imp 13535 89
imp 485 13536
all 13537
imp 13538 89
all 13539
imp 13540 89
imp 13527 13541
imp 422 13542
spec 504 17 1653
spec 13543 5 13544
mp 555 13545 1653
mp 562 13546 1653
+ 12164 117
= 5 13548
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
imp 12757 13553
imp 13554 89
imp 761 11818
imp 745 13556
all 13557
all 13558
imp 13559 89
imp 13555 13560
imp 13561 89
imp 13562 89
all 13563
imp 13564 89
s 12896
* 489 257
+ 13567 17
* 13566 13568
+ 257 13569
= 13570 524
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
imp 522 13575
imp 13576 89
* 12194 117
s 13578
* 12193 581
+ 13580 132
* 13579 13581
+ 581 13582
= 13583 583
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
imp 580 13588
imp 13589 89
imp 590 13590
imp 573 13591
all 13592
all 13593
imp 13594 89
imp 13577 13595
imp 13596 89
s 380
* 242 132
+ 13599 5
* 13598 13600
+ 132 13601
spec 13563 13602 1653
= 25 489
imp 13604 89
all 13605
imp 13606 89
imp 126 10998
spec 180 5 1653
spec 13608 242 13609
= 133 489
imp 13611 89
all 13612
imp 13613 89
= 25 132
imp 13615 89
all 13616
imp 13617 89
= 118 257
imp 13619 89
all 13620
imp 13621 89
imp 10103 126
imp 13622 13623
= 133 17
imp 13625 89
all 13626
imp 13627 89
imp 113 697
imp 13628 13629
all 13630
spec 130 5 1653
spec 13631 117 13632
spec 13624 242 13633
mp 13618 13634 1653
+ 10664 1
= 13636 489
imp 13637 89
all 13638
imp 13639 89
= 133 10664
imp 13641 89
all 13642
imp 13643 89
* 51 257
= 6321 13645
imp 13646 89
all 13647
imp 13648 89
+ 13645 1
= 13650 5
imp 13651 89
all 13652
imp 13653 89
imp 13654 10103
imp 13649 13655
= 7254 17
imp 13657 89
all 13658
imp 13659 89
imp 113 11607
imp 13660 13661
all 13662
spec 130 117 1653
spec 13663 2164 13664
spec 13656 242 13665
= 117 2164
spec 10124 2164 10125
= 1 10664
spec 56 117 1653
refl 2164
law 13671
subst 13669 2164 117 13670 13672
mp 13667 13668 13673
mp 13644 13666 13674
= 133 132
imp 13676 89
all 13677
imp 13678 89
= 294 361
imp 13680 89
all 13681
imp 13682 89
= 294 623
imp 13684 89
all 13685
imp 13686 89
= 13650 630
imp 13688 89
all 13689
imp 13690 89
imp 10103 13691
imp 13687 13692
= 294 625
imp 13694 89
all 13695
imp 13696 89
+ 2042 1
= 13698 1167
imp 13699 89
all 13700
imp 13701 89
imp 113 13702
imp 13697 13703
all 13704
= 13698 153
imp 13706 89
all 13707
imp 13708 89
imp 113 13709
imp 555 13710
all 13711
all 13712
spec 162 51 1653
spec 13713 173 13714
spec 13705 117 13715
spec 13693 117 13716
spec 298 17 1653
mp 13683 13717 13718
spec 97 117 1653
mp 13679 13719 13720
mp 13640 13675 13721
mp 13614 13635 13722
mp 13607 13610 13723
mp 522 1653 13724
* 1 13600
+ 13726 132
* 13727 243
+ 13728 5
= 13602 13729
spec 13572 13727 1653
s 532
* 13732 13568
+ 257 13733
* 1 13568
+ 13735 257
* 13736 490
+ 13737 17
= 13734 13738
s 12758
* 12158 574
+ 13741 5
* 13740 13742
+ 574 13743
* 1 13742
+ 13745 574
* 13746 12159
+ 13747 5
= 13744 13748
all 13749
s 12781
* 12193 17
+ 13752 5
* 13751 13753
+ 17 13754
* 1 13753
+ 13756 17
* 13757 12194
+ 13758 5
= 13755 13759
all 13760
all 13761
spec 517 242 1653
spec 13762 132 13763
spec 13750 5 13764
spec 13739 1 13765
mp 13730 13731 13766
intro 13767
mp 13574 13725 13768
intro 13769
mp 13577 1653 13770
= 12836 13582
imp 13772 89
all 13773
imp 13774 89
* 11335 1
= 13776 5
imp 13777 89
all 13778
imp 13779 89
+ 752 5
= 13781 11372
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
imp 11371 13786
imp 13787 89
imp 13780 13788
imp 11379 13789
+ 13741 117
* 13516 13791
= 174 11381
imp 13793 89
all 13794
imp 13795 89
+ 11386 17
= 785 13797
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
imp 13796 13802
imp 13803 89
* 11381 1
= 13805 5
imp 13806 89
all 13807
imp 13808 89
+ 785 5
= 13810 13797
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
imp 13796 13815
imp 13816 89
imp 13809 13817
imp 13804 13818
all 13819
= 174 11926
imp 13821 89
all 13822
imp 13823 89
+ 11931 17
= 5674 13825
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 13824 13830
imp 13831 89
* 11926 1
= 13833 5
imp 13834 89
all 13835
imp 13836 89
+ 5674 5
= 13838 13825
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
imp 13824 13843
imp 13844 89
imp 13837 13845
imp 13832 13846
all 13847
all 13848
= 5732 524
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
imp 522 13854
imp 13855 89
+ 5732 5
= 13857 524
imp 13858 89
all 13859
imp 13860 89
imp 13861 89
imp 522 13862
imp 13863 89
imp 536 13864
imp 13856 13865
all 13866
all 13867
all 13868
spec 550 574 1653
spec 13869 257 13870
spec 13849 5 13871
spec 13820 1 13872
spec 13790 13792 13873
mp 590 13874 1653
= 12836 13579
imp 13876 89
all 13877
imp 13878 89
* 851 581
s 13880
* 13881 132
s 13882
= 13776 13883
imp 13884 89
all 13885
imp 13886 89
* 13883 5
= 13776 13888
imp 13889 89
all 13890
imp 13891 89
imp 13887 13892
= 13805 17
imp 13894 89
all 13895
imp 13896 89
= 13805 69
imp 13898 89
all 13899
imp 13900 89
imp 13897 13901
all 13902
spec 327 13513 1653
spec 13903 13516 13904
spec 13893 13791 13905
= 7 574
imp 13907 89
all 13908
imp 13909 89
* 6 581
s 13911
* 13912 1
= 13913 13883
imp 13914 89
all 13915
imp 13916 89
imp 13910 13917
spec 13918 5 1653
mp 573 13919 1653
mp 13879 13906 13920
mp 13775 13875 13921
intro 13922
intro 13923
gen 13924
gen 13925
mp 13594 13771 13926
intro 13927
mp 13597 13603 13928
intro 13929
mp 13565 1653 13930
intro 13931
gen 13932
mp 13524 13547 13933
intro 13934
dne 13935
intro 13936
intro 13937
intro 13938
gen 13939
gen 13940
gen 13941
gen 13942
mp 614 13507 13943
intro 13944
mp 522 1653 1653
intro 13946
intro 13947
mp 530 1653 13948
intro 13949
dne 13950
mp 522 1653 13951
mp 528 1653 1653
intro 13953
intro 13954
mp 530 1653 13955
intro 13956
dne 13957
= 8882 13548
imp 13959 89
all 13960
imp 13961 89
= 12758 17
imp 13963 89
all 13964
+ 581 117
+ 12199 132
= 13966 13967
imp 13968 89
all 13969
imp 13970 89
* 8 12159
+ 13972 117
= 8882 13973
spec 13969 8 1653
* 18 12194
+ 13976 132
= 6362 13977
* 5 12159
+ 13979 117
= 1 581
refl 574
law 13982
subst 13981 574 13980 1653 13983
* 17 12194
+ 13985 132
+ 13986 1
= 13987 13977
* 12194 5
= 1 13989
refl 12758
law 13991
subst 13990 12758 17 1653 13992
subst 7686 17 12758 13993 7694
+ 13986 13989
= 13995 1
* 1 9152
* 5 9152
+ 258 117
+ 13998 13999
+ 5 14000
+ 6189 14001
+ 13997 14002
+ 1 14003
= 1 13977
= 13977 1
+ 13998 258
+ 5 14007
+ 6189 14008
+ 13997 14009
+ 1 14010
+ 14011 117
* 257 574
* 5 14013
* 17 14013
+ 14015 7684
+ 17 14016
+ 1073 14017
+ 14014 14018
+ 5 14019
+ 14020 132
= 14021 1
+ 14010 117
+ 1 14023
+ 14019 132
+ 5 14025
= 14026 8
= 14025 1
+ 14009 117
+ 13997 14029
+ 14018 132
+ 14014 14031
+ 14014 1
= 14032 14033
= 14031 1
+ 14008 117
+ 6189 14036
+ 14017 132
+ 1073 14038
= 14039 8995
= 14038 1
+ 14007 117
+ 5 14042
+ 14016 132
+ 17 14044
= 14045 25
+ 14016 1
+ 14015 9067
= 14047 14048
* 574 581
* 117 14050
+ 14051 5
+ 14052 1
+ 14051 8
= 14053 14054
all 14055
spec 23 13998 1653
spec 14056 258 14057
spec 14049 117 14058
refl 14043
law 14060
subst 14046 14042 14000 14059 14061
+ 14017 1
+ 17 14047
= 14063 14064
+ 117 8
= 164 14066
all 14067
spec 23 5 1653
spec 14068 14007 14069
spec 14065 117 14070
subst 14041 14043 14001 14062 14071
refl 14037
law 14073
subst 14040 14036 14001 14072 14074
+ 14018 1
+ 1073 14063
= 14076 14077
spec 9044 14008 9045
spec 14078 117 14079
subst 14035 14037 14002 14075 14080
refl 14030
law 14082
subst 14034 14029 14002 14081 14083
+ 14019 1
+ 14014 14076
= 14085 14086
* 17 14050
+ 14088 5
+ 14089 1
+ 14088 8
= 14090 14091
all 14092
spec 23 13997 1653
spec 14093 14009 14094
spec 14087 117 14095
subst 14028 14030 14003 14084 14096
refl 14024
law 14098
subst 14027 14023 14003 14097 14099
+ 14020 1
+ 5 14085
= 14101 14102
spec 23 1 1653
spec 22 14010 14104
spec 14103 117 14105
subst 14022 14024 14004 14100 14106
= 13977 8596
= 13976 1
+ 9152 257
+ 51 14110
* 13 14111
+ 14013 574
+ 51 14113
* 9943 14114
= 14115 1
+ 13997 6189
+ 1 14117
+ 14118 14008
+ 14014 1073
+ 5 14120
+ 14121 14017
= 14122 1
+ 14117 14008
+ 1 14124
+ 14120 14017
+ 5 14126
= 14127 8
+ 14120 1
+ 14014 8995
= 14129 14130
spec 14093 6189 14094
spec 14131 14008 14132
refl 14125
law 14134
subst 14128 14124 14010 14133 14135
+ 14121 1
+ 5 14129
= 14137 14138
spec 22 14117 14104
spec 14139 14008 14140
subst 14123 14125 14011 14136 14141
* 1 14111
* 5 14111
+ 14143 14144
* 5 14114
* 17 14114
+ 14146 14147
= 14148 1
+ 14118 14144
+ 14121 14147
= 14151 14137
= 14147 1
* 5 51
* 5 14110
+ 14154 14155
* 17 51
* 17 14113
+ 14157 14158
= 14159 1
+ 5 14155
+ 17 14158
= 14162 25
+ 14013 1
* 17 14164
+ 14015 70
= 14165 14166
* 117 8
+ 153 316
= 14168 14169
all 14170
spec 74 5 1653
spec 14171 9152 14172
spec 14167 257 14173
refl 14161
law 14175
subst 14163 14155 14007 14174 14176
+ 1 14158
= 14159 14178
refl 14156
law 14180
subst 14179 14154 5 6964 14181
subst 14160 14161 14008 14177 14182
* 17 294
+ 14157 70
= 14184 14185
spec 14171 51 14172
spec 14186 14110 14187
subst 14153 14156 14008 14183 14188
refl 14150
law 14190
subst 14152 14144 14008 14189 14191
+ 1 14147
= 14148 14193
= 14146 1
* 1 14110
+ 52 14196
* 5 14113
+ 14154 14198
= 14199 1
+ 1 14196
+ 5 14198
= 14202 8
* 5 14164
+ 14014 59
= 14204 14205
spec 74 1 1653
spec 73 9152 14207
spec 14206 257 14208
refl 14201
law 14210
subst 14203 14196 14117 14209 14211
+ 1 14198
= 14199 14213
spec 53 1 1653
refl 14197
law 14216
subst 14214 52 1 14215 14217
subst 14200 14201 14118 14212 14218
* 5 294
+ 14154 59
= 14220 14221
spec 73 51 14207
spec 14222 14110 14223
subst 14195 14197 14118 14219 14224
refl 14145
law 14226
subst 14194 14143 14118 14225 14227
subst 14149 14150 14119 14192 14228
* 9943 1
+ 59 70
= 14230 14231
spec 80 1 1653
spec 79 5 14233
spec 14232 14111 14234
subst 14116 14145 14119 14229 14235
subst 14116 14119 14011 14142 14236
* 13 12159
* 9943 12194
= 14239 14230
= 12194 1
+ 14110 51
+ 14113 51
= 14243 1
+ 51 257
+ 9152 14245
+ 14013 294
+ 51 14164
= 14247 14248
+ 14050 8
+ 14050 1
+ 5 14251
= 14250 14252
all 14253
spec 34 9152 1653
spec 14254 51 14255
spec 14249 257 14256
+ 9152 7286
+ 574 51
+ 14013 14259
= 14260 14164
spec 9588 51 9589
refl 14258
law 14263
subst 14261 7286 14245 14262 14264
+ 14113 1
+ 14013 7254
= 14266 14267
+ 14050 5
+ 14269 1
= 14270 14250
all 14271
spec 23 9152 1653
spec 14272 257 14273
spec 14268 51 14274
subst 14244 14258 14246 14265 14275
subst 14244 14246 14111 14257 14276
s 14110
= 1 14243
+ 14110 0
s 14280
+ 14113 0
s 14282
= 14283 198
add0 14110
law 14285
refl 14281
law 14287
subst 14284 14280 14110 14286 14288
addS 14110 0
law 14290
subst 14244 14281 14278 14289 14291
refl 14242
law 14293
subst 14279 14242 14278 14292 14294
= 12194 198
= 12193 1
* 7272 257
* 14245 574
= 14299 1
+ 257 9152
spec 9588 9152 9589
+ 13645 9152
* 51 574
+ 14304 14013
+ 1 14013
= 14305 14306
spec 56 257 1653
refl 14303
law 14309
subst 14307 13645 257 14308 14310
* 14245 1
+ 55 941
= 14312 14313
spec 2257 132 2258
spec 14314 257 14315
subst 14300 14303 14301 14311 14316
subst 14300 14301 14110 14302 14317
= 12193 7031
= 625 1
= 1 7286
= 7286 1
+ 132 0
s 14323
= 6875 198
add0 132
law 14326
refl 14324
law 14328
subst 14325 14323 132 14327 14329
addS 132 0
law 14331
subst 14322 14324 623 14330 14332
refl 7284
law 14334
subst 14321 7284 623 14333 14335
subst 14320 7284 7272 7289 14336
refl 12158
law 14338
subst 14319 623 7272 14337 14339
subst 14297 14298 14110 14318 14340
refl 12159
law 14342
subst 14296 12158 14110 14341 14343
subst 14241 14278 14242 14295 14344
subst 14241 14242 14111 14277 14345
refl 14238
law 14347
subst 14240 12159 14111 14346 14348
= 13976 12199
refl 13972
law 14351
subst 14350 8 13 9979 14352
subst 14109 14238 14112 14349 14353
subst 14109 14112 14011 14237 14354
refl 13973
law 14356
subst 14108 13972 14011 14355 14357
subst 14006 14012 14004 14107 14358
subst 14005 13973 14004 14359 14357
+ 14001 14118
+ 7684 132
+ 14015 14362
+ 17 14363
+ 14364 14121
= 14365 1
+ 6189 14000
+ 13997 14367
+ 1 14368
+ 5 14369
+ 1073 14363
+ 14014 14371
+ 5 14372
+ 17 14373
= 14374 1
+ 5 14368
+ 1 14376
+ 17 14372
+ 5 14378
= 14379 8
= 14378 1
+ 5 14367
+ 13997 14382
+ 17 14371
+ 14014 14384
= 14385 14033
+ 17 8995
+ 1073 25
= 14387 14388
+ 5 118
= 14066 14390
all 14391
spec 34 5 1653
spec 14392 6189 14393
spec 14389 14000 14394
refl 14383
law 14396
subst 14386 14382 14002 14395 14397
+ 17 14033
+ 14014 25
= 14399 14400
spec 14392 13997 14393
spec 14401 14367 14402
subst 14381 14383 14003 14398 14403
refl 14377
law 14405
subst 14380 14376 14003 14404 14406
spec 14392 1 14393
spec 32 14368 14408
subst 14375 14377 14004 14407 14409
+ 14000 14118
+ 5 14411
+ 14363 14121
+ 17 14413
= 14414 25
= 14413 1
+ 6189 13999
+ 13997 14417
+ 1 14418
+ 13998 14419
+ 1073 14362
+ 14014 14421
+ 5 14422
+ 14015 14423
= 14424 1
+ 13998 14418
+ 1 14426
+ 14015 14422
+ 5 14428
= 14429 8
= 14428 1
+ 13998 14417
+ 13997 14432
+ 14015 14421
+ 14014 14434
= 14435 14033
+ 14015 8995
+ 14015 1
+ 1073 14438
= 14437 14439
+ 14051 1
+ 5 14441
= 14054 14442
all 14443
spec 34 13998 1653
spec 14444 6189 14445
spec 14440 13999 14446
refl 14433
law 14448
subst 14436 14432 14367 14447 14449
+ 14015 14033
+ 14014 14438
= 14451 14452
spec 14444 13997 14445
spec 14453 14417 14454
subst 14431 14433 14368 14450 14455
refl 14427
law 14457
subst 14430 14426 14368 14456 14458
+ 14015 8
+ 5 14438
= 14460 14461
spec 14444 1 14445
spec 14462 14418 14463
subst 14425 14427 14369 14459 14464
+ 13999 14118
+ 13998 14466
+ 14362 14121
+ 14015 14468
= 14469 14438
= 14468 1
+ 13997 8553
+ 1 14472
+ 258 14473
+ 14014 8555
+ 5 14475
+ 7684 14476
= 14477 1
+ 258 14472
+ 1 14479
+ 7684 14475
+ 5 14481
= 14482 8
= 14481 1
+ 258 8553
+ 13997 14485
+ 7684 8555
+ 14014 14487
= 14488 14033
+ 7684 8995
+ 1073 9067
= 14490 14491
+ 5797 1
+ 5 14493
= 9076 14494
all 14495
spec 34 258 1653
spec 14496 6189 14497
spec 14492 117 14498
refl 14486
law 14500
subst 14489 14485 14417 14499 14501
+ 7684 14033
+ 14014 9067
= 14503 14504
spec 14496 13997 14497
spec 14505 8553 14506
subst 14484 14486 14418 14502 14507
refl 14480
law 14509
subst 14483 14479 14418 14508 14510
+ 7684 8
+ 5 9067
= 14512 14513
spec 14496 1 14497
spec 14514 14472 14515
subst 14478 14480 14419 14511 14516
+ 117 14118
+ 258 14518
+ 132 14121
+ 7684 14520
= 14521 9067
= 14520 1
+ 117 14117
+ 1 14524
+ 132 14120
+ 5 14526
= 14527 8
= 14526 1
+ 13997 8595
+ 14014 9002
= 14531 14033
refl 14530
law 14533
subst 14532 8595 8553 8599 14534
+ 132 14033
+ 14014 133
= 14536 14537
+ 257 8
+ 5 6321
= 14539 14540
all 14541
spec 34 117 1653
spec 14542 13997 14543
spec 14538 6189 14544
subst 14529 14530 14472 14535 14545
refl 14525
law 14547
subst 14528 14524 14472 14546 14548
spec 14542 1 14543
spec 7279 14117 14550
subst 14523 14525 14473 14549 14551
refl 14519
law 14553
subst 14522 14518 14473 14552 14554
+ 14362 1
+ 7684 133
= 14556 14557
spec 9078 117 9079
spec 14558 14118 14559
subst 14471 14519 14474 14555 14560
subst 14471 14474 14419 14517 14561
refl 14467
law 14563
subst 14470 14466 14419 14562 14564
+ 14363 1
+ 14015 14556
= 14566 14567
spec 14056 13999 14057
spec 14568 14118 14569
subst 14416 14467 14420 14565 14570
subst 14416 14420 14369 14465 14571
refl 14412
law 14573
subst 14415 14411 14369 14572 14574
+ 14364 1
+ 17 14566
= 14576 14577
spec 14068 14000 14069
spec 14578 14118 14579
subst 14366 14412 14370 14575 14580
subst 14366 14370 14004 14410 14581
+ 14001 12758
+ 14364 13989
= 14584 14576
= 13989 1
* 14111 1
* 14114 5
= 14588 1
* 14110 1
+ 55 14590
* 14113 5
+ 223 14592
= 14593 1
+ 1 14590
+ 5 14592
= 14596 8
= 14592 1
* 9152 1
+ 14599 941
* 14013 5
+ 14601 1019
= 14602 1
+ 13997 941
+ 14014 1019
= 14605 14033
refl 14604
law 14607
subst 14606 941 6189 8514 14608
= 14602 9020
= 14601 1
* 132 6189
* 257 1073
= 14613 1
* 6152 257
* 258 1
* 5 941
= 14616 14617
spec 85 132 7176
spec 14618 257 14619
* 7162 257
* 939 574
= 14622 7031
spec 6334 1 6335
refl 14621
law 14625
subst 14623 7162 6152 14624 14626
= 1 14622
all 8521
spec 86 132 1653
spec 14629 1 14630
spec 7192 257 14631
subst 14628 14621 14612 14632 14626
subst 14614 14621 14615 14627 14633
subst 14614 14615 13997 14620 14634
* 132 941
* 257 1019
= 14637 941
refl 14636
law 14639
subst 14638 941 6189 8514 14640
* 14013 1
* 257 1021
= 14642 14643
spec 14629 257 14630
spec 14644 1 14645
subst 14611 14636 14612 14641 14646
subst 14611 14612 13997 14635 14647
refl 14600
law 14649
subst 14610 14599 13997 14648 14650
subst 14603 14604 14117 14609 14651
* 14113 1
+ 14642 1021
= 14653 14654
* 14269 1
* 14050 1
+ 14657 59
= 14656 14658
all 14659
spec 80 9152 1653
spec 14660 257 14661
spec 14655 1 14662
subst 14598 14600 14117 14652 14663
refl 14595
law 14665
subst 14597 14590 14117 14664 14666
+ 1 14592
= 14593 14668
refl 14591
law 14670
subst 14669 55 1 5937 14671
subst 14594 14595 14118 14667 14672
* 14114 1
+ 55 14653
= 14674 14675
spec 2257 14110 2258
spec 14676 1 14677
subst 14589 14591 14118 14673 14678
= 13989 64
subst 14680 12159 14111 14346 13992
subst 14586 14587 14118 14679 14681
refl 14583
law 14683
subst 14585 12758 14118 14682 14684
+ 1 13989
= 13995 14686
= 13986 1
= 13986 8596
= 13985 1
= 13985 70
refl 13979
law 14692
subst 14691 12159 14111 14346 14693
subst 14690 14144 14008 14189 14694
refl 13980
law 14696
subst 14689 13979 14008 14695 14697
subst 14688 14036 14001 14072 14698
+ 13980 12758
refl 14700
law 14701
subst 14687 13980 14001 14699 14702
subst 13996 14583 14361 14685 14703
subst 13996 14361 14004 14582 14704
subst 13996 14004 13973 14360 14705
subst 13988 12758 17 13994 14706
subst 13978 13980 574 13984 14707
mp 13974 13975 14708
intro 14709
mp 13971 1653 14710
intro 14711
gen 14712
mp 13965 1653 14713
intro 14714
dne 14715
mp 13962 1653 14716
intro 14717
gen 14718
mp 527 13958 14719
intro 14720
dne 14721
mp 541 13952 14722
intro 14723
intro 14724
intro 14725
gen 14726
gen 14727
gen 14728
gen 14729
gen 14730
mp 551 13945 14731
intro 14732
+ 3405 17
* 728 14734
+ 117 14735
= 14736 1
* 1 1467
* 1 990
* 17 1399
* 1 14740
+ 17 990
+ 5 14742
+ 14741 14743
+ 14739 14744
+ 14738 14745
+ 64 14746
* 5 14734
+ 14748 117
* 14749 623
+ 14750 17
= 1 14751
= 14751 1
+ 14741 14742
+ 14739 14754
+ 14738 14755
+ 64 14756
+ 14757 5
* 5 988
* 5 5901
* 132 132
* 117 14761
* 5 14762
+ 117 5901
+ 14763 14764
+ 14760 14765
+ 14759 14766
+ 8694 14767
+ 14768 17
= 14769 1
+ 14756 5
+ 64 14771
+ 14767 17
+ 8694 14773
+ 8694 1
= 14774 14775
= 14773 1
+ 14755 5
+ 14738 14778
+ 14766 17
+ 14759 14780
+ 14759 1
= 14781 14782
= 14780 1
+ 14754 5
+ 14739 14785
+ 14765 17
+ 14760 14787
+ 14760 1
= 14788 14789
= 14787 1
+ 14742 5
+ 14741 14792
+ 14764 17
+ 14763 14794
+ 14763 1
= 14795 14796
= 14794 1
+ 5 990
+ 17 14799
+ 117 25
+ 17 118
= 14801 14802
spec 7280 5 7281
spec 14803 990 14804
+ 990 5
+ 17 14806
+ 5901 17
+ 117 14808
= 14809 118
spec 8486 5 8487
refl 14807
law 14812
subst 14810 14806 14799 14811 14813
+ 14764 1
+ 117 8484
= 14815 14816
spec 7299 990 7300
spec 14817 5 14818
subst 14798 14807 14800 14814 14819
subst 14798 14800 14743 14805 14820
refl 14793
law 14822
subst 14797 14792 14743 14821 14823
+ 14765 1
+ 14763 14815
= 14825 14826
* 257 257
* 132 14828
* 17 14829
+ 14830 5
+ 14831 1
+ 14830 8
= 14832 14833
all 14834
spec 23 14741 1653
spec 14835 14742 14836
spec 14827 5 14837
subst 14791 14793 14744 14824 14838
refl 14786
law 14840
subst 14790 14785 14744 14839 14841
+ 14766 1
+ 14760 14825
= 14843 14844
* 17 9152
+ 14846 5
+ 14847 1
+ 14846 8
= 14848 14849
all 14850
spec 23 14739 1653
spec 14851 14754 14852
spec 14845 5 14853
subst 14784 14786 14745 14842 14854
refl 14779
law 14856
subst 14783 14778 14745 14855 14857
+ 14767 1
+ 14759 14843
= 14859 14860
* 17 859
+ 14862 5
+ 14863 1
+ 14862 8
= 14864 14865
all 14866
spec 23 14738 1653
spec 14867 14755 14868
spec 14861 5 14869
subst 14777 14779 14746 14858 14870
refl 14772
law 14872
subst 14776 14771 14746 14871 14873
+ 14768 1
+ 8694 14859
= 14875 14876
+ 14806 1
+ 990 8
= 14878 14879
all 14880
spec 23 64 1653
spec 14881 14756 14882
spec 14877 5 14883
subst 14770 14772 14747 14874 14884
= 14751 42
= 14750 1
+ 14739 17
+ 64 14888
* 14889 6317
+ 14760 117
+ 8694 14891
* 14892 7272
= 14893 1
+ 64 14738
+ 14895 14755
+ 8694 14759
+ 14897 1
+ 8694 14782
= 14898 14899
spec 14881 14738 14882
spec 14900 14755 14901
* 64 6317
* 14888 6317
+ 14903 14904
* 8694 7272
* 14891 7272
+ 14906 14907
= 14908 1
+ 14895 14904
+ 14897 14907
= 14911 14898
= 14907 1
+ 14739 14741
+ 14914 14742
+ 14760 14763
+ 14916 1
+ 14760 14796
= 14917 14918
spec 14851 14741 14852
spec 14919 14742 14920
* 14739 6317
* 17 6317
+ 14922 14923
* 14760 7272
* 117 7272
+ 14925 14926
= 14927 1
+ 14914 14923
+ 14916 14926
= 14930 14917
= 14926 1
+ 14157 990
* 117 51
+ 14934 5901
= 14935 8485
spec 53 17 1653
refl 14933
law 14938
subst 14936 14157 17 14937 14939
* 117 294
+ 14934 316
= 14941 14942
spec 9217 51 9218
spec 14943 117 14944
subst 14932 14933 14742 14940 14945
refl 14929
law 14947
subst 14931 14923 14742 14946 14948
+ 1 14926
= 14927 14950
= 14925 1
* 14739 51
* 14739 117
+ 14953 14954
* 14760 51
* 14760 132
+ 14956 14957
= 14958 1
+ 14739 14954
+ 14760 14957
= 14961 14789
= 14957 1
* 990 117
* 1 14964
* 5901 132
* 5 14966
= 14967 59
* 5901 1
* 117 7162
= 14969 14970
spec 9201 117 9202
spec 14971 117 14972
refl 14965
law 14974
subst 14968 14964 14740 14973 14975
* 14760 1
* 5 14969
= 14977 14978
spec 85 990 7176
spec 14979 117 14980
subst 14963 14965 14741 14976 14981
refl 14960
law 14983
subst 14962 14954 14741 14982 14984
+ 1 14957
= 14958 14986
spec 53 14739 1653
refl 14955
law 14989
subst 14987 14953 14739 14988 14990
subst 14959 14960 14914 14985 14991
* 14760 294
+ 14956 14977
= 14993 14994
* 14846 8
* 14846 5
* 14846 1
+ 14997 14998
= 14996 14999
all 15000
spec 74 14739 1653
spec 15001 51 15002
spec 14995 117 15003
subst 14952 14955 14914 14992 15004
refl 14924
law 15006
subst 14951 14922 14914 15005 15007
subst 14928 14929 14915 14949 15008
* 14891 1
+ 14977 316
= 15010 15011
* 14847 1
+ 14998 59
= 15013 15014
all 15015
spec 80 14739 1653
spec 15016 17 15017
spec 15012 6317 15018
subst 14913 14924 14915 15009 15019
subst 14913 14915 14755 14921 15020
refl 14910
law 15022
subst 14912 14904 14755 15021 15023
+ 1 14907
= 14908 15025
= 14906 1
* 64 51
* 64 117
+ 15028 15029
* 8694 51
* 8694 132
+ 15031 15032
= 15033 1
+ 64 15029
+ 8694 15032
= 15036 14775
* 8694 1
* 5 70
= 15038 15039
spec 85 5 7176
spec 15040 117 15041
refl 15035
law 15043
subst 15037 15029 14738 15042 15044
+ 1 15032
= 15033 15046
spec 53 64 1653
refl 15030
law 15049
subst 15047 15028 64 15048 15050
subst 15034 15035 14895 15045 15051
* 8694 294
+ 15031 15038
= 15053 15054
* 990 8
* 990 5
+ 15057 9244
= 15056 15058
all 15059
spec 74 64 1653
spec 15060 51 15061
spec 15055 117 15062
subst 15027 15030 14895 15052 15063
refl 14905
law 15065
subst 15026 14903 14895 15064 15066
subst 14909 14910 14896 15024 15067
* 14892 1
+ 15038 15010
= 15069 15070
* 14806 1
+ 9244 59
= 15072 15073
all 15074
spec 80 64 1653
spec 15075 14888 15076
spec 15071 6317 15077
subst 14894 14905 14896 15068 15078
subst 14894 14896 14757 14902 15079
* 14889 361
* 14892 623
= 15082 15069
= 623 1
spec 8597 51 8598
= 1 7284
= 7284 1
= 14324 198
add0 117
law 15089
refl 6372
law 15091
subst 15088 6371 117 15090 15092
addS 117 0
law 15094
subst 15087 6372 361 15093 15095
refl 6366
law 15097
subst 15086 6366 361 15096 15098
subst 15084 6366 6317 15085 15099
refl 15081
law 15101
subst 15083 361 6317 15100 15102
* 1 623
= 14750 15104
= 14749 1
+ 64 14739
+ 15107 17
+ 8694 14760
+ 15109 1
+ 8694 14789
= 15110 15111
spec 14881 14739 14882
spec 15112 17 15113
= 14749 6362
= 14748 1
* 1 14799
* 5 25
+ 8694 59
= 15118 15119
spec 73 5 14207
spec 15120 990 15121
= 14748 59
= 14734 1
= 14734 42
refl 507
law 15126
subst 15125 411 990 8546 15127
subst 15124 14806 14799 14811 15128
refl 510
law 15130
subst 15123 507 14799 15129 15131
subst 15116 15117 15107 15122 15132
refl 511
law 15134
subst 15115 510 15107 15133 15135
subst 15106 15108 14889 15114 15136
refl 512
law 15138
subst 15105 511 14889 15137 15139
subst 14887 15081 14890 15103 15140
subst 14887 14890 14757 15080 15141
refl 513
law 15143
subst 14886 512 14757 15142 15144
subst 14753 14758 14747 14885 15145
subst 14752 513 14747 15146 15144
+ 14741 14799
+ 14739 15148
+ 14738 15149
+ 64 15150
+ 17 15151
+ 17 5901
+ 14763 15153
+ 14760 15154
+ 14759 15155
+ 8694 15156
+ 117 15157
= 15158 1
+ 17 15150
+ 64 15160
+ 117 15156
+ 8694 15162
= 15163 14775
= 15162 1
+ 17 15149
+ 14738 15166
+ 117 15155
+ 14759 15168
= 15169 14782
= 15168 1
+ 17 15148
+ 14739 15172
+ 117 15154
+ 14760 15174
= 15175 14789
= 15174 1
+ 14741 14800
+ 117 15153
+ 14763 15179
= 15180 14796
refl 15178
law 15182
subst 15181 14800 14743 14805 15183
+ 117 14796
+ 14763 118
= 15185 15186
spec 7280 14741 7281
spec 15187 14799 15188
subst 15177 15178 14744 15184 15189
refl 15173
law 15191
subst 15176 15172 14744 15190 15192
+ 117 14789
+ 14760 118
= 15194 15195
spec 7280 14739 7281
spec 15196 15148 15197
subst 15171 15173 14745 15193 15198
refl 15167
law 15200
subst 15170 15166 14745 15199 15201
+ 117 14782
+ 14759 118
= 15203 15204
spec 7280 14738 7281
spec 15205 15149 15206
subst 15165 15167 14746 15202 15207
refl 15161
law 15209
subst 15164 15160 14746 15208 15210
+ 117 14775
+ 8694 118
= 15212 15213
spec 7280 64 7281
spec 15214 15150 15215
subst 15159 15161 14747 15211 15216
= 14736 118
= 14735 1
+ 1 1194
+ 51 15220
* 15221 14799
+ 5 7172
+ 51 15223
* 15224 15153
= 15225 1
+ 14738 14914
+ 64 15227
+ 14799 15228
+ 14759 14916
+ 8694 15230
+ 15153 15231
= 15232 1
+ 14741 990
+ 14739 15234
+ 14738 15235
+ 64 15236
+ 5 15237
+ 14763 5901
+ 14760 15239
+ 14759 15240
+ 8694 15241
+ 17 15242
= 15243 1
+ 5 15236
+ 64 15245
+ 17 15241
+ 8694 15247
= 15248 14775
= 15247 1
+ 5 15235
+ 14738 15251
+ 17 15240
+ 14759 15253
= 15254 14782
= 15253 1
+ 5 15234
+ 14739 15257
+ 17 15239
+ 14760 15259
= 15260 14789
+ 17 14796
+ 14763 25
= 15262 15263
spec 14392 14741 14393
spec 15264 990 15265
refl 15258
law 15267
subst 15261 15257 15148 15266 15268
+ 17 14789
+ 14760 25
= 15270 15271
spec 14392 14739 14393
spec 15272 15234 15273
subst 15256 15258 15149 15269 15274
refl 15252
law 15276
subst 15255 15251 15149 15275 15277
+ 17 14782
+ 14759 25
= 15279 15280
spec 14392 14738 14393
spec 15281 15235 15282
subst 15250 15252 15150 15278 15283
refl 15246
law 15285
subst 15249 15245 15150 15284 15286
+ 17 14775
+ 8694 25
= 15288 15289
spec 14392 64 14393
spec 15290 15236 15291
subst 15244 15246 15151 15287 15292
+ 990 15228
+ 5 15294
+ 5901 15231
+ 17 15296
= 15297 25
= 15296 1
+ 990 15227
+ 64 15300
+ 5901 15230
+ 8694 15302
= 15303 14775
= 15302 1
+ 990 14914
+ 14738 15306
+ 5901 14916
+ 14759 15308
= 15309 14782
= 15308 1
+ 990 14741
+ 14739 15312
+ 5901 14763
+ 14760 15314
= 15315 14789
spec 8486 14741 8487
refl 15313
law 15318
subst 15316 15312 15234 15317 15319
+ 5901 14789
+ 14760 8484
= 15321 15322
+ 9152 8
+ 9152 1
+ 5 15325
= 15324 15326
all 15327
spec 34 990 1653
spec 15328 14739 15329
spec 15323 14741 15330
subst 15311 15313 15235 15320 15331
refl 15307
law 15333
subst 15310 15306 15235 15332 15334
+ 5901 14782
+ 14759 8484
= 15336 15337
spec 15328 14738 15329
spec 15338 14914 15339
subst 15305 15307 15236 15335 15340
refl 15301
law 15342
subst 15304 15300 15236 15341 15343
+ 5901 14775
+ 8694 8484
= 15345 15346
spec 15328 64 15329
spec 15347 15227 15348
subst 15299 15301 15237 15344 15349
refl 15295
law 15351
subst 15298 15294 15237 15350 15352
+ 15153 1
+ 17 8484
= 15354 15355
spec 14068 990 14069
spec 15356 15228 15357
subst 15233 15295 15238 15353 15358
subst 15233 15238 15151 15293 15359
* 51 14799
* 15220 14799
+ 15361 15362
* 51 15153
* 15223 15153
+ 15364 15365
= 15366 1
+ 14799 15362
+ 15153 15365
= 15369 15354
= 15365 1
+ 14738 14741
+ 15107 15372
+ 14759 14763
+ 15109 15374
= 15375 1
+ 14739 15372
+ 64 15377
+ 14760 15374
+ 8694 15379
= 15380 14775
+ 14760 14782
+ 14759 14789
= 15382 15383
+ 14846 1
+ 5 15385
= 14849 15386
all 15387
spec 34 14739 1653
spec 15388 14738 15389
spec 15384 14741 15390
refl 15378
law 15392
subst 15381 15377 15227 15391 15393
spec 15112 15372 15113
subst 15376 15378 15228 15394 15395
* 1194 14799
+ 15117 15397
* 5 15153
* 7172 15153
+ 15399 15400
= 15401 1
+ 15107 15397
+ 15109 15400
= 15404 15110
= 15400 1
* 1194 5
* 1194 990
+ 15407 15408
* 7172 17
* 7172 5901
+ 15410 15411
= 15412 1
+ 14738 15408
+ 14759 15411
= 15415 14782
= 15411 1
* 117 990
* 1 15418
* 132 5901
* 5 15420
= 15421 59
= 15420 1
* 411 117
* 3405 132
= 15425 6152
refl 15424
law 15427
subst 15426 411 990 8546 15428
= 1 15425
* 3405 1
* 132 316
= 15431 15432
spec 7193 17 7194
spec 15433 117 15434
subst 15430 15424 15418 15435 15428
subst 15423 15424 14964 15429 15436
subst 15423 14964 14740 14973 15437
refl 15419
law 15439
subst 15422 15418 14740 15438 15440
spec 7175 990 7177
subst 15417 15419 14741 15441 15442
refl 15414
law 15444
subst 15416 15408 14741 15443 15445
+ 1 15411
= 15412 15447
= 15410 1
* 1 153
* 5 151
= 15451 59
spec 7180 5 7181
refl 15450
law 15454
subst 15452 153 1467 15453 15455
spec 7175 5 7177
subst 15449 15450 14738 15456 15457
refl 15409
law 15459
subst 15448 15407 14738 15458 15460
subst 15413 15414 15372 15446 15461
* 7172 25
+ 15410 7173
= 15463 15464
* 1879 8
* 1879 5
* 1879 1
+ 15467 15468
= 15466 15469
all 15470
spec 74 1194 1653
spec 15471 5 15472
spec 15465 990 15473
subst 15406 15409 15372 15462 15474
refl 15403
law 15476
subst 15405 15397 15372 15475 15477
+ 1 15400
= 15401 15479
refl 15398
law 15481
subst 15480 15117 15107 15122 15482
subst 15402 15403 15373 15478 15483
* 15223 1
+ 59 7173
= 15485 15486
spec 79 1194 14233
spec 15487 14799 15488
subst 15371 15398 15373 15484 15489
subst 15371 15373 15228 15396 15490
refl 15368
law 15492
subst 15370 15362 15228 15491 15493
+ 1 15365
= 15366 15495
= 15364 1
* 51 990
+ 223 15498
* 51 5901
+ 2042 15500
= 15501 1
+ 5 15498
+ 17 15500
= 15504 25
spec 56 990 1653
refl 15503
law 15507
subst 15505 15498 990 15506 15508
+ 1 15500
= 15501 15510
spec 56 5 1653
refl 15499
law 15513
subst 15511 223 5 15512 15514
subst 15502 15503 14799 15509 15515
* 51 25
+ 2042 55
= 15517 15518
spec 4315 5 4316
spec 15519 990 15520
subst 15497 15499 14799 15516 15521
refl 15363
law 15523
subst 15496 15361 14799 15522 15524
subst 15367 15368 15229 15494 15525
* 15224 1
+ 55 15485
= 15527 15528
spec 2257 15220 2258
spec 15529 14799 15530
subst 15226 15363 15229 15526 15531
subst 15226 15229 15151 15360 15532
* 15221 507
* 15224 14734
= 15535 15527
refl 15534
law 15537
subst 15536 507 14799 15129 15538
* 1 14734
= 14735 15540
= 728 1
+ 15220 51
+ 15223 51
= 15544 1
+ 51 1194
+ 1 15546
+ 5 294
= 15548 2417
spec 34 1 1653
spec 33 51 15550
spec 15549 1194 15551
+ 1194 51
+ 1 15553
+ 7172 51
+ 5 15555
= 15556 8
+ 7172 1
+ 1 7172
= 15558 15559
spec 15 1194 1653
spec 15560 51 15561
refl 15554
law 15563
subst 15557 15553 15546 15562 15564
+ 15223 1
+ 5 15558
= 15566 15567
spec 22 1194 14104
spec 15568 51 15569
subst 15545 15554 15547 15565 15570
subst 15545 15547 15221 15552 15571
s 15220
= 1 15544
+ 15220 0
s 15575
+ 15223 0
s 15577
= 15578 198
add0 15220
law 15580
refl 15576
law 15582
subst 15579 15575 15220 15581 15583
addS 15220 0
law 15585
subst 15545 15576 15573 15584 15586
refl 15543
law 15588
subst 15574 15543 15573 15587 15589
= 728 198
= 630 1
* 6317 1
* 7272 5
= 15594 1
+ 55 316
+ 223 7157
= 15597 1
+ 1 316
+ 5 7157
= 15600 8
refl 15599
law 15602
subst 15601 316 1194 7182 15603
+ 1 7157
= 15597 15605
refl 15596
law 15607
subst 15606 55 1 5937 15608
subst 15598 15599 15220 15604 15609
* 7272 1
+ 55 7162
= 15611 15612
spec 2257 117 2258
spec 15613 1 15614
subst 15595 15596 15220 15610 15615
= 630 64
refl 366
law 15618
subst 15617 361 6317 15100 15619
subst 15592 15593 15220 15616 15620
refl 506
law 15622
subst 15591 366 15220 15621 15623
subst 15542 15573 15543 15590 15624
subst 15542 15543 15221 15572 15625
refl 508
law 15627
subst 15541 506 15221 15626 15628
subst 15219 15534 15222 15539 15629
subst 15219 15222 15151 15533 15630
refl 509
law 15632
subst 15218 508 15151 15631 15633
subst 14737 15152 14747 15217 15634
subst 14737 14747 513 15147 15635
gen 15636
gen 15637
gen 15638
gen 15639
mp 518 14733 15640
intro 15641
imp 485 13520
all 15643
imp 15644 89
all 15645
imp 15646 89
imp 209 15647
all 15648
spec 15648 1 1653
spec 97 1 1653
mp 97 15650 15651
intro 15652
imp 365 13520
all 15654
imp 15655 89
all 15656
imp 15657 89
imp 441 15658
imp 15648 15659
all 15660
= 7 0
imp 15662 89
all 15663
imp 15664 89
imp 15665 496
all 15666
imp 15667 89
all 15668
imp 15669 89
imp 102 15670
ind 15648
* 6 117
s 15673
* 15674 1
* 243 0
s 15676
= 15675 15677
imp 15678 89
all 15679
imp 15680 89
imp 15665 15681
all 15682
spec 15668 0 1653
spec 186 1 1653
imp 102 191
imp 241 15686
= 727 17
imp 15688 89
all 15689
imp 15690 89
imp 113 8053
imp 15691 15692
all 15693
spec 130 198 1653
spec 15694 0 15695
spec 15687 1 15696
mp 15665 15697 1653
mp 102 15698 10357
mp 185 15685 15699
intro 15700
dne 15701
intro 15702
gen 15703
mp 15683 15684 15704
intro 15705
intro 15706
mp 15671 15672 15707
spec 12717 5 12718
mp 107 15709 12720
mp 441 15710 1653
mp 209 1653 15711
= 7 623
imp 15713 89
all 15714
imp 15715 89
* 12194 17
s 15717
= 13530 15718
imp 15719 89
all 15720
imp 15721 89
imp 15716 15722
all 15723
imp 15724 89
all 15725
imp 15726 89
* 446 5
= 15728 13740
imp 15729 89
all 15730
imp 15731 89
imp 15732 89
all 15733
= 118 117
imp 15735 89
all 15736
imp 15737 89
* 576 5
= 15739 13751
imp 15740 89
all 15741
imp 15742 89
imp 15743 89
all 15744
imp 15745 89
imp 13511 15746
imp 13679 15747
imp 12192 15748
imp 12185 15749
imp 11756 12242
imp 307 15751
all 15752
* 747 5
s 13776
= 15754 15755
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
all 15760
imp 15761 89
imp 441 15762
imp 12323 15763
imp 15753 15764
imp 12238 15765
all 15766
= 294 581
imp 15768 89
all 15769
imp 15770 89
= 59 752
imp 15772 89
all 15773
imp 15774 89
imp 426 15775
imp 307 15776
all 15777
* 780 5
* 11455 1
s 15780
= 15779 15781
imp 15782 89
all 15783
imp 15784 89
imp 15785 89
all 15786
imp 15787 89
imp 441 15788
imp 437 15789
imp 15778 15790
imp 15771 15791
all 15792
all 15793
spec 462 117 1653
spec 15794 17 15795
spec 15767 17 15796
spec 15750 5 15797
mp 422 15798 1653
mp 433 15799 1653
spec 97 17 1653
mp 15738 15800 15801
mp 802 15802 1653
= 7 625
imp 15804 89
all 15805
imp 15806 89
* 13881 17
s 15808
= 13913 15809
imp 15810 89
all 15811
imp 15812 89
imp 15807 15813
all 15814
imp 15815 89
all 15816
imp 15817 89
= 7 851
imp 15819 89
all 15820
imp 15821 89
* 12467 1
* 12498 17
s 15824
= 15823 15825
imp 15826 89
all 15827
imp 15828 89
imp 15822 15829
all 15830
imp 15831 89
all 15832
imp 15833 89
* 132 15809
+ 15835 17
* 13881 15836
s 15837
= 13913 15838
imp 15839 89
all 15840
imp 15841 89
imp 15807 15842
all 15843
* 17 13740
+ 15845 1
spec 15832 15846 1653
* 780 1
= 15848 5
imp 15849 89
all 15850
imp 15851 89
s 13989
* 13579 15853
* 117 15853
+ 15855 5
* 12194 15856
s 15857
= 1 15838
* 13881 1
s 15860
* 132 15861
+ 15862 1
* 13881 15863
s 15864
* 13883 15861
= 15865 15866
* 12498 1
s 15868
* 5 15869
+ 15870 1
* 12498 15871
s 15872
* 12498 5
s 15874
* 15875 15869
= 15873 15876
all 15877
spec 473 12194 1653
spec 15878 117 15879
spec 15867 5 15880
refl 15858
law 15882
subst 15859 15858 15854 15881 15883
= 1 132
imp 15885 89
* 13883 15809
= 13913 15887
imp 15888 89
all 15889
imp 15890 89
* 12498 257
s 15892
= 15848 15893
imp 15894 89
all 15895
imp 15896 89
* 15893 5
= 15848 15898
imp 15899 89
all 15900
imp 15901 89
imp 15897 15902
= 13833 17
imp 15904 89
all 15905
imp 15906 89
= 13833 69
imp 15908 89
all 15909
imp 15910 89
imp 15907 15911
all 15912
* 198 574
s 15914
spec 327 15915 1653
spec 15913 13579 15916
spec 15903 15853 15917
= 7 257
imp 15919 89
all 15920
imp 15921 89
= 15823 15893
imp 15923 89
all 15924
imp 15925 89
imp 13910 15926
spec 15927 1 1653
spec 214 132 13469
spec 330 1 1653
spec 329 132 15930
mp 15807 15931 1653
mp 11600 15929 15932
mp 15886 15933 1653
mp 15922 15928 15934
mp 13917 15918 15935
mp 15891 1653 15936
intro 15937
* 12498 117
s 15939
* 15893 15940
= 15823 15941
imp 15942 89
all 15943
imp 15944 89
subst 3130 1 132 1653 3136
* 851 752
s 15947
* 15948 1
= 15949 5
imp 15950 89
all 15951
imp 15952 89
* 15853 13579
= 1 15887
* 13883 1
* 1 13883
= 15956 15957
spec 66 13579 1653
spec 15958 15853 15959
refl 15854
law 15961
subst 15955 15854 15954 15960 15962
* 11425 1
= 15964 15809
imp 15965 89
all 15966
imp 15967 89
= 15949 15940
imp 15969 89
all 15970
imp 15971 89
* 15940 5
= 15949 15973
imp 15974 89
all 15975
imp 15976 89
imp 15972 15977
* 1431 785
s 15979
* 15980 1
= 15981 17
imp 15982 89
all 15983
imp 15984 89
= 15981 69
imp 15986 89
all 15987
imp 15988 89
imp 15985 15989
all 15990
spec 327 11396 1653
spec 15991 15853 15992
spec 15978 13579 15993
* 11396 17
= 15995 15853
spec 15966 17 1653
mp 15996 15997 1653
intro 15998
mp 15968 15994 15999
subst 15953 15954 15854 15963 16000
subst 15945 132 1 15946 16001
mp 15891 1653 16002
intro 16003
mp 15886 15938 16004
intro 16005
dne 16006
subst 15852 15854 15858 15884 16007
intro 16008
gen 16009
mp 15844 15847 16010
intro 16011
mp 15834 1653 16012
intro 16013
gen 16014
mp 15731 1653 16015
intro 16016
dne 16017
mp 15818 1653 16018
intro 16019
gen 16020
mp 15734 15803 16021
intro 16022
dne 16023
mp 15727 1653 16024
intro 16025
gen 16026
mp 15646 15712 16027
intro 16028
dne 16029
intro 16030
intro 16031
gen 16032
mp 15661 15708 16033
mp 15649 15653 16034
intro 16035
intro 16036
gen 16037
gen 16038
mp 505 15642 16039
intro 16040
s 153
* 17 16042
+ 16043 5
* 117 16044
s 16045
= 16046 1
* 17 17
* 5 16048
* 1 16049
+ 1682 8694
+ 16050 16051
+ 51 16052
s 411
* 16054 16042
= 1 16055
= 16055 1
+ 51 8694
+ 51 1682
* 16058 16059
+ 51 990
+ 51 1467
* 16061 16062
= 16063 1
+ 16050 8694
+ 16059 16065
* 5 14740
+ 16067 990
+ 16062 16068
= 16069 1
+ 1682 16065
+ 51 16071
+ 1467 16068
+ 51 16073
= 16074 294
+ 16067 1
+ 1467 16076
+ 1467 1
+ 16067 16078
= 16077 16079
+ 988 8
+ 988 1
+ 5 16082
= 16081 16083
all 16084
spec 34 1682 1653
spec 16085 16050 16086
spec 16080 8694 16087
refl 16072
law 16089
subst 16075 16071 16052 16088 16090
+ 16062 1
+ 51 16078
= 16092 16093
spec 2419 1682 2420
spec 16094 16065 16095
subst 16070 16072 16053 16091 16096
* 51 16059
* 8694 16059
+ 16098 16099
* 51 16062
* 990 16062
+ 16101 16102
= 16103 1
+ 16059 16099
+ 16062 16102
= 16106 16092
= 16102 1
+ 8694 16050
+ 990 1
+ 1 990
= 16110 16111
spec 15 8694 1653
spec 16112 16050 16113
* 8694 1682
+ 15031 16115
* 990 51
* 990 1467
+ 16117 16118
= 16119 1
+ 8694 16115
+ 990 16118
= 16122 16110
= 16118 1
* 1 16048
* 5 16125
* 5 1399
* 17 16127
= 16128 1
* 64 16048
spec 15040 16048 15041
* 59 16048
* 69 1399
* 1 1399
= 16133 16134
= 70 1682
spec 66 5 1653
spec 16136 1 16137
refl 16132
law 16139
subst 16135 59 64 16138 16140
= 1 16133
spec 8650 1 8651
spec 84 16048 16143
subst 16142 16132 16126 16144 16140
subst 16129 16132 16130 16141 16145
subst 16129 16130 16050 16131 16146
* 17 1682
* 5 16148
* 117 1467
* 17 16150
= 16151 70
= 16150 1
* 1682 17
spec 9191 17 9192
* 70 17
* 153 117
= 16157 1194
refl 16156
law 16159
subst 16158 70 1682 8536 16160
= 1 16157
spec 8649 17 9203
subst 16162 16156 16148 16163 16160
subst 16153 16156 16154 16161 16164
subst 16153 16154 16125 16155 16165
refl 16149
law 16167
subst 16152 16148 16125 16166 16168
spec 9246 1682 9247
subst 16124 16149 16126 16169 16170
subst 16124 16126 16050 16147 16171
refl 16121
law 16173
subst 16123 16115 16050 16172 16174
+ 1 16118
= 16119 16176
spec 53 8694 1653
refl 16116
law 16179
subst 16177 15031 8694 16178 16180
subst 16120 16121 16109 16175 16181
* 990 294
+ 16117 9244
= 16183 16184
* 5901 8
* 5901 5
+ 16187 14969
= 16186 16188
all 16189
spec 74 8694 1653
spec 16190 51 16191
spec 16185 1682 16192
subst 16108 16116 16109 16182 16193
subst 16108 16109 16065 16114 16194
refl 16105
law 16196
subst 16107 16099 16065 16195 16197
+ 1 16102
= 16103 16199
= 16101 1
* 51 1682
+ 3372 16202
* 51 1467
+ 3372 16204
= 16205 1
+ 51 16202
+ 51 16204
= 16208 294
spec 56 1682 1653
refl 16207
law 16211
subst 16209 16202 1682 16210 16212
+ 1 16204
= 16205 16214
refl 16203
law 16216
subst 16215 3372 51 3373 16217
subst 16206 16207 16059 16213 16218
spec 4311 1682 4317
subst 16201 16203 16059 16219 16220
refl 16100
law 16222
subst 16200 16098 16059 16221 16223
subst 16104 16105 16066 16198 16224
* 16061 1
+ 55 9244
= 16226 16227
spec 2257 8694 2258
spec 16228 16059 16229
subst 16064 16100 16066 16225 16230
subst 16064 16066 16053 16097 16231
* 16058 464
* 16061 16042
= 16234 16226
= 16042 1
+ 1682 51
+ 1 1467
= 16078 16238
spec 15 1682 1653
spec 16239 51 16240
s 1682
+ 1467 51
= 1 16243
= 16243 1
+ 1682 0
s 16246
+ 1467 0
s 16248
= 16249 198
add0 1682
law 16251
refl 16247
law 16253
subst 16250 16246 1682 16252 16254
addS 1682 0
law 16256
subst 16245 16247 16242 16255 16257
refl 16237
law 16259
subst 16244 16237 16242 16258 16260
= 16042 198
refl 464
law 16263
subst 16262 70 1682 8536 16264
subst 16236 16242 16237 16261 16265
subst 16236 16237 16059 16241 16266
refl 16233
law 16268
subst 16235 464 16059 16267 16269
* 1 16042
= 16055 16271
= 16054 1
+ 8694 51
spec 16112 51 16113
s 8694
+ 990 51
= 1 16277
= 16277 1
+ 8694 0
s 16280
+ 990 0
s 16282
= 16283 198
add0 8694
law 16285
refl 16281
law 16287
subst 16284 16280 8694 16286 16288
addS 8694 0
law 16290
subst 16279 16281 16276 16289 16291
refl 16274
law 16293
subst 16278 16274 16276 16292 16294
= 16054 198
refl 469
law 16297
subst 16296 69 8694 8715 16298
subst 16273 16276 16274 16295 16299
subst 16273 16274 16058 16275 16300
refl 470
law 16302
subst 16272 469 16058 16301 16303
subst 16057 16233 16060 16270 16304
subst 16057 16060 16053 16232 16305
subst 16056 470 16053 16306 16303
+ 16052 51
+ 1467 990
+ 16067 16309
+ 16310 51
= 16311 1
+ 51 16051
+ 16050 16313
+ 16067 294
+ 51 16076
= 16315 16316
* 17 14762
+ 16318 8
+ 16318 1
+ 5 16320
= 16319 16321
all 16322
spec 34 16050 1653
spec 16323 51 16324
spec 16317 16051 16325
+ 16051 51
+ 16050 16327
+ 16309 51
+ 16067 16329
= 16330 16076
= 16329 1
+ 1682 16058
+ 1467 294
= 16334 16093
spec 16085 51 16086
spec 16335 8694 16336
+ 1682 16274
+ 1467 16277
= 16339 16078
refl 16338
law 16341
subst 16340 16274 16058 16275 16342
+ 16309 1
+ 1467 16110
= 16344 16345
+ 988 5
+ 16347 1
= 16348 16081
all 16349
spec 23 1682 1653
spec 16350 8694 16351
spec 16346 51 16352
subst 16332 16338 16333 16343 16353
subst 16332 16333 16313 16337 16354
refl 16328
law 16356
subst 16331 16327 16313 16355 16357
+ 16310 1
+ 16067 16344
= 16359 16360
+ 16318 5
+ 16362 1
= 16363 16319
all 16364
spec 23 16050 1653
spec 16365 16051 16366
spec 16361 51 16367
subst 16312 16328 16314 16358 16368
subst 16312 16314 16053 16326 16369
s 16052
= 1 16311
+ 16052 0
s 16373
+ 16310 0
s 16375
= 16376 198
add0 16052
law 16378
refl 16374
law 16380
subst 16377 16373 16052 16379 16381
addS 16052 0
law 16383
subst 16312 16374 16371 16382 16384
refl 16308
law 16386
subst 16372 16308 16371 16385 16387
= 16046 198
= 16045 1
* 1 8694
+ 16391 5
+ 1 16392
* 17 16393
* 5 990
+ 16395 17
+ 5 16396
* 117 16397
= 16398 1
* 17 16392
+ 70 16400
* 117 16396
+ 153 16402
= 16403 1
+ 1682 16400
+ 1467 16402
= 16406 16078
= 16402 1
* 17 16391
+ 16409 69
* 117 16395
+ 16411 411
= 16412 1
+ 16050 69
+ 16067 411
= 16415 16076
refl 16414
law 16417
subst 16416 69 8694 8715 16418
+ 1 411
= 16412 16420
= 16411 1
* 17 8694
* 1 16423
* 5 15418
= 16425 59
= 15418 1
* 8694 17
spec 9246 17 9247
* 69 17
= 15424 1194
refl 16430
law 16432
subst 16431 69 8694 8715 16433
= 1 15424
spec 9258 17 9259
subst 16435 16430 16423 16436 16433
subst 16427 16430 16428 16434 16437
subst 16427 16428 16049 16429 16438
refl 16424
law 16440
subst 16426 16423 16049 16439 16441
* 1682 8694
spec 9191 8694 9192
* 70 8694
* 153 990
= 16446 14739
refl 16445
law 16448
subst 16447 70 1682 8536 16449
= 1 16446
spec 8649 8694 9203
subst 16451 16445 16409 16452 16449
subst 16422 16445 16443 16450 16453
subst 16422 16443 16424 16444 16454
subst 16422 16424 16050 16442 16455
refl 16410
law 16457
subst 16421 16409 16050 16456 16458
subst 16413 16414 16065 16419 16459
+ 16395 1
* 117 16461
+ 16411 316
= 16462 16463
spec 9217 16391 9218
spec 16464 5 16465
subst 16408 16410 16065 16460 16466
refl 16405
law 16468
subst 16407 16400 16065 16467 16469
+ 1 16402
= 16403 16471
refl 16401
law 16473
subst 16472 70 1682 8536 16474
subst 16404 16405 16071 16470 16475
spec 9217 1 9218
spec 14170 16392 16477
subst 16399 16401 16071 16476 16478
subst 16399 16071 16052 16088 16479
= 16045 316
= 16044 1
+ 16392 1
+ 16396 5
= 16484 1
+ 16391 13
+ 16395 8
+ 5 16461
= 16487 16488
* 17 5901
+ 16490 8
+ 16490 1
+ 5 16492
= 16491 16493
all 16494
spec 34 16391 1653
spec 16495 1 16496
spec 16489 5 16497
+ 16391 8
+ 16395 18
= 16500 16461
refl 16499
law 16502
subst 16501 8 13 9979 16503
+ 16396 1
+ 16395 25
= 16505 16506
+ 16490 5
+ 16508 1
= 16509 16491
all 16510
spec 23 16391 1653
spec 16511 5 16512
spec 16507 1 16513
subst 16485 16499 16486 16504 16514
subst 16485 16486 16393 16498 16515
= 16044 13
= 16043 1
* 5 16059
* 17 16062
= 16520 1
+ 5 16391
spec 9977 16391 9978
* 5 1682
+ 14154 16524
* 17 1467
+ 14157 16526
= 16527 1
+ 5 16524
+ 17 16526
= 16530 25
= 16526 1
* 64 17
spec 15040 17 15041
* 59 17
* 69 117
= 16536 1194
refl 16535
law 16538
subst 16537 59 64 16138 16539
= 1 16536
spec 84 17 16143
subst 16541 16535 16524 16542 16539
subst 16532 16535 16533 16540 16543
subst 16532 16533 16391 16534 16544
refl 16529
law 16546
subst 16531 16524 16391 16545 16547
+ 1 16526
= 16527 16549
refl 16525
law 16551
subst 16550 14154 5 6964 16552
subst 16528 16529 16522 16548 16553
spec 14186 1682 14187
subst 16521 16525 16522 16554 16555
subst 16521 16522 16392 16523 16556
= 16043 70
refl 465
law 16559
subst 16558 464 16059 16267 16560
subst 16518 16519 16392 16557 16561
refl 466
law 16563
subst 16517 465 16392 16562 16564
subst 16482 16483 16393 16516 16565
refl 467
law 16567
subst 16481 466 16393 16566 16568
subst 16390 16394 16052 16480 16569
refl 468
law 16571
subst 16389 467 16052 16570 16572
subst 16047 16371 16308 16388 16573
subst 16047 16308 16053 16370 16574
subst 16047 16053 470 16307 16575
gen 16576
gen 16577
gen 16578
mp 474 16041 16579
intro 16580
* 10765 5
* 11396 1
s 16583
= 16582 16584
imp 16585 89
all 16586
imp 16587 89
imp 16588 89
all 16589
imp 16590 89
= 58 257
imp 16592 89
all 16593
spec 12191 198 1653
spec 298 1 1653
mp 298 16595 16596
= 118 132
imp 16598 89
all 16599
imp 16600 89
imp 697 191
imp 12038 16602
spec 15694 17 15695
spec 16603 117 16604
+ 198 5
= 16606 17
spec 483 5 1653
+ 6 17
= 16609 1
+ 51 13
+ 173 5
= 1 16612
= 16612 1
+ 6315 5
= 16615 1
+ 51 18
= 16617 294
refl 2417
law 16619
subst 16618 8 13 9979 16620
+ 6315 1
+ 51 25
= 16622 16623
spec 2419 5 2420
spec 16624 1 16625
subst 16616 2417 16611 16621 16626
= 16612 13
= 173 1
+ 5 51
spec 9977 51 9978
= 1 6361
= 6361 1
s 8793
= 6370 198
refl 16634
law 16636
subst 16635 8793 5 8795 16637
addS 5 0
law 16639
subst 16633 16634 6 16638 16640
refl 16630
law 16642
subst 16632 16630 6 16641 16643
subst 16629 16630 2253 16631 16644
refl 7
law 16646
subst 16628 6 2253 16645 16647
subst 16614 2416 16611 16627 16648
subst 16613 7 16611 16649 16647
+ 294 5
spec 2419 1 2420
spec 2418 5 16652
= 16609 42
= 6 1
+ 1 51
spec 15 1 1653
spec 14 51 16657
= 1 16630
= 16630 1
+ 1 0
s 16661
= 16634 198
add0 1
law 16664
refl 16662
law 16666
subst 16663 16661 1 16665 16667
addS 1 0
law 16669
subst 16660 16662 198 16668 16670
refl 16656
law 16672
subst 16659 16656 198 16671 16673
subst 16655 16656 294 16658 16674
refl 16606
law 16676
subst 16654 198 294 16675 16677
subst 16610 16651 16611 16653 16678
subst 16610 16611 7 16650 16679
subst 16610 7 17 1653 16680
mp 16607 16608 16681
intro 16682
mp 485 16605 16683
mp 16601 16684 1653
mp 13511 16597 16685
* 12345 5
s 15964
= 16687 16688
imp 16689 89
all 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
* 10765 1
* 10764 10764
* 10764 16697
s 16698
= 16696 16699
imp 16700 89
all 16701
= 294 10764
imp 16703 89
all 16704
imp 16705 89
spec 409 442 1653
= 294 630
imp 16708 89
all 16709
imp 16710 89
imp 307 16711
imp 13687 16712
spec 314 173 1653
spec 16713 257 16714
mp 13683 16715 13718
mp 12238 16716 1653
mp 16706 16707 16717
* 625 752
s 16719
* 16720 5
s 15949
= 16721 16722
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
all 16727
imp 16728 89
* 623 17
* 623 12344
* 16730 16731
+ 16732 5
* 12345 16733
= 16734 16688
imp 16735 89
all 16736
imp 16737 89
* 361 10764
* 6111 16739
+ 16740 1
spec 16727 16741 1653
* 10765 16741
* 11396 16740
s 16744
= 16743 16745
spec 16736 16740 1653
= 16734 1
* 10765 16740
+ 16749 16696
* 12345 16732
+ 16751 16687
= 16752 1
+ 16749 16699
* 12344 12344
* 12344 16755
s 16756
+ 16751 16757
= 16758 1
* 575 16740
s 16760
+ 16749 16761
* 11334 16732
s 16763
+ 16751 16764
= 16765 1
+ 10765 575
* 16767 16740
s 16768
+ 12345 11334
* 16770 16732
s 16771
* 1 16732
s 16773
= 16772 16774
= 1 11425
= 11425 1
+ 361 173
* 16778 574
s 16779
+ 623 361
* 16781 581
s 16782
= 16783 1
+ 10764 575
s 16785
= 1 16770
+ 12345 1
+ 12344 1
s 16789
= 16788 16790
spec 11 10764 1653
spec 16791 575 16792
refl 16767
law 16794
subst 16787 16767 16786 16793 16795
= 16783 198
* 16781 1
+ 633 366
= 16798 16799
+ 625 5
* 16801 1
+ 12945 59
= 16802 16803
all 16804
spec 80 361 1653
spec 16805 173 16806
spec 16800 574 16807
refl 16780
law 16809
subst 16797 16779 16785 16808 16810
subst 16784 16786 16767 16796 16811
s 7068
= 11425 16813
+ 361 17
s 16815
= 1 16781
addS 361 17
law 16818
refl 16778
law 16820
subst 16817 16778 16816 16819 16821
= 625 198
+ 623 117
= 1 16824
refl 16815
law 16826
subst 16825 16815 132 1653 16827
refl 623
law 16829
subst 16823 132 16815 16828 16830
subst 14320 16816 16778 16822 16831
refl 11396
law 16833
subst 16814 623 16778 16832 16834
subst 16777 16780 16767 16812 16835
subst 16776 11396 16767 16836 16834
refl 16769
law 16838
subst 16775 16767 11396 16837 16839
+ 16749 16760
s 16841
+ 16751 16763
s 16843
= 16844 198
= 1 16771
* 16770 1
* 12345 1
* 11334 1
+ 16848 16849
= 16847 16850
+ 16720 5
* 16852 1
* 16720 1
+ 16854 59
= 16853 16855
all 16856
spec 80 10765 1653
spec 16857 575 16858
spec 16851 16740 16859
refl 16768
law 16861
subst 16846 16768 16841 16860 16862
refl 16842
law 16864
subst 16845 16841 16768 16863 16865
addS 16749 16760
law 16867
subst 16766 16842 16769 16866 16868
subst 16766 16769 16745 16840 16869
+ 16751 198
= 16758 16871
= 1 16763
= 16763 1
* 173 6111
* 574 16739
* 16875 16876
* 581 16731
* 1 16878
= 16879 16756
* 361 16730
= 1 16881
= 16881 1
* 173 5
* 361 16884
* 361 17
* 623 16886
= 16887 633
refl 16885
law 16889
subst 16888 16884 574 1653 16890
+ 16395 1467
+ 8694 16892
+ 5 16893
= 1 16887
= 16887 1
+ 5 8694
* 6317 16897
* 7272 14742
= 16899 1
+ 16897 16892
+ 14742 1
+ 17 16110
= 16902 16903
spec 14068 8694 14069
spec 16904 16892 16905
* 51 16897
* 117 16897
+ 16907 16908
* 51 14742
* 132 14742
+ 16910 16911
= 16912 1
+ 16897 16908
+ 14742 16911
= 16915 16902
= 16911 1
+ 1467 16395
+ 1 988
= 16082 16919
spec 15 1467 1653
spec 16920 16395 16921
* 117 8694
+ 153 16923
* 132 990
+ 151 16925
= 16926 1
+ 1467 16923
+ 988 16925
= 16929 16082
= 16925 1
* 5 411
* 17 3405
= 16933 70
refl 16932
law 16935
subst 16934 411 990 8546 16936
* 1467 17
* 988 1
* 17 7162
= 16939 16940
spec 8650 117 8651
spec 16941 17 16942
* 153 17
* 151 117
= 16945 1194
refl 16944
law 16947
subst 16946 153 1467 15453 16948
= 1 16945
* 151 1
* 132 70
= 16951 16952
spec 7193 5 7194
spec 16953 17 16954
subst 16950 16944 16923 16955 16948
subst 16931 16944 16938 16949 16956
subst 16931 16938 16932 16943 16957
subst 16931 16932 16395 16937 16958
refl 16928
law 16960
subst 16930 16923 16395 16959 16961
+ 1 16925
= 16926 16963
refl 16924
law 16965
subst 16964 153 1467 15453 16966
subst 16927 16928 16918 16962 16967
* 132 25
+ 151 7162
= 16969 16970
* 257 8
+ 939 941
= 16972 16973
all 16974
spec 74 117 1653
spec 16975 5 16976
spec 16971 8694 16977
subst 16917 16924 16918 16968 16978
subst 16917 16918 16892 16922 16979
refl 16914
law 16981
subst 16916 16908 16892 16980 16982
+ 1 16911
= 16912 16984
= 16910 1
* 51 8694
+ 223 16987
+ 2042 15498
= 16989 1
+ 5 16987
+ 17 15498
= 16992 25
spec 56 8694 1653
refl 16991
law 16995
subst 16993 16987 8694 16994 16996
+ 1 15498
= 16989 16998
refl 16988
law 17000
subst 16999 223 5 15512 17001
subst 16990 16991 16897 16997 17002
spec 15519 8694 15520
subst 16986 16988 16897 17003 17004
refl 16909
law 17006
subst 16985 16907 16897 17005 17007
subst 16913 16914 16901 16983 17008
spec 15613 16897 15614
subst 16900 16909 16901 17009 17010
subst 16900 16901 16894 16906 17011
* 6317 16884
* 7272 16886
= 17014 15611
= 16886 1
* 6315 5
* 6317 17
= 17018 1
+ 223 69
+ 2042 411
= 17021 1
+ 5 69
+ 17 411
= 17024 25
refl 17023
law 17026
subst 17025 69 8694 8715 17027
= 17021 16420
refl 17020
law 17030
subst 17029 223 5 15512 17031
subst 17022 17023 16897 17028 17032
= 15593 15596
spec 2257 17 2258
spec 17034 5 17035
subst 17019 17020 16897 17033 17036
= 16886 1682
refl 16884
law 17039
subst 17038 173 6315 6385 17040
subst 17016 17017 16897 17037 17041
refl 17013
law 17043
subst 17015 16884 16897 17042 17044
* 1 16886
= 16887 17046
subst 17047 361 6317 15100 16890
subst 16896 17013 16898 17045 17048
subst 16896 16898 16894 17012 17049
subst 16895 16885 16894 17050 16890
+ 5 1467
* 6315 17052
+ 17 988
* 6317 17054
= 17055 1
+ 8694 16395
+ 17052 17057
+ 990 16490
+ 17054 17059
= 17060 1
+ 1467 17057
+ 5 17062
+ 988 17059
+ 17 17064
= 17065 25
= 17064 1
+ 8694 16918
+ 988 16490
+ 990 17069
= 17070 16110
refl 17068
law 17072
subst 17071 16918 16892 16922 17073
+ 988 16110
+ 990 16082
= 17075 17076
+ 859 8
+ 5 8685
= 17078 17079
all 17080
spec 34 1467 1653
spec 17081 8694 17082
spec 17077 16395 17083
subst 17067 17068 16893 17074 17084
refl 17063
law 17086
subst 17066 17062 16893 17085 17087
+ 17054 1
+ 17 16082
= 17089 17090
spec 14068 1467 14069
spec 17091 17057 17092
subst 17061 17063 16894 17088 17093
* 51 17052
* 17 17052
+ 17095 17096
* 51 17054
* 117 17054
+ 17098 17099
= 17100 1
+ 17052 17096
+ 17054 17099
= 17103 17089
= 17099 1
+ 69 16526
* 117 988
+ 411 17107
= 17108 1
+ 8694 16526
+ 990 17107
= 17111 16110
= 17107 1
* 8694 117
spec 9246 117 9247
* 411 132
= 17116 6152
refl 16536
law 17118
subst 17117 69 8694 8715 17119
= 1 17116
spec 9258 117 9259
subst 17121 16536 16526 17122 17119
subst 17113 16536 17114 17120 17123
subst 17113 17114 16395 17115 17124
refl 17110
law 17126
subst 17112 16526 16395 17125 17127
+ 1 17107
= 17108 17129
refl 17106
law 17131
subst 17130 69 8694 8715 17132
subst 17109 17110 17057 17128 17133
* 117 25
+ 411 316
= 17135 17136
spec 9217 5 9218
spec 17137 1467 17138
subst 17105 17106 17057 17134 17139
refl 17102
law 17141
subst 17104 17096 17057 17140 17142
+ 1 17099
= 17100 17144
= 17098 1
+ 223 16204
* 51 988
+ 2042 17148
= 17149 1
+ 5 16204
+ 17 17148
= 17152 25
spec 56 1467 1653
refl 17151
law 17155
subst 17153 16204 1467 17154 17156
+ 1 17148
= 17149 17158
refl 17147
law 17160
subst 17159 223 5 15512 17161
subst 17150 17151 17052 17157 17162
spec 15519 1467 15520
subst 17146 17147 17052 17163 17164
refl 17097
law 17166
subst 17145 17095 17052 17165 17167
subst 17101 17102 17058 17143 17168
spec 17034 17052 17035
subst 17056 17097 17058 17169 17170
subst 17056 17058 16894 17094 17171
* 6315 6111
* 6317 16730
= 17174 15593
= 16730 1
* 6317 5
* 7272 17
= 17178 1
+ 223 153
+ 2042 151
= 17181 1
+ 5 153
+ 17 151
= 17184 25
refl 17183
law 17186
subst 17185 153 1467 15453 17187
+ 1 151
= 17181 17189
refl 17180
law 17191
subst 17190 223 5 15512 17192
subst 17182 17183 17052 17188 17193
spec 15613 5 15614
subst 17179 17180 17052 17194 17195
= 16730 1682
refl 6111
law 17198
subst 17197 361 6317 15100 17199
subst 17176 17177 17052 17196 17200
refl 17173
law 17202
subst 17175 6111 17052 17201 17203
* 1 16730
= 16881 17205
refl 16875
law 17207
subst 17206 173 6315 6385 17208
subst 16883 17173 17053 17204 17209
subst 16883 17053 16894 17172 17210
subst 16883 16894 16885 17051 17211
subst 16883 16885 10764 16891 17212
subst 16882 16875 10764 17213 17208
* 12344 1
= 17215 16756
= 1 16878
= 16878 1
* 574 361
* 17219 10764
* 581 623
* 17221 12344
* 1 12344
= 17222 17223
= 5391 7068
spec 66 574 1653
spec 17225 361 17226
refl 17220
law 17228
subst 17224 17219 10764 17227 17229
= 1 17222
* 17221 1
* 581 633
= 17232 17233
* 5419 1
* 752 59
= 17235 17236
all 17237
spec 86 574 1653
spec 17238 361 17239
spec 17234 10764 17240
subst 17231 17220 16876 17241 17229
subst 17218 17220 16697 17230 17242
refl 16876
law 17244
subst 17217 16876 16697 17243 17245
refl 16698
law 17247
subst 17216 16697 16876 17246 17248
subst 16880 10764 16875 17214 17249
* 16730 1
* 11334 17251
* 16881 5391
= 17252 17253
* 11380 59
* 630 5421
= 17255 17256
all 17257
* 7855 59
* 1167 70
= 17259 17260
all 17261
all 17262
spec 417 173 1653
spec 17263 574 17264
spec 17258 6111 17265
spec 17254 16739 17266
subst 16874 16877 16698 17250 17267
refl 16760
law 17269
subst 16873 16760 16698 17268 17270
refl 16754
law 17272
subst 16872 16698 16760 17271 17273
subst 16759 16762 16745 16870 17274
+ 16751 1
= 16752 17276
refl 16750
law 17278
subst 17277 16696 16699 1653 17279
subst 16753 16754 16745 17275 17280
+ 16732 1
* 12345 17282
+ 16751 16848
= 17283 17284
* 16720 8
+ 16721 16854
= 17286 17287
all 17288
spec 74 10765 1653
spec 17289 16740 17290
spec 17285 1 17291
subst 16748 16750 16745 17281 17292
mp 16746 16747 17293
intro 17294
mp 16738 16742 17295
intro 17296
mp 16729 1653 17297
intro 17298
gen 17299
mp 16702 16718 17300
intro 17301
dne 17302
mp 16695 1653 17303
intro 17304
gen 17305
mp 16594 16686 17306
intro 17307
dne 17308
mp 16591 1653 17309
intro 17310
gen 17311
mp 440 1653 17312
intro 17313
dne 17314
intro 17315
intro 17316
intro 17317
intro 17318
gen 17319
gen 17320
gen 17321
gen 17322
mp 463 16581 17323
intro 17324
* 3405 69
= 17326 1
* 117 83
* 117 69
* 132 17329
= 17330 1
* 117 15039
* 151 153
= 1 17333
spec 16953 70 16954
refl 413
law 17336
subst 17334 413 17332 17335 17337
= 17330 7162
= 17329 1
* 17 153
= 1 17341
= 17341 1
= 17341 70
refl 15039
law 17345
subst 17344 70 1682 8536 17346
subst 17343 16524 16391 16545 17347
subst 17342 15039 16391 17348 17346
* 17 64
= 16923 1
* 1 69
= 16932 59
refl 17352
law 17354
subst 17353 69 8694 8715 17355
* 1682 5
spec 9191 5 9192
* 70 5
= 16944 1682
refl 17359
law 17361
subst 17360 70 1682 8536 17362
= 1 16944
spec 8649 5 9203
subst 17364 17359 17350 17365 17362
subst 17351 17359 17357 17363 17366
subst 17351 17357 17352 17358 17367
subst 17351 17352 16391 17356 17368
= 17329 316
refl 83
law 17371
subst 17370 59 64 16138 17372
subst 17340 17350 16391 17369 17373
subst 17340 16391 15039 17349 17374
refl 17328
law 17376
subst 17339 83 15039 17375 17377
subst 17331 17332 413 17338 17378
spec 15433 59 15434
subst 17327 17328 413 17379 17380
gen 17381
gen 17382
gen 17383
gen 17384
mp 418 17325 17385
intro 17386
spec 400 1 1653
mp 307 17388 1653
* 173 1
* 17 16048
s 17391
= 17390 17392
imp 17393 89
all 17394
imp 17395 89
s 59
* 6 17397
= 17398 404
spec 17394 17397 1653
s 64
* 198 17401
* 1 1
* 1 17403
s 17404
= 17402 17405
subst 3164 5 198 1653 3361
* 6 5
s 17408
* 11011 17409
= 17410 1
+ 17403 17404
+ 17403 17412
+ 17403 17413
+ 1 17414
+ 1 17415
+ 1 17416
+ 51 17417
+ 51 17418
* 198 198
* 198 17420
s 17421
* 6 6
* 6 17423
s 17424
= 1 17425
= 17425 1
+ 17418 51
+ 402 403
+ 402 17429
+ 402 17430
+ 5 17431
+ 5 17432
+ 5 17433
+ 51 17434
+ 17435 51
= 17436 1
+ 17417 51
+ 51 17438
+ 17434 51
+ 51 17440
= 17441 294
= 17440 1
+ 51 17416
+ 1 17444
spec 15549 17416 15551
+ 17416 51
+ 1 17447
+ 17433 51
+ 5 17449
= 17450 8
= 17449 1
+ 51 17415
+ 1 17453
spec 15549 17415 15551
+ 17415 51
+ 1 17456
+ 17432 51
+ 5 17458
= 17459 8
= 17458 1
+ 51 17414
+ 1 17462
spec 15549 17414 15551
+ 17414 51
+ 1 17465
+ 17431 51
+ 5 17467
= 17468 8
= 17467 1
+ 51 17413
+ 17403 17471
+ 402 294
+ 402 1
+ 51 17474
= 17473 17475
+ 16048 8
+ 16048 1
+ 5 17478
= 17477 17479
all 17480
spec 34 17403 1653
spec 17481 51 17482
spec 17476 17413 17483
+ 17413 51
+ 17403 17485
+ 17430 51
+ 402 17487
= 17488 17474
= 17487 1
+ 51 17412
+ 17403 17491
spec 17476 17412 17483
+ 17412 51
+ 17403 17494
+ 17429 51
+ 402 17496
= 17497 17474
= 17496 1
+ 51 17404
+ 17403 17500
spec 17476 17404 17483
+ 17404 51
+ 17403 17503
+ 403 51
+ 402 17505
= 17506 17474
+ 403 1
+ 1 403
= 17508 17509
spec 15 17404 1653
spec 17510 51 17511
refl 17504
law 17513
subst 17507 17503 17500 17512 17514
+ 17429 1
+ 402 17508
= 17516 17517
+ 16048 5
+ 17519 1
= 17520 17477
all 17521
spec 23 17403 1653
spec 17522 17404 17523
spec 17518 51 17524
subst 17499 17504 17501 17515 17525
subst 17499 17501 17491 17502 17526
refl 17495
law 17528
subst 17498 17494 17491 17527 17529
+ 17430 1
+ 402 17516
= 17531 17532
spec 17522 17412 17523
spec 17533 51 17534
subst 17490 17495 17492 17530 17535
subst 17490 17492 17471 17493 17536
refl 17486
law 17538
subst 17489 17485 17471 17537 17539
+ 17431 1
+ 402 17531
= 17541 17542
spec 17522 17413 17523
spec 17543 51 17544
subst 17470 17486 17472 17540 17545
subst 17470 17472 17462 17484 17546
refl 17466
law 17548
subst 17469 17465 17462 17547 17549
+ 17432 1
+ 5 17541
= 17551 17552
spec 22 17414 14104
spec 17553 51 17554
subst 17461 17466 17463 17550 17555
subst 17461 17463 17453 17464 17556
refl 17457
law 17558
subst 17460 17456 17453 17557 17559
+ 17433 1
+ 5 17551
= 17561 17562
spec 22 17415 14104
spec 17563 51 17564
subst 17452 17457 17454 17560 17565
subst 17452 17454 17444 17455 17566
refl 17448
law 17568
subst 17451 17447 17444 17567 17569
+ 17434 1
+ 5 17561
= 17571 17572
spec 22 17416 14104
spec 17573 51 17574
subst 17443 17448 17445 17570 17575
subst 17443 17445 17418 17446 17576
refl 17439
law 17578
subst 17442 17438 17418 17577 17579
+ 17435 1
+ 51 17571
= 17581 17582
spec 2419 17417 2420
spec 17583 51 17584
subst 17437 17439 17419 17580 17585
s 17418
= 1 17436
+ 17418 0
s 17589
+ 17435 0
s 17591
= 17592 198
add0 17418
law 17594
refl 17590
law 17596
subst 17593 17589 17418 17595 17597
addS 17418 0
law 17599
subst 17437 17590 17587 17598 17600
refl 17428
law 17602
subst 17588 17428 17587 17601 17603
= 17425 198
= 17424 1
+ 1 17403
+ 1 17607
+ 51 17608
* 294 17609
+ 5 402
+ 5 17611
+ 51 17612
* 2253 17613
= 17614 1
+ 1 17413
+ 17609 17616
+ 5 17430
+ 17613 17618
= 17619 1
+ 17608 17616
+ 51 17621
+ 17612 17618
+ 51 17623
= 17624 294
= 17623 1
+ 17607 17616
+ 1 17627
+ 17611 17618
+ 5 17629
= 17630 8
= 17629 1
+ 17403 17616
+ 1 17633
+ 402 17618
+ 5 17635
= 17636 8
+ 402 8
+ 5 17474
= 17638 17639
spec 17481 1 17482
spec 17640 17413 17641
refl 17634
law 17643
subst 17637 17633 17415 17642 17644
+ 17611 1
= 17646 17639
spec 22 17403 14104
spec 17647 17616 17648
subst 17632 17634 17416 17645 17649
refl 17628
law 17651
subst 17631 17627 17416 17650 17652
+ 17612 1
+ 5 17646
= 17654 17655
spec 22 17607 14104
spec 17656 17616 17657
subst 17626 17628 17417 17653 17658
refl 17622
law 17660
subst 17625 17621 17417 17659 17661
+ 17613 1
+ 51 17654
= 17663 17664
spec 2419 17608 2420
spec 17665 17616 17666
subst 17620 17622 17418 17662 17667
* 51 17609
* 1 17609
+ 17669 17670
* 51 17613
* 5 17613
+ 17672 17673
= 17674 1
+ 17609 17670
+ 17613 17673
= 17677 17663
= 17673 1
* 1 17608
+ 52 17680
* 5 17612
+ 14154 17682
= 17683 1
+ 1 17680
+ 5 17682
= 17686 8
= 17682 1
* 1 17607
+ 17403 17689
* 5 17611
+ 402 17691
= 17692 17474
* 5 8
+ 402 59
= 17694 17695
spec 73 1 14207
spec 17696 17403 17697
refl 17690
law 17699
subst 17693 17689 17412 17698 17700
spec 17696 17607 17697
subst 17688 17690 17413 17701 17702
refl 17685
law 17704
subst 17687 17680 17413 17703 17705
+ 1 17682
= 17683 17707
refl 17681
law 17709
subst 17708 52 1 14215 17710
subst 17684 17685 17616 17706 17711
spec 14222 17608 14223
subst 17679 17681 17616 17712 17713
refl 17676
law 17715
subst 17678 17670 17616 17714 17716
+ 1 17673
= 17674 17718
= 17672 1
* 51 17608
+ 3372 17721
* 51 17612
+ 3372 17723
= 17724 1
+ 51 17721
+ 51 17723
= 17727 294
= 17723 1
* 51 17607
+ 55 17730
* 51 17611
+ 223 17732
= 17733 1
+ 1 17730
+ 5 17732
= 17736 8
= 17732 1
* 51 17403
+ 55 17739
* 51 402
+ 223 17741
= 17742 1
+ 1 17739
+ 5 17741
= 17745 8
spec 56 17403 1653
refl 17744
law 17748
subst 17746 17739 17403 17747 17749
+ 1 17741
= 17742 17751
refl 17740
law 17753
subst 17752 55 1 5937 17754
subst 17743 17744 17607 17750 17755
spec 4315 1 4316
spec 4314 17403 17757
subst 17738 17740 17607 17756 17758
refl 17735
law 17760
subst 17737 17730 17607 17759 17761
+ 1 17732
= 17733 17763
refl 17731
law 17765
subst 17764 55 1 5937 17766
subst 17734 17735 17608 17762 17767
spec 4314 17607 17757
subst 17729 17731 17608 17768 17769
refl 17726
law 17771
subst 17728 17721 17608 17770 17772
+ 1 17723
= 17724 17774
refl 17722
law 17776
subst 17775 3372 51 3373 17777
subst 17725 17726 17609 17773 17778
spec 4311 17608 4317
subst 17720 17722 17609 17779 17780
refl 17671
law 17782
subst 17719 17669 17609 17781 17783
subst 17675 17676 17617 17717 17784
spec 2257 1 2258
spec 2256 17609 17786
subst 17615 17671 17617 17785 17787
subst 17615 17617 17418 17668 17788
* 294 17420
* 2253 17423
= 17791 2254
= 17423 1
* 294 294
* 2253 2253
= 17795 1
+ 294 17607
spec 2418 17607 16652
* 1 294
+ 4309 17799
* 51 2253
* 5 2253
+ 17801 17802
= 17803 1
+ 294 17799
+ 2253 17802
= 17806 2416
= 17802 1
+ 52 17403
+ 14154 402
+ 1 402
= 17810 17811
refl 17809
law 17813
subst 17812 52 1 14215 17814
spec 14222 1 14223
subst 17808 17809 17607 17815 17816
refl 17805
law 17818
subst 17807 17799 17607 17817 17819
+ 1 17802
= 17803 17821
= 17801 1
+ 3372 223
= 17824 1
+ 51 55
+ 51 223
= 17827 294
refl 17826
law 17829
subst 17828 55 1 5937 17830
+ 1 223
= 17824 17832
refl 4310
law 17834
subst 17833 3372 51 3373 17835
subst 17825 17826 294 17831 17836
spec 4311 1 4317
subst 17823 4310 294 17837 17838
refl 17800
law 17840
subst 17822 4309 294 17839 17841
subst 17804 17805 17797 17820 17842
spec 2256 294 17786
subst 17796 17800 17797 17843 17844
subst 17796 17797 17609 17798 17845
* 294 198
* 2253 6
= 17848 2254
refl 17847
law 17850
subst 17849 198 294 16675 17851
* 1 6
= 17423 17853
refl 17420
law 17855
subst 17854 198 294 16675 17856
subst 17793 17847 17794 17852 17857
subst 17793 17794 17609 17846 17858
refl 17790
law 17860
subst 17792 17420 17609 17859 17861
* 1 17423
= 17424 17863
refl 17421
law 17865
subst 17864 198 294 16675 17866
subst 17606 17790 17610 17862 17867
subst 17606 17610 17418 17789 17868
refl 17422
law 17870
subst 17605 17421 17418 17869 17871
subst 17427 17587 17428 17604 17872
subst 17427 17428 17419 17586 17873
subst 17426 17422 17419 17874 17871
+ 51 17607
* 2414 17876
+ 51 2253
+ 51 17611
* 17878 17879
= 17880 1
+ 1 17616
+ 51 17882
+ 17876 17883
+ 5 17618
+ 51 17885
+ 17879 17886
= 17887 1
+ 17607 17883
+ 51 17889
+ 17611 17886
+ 51 17891
= 17892 294
= 17891 1
+ 17403 17883
+ 1 17895
+ 402 17886
+ 5 17897
= 17898 8
= 17897 1
+ 17403 17882
+ 51 17901
+ 402 17885
+ 51 17903
= 17904 294
= 17903 1
spec 17640 17616 17641
subst 17906 17634 17416 17645 17907
refl 17902
law 17909
subst 17905 17901 17416 17908 17910
spec 17476 17882 17483
subst 17900 17902 17444 17911 17912
refl 17896
law 17914
subst 17899 17895 17444 17913 17915
spec 17647 17883 17648
subst 17894 17896 17445 17916 17917
subst 17894 17445 17418 17446 17918
refl 17890
law 17920
subst 17893 17889 17418 17919 17921
+ 17879 1
+ 51 17646
= 17923 17924
spec 2419 17607 2420
spec 17925 17883 17926
subst 17888 17890 17419 17922 17927
* 51 17876
* 294 17876
+ 17929 17930
* 51 17879
* 2253 17879
+ 17932 17933
= 17934 1
+ 17876 17930
+ 17879 17933
= 17937 17923
= 17933 1
+ 1 17412
+ 17876 17940
+ 5 17429
+ 17879 17942
= 17943 1
+ 17607 17940
+ 51 17945
+ 17611 17942
+ 51 17947
= 17948 294
= 17947 1
+ 17403 17940
+ 1 17951
+ 402 17942
+ 5 17953
= 17954 8
spec 17640 17412 17641
refl 17952
law 17957
subst 17955 17951 17616 17956 17958
spec 17647 17940 17648
subst 17950 17952 17882 17959 17960
refl 17946
law 17962
subst 17949 17945 17882 17961 17963
spec 17925 17940 17926
subst 17944 17946 17883 17964 17965
* 1 17876
+ 17929 17967
* 5 17879
+ 17932 17969
= 17970 1
+ 17876 17967
+ 17879 17969
= 17973 17923
= 17969 1
+ 52 17689
+ 14154 17691
= 17977 1
+ 1 17689
+ 5 17691
= 17980 8
refl 17979
law 17982
subst 17981 17689 17412 17698 17983
+ 1 17691
= 17977 17985
refl 17976
law 17987
subst 17986 52 1 14215 17988
subst 17978 17979 17940 17984 17989
spec 14222 17607 14223
subst 17975 17976 17940 17990 17991
refl 17972
law 17993
subst 17974 17967 17940 17992 17994
+ 1 17969
= 17970 17996
= 17932 1
+ 3372 17730
+ 3372 17732
= 18000 1
+ 51 17730
+ 51 17732
= 18003 294
refl 18002
law 18005
subst 18004 17730 17607 17759 18006
= 18000 17763
refl 17999
law 18009
subst 18008 3372 51 3373 18010
subst 18001 18002 17876 18007 18011
spec 4311 17607 4317
subst 17998 17999 17876 18012 18013
refl 17968
law 18015
subst 17997 17929 17876 18014 18016
subst 17971 17972 17941 17995 18017
spec 2256 17876 17786
subst 17939 17968 17941 18018 18019
subst 17939 17941 17883 17966 18020
refl 17936
law 18022
subst 17938 17930 17883 18021 18023
+ 1 17933
= 17934 18025
refl 17931
law 18027
subst 18026 17929 17876 18014 18028
subst 17935 17936 17884 18024 18029
* 17878 1
+ 55 2254
= 18031 18032
spec 2257 294 2258
spec 18033 17876 18034
subst 17881 17931 17884 18030 18035
subst 17881 17884 17419 17928 18036
* 198 1
s 18038
* 2414 18039
* 17878 17409
= 18041 18031
= 17409 1
+ 17607 51
+ 17611 51
= 18045 1
+ 51 17403
+ 1 18047
spec 15549 17403 15551
+ 17403 51
+ 1 18050
+ 402 51
+ 5 18052
= 18053 8
= 17474 17811
spec 15 17403 1653
spec 18055 51 18056
refl 18051
law 18058
subst 18054 18050 18047 18057 18059
spec 17647 51 17648
subst 18046 18051 18048 18060 18061
subst 18046 18048 17876 18049 18062
s 17607
= 1 18045
+ 17607 0
s 18066
+ 17611 0
s 18068
= 18069 198
add0 17607
law 18071
refl 18067
law 18073
subst 18070 18066 17607 18072 18074
addS 17607 0
law 18076
subst 18046 18067 18064 18075 18077
refl 18044
law 18079
subst 18065 18044 18064 18078 18080
= 17409 198
= 17408 1
* 294 1
* 2253 5
= 18085 1
+ 55 17403
+ 223 402
= 18088 17811
refl 18087
law 18090
subst 18089 55 1 5937 18091
spec 2256 1 17786
subst 18086 18087 17607 18092 18093
= 17408 64
refl 18038
law 18096
subst 18095 198 294 16675 18097
subst 18083 18084 17607 18094 18098
refl 18039
law 18100
subst 18082 18038 17607 18099 18101
subst 18043 18064 18044 18081 18102
subst 18043 18044 17876 18063 18103
refl 18040
law 18105
subst 18042 18039 17876 18104 18106
* 1 17409
= 17410 18108
s 198
= 11011 1
+ 294 51
+ 2253 51
= 18113 1
+ 51 16656
+ 51 16630
= 18116 294
refl 18115
law 18118
subst 18117 16656 294 16658 18119
spec 2418 51 16652
subst 18114 18115 2414 18120 18121
s 294
= 1 18113
+ 294 0
s 18125
+ 2253 0
s 18127
= 18128 198
add0 294
law 18130
refl 18126
law 18132
subst 18129 18125 294 18131 18133
addS 294 0
law 18135
subst 18114 18126 18123 18134 18136
refl 18112
law 18138
subst 18124 18112 18123 18137 18139
= 11011 198
refl 18110
law 18142
subst 18141 198 294 16675 18143
subst 18111 18123 18112 18140 18144
subst 18111 18112 2414 18122 18145
* 18110 18039
refl 18147
law 18148
subst 18109 18110 2414 18146 18149
subst 17411 18040 17877 18107 18150
subst 17411 17877 17419 18037 18151
subst 17411 17419 17422 17875 18152
subst 17406 198 5 17407 18153
mp 17399 17400 18154
intro 18155
mp 17396 1653 18156
intro 18157
gen 18158
mp 201 17389 18159
intro 18160
dne 18161
intro 18162
gen 18163
mp 410 17387 18164
intro 18165
spec 203 1 1653
= 0 1
imp 18168 89
imp 307 18169
spec 194 0 1653
spec 18170 1 18171
mp 307 18172 1653
subst 3130 1 0 1653 3136
mp 18168 18173 18174
intro 18175
mp 197 18167 18176
intro 18177
gen 18178
mp 401 18166 18179
intro 18180
imp 388 89
all 18182
= 12738 17
imp 18184 89
all 18185
imp 18186 89
imp 18187 89
imp 678 18188
imp 18189 89
imp 18190 89
all 18191
imp 18192 89
* 198 5
spec 378 18194 1653
spec 18193 17 18195
imp 686 89
all 18197
imp 18198 89
spec 18197 1 1653
imp 12745 686
* 443 1
+ 18202 5
= 18203 574
imp 18204 89
all 18205
imp 18206 89
imp 18207 89
imp 10481 18208
imp 18209 89
imp 18210 10490
all 18211
= 381 581
imp 18213 89
all 18214
imp 18215 89
imp 18216 89
imp 247 18217
imp 18218 89
= 581 249
imp 18220 89
all 18221
imp 18222 89
imp 18223 89
imp 247 18224
imp 18225 89
imp 18219 18226
all 18227
all 18228
spec 392 117 1653
spec 18229 17 18230
spec 18212 5 18231
spec 18201 1 18232
mp 388 18233 1653
mp 256 18200 18234
intro 18235
mp 18199 1653 18236
intro 18237
gen 18238
mp 18183 18196 18239
intro 18240
dne 18241
gen 18242
gen 18243
gen 18244
mp 399 18181 18245
intro 18246
mp 387 1653 12884
intro 18248
dne 18249
mp 247 1653 18250
mp 385 1653 1653
intro 18252
intro 18253
mp 387 1653 18254
intro 18255
dne 18256
spec 526 1 1653
= 257 1
= 1 12897
subst 18260 381 132 1653 12908
subst 18259 381 249 12909 18261
mp 250 18258 18262
intro 18263
mp 528 1653 18264
intro 18265
gen 18266
mp 384 18257 18267
intro 18268
dne 18269
mp 253 18251 18270
intro 18271
intro 18272
gen 18273
gen 18274
gen 18275
gen 18276
mp 393 18247 18277
intro 18278
= 367 173
imp 18280 89
all 18281
imp 18282 89
imp 18283 89
imp 365 18284
imp 18285 89
imp 18286 89
all 18287
imp 18288 89
imp 377 18289
all 18290
= 7 173
imp 18292 89
all 18293
imp 18294 89
+ 17390 5
= 18296 0
imp 18297 89
all 18298
imp 18299 89
imp 18300 89
imp 18295 18301
imp 18302 89
imp 18303 89
all 18304
imp 18305 89
ind 377
+ 58 0
= 18308 0
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
imp 298 18313
imp 18314 89
spec 18304 0 1653
mp 298 1653 16596
* 198 0
+ 18318 0
= 18319 0
spec 18310 0 1653
* 6 0
+ 18322 0
= 18323 1
mul0 198
law 18325
add0 18318
law 18327
subst 18324 18318 0 18326 18328
mp 18320 18321 18329
intro 18330
mp 18312 18317 18331
intro 18332
mp 18315 18316 18333
intro 18334
mp 18306 18307 18335
+ 633 5
= 18337 361
imp 18338 89
all 18339
imp 18340 89
imp 18341 89
imp 15716 18342
imp 18343 89
imp 18344 89
all 18345
imp 18346 89
mp 371 1653 1653
intro 18348
intro 18349
mp 373 1653 18350
intro 18351
dne 18352
+ 12945 5
= 18354 623
imp 18355 89
all 18356
imp 18357 89
imp 18358 89
imp 15807 18359
imp 18360 89
imp 18361 89
all 18362
imp 18363 89
= 6 361
imp 18365 89
= 10704 623
imp 18367 89
all 18368
imp 18369 89
+ 633 173
= 18371 361
imp 18372 89
all 18373
imp 18374 89
imp 18375 89
imp 18370 18376
imp 18377 89
spec 18362 6 1653
imp 16629 89
= 10709 5
imp 18381 89
all 18382
imp 18383 89
imp 18380 18384
imp 8053 18385
spec 215 6 1653
spec 18386 361 18387
mp 12059 18388 1653
mp 18366 18389 1653
mp 18370 1653 18390
+ 366 6
= 18392 173
spec 18373 1 1653
+ 630 173
= 18395 1
s 367
s 12930
= 18398 198
refl 18397
law 18400
subst 18399 367 17 1653 18401
addS 366 5
law 18403
subst 18396 18397 173 18402 18404
mp 18393 18394 18405
intro 18406
mp 18375 18391 18407
intro 18408
mp 18378 18379 18409
intro 18410
mp 18364 1653 18411
intro 18412
+ 633 0
= 18414 361
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
imp 13687 18419
imp 18420 89
spec 18362 0 1653
spec 298 117 1653
mp 13687 1653 18423
* 361 198
+ 18425 0
= 18426 173
spec 18416 198 1653
+ 13372 0
= 18429 1
+ 366 361
= 13213 1
+ 64 1
+ 64 173
= 18433 18434
= 1 623
= 1 173
refl 6
law 18438
subst 18437 6 361 1653 18439
refl 361
law 18441
subst 18436 361 6 18440 18442
+ 58 6
refl 18444
law 18445
subst 18435 6 361 18443 18446
subst 18432 18392 173 18405 18447
mulS 361 1
law 18449
add0 18425
law 18451
subst 18430 18425 18431 18450 18452
subst 18430 18431 173 18448 18453
mp 18427 18428 18454
intro 18455
mp 18418 18424 18456
intro 18457
mp 18421 18422 18458
intro 18459
mp 18364 1653 18460
intro 18461
mp 18366 18413 18462
intro 18463
dne 18464
mp 18364 1653 18465
intro 18466
gen 18467
mp 370 18353 18468
intro 18469
dne 18470
intro 18471
mp 373 1653 13103
intro 18473
dne 18474
mp 365 18472 18475
mp 18347 1653 18476
intro 18477
gen 18478
mp 376 1653 18479
intro 18480
dne 18481
intro 18482
gen 18483
mp 18291 18336 18484
gen 18485
mp 379 18279 18486
intro 18487
= 8 361
imp 18489 89
all 18490
imp 18491 89
imp 18492 346
imp 307 18493
all 18494
imp 18495 350
imp 18496 89
imp 18497 89
imp 307 18498
imp 18499 89
imp 18500 89
all 18501
imp 18502 89
imp 358 18503
all 18504
imp 902 346
imp 307 18506
all 18507
imp 18508 205
imp 18509 89
imp 18510 89
imp 307 18511
imp 18512 89
imp 18513 89
all 18514
imp 18515 89
ind 358
= 59 173
imp 18518 89
all 18519
imp 18520 89
imp 902 18521
imp 307 18522
all 18523
imp 107 89
imp 18524 18525
imp 18526 89
imp 18527 89
imp 298 18528
imp 18529 89
spec 18514 198 1653
= 294 0
imp 18532 89
all 18533
imp 18534 89
spec 186 0 1653
imp 113 307
imp 303 18537
all 18538
spec 130 51 1653
spec 18539 1 18540
spec 18538 0 18541
mp 307 18542 1653
mp 902 18543 1653
mp 18535 18536 18544
intro 18545
dne 18546
intro 18547
intro 18548
gen 18549
mp 18524 1653 18550
mp 107 18551 12720
intro 18552
mp 18527 18317 18553
intro 18554
mp 18530 18531 18555
intro 18556
mp 18516 18517 18557
= 8 623
imp 18559 89
all 18560
imp 18561 89
imp 18562 346
imp 307 18563
all 18564
imp 697 89
imp 18565 18566
imp 18567 89
imp 18568 89
imp 307 18569
imp 18570 89
imp 18571 89
all 18572
imp 18573 89
* 5 173
= 294 18575
imp 18576 89
all 18577
imp 18578 89
* 17 361
= 59 18580
imp 18581 89
all 18582
imp 18583 89
imp 18492 18584
imp 307 18585
all 18586
= 118 18575
imp 18588 89
all 18589
imp 18590 89
imp 18591 89
imp 18587 18592
imp 18593 89
imp 18594 89
imp 18579 18595
imp 18596 89
spec 18572 17853 1653
= 294 173
imp 18599 89
all 18600
imp 18601 89
spec 314 1 1653
spec 313 6 18603
mp 307 18604 1653
spec 298 5 1653
mp 18602 18605 18606
mp 18579 1653 18607
imp 18437 89
= 70 117
imp 18610 89
all 18611
imp 18612 89
= 70 153
imp 18614 89
all 18615
imp 18616 89
imp 18613 18617
spec 327 1 1653
spec 326 5 18619
spec 18618 173 18620
imp 426 478
imp 307 18622
spec 18623 1 1653
mp 307 18624 1653
spec 329 17 15930
spec 214 173 13469
mp 18492 18627 1653
mp 18609 18628 1653
mp 365 18626 18629
mp 342 18625 18630
mp 346 18621 18631
mp 18584 1653 18632
intro 18633
= 64 18575
spec 18582 5 1653
= 1682 18580
subst 3130 1 173 1653 3136
* 1 361
= 366 18639
spec 66 173 1653
spec 18640 5 18641
subst 18637 173 1 18638 18642
mp 18635 18636 18643
intro 18644
mp 18584 1653 18645
intro 18646
mp 18609 18634 18647
intro 18648
dne 18649
intro 18650
intro 18651
gen 18652
mp 18587 1653 18653
= 8 18575
imp 18655 89
all 18656
imp 18657 89
spec 11861 1 11862
spec 13630 17853 18659
mp 126 18660 1653
spec 337 1 1653
spec 336 6 18662
mp 18602 18663 18606
mp 18658 18661 18664
mp 18591 18654 18665
intro 18666
mp 18594 18608 18667
intro 18668
mp 18597 18598 18669
intro 18670
intro 18671
mp 126 1653 1653
intro 18673
intro 18674
mp 351 1653 18675
intro 18676
dne 18677
mp 126 18672 18678
intro 18679
mp 349 1653 1653
intro 18681
intro 18682
mp 351 1653 18683
intro 18684
dne 18685
mp 349 18680 18686
intro 18687
mp 352 1653 1653
intro 18689
intro 18690
mp 354 1653 18691
intro 18692
dne 18693
mp 352 18688 18694
intro 18695
mp 354 1653 12016
intro 18697
dne 18698
mp 307 18696 18699
intro 18700
mp 355 18701 1653
mp 18574 1653 18702
intro 18703
gen 18704
mp 357 1653 18705
intro 18706
dne 18707
intro 18708
gen 18709
mp 18505 18558 18710
gen 18711
mp 360 18488 18712
intro 18713
+ 14157 1
= 18715 69
imp 18716 89
all 18717
imp 18718 89
= 25 14157
imp 18720 89
all 18721
imp 18722 89
= 118 14934
imp 18724 89
all 18725
imp 18726 89
+ 14934 1
= 18728 5
imp 18729 89
all 18730
imp 18731 89
imp 18732 126
imp 18727 18733
spec 13631 14154 13632
spec 18734 59 18735
= 5 14154
spec 13472 14154 13473
= 1 14157
refl 14154
law 18740
subst 18739 14154 5 6964 18741
mp 18737 18738 18742
mp 18723 18736 18743
= 18728 153
imp 18745 89
all 18746
imp 18747 89
imp 307 18748
imp 15738 18749
= 152 7157
imp 18751 89
all 18752
imp 18753 89
imp 113 18754
imp 13679 18755
all 18756
= 6321 117
imp 18758 89
all 18759
imp 18760 89
= 10172 153
imp 18762 89
all 18763
imp 18764 89
imp 113 18765
imp 18761 18766
all 18767
all 18768
spec 162 5 1653
spec 18769 5 18770
spec 18757 51 18771
spec 18750 1 18772
mp 12051 18773 12053
mp 307 18774 1653
mp 18719 18744 18775
intro 18776
gen 18777
gen 18778
mp 338 18714 18779
intro 18780
+ 6361 1
= 18782 16630
imp 18783 89
all 18784
imp 18785 89
= 7297 18
imp 18787 89
all 18788
imp 18789 89
imp 18790 13628
all 18791
spec 171 5 1653
spec 18792 1 18793
spec 169 51 18794
= 174 16630
imp 18796 89
all 18797
imp 18798 89
= 18782 173
imp 18800 89
all 18801
imp 18802 89
+ 6366 1
= 18804 361
imp 18805 89
all 18806
imp 18807 89
= 18804 5
imp 18809 89
all 18810
imp 18811 89
imp 8053 18812
imp 18808 18813
+ 7284 1
= 18815 17
imp 18816 89
all 18817
imp 18818 89
= 18815 5
imp 18820 89
all 18821
imp 18822 89
imp 113 18823
imp 18819 18824
all 18825
spec 130 16630 1653
spec 18826 6 18827
spec 18814 16656 18828
= 16630 6
imp 16633 18812
spec 115 16630 1653
spec 18831 6 18832
subst 18437 6 2253 16645 18439
subst 16633 2253 6 18834 16631
mp 18830 18833 18835
mp 18803 18829 18836
= 7 16630
imp 18838 89
all 18839
imp 18840 89
= 727 173
imp 18842 89
all 18843
imp 18844 89
imp 191 8053
imp 18845 18846
spec 8066 198 8067
spec 18847 16656 18848
mp 178 18849 1653
= 198 16656
imp 16655 191
spec 115 198 1653
spec 18852 16656 18853
subst 16659 16656 294 16658 16673
subst 16655 294 16656 18855 16675
mp 18851 18854 18856
mp 18841 18850 18857
mp 18799 18837 18858
mp 18786 18795 18859
intro 18860
gen 18861
gen 18862
mp 331 18781 18863
intro 18864
= 7162 411
imp 18866 89
all 18867
imp 18868 89
* 117 64
= 18870 69
spec 18867 64 1653
* 132 8694
= 18873 1
* 316 5
* 7157 17
= 18876 1682
refl 18875
law 18878
subst 18877 316 17 1653 18879
= 1 18876
spec 7189 5 7195
subst 18881 18875 18870 18882 18879
subst 18874 18875 69 18880 18883
mp 18871 18872 18884
intro 18885
mp 18869 1653 18886
intro 18887
gen 18888
mp 319 1653 18889
intro 18890
dne 18891
intro 18892
gen 18893
gen 18894
gen 18895
mp 328 18865 18896
intro 18897
+ 3372 1
= 18899 69
imp 18900 89
all 18901
imp 18902 89
= 294 3372
imp 18904 89
all 18905
imp 18906 89
= 18899 5
imp 18908 89
all 18909
imp 18910 89
imp 18911 307
imp 18907 18912
spec 18539 3372 18540
spec 18913 59 18914
= 51 3372
= 51 1
imp 18917 307
spec 115 51 1653
spec 18918 3372 18919
= 1 3372
refl 3372
law 18922
subst 18921 3372 51 3373 18923
mp 18916 18920 18924
mp 18907 18915 18925
= 18899 153
imp 18927 89
all 18928
imp 18929 89
imp 307 18930
imp 555 18931
= 13698 7157
imp 18933 89
all 18934
imp 18935 89
imp 113 18936
imp 422 18937
all 18938
spec 13713 5 13714
spec 18939 51 18940
spec 18932 1 18941
mp 303 18942 1653
mp 307 18943 1653
mp 18903 18926 18944
intro 18945
intro 18946
gen 18947
gen 18948
mp 315 18898 18949
intro 18950
imp 102 298
spec 180 0 1653
spec 18952 1 18953
mp 102 18954 10357
gen 18955
mp 299 18951 18956
intro 18957
= 51 230
imp 18959 89
all 18960
imp 18961 89
imp 18962 89
imp 228 18963
imp 18964 89
= 51 249
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
imp 247 18970
imp 18971 89
s 7172
+ 18973 1
= 18974 263
imp 18975 89
all 18976
imp 18977 89
+ 268 7172
= 51 18979
imp 18980 89
all 18981
imp 18982 89
imp 18983 89
imp 18978 18984
imp 18985 89
imp 18972 18986
imp 241 18987
all 18988
all 18989
imp 18965 89
imp 18990 18991
imp 18992 89
imp 18993 89
imp 18965 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
spec 290 51 1653
s 3372
= 222 19001
imp 19002 89
all 19003
imp 19004 89
* 1 19001
+ 19006 51
= 51 19007
imp 19008 89
all 19009
imp 19010 89
imp 19011 89
imp 19005 19012
imp 19013 89
* 173 51
s 19015
= 7 19016
imp 19017 89
all 19018
imp 19019 89
* 1 19016
+ 19021 5
= 51 19022
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
imp 19020 19027
imp 19028 89
s 1467
+ 19030 1
* 261 51
s 19032
= 19031 19033
imp 19034 89
all 19035
imp 19036 89
* 1 19033
+ 19038 1467
= 51 19039
imp 19040 89
all 19041
imp 19042 89
imp 19043 89
imp 19037 19044
imp 19045 89
imp 19029 19046
imp 241 19047
all 19048
all 19049
imp 19014 89
imp 19050 19051
imp 19052 89
imp 19053 89
imp 19014 19054
imp 19055 89
spec 18997 51 1653
+ 221 0
= 19058 19001
spec 19003 0 1653
= 19058 1
= 1 19001
= 19001 1
= 19001 198
refl 19001
law 19065
subst 19064 3372 51 3373 19066
subst 19063 221 2150 2645 19067
subst 19062 19001 2150 19068 19066
= 19058 16661
refl 19058
law 19071
subst 19070 221 2150 2645 19072
subst 19061 2615 2150 2619 19073
subst 19061 2150 19001 19069 19074
mp 19059 19060 19075
intro 19076
mp 19005 1653 19077
* 0 19001
+ 19079 51
= 51 19080
spec 19009 0 1653
= 1 19080
= 19080 1
+ 0 51
spec 3 51 1653
= 19080 16656
= 19079 1
* 0 2150
spec 49 2150 1653
= 19079 48
refl 19079
law 19092
subst 19091 19001 2150 19068 19093
subst 19088 19089 0 19090 19094
refl 19080
law 19096
subst 19087 19079 0 19095 19097
subst 19084 19085 51 19086 19098
subst 19083 19080 51 19099 19097
mp 19081 19082 19100
intro 19101
mp 19011 19078 19102
intro 19103
mp 19014 1653 19104
mp 19050 1653 12115
mp 19014 19106 19104
intro 19107
mp 19053 19105 19108
intro 19109
mp 19056 19057 19110
intro 19111
mp 18999 19000 19112
intro 19113
gen 19114
mp 293 18958 19115
intro 19116
spec 8066 1 8067
spec 15693 5 19118
spec 10992 1 10993
mp 113 19120 1653
mp 192 19121 1653
mp 191 19119 19122
mp 209 19123 1653
mp 12096 12097 19124
intro 19125
dne 19126
intro 19127
intro 19128
gen 19129
gen 19130
mp 220 19117 19131
intro 19132
mp 197 18167 1653
= 624 117
imp 19135 89
all 19136
imp 19137 89
spec 19136 1 1653
+ 623 5
= 19140 1
= 1 138
refl 140
law 19143
subst 19142 140 17 1653 19144
subst 7686 17 140 19145 7694
= 19140 133
+ 51 6362
+ 117 198
+ 132 6
= 1 19150
= 19150 1
+ 132 2253
= 19153 1
+ 51 7296
= 19155 294
spec 8597 1 8598
refl 7275
law 19158
subst 19156 118 6362 19157 19159
+ 132 294
+ 51 133
= 19161 19162
spec 14542 51 14543
spec 19163 1 19164
subst 19154 7275 19148 19160 19165
= 19150 133
refl 19149
law 19168
subst 19167 198 294 16675 19169
subst 19152 7274 19148 19166 19170
subst 19151 19149 19148 19171 19169
+ 6317 1
+ 7272 5
= 19174 1
+ 7272 1
= 19176 19162
spec 2419 117 2420
spec 19177 1 19178
subst 19175 7275 19148 19160 19179
= 19140 13
refl 727
law 19182
subst 19181 361 6317 15100 19183
subst 19141 19173 19148 19180 19184
subst 19141 19148 19149 19172 19185
subst 19147 198 5 17407 19186
subst 19141 140 17 19146 19187
mp 15688 19139 19188
intro 19189
mp 19138 1653 19190
intro 19191
gen 19192
mp 201 19134 19193
intro 19194
dne 19195
mp 15691 1653 19196
intro 19197
= 117 118
subst 19199 0 1 18174 6997
subst 8349 25 5 1653 19200
mp 37 1653 19201
intro 19202
dne 19203
mp 15691 1653 19204
intro 19205
mp 197 19198 19206
intro 19207
dne 19208
mp 15691 1653 19209
intro 19210
gen 19211
mp 112 1653 19212
intro 19213
dne 19214
intro 19215
intro 19216
gen 19217
gen 19218
mp 216 19133 19219
intro 19220
imp 191 89
= 8 173
imp 19223 89
all 19224
imp 19225 89
imp 19222 19226
all 19227
imp 211 19228
all 19229
imp 102 89
imp 19231 902
all 19232
ind 211
mp 102 1653 10357
intro 19235
dne 19236
intro 19237
gen 19238
mp 19233 19234 19239
= 25 361
imp 19241 89
all 19242
imp 19243 89
spec 180 1 1653
spec 179 17 19245
imp 18566 426
spec 19247 1 1653
= 624 6
imp 19249 89
all 19250
imp 19251 89
imp 697 19252
spec 180 17 1653
spec 19253 1 19254
mp 126 19255 1653
subst 8063 198 5 17407 19256
mp 15691 1653 19257
intro 19258
mp 350 19248 19259
mp 342 19246 19260
subst 18562 198 5 17407 19261
mp 19244 1653 19262
intro 19263
gen 19264
mp 201 19134 19265
intro 19266
dne 19267
mp 19226 1653 19268
intro 19269
spec 102 6 1653
subst 18492 0 1 18174 19271
mp 19226 1653 19272
intro 19273
mp 197 19270 19274
intro 19275
dne 19276
intro 19277
gen 19278
intro 19279
gen 19280
mp 19230 19240 19281
mp 212 19221 19282
intro 19283
= 198 0
imp 19285 89
= 6 198
imp 19287 89
all 19288
imp 19289 89
imp 19286 19290
imp 203 19291
all 19292
= 0 0
imp 19294 89
= 0 198
imp 19296 89
all 19297
imp 19298 89
imp 19295 19299
ind 203
refl 0
law 19302
mp 19294 1653 19303
intro 19304
dne 19305
intro 19306
mp 19300 19301 19307
= 198 198
spec 19288 1 1653
refl 198
law 19311
mp 19309 19310 19312
intro 19313
intro 19314
intro 19315
gen 19316
mp 19293 19308 19317
mp 204 19284 19318
intro 19319
mp 191 19119 1653
spec 115 1 1653
spec 114 5 19322
subst 3164 5 1 1653 3361
mp 3130 19323 19324
mp 209 19321 19325
mp 12096 12097 19326
intro 19327
intro 19328
gen 19329
gen 19330
mp 195 19320 19331
intro 19332
nz 1
law 19334
+ 5 198
= 19336 8793
+ 1 6
= 19338 16661
= 6 0
imp 19339 19340
+ 1 173
= 19342 13
= 173 5
imp 19343 19344
all 19345
spec 46 198 1653
spec 19346 0 19347
spec 19341 5 19348
+ 17 6
= 19350 1
= 1 6369
refl 8793
law 19353
subst 19352 8793 5 8795 19354
subst 16614 5 8793 19355 1653
+ 17 2253
= 19357 1
+ 17 294
= 19359 16623
spec 14392 51 14393
spec 19360 1 19361
subst 19358 2417 16611 16621 19362
= 19350 25
refl 19336
law 19365
subst 19364 198 294 16675 19366
subst 19351 15548 16611 19363 19367
subst 19351 16611 7 16650 19368
subst 19351 7 8793 19356 19369
mp 19337 19349 19370
mp 19285 19335 19371
mp 89 1653 19372
intro 19373
gen 19374
mp 184 1653 19375
intro 19376
dne 19377
intro 19378
gen 19379
mp 187 19333 19380
intro 19381
spec 18843 1 1653
+ 361 5
= 19384 198
= 1 140
refl 25
law 19387
subst 19386 25 5 1653 19388
subst 3164 5 25 19389 3361
= 19384 1
+ 51 42
s 25
s 140
= 1 19394
= 19394 1
+ 42 51
+ 9484 51
= 19398 1
+ 1 6315
spec 15549 17 15551
+ 1 6361
+ 5 6366
= 19403 8
refl 19402
law 19405
subst 19404 6361 6315 6365 19406
+ 9484 1
= 19408 14390
spec 22 17 14104
spec 19409 51 19410
subst 19399 19402 19400 19407 19411
subst 19399 19400 19392 19401 19412
s 42
= 1 19398
+ 42 0
s 19416
+ 9484 0
s 19418
= 19419 198
add0 42
law 19421
refl 19417
law 19423
subst 19420 19416 42 19422 19424
addS 42 0
law 19426
subst 19399 19417 19414 19425 19427
refl 19397
law 19429
subst 19415 19397 19414 19428 19430
= 19394 198
refl 19393
law 19433
subst 19432 25 42 9519 19434
subst 19396 19414 19397 19431 19435
subst 19396 19397 19392 19413 19436
subst 19395 19393 19392 19437 19434
+ 6317 5
= 19439 1
+ 51 140
= 19441 294
refl 16623
law 19443
subst 19442 25 42 9519 19444
= 19173 7275
spec 2419 17 2420
spec 19446 1 19447
subst 19440 16623 19392 19445 19448
= 19384 13
refl 174
law 19451
subst 19450 173 6315 6385 19452
subst 19391 16622 19392 19449 19453
subst 19391 19392 19393 19438 19454
subst 19385 25 5 19390 19455
mp 175 19383 19456
intro 19457
mp 18845 1653 19458
intro 19459
gen 19460
mp 112 1653 19461
intro 19462
dne 19463
intro 19464
gen 19465
gen 19466
mp 181 19382 19467
intro 19468
spec 135 1 1653
+ 118 5
= 19471 18
= 7297 118
= 7296 117
imp 19473 19474
= 11549 8
= 8884 5
imp 19476 19477
all 19478
spec 40 118 1653
spec 19479 17 19480
spec 19475 5 19481
+ 7296 17
= 19483 1
+ 1 9484
+ 138 5
= 1 19486
= 19486 1
+ 972 5
= 19489 1
+ 5 6362
spec 32 117 14408
+ 17 7296
= 19493 25
refl 14390
law 19495
subst 19494 118 6362 19157 19496
+ 972 1
+ 17 133
= 19498 19499
spec 14068 117 14069
spec 19500 1 19501
subst 19490 14390 19491 19497 19502
subst 19490 19491 19485 19492 19503
= 19486 13
refl 164
law 19506
subst 19505 140 9484 9804 19507
subst 19488 19408 19485 19504 19508
subst 19487 164 19485 19509 19507
+ 6362 5
+ 5 132
+ 19512 17
= 19513 1
+ 1 140
+ 5 138
= 19516 8
refl 19515
law 19518
subst 19517 140 9484 9804 19519
+ 19512 1
= 19521 7278
spec 22 117 14104
spec 19522 5 19523
subst 19514 19515 19485 19520 19524
= 19483 42
refl 19471
law 19527
subst 19526 118 6362 19157 19528
subst 19484 19511 19485 19525 19529
subst 19484 19485 164 19510 19530
subst 19484 164 18 1653 19531
mp 19472 19482 19532
mp 119 19470 19533
intro 19534
mp 137 1653 19535
intro 19536
gen 19537
mp 167 1653 19538
intro 19539
dne 19540
intro 19541
gen 19542
gen 19543
gen 19544
mp 172 19469 19545
intro 19546
+ 1274 1
= 19548 151
imp 19549 89
all 19550
imp 19551 89
+ 1321 1
= 19553 1274
imp 19554 89
all 19555
imp 19556 89
+ 1467 7162
+ 1274 19558
= 19559 151
spec 19555 19558 1653
+ 988 64
+ 1321 19562
= 19563 1194
= 1 8882
refl 537
law 19566
subst 19565 537 132 1653 19567
subst 12899 132 537 19568 12901
* 8882 5
+ 988 19570
+ 1321 19571
* 8882 1
= 19572 19573
= 1 7296
refl 118
law 19576
subst 19575 118 17 1653 19577
subst 7686 17 118 19578 7694
= 19572 1
+ 1467 859
+ 6189 19581
+ 64 19582
* 537 118
* 8882 7296
= 1 19585
= 19585 1
+ 5 257
* 19588 6362
+ 17 574
* 19590 19512
= 19591 1
+ 64 1467
+ 6189 859
+ 19593 19594
+ 8694 988
+ 1073 1738
+ 19596 19597
= 19598 1
+ 1467 19594
+ 64 19600
+ 988 19597
+ 8694 19602
= 19603 14775
+ 988 8995
+ 1073 16082
= 19605 19606
spec 17081 6189 17082
spec 19607 859 19608
refl 19601
law 19610
subst 19604 19600 19582 19609 19611
+ 19596 1
+ 8694 16082
= 19613 19614
spec 14881 1467 14882
spec 19615 19594 19616
subst 19599 19601 19583 19612 19617
* 5 6362
* 257 6362
+ 19619 19620
* 17 19512
* 574 19512
+ 19622 19623
= 19624 1
+ 19593 19620
+ 19596 19623
= 19627 19613
= 19623 1
+ 941 1274
+ 1019 1321
= 19631 1
+ 6189 1274
+ 1073 1321
= 19634 8995
spec 8499 117 8500
refl 19633
law 19637
subst 19635 1274 859 19636 19638
+ 1 1321
= 19631 19640
refl 19630
law 19642
subst 19641 941 6189 8514 19643
subst 19632 19633 19594 19639 19644
spec 10306 1 10307
spec 6352 117 19646
subst 19629 19630 19594 19645 19647
refl 19626
law 19649
subst 19628 19620 19594 19648 19650
+ 1 19623
= 19624 19652
= 19622 1
+ 59 1467
+ 69 988
= 19656 16919
refl 19655
law 19658
subst 19657 59 64 16138 19659
spec 14171 1 14172
spec 72 117 19661
subst 19654 19655 19593 19660 19662
refl 19621
law 19664
subst 19653 19619 19593 19663 19665
subst 19625 19626 19595 19651 19666
* 19590 1
+ 70 1021
= 19668 19669
* 140 1
+ 316 59
= 19671 19672
all 19673
spec 80 5 1653
spec 19674 257 19675
spec 19670 6362 19676
subst 19592 19621 19595 19667 19677
subst 19592 19595 19583 19618 19678
* 19588 118
* 19590 7296
= 19681 19668
refl 19680
law 19683
subst 19682 118 6362 19157 19684
* 1 7296
= 19585 19686
spec 9588 5 9589
refl 19584
law 19689
subst 19687 537 19588 19688 19690
subst 19587 19680 19589 19685 19691
subst 19587 19589 19583 19679 19692
subst 19586 19584 19583 19693 19690
+ 6189 1467
+ 64 19695
+ 859 19696
+ 1073 988
+ 8694 19698
+ 1738 19699
= 19700 1
+ 859 19695
+ 64 19702
+ 1738 19698
+ 8694 19704
= 19705 14775
= 19704 1
+ 859 1467
+ 6189 19708
+ 1738 988
+ 1073 19710
= 19711 8995
+ 1738 1
+ 1 1738
= 19713 19714
spec 15 859 1653
spec 19715 1467 19716
refl 19709
law 19718
subst 19712 19708 19581 19717 19719
+ 1738 8995
+ 1073 19713
= 19721 19722
+ 10451 8
+ 10451 1
+ 5 19725
= 19724 19726
all 19727
spec 34 859 1653
spec 19728 6189 19729
spec 19723 1467 19730
subst 19707 19709 19582 19720 19731
refl 19703
law 19733
subst 19706 19702 19582 19732 19734
+ 1738 14775
+ 8694 19713
= 19736 19737
spec 19728 64 19729
spec 19738 19695 19739
subst 19701 19703 19583 19735 19740
* 537 1
+ 1467 19742
+ 859 19743
+ 1738 19571
= 19745 19713
= 19571 1
+ 64 6189
+ 1467 19748
+ 8694 1073
+ 988 19750
= 19751 1
+ 1467 6189
+ 64 19753
+ 988 1073
+ 8694 19755
= 19756 14775
spec 16920 6189 16921
refl 19754
law 19759
subst 19757 19753 19695 19758 19760
+ 988 14775
= 19762 19614
spec 17081 64 17082
spec 19763 6189 19764
subst 19752 19754 19696 19761 19765
= 19571 16082
= 19570 1
* 19588 1
* 19590 5
= 19770 1
+ 59 941
+ 69 1019
= 19773 1
+ 64 941
+ 8694 1019
= 19776 14775
refl 19775
law 19778
subst 19777 941 6189 8514 19779
= 19773 9020
refl 19772
law 19782
subst 19781 59 64 16138 19783
subst 19774 19775 19748 19780 19784
spec 19670 1 19676
subst 19771 19772 19748 19785 19786
= 19570 64
refl 19742
law 19789
subst 19788 537 19588 19688 19790
subst 19768 19769 19748 19787 19791
refl 19743
law 19793
subst 19767 19742 19748 19792 19794
subst 19747 19749 19696 19766 19795
refl 19744
law 19797
subst 19746 19743 19696 19796 19798
+ 1 19571
= 19572 19800
+ 1274 19743
refl 19802
law 19803
subst 19801 1274 859 19636 19804
subst 19580 19744 19697 19799 19805
subst 19580 19697 19583 19741 19806
subst 19580 19583 19584 19694 19807
subst 19574 118 17 19579 19808
subst 19564 537 132 19569 19809
mp 19560 19561 19810
intro 19811
mp 19557 1653 19812
intro 19813
gen 19814
mp 121 1653 19815
intro 19816
dne 19817
mp 19552 1653 19818
intro 19819
gen 19820
mp 136 1653 19821
intro 19822
dne 19823
intro 19824
intro 19825
gen 19826
gen 19827
gen 19828
gen 19829
mp 163 19547 19830
intro 19831
+ 1039 1
= 19833 138
imp 19834 89
all 19835
imp 19836 89
+ 1277 1
= 19838 1039
imp 19839 89
all 19840
imp 19841 89
+ 1039 8
= 19843 138
spec 19840 8 1653
+ 1277 18
= 19846 6362
+ 8882 1
= 19846 19848
= 19846 1
+ 5 7269
+ 1 19851
+ 537 118
+ 8882 7296
= 1 19854
= 19854 1
+ 19588 6362
+ 19590 19512
= 19858 1
+ 1 7269
+ 5 19860
spec 32 7269 14408
+ 257 6362
+ 5 19863
+ 574 19512
+ 17 19865
= 19866 25
= 19865 1
+ 1 1039
+ 5 1277
= 19870 8
spec 9588 117 9589
refl 19869
law 19873
subst 19871 1039 7269 19872 19874
+ 581 8
+ 5 8036
= 19876 19877
all 19878
spec 34 257 1653
spec 19879 1 19880
spec 7256 117 19881
subst 19868 19869 19860 19875 19882
refl 19864
law 19884
subst 19867 19863 19860 19883 19885
+ 19590 1
+ 17 7254
= 19887 19888
spec 14068 257 14069
spec 19889 6362 19890
subst 19859 19864 19861 19886 19891
subst 19859 19861 19852 19862 19892
+ 19588 118
+ 19590 7296
= 19895 19887
refl 19894
law 19897
subst 19896 118 6362 19157 19898
+ 1 7296
= 19854 19900
refl 19853
law 19902
subst 19901 537 19588 19688 19903
subst 19856 19894 19857 19899 19904
subst 19856 19857 19852 19893 19905
subst 19855 19853 19852 19906 19903
+ 7269 13
+ 9311 9943
= 19909 1
+ 1 19588
+ 117 19911
+ 5 19590
+ 132 19913
= 19914 1
+ 117 19588
+ 1 19916
+ 132 19590
+ 5 19918
= 19919 8
+ 132 25
= 19921 19499
spec 14542 5 14543
spec 19922 257 19923
refl 19917
law 19925
subst 19920 19916 19851 19924 19926
spec 7279 19588 14550
subst 19915 19917 19852 19927 19928
+ 257 13
+ 117 19930
+ 574 9943
+ 132 19932
= 19933 133
= 19932 1
+ 1 537
+ 5 8882
= 19937 8
refl 19936
law 19939
subst 19938 537 19588 19688 19940
spec 7256 5 19881
subst 19935 19936 19911 19941 19942
refl 19931
law 19944
subst 19934 19930 19911 19943 19945
+ 9311 1
+ 132 7254
= 19947 19948
= 10026 14539
all 19950
spec 23 117 1653
spec 19951 257 19952
spec 19949 13 19953
subst 19910 19931 19912 19946 19954
subst 19910 19912 19852 19929 19955
+ 7269 8
+ 9311 18
= 19958 19947
refl 19957
law 19960
subst 19959 8 13 9979 19961
+ 1 18
= 19846 19963
refl 19843
law 19965
subst 19964 1039 7269 19872 19966
subst 19850 19957 19908 19962 19967
subst 19850 19908 19852 19956 19968
subst 19850 19852 19853 19907 19969
subst 19849 118 17 19579 19970
subst 19847 537 132 19569 19971
mp 19844 19845 19972
intro 19973
mp 19842 1653 19974
intro 19975
gen 19976
mp 121 1653 19977
intro 19978
dne 19979
mp 19837 1653 19980
intro 19981
gen 19982
mp 136 1653 19983
intro 19984
dne 19985
intro 19986
intro 19987
gen 19988
gen 19989
gen 19990
gen 19991
mp 150 19832 19992
intro 19993
= 7277 17
spec 18759 8 1653
+ 257 18
= 19997 1
= 19997 13
= 1 8884
subst 20000 7296 117 1653 11681
refl 117
law 20002
subst 15885 117 7296 20001 20003
+ 1 19512
+ 8884 5
= 1 20006
= 20006 1
+ 8934 5
= 20009 1
+ 5 8596
spec 32 132 14408
+ 17 537
= 20013 25
spec 6323 1 6324
refl 7278
law 20016
subst 20014 133 8596 20015 20017
+ 8934 1
+ 17 6321
= 20019 20020
spec 14068 132 14069
spec 20021 1 20022
subst 20010 7278 20011 20018 20023
subst 20010 20011 20005 20012 20024
= 20006 13
spec 6323 5 6324
refl 7297
law 20028
subst 20026 7296 19512 20027 20029
subst 20008 19521 20005 20025 20030
subst 20007 7297 20005 20031 20029
+ 132 13
+ 257 9943
= 20034 1
+ 5 8884
= 20036 8
refl 19900
law 20038
subst 20037 7296 19512 20027 20039
spec 7257 1 7258
spec 14541 5 20041
subst 20035 19900 20005 20040 20042
= 19997 6321
refl 7277
law 20045
subst 20044 8 13 9979 20046
subst 19998 20033 20005 20043 20047
subst 19998 20005 7297 20032 20048
subst 19999 7296 117 20004 20049
subst 19998 118 17 19579 20050
mp 19995 19996 20051
intro 20052
mp 18761 1653 20053
intro 20054
gen 20055
mp 121 1653 20056
intro 20057
dne 20058
mp 13628 1653 20059
intro 20060
gen 20061
mp 121 1653 20062
intro 20063
dne 20064
intro 20065
intro 20066
gen 20067
gen 20068
gen 20069
mp 131 19994 20070
intro 20071
= 8793 1
spec 111 0 1653
= 6369 1
subst 20075 5 1 1653 8795
mp 20073 20074 20076
intro 20077
intro 20078
gen 20079
gen 20080
mp 116 20072 20081
intro 20082
= 16656 198
spec 105 51 1653
= 1 6
subst 20086 198 294 16675 19312
subst 16660 294 198 20087 16658
mp 20084 20085 20088
intro 20089
gen 20090
mp 108 20083 20091
intro 20092
spec 100 1 1653
spec 3 1 1653
mp 3 20094 20095
intro 20096
gen 20097
mp 103 20093 20098
intro 20099
= 16661 1
spec 95 0 1653
mp 20101 20102 16665
intro 20103
gen 20104
mp 98 20100 20105
intro 20106
= 4543 0
spec 90 0 1653
mul0 1
law 20110
mp 20108 20109 20111
intro 20112
gen 20113
mp 93 20107 20114
intro 20115
* 69 198
* 5 198
* 17 20118
= 20117 20119
imp 84 20120
all 20121
* 59 0
* 5 4543
= 20123 20124
ind 84
* 69 0
= 20127 1
* 5 0
= 6138 70
= 1 20129
refl 4543
law 20132
subst 20131 4543 0 20111 20133
refl 20129
law 20135
subst 20130 0 4543 20134 20136
= 1 6138
mul0 5
law 20139
subst 20138 20129 0 20140 20136
subst 18168 20129 20124 20137 20141
mul0 59
law 20143
subst 20128 0 20124 20142 20144
mp 20125 20126 20145
* 411 6
= 20147 1
+ 82 69
* 411 5
+ 20150 411
= 20151 1
+ 83 69
+ 17329 411
= 20154 1
+ 59 5
* 17 20156
+ 69 17
* 117 20158
= 20159 316
* 17 6
= 1 20161
mulS 5 1
law 20163
refl 20118
law 20165
subst 20162 20118 20156 20164 20166
refl 20157
law 20168
subst 20160 20156 20118 20167 20169
= 1 20159
+ 69 1
* 117 20172
+ 17329 316
= 20173 20174
spec 9217 59 9218
spec 20175 5 20176
subst 20171 20157 20153 20177 20169
subst 20155 20157 20119 20170 20178
= 20151 16420
refl 20149
law 20181
subst 20180 82 83 1653 20182
subst 20152 20153 20119 20179 20183
mulS 69 1
law 20185
subst 20148 20149 20119 20184 20186
intro 20187
gen 20188
mp 20122 20146 20189
gen 20190
gen 20191
mp 87 20116 20192
intro 20193
* 1005 5
= 20195 1
* 1 18
* 5 1005
= 20198 1
+ 1682 64
+ 1467 8694
= 20201 1
+ 70 64
+ 153 8694
+ 153 1
= 20204 20205
spec 66 1 1653
spec 65 5 20207
refl 20203
law 20209
subst 20206 64 59 20208 20210
+ 1 8694
= 20201 20212
spec 65 17 20207
refl 20200
law 20215
subst 20213 1682 70 20214 20216
subst 20202 20203 77 20211 20217
* 5 118
+ 1467 59
= 20219 20220
spec 73 17 14207
spec 20221 5 20222
subst 20199 20200 77 20218 20223
* 1005 1
* 1 1005
= 20225 20226
spec 66 18 1653
spec 20227 1 20228
subst 20196 20197 77 20224 20229
gen 20230
gen 20231
gen 20232
mp 81 20194 20233
intro 20234
* 17 19336
* 17 198
+ 69 20237
= 20236 20238
imp 72 20239
all 20240
* 5 16661
+ 59 20129
= 20242 20243
ind 72
* 17 8793
= 20246 1
= 69 1
+ 59 0
+ 69 0
= 20250 20172
refl 20249
law 20252
subst 20251 0 20129 20141 20253
= 1 20250
add0 59
law 20256
subst 20255 20249 59 20257 20253
subst 20248 20249 20243 20254 20258
= 20246 70
refl 20242
law 20261
subst 20260 16661 1 16665 20262
subst 20247 59 20243 20259 20263
mp 20244 20245 20264
* 117 19350
= 20266 1
* 17 9
s 18
* 117 20269
= 20270 1
+ 68 17
* 117 18
+ 20273 117
= 20274 1
+ 71 17
+ 411 153
+ 20277 117
= 20278 1
+ 70 17
+ 69 20280
+ 153 117
+ 411 20282
+ 411 1
= 20283 20284
* 117 6
= 1 20286
mulS 17 1
law 20288
refl 20237
law 20290
subst 20287 20237 20280 20289 20291
refl 20281
law 20293
subst 20285 20280 20237 20292 20294
+ 20277 1
+ 411 20205
= 20296 20297
+ 3405 5
+ 20299 1
+ 3405 8
= 20300 20301
all 20302
spec 23 69 1653
spec 20303 70 20304
spec 20298 17 20305
subst 20279 20281 20238 20295 20306
= 20274 6362
refl 20272
law 20309
subst 20308 68 71 1653 20310
subst 20275 20276 20238 20307 20311
mulS 17 8
law 20313
subst 20271 20272 20238 20312 20314
= 20266 316
addS 5 1
law 20317
refl 20236
law 20319
subst 20316 19336 9 20318 20320
subst 20267 20268 20238 20315 20321
intro 20322
gen 20323
mp 20241 20265 20324
gen 20325
gen 20326
mp 75 20235 20327
intro 20328
= 20118 18194
imp 65 20330
all 20331
= 4543 48
ind 65
= 20129 1
* 0 5
= 1 20336
spec 49 1 1653
refl 48
law 20339
subst 20337 48 0 20338 20340
subst 20335 0 48 20341 20111
mp 20333 20334 20342
= 20161 1
= 20158 1
+ 64 5
* 6 17
= 1 20347
spec 62 1 1653
spec 61 5 20349
refl 18194
law 20351
subst 20348 18194 20346 20350 20352
= 20158 42
refl 20156
law 20355
subst 20354 59 64 1653 20356
subst 20345 20346 18194 20353 20357
subst 20344 20156 18194 20358 20164
intro 20359
gen 20360
mp 20332 20343 20361
gen 20362
mp 67 20329 20363
intro 20364
* 6 198
+ 20118 198
= 20366 20367
imp 61 20368
all 20369
+ 4543 0
= 18318 20371
ind 61
= 18322 1
+ 20129 0
= 1 20375
add0 4543
law 20377
refl 20371
law 20379
subst 20376 20371 4543 20378 20380
subst 18168 4543 20371 20381 20134
subst 20374 0 20371 20382 18326
mp 20372 20373 20383
* 173 6
= 20385 1
+ 16884 173
= 20387 1
+ 60 6
+ 69 5
+ 20390 173
= 20391 1
+ 60 5
s 20393
+ 20390 17
s 20395
= 20396 1
+ 20156 1
s 20398
+ 20158 5
s 20400
= 20401 1
+ 20156 198
+ 20158 6
= 20404 19338
refl 20403
law 20406
subst 20405 20156 20118 20167 20407
= 1 20404
addS 20156 1
law 20410
subst 20409 20403 20399 20411 20407
subst 20402 20403 20367 20408 20412
= 20396 198
+ 20390 1
+ 20172 5
= 20415 20416
+ 507 1
+ 20284 5
= 20418 20419
all 20420
spec 29 59 1653
spec 20421 1 20422
spec 20417 5 20423
refl 20394
law 20425
subst 20414 20393 20398 20424 20426
subst 20397 20399 20367 20413 20427
addS 60 5
law 20429
subst 20392 20394 20367 20428 20430
= 20387 19342
subst 20432 58 60 1653 18446
subst 20388 20389 20367 20431 20433
mulS 6 1
law 20435
subst 20386 18444 20367 20434 20436
intro 20437
gen 20438
mp 20370 20384 20439
gen 20440
mp 63 20365 20441
intro 20442
* 51 198
= 20444 198
imp 56 20445
all 20446
* 51 0
= 20448 0
ind 56
mul0 51
law 20451
mp 20449 20450 20452
* 51 6
= 20454 1
+ 55 51
+ 223 51
= 20457 1
+ 55 0
s 20459
+ 223 0
s 20461
= 20462 1
s 55
= 224 198
refl 20464
law 20466
subst 20465 55 1 1653 20467
= 20462 198
add0 55
law 20470
refl 20460
law 20472
subst 20469 20459 55 20471 20473
subst 20463 20464 198 20468 20474
addS 55 0
law 20476
subst 20458 20460 198 20475 20477
mulS 51 1
law 20479
subst 20455 20456 198 20478 20480
intro 20481
gen 20482
mp 20447 20453 20483
mp 57 20443 20484
intro 20485
= 14154 1
+ 4543 1
+ 20129 5
= 20489 1
= 20489 13
refl 20488
law 20492
subst 20491 4543 0 20111 20493
subst 20490 2 1 20095 20494
mulS 1 0
law 20496
subst 20487 20488 1 20495 20497
gen 20498
mp 54 20486 20499
intro 20500
* 0 198
= 20502 0
imp 49 20503
all 20504
* 0 0
= 20506 0
ind 49
mul0 0
law 20509
mp 20507 20508 20510
* 0 6
= 20512 1
+ 48 0
+ 20336 0
= 20515 1
add0 48
law 20517
subst 20516 48 0 1653 20518
mulS 0 1
law 20520
subst 20513 20514 0 20519 20521
intro 20522
gen 20523
mp 20505 20511 20524
mp 50 20501 20525
intro 20526
= 118 25
imp 20528 7682
= 133 8
= 132 5
imp 20530 20531
all 20532
spec 40 17 1653
spec 20533 5 20534
spec 20529 1 20535
= 140 1
= 9484 1
spec 14 5 16657
subst 20538 13 8 20539 1653
subst 20537 42 8 20540 9519
mp 36 20536 20541
intro 20542
gen 20543
gen 20544
gen 20545
mp 47 20527 20546
intro 20547
+ 17 198
= 20549 19336
imp 20550 37
imp 38 20551
all 20552
= 8793 16661
imp 20554 109
ind 38
subst 20075 16661 1 16665 1653
subst 7595 8793 1 20557 19355
intro 20558
mp 20555 20556 20559
= 19393 9
inj 25 8
law 20562
+ 117 6
= 20564 1
subst 20565 19336 9 20318 1653
= 1 20564
addS 17 1
law 20568
refl 20549
law 20570
subst 20567 20549 19393 20569 20571
subst 19396 20549 9 20566 20572
mp 20561 20563 20573
mp 36 1653 20574
intro 20575
intro 20576
gen 20577
mp 20553 20560 20578
gen 20579
gen 20580
mp 41 20548 20581
intro 20582
+ 117 18
= 20584 1
+ 1005 5
= 20586 1
+ 9943 1
+ 974 1
= 20589 14802
spec 14068 17 14069
spec 20590 1 20591
= 20586 13
spec 6363 5 6364
refl 19
law 20595
subst 20593 18 9943 20594 20596
subst 20587 20588 31 20592 20597
= 1 20586
+ 1005 1
= 20600 14801
spec 7299 5 7300
spec 20601 1 20602
subst 20599 19 20 20603 20596
subst 20585 19 31 20598 20604
gen 20605
gen 20606
gen 20607
mp 35 20583 20608
intro 20609
+ 17 13
+ 140 17
= 1 20612
spec 7299 1 7300
spec 14067 5 20614
refl 26
law 20616
subst 20613 26 20611 20615 20617
= 20584 118
refl 20
law 20620
subst 20619 8 13 9979 20621
subst 20585 20611 26 20618 20622
subst 20587 20 26 20623 20603
gen 20624
gen 20625
gen 20626
mp 30 20610 20627
intro 20628
+ 18 198
+ 17 19336
= 20630 20631
imp 21 20632
all 20633
+ 8 0
+ 5 16661
= 20635 20636
ind 21
+ 18 0
= 20639 1
= 18 25
= 1 8793
refl 16661
law 20643
subst 20642 16661 1 16665 20644
refl 8
law 20646
subst 20641 1 16661 20645 20647
add0 8
law 20649
subst 20640 8 20636 20648 20650
mp 20637 20638 20651
+ 1005 6
= 20653 1
s 19
s 20586
= 20656 1
s 20
s 20584
= 20659 1
+ 17 9
+ 117 20269
= 20662 118
= 1 19350
subst 20664 19336 9 20318 19366
refl 20661
law 20666
subst 20663 9 19336 20665 20667
= 1 20662
addS 17 8
law 20670
subst 20669 20661 20658 20671 20667
subst 20660 20661 20631 20668 20672
= 20656 198
refl 20655
law 20675
subst 20674 19 20 1653 20676
subst 20657 20658 20631 20673 20677
addS 18 1
law 20679
subst 20654 20655 20631 20678 20680
intro 20681
gen 20682
mp 20634 20652 20683
gen 20684
gen 20685
mp 24 20629 20686
intro 20687
= 19336 16606
imp 14 20689
all 20690
= 16661 2
ind 14
= 1 10016
refl 2
law 20695
subst 20694 2 1 20095 20696
subst 20073 1 2 20697 16665
mp 20692 20693 20698
= 20269 1
s 13
= 1 16609
spec 11 1 1653
spec 10 5 20703
subst 20702 16606 20701 20704 16677
= 20269 198
refl 9
law 20707
subst 20706 8 13 1653 20708
subst 20700 20701 16606 20705 20709
subst 19351 9 16606 20710 20318
intro 20711
gen 20712
mp 20691 20699 20713
gen 20714
mp 16 20688 20715
intro 20716
+ 6 198
s 19336
= 20718 20719
imp 10 20720
all 20721
+ 198 0
= 20723 16662
ind 10
+ 6 0
= 20726 1
subst 19287 1 16661 20645 19312
add0 198
law 20729
subst 20727 198 16662 20728 20730
mp 20724 20725 20731
+ 173 6
= 20733 1
s 7
s 16612
= 20736 1
s 9
s 20269
= 20739 198
refl 20738
law 20741
subst 20740 9 19336 20665 20742
= 20736 198
refl 20735
law 20745
subst 20744 7 9 1653 20746
subst 20737 20738 20719 20743 20747
addS 6 1
law 20749
subst 20734 20735 20719 20748 20750
intro 20751
gen 20752
mp 20722 20732 20753
gen 20754
mp 12 20717 20755
intro 20756
+ 0 198
= 20758 198
imp 3 20759
all 20760
+ 0 0
= 20762 0
ind 3
add0 0
law 20765
mp 20763 20764 20766
+ 0 6
= 20768 1
s 2
s 10016
= 20771 198
refl 20770
law 20773
subst 20772 2 1 1653 20774
addS 0 1
law 20776
subst 20769 20770 198 20775 20777
intro 20778
gen 20779
mp 20761 20767 20780
mp 4 20757 20781"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))) * n4) = n2) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))) * n4) = (n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * (n2 + (n3 * n1))))) → False)) → False))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n5))) + n3)))))))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))) * n4) = n2)) → (∃ n4 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))) * n4) = (n1 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * (n2 + (n3 * n1))))))))))))) :=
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
