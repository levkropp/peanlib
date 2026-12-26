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
= 4 49
imp 108 9
all 109
imp 110 9
* 5 3
v n8
= 112 113
imp 114 9
all 115
imp 116 9
= 3 1
imp 118 9
= 3 49
imp 119 120
imp 117 121
all 122
imp 123 9
imp 111 124
imp 125 9
+ 113 3
= 127 1
imp 128 9
all 129
imp 130 9
v n5
= 132 0
imp 131 133
= 113 0
imp 135 133
v n11
= 24 137
imp 138 9
all 139
imp 140 9
v n13
* 5 142
s 143
+ 144 3
= 145 55
imp 146 9
all 147
imp 148 9
+ 60 143
= 39 150
imp 151 9
all 152
imp 153 9
imp 154 9
imp 149 155
imp 156 9
imp 48 157
imp 141 158
all 159
all 160
v n9
s 162
* 163 5
s 164
= 74 165
imp 166 9
all 167
imp 168 9
* 3 165
+ 170 32
= 13 171
imp 172 9
all 173
imp 174 9
imp 175 9
imp 169 176
imp 177 9
imp 178 9
imp 161 179
imp 180 9
imp 181 9
imp 22 182
imp 183 9
imp 184 9
all 185
imp 186 9
imp 187 9
all 188
imp 189 9
* 3 5
= 191 162
imp 192 9
imp 190 193
imp 194 9
imp 195 9
all 196
imp 197 9
= 4 113
imp 199 9
all 200
imp 201 9
imp 135 9
* 113 3
= 204 5
imp 205 9
all 206
imp 207 9
imp 208 9
imp 203 209
imp 202 210
imp 211 9
imp 198 212
imp 213 9
imp 214 9
imp 136 215
imp 216 9
imp 217 9
imp 134 218
imp 219 9
imp 220 9
all 221
imp 222 9
imp 126 223
imp 126 9
= 39 0
imp 225 226
imp 227 9
imp 224 228
imp 229 9
= 24 162
imp 231 9
all 232
imp 233 9
* 5 137
s 235
+ 236 3
= 237 55
imp 238 9
all 239
imp 240 9
+ 60 235
= 39 242
imp 243 9
all 244
imp 245 9
imp 246 9
imp 241 247
imp 248 9
imp 48 249
imp 234 250
all 251
all 252
s 25
+ 254 3
s 49
* 256 5
s 257
= 255 258
imp 259 9
all 260
imp 261 9
* 3 258
+ 263 25
= 13 264
imp 265 9
all 266
imp 267 9
imp 268 9
imp 262 269
imp 270 9
imp 271 9
imp 253 272
imp 273 9
imp 274 9
imp 22 275
imp 276 9
imp 277 9
all 278
imp 279 9
imp 280 9
all 281
imp 282 9
= 32 0
= 13 0
imp 284 285
+ 1 3
= 287 39
imp 288 9
all 289
imp 290 9
= 31 132
imp 292 9
all 293
imp 294 9
* 39 32
+ 296 3
= 297 113
imp 298 9
imp 295 299
imp 300 9
imp 301 9
all 302
imp 303 9
imp 291 304
imp 305 9
imp 286 306
imp 307 9
= 4 25
imp 309 9
all 310
imp 311 9
= 112 49
imp 313 9
all 314
imp 315 9
= 3 25
imp 119 317
imp 316 318
all 319
imp 320 9
imp 312 321
imp 322 9
+ 49 3
= 324 1
imp 325 9
all 326
imp 327 9
imp 328 285
imp 135 285
= 24 113
imp 331 9
all 332
imp 333 9
v n12
* 5 335
s 336
+ 337 3
= 338 55
imp 339 9
all 340
imp 341 9
+ 60 336
= 39 343
imp 344 9
all 345
imp 346 9
imp 347 9
imp 342 348
imp 349 9
imp 48 350
imp 334 351
all 352
all 353
* 254 5
s 355
= 74 356
imp 357 9
all 358
imp 359 9
* 3 356
+ 361 32
= 13 362
imp 363 9
all 364
imp 365 9
imp 366 9
imp 360 367
imp 368 9
imp 369 9
imp 354 370
imp 371 9
imp 372 9
imp 22 373
imp 374 9
imp 375 9
all 376
imp 377 9
imp 378 9
all 379
imp 380 9
imp 381 193
imp 382 9
imp 383 9
all 384
imp 385 9
* 49 3
= 387 5
imp 388 9
all 389
imp 390 9
imp 391 9
imp 203 392
imp 111 393
imp 394 9
imp 386 395
imp 396 9
imp 397 9
imp 330 398
imp 399 9
imp 400 9
imp 329 401
imp 402 9
imp 403 9
all 404
imp 405 9
imp 323 406
imp 323 9
= 5 0
imp 408 409
imp 410 9
imp 407 411
imp 412 9
imp 328 409
imp 284 409
= 24 49
imp 416 9
all 417
imp 418 9
imp 419 351
all 420
all 421
s 132
* 423 5
s 424
= 74 425
imp 426 9
all 427
imp 428 9
* 3 425
+ 430 32
= 13 431
imp 432 9
all 433
imp 434 9
imp 435 9
imp 429 436
imp 437 9
imp 438 9
imp 422 439
imp 440 9
imp 441 9
imp 22 442
imp 443 9
imp 444 9
all 445
imp 446 9
imp 447 9
all 448
imp 449 9
= 191 39
imp 451 9
imp 450 452
imp 453 9
imp 454 9
all 455
imp 456 9
imp 284 9
imp 458 392
imp 111 459
imp 460 9
imp 457 461
imp 462 9
imp 463 9
imp 415 464
imp 465 9
imp 466 9
imp 414 467
imp 468 9
imp 469 9
all 470
imp 471 9
imp 323 472
= 3 0
imp 408 474
imp 475 9
imp 473 476
imp 477 9
= 132 25
imp 479 474
imp 479 9
= 3 5
imp 481 482
imp 483 9
imp 480 484
imp 485 9
imp 478 486
imp 413 487
imp 308 488
imp 283 489
imp 230 490
all 491
all 492
all 493
all 494
all 495
all 496
all 497
all 498
imp 499 9
imp 107 500
imp 501 9"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 65 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 61 8
imp 100 95
all 101
imp 102 95
all 103
= 65 1
imp 105 95
all 106
imp 107 95
all 108
= 11 8
imp 110 95
all 111
imp 112 95
all 113
= 5 8
imp 115 95
all 116
imp 117 95
all 118
= 11 9
imp 120 95
all 121
imp 122 95
all 123
= 8 0
= 28 8
imp 126 95
all 127
imp 128 95
imp 125 129
all 130
all 131
v n3
+ 133 0
= 134 20
imp 135 95
all 136
imp 137 95
= 134 8
imp 139 95
all 140
imp 141 95
imp 129 142
imp 138 143
all 144
all 145
all 146
v n4
+ 148 0
= 149 133
imp 150 95
all 151
imp 152 95
+ 148 20
+ 154 0
+ 133 8
= 155 156
imp 157 95
all 158
imp 159 95
imp 129 160
imp 153 161
all 162
all 163
all 164
all 165
* 148 20
+ 167 0
* 133 8
= 168 169
imp 170 95
all 171
imp 172 95
imp 129 173
imp 153 174
all 175
all 176
all 177
all 178
+ 156 0
= 180 21
imp 181 95
all 182
imp 183 95
imp 184 138
all 185
all 186
all 187
s 20
+ 189 0
= 190 9
imp 191 95
all 192
imp 193 95
imp 129 194
all 195
all 196
= 10 8
imp 198 95
all 199
imp 200 95
imp 201 95
all 202
= 190 8
imp 204 95
all 205
imp 206 95
imp 125 95
imp 207 208
all 209
all 210
= 0 1
imp 212 95
s 0
= 8 214
imp 215 95
all 216
imp 217 95
imp 213 218
all 219
imp 129 95
= 11 20
imp 222 95
all 223
imp 224 95
imp 221 225
all 226
all 227
imp 208 207
imp 129 229
all 230
all 231
imp 225 125
imp 129 233
all 234
all 235
= 11 1
imp 237 212
all 238
all 239
* 20 214
* 8 214
= 241 242
imp 243 40
imp 138 244
all 245
all 246
all 247
all 244
all 249
all 250
s 57
+ 252 0
* 57 8
s 254
= 253 255
imp 256 95
all 257
imp 258 95
* 0 255
+ 260 57
= 20 261
imp 262 95
all 263
imp 264 95
imp 265 95
imp 259 266
imp 267 95
= 190 1
imp 269 95
all 270
imp 271 95
* 189 133
s 273
= 10 274
imp 275 95
all 276
imp 277 95
* 0 274
+ 279 8
= 148 280
imp 281 95
all 282
imp 283 95
imp 284 95
imp 278 285
imp 286 95
v n5
* 8 288
s 289
+ 290 0
s 189
* 292 133
s 293
= 291 294
imp 295 95
all 296
imp 297 95
* 0 294
+ 299 289
= 148 300
imp 301 95
all 302
imp 303 95
imp 304 95
imp 298 305
imp 306 95
imp 287 307
imp 272 308
all 309
all 310
imp 268 95
imp 311 312
imp 313 95
imp 314 95
imp 268 315
imp 316 95
imp 317 95
all 318
imp 319 95
imp 320 95
all 321
imp 322 95
all 323
+ 57 0
= 325 9
imp 326 95
all 327
imp 328 95
all 329
= 325 20
imp 331 95
all 332
imp 333 95
= 325 8
imp 335 95
all 336
imp 337 95
= 325 75
imp 339 95
all 340
imp 341 95
imp 338 342
imp 334 343
all 344
all 345
* 133 0
= 347 20
imp 348 95
all 349
imp 350 95
= 347 75
imp 352 95
all 353
imp 354 95
imp 351 355
all 356
all 357
all 358
imp 194 129
all 360
all 361
= 28 75
imp 363 95
all 364
imp 365 95
imp 338 366
all 367
all 368
= 11 133
imp 370 95
all 371
imp 372 95
= 65 20
imp 374 95
all 375
imp 376 95
imp 373 377
imp 338 378
all 379
imp 142 95
imp 380 381
imp 382 95
imp 383 95
imp 338 384
imp 385 95
imp 386 95
all 387
imp 388 95
all 389
all 390
s 133
= 10 392
imp 393 95
all 394
imp 395 95
* 392 0
+ 397 8
= 398 20
imp 399 95
all 400
imp 401 95
imp 402 95
imp 396 403
imp 404 95
imp 405 95
all 406
imp 407 95
all 408
all 409
* 274 0
+ 411 8
= 412 148
imp 413 95
all 414
imp 415 95
imp 416 95
imp 278 417
imp 418 95
imp 419 287
all 420
all 421
all 422
all 423
imp 287 95
all 425
imp 426 95
all 427
all 428
all 429
imp 338 218
all 431
* 8 8
* 8 433
s 434
= 64 435
imp 436 95
all 437
imp 438 95
imp 338 439
all 440
* 133 20
* 442 65
* 169 76
= 443 444
all 445
all 446
all 447
all 448
= 325 148
imp 450 95
all 451
imp 452 95
= 11 148
imp 454 95
all 455
imp 456 95
= 65 288
imp 458 95
all 459
imp 460 95
imp 457 461
imp 338 462
all 463
= 28 133
imp 465 95
all 466
imp 467 95
= 10 20
imp 469 95
all 470
imp 471 95
* 189 288
s 473
* 474 8
* 392 288
s 476
* 477 0
s 478
= 475 479
imp 480 95
all 481
imp 482 95
imp 483 95
all 484
imp 485 95
imp 472 486
imp 468 487
imp 464 488
imp 453 489
all 490
all 491
all 492
all 493
s 76
* 8 495
+ 496 0
* 20 497
s 498
s 75
* 500 495
= 499 501
all 502
all 503
all 504
= 65 133
imp 506 95
all 507
imp 508 95
imp 225 509
imp 338 510
all 511
= 10 133
imp 513 95
all 514
imp 515 95
* 9 148
s 517
* 518 0
* 392 148
s 520
* 521 20
s 522
= 519 523
imp 524 95
all 525
imp 526 95
imp 516 527
all 528
imp 529 95
all 530
imp 531 95
imp 512 532
imp 334 533
all 534
all 535
s 397
+ 442 8
* 537 538
+ 20 539
* 0 538
+ 541 20
* 542 392
+ 543 8
= 540 544
all 545
all 546
all 547
all 548
= 190 521
imp 550 95
all 551
imp 552 95
* 0 521
+ 554 20
= 288 555
imp 556 95
all 557
imp 558 95
imp 559 95
imp 553 560
imp 561 95
* 521 0
= 563 8
imp 564 95
all 565
imp 566 95
+ 288 8
= 568 555
imp 569 95
all 570
imp 571 95
imp 572 95
imp 553 573
imp 574 95
imp 567 575
imp 562 576
all 577
all 578
all 579
all 580
all 581
= 325 133
imp 583 95
all 584
imp 585 95
= 65 148
imp 587 95
all 588
imp 589 95
imp 373 590
imp 338 591
all 592
= 8 555
imp 594 95
all 595
imp 596 95
imp 597 95
imp 553 598
imp 599 95
= 190 288
imp 601 95
all 602
imp 603 95
v n6
* 189 605
s 606
= 10 607
imp 608 95
all 609
imp 610 95
v n7
* 0 607
+ 613 8
= 612 614
imp 615 95
all 616
imp 617 95
imp 618 95
imp 611 619
imp 620 95
= 133 614
imp 622 95
all 623
imp 624 95
imp 625 95
imp 611 626
imp 627 95
imp 621 628
imp 604 629
all 630
all 631
imp 632 95
imp 600 633
imp 634 95
imp 635 95
all 636
imp 637 95
imp 373 638
imp 593 639
imp 586 640
all 641
all 642
all 643
all 644
imp 287 457
all 646
all 647
all 648
all 649
imp 221 472
all 651
all 652
s 148
+ 654 0
s 288
= 655 656
imp 657 95
all 658
imp 659 95
* 654 8
+ 661 133
= 662 288
* 654 0
+ 664 20
= 665 288
imp 666 225
imp 663 667
imp 660 668
all 669
all 670
all 671
all 672
all 673
all 674
= 190 392
imp 676 95
all 677
imp 678 95
+ 397 20
= 680 148
imp 681 95
all 682
imp 683 95
imp 684 95
imp 679 685
imp 686 95
= 398 148
imp 688 95
all 689
imp 690 95
imp 691 95
imp 396 692
imp 693 95
imp 694 125
imp 687 695
all 696
all 697
all 698
all 699
imp 287 419
all 701
all 702
all 703
all 704
= 10 521
imp 706 95
all 707
imp 708 95
+ 554 8
= 288 710
imp 711 95
all 712
imp 713 95
imp 714 95
imp 709 715
imp 716 95
imp 717 125
imp 562 718
all 719
all 720
all 721
all 722
all 723
= 149 8
imp 725 95
all 726
imp 727 95
* 189 148
s 729
= 10 730
imp 731 95
all 732
imp 733 95
* 0 730
+ 735 8
= 133 736
imp 737 95
all 738
imp 739 95
imp 740 95
imp 734 741
imp 742 95
imp 621 743
imp 604 744
all 745
all 746
imp 747 95
all 748
imp 749 95
imp 728 750
imp 380 751
imp 338 752
all 753
all 754
all 755
all 756
+ 392 0
s 661
= 758 759
imp 760 95
all 761
imp 762 95
* 0 759
+ 764 133
= 20 765
imp 766 95
all 767
imp 768 95
imp 769 95
imp 763 770
imp 771 95
= 190 605
imp 773 95
all 774
imp 775 95
* 189 612
s 777
= 10 778
imp 779 95
all 780
imp 781 95
v n8
* 0 778
+ 784 8
= 783 785
imp 786 95
all 787
imp 788 95
imp 789 95
imp 782 790
imp 791 95
imp 792 287
imp 776 793
all 794
all 795
imp 796 95
imp 772 797
imp 798 95
imp 799 95
all 800
imp 801 95
imp 802 95
all 803
imp 804 95
all 805
all 806
all 807
all 808
* 189 783
s 810
= 10 811
imp 812 95
all 813
imp 814 95
v n9
* 0 811
+ 817 8
= 816 818
imp 819 95
all 820
imp 821 95
imp 822 95
imp 815 823
imp 824 95
imp 825 621
imp 604 826
all 827
all 828
= 190 133
imp 830 95
all 831
imp 832 95
= 288 736
imp 834 95
all 835
imp 836 95
imp 837 95
imp 734 838
imp 839 95
imp 840 621
imp 833 841
imp 829 842
all 843
all 844
all 845
all 846
all 847
all 848
all 849
* 8 612
s 851
+ 852 0
= 853 294
imp 854 95
all 855
imp 856 95
+ 299 851
= 148 858
imp 859 95
all 860
imp 861 95
imp 862 95
imp 857 863
imp 864 95
imp 287 865
imp 776 866
all 867
all 868
imp 772 95
imp 869 870
imp 871 95
imp 872 95
imp 268 873
imp 874 95
imp 875 95
all 876
imp 877 95
imp 878 95
all 879
imp 880 95
s 605
= 190 882
imp 883 95
all 884
imp 885 95
imp 886 866
all 887
all 888
* 133 288
s 890
+ 891 0
s 654
* 893 8
s 894
= 892 895
imp 896 95
all 897
imp 898 95
* 0 895
+ 900 890
= 20 901
imp 902 95
all 903
imp 904 95
imp 905 95
imp 899 906
imp 907 95
imp 908 95
imp 889 909
imp 910 95
imp 911 95
imp 268 912
imp 913 95
imp 914 95
all 915
imp 916 95
imp 917 95
all 918
imp 919 95
imp 881 920
all 921
all 922
all 923
imp 881 95
all 925
imp 926 95
all 927
all 928
= 655 133
imp 930 95
all 931
imp 932 95
s 167
+ 934 0
= 935 169
imp 936 95
all 937
imp 938 95
imp 129 939
imp 334 940
imp 933 941
all 942
all 943
all 944
all 945
= 149 57
imp 947 95
all 948
imp 949 95
= 8 1
imp 950 951
= 20 1
imp 953 951
= 190 612
imp 955 95
all 956
imp 957 95
* 8 816
s 959
+ 960 0
= 961 294
imp 962 95
all 963
imp 964 95
+ 299 959
= 148 966
imp 967 95
all 968
imp 969 95
imp 970 95
imp 965 971
imp 972 95
imp 287 973
imp 958 974
all 975
all 976
* 656 8
s 978
= 758 979
imp 980 95
all 981
imp 982 95
* 0 979
+ 984 133
= 20 985
imp 986 95
all 987
imp 988 95
imp 989 95
imp 983 990
imp 991 95
imp 992 95
imp 977 993
imp 994 95
imp 995 95
imp 268 996
imp 997 95
imp 998 95
all 999
imp 1000 95
imp 1001 95
all 1002
imp 1003 95
= 70 133
imp 1005 95
imp 1004 1006
imp 1007 95
imp 1008 95
all 1009
imp 1010 95
= 253 148
imp 1012 95
all 1013
imp 1014 95
imp 953 95
* 148 0
= 1017 8
imp 1018 95
all 1019
imp 1020 95
imp 1021 95
imp 1016 1022
imp 1015 1023
imp 1024 95
imp 1011 1025
imp 1026 95
imp 1027 95
imp 954 1028
imp 1029 95
imp 1030 95
imp 952 1031
imp 1032 95
imp 1033 95
all 1034
imp 1035 95
imp 1036 95
all 1037
imp 1038 95
all 1039
all 1040
= 253 20
imp 1042 95
all 1043
imp 1044 95
= 0 57
imp 1046 95
= 0 20
imp 1047 1048
imp 509 1049
all 1050
imp 1051 95
imp 1045 1052
imp 1053 95
= 134 57
imp 1055 95
all 1056
imp 1057 95
imp 1058 951
= 133 1
imp 1060 951
* 8 783
s 1062
+ 1063 0
= 1064 294
imp 1065 95
all 1066
imp 1067 95
+ 299 1062
= 148 1069
imp 1070 95
all 1071
imp 1072 95
imp 1073 95
imp 1068 1074
imp 1075 95
imp 287 1076
imp 958 1077
all 1078
all 1079
imp 1080 993
imp 1081 95
imp 1082 95
imp 268 1083
imp 1084 95
imp 1085 95
all 1086
imp 1087 95
imp 1088 95
all 1089
imp 1090 95
= 70 148
imp 1092 95
imp 1091 1093
imp 1094 95
imp 1095 95
all 1096
imp 1097 95
= 253 133
imp 1099 95
all 1100
imp 1101 95
imp 1060 95
= 347 8
imp 1104 95
all 1105
imp 1106 95
imp 1107 95
imp 1103 1108
imp 1102 1109
imp 1110 95
imp 1098 1111
imp 1112 95
imp 1113 95
imp 1061 1114
imp 1115 95
imp 1116 95
imp 1059 1117
imp 1118 95
imp 1119 95
all 1120
imp 1121 95
imp 1054 1122
imp 1054 95
imp 1124 212
imp 1125 95
imp 1123 1126
imp 1127 95
imp 1128 95
all 1129
imp 1130 95
all 1131
all 1132
= 253 8
imp 1134 95
all 1135
imp 1136 95
= 0 8
imp 1047 1138
imp 377 1139
all 1140
imp 1141 95
imp 1137 1142
imp 1143 95
imp 1144 95
imp 1128 212
all 1146
imp 1145 1147
all 1148
all 1149
= 76 8
imp 1151 95
all 1152
imp 1153 95
imp 1154 1107
imp 351 1155
all 1156
all 1157
all 1158
* 8 605
s 1160
+ 1161 0
= 1162 294
imp 1163 95
all 1164
imp 1165 95
+ 299 1160
= 148 1167
imp 1168 95
all 1169
imp 1170 95
imp 1171 95
imp 1166 1172
imp 1173 95
imp 287 1174
imp 272 1175
all 1176
all 1177
= 758 255
imp 1179 95
all 1180
imp 1181 95
+ 260 133
= 20 1183
imp 1184 95
all 1185
imp 1186 95
imp 1187 95
imp 1182 1188
imp 1189 95
imp 1190 95
imp 1178 1191
imp 1192 95
imp 1193 95
imp 268 1194
imp 1195 95
imp 1196 95
all 1197
imp 1198 95
imp 1199 95
all 1200
imp 1201 95
imp 1202 1046
all 1203
all 1204
= 758 895
imp 1206 95
all 1207
imp 1208 95
+ 900 133
= 20 1210
imp 1211 95
all 1212
imp 1213 95
imp 1214 95
imp 1209 1215
imp 1216 95
imp 1217 95
imp 889 1218
imp 1219 95
imp 1220 95
imp 268 1221
imp 1222 95
imp 1223 95
all 1224
imp 1225 95
imp 1226 95
all 1227
imp 1228 95
* 0 133
= 8 1230
imp 1231 95
imp 1091 1232
imp 1233 95
imp 1234 95
all 1235
imp 1236 95
imp 1229 1237
all 1238
all 1239
all 1240
= 655 979
imp 1242 95
all 1243
imp 1244 95
+ 984 148
= 20 1246
imp 1247 95
all 1248
imp 1249 95
imp 1250 95
imp 1245 1251
imp 1252 95
imp 1253 95
imp 1080 1254
imp 1255 95
imp 1256 95
imp 268 1257
imp 1258 95
imp 1259 95
all 1260
imp 1261 95
imp 1262 95
all 1263
imp 1264 95
imp 1091 125
imp 1265 1266
all 1267
all 1268
all 1269
all 1270
imp 776 974
all 1272
all 1273
imp 1274 870
imp 1275 95
imp 1276 95
imp 268 1277
imp 1278 95
imp 1279 95
all 1280
imp 1281 95
imp 1282 95
all 1283
imp 1284 95
+ 783 605
= 190 1286
imp 1287 95
all 1288
imp 1289 95
imp 1290 974
all 1291
all 1292
* 288 133
s 1294
+ 1295 0
+ 605 148
s 1297
* 1298 8
s 1299
= 1296 1300
imp 1301 95
all 1302
imp 1303 95
* 0 1300
+ 1305 1294
= 20 1306
imp 1307 95
all 1308
imp 1309 95
imp 1310 95
imp 1304 1311
imp 1312 95
imp 1313 95
imp 1293 1314
imp 1315 95
imp 1316 95
imp 268 1317
imp 1318 95
imp 1319 95
all 1320
imp 1321 95
imp 1322 95
all 1323
imp 1324 95
imp 1285 1325
all 1326
all 1327
imp 881 1328
all 1329
all 1330
all 1331
= 190 783
imp 1333 95
all 1334
imp 1335 95
imp 1336 974
all 1337
all 1338
* 882 8
s 1340
= 655 1341
imp 1342 95
all 1343
imp 1344 95
* 0 1341
+ 1346 148
= 20 1347
imp 1348 95
all 1349
imp 1350 95
imp 1351 95
imp 1345 1352
imp 1353 95
imp 1354 95
imp 1339 1355
imp 1356 95
imp 1357 95
imp 268 1358
imp 1359 95
imp 1360 95
all 1361
imp 1362 95
imp 1363 95
all 1364
imp 1365 95
imp 1004 1154
imp 1366 1367
imp 153 1368
all 1369
all 1370
all 1371
all 1372
all 1373
* 442 0
= 1375 169
imp 1376 95
all 1377
imp 1378 95
imp 1379 1154
imp 1016 1380
all 1381
all 1382
all 1383
= 253 288
imp 1385 95
all 1386
imp 1387 95
v n10
* 8 1389
s 1390
+ 1391 0
= 1392 294
imp 1393 95
all 1394
imp 1395 95
+ 299 1390
= 148 1397
imp 1398 95
all 1399
imp 1400 95
imp 1401 95
imp 1396 1402
imp 1403 95
imp 287 1404
imp 958 1405
all 1406
all 1407
imp 1408 993
imp 1409 95
imp 1410 95
imp 268 1411
imp 1412 95
imp 1413 95
all 1414
imp 1415 95
imp 1416 95
all 1417
imp 1418 95
imp 1419 1005
all 1420
* 288 0
= 1422 8
imp 1423 95
all 1424
imp 1425 95
imp 1426 95
= 190 816
imp 1428 95
all 1429
imp 1430 95
imp 1431 1405
all 1432
all 1433
s 612
* 1435 8
s 1436
= 758 1437
imp 1438 95
all 1439
imp 1440 95
* 0 1437
+ 1442 133
= 20 1443
imp 1444 95
all 1445
imp 1446 95
imp 1447 95
imp 1441 1448
imp 1449 95
imp 1450 95
imp 1434 1451
imp 1452 95
imp 1453 95
imp 268 1454
imp 1455 95
imp 1456 95
all 1457
imp 1458 95
imp 1459 95
all 1460
imp 1461 95
imp 1462 590
all 1463
= 149 20
imp 1465 95
all 1466
imp 1467 95
imp 1464 1468
imp 1468 1464
imp 1470 95
imp 1469 1471
imp 1472 95
imp 1427 1473
imp 1421 1474
imp 1016 1475
imp 1388 1476
all 1477
all 1478
all 1479
all 1480
all 1481
+ 288 0
= 1483 57
imp 1484 95
all 1485
imp 1486 95
imp 1487 953
imp 1060 953
imp 1336 1405
all 1490
all 1491
= 758 1341
imp 1493 95
all 1494
imp 1495 95
+ 1346 133
= 20 1497
imp 1498 95
all 1499
imp 1500 95
imp 1501 95
imp 1496 1502
imp 1503 95
imp 1504 95
imp 1492 1505
imp 1506 95
imp 1507 95
imp 268 1508
imp 1509 95
imp 1510 95
all 1511
imp 1512 95
imp 1513 95
all 1514
imp 1515 95
* 0 20
= 1517 148
imp 1518 95
imp 1516 1519
imp 1520 95
imp 1521 95
all 1522
imp 1523 95
= 1422 20
imp 1525 95
all 1526
imp 1527 95
imp 1528 95
imp 1103 1529
imp 1388 1530
imp 1531 95
imp 1524 1532
imp 1533 95
imp 1534 95
imp 1489 1535
imp 1536 95
imp 1537 95
imp 1488 1538
imp 1539 95
imp 1004 1005
imp 1540 1541
all 1542
all 1543
all 1544
all 1545
all 1546
all 1541
imp 1033 1548
all 1549
all 1550
all 1551
all 1552
imp 1033 1024
all 1554
all 1555
all 1556
all 1557
imp 1004 590
all 1559
imp 1033 1560
all 1561
all 1562
all 1563
all 1564
= 1 1
imp 1566 951
= 70 1
imp 1568 95
imp 1091 1569
imp 1570 95
imp 1571 95
all 1572
imp 1573 95
imp 1566 95
imp 1575 1108
imp 1102 1576
imp 1577 95
imp 1574 1578
imp 1579 95
imp 1580 95
imp 1567 1581
imp 1582 95
imp 1583 95
imp 1059 1584
imp 1585 95
imp 1586 951
all 1587
all 1588
all 1589
imp 1033 952
all 1591
all 1592
all 1593
all 1594
+ 605 0
= 1596 57
imp 1597 95
all 1598
imp 1599 95
imp 1600 1060
= 148 1
imp 1602 1060
v n11
* 8 1604
s 1605
+ 1606 0
= 1607 294
imp 1608 95
all 1609
imp 1610 95
+ 299 1605
= 148 1612
imp 1613 95
all 1614
imp 1615 95
imp 1616 95
imp 1611 1617
imp 1618 95
imp 287 1619
imp 1431 1620
all 1621
all 1622
imp 1623 1451
imp 1624 95
imp 1625 95
imp 268 1626
imp 1627 95
imp 1628 95
all 1629
imp 1630 95
imp 1631 95
all 1632
imp 1633 95
= 1230 288
imp 1635 95
imp 1634 1636
imp 1637 95
imp 1638 95
all 1639
imp 1640 95
= 253 605
imp 1642 95
all 1643
imp 1644 95
imp 1602 95
* 605 0
= 1647 133
imp 1648 95
all 1649
imp 1650 95
imp 1651 95
imp 1646 1652
imp 1645 1653
imp 1654 95
imp 1641 1655
imp 1656 95
imp 1657 95
imp 1603 1658
imp 1659 95
imp 1660 95
imp 1601 1661
imp 1662 95
imp 1600 951
imp 1602 951
imp 958 1620
all 1666
all 1667
imp 1668 993
imp 1669 95
imp 1670 95
imp 268 1671
imp 1672 95
imp 1673 95
all 1674
imp 1675 95
imp 1676 95
all 1677
imp 1678 95
= 70 288
imp 1680 95
imp 1679 1681
imp 1682 95
imp 1683 95
all 1684
imp 1685 95
= 1647 8
imp 1687 95
all 1688
imp 1689 95
imp 1690 95
imp 1646 1691
imp 1645 1692
imp 1693 95
imp 1686 1694
imp 1695 95
imp 1696 95
imp 1665 1697
imp 1698 95
imp 1699 95
imp 1664 1700
imp 1701 95
= 133 8
imp 1702 1703
imp 1663 1704
all 1705
all 1706
all 1707
all 1708
all 1709
all 1710
imp 1516 1093
imp 1712 95
imp 1713 95
all 1714
imp 1715 95
imp 1103 1427
imp 1388 1717
imp 1718 95
imp 1716 1719
imp 1720 95
imp 1721 95
imp 1489 1722
imp 1723 95
imp 1724 95
imp 1488 1725
imp 1726 95
imp 1727 95
all 1728
imp 1729 95
imp 1487 951
imp 1419 1093
imp 1732 95
imp 1733 95
all 1734
imp 1735 95
imp 1736 1719
imp 1737 95
imp 1738 95
imp 1061 1739
imp 1740 95
imp 1741 95
imp 1731 1742
imp 1743 95
imp 1744 95
all 1745
imp 1746 95
imp 1747 125
imp 1730 1748
all 1749
all 1750
all 1751
all 1752
= 0 133
imp 1047 1754
imp 590 1755
all 1756
imp 1757 95
imp 1102 1758
imp 1759 95
imp 950 953
imp 1602 953
imp 1339 1505
imp 1763 95
imp 1764 95
imp 268 1765
imp 1766 95
imp 1767 95
all 1768
imp 1769 95
imp 1770 95
all 1771
imp 1772 95
imp 1773 1681
imp 1774 95
imp 1775 95
all 1776
imp 1777 95
imp 1646 1022
imp 1015 1779
imp 1780 95
imp 1778 1781
imp 1782 95
imp 1783 95
imp 1762 1784
imp 1785 95
imp 1786 95
imp 1761 1787
imp 1788 95
imp 1789 95
all 1790
imp 1791 95
imp 1760 1792
imp 1760 95
imp 1794 951
imp 1795 95
imp 1793 1796
imp 1797 95
imp 1004 1681
imp 1799 95
imp 1800 95
all 1801
imp 1802 95
imp 1803 1781
imp 1804 95
imp 1805 95
imp 1665 1806
imp 1807 95
imp 1808 95
imp 952 1809
imp 1810 95
imp 1811 95
all 1812
imp 1813 95
imp 1760 1814
imp 1794 212
imp 1816 95
imp 1815 1817
imp 1818 95
imp 1819 125
imp 1798 1820
all 1821
all 1822
all 1823
all 1824
imp 1702 95
all 1826
imp 1827 95
imp 1828 1048
all 1829
imp 1033 1830
all 1831
all 1832
all 1833
all 1834
imp 881 338
all 1836
all 1837
imp 338 1838
all 1839
imp 213 129
imp 1154 1841
all 1842
all 1843
= 54 8
imp 1845 95
all 1846
imp 1847 95
imp 1848 212
all 1849
imp 377 125
imp 1154 1851
all 1852
all 1853
= 65 57
imp 1855 95
all 1856
imp 1857 95
imp 1858 1046
all 1859
imp 212 951
= 58 8
imp 1862 95
imp 1091 1863
imp 1864 95
imp 1865 95
all 1866
imp 1867 95
= 347 57
imp 1869 95
all 1870
imp 1871 95
imp 1872 95
imp 213 1873
imp 1102 1874
imp 1875 95
imp 1868 1876
imp 1877 95
imp 1878 95
imp 1861 1879
imp 1880 95
imp 1881 95
imp 1059 1882
imp 1883 95
imp 881 1884
imp 1102 1885
all 1886
all 1887
all 1888
imp 1419 1006
imp 1890 95
imp 1891 95
all 1892
imp 1893 95
imp 1016 1427
imp 1388 1895
imp 1896 95
imp 1894 1897
imp 1898 95
imp 1899 95
imp 954 1900
imp 1901 95
imp 1902 95
imp 1731 1903
imp 1904 95
imp 1905 95
all 1906
imp 1907 95
imp 1908 1048
imp 1265 1909
all 1910
all 1911
imp 1045 1912
all 1913
all 1914
imp 1128 1122
imp 1054 1916
all 1917
all 1918
all 1919
= 0 148
imp 1047 1921
imp 461 1922
all 1923
imp 1924 95
imp 1015 1925
imp 1926 95
imp 1927 1908
imp 1927 95
imp 1929 212
imp 1930 95
imp 1928 1931
imp 1932 95
imp 1933 1048
imp 1265 1934
all 1935
all 1936
imp 1054 1937
all 1938
all 1939
= 758 288
imp 1941 95
all 1942
imp 1943 95
* 148 133
+ 1945 20
= 1946 288
imp 1947 95
imp 1944 1948
imp 1949 95
= 10 288
imp 1951 95
all 1952
imp 1953 95
* 148 8
+ 1955 0
= 1956 288
imp 1957 95
imp 1954 1958
imp 1959 95
= 20 0
imp 1961 95
imp 1703 1962
imp 1963 95
imp 1960 1964
imp 1950 1965
all 1966
all 1967
all 1968
all 1969
all 1970
all 1971
= 10 148
imp 1973 95
all 1974
imp 1975 95
+ 442 0
= 1977 148
imp 1978 95
imp 1976 1979
imp 1980 95
imp 1981 95
all 1982
imp 1983 95
imp 586 1984
imp 1985 95
imp 954 1986
imp 1987 95
imp 953 212
+ 169 0
= 1990 148
imp 1991 95
imp 1976 1992
imp 1993 95
imp 1994 95
all 1995
imp 1996 95
imp 586 1997
imp 1998 95
imp 1989 1999
imp 2000 95
imp 2001 125
imp 1988 2002
all 2003
all 2004
all 2005
all 2006
+ 75 0
= 2008 133
imp 2009 95
imp 516 2010
imp 2011 95
imp 2012 1988
all 2013
all 2014
all 2015
all 2016
= 1990 20
imp 2018 95
imp 1976 2019
imp 2020 95
imp 2021 95
all 2022
imp 2023 95
imp 586 2024
imp 2025 95
imp 1989 2026
imp 2027 95
imp 2028 1151
imp 351 2029
all 2030
all 2031
all 2032
imp 237 95
all 2034
imp 2035 95
imp 2036 212
all 2037
imp 377 377
imp 108 2039
all 2040
imp 2041 95
imp 98 2042
imp 2043 95
imp 2044 95
imp 108 2045
imp 2046 95
all 2047
imp 2012 95
all 2049
imp 2050 95
imp 2051 95
all 2052
imp 2053 95
imp 338 2054
all 2055
all 2056
imp 953 1754
+ 347 8
= 2059 148
imp 2060 95
all 2061
imp 2062 95
imp 2063 95
imp 516 2064
imp 2065 95
imp 586 2066
imp 2067 95
imp 2058 2068
imp 2069 95
imp 2012 2070
all 2071
all 2072
all 2073
all 2074
imp 951 1048
+ 76 8
= 2077 133
imp 2078 95
all 2079
imp 2080 95
imp 2081 95
imp 472 2082
imp 2083 95
imp 334 2084
imp 2085 95
imp 2076 2086
imp 2087 95
imp 2088 95
all 2089
imp 2090 95
all 2091
all 2092
imp 509 377
imp 590 2094
all 2095
imp 2096 95
imp 377 2097
imp 2098 95
imp 2099 95
imp 509 2100
imp 2101 95
imp 590 377
imp 509 2103
all 2104
imp 2105 95
imp 509 2106
imp 2107 95
imp 2108 95
imp 377 2109
imp 2110 95
imp 2102 2111
all 2112
all 2113
all 2114
= 347 21
imp 2116 95
all 2117
imp 2118 95
imp 2119 1107
imp 351 2120
all 2121
all 2122
all 2123
imp 2119 351
imp 1107 2125
all 2126
all 2127
all 2128
+ 20 169
+ 1 347
= 2130 2131
imp 2132 95
all 2133
imp 2134 95
imp 2135 95
all 2136
imp 2137 95
imp 2138 1154
all 2139
all 2140
* 288 8
+ 148 2142
+ 133 1422
= 2143 2144
imp 2145 95
all 2146
imp 2147 95
imp 2148 95
all 2149
imp 2150 95
+ 133 2142
+ 20 1422
= 2152 2153
imp 2154 95
all 2155
imp 2156 95
imp 2157 95
all 2158
imp 2159 95
= 2143 2153
imp 2161 95
all 2162
imp 2163 95
imp 2164 95
all 2165
imp 2166 95
imp 2160 2167
imp 2151 2168
all 2169
all 2170
all 2171
all 2172
+ 133 1955
+ 20 1017
= 2174 2175
imp 2176 95
all 2177
imp 2178 95
imp 2179 95
all 2180
imp 2181 95
+ 20 1955
+ 133 1017
= 2183 2184
imp 2185 95
all 2186
imp 2187 95
imp 2188 95
all 2189
imp 2190 95
imp 2182 2191
all 2192
all 2193
all 2194
= 1017 133
imp 2196 95
all 2197
imp 2198 95
imp 2182 2160
imp 2199 2200
all 2201
all 2202
all 2203
all 2204
imp 1154 2138
all 2206
all 2207
imp 461 377
imp 590 2209
all 2210
imp 2211 95
imp 590 2212
imp 2213 95
imp 2214 95
imp 509 2215
imp 2216 95
imp 509 2209
all 2218
imp 2219 95
imp 590 2220
imp 2221 95
imp 2222 95
imp 377 2223
imp 2224 95
imp 2217 2225
imp 2151 2226
all 2227
all 2228
all 2229
all 2230
imp 951 212
imp 334 2051
imp 2233 95
imp 2232 2234
imp 2235 95
imp 2236 95
all 2237
imp 2238 95
all 2239
all 2240
imp 2070 2012
imp 1988 2242
imp 586 2243
all 2244
all 2245
all 2246
all 2247
imp 2070 2009
imp 1988 2249
all 2250
all 2251
all 2252
all 2253
+ 148 347
= 2130 2255
imp 2256 95
all 2257
imp 2258 95
imp 2259 95
all 2260
imp 2261 95
imp 2088 2262
all 2263
all 2264
all 2265
= 8 20
imp 1060 2267
= 190 148
imp 2269 95
all 2270
imp 2271 95
+ 1017 20
= 2273 133
imp 2274 95
all 2275
imp 2276 95
imp 2277 95
imp 2272 2278
imp 2279 95
imp 453 2280
imp 2281 95
imp 2268 2282
imp 2283 95
imp 461 2103
all 2285
imp 2286 95
imp 509 2287
imp 2288 95
imp 2289 95
imp 590 2290
imp 2291 95
imp 2225 2292
imp 2284 2293
all 2294
all 2295
all 2296
all 2297
imp 2102 95
all 2299
imp 2300 95
imp 468 2301
all 2302
all 2303
all 2304
all 2301
all 2306
imp 1154 1379
all 2308
all 2309
all 2310
= 347 288
imp 2312 95
all 2313
imp 2314 95
= 347 148
imp 2316 95
all 2317
imp 2318 95
= 65 605
imp 2320 95
all 2321
imp 2322 95
imp 461 590
imp 2323 2324
all 2325
imp 2326 95
imp 2319 2327
imp 2328 95
imp 2329 95
imp 2315 2330
imp 2331 95
* 20 288
= 65 2333
imp 2334 95
all 2335
imp 2336 95
* 20 148
= 65 2338
imp 2339 95
all 2340
imp 2341 95
* 20 133
= 65 2343
imp 2344 95
all 2345
imp 2346 95
imp 2342 2347
imp 2337 2348
imp 2332 2349
all 2350
all 2351
all 2352
all 2353
all 2354
imp 125 1154
all 2356
all 2357
imp 377 1046
imp 509 2359
all 2360
= 61 20
imp 2362 95
all 2363
imp 2364 95
imp 377 1858
imp 509 2366
all 2367
imp 2368 95
imp 103 2369
imp 2370 95
imp 2371 95
imp 2365 2372
imp 2373 95
imp 2361 2374
all 2375
all 2376
imp 509 1046
imp 377 2378
all 2379
= 65 442
imp 2381 95
all 2382
imp 2383 95
imp 2384 509
imp 509 2384
imp 2386 95
imp 2385 2387
imp 2388 95
imp 2380 2389
all 2390
all 2391
all 2392
imp 590 1046
imp 377 2394
all 2395
imp 2384 377
imp 377 2384
imp 2398 95
imp 2397 2399
imp 2400 95
imp 2396 2401
all 2402
all 2403
all 2404
imp 351 95
imp 355 95
imp 1108 2407
imp 2406 2408
imp 1760 2409
all 2410
all 2411
all 2412
= 253 612
imp 2414 95
all 2415
imp 2416 95
= 65 783
imp 2418 95
all 2419
imp 2420 95
= 0 612
imp 1047 2422
imp 2421 2423
all 2424
imp 2425 95
imp 2417 2426
imp 2427 95
= 288 1
imp 2429 95
+ 612 0
= 2431 57
imp 2432 95
all 2433
imp 2434 95
imp 2435 1060
imp 2429 1060
v n12
* 8 2438
s 2439
+ 2440 0
= 2441 294
imp 2442 95
all 2443
imp 2444 95
+ 299 2439
= 148 2446
imp 2447 95
all 2448
imp 2449 95
imp 2450 95
imp 2445 2451
imp 2452 95
imp 287 2453
imp 1431 2454
all 2455
all 2456
imp 2457 1451
imp 2458 95
imp 2459 95
imp 268 2460
imp 2461 95
imp 2462 95
all 2463
imp 2464 95
imp 2465 95
all 2466
imp 2467 95
= 1517 605
imp 2469 95
imp 2468 2470
imp 2471 95
imp 2472 95
all 2473
imp 2474 95
* 612 0
= 2476 20
imp 2477 95
all 2478
imp 2479 95
imp 2480 95
imp 2430 2481
imp 2417 2482
imp 2483 95
imp 2475 2484
imp 2485 95
imp 2486 95
imp 2437 2487
imp 2488 95
imp 2489 95
imp 2436 2490
imp 2491 95
imp 2435 953
imp 1336 2454
all 2494
all 2495
imp 2496 1505
imp 2497 95
imp 2498 95
imp 268 2499
imp 2500 95
imp 2501 95
all 2502
imp 2503 95
imp 2504 95
all 2505
imp 2506 95
imp 2507 1681
imp 2508 95
imp 2509 95
all 2510
imp 2511 95
= 2476 8
imp 2513 95
all 2514
imp 2515 95
imp 2516 95
imp 1646 2517
imp 2417 2518
imp 2519 95
imp 2512 2520
imp 2521 95
imp 2522 95
imp 1762 2523
imp 2524 95
imp 2525 95
imp 2493 2526
imp 2527 95
+ 133 20
= 2529 1
imp 2435 2530
* 288 148
= 2532 1
imp 2533 2530
+ 816 783
= 190 2535
imp 2536 95
all 2537
imp 2538 95
imp 2539 2454
all 2540
all 2541
+ 612 605
s 2543
* 2544 8
s 2545
= 758 2546
imp 2547 95
all 2548
imp 2549 95
* 0 2546
+ 2551 133
= 20 2552
imp 2553 95
all 2554
imp 2555 95
imp 2556 95
imp 2550 2557
imp 2558 95
imp 2559 95
imp 2542 2560
imp 2561 95
imp 2562 95
imp 268 2563
imp 2564 95
imp 2565 95
all 2566
imp 2567 95
imp 2568 95
all 2569
imp 2570 95
* 0 75
* 605 288
= 2572 2573
imp 2574 95
imp 2571 2575
imp 2576 95
imp 2577 95
all 2578
imp 2579 95
imp 2533 95
= 2476 75
imp 2582 95
all 2583
imp 2584 95
imp 2585 95
imp 2581 2586
imp 2417 2587
imp 2588 95
imp 2580 2589
imp 2590 95
imp 2591 95
imp 2534 2592
imp 2593 95
imp 2594 95
imp 2531 2595
imp 2596 95
imp 2528 2597
imp 2492 2598
imp 1646 2599
imp 2430 2600
imp 2428 2601
all 2602
all 2603
all 2604
all 2605
all 2606
all 2607
all 2608
imp 951 95
imp 2533 1060
= 70 2573
imp 2612 95
imp 2468 2613
imp 2614 95
imp 2615 95
all 2616
imp 2617 95
imp 2581 2517
imp 2417 2619
imp 2620 95
imp 2618 2621
imp 2622 95
imp 2623 95
imp 2611 2624
imp 2625 95
imp 2626 95
imp 2436 2627
imp 2628 95
imp 2629 95
all 2630
imp 2631 95
imp 2429 953
= 70 605
imp 2634 95
imp 2507 2635
imp 2636 95
imp 2637 95
all 2638
imp 2639 95
imp 2430 2517
imp 2417 2641
imp 2642 95
imp 2640 2643
imp 2644 95
imp 2645 95
imp 2633 2646
imp 2647 95
imp 2648 95
imp 2493 2649
imp 2650 95
imp 2651 95
all 2652
imp 2653 95
imp 2435 951
imp 958 2454
all 2656
all 2657
imp 2658 993
imp 2659 95
imp 2660 95
imp 268 2661
imp 2662 95
imp 2663 95
all 2664
imp 2665 95
imp 2666 95
all 2667
imp 2668 95
imp 2669 1681
imp 2670 95
imp 2671 95
all 2672
imp 2673 95
imp 2674 2520
imp 2675 95
imp 2676 95
imp 1665 2677
imp 2678 95
imp 2679 95
imp 2655 2680
imp 2681 95
imp 2682 95
all 2683
imp 2684 95
= 20 11
imp 2685 2686
imp 2654 2687
imp 2632 2688
all 2689
all 2690
all 2691
imp 213 2692
imp 2610 2693
imp 1760 2694
all 2695
all 2696
all 2697
= 65 612
imp 2699 95
all 2700
imp 2701 95
= 0 605
imp 1047 2703
imp 2702 2704
all 2705
imp 2706 95
imp 1645 2707
imp 2708 95
imp 2709 2632
imp 2709 95
imp 2711 953
imp 2712 95
imp 2710 2713
imp 2714 95
imp 2709 2654
imp 2711 951
imp 2717 95
imp 2716 2718
imp 2719 95
imp 2709 2685
imp 2711 212
imp 2722 95
imp 2721 2723
imp 2724 95
imp 2725 2686
imp 2720 2726
imp 2715 2727
all 2728
all 2729
all 2730
imp 213 2731
imp 2610 2732
all 2733
all 2734
all 2735
= 2008 1
imp 2737 95
imp 516 2738
imp 2739 95
imp 2740 95
all 2741
imp 2742 95
imp 334 2743
imp 2744 95
imp 2232 2745
imp 2746 95
imp 2747 212
all 2748
all 2749
imp 1586 95
all 2751
imp 2752 95
imp 2753 212
all 2754
all 2755
imp 1054 2753
imp 2757 1126
imp 2758 95
imp 2759 212
all 2760
all 2761
= 1647 612
imp 2763 95
all 2764
imp 2765 95
imp 2429 1602
= 325 605
imp 2768 95
all 2769
imp 2770 95
= 10 612
imp 2772 95
all 2773
imp 2774 95
+ 2573 0
= 2776 612
imp 2777 95
imp 2775 2778
imp 2779 95
imp 2780 95
all 2781
imp 2782 95
imp 2771 2783
imp 2784 95
imp 2767 2785
imp 2786 95
imp 1487 1060
= 612 1
imp 2789 1060
= 70 783
imp 2791 95
imp 1462 2792
imp 2793 95
imp 2794 95
all 2795
imp 2796 95
imp 2789 95
imp 2798 1427
imp 1388 2799
imp 2800 95
imp 2797 2801
imp 2802 95
imp 2803 95
imp 2790 2804
imp 2805 95
imp 2806 95
imp 2788 2807
imp 2808 95
imp 2809 95
all 2810
imp 2811 95
imp 1927 2812
imp 1929 953
imp 2814 95
imp 2813 2815
imp 2816 95
= 605 1
imp 2818 953
= 70 612
imp 2820 95
imp 1516 2821
imp 2822 95
imp 2823 95
all 2824
imp 2825 95
imp 2818 95
imp 2827 1427
imp 1388 2828
imp 2829 95
imp 2826 2830
imp 2831 95
imp 2832 95
imp 2819 2833
imp 2834 95
imp 2835 95
imp 1488 2836
imp 2837 95
imp 2838 95
all 2839
imp 2840 95
imp 1927 2841
imp 1929 951
imp 2843 95
imp 2842 2844
imp 2845 95
imp 2429 951
imp 1419 2635
imp 2848 95
imp 2849 95
all 2850
imp 2851 95
imp 2430 1427
imp 1388 2853
imp 2854 95
imp 2852 2855
imp 2856 95
imp 2857 95
imp 2847 2858
imp 2859 95
imp 2860 95
imp 1731 2861
imp 2862 95
imp 2863 95
all 2864
imp 2865 95
imp 1927 2866
imp 2867 1931
imp 2868 95
imp 468 222
imp 138 212
imp 2871 95
imp 2870 2872
imp 2873 95
imp 2869 2874
imp 2846 2875
imp 2817 2876
imp 2787 2877
imp 2766 2878
all 2879
all 2880
all 2881
all 2882
all 2883
all 2884
all 2885
imp 881 590
imp 1798 2887
all 2888
all 2889
all 2890
all 2891
imp 1154 95
imp 1036 212
all 2894
imp 2893 2895
all 2896
all 2897
= 28 57
imp 2899 95
all 2900
imp 2901 95
imp 2902 2895
all 2903
all 2904
= 57 1
imp 2906 951
= 70 57
imp 2908 95
imp 1091 2909
imp 2910 95
imp 2911 95
all 2912
imp 2913 95
imp 2906 95
imp 2915 1108
imp 1102 2916
imp 2917 95
imp 2914 2918
imp 2919 95
imp 2920 95
imp 2907 2921
imp 2922 95
imp 2923 95
imp 1059 2924
imp 2925 95
imp 2926 95
all 2927
imp 2928 95
imp 2929 212
all 2930
all 2931
imp 1054 2929
imp 2933 1126
imp 2934 95
imp 2935 212
all 2936
all 2937
* 8 1
s 2939
+ 2940 0
= 2941 294
imp 2942 95
all 2943
imp 2944 95
+ 299 2939
= 148 2946
imp 2947 95
all 2948
imp 2949 95
imp 2950 95
imp 2945 2951
imp 2952 95
imp 287 2953
imp 886 2954
all 2955
all 2956
imp 2957 1218
imp 2958 95
imp 2959 95
imp 268 2960
imp 2961 95
imp 2962 95
all 2963
imp 2964 95
imp 2965 95
all 2966
imp 2967 95
imp 2968 212
all 2969
all 2970
imp 1408 1254
imp 2972 95
imp 2973 95
imp 268 2974
imp 2975 95
imp 2976 95
all 2977
imp 2978 95
imp 2979 95
all 2980
imp 2981 95
= 0 288
imp 1047 2983
imp 2323 2984
all 2985
imp 2986 95
imp 1388 2987
imp 2988 95
imp 1679 1006
imp 2990 95
imp 2991 95
all 2992
imp 2993 95
imp 1016 1691
imp 1645 2995
imp 2996 95
imp 2994 2997
imp 2998 95
imp 2999 95
imp 954 3000
imp 3001 95
imp 3002 95
imp 1664 3003
imp 3004 95
imp 3005 95
all 3006
imp 3007 95
imp 2989 3008
imp 2989 95
imp 3010 212
imp 3011 95
imp 3009 3012
imp 3013 95
= 0 2343
imp 3014 3015
imp 2982 3016
all 3017
all 3018
all 3019
imp 1128 3020
all 3021
all 3022
all 3023
imp 1154 125
imp 2356 95
imp 3025 3026
imp 3027 95
imp 1144 3028
imp 1054 3029
all 3030
all 3031
imp 1128 338
all 3033
imp 3034 1144
all 3035
all 3036
imp 377 95
imp 3038 1147
all 3039
all 3040
imp 3034 377
all 3042
all 3043
imp 1128 213
all 3045
imp 3046 377
all 3047
all 3048
imp 3046 125
imp 1054 3050
all 3051
all 3052
= 5 20
imp 3054 95
all 3055
imp 3056 95
imp 3057 115
= 28 1
imp 3059 95
all 3060
imp 3061 95
imp 3062 212
imp 3063 95
imp 3058 3064
imp 3065 95
imp 3066 1138
all 3067
all 3068
+ 783 0
= 3070 57
imp 3071 95
all 3072
imp 3073 95
imp 3074 2429
= 783 1
imp 3076 2429
= 190 1604
imp 3078 95
all 3079
imp 3080 95
v n13
* 8 3082
s 3083
+ 3084 0
= 3085 294
imp 3086 95
all 3087
imp 3088 95
+ 299 3083
= 148 3090
imp 3091 95
all 3092
imp 3093 95
imp 3094 95
imp 3089 3095
imp 3096 95
imp 287 3097
imp 3081 3098
all 3099
all 3100
s 816
* 3102 8
s 3103
= 758 3104
imp 3105 95
all 3106
imp 3107 95
* 0 3104
+ 3109 133
= 20 3110
imp 3111 95
all 3112
imp 3113 95
imp 3114 95
imp 3108 3115
imp 3116 95
imp 3117 95
imp 3101 3118
imp 3119 95
imp 3120 95
imp 268 3121
imp 3122 95
imp 3123 95
all 3124
imp 3125 95
imp 3126 95
all 3127
imp 3128 95
= 70 816
imp 3130 95
imp 3129 3131
imp 3132 95
imp 3133 95
all 3134
imp 3135 95
= 253 783
imp 3137 95
all 3138
imp 3139 95
imp 3076 95
* 783 0
= 3142 8
imp 3143 95
all 3144
imp 3145 95
imp 3146 95
imp 3141 3147
imp 3140 3148
imp 3149 95
imp 3136 3150
imp 3151 95
imp 3152 95
imp 3077 3153
imp 3154 95
imp 3155 95
imp 3075 3156
imp 3157 95
imp 3158 95
all 3159
imp 3160 95
imp 2428 3161
imp 2428 95
imp 3163 1602
imp 3164 95
imp 3162 3165
imp 3166 95
+ 882 0
= 3168 1437
imp 3169 95
all 3170
imp 3171 95
+ 1442 605
= 20 3173
imp 3174 95
all 3175
imp 3176 95
imp 3177 95
imp 3172 3178
imp 3179 95
imp 3180 95
imp 1623 3181
imp 3182 95
imp 3183 95
imp 268 3184
imp 3185 95
imp 3186 95
all 3187
imp 3188 95
imp 3189 95
all 3190
imp 3191 95
+ 1945 0
= 3193 783
imp 3194 95
imp 1954 3195
imp 3196 95
imp 3197 95
all 3198
imp 3199 95
imp 453 3200
imp 3201 95
imp 1489 3202
imp 3203 95
imp 3076 953
imp 2507 3131
imp 3206 95
imp 3207 95
all 3208
imp 3209 95
imp 3141 2517
imp 2417 3211
imp 3212 95
imp 3210 3213
imp 3214 95
imp 3215 95
imp 3205 3216
imp 3217 95
imp 3218 95
imp 2493 3219
imp 3220 95
imp 3221 95
all 3222
imp 3223 95
imp 2709 3224
imp 3225 2718
imp 3226 95
imp 2669 1093
imp 3228 95
imp 3229 95
all 3230
imp 3231 95
imp 1103 2517
imp 2417 3233
imp 3234 95
imp 3232 3235
imp 3236 95
imp 3237 95
imp 1061 3238
imp 3239 95
imp 3240 95
imp 2655 3241
imp 3242 95
imp 3243 95
all 3244
imp 3245 95
imp 2709 3246
imp 3247 2723
imp 3248 95
= 288 605
imp 3250 212
imp 3250 95
imp 3252 1138
imp 3253 95
imp 3251 3254
imp 3255 95
imp 3249 3256
imp 3227 3257
imp 3204 3258
imp 3192 3259
imp 3167 3260
all 3261
all 3262
all 3263
all 3264
all 3265
all 3266
all 3267
all 3268
hyp
mp 929 3270 3270
mp 3269 3271 3270
intro 3272
intro 3273
imp 3074 951
imp 958 3098
all 3276
all 3277
imp 3278 993
imp 3279 95
imp 3280 95
imp 268 3281
imp 3282 95
imp 3283 95
all 3284
imp 3285 95
imp 3286 95
all 3287
imp 3288 95
imp 3289 2635
imp 3290 95
imp 3291 95
all 3292
imp 3293 95
imp 2430 3147
imp 3140 3295
imp 3296 95
imp 3294 3297
imp 3298 95
imp 3299 95
imp 2847 3300
imp 3301 95
imp 3302 95
imp 3275 3303
imp 3304 95
imp 3305 95
all 3306
imp 3307 95
imp 2428 3308
imp 3163 212
imp 3310 95
imp 3309 3311
imp 3312 95
imp 3313 95
all 3314
imp 2818 951
imp 1091 2821
imp 3317 95
imp 3318 95
all 3319
imp 3320 95
imp 2827 1108
imp 1102 3322
imp 3323 95
imp 3321 3324
imp 3325 95
imp 3326 95
imp 3316 3327
imp 3328 95
imp 3329 95
imp 1059 3330
imp 3331 95
imp 3332 95
all 3333
imp 3334 95
imp 1054 3335
imp 3336 1126
imp 3337 95
imp 3338 95
all 3339
imp 3340 95
spec 1132 133 3270
spec 3341 288 3342
= 605 612
imp 3344 951
imp 3344 95
imp 3346 2267
imp 3347 95
imp 3345 3348
imp 3349 95
= 65 816
imp 3351 95
all 3352
imp 3353 95
= 0 783
imp 1047 3355
imp 3354 3356
all 3357
imp 3358 95
imp 3140 3359
imp 3360 95
imp 3361 95
+ 816 0
= 3363 57
imp 3364 95
all 3365
imp 3366 95
imp 3367 953
v n14
* 8 3369
s 3370
+ 3371 0
= 3372 294
imp 3373 95
all 3374
imp 3375 95
+ 299 3370
= 148 3377
imp 3378 95
all 3379
imp 3380 95
imp 3381 95
imp 3376 3382
imp 3383 95
imp 287 3384
imp 1336 3385
all 3386
all 3387
imp 3388 1505
imp 3389 95
imp 3390 95
imp 268 3391
imp 3392 95
imp 3393 95
all 3394
imp 3395 95
imp 3396 95
all 3397
imp 3398 95
imp 3399 1681
imp 3400 95
imp 3401 95
all 3402
imp 3403 95
= 253 816
imp 3405 95
all 3406
imp 3407 95
* 816 0
= 3409 8
imp 3410 95
all 3411
imp 3412 95
imp 3413 95
imp 1646 3414
imp 3408 3415
imp 3416 95
imp 3404 3417
imp 3418 95
imp 3419 95
imp 1762 3420
imp 3421 95
imp 3422 95
imp 3368 3423
imp 3424 95
imp 3425 95
all 3426
imp 3427 95
imp 3361 3428
imp 3362 951
imp 3430 95
imp 3429 3431
imp 3432 95
= 65 1389
imp 3434 95
all 3435
imp 3436 95
= 0 816
imp 1047 3438
imp 3437 3439
all 3440
imp 3441 95
imp 3408 3442
imp 3443 95
+ 1389 0
= 3445 57
imp 3446 95
all 3447
imp 3448 95
imp 3449 951
v n15
* 8 3451
s 3452
+ 3453 0
= 3454 294
imp 3455 95
all 3456
imp 3457 95
+ 299 3452
= 148 3459
imp 3460 95
all 3461
imp 3462 95
imp 3463 95
imp 3458 3464
imp 3465 95
imp 287 3466
imp 958 3467
all 3468
all 3469
imp 3470 993
imp 3471 95
imp 3472 95
imp 268 3473
imp 3474 95
imp 3475 95
all 3476
imp 3477 95
imp 3478 95
all 3479
imp 3480 95
imp 3481 2635
imp 3482 95
imp 3483 95
all 3484
imp 3485 95
= 253 1389
imp 3487 95
all 3488
imp 3489 95
* 1389 0
= 3491 8
imp 3492 95
all 3493
imp 3494 95
imp 3495 95
imp 2430 3496
imp 3490 3497
imp 3498 95
imp 3486 3499
imp 3500 95
imp 3501 95
imp 2847 3502
imp 3503 95
imp 3504 95
imp 3450 3505
imp 3506 95
imp 3507 95
all 3508
imp 3509 95
imp 3444 3510
imp 3444 95
imp 3512 212
imp 3513 95
imp 3511 3514
imp 3515 95
imp 3516 212
imp 3338 212
all 3518
imp 1145 3519
spec 1149 133 3270
spec 3520 612 3521
mp 3362 3522 3270
spec 3517 8 3523
imp 2902 1060
imp 1431 866
all 3526
all 3527
imp 3528 1451
imp 3529 95
imp 3530 95
imp 268 3531
imp 3532 95
imp 3533 95
all 3534
imp 3535 95
imp 3536 95
all 3537
imp 3538 95
imp 3539 2635
imp 3540 95
imp 3541 95
all 3542
imp 3543 95
imp 2430 2893
imp 1045 3545
imp 3546 95
imp 3544 3547
imp 3548 95
imp 3549 95
imp 2437 3550
imp 3551 95
imp 3552 95
imp 3525 3553
imp 3554 95
imp 3555 95
all 3556
imp 3557 95
imp 1144 3558
imp 1145 953
imp 3560 95
imp 3559 3561
imp 3562 95
subst 3563 605 612 3270 3270
mp 3433 3524 3564
mp 951 3270 3565
intro 3566
imp 3367 1060
= 816 1
imp 3569 1060
imp 1431 3385
all 3571
all 3572
imp 3573 1451
imp 3574 95
imp 3575 95
imp 268 3576
imp 3577 95
imp 3578 95
all 3579
imp 3580 95
imp 3581 95
all 3582
imp 3583 95
= 70 1389
imp 3585 95
imp 3584 3586
imp 3587 95
imp 3588 95
all 3589
imp 3590 95
imp 3569 95
imp 3592 3414
imp 3408 3593
imp 3594 95
imp 3591 3595
imp 3596 95
imp 3597 95
imp 3570 3598
imp 3599 95
imp 3600 95
imp 3568 3601
imp 3602 95
imp 3603 95
all 3604
imp 3605 95
imp 3361 3606
imp 3362 953
imp 3608 95
imp 3607 3609
imp 3610 95
imp 3367 951
imp 958 3385
all 3613
all 3614
imp 3615 993
imp 3616 95
imp 3617 95
imp 268 3618
imp 3619 95
imp 3620 95
all 3621
imp 3622 95
imp 3623 95
all 3624
imp 3625 95
imp 3626 2635
imp 3627 95
imp 3628 95
all 3629
imp 3630 95
imp 2430 3414
imp 3408 3632
imp 3633 95
imp 3631 3634
imp 3635 95
imp 3636 95
imp 2847 3637
imp 3638 95
imp 3639 95
imp 3612 3640
imp 3641 95
imp 3642 95
all 3643
imp 3644 95
imp 3361 3645
imp 3362 212
imp 3647 95
imp 3646 3648
imp 3649 95
= 16 20
imp 373 3651
imp 142 951
imp 3653 95
imp 3652 3654
imp 3074 953
imp 1336 3098
all 3657
all 3658
imp 3659 1505
imp 3660 95
imp 3661 95
imp 268 3662
imp 3663 95
imp 3664 95
all 3665
imp 3666 95
imp 3667 95
all 3668
imp 3669 95
imp 3670 1681
imp 3671 95
imp 3672 95
all 3673
imp 3674 95
imp 1646 3147
imp 3140 3676
imp 3677 95
imp 3675 3678
imp 3679 95
imp 3680 95
imp 1762 3681
imp 3682 95
imp 3683 95
imp 3656 3684
imp 3685 95
imp 3686 95
all 3687
imp 3688 95
imp 2428 3689
imp 3163 951
imp 3691 95
imp 3690 3692
imp 3693 95
imp 3074 1060
imp 1431 3098
all 3696
all 3697
imp 3698 1451
imp 3699 95
imp 3700 95
imp 268 3701
imp 3702 95
imp 3703 95
all 3704
imp 3705 95
imp 3706 95
all 3707
imp 3708 95
imp 3709 3586
imp 3710 95
imp 3711 95
all 3712
imp 3713 95
imp 3592 3147
imp 3140 3715
imp 3716 95
imp 3714 3717
imp 3718 95
imp 3719 95
imp 3570 3720
imp 3721 95
imp 3722 95
imp 3695 3723
imp 3724 95
imp 3725 95
all 3726
imp 3727 95
imp 2428 3728
imp 3163 953
imp 3730 95
imp 3729 3731
imp 3732 95
= 325 288
imp 3734 95
all 3735
imp 3736 95
= 10 605
imp 3738 95
all 3739
imp 3740 95
+ 2532 0
= 3742 816
imp 3743 95
imp 3741 3744
imp 3745 95
imp 3746 95
all 3747
imp 3748 95
imp 3737 3749
imp 3750 95
imp 1603 3751
imp 3752 95
= 1422 816
imp 3754 95
all 3755
imp 3756 95
= 1647 1389
imp 3758 95
all 3759
imp 3760 95
= 2776 1389
imp 3762 95
imp 2775 3763
imp 3764 95
imp 3765 95
all 3766
imp 3767 95
imp 2771 3768
imp 3769 95
imp 2767 3770
imp 3771 95
imp 3367 1602
= 1389 1
imp 3774 1602
= 190 1389
imp 3776 95
all 3777
imp 3778 95
imp 3779 3385
all 3780
all 3781
s 783
* 3783 8
s 3784
= 758 3785
imp 3786 95
all 3787
imp 3788 95
* 0 3785
+ 3790 133
= 20 3791
imp 3792 95
all 3793
imp 3794 95
imp 3795 95
imp 3789 3796
imp 3797 95
imp 3798 95
imp 3782 3799
imp 3800 95
imp 3801 95
imp 268 3802
imp 3803 95
imp 3804 95
all 3805
imp 3806 95
imp 3807 95
all 3808
imp 3809 95
= 70 1604
imp 3811 95
imp 3810 3812
imp 3813 95
imp 3814 95
all 3815
imp 3816 95
imp 3774 95
imp 3818 3414
imp 3408 3819
imp 3820 95
imp 3817 3821
imp 3822 95
imp 3823 95
imp 3775 3824
imp 3825 95
imp 3826 95
imp 3773 3827
imp 3828 95
imp 3829 95
all 3830
imp 3831 95
imp 3361 3832
imp 3362 1060
imp 3834 95
imp 3833 3835
imp 3836 95
imp 3399 2821
imp 3838 95
imp 3839 95
all 3840
imp 3841 95
imp 2827 3414
imp 3408 3843
imp 3844 95
imp 3842 3845
imp 3846 95
imp 3847 95
imp 2819 3848
imp 3849 95
imp 3850 95
imp 3368 3851
imp 3852 95
imp 3853 95
all 3854
imp 3855 95
imp 3361 3856
imp 3857 3431
imp 3858 95
= 28 148
imp 3860 95
all 3861
imp 3862 95
imp 3863 370
imp 1468 212
imp 3865 95
imp 3864 3866
imp 3867 95
imp 3650 3868
imp 3859 3869
imp 3837 3870
imp 3772 3871
imp 3761 3872
= 2476 1604
imp 3874 95
all 3875
imp 3876 95
imp 2818 2429
= 325 612
imp 3879 95
all 3880
imp 3881 95
= 10 783
imp 3883 95
all 3884
imp 3885 95
* 612 605
+ 3887 0
= 3888 1604
imp 3889 95
imp 3886 3890
imp 3891 95
imp 3892 95
all 3893
imp 3894 95
imp 3882 3895
imp 3896 95
imp 3878 3897
imp 3898 95
imp 3449 2429
= 1604 1
imp 3901 2429
imp 3081 3467
all 3903
all 3904
imp 3905 3118
imp 3906 95
imp 3907 95
imp 268 3908
imp 3909 95
imp 3910 95
all 3911
imp 3912 95
imp 3913 95
all 3914
imp 3915 95
= 70 2438
imp 3917 95
imp 3916 3918
imp 3919 95
imp 3920 95
all 3921
imp 3922 95
imp 3901 95
imp 3924 3496
imp 3490 3925
imp 3926 95
imp 3923 3927
imp 3928 95
imp 3929 95
imp 3902 3930
imp 3931 95
imp 3932 95
imp 3900 3933
imp 3934 95
imp 3935 95
all 3936
imp 3937 95
imp 3444 3938
imp 3512 1602
imp 3940 95
imp 3939 3941
imp 3942 95
imp 3449 953
imp 2789 953
imp 1336 3467
all 3946
all 3947
imp 3948 1505
imp 3949 95
imp 3950 95
imp 268 3951
imp 3952 95
imp 3953 95
all 3954
imp 3955 95
imp 3956 95
all 3957
imp 3958 95
imp 3959 2792
imp 3960 95
imp 3961 95
all 3962
imp 3963 95
imp 2798 3496
imp 3490 3965
imp 3966 95
imp 3964 3967
imp 3968 95
imp 3969 95
imp 3945 3970
imp 3971 95
imp 3972 95
imp 3944 3973
imp 3974 95
imp 3975 95
all 3976
imp 3977 95
imp 3444 3978
imp 3512 951
imp 3980 95
imp 3979 3981
imp 3982 95
imp 3481 2821
imp 3984 95
imp 3985 95
all 3986
imp 3987 95
imp 2827 3496
imp 3490 3989
imp 3990 95
imp 3988 3991
imp 3992 95
imp 3993 95
imp 3316 3994
imp 3995 95
imp 3996 95
imp 3450 3997
imp 3998 95
imp 3999 95
all 4000
imp 4001 95
imp 3444 4002
imp 4003 3514
imp 4004 95
= 28 288
imp 4006 95
all 4007
imp 4008 95
imp 4009 454
= 1483 20
imp 4011 95
all 4012
imp 4013 95
imp 4014 212
imp 4015 95
imp 4010 4016
imp 4017 95
imp 4005 4018
imp 3983 4019
imp 3943 4020
imp 3899 4021
imp 3877 4022
all 4023
= 3142 2438
imp 4025 95
all 4026
imp 4027 95
imp 2789 2818
= 325 783
imp 4030 95
all 4031
imp 4032 95
= 10 816
imp 4034 95
all 4035
imp 4036 95
* 783 612
+ 4038 0
= 4039 2438
imp 4040 95
imp 4037 4041
imp 4042 95
imp 4043 95
all 4044
imp 4045 95
imp 4033 4046
imp 4047 95
imp 4029 4048
imp 4049 95
= 65 1604
imp 4051 95
all 4052
imp 4053 95
= 0 1389
imp 1047 4055
imp 4054 4056
all 4057
imp 4058 95
imp 3490 4059
imp 4060 95
+ 1604 0
= 4062 57
imp 4063 95
all 4064
imp 4065 95
imp 4066 1060
= 2438 1
imp 4068 1060
v n16
* 8 4070
s 4071
+ 4072 0
= 4073 294
imp 4074 95
all 4075
imp 4076 95
+ 299 4071
= 148 4078
imp 4079 95
all 4080
imp 4081 95
imp 4082 95
imp 4077 4083
imp 4084 95
imp 287 4085
imp 1431 4086
all 4087
all 4088
imp 4089 1451
imp 4090 95
imp 4091 95
imp 268 4092
imp 4093 95
imp 4094 95
all 4095
imp 4096 95
imp 4097 95
all 4098
imp 4099 95
= 70 3082
imp 4101 95
imp 4100 4102
imp 4103 95
imp 4104 95
all 4105
imp 4106 95
= 253 1604
imp 4108 95
all 4109
imp 4110 95
imp 4068 95
* 1604 0
= 4113 8
imp 4114 95
all 4115
imp 4116 95
imp 4117 95
imp 4112 4118
imp 4111 4119
imp 4120 95
imp 4107 4121
imp 4122 95
imp 4123 95
imp 4069 4124
imp 4125 95
imp 4126 95
imp 4067 4127
imp 4128 95
imp 4129 95
all 4130
imp 4131 95
imp 4061 4132
imp 4061 95
imp 4134 953
imp 4135 95
imp 4133 4136
imp 4137 95
imp 4066 953
imp 1336 4086
all 4140
all 4141
imp 4142 1505
imp 4143 95
imp 4144 95
imp 268 4145
imp 4146 95
imp 4147 95
all 4148
imp 4149 95
imp 4150 95
all 4151
imp 4152 95
imp 4153 3131
imp 4154 95
imp 4155 95
all 4156
imp 4157 95
imp 3141 4118
imp 4111 4159
imp 4160 95
imp 4158 4161
imp 4162 95
imp 4163 95
imp 3205 4164
imp 4165 95
imp 4166 95
imp 4139 4167
imp 4168 95
imp 4169 95
all 4170
imp 4171 95
imp 4061 4172
imp 4134 951
imp 4174 95
imp 4173 4175
imp 4176 95
imp 4066 951
imp 2789 951
imp 958 4086
all 4180
all 4181
imp 4182 993
imp 4183 95
imp 4184 95
imp 268 4185
imp 4186 95
imp 4187 95
all 4188
imp 4189 95
imp 4190 95
all 4191
imp 4192 95
imp 4193 2792
imp 4194 95
imp 4195 95
all 4196
imp 4197 95
imp 2798 4118
imp 4111 4199
imp 4200 95
imp 4198 4201
imp 4202 95
imp 4203 95
imp 4179 4204
imp 4205 95
imp 4206 95
imp 4178 4207
imp 4208 95
imp 4209 95
all 4210
imp 4211 95
imp 4061 4212
imp 4134 212
imp 4214 95
imp 4213 4215
imp 4216 95
imp 4217 2874
imp 4177 4218
imp 4138 4219
imp 4050 4220
imp 4028 4221
all 4222
all 4223
= 3409 3082
imp 4225 95
all 4226
imp 4227 95
imp 3076 2789
= 325 816
imp 4230 95
all 4231
imp 4232 95
= 10 1389
imp 4234 95
all 4235
imp 4236 95
* 816 783
+ 4238 0
= 4239 3082
imp 4240 95
imp 4237 4241
imp 4242 95
imp 4243 95
all 4244
imp 4245 95
imp 4233 4246
imp 4247 95
imp 4229 4248
imp 4249 95
= 3082 1
imp 4251 1060
= 70 3369
imp 4253 95
imp 1462 4254
imp 4255 95
imp 4256 95
all 4257
imp 4258 95
imp 4251 95
imp 4260 1427
imp 1388 4261
imp 4262 95
imp 4259 4263
imp 4264 95
imp 4265 95
imp 4252 4266
imp 4267 95
imp 4268 95
imp 2788 4269
imp 4270 95
imp 4271 95
all 4272
imp 4273 95
imp 1927 4274
imp 4275 2815
imp 4276 95
imp 3569 953
imp 1516 3586
imp 4279 95
imp 4280 95
all 4281
imp 4282 95
imp 3592 1427
imp 1388 4284
imp 4285 95
imp 4283 4286
imp 4287 95
imp 4288 95
imp 4278 4289
imp 4290 95
imp 4291 95
imp 1488 4292
imp 4293 95
imp 4294 95
all 4295
imp 4296 95
imp 1927 4297
imp 4298 2844
imp 4299 95
imp 3076 951
imp 1419 3131
imp 4302 95
imp 4303 95
all 4304
imp 4305 95
imp 3141 1427
imp 1388 4307
imp 4308 95
imp 4306 4309
imp 4310 95
imp 4311 95
imp 4301 4312
imp 4313 95
imp 4314 95
imp 1731 4315
imp 4316 95
imp 4317 95
all 4318
imp 4319 95
imp 1927 4320
imp 4321 1931
imp 4322 95
imp 4323 2874
imp 4300 4324
imp 4277 4325
imp 4250 4326
imp 4228 4327
all 4328
all 4329
all 4330
= 3491 3369
imp 4332 95
all 4333
imp 4334 95
imp 3569 1602
= 325 1389
imp 4337 95
all 4338
imp 4339 95
= 10 1604
imp 4341 95
all 4342
imp 4343 95
* 1389 288
+ 4345 0
= 4346 3369
imp 4347 95
imp 4344 4348
imp 4349 95
imp 4350 95
all 4351
imp 4352 95
imp 4340 4353
imp 4354 95
imp 4336 4355
imp 4356 95
= 3369 1
imp 4358 1060
= 70 3451
imp 4360 95
imp 1462 4361
imp 4362 95
imp 4363 95
all 4364
imp 4365 95
imp 4358 95
imp 4367 1427
imp 1388 4368
imp 4369 95
imp 4366 4370
imp 4371 95
imp 4372 95
imp 4359 4373
imp 4374 95
imp 4375 95
imp 2788 4376
imp 4377 95
imp 4378 95
all 4379
imp 4380 95
imp 1927 4381
imp 4382 2815
imp 4383 95
imp 3774 953
imp 1516 3812
imp 4386 95
imp 4387 95
all 4388
imp 4389 95
imp 3818 1427
imp 1388 4391
imp 4392 95
imp 4390 4393
imp 4394 95
imp 4395 95
imp 4385 4396
imp 4397 95
imp 4398 95
imp 1488 4399
imp 4400 95
imp 4401 95
all 4402
imp 4403 95
imp 1927 4404
imp 4405 2844
imp 4406 95
imp 4407 2875
imp 4384 4408
imp 4357 4409
imp 4335 4410
all 4411
all 4412
all 4413
all 4414
= 1647 3451
imp 4416 95
all 4417
imp 4418 95
= 2776 3451
imp 4420 95
imp 2775 4421
imp 4422 95
imp 4423 95
all 4424
imp 4425 95
imp 2771 4426
imp 4427 95
imp 2767 4428
imp 4429 95
= 3451 1
imp 4431 1060
= 70 4070
imp 4433 95
imp 1462 4434
imp 4435 95
imp 4436 95
all 4437
imp 4438 95
imp 4431 95
imp 4440 1427
imp 1388 4441
imp 4442 95
imp 4439 4443
imp 4444 95
imp 4445 95
imp 4432 4446
imp 4447 95
imp 4448 95
imp 2788 4449
imp 4450 95
imp 4451 95
all 4452
imp 4453 95
imp 1927 4454
imp 4455 2815
imp 4456 95
imp 4457 2876
imp 4430 4458
imp 4419 4459
all 4460
all 4461
all 4462
all 4463
all 4464
spec 2885 783 3270
spec 4465 148 4466
spec 4415 133 4467
spec 4331 605 4468
spec 4224 20 4469
spec 4024 0 4470
spec 3873 8 4471
imp 3779 2454
all 4473
all 4474
+ 1435 0
= 4476 3785
imp 4477 95
all 4478
imp 4479 95
+ 3790 612
= 20 4481
imp 4482 95
all 4483
imp 4484 95
imp 4485 95
imp 4480 4486
imp 4487 95
imp 4488 95
imp 4475 4489
imp 4490 95
imp 4491 95
imp 268 4492
imp 4493 95
imp 4494 95
all 4495
imp 4496 95
imp 4497 95
all 4498
imp 4499 95
imp 3367 2818
imp 3569 2818
= 190 2438
imp 4503 95
all 4504
imp 4505 95
imp 4506 3385
all 4507
all 4508
s 1389
* 4510 8
s 4511
= 758 4512
imp 4513 95
all 4514
imp 4515 95
* 0 4512
+ 4517 133
= 20 4518
imp 4519 95
all 4520
imp 4521 95
imp 4522 95
imp 4516 4523
imp 4524 95
imp 4525 95
imp 4509 4526
imp 4527 95
imp 4528 95
imp 268 4529
imp 4530 95
imp 4531 95
all 4532
imp 4533 95
imp 4534 95
all 4535
imp 4536 95
imp 4537 3586
imp 4538 95
imp 4539 95
all 4540
imp 4541 95
imp 4542 3595
imp 4543 95
imp 4544 95
imp 4502 4545
imp 4546 95
imp 4547 95
imp 4501 4548
imp 4549 95
imp 4550 95
all 4551
imp 4552 95
imp 3361 4553
imp 3362 2429
imp 4555 95
imp 4554 4556
imp 4557 95
imp 3449 2789
imp 3774 2789
= 190 3082
imp 4561 95
all 4562
imp 4563 95
imp 4564 3467
all 4565
all 4566
s 1604
* 4568 8
s 4569
= 758 4570
imp 4571 95
all 4572
imp 4573 95
* 0 4570
+ 4575 133
= 20 4576
imp 4577 95
all 4578
imp 4579 95
imp 4580 95
imp 4574 4581
imp 4582 95
imp 4583 95
imp 4567 4584
imp 4585 95
imp 4586 95
imp 268 4587
imp 4588 95
imp 4589 95
all 4590
imp 4591 95
imp 4592 95
all 4593
imp 4594 95
imp 4595 3812
imp 4596 95
imp 4597 95
all 4598
imp 4599 95
imp 3818 3496
imp 3490 4601
imp 4602 95
imp 4600 4603
imp 4604 95
imp 4605 95
imp 4560 4606
imp 4607 95
imp 4608 95
imp 4559 4609
imp 4610 95
imp 4611 95
all 4612
imp 4613 95
imp 3444 4614
imp 3512 2818
imp 4616 95
imp 4615 4617
imp 4618 95
imp 3129 3437
imp 4619 4620
imp 3901 953
imp 4153 3918
imp 4623 95
imp 4624 95
all 4625
imp 4626 95
imp 3924 4118
imp 4111 4628
imp 4629 95
imp 4627 4630
imp 4631 95
imp 4632 95
imp 4622 4633
imp 4634 95
imp 4635 95
imp 4139 4636
imp 4637 95
imp 4638 95
all 4639
imp 4640 95
imp 4061 4641
imp 4642 4175
imp 4643 95
imp 776 3385
all 4645
all 4646
imp 4647 870
imp 4648 95
imp 4649 95
imp 268 4650
imp 4651 95
imp 4652 95
all 4653
imp 4654 95
imp 4655 95
all 4656
imp 4657 95
imp 4658 4054
imp 4644 4659
all 4660
imp 4068 953
imp 1773 4102
imp 4663 95
imp 4664 95
all 4665
imp 4666 95
imp 4112 1022
imp 1015 4668
imp 4669 95
imp 4667 4670
imp 4671 95
imp 4672 95
imp 4662 4673
imp 4674 95
imp 4675 95
imp 1761 4676
imp 4677 95
imp 4678 95
all 4679
imp 4680 95
imp 1760 4681
imp 4682 1796
imp 4683 95
= 65 2438
imp 4685 95
all 4686
imp 4687 95
imp 881 4688
imp 4684 4689
all 4690
all 4691
spec 2891 783 3270
spec 4692 612 4693
spec 4661 288 4694
spec 4621 148 4695
mp 4558 4696 3270
mp 4500 4697 3270
mp 3757 4472 4698
mp 3753 4699 3270
mp 3733 4700 3270
mp 3313 4701 3270
mp 3694 4702 3270
mp 3653 3270 3270
intro 4704
intro 4705
mp 3655 4703 4706
intro 4707
dne 4708
= 133 0
imp 4710 728
spec 131 20 3270
spec 4711 0 4712
mp 1961 4713 3270
mp 142 4709 4714
intro 4715
+ 3783 0
= 4717 3104
imp 4718 95
all 4719
imp 4720 95
+ 3109 783
= 20 4722
imp 4723 95
all 4724
imp 4725 95
imp 4726 95
imp 4721 4727
imp 4728 95
imp 4729 95
imp 3101 4730
imp 4731 95
imp 4732 95
imp 268 4733
imp 4734 95
imp 4735 95
all 4736
imp 4737 95
imp 4738 95
all 4739
imp 4740 95
imp 4005 2703
imp 4741 4742
= 655 4512
imp 4744 95
all 4745
imp 4746 95
+ 4517 148
= 20 4748
imp 4749 95
all 4750
imp 4751 95
imp 4752 95
imp 4747 4753
imp 4754 95
imp 4755 95
imp 4509 4756
imp 4757 95
imp 4758 95
imp 268 4759
imp 4760 95
imp 4761 95
all 4762
imp 4763 95
imp 4764 95
all 4765
imp 4766 95
imp 4193 1006
imp 4768 95
imp 4769 95
all 4770
imp 4771 95
imp 1016 4118
imp 4111 4773
imp 4774 95
imp 4772 4775
imp 4776 95
imp 4777 95
imp 954 4778
imp 4779 95
imp 4780 95
imp 4178 4781
imp 4782 95
imp 4783 95
all 4784
imp 4785 95
imp 4061 4786
imp 4787 4215
imp 4788 95
imp 4789 2422
imp 4767 4790
all 4791
imp 3470 1254
imp 4793 95
imp 4794 95
imp 268 4795
imp 4796 95
imp 4797 95
all 4798
imp 4799 95
imp 4800 95
all 4801
imp 4802 95
= 0 1604
imp 1047 4804
imp 4688 4805
all 4806
imp 4807 95
imp 4111 4808
imp 4809 95
+ 2438 0
= 4811 57
imp 4812 95
all 4813
imp 4814 95
imp 4815 951
v n17
* 8 4817
s 4818
+ 4819 0
= 4820 294
imp 4821 95
all 4822
imp 4823 95
+ 299 4818
= 148 4825
imp 4826 95
all 4827
imp 4828 95
imp 4829 95
imp 4824 4830
imp 4831 95
imp 287 4832
imp 958 4833
all 4834
all 4835
imp 4836 993
imp 4837 95
imp 4838 95
imp 268 4839
imp 4840 95
imp 4841 95
all 4842
imp 4843 95
imp 4844 95
all 4845
imp 4846 95
imp 4847 1006
imp 4848 95
imp 4849 95
all 4850
imp 4851 95
= 253 2438
imp 4853 95
all 4854
imp 4855 95
* 2438 0
= 4857 8
imp 4858 95
all 4859
imp 4860 95
imp 4861 95
imp 1016 4862
imp 4856 4863
imp 4864 95
imp 4852 4865
imp 4866 95
imp 4867 95
imp 954 4868
imp 4869 95
imp 4870 95
imp 4816 4871
imp 4872 95
imp 4873 95
all 4874
imp 4875 95
imp 4810 4876
imp 4810 95
imp 4878 212
imp 4879 95
imp 4877 4880
imp 4881 95
imp 4882 1048
imp 4803 4883
all 4884
all 4885
imp 3444 4886
spec 1939 612 3270
spec 4887 288 4888
mp 3361 4889 3270
spec 4792 148 4890
spec 4743 0 4891
mp 4500 4892 3270
mp 3650 4893 3270
refl 0
law 4895
subst 1138 0 288 4894 4896
imp 3449 1602
imp 3779 3467
all 4899
all 4900
imp 4901 3799
imp 4902 95
imp 4903 95
imp 268 4904
imp 4905 95
imp 4906 95
all 4907
imp 4908 95
imp 4909 95
all 4910
imp 4911 95
imp 4912 3812
imp 4913 95
imp 4914 95
all 4915
imp 4916 95
imp 4917 4603
imp 4918 95
imp 4919 95
imp 3775 4920
imp 4921 95
imp 4922 95
imp 4898 4923
imp 4924 95
imp 4925 95
all 4926
imp 4927 95
imp 3444 4928
imp 3512 1060
imp 4930 95
imp 4929 4931
imp 4932 95
imp 3774 951
imp 3481 3812
imp 4935 95
imp 4936 95
all 4937
imp 4938 95
imp 4939 4603
imp 4940 95
imp 4941 95
imp 4934 4942
imp 4943 95
imp 4944 95
imp 3450 4945
imp 4946 95
imp 4947 95
all 4948
imp 4949 95
imp 3444 4950
imp 4951 3514
imp 4952 95
imp 4953 4710
imp 4933 4954
imp 3901 951
imp 4193 3918
imp 4957 95
imp 4958 95
all 4959
imp 4960 95
imp 4961 4630
imp 4962 95
imp 4963 95
imp 4956 4964
imp 4965 95
imp 4966 95
imp 4178 4967
imp 4968 95
imp 4969 95
all 4970
imp 4971 95
imp 4061 4972
imp 4973 4215
imp 4974 95
imp 4975 125
imp 4644 4976
all 4977
imp 4068 951
imp 1004 4102
imp 4980 95
imp 4981 95
all 4982
imp 4983 95
imp 4984 4670
imp 4985 95
imp 4986 95
imp 4979 4987
imp 4988 95
imp 4989 95
imp 952 4990
imp 4991 95
imp 4992 95
all 4993
imp 4994 95
imp 1760 4995
imp 4996 1817
imp 4997 95
imp 4998 125
imp 4684 4999
all 5000
all 5001
spec 1824 783 3270
spec 5002 612 5003
spec 4978 20 5004
spec 4955 288 5005
mp 3611 5006 3270
mp 4558 5007 3270
subst 4710 288 0 4897 5008
mp 1961 4716 5009
intro 5010
imp 2902 953
imp 1336 866
all 5013
all 5014
imp 5015 1505
imp 5016 95
imp 5017 95
imp 268 5018
imp 5019 95
imp 5020 95
all 5021
imp 5022 95
imp 5023 95
all 5024
imp 5025 95
imp 5026 2821
imp 5027 95
imp 5028 95
all 5029
imp 5030 95
imp 2827 2893
imp 1045 5032
imp 5033 95
imp 5031 5034
imp 5035 95
imp 5036 95
imp 2819 5037
imp 5038 95
imp 5039 95
imp 5012 5040
imp 5041 95
imp 5042 95
all 5043
imp 5044 95
imp 1144 5045
imp 1145 951
imp 5047 95
imp 5046 5048
imp 5049 95
subst 5050 605 612 3270 3270
mp 3650 5011 5051
intro 5052
imp 2902 1602
imp 3779 866
all 5055
all 5056
imp 5057 3799
imp 5058 95
imp 5059 95
imp 268 5060
imp 5061 95
imp 5062 95
all 5063
imp 5064 95
imp 5065 95
all 5066
imp 5067 95
imp 5068 3812
imp 5069 95
imp 5070 95
all 5071
imp 5072 95
imp 3818 2893
imp 1045 5074
imp 5075 95
imp 5073 5076
imp 5077 95
imp 5078 95
imp 3775 5079
imp 5080 95
imp 5081 95
imp 5054 5082
imp 5083 95
imp 5084 95
all 5085
imp 5086 95
imp 1144 5087
imp 1145 1060
imp 5089 95
imp 5088 5090
imp 5091 95
subst 5092 605 612 3270 3270
mp 3611 5053 5093
mp 951 3270 5094
intro 5095
mp 3362 3567 5096
intro 5097
dne 5098
intro 5099
mp 3345 3270 5100
= 5 133
imp 5102 95
all 5103
imp 5104 95
+ 1 8
= 5106 20
imp 5105 5107
= 134 1
imp 5109 95
all 5110
imp 5111 95
imp 5112 951
imp 5113 95
imp 5108 5114
imp 5115 95
= 5 148
imp 5117 95
all 5118
imp 5119 95
imp 5120 5102
= 149 1
imp 5122 95
all 5123
imp 5124 95
imp 5125 212
imp 5126 95
imp 5121 5127
imp 5128 95
imp 5129 1754
spec 3068 20 3270
spec 5130 8 5131
= 45 133
imp 457 5133
imp 728 953
imp 5135 95
imp 5134 5136
imp 5137 95
subst 5138 0 1 3270 4703
mp 5116 5132 5139
intro 5140
imp 3569 951
imp 3626 3586
imp 5143 95
imp 5144 95
all 5145
imp 5146 95
imp 5147 3595
imp 5148 95
imp 5149 95
imp 5142 5150
imp 5151 95
imp 5152 95
imp 3612 5153
imp 5154 95
imp 5155 95
all 5156
imp 5157 95
imp 3361 5158
imp 5159 3648
imp 5160 95
imp 5161 95
all 5162
imp 1091 3812
imp 5164 95
imp 5165 95
all 5166
imp 5167 95
imp 3818 1108
imp 1102 5169
imp 5170 95
imp 5168 5171
imp 5172 95
imp 5173 95
imp 4934 5174
imp 5175 95
imp 5176 95
imp 1059 5177
imp 5178 95
imp 5179 95
all 5180
imp 5181 95
imp 1054 5182
imp 5183 1126
imp 5184 95
imp 5185 95
all 5186
imp 5187 95
spec 1132 612 3270
spec 5188 605 5189
* 612 8
= 5191 0
spec 55 0 3270
= 5191 70
imp 4975 212
imp 1091 4102
imp 5196 95
imp 5197 95
all 5198
imp 5199 95
imp 4112 1108
imp 1102 5201
imp 5202 95
imp 5200 5203
imp 5204 95
imp 5205 95
imp 4979 5206
imp 5207 95
imp 5208 95
imp 1059 5209
imp 5210 95
imp 5211 95
all 5212
imp 5213 95
imp 1054 5214
imp 5215 1126
imp 5216 95
imp 5217 212
all 5218
imp 1145 5219
spec 1149 816 3270
spec 5220 783 5221
mp 3512 5222 3270
spec 5195 605 5223
mp 4619 5224 3270
refl 1647
law 5226
subst 5194 605 1 5225 5227
subst 5192 54 1 5193 5228
+ 3102 0
= 5230 4512
imp 5231 95
all 5232
imp 5233 95
+ 4517 816
= 20 5235
imp 5236 95
all 5237
imp 5238 95
imp 5239 95
imp 5234 5240
imp 5241 95
imp 5242 95
imp 4509 5243
imp 5244 95
imp 5245 95
imp 268 5246
imp 5247 95
imp 5248 95
all 5249
imp 5250 95
imp 5251 95
all 5252
imp 5253 95
imp 3481 2792
imp 5255 95
imp 5256 95
all 5257
imp 5258 95
imp 5259 3967
imp 5260 95
imp 5261 95
imp 4179 5262
imp 5263 95
imp 5264 95
imp 3450 5265
imp 5266 95
imp 5267 95
all 5268
imp 5269 95
imp 3444 5270
imp 5271 3514
imp 5272 95
= 0 5191
imp 5273 5274
imp 5254 5275
= 655 4570
imp 5277 95
all 5278
imp 5279 95
+ 4575 148
= 20 5281
imp 5282 95
all 5283
imp 5284 95
imp 5285 95
imp 5280 5286
imp 5287 95
imp 5288 95
imp 4567 5289
imp 5290 95
imp 5291 95
imp 268 5292
imp 5293 95
imp 5294 95
all 5295
imp 5296 95
imp 5297 95
all 5298
imp 5299 95
* 783 20
= 0 5301
imp 4789 5302
imp 5300 5303
all 5304
imp 4182 1254
imp 5306 95
imp 5307 95
imp 268 5308
imp 5309 95
imp 5310 95
all 5311
imp 5312 95
imp 5313 95
all 5314
imp 5315 95
imp 4882 3015
imp 5316 5317
all 5318
all 5319
imp 4836 1254
imp 5321 95
imp 5322 95
imp 268 5323
imp 5324 95
imp 5325 95
all 5326
imp 5327 95
imp 5328 95
all 5329
imp 5330 95
= 65 3082
imp 5332 95
all 5333
imp 5334 95
= 0 2438
imp 1047 5336
imp 5335 5337
all 5338
imp 5339 95
imp 4856 5340
imp 5341 95
+ 3082 0
= 5343 57
imp 5344 95
all 5345
imp 5346 95
imp 5347 951
v n18
* 8 5349
s 5350
+ 5351 0
= 5352 294
imp 5353 95
all 5354
imp 5355 95
+ 299 5350
= 148 5357
imp 5358 95
all 5359
imp 5360 95
imp 5361 95
imp 5356 5362
imp 5363 95
imp 287 5364
imp 958 5365
all 5366
all 5367
imp 5368 993
imp 5369 95
imp 5370 95
imp 268 5371
imp 5372 95
imp 5373 95
all 5374
imp 5375 95
imp 5376 95
all 5377
imp 5378 95
imp 5379 1006
imp 5380 95
imp 5381 95
all 5382
imp 5383 95
= 253 3082
imp 5385 95
all 5386
imp 5387 95
* 3082 0
= 5389 8
imp 5390 95
all 5391
imp 5392 95
imp 5393 95
imp 1016 5394
imp 5388 5395
imp 5396 95
imp 5384 5397
imp 5398 95
imp 5399 95
imp 954 5400
imp 5401 95
imp 5402 95
imp 5348 5403
imp 5404 95
imp 5405 95
all 5406
imp 5407 95
imp 5342 5408
imp 5342 95
imp 5410 212
imp 5411 95
imp 5409 5412
imp 5413 95
imp 5414 3015
imp 5331 5415
all 5416
all 5417
all 5418
imp 4953 5419
imp 1091 3918
imp 5421 95
imp 5422 95
all 5423
imp 5424 95
imp 3924 1108
imp 1102 5426
imp 5427 95
imp 5425 5428
imp 5429 95
imp 5430 95
imp 4956 5431
imp 5432 95
imp 5433 95
imp 1059 5434
imp 5435 95
imp 5436 95
all 5437
imp 5438 95
imp 1054 5439
imp 5440 1126
imp 5441 95
imp 5368 1254
imp 5443 95
imp 5444 95
imp 268 5445
imp 5446 95
imp 5447 95
all 5448
imp 5449 95
imp 5450 95
all 5451
imp 5452 95
imp 5453 3016
all 5454
all 5455
all 5456
imp 5442 5457
all 5458
spec 3023 783 3270
spec 5459 612 5460
spec 5420 0 5461
mp 5161 5462 3270
spec 5320 605 5463
spec 5305 288 5464
spec 5276 8 5465
mp 4741 5466 3270
mp 3859 5467 3270
subst 1961 1647 1 5229 5468
mp 951 3270 5469
intro 5470
* 605 1
spec 52 605 3270
= 5191 2476
= 612 783
imp 4953 213
all 5476
imp 5442 213
all 5478
= 816 0
imp 5479 5480
imp 4061 5481
spec 3052 783 3270
spec 5482 612 5483
mp 3444 5484 3270
imp 3959 3812
imp 5486 95
imp 5487 95
all 5488
imp 5489 95
imp 5490 4603
imp 5491 95
imp 5492 95
imp 4385 5493
imp 5494 95
imp 5495 95
imp 3944 5496
imp 5497 95
imp 5498 95
all 5499
imp 5500 95
imp 3444 5501
imp 5502 3981
imp 5503 95
imp 3901 1060
imp 4100 3918
imp 5506 95
imp 5507 95
all 5508
imp 5509 95
imp 5510 4630
imp 5511 95
imp 5512 95
imp 5505 5513
imp 5514 95
imp 5515 95
imp 4067 5516
imp 5517 95
imp 5518 95
all 5519
imp 5520 95
imp 4061 5521
imp 5522 4136
imp 5523 95
imp 4975 1961
imp 5524 5525
imp 4815 953
imp 1336 4833
all 5528
all 5529
imp 5530 1505
imp 5531 95
imp 5532 95
imp 268 5533
imp 5534 95
imp 5535 95
all 5536
imp 5537 95
imp 5538 95
all 5539
imp 5540 95
imp 5541 4102
imp 5542 95
imp 5543 95
all 5544
imp 5545 95
imp 4112 4862
imp 4856 5547
imp 5548 95
imp 5546 5549
imp 5550 95
imp 5551 95
imp 4662 5552
imp 5553 95
imp 5554 95
imp 5527 5555
imp 5556 95
imp 5557 95
all 5558
imp 5559 95
imp 4810 5560
imp 4878 951
imp 5562 95
imp 5561 5563
imp 5564 95
imp 4847 4102
imp 5566 95
imp 5567 95
all 5568
imp 5569 95
imp 5570 5549
imp 5571 95
imp 5572 95
imp 4979 5573
imp 5574 95
imp 5575 95
imp 4816 5576
imp 5577 95
imp 5578 95
all 5579
imp 5580 95
imp 4810 5581
imp 5582 4880
imp 5583 95
imp 5584 125
imp 5565 5585
all 5586
imp 4251 953
imp 1773 4254
imp 5589 95
imp 5590 95
all 5591
imp 5592 95
imp 4260 1022
imp 1015 5594
imp 5595 95
imp 5593 5596
imp 5597 95
imp 5598 95
imp 5588 5599
imp 5600 95
imp 5601 95
imp 1761 5602
imp 5603 95
imp 5604 95
all 5605
imp 5606 95
imp 1760 5607
imp 5608 1796
imp 5609 95
imp 4251 951
imp 1004 4254
imp 5612 95
imp 5613 95
all 5614
imp 5615 95
imp 5616 5596
imp 5617 95
imp 5618 95
imp 5611 5619
imp 5620 95
imp 5621 95
imp 952 5622
imp 5623 95
imp 5624 95
all 5625
imp 5626 95
imp 1760 5627
imp 5628 1817
imp 5629 95
imp 5630 125
imp 5610 5631
all 5632
all 5633
spec 1824 816 3270
spec 5634 783 5635
spec 5587 8 5636
spec 5526 0 5637
mp 5504 5638 3270
mp 4953 5639 3270
subst 213 8 0 5640 3270
intro 5641
gen 5642
mp 5477 5485 5643
refl 783
law 5645
subst 3438 783 612 5644 5646
mp 5475 3270 5647
intro 5648
dne 5649
subst 5474 0 1 5650 5227
subst 5192 5472 1 5473 5651
subst 1961 1647 1 5652 5468
mp 951 3270 5653
intro 5654
mp 3512 5471 5655
intro 5656
dne 5657
mp 951 3270 5658
intro 5659
gen 5660
mp 5163 5190 5661
intro 5662
dne 5663
mp 212 5141 5664
intro 5665
mp 3347 5101 5666
intro 5667
mp 3350 3270 5668
intro 5669
gen 5670
mp 3315 3343 5671
intro 5672
dne 5673
intro 5674
intro 5675
intro 5676
intro 5677
intro 5678
gen 5679
gen 5680
gen 5681
gen 5682
gen 5683
gen 5684
gen 5685
gen 5686
mp 3269 3274 5687
intro 5688
mp 3058 3270 3270
intro 5690
intro 5691
mp 3065 3270 5692
intro 5693
dne 5694
spec 118 8 3270
mp 3057 5695 5696
= 0 5106
spec 6 0 3270
refl 5
law 5700
subst 5698 5 0 5699 5701
subst 125 5 8 5697 5702
intro 5703
gen 5704
gen 5705
mp 3069 5689 5706
intro 5707
imp 377 1138
imp 1138 377
imp 5710 95
imp 5709 5711
spec 3031 0 3270
spec 3030 8 5713
imp 1091 1681
imp 5715 95
imp 5716 95
all 5717
imp 5718 95
imp 1646 1108
imp 1102 5720
imp 5721 95
imp 5719 5722
imp 5723 95
imp 5724 95
imp 1665 5725
imp 5726 95
imp 5727 95
imp 1059 5728
imp 5729 95
imp 5730 95
all 5731
imp 5732 95
imp 1054 5733
imp 5734 1126
imp 5735 95
imp 5736 338
all 5737
imp 5738 1144
spec 3036 8 3270
spec 5739 0 5740
= 1 0
imp 5742 95
imp 5743 338
imp 118 5744
spec 231 1 3270
spec 5745 0 5746
spec 118 0 3270
mp 118 5747 5748
imp 1819 213
spec 5750 0 3270
mp 1128 5751 3270
refl 1
law 5753
subst 212 1 0 3270 5754
mp 212 5752 5755
intro 5756
mp 5743 5749 5757
intro 5758
gen 5759
mp 3034 5741 5760
mp 1144 5714 5761
mp 1054 5762 3270
mp 5709 3270 3270
intro 5764
intro 5765
mp 5712 5763 5766
intro 5767
dne 5768
imp 5736 213
all 5770
imp 5771 509
spec 3048 8 3270
spec 5772 0 5773
mp 3046 5774 3270
mp 377 5769 5775
subst 1138 0 8 5776 4896
intro 5777
intro 5778
gen 5779
gen 5780
mp 3053 5708 5781
intro 5782
imp 5738 509
spec 3043 8 3270
spec 5784 0 5785
mp 3034 5786 5760
intro 5787
gen 5788
gen 5789
mp 3049 5783 5790
intro 5791
imp 5736 95
all 5793
imp 5794 95
spec 1132 8 3270
spec 5795 0 5796
imp 338 5743
spec 210 1 3270
spec 5798 0 5799
imp 1819 338
spec 5801 0 3270
mp 1128 5802 3270
mp 338 5800 5803
imp 1819 212
= 76 133
imp 5806 95
all 5807
imp 5808 95
imp 5809 95
imp 590 95
imp 1091 2635
imp 5812 95
imp 5813 95
all 5814
imp 5815 95
imp 2430 1108
imp 1102 5817
imp 5818 95
imp 5816 5819
imp 5820 95
imp 5821 95
imp 2847 5822
imp 5823 95
imp 5824 95
imp 1059 5825
imp 5826 95
imp 5827 95
all 5828
imp 5829 95
imp 1054 5830
imp 5831 1126
imp 5832 95
imp 5833 212
all 5834
imp 5811 5835
spec 3040 20 3270
spec 5836 8 5837
mp 5810 5838 3270
spec 5805 0 5839
mp 1128 5840 3270
subst 1138 0 1 5841 4896
mp 5742 5804 5842
mp 95 3270 5843
intro 5844
gen 5845
mp 1130 5797 5846
intro 5847
dne 5848
intro 5849
dne 5850
intro 5851
gen 5852
gen 5853
mp 3044 5792 5854
intro 5855
mp 1125 3270 3270
intro 5857
intro 5858
mp 1127 3270 5859
intro 5860
dne 5861
mp 1124 5862 3270
mp 212 3270 5863
intro 5864
imp 1814 212
imp 1908 212
all 5867
imp 1108 5868
spec 2897 8 3270
spec 5869 20 5870
mp 5810 5871 3270
spec 5866 0 5872
mp 1123 3270 3270
intro 5874
intro 5875
mp 1127 3270 5876
intro 5877
dne 5878
mp 1054 5879 3270
mp 1122 5873 5880
mp 212 3270 5881
intro 5882
mp 1124 5865 5883
intro 5884
dne 5885
intro 5886
gen 5887
intro 5888
gen 5889
gen 5890
mp 3041 5856 5891
intro 5892
imp 1145 5835
spec 1149 20 3270
spec 5894 8 5895
mp 1124 5896 3270
spec 5805 0 5897
mp 1128 5898 3270
subst 1138 0 1 5899 4896
mp 5742 5804 5900
mp 95 3270 5901
intro 5902
gen 5903
mp 1130 5797 5904
intro 5905
dne 5906
intro 5907
dne 5908
intro 5909
gen 5910
gen 5911
mp 3037 5893 5912
intro 5913
= 8 57
imp 5915 95
mp 1141 3270 3270
intro 5917
intro 5918
mp 1143 3270 5919
intro 5920
dne 5921
spec 1140 8 5922
mp 1154 5923 3270
= 57 8
= 57 0
imp 5926 95
imp 1137 5927
spec 210 57 3270
spec 5928 8 5929
mp 1045 3270 3270
intro 5931
intro 5932
mp 1053 3270 5933
intro 5934
dne 5935
mp 1045 5930 5936
refl 8
law 5938
subst 1048 8 57 3270 5939
mp 5925 5937 5940
intro 5941
mp 5916 5924 5942
intro 5943
mp 3025 3270 5944
spec 98 8 3270
subst 1107 8 0 3270 5946
intro 5947
mp 2356 5945 5948
intro 5949
intro 5950
intro 5951
gen 5952
gen 5953
mp 3032 5914 5954
intro 5955
= 190 1435
imp 5957 95
all 5958
imp 5959 95
imp 5960 1405
all 5961
all 5962
s 656
* 5964 8
s 5965
= 655 5966
imp 5967 95
all 5968
imp 5969 95
* 0 5966
+ 5971 148
= 20 5972
imp 5973 95
all 5974
imp 5975 95
imp 5976 95
imp 5970 5977
imp 5978 95
imp 5979 95
imp 5963 5980
imp 5981 95
imp 5982 95
imp 268 5983
imp 5984 95
imp 5985 95
all 5986
imp 5987 95
imp 5988 95
all 5989
imp 5990 95
= 0 273
imp 3014 5992
imp 5991 5993
all 5994
all 5995
imp 3019 5996
all 5997
imp 272 974
all 5999
all 6000
= 655 255
imp 6002 95
all 6003
imp 6004 95
+ 260 148
= 20 6006
imp 6007 95
all 6008
imp 6009 95
imp 6010 95
imp 6005 6011
imp 6012 95
imp 6013 95
imp 6001 6014
imp 6015 95
imp 6016 95
imp 268 6017
imp 6018 95
imp 6019 95
all 6020
imp 6021 95
imp 6022 95
all 6023
imp 6024 95
* 1 20
= 0 6026
imp 1933 6027
imp 6025 6028
all 6029
all 6030
ind 3019
* 1 133
= 0 6033
spec 55 20 3270
refl 6026
law 6036
subst 6034 6026 1 6035 6037
imp 1419 2909
imp 6039 95
imp 6040 95
all 6041
imp 6042 95
imp 2915 1427
imp 1388 6044
imp 6045 95
imp 6043 6046
imp 6047 95
imp 6048 95
imp 2907 6049
imp 6050 95
imp 6051 95
imp 1731 6052
imp 6053 95
imp 6054 95
all 6055
imp 6056 95
imp 1927 6057
imp 6058 1931
imp 6059 95
imp 1679 2909
imp 6061 95
imp 6062 95
all 6063
imp 6064 95
imp 2915 1691
imp 1645 6066
imp 6067 95
imp 6065 6068
imp 6069 95
imp 6070 95
imp 2907 6071
imp 6072 95
imp 6073 95
imp 1664 6074
imp 6075 95
imp 6076 95
all 6077
imp 6078 95
imp 2989 6079
imp 6080 3012
imp 6081 95
imp 6082 212
spec 2937 133 3270
spec 6083 0 6084
imp 1600 953
imp 951 953
imp 1336 1620
all 6088
all 6089
imp 6090 1505
imp 6091 95
imp 6092 95
imp 268 6093
imp 6094 95
imp 6095 95
all 6096
imp 6097 95
imp 6098 95
all 6099
imp 6100 95
= 70 20
imp 6102 95
imp 6101 6103
imp 6104 95
imp 6105 95
all 6106
imp 6107 95
imp 2610 1691
imp 1645 6109
imp 6110 95
imp 6108 6111
imp 6112 95
imp 6113 95
imp 6087 6114
imp 6115 95
imp 6116 95
imp 6086 6117
imp 6118 95
imp 6119 95
all 6120
imp 6121 95
imp 2989 6122
imp 3010 951
imp 6124 95
imp 6123 6125
imp 6126 95
imp 272 1405
all 6128
all 6129
imp 6130 1191
imp 6131 95
imp 6132 95
imp 268 6133
imp 6134 95
imp 6135 95
all 6136
imp 6137 95
imp 6138 95
all 6139
imp 6140 95
imp 6141 1046
spec 1204 148 3270
spec 6142 8 6143
mp 6025 6144 3270
subst 6127 8 57 6145 3270
mp 6060 6085 6146
subst 125 1 6026 6038 6147
intro 6148
intro 6149
gen 6150
gen 6151
mp 6031 6032 6152
* 0 605
= 20 6154
imp 6155 95
imp 6101 6156
imp 6157 95
imp 6158 95
all 6159
= 190 3783
imp 6161 95
all 6162
imp 6163 95
imp 6164 1620
all 6165
all 6166
s 882
* 6168 8
s 6169
= 758 6170
imp 6171 95
all 6172
imp 6173 95
* 0 6170
+ 6175 133
= 20 6176
imp 6177 95
all 6178
imp 6179 95
imp 6180 95
imp 6174 6181
imp 6182 95
imp 6183 95
imp 6167 6184
imp 6185 95
imp 6186 95
imp 268 6187
imp 6188 95
imp 6189 95
all 6190
imp 6191 95
imp 6192 95
all 6193
imp 6194 95
* 0 612
= 8 6196
imp 6197 95
imp 2468 6198
imp 6199 95
imp 6200 95
all 6201
imp 6202 95
imp 6195 6203
imp 886 2454
all 6205
all 6206
imp 6207 1218
imp 6208 95
imp 6209 95
imp 268 6210
imp 6211 95
imp 6212 95
all 6213
imp 6214 95
imp 6215 95
all 6216
imp 6217 95
* 0 783
= 8 6219
imp 6220 95
imp 3289 6221
imp 6222 95
imp 6223 95
all 6224
imp 6225 95
imp 6218 6226
all 6227
spec 1240 288 3270
spec 6228 20 6229
spec 6204 8 6230
mp 5991 6231 3270
= 8 520
imp 3289 1006
imp 6234 95
imp 6235 95
all 6236
imp 6237 95
imp 1016 3147
imp 3140 6239
imp 6240 95
imp 6238 6241
imp 6242 95
imp 6243 95
imp 954 6244
imp 6245 95
imp 6246 95
imp 3275 6247
imp 6248 95
imp 6249 95
all 6250
imp 6251 95
imp 2428 6252
imp 6253 3311
imp 6254 95
imp 6255 95
all 6256
spec 1132 0 3270
spec 1131 288 6258
* 654 288
= 20 6260
+ 0 288
+ 8 605
= 6263 0
* 148 288
+ 6265 288
* 656 605
= 0 6267
= 6267 0
+ 57 148
* 6270 288
+ 57 288
* 6272 605
= 6273 0
+ 288 6265
+ 0 605
= 1596 6276
spec 18 288 3270
spec 6277 6265 6278
* 57 288
+ 6280 6265
* 57 605
* 288 605
+ 6282 6283
+ 0 6283
= 6284 6285
spec 62 288 3270
refl 6281
law 6288
subst 6286 6280 288 6287 6289
* 6272 0
+ 61 1422
= 6291 6292
+ 57 8
* 6294 0
+ 61 65
= 6295 6296
all 6297
spec 86 57 3270
spec 6298 148 6299
spec 6293 288 6300
subst 6274 6281 6275 6290 6301
subst 6274 6275 6266 6279 6302
= 6267 6154
= 656 0
+ 148 57
= 1483 6262
spec 18 148 3270
spec 6307 57 6308
+ 288 57
= 0 6310
= 6310 0
+ 148 1
s 6313
+ 288 1
s 6315
= 6316 214
add0 148
law 6318
refl 6314
law 6320
subst 6317 6313 148 6319 6321
addS 148 1
law 6323
subst 6312 6314 654 6322 6324
refl 6306
law 6326
subst 6311 6306 654 6325 6327
subst 6305 6306 6270 6309 6328
refl 6260
law 6330
subst 6304 654 6270 6329 6331
subst 6269 6271 6266 6303 6332
subst 6268 6260 6266 6333 6331
= 6263 6276
= 655 1437
imp 6336 95
all 6337
imp 6338 95
+ 1442 148
= 20 6340
imp 6341 95
all 6342
imp 6343 95
imp 6344 95
imp 6339 6345
imp 6346 95
imp 6347 95
imp 2457 6348
imp 6349 95
imp 6350 95
imp 268 6351
imp 6352 95
imp 6353 95
all 6354
imp 6355 95
imp 6356 95
all 6357
imp 6358 95
imp 3779 3098
all 6360
all 6361
+ 656 0
= 6363 3785
imp 6364 95
all 6365
imp 6366 95
+ 3790 288
= 20 6368
imp 6369 95
all 6370
imp 6371 95
imp 6372 95
imp 6367 6373
imp 6374 95
imp 6375 95
imp 6362 6376
imp 6377 95
imp 6378 95
imp 268 6379
imp 6380 95
imp 6381 95
all 6382
imp 6383 95
imp 6384 95
all 6385
imp 6386 95
imp 3626 1093
imp 6388 95
imp 6389 95
all 6390
imp 6391 95
imp 1103 3414
imp 3408 6393
imp 6394 95
imp 6392 6395
imp 6396 95
imp 6397 95
imp 1061 6398
imp 6399 95
imp 6400 95
imp 3612 6401
imp 6402 95
imp 6403 95
all 6404
imp 6405 95
imp 3361 6406
imp 6407 3648
imp 6408 95
= 0 6283
imp 6409 6410
imp 6387 6411
imp 3081 3385
all 6413
all 6414
= 655 3104
imp 6416 95
all 6417
imp 6418 95
+ 3109 148
= 20 6420
imp 6421 95
all 6422
imp 6423 95
imp 6424 95
imp 6419 6425
imp 6426 95
imp 6427 95
imp 6415 6428
imp 6429 95
imp 6430 95
imp 268 6431
imp 6432 95
imp 6433 95
all 6434
imp 6435 95
imp 6436 95
all 6437
imp 6438 95
imp 3481 1006
imp 6440 95
imp 6441 95
all 6442
imp 6443 95
imp 1016 3496
imp 3490 6445
imp 6446 95
imp 6444 6447
imp 6448 95
imp 6449 95
imp 954 6450
imp 6451 95
imp 6452 95
imp 3450 6453
imp 6454 95
imp 6455 95
all 6456
imp 6457 95
imp 3444 6458
imp 6459 3514
imp 6460 95
* 605 612
= 0 6462
imp 6461 6463
imp 6439 6464
all 6465
spec 6466 8 3270
spec 6412 0 6467
mp 6359 6468 3270
mp 6255 6469 3270
refl 6262
law 6471
subst 6335 0 6265 6470 6472
subst 6264 6266 6260 6334 6473
imp 3074 2818
imp 3076 2818
imp 4506 3098
all 6477
all 6478
imp 6479 4526
imp 6480 95
imp 6481 95
imp 268 6482
imp 6483 95
imp 6484 95
all 6485
imp 6486 95
imp 6487 95
all 6488
imp 6489 95
imp 6490 3131
imp 6491 95
imp 6492 95
all 6493
imp 6494 95
imp 6495 3150
imp 6496 95
imp 6497 95
imp 6476 6498
imp 6499 95
imp 6500 95
imp 6475 6501
imp 6502 95
imp 6503 95
all 6504
imp 6505 95
imp 2428 6506
imp 3163 2429
imp 6508 95
imp 6507 6509
imp 6510 95
* 20 783
= 6512 1
imp 6513 1060
* 133 816
= 70 6515
imp 6516 95
imp 3709 6517
imp 6518 95
imp 6519 95
all 6520
imp 6521 95
imp 6513 95
imp 6523 3147
imp 3140 6524
imp 6525 95
imp 6522 6526
imp 6527 95
imp 6528 95
imp 6514 6529
imp 6530 95
imp 6531 95
imp 3695 6532
imp 6533 95
imp 6534 95
all 6535
imp 6536 95
imp 2428 6537
imp 6538 3731
imp 6539 95
= 6515 1
imp 6541 1602
* 148 1389
= 70 6543
imp 6544 95
imp 3810 6545
imp 6546 95
imp 6547 95
all 6548
imp 6549 95
imp 6541 95
imp 6551 3414
imp 3408 6552
imp 6553 95
imp 6550 6554
imp 6555 95
imp 6556 95
imp 6542 6557
imp 6558 95
imp 6559 95
imp 3773 6560
imp 6561 95
imp 6562 95
all 6563
imp 6564 95
imp 3361 6565
imp 6566 3835
imp 6567 95
imp 3399 1093
imp 6569 95
imp 6570 95
all 6571
imp 6572 95
imp 6573 6395
imp 6574 95
imp 6575 95
imp 1489 6576
imp 6577 95
imp 6578 95
imp 3368 6579
imp 6580 95
imp 6581 95
all 6582
imp 6583 95
imp 3361 6584
imp 6585 3431
imp 6586 95
= 133 11
imp 5161 6588
imp 6587 6589
imp 6568 6590
= 6543 1
imp 6592 2429
* 288 1604
= 70 6594
imp 6595 95
imp 3916 6596
imp 6597 95
imp 6598 95
all 6599
imp 6600 95
imp 6592 95
imp 6602 3496
imp 3490 6603
imp 6604 95
imp 6601 6605
imp 6606 95
imp 6607 95
imp 6593 6608
imp 6609 95
imp 6610 95
imp 3900 6611
imp 6612 95
imp 6613 95
all 6614
imp 6615 95
imp 3444 6616
imp 6617 3941
imp 6618 95
imp 3959 1681
imp 6620 95
imp 6621 95
all 6622
imp 6623 95
imp 1646 3496
imp 3490 6625
imp 6626 95
imp 6624 6627
imp 6628 95
imp 6629 95
imp 1762 6630
imp 6631 95
imp 6632 95
imp 3944 6633
imp 6634 95
imp 6635 95
all 6636
imp 6637 95
imp 3444 6638
imp 6639 3981
imp 6640 95
= 148 11
imp 4953 6642
imp 6641 6643
imp 6619 6644
all 6645
= 6594 1
imp 6647 1060
* 605 2438
= 70 6649
imp 6650 95
imp 4100 6651
imp 6652 95
imp 6653 95
all 6654
imp 6655 95
imp 6647 95
imp 6657 4118
imp 4111 6658
imp 6659 95
imp 6656 6660
imp 6661 95
imp 6662 95
imp 6648 6663
imp 6664 95
imp 6665 95
imp 4067 6666
imp 6667 95
imp 6668 95
all 6669
imp 6670 95
imp 4061 6671
imp 6672 4136
imp 6673 95
imp 4153 2635
imp 6675 95
imp 6676 95
all 6677
imp 6678 95
imp 2430 4118
imp 4111 6680
imp 6681 95
imp 6679 6682
imp 6683 95
imp 6684 95
imp 2633 6685
imp 6686 95
imp 6687 95
imp 4139 6688
imp 6689 95
imp 6690 95
all 6691
imp 6692 95
imp 4061 6693
imp 6694 4175
imp 6695 95
imp 4975 2686
imp 6696 6697
imp 6674 6698
all 6699
all 6700
imp 4815 1060
* 605 148
= 6703 1
imp 6704 1060
imp 1431 4833
all 6706
all 6707
imp 6708 1451
imp 6709 95
imp 6710 95
imp 268 6711
imp 6712 95
imp 6713 95
all 6714
imp 6715 95
imp 6716 95
all 6717
imp 6718 95
* 612 288
= 70 6720
imp 6721 95
imp 6719 6722
imp 6723 95
imp 6724 95
all 6725
imp 6726 95
imp 6704 95
imp 6728 4862
imp 4856 6729
imp 6730 95
imp 6727 6731
imp 6732 95
imp 6733 95
imp 6705 6734
imp 6735 95
imp 6736 95
imp 6702 6737
imp 6738 95
imp 6739 95
all 6740
imp 6741 95
imp 4810 6742
imp 4878 953
imp 6744 95
imp 6743 6745
imp 6746 95
imp 5541 2821
imp 6748 95
imp 6749 95
all 6750
imp 6751 95
imp 2827 4862
imp 4856 6753
imp 6754 95
imp 6752 6755
imp 6756 95
imp 6757 95
imp 2819 6758
imp 6759 95
imp 6760 95
imp 5527 6761
imp 6762 95
imp 6763 95
all 6764
imp 6765 95
imp 4810 6766
imp 6767 5563
imp 6768 95
imp 4847 1681
imp 6770 95
imp 6771 95
all 6772
imp 6773 95
imp 1646 4862
imp 4856 6775
imp 6776 95
imp 6774 6777
imp 6778 95
imp 6779 95
imp 1665 6780
imp 6781 95
imp 6782 95
imp 4816 6783
imp 6784 95
imp 6785 95
all 6786
imp 6787 95
imp 4810 6788
imp 6789 4880
imp 6790 95
imp 6791 2686
imp 6769 6792
imp 6747 6793
all 6794
all 6795
all 6796
imp 213 6797
imp 1016 6798
imp 5347 1060
imp 1431 5365
all 6801
all 6802
imp 6803 1451
imp 6804 95
imp 6805 95
imp 268 6806
imp 6807 95
imp 6808 95
all 6809
imp 6810 95
imp 6811 95
all 6812
imp 6813 95
imp 6814 2613
imp 6815 95
imp 6816 95
all 6817
imp 6818 95
imp 2581 5394
imp 5388 6820
imp 6821 95
imp 6819 6822
imp 6823 95
imp 6824 95
imp 2611 6825
imp 6826 95
imp 6827 95
imp 6800 6828
imp 6829 95
imp 6830 95
all 6831
imp 6832 95
imp 5342 6833
imp 5410 953
imp 6835 95
imp 6834 6836
imp 6837 95
imp 5347 953
imp 1336 5365
all 6840
all 6841
imp 6842 1505
imp 6843 95
imp 6844 95
imp 268 6845
imp 6846 95
imp 6847 95
all 6848
imp 6849 95
imp 6850 95
all 6851
imp 6852 95
imp 6853 2635
imp 6854 95
imp 6855 95
all 6856
imp 6857 95
imp 2430 5394
imp 5388 6859
imp 6860 95
imp 6858 6861
imp 6862 95
imp 6863 95
imp 2633 6864
imp 6865 95
imp 6866 95
imp 6839 6867
imp 6868 95
imp 6869 95
all 6870
imp 6871 95
imp 5342 6872
imp 5410 951
imp 6874 95
imp 6873 6875
imp 6876 95
imp 5379 1681
imp 6878 95
imp 6879 95
all 6880
imp 6881 95
imp 1646 5394
imp 5388 6883
imp 6884 95
imp 6882 6885
imp 6886 95
imp 6887 95
imp 1665 6888
imp 6889 95
imp 6890 95
imp 5348 6891
imp 6892 95
imp 6893 95
all 6894
imp 6895 95
imp 5342 6896
imp 6897 5412
imp 6898 95
imp 6899 2686
imp 6877 6900
imp 6838 6901
all 6902
all 6903
all 6904
imp 213 6905
imp 2610 6906
all 6907
spec 2735 605 3270
spec 6908 8 6909
spec 6799 612 6910
= 1 8
spec 5798 8 5799
imp 6362 3799
imp 6914 95
imp 6915 95
imp 268 6916
imp 6917 95
imp 6918 95
all 6919
imp 6920 95
imp 6921 95
all 6922
imp 6923 95
imp 6924 338
imp 4658 338
all 6926
spec 1839 612 3270
= 1 612
imp 6929 95
= 5 783
imp 6931 95
all 6932
imp 6933 95
spec 5745 612 5746
spec 118 612 3270
mp 6934 6935 6936
subst 212 1 612 3270 5754
mp 2789 3270 6938
intro 6939
mp 6930 6937 6940
mp 4033 6928 6941
spec 6927 148 6942
spec 6925 8 6943
mp 6359 6944 3270
mp 334 6913 6945
subst 1048 8 1 3270 5939
mp 6912 6946 6947
intro 6948
mp 2610 6911 6949
mp 2798 6950 3270
spec 6701 20 6951
spec 6646 0 6952
spec 6591 288 6953
imp 951 1602
imp 3810 6103
imp 6956 95
imp 6957 95
all 6958
imp 6959 95
imp 2610 3414
imp 3408 6961
imp 6962 95
imp 6960 6963
imp 6964 95
imp 6965 95
imp 6955 6966
imp 6967 95
imp 6968 95
imp 3773 6969
imp 6970 95
imp 6971 95
all 6972
imp 6973 95
imp 3361 6974
imp 6975 3835
imp 6976 95
subst 6977 133 851 3270 3270
mp 6540 6954 6978
mp 6255 6979 3270
mp 6511 6980 3270
subst 4710 6262 6260 6474 6981
mp 6261 3270 6982
intro 6983
gen 6984
mp 6257 6259 6985
intro 6986
dne 6987
intro 6988
mp 6155 3270 3270
intro 6990
intro 6991
mp 6157 3270 6992
intro 6993
dne 6994
mp 6155 6989 6995
intro 6996
mp 6101 3270 3270
intro 6998
intro 6999
mp 6157 3270 7000
intro 7001
dne 7002
mp 6101 6997 7003
intro 7004
mp 6158 7005 3270
mp 6233 3270 7006
intro 7007
gen 7008
mp 6160 6232 7009
intro 7010
dne 7011
mp 5992 3270 7012
intro 7013
* 189 1
* 392 1
= 7016 397
imp 1600 1602
imp 1566 1602
imp 3779 1620
all 7020
all 7021
imp 7022 3799
imp 7023 95
imp 7024 95
imp 268 7025
imp 7026 95
imp 7027 95
all 7028
imp 7029 95
imp 7030 95
all 7031
imp 7032 95
imp 7033 1569
imp 7034 95
imp 7035 95
all 7036
imp 7037 95
imp 1575 1691
imp 1645 7039
imp 7040 95
imp 7038 7041
imp 7042 95
imp 7043 95
imp 7019 7044
imp 7045 95
imp 7046 95
imp 7018 7047
imp 7048 95
imp 7049 95
all 7050
imp 7051 95
imp 2989 7052
imp 3010 1060
imp 7054 95
imp 7053 7055
imp 7056 95
imp 2669 1569
imp 7058 95
imp 7059 95
all 7060
imp 7061 95
imp 1575 2517
imp 2417 7063
imp 7064 95
imp 7062 7065
imp 7066 95
imp 7067 95
imp 1567 7068
imp 7069 95
imp 7070 95
imp 2655 7071
imp 7072 95
imp 7073 95
all 7074
imp 7075 95
imp 2709 7076
imp 7077 2723
imp 7078 95
imp 7079 212
spec 2761 148 3270
spec 7080 133 7081
imp 2435 2429
imp 951 2429
imp 3081 2454
all 7085
all 7086
imp 7087 3118
imp 7088 95
imp 7089 95
imp 268 7090
imp 7091 95
imp 7092 95
all 7093
imp 7094 95
imp 7095 95
all 7096
imp 7097 95
imp 7098 6103
imp 7099 95
imp 7100 95
all 7101
imp 7102 95
imp 2610 2517
imp 2417 7104
imp 7105 95
imp 7103 7106
imp 7107 95
imp 7108 95
imp 7084 7109
imp 7110 95
imp 7111 95
imp 7083 7112
imp 7113 95
imp 7114 95
all 7115
imp 7116 95
imp 2709 7117
imp 2711 1602
imp 7119 95
imp 7118 7120
imp 7121 95
subst 7122 288 1 3270 3270
mp 7057 7082 7123
refl 133
law 7125
subst 1921 133 1 7124 7126
refl 7015
law 7128
subst 7017 1 133 7127 7129
= 0 7016
= 7016 0
+ 57 20
* 7133 1
mul0 7133
law 7135
= 7016 51
= 392 0
+ 20 57
+ 0 133
= 134 7140
spec 18 20 3270
spec 7141 57 7142
+ 133 57
= 0 7144
= 7144 0
+ 20 1
s 7147
+ 133 1
s 7149
= 7150 214
add0 20
law 7152
refl 7148
law 7154
subst 7151 7147 20 7153 7155
addS 20 1
law 7157
subst 7146 7148 189 7156 7158
refl 7139
law 7160
subst 7145 7139 189 7159 7161
subst 7138 7139 7133 7143 7162
subst 7137 189 7133 7163 7129
subst 7132 7134 1 7136 7164
subst 7131 7015 1 7165 7129
subst 5742 7015 273 7130 7166
imp 1679 1569
imp 7168 95
imp 7169 95
all 7170
imp 7171 95
imp 7172 7041
imp 7173 95
imp 7174 95
imp 1567 7175
imp 7176 95
imp 7177 95
imp 1664 7178
imp 7179 95
imp 7180 95
all 7181
imp 7182 95
imp 2989 7183
imp 7184 3012
imp 7185 95
spec 7080 0 7081
imp 2507 6103
imp 7188 95
imp 7189 95
all 7190
imp 7191 95
imp 7192 7106
imp 7193 95
imp 7194 95
imp 6087 7195
imp 7196 95
imp 7197 95
imp 2493 7198
imp 7199 95
imp 7200 95
all 7201
imp 7202 95
imp 2709 7203
imp 7204 2718
imp 7205 95
imp 5960 2954
all 7207
all 7208
imp 7209 5980
imp 7210 95
imp 7211 95
imp 268 7212
imp 7213 95
imp 7214 95
all 7215
imp 7216 95
imp 7217 95
all 7218
imp 7219 95
imp 6164 2954
all 7221
all 7222
imp 7223 6184
imp 7224 95
imp 7225 95
imp 268 7226
imp 7227 95
imp 7228 95
all 7229
imp 7230 95
imp 7231 95
all 7232
imp 7233 95
imp 7234 212
spec 2970 20 3270
spec 7235 8 7236
imp 6164 308
all 7238
all 7239
= 6363 6170
imp 7241 95
all 7242
imp 7243 95
+ 6175 288
= 20 7245
imp 7246 95
all 7247
imp 7248 95
imp 7249 95
imp 7244 7250
imp 7251 95
imp 7252 95
imp 7240 7253
imp 7254 95
imp 7255 95
imp 268 7256
imp 7257 95
imp 7258 95
all 7259
imp 7260 95
imp 7261 95
all 7262
imp 7263 95
subst 7264 288 1 3270 3270
mp 7220 7237 7265
subst 7206 8 1 7266 3270
mp 7186 7187 7267
subst 125 1 273 7167 7268
mp 5992 3270 7269
intro 7270
mp 2430 7014 7271
intro 7272
dne 7273
intro 7274
intro 7275
gen 7276
gen 7277
intro 7278
gen 7279
mp 5998 6153 7280
intro 7281
gen 7282
gen 7283
gen 7284
mp 3024 5956 7285
intro 7286
imp 958 2954
all 7288
all 7289
imp 7290 993
imp 7291 95
imp 7292 95
imp 268 7293
imp 7294 95
imp 7295 95
all 7296
imp 7297 95
imp 7298 95
all 7299
imp 7300 95
= 8 51
imp 7302 95
imp 7301 7303
imp 7304 95
imp 7305 95
all 7306
= 758 5966
imp 7308 95
all 7309
imp 7310 95
+ 5971 133
= 20 7312
imp 7313 95
all 7314
imp 7315 95
imp 7316 95
imp 7311 7317
imp 7318 95
imp 7319 95
imp 7209 7320
imp 7321 95
imp 7322 95
imp 268 7323
imp 7324 95
imp 7325 95
all 7326
imp 7327 95
imp 7328 95
all 7329
imp 7330 95
imp 1336 2954
all 7332
all 7333
imp 7334 1505
imp 7335 95
imp 7336 95
imp 268 7337
imp 7338 95
imp 7339 95
all 7340
imp 7341 95
imp 7342 95
all 7343
imp 7344 95
imp 7345 7303
imp 7346 95
imp 7347 95
all 7348
imp 7349 95
imp 7331 7350
imp 7307 95
imp 2968 7352
all 7353
spec 1240 1 3270
spec 7354 8 7355
spec 7351 0 7356
mp 2968 7357 3270
mul0 0
law 7359
subst 1961 51 1 7360 3270
intro 7361
mp 7302 3270 3270
intro 7363
intro 7364
mp 7304 3270 7365
intro 7366
dne 7367
mp 7302 7362 7368
intro 7369
mp 7301 3270 3270
intro 7371
intro 7372
mp 7304 3270 7373
intro 7374
dne 7375
mp 7301 7370 7376
intro 7377
mp 7305 7378 3270
mp 951 3270 7379
intro 7380
gen 7381
mp 7307 7358 7382
intro 7383
dne 7384
intro 7385
gen 7386
gen 7387
mp 2971 7287 7388
intro 7389
mp 2934 3270 5859
intro 7391
dne 7392
mp 1124 7393 3270
mp 212 3270 7394
intro 7395
imp 1004 2909
imp 7397 95
imp 7398 95
all 7399
imp 7400 95
imp 2915 1022
imp 1015 7402
imp 7403 95
imp 7401 7404
imp 7405 95
imp 7406 95
imp 2907 7407
imp 7408 95
imp 7409 95
imp 952 7410
imp 7411 95
imp 7412 95
all 7413
imp 7414 95
imp 7415 212
spec 2931 8 3270
spec 7416 0 7417
mp 2933 3270 3270
intro 7419
intro 7420
mp 2934 3270 7421
intro 7422
dne 7423
mp 1054 7424 3270
mp 2929 7418 7425
mp 212 3270 7426
intro 7427
mp 1124 7396 7428
intro 7429
dne 7430
intro 7431
gen 7432
gen 7433
mp 2938 7390 7434
intro 7435
= 11 57
imp 7437 95
all 7438
imp 7439 95
imp 7440 95
imp 1858 95
spec 2897 0 3270
spec 2896 57 7443
spec 131 0 3270
spec 130 57 7445
spec 1859 0 3270
mp 1858 7447 3270
mp 1046 7446 7448
mp 7440 3270 7449
intro 7450
mp 7442 7444 7451
mp 2931 3270 7452
intro 7453
spec 2904 0 3270
spec 2903 57 7455
mp 7440 7456 3270
mp 2931 3270 7457
intro 7458
mp 7441 7454 7459
intro 7460
dne 7461
gen 7462
mp 2932 7436 7463
intro 7464
imp 1727 1488
imp 1702 1664
all 7467
imp 2669 1006
imp 7469 95
imp 7470 95
all 7471
imp 7472 95
imp 1016 2517
imp 2417 7474
imp 7475 95
imp 7473 7476
imp 7477 95
imp 7478 95
imp 954 7479
imp 7480 95
imp 7481 95
imp 2655 7482
imp 7483 95
imp 7484 2655
all 7485
all 7486
spec 1594 133 3270
spec 7487 20 7488
spec 7468 8 7489
spec 7466 0 7490
mp 1033 7491 3270
mp 950 7492 3270
mp 951 3270 7493
intro 7494
gen 7495
mp 1035 3270 7496
intro 7497
dne 7498
intro 7499
gen 7500
intro 7501
gen 7502
gen 7503
mp 2905 7465 7504
intro 7505
imp 950 1566
imp 953 1566
imp 6001 1191
imp 7509 95
imp 7510 95
imp 268 7511
imp 7512 95
imp 7513 95
all 7514
imp 7515 95
imp 7516 95
all 7517
imp 7518 95
= 1230 133
imp 7520 95
imp 7519 7521
imp 7522 95
imp 7523 95
all 7524
imp 7525 95
imp 2199 95
imp 1016 7527
imp 1015 7528
imp 7529 95
imp 7526 7530
imp 7531 95
imp 7532 95
imp 7508 7533
imp 7534 95
imp 7535 95
imp 7507 7536
imp 7537 95
imp 1487 1566
imp 1060 1566
imp 6141 1093
imp 7541 95
imp 7542 95
all 7543
imp 7544 95
imp 7545 1719
imp 7546 95
imp 7547 95
imp 7540 7548
imp 7549 95
imp 7550 95
imp 7539 7551
imp 7552 95
imp 7553 953
imp 1540 7554
imp 2435 1602
imp 4475 3799
imp 7557 95
imp 7558 95
imp 268 7559
imp 7560 95
imp 7561 95
all 7562
imp 7563 95
imp 7564 95
all 7565
imp 7566 95
= 1230 605
imp 7568 95
imp 7567 7569
imp 7570 95
imp 7571 95
all 7572
imp 7573 95
= 2476 133
imp 7575 95
all 7576
imp 7577 95
imp 7578 95
imp 2430 7579
imp 2417 7580
imp 7581 95
imp 7574 7582
imp 7583 95
imp 7584 95
imp 2767 7585
imp 7586 95
imp 7587 95
imp 7556 7588
imp 7589 95
imp 2669 2635
imp 7591 95
imp 7592 95
all 7593
imp 7594 95
imp 7595 2643
imp 7596 95
imp 7597 95
imp 2847 7598
imp 7599 95
imp 7600 95
imp 2655 7601
imp 7602 95
= 148 8
imp 7603 7604
imp 7590 7605
all 7606
all 7607
imp 2818 1060
= 1230 612
imp 7610 95
imp 3709 7611
imp 7612 95
imp 7613 95
all 7614
imp 7615 95
= 3142 133
imp 7617 95
all 7618
imp 7619 95
imp 7620 95
imp 2827 7621
imp 3140 7622
imp 7623 95
imp 7616 7624
imp 7625 95
imp 7626 95
imp 7609 7627
imp 7628 95
imp 7629 95
imp 3695 7630
imp 7631 95
imp 3289 2821
imp 7633 95
imp 7634 95
all 7635
imp 7636 95
imp 2827 3147
imp 3140 7638
imp 7639 95
imp 7637 7640
imp 7641 95
imp 7642 95
imp 3316 7643
imp 7644 95
imp 7645 95
imp 3275 7646
imp 7647 95
imp 7648 1703
imp 7632 7649
all 7650
all 7651
all 7652
imp 3584 1636
imp 7654 95
imp 7655 95
all 7656
imp 7657 95
= 3409 133
imp 7659 95
all 7660
imp 7661 95
imp 7662 95
imp 1646 7663
imp 3408 7664
imp 7665 95
imp 7658 7666
imp 7667 95
imp 7668 95
imp 1603 7669
imp 7670 95
imp 7671 95
imp 3568 7672
imp 7673 95
imp 3626 1681
imp 7675 95
imp 7676 95
all 7677
imp 7678 95
imp 7679 3417
imp 7680 95
imp 7681 95
imp 1665 7682
imp 7683 95
imp 7684 95
imp 3612 7685
imp 7686 95
imp 7687 1703
imp 7674 7688
all 7689
all 7690
all 7691
all 7692
spec 1710 133 3270
spec 7693 20 7694
spec 7653 8 7695
spec 7608 0 7696
spec 1706 1 7697
spec 7555 20 7698
mp 1033 7699 3270
intro 5754
mp 7507 3270 7701
mp 7508 3270 7701
imp 272 1077
all 7704
all 7705
imp 7706 312
imp 7707 95
imp 7708 95
imp 268 7709
imp 7710 95
imp 7711 95
all 7712
imp 7713 95
imp 7714 95
all 7715
imp 7716 95
* 57 20
= 7718 20
imp 7719 95
imp 7717 7720
imp 7721 95
spec 7524 57 3270
spec 323 133 3270
mp 7717 3270 7724
spec 62 20 3270
mp 7719 7725 7726
intro 7727
mp 7722 7723 7728
intro 7729
mp 7526 3270 7730
intro 3270
intro 7732
mp 7529 7731 7733
intro 7734
mp 7532 7703 7735
intro 7736
mp 7535 7702 7737
intro 7738
mp 7538 7700 7739
mp 951 3270 7740
intro 7741
gen 7742
mp 1035 3270 7743
intro 7744
dne 7745
intro 7746
gen 7747
intro 7748
gen 7749
gen 7750
mp 2898 7506 7751
intro 7752
imp 272 866
all 7754
all 7755
imp 7756 1191
imp 7757 95
imp 7758 95
imp 268 7759
imp 7760 95
imp 7761 95
all 7762
imp 7763 95
imp 7764 95
all 7765
imp 7766 95
imp 7706 1191
imp 7768 95
imp 7769 95
imp 268 7770
imp 7771 95
imp 7772 95
all 7773
imp 7774 95
imp 7775 95
all 7776
imp 7777 95
imp 7778 1046
spec 1204 20 3270
spec 7779 0 7780
imp 604 1077
all 7782
all 7783
* 392 8
s 7785
= 655 7786
imp 7787 95
all 7788
imp 7789 95
* 0 7786
+ 7791 148
= 20 7792
imp 7793 95
all 7794
imp 7795 95
imp 7796 95
imp 7790 7797
imp 7798 95
imp 7799 95
imp 7784 7800
imp 7801 95
imp 7802 95
imp 268 7803
imp 7804 95
imp 7805 95
all 7806
imp 7807 95
imp 7808 95
all 7809
imp 7810 95
mp 1795 3270 3270
intro 7812
intro 7813
mp 1797 3270 7814
intro 7815
dne 7816
mp 1794 7817 3270
subst 7811 8 1 7818 3270
mp 7767 7781 7819
subst 1138 0 57 7820 4896
spec 103 133 3270
subst 461 57 0 7821 7822
mp 590 3270 7823
intro 7824
mp 1793 3270 3270
intro 7826
intro 7827
mp 1797 3270 7828
intro 7829
dne 7830
mp 1760 7831 3270
= 76 288
imp 7833 95
all 7834
imp 7835 95
spec 7834 0 3270
imp 1462 2470
imp 7838 95
imp 7839 95
all 7840
imp 7841 95
imp 2430 1529
imp 1388 7843
imp 7844 95
imp 7842 7845
imp 7846 95
imp 7847 95
imp 2437 7848
imp 7849 95
imp 7850 95
imp 2788 7851
imp 7852 95
imp 1773 1680
imp 7853 7854
imp 2818 1602
= 1517 612
imp 7857 95
imp 7033 7858
imp 7859 95
imp 7860 95
all 7861
imp 7862 95
= 1647 20
imp 7864 95
all 7865
imp 7866 95
imp 7867 95
imp 2827 7868
imp 1645 7869
imp 7870 95
imp 7863 7871
imp 7872 95
imp 7873 95
imp 7856 7874
imp 7875 95
imp 7876 95
imp 7018 7877
imp 7878 95
imp 1462 2634
imp 7879 7880
all 7881
= 1517 783
imp 7883 95
imp 2507 7884
imp 7885 95
imp 7886 95
all 7887
imp 7888 95
imp 2798 2481
imp 2417 7890
imp 7891 95
imp 7889 7892
imp 7893 95
imp 7894 95
imp 3945 7895
imp 7896 95
imp 7897 95
imp 2493 7898
imp 7899 95
imp 1679 2820
imp 7900 7901
all 7902
all 7903
imp 3670 1519
imp 7905 95
imp 7906 95
all 7907
imp 7908 95
= 3142 20
imp 7910 95
all 7911
imp 7912 95
imp 7913 95
imp 1103 7914
imp 3140 7915
imp 7916 95
imp 7909 7917
imp 7918 95
imp 7919 95
imp 1489 7920
imp 7921 95
imp 7922 95
imp 3656 7923
imp 7924 95
imp 2669 1005
imp 7925 7926
all 7927
all 7928
all 7929
spec 1546 133 3270
spec 7930 148 7931
spec 7904 20 7932
spec 7882 0 7933
spec 7855 8 7934
mp 1789 7935 3270
mp 1265 7936 3270
mp 587 7837 7937
intro 7938
mp 7836 3270 7939
intro 7940
gen 7941
mp 1791 7832 7942
intro 7943
dne 7944
mp 590 3270 7945
intro 7946
mp 1794 7825 7947
intro 7948
dne 7949
intro 7950
intro 7951
gen 7952
gen 7953
gen 7954
gen 7955
mp 2892 7753 7956
intro 7957
= 2573 1
imp 7959 1060
= 70 3887
imp 7961 95
imp 1462 7962
imp 7963 95
imp 7964 95
all 7965
imp 7966 95
imp 7959 95
imp 7968 1427
imp 1388 7969
imp 7970 95
imp 7967 7971
imp 7972 95
imp 7973 95
imp 7960 7974
imp 7975 95
imp 7976 95
imp 2788 7977
imp 7978 95
imp 7979 95
all 7980
imp 7981 95
imp 1927 7982
imp 7983 2815
imp 7984 95
= 3887 1
imp 7986 1602
= 70 4038
imp 7988 95
imp 7033 7989
imp 7990 95
imp 7991 95
all 7992
imp 7993 95
imp 7986 95
imp 7995 1691
imp 1645 7996
imp 7997 95
imp 7994 7998
imp 7999 95
imp 8000 95
imp 7987 8001
imp 8002 95
imp 8003 95
imp 7018 8004
imp 8005 95
imp 8006 95
all 8007
imp 8008 95
imp 2989 8009
imp 8010 7055
imp 8011 95
imp 1634 2792
imp 8013 95
imp 8014 95
all 8015
imp 8016 95
imp 2798 1691
imp 1645 8018
imp 8019 95
imp 8017 8020
imp 8021 95
imp 8022 95
imp 2790 8023
imp 8024 95
imp 8025 95
imp 1601 8026
imp 8027 95
imp 8028 95
all 8029
imp 8030 95
imp 2989 8031
imp 3010 953
imp 8033 95
imp 8032 8034
imp 8035 95
imp 1679 2821
imp 8037 95
imp 8038 95
all 8039
imp 8040 95
imp 2827 1691
imp 1645 8042
imp 8043 95
imp 8041 8044
imp 8045 95
imp 8046 95
imp 3316 8047
imp 8048 95
imp 8049 95
imp 1664 8050
imp 8051 95
imp 8052 95
all 8053
imp 8054 95
imp 2989 8055
imp 8056 3012
imp 8057 95
= 133 28
imp 8058 8059
imp 8036 8060
imp 8012 8061
= 4038 1
imp 8063 2429
= 70 4238
imp 8065 95
imp 7098 8066
imp 8067 95
imp 8068 95
all 8069
imp 8070 95
imp 8063 95
imp 8072 2517
imp 2417 8073
imp 8074 95
imp 8071 8075
imp 8076 95
imp 8077 95
imp 8064 8078
imp 8079 95
imp 8080 95
imp 7083 8081
imp 8082 95
imp 8083 95
all 8084
imp 8085 95
imp 2709 8086
imp 8087 7120
imp 8088 95
imp 2669 2792
imp 8090 95
imp 8091 95
all 8092
imp 8093 95
imp 2798 2517
imp 2417 8095
imp 8096 95
imp 8094 8097
imp 8098 95
imp 8099 95
imp 4179 8100
imp 8101 95
imp 8102 95
imp 2655 8103
imp 8104 95
imp 8105 95
all 8106
imp 8107 95
imp 2709 8108
imp 8109 2723
imp 8110 95
imp 8111 6642
imp 3227 8112
imp 8089 8113
all 8114
= 4238 1
imp 8116 1060
* 1389 816
= 70 8118
imp 8119 95
imp 3709 8120
imp 8121 95
imp 8122 95
all 8123
imp 8124 95
imp 8116 95
imp 8126 3147
imp 3140 8127
imp 8128 95
imp 8125 8129
imp 8130 95
imp 8131 95
imp 8117 8132
imp 8133 95
imp 8134 95
imp 3695 8135
imp 8136 95
imp 8137 95
all 8138
imp 8139 95
imp 2428 8140
imp 8141 3731
imp 8142 95
imp 3670 3586
imp 8144 95
imp 8145 95
all 8146
imp 8147 95
imp 8148 3717
imp 8149 95
imp 8150 95
imp 4278 8151
imp 8152 95
imp 8153 95
imp 3656 8154
imp 8155 95
imp 8156 95
all 8157
imp 8158 95
imp 2428 8159
imp 8160 3692
imp 8161 95
imp 3289 3131
imp 8163 95
imp 8164 95
all 8165
imp 8166 95
imp 8167 3150
imp 8168 95
imp 8169 95
imp 4301 8170
imp 8171 95
imp 8172 95
imp 3275 8173
imp 8174 95
imp 8175 95
all 8176
imp 8177 95
imp 2428 8178
imp 8179 3311
imp 8180 95
imp 8181 2686
imp 8162 8182
imp 8143 8183
all 8184
all 8185
* 1389 148
= 8187 1
imp 8188 1060
* 1604 288
= 70 8190
imp 8191 95
imp 3584 8192
imp 8193 95
imp 8194 95
all 8195
imp 8196 95
imp 8188 95
imp 8198 3414
imp 3408 8199
imp 8200 95
imp 8197 8201
imp 8202 95
imp 8203 95
imp 8189 8204
imp 8205 95
imp 8206 95
imp 3568 8207
imp 8208 95
imp 8209 95
all 8210
imp 8211 95
imp 3361 8212
imp 8213 3609
imp 8214 95
imp 3399 3812
imp 8216 95
imp 8217 95
all 8218
imp 8219 95
imp 8220 3821
imp 8221 95
imp 8222 95
imp 4385 8223
imp 8224 95
imp 8225 95
imp 3368 8226
imp 8227 95
imp 8228 95
all 8229
imp 8230 95
imp 3361 8231
imp 8232 3431
imp 8233 95
imp 7687 95
all 8235
imp 8236 95
imp 3361 8237
imp 8238 3648
imp 8239 95
imp 8240 2686
imp 8234 8241
imp 8215 8242
all 8243
all 8244
all 8245
imp 213 8246
imp 2827 8247
imp 3449 1060
imp 1431 3467
all 8250
all 8251
imp 8252 1451
imp 8253 95
imp 8254 95
imp 268 8255
imp 8256 95
imp 8257 95
all 8258
imp 8259 95
imp 8260 95
all 8261
imp 8262 95
imp 8263 2613
imp 8264 95
imp 8265 95
all 8266
imp 8267 95
imp 2581 3496
imp 3490 8269
imp 8270 95
imp 8268 8271
imp 8272 95
imp 8273 95
imp 2611 8274
imp 8275 95
imp 8276 95
imp 8249 8277
imp 8278 95
imp 8279 95
all 8280
imp 8281 95
imp 3444 8282
imp 3512 953
imp 8284 95
imp 8283 8285
imp 8286 95
imp 3959 2635
imp 8288 95
imp 8289 95
all 8290
imp 8291 95
imp 8292 3499
imp 8293 95
imp 8294 95
imp 2633 8295
imp 8296 95
imp 8297 95
imp 3944 8298
imp 8299 95
imp 8300 95
all 8301
imp 8302 95
imp 3444 8303
imp 8304 3981
imp 8305 95
imp 3481 1681
imp 8307 95
imp 8308 95
all 8309
imp 8310 95
imp 8311 6627
imp 8312 95
imp 8313 95
imp 1665 8314
imp 8315 95
imp 8316 95
imp 3450 8317
imp 8318 95
imp 8319 95
all 8320
imp 8321 95
imp 3444 8322
imp 8323 3514
imp 8324 95
imp 8325 2686
imp 8306 8326
imp 8287 8327
all 8328
all 8329
all 8330
imp 213 8331
imp 2610 8332
all 8333
spec 2735 133 3270
spec 8334 288 8335
spec 8248 148 8336
mp 2430 8337 3270
mp 1646 8338 3270
spec 8186 20 8339
spec 8115 8 8340
spec 8062 0 8341
imp 7033 6103
imp 8343 95
imp 8344 95
all 8345
imp 8346 95
imp 8347 6111
imp 8348 95
imp 8349 95
imp 6955 8350
imp 8351 95
imp 8352 95
imp 7018 8353
imp 8354 95
imp 8355 95
all 8356
imp 8357 95
imp 2989 8358
imp 8359 7055
imp 8360 95
= 0 2573
= 2476 783
imp 8363 95
all 8364
imp 8365 95
imp 2818 212
+ 5191 0
= 8368 783
imp 8369 95
imp 3886 8370
imp 8371 95
imp 8372 95
all 8373
imp 8374 95
imp 3882 8375
imp 8376 95
imp 8367 8377
imp 8378 95
imp 8379 2763
imp 8366 8380
imp 2789 212
* 783 8
+ 8383 0
= 8384 20
imp 8385 95
imp 4037 8386
imp 8387 95
imp 8388 95
all 8389
imp 8390 95
imp 4033 8391
imp 8392 95
imp 8382 8393
imp 8394 95
imp 8395 2513
imp 7913 8396
all 8397
spec 2032 288 3270
spec 8398 605 8399
spec 8381 148 8400
mp 2766 8401 3270
mp 2787 8402 3270
refl 2532
law 8404
subst 8362 2532 605 8403 8405
subst 8361 605 2532 8406 3270
mp 7985 8342 8407
mp 2846 8408 3270
mp 2869 8409 3270
refl 20
law 8411
subst 1754 20 11 8410 8412
intro 8413
mp 2870 3270 8414
spec 2037 0 3270
+ 8 20
+ 8417 0
+ 1 20
= 8418 8419
imp 8420 95
all 8421
imp 8422 95
= 22 5106
imp 8424 95
all 8425
imp 8426 95
imp 8427 3062
spec 187 0 3270
spec 186 1 8429
spec 8428 8 8430
= 22 8419
imp 8432 95
all 8433
imp 8434 95
= 8418 21
imp 8436 95
all 8437
imp 8438 95
+ 20 133
+ 8440 0
= 8441 2529
imp 8442 95
all 8443
imp 8444 95
+ 2529 0
= 8446 8
imp 8447 95
all 8448
imp 8449 95
= 8441 8
imp 8451 95
all 8452
imp 8453 95
imp 8450 8454
imp 8445 8455
+ 133 148
+ 8457 0
= 8458 20
imp 8459 95
all 8460
imp 8461 95
= 8458 8
imp 8463 95
all 8464
imp 8465 95
imp 129 8466
imp 8462 8467
all 8468
spec 146 16 3270
spec 8469 11 8470
spec 8456 5106 8471
= 16 11
= 8417 0
imp 8474 8454
spec 131 16 3270
spec 8475 11 8476
= 0 21
= 28 45
spec 18 8 3270
spec 8479 0 8480
refl 11
law 8482
subst 8478 11 16 8481 8483
mp 8473 8477 8484
mp 8439 8472 8485
= 28 8419
imp 8487 95
all 8488
imp 8489 95
= 22 20
imp 8491 95
all 8492
imp 8493 95
= 8446 133
imp 8495 95
all 8496
imp 8497 95
imp 142 8450
imp 8498 8499
+ 148 133
+ 8501 0
= 8502 20
imp 8503 95
all 8504
imp 8505 95
= 8502 8
imp 8507 95
all 8508
imp 8509 95
imp 129 8510
imp 8506 8511
all 8512
spec 146 11 3270
spec 8513 8 8514
spec 8500 5106 8515
subst 373 20 11 8410 3270
mp 8494 8516 8517
= 8 5106
imp 1961 142
spec 131 8 3270
spec 8520 5106 8521
= 0 8419
spec 6 8 3270
refl 5106
law 8525
subst 8523 5106 8 8524 8526
mp 8519 8522 8527
mp 8490 8518 8528
mp 8435 8486 8529
mp 8423 8431 8530
mp 2036 8416 8531
intro 8532
mp 2871 8415 8533
intro 8534
intro 8535
= 612 0
= 2573 0
* 288 1
spec 52 288 3270
= 2573 1647
subst 8541 148 1 3270 8405
subst 8538 8539 1 8540 8542
subst 8537 2532 1 8543 8406
mp 2818 3270 8544
intro 8545
mp 1646 8536 8546
intro 8547
= 54 612
imp 8549 95
all 8550
imp 8551 95
spec 1849 605 3270
subst 2421 288 1 3270 3270
mp 8552 8553 8554
mp 2818 3270 8555
intro 8556
mp 2430 8548 8557
mp 2874 3270 8558
intro 8559
imp 1566 1060
imp 1462 1569
imp 8562 95
imp 8563 95
all 8564
imp 8565 95
imp 1575 1427
imp 1388 8567
imp 8568 95
imp 8566 8569
imp 8570 95
imp 8571 95
imp 8561 8572
imp 8573 95
imp 8574 95
imp 2788 8575
imp 8576 95
imp 8577 95
all 8578
imp 8579 95
imp 1927 8580
imp 8581 2815
imp 8582 95
imp 1419 1569
imp 8584 95
imp 8585 95
all 8586
imp 8587 95
imp 8588 8569
imp 8589 95
imp 8590 95
imp 1567 8591
imp 8592 95
imp 8593 95
imp 1731 8594
imp 8595 95
imp 8596 95
all 8597
imp 8598 95
imp 1927 8599
imp 8600 1931
imp 8601 95
= 21 0
+ 8 1
= 7147 0
subst 1754 20 1 3270 8412
spec 2037 8 3270
subst 142 20 1 3270 3270
mp 3062 8607 8608
subst 1961 1 20 8606 8609
spec 3 8 3270
subst 8605 8 20 8610 8611
= 21 28
subst 8613 0 1 3270 8483
subst 8603 8604 20 8612 8614
intro 8615
mp 2870 3270 8616
mp 2871 8617 7732
intro 8618
intro 8619
imp 7186 212
spec 2761 133 3270
spec 8621 0 8622
mp 8602 8623 3270
mp 212 8620 8624
intro 8625
spec 8621 20 8622
mp 8583 8627 3270
mp 953 8626 8628
intro 8629
= 2776 1
imp 8631 95
imp 2775 8632
imp 8633 95
imp 8634 95
all 8635
imp 8636 95
imp 2771 8637
imp 8638 95
imp 2767 8639
imp 8640 95
= 8368 1
imp 8642 95
imp 3886 8643
imp 8644 95
imp 8645 95
all 8646
imp 8647 95
imp 3882 8648
imp 8649 95
imp 8367 8650
imp 8651 95
imp 8652 212
spec 2749 288 3270
spec 8653 148 8654
= 3888 8
imp 8656 95
imp 3886 8657
imp 8658 95
imp 8659 95
all 8660
imp 8661 95
imp 3882 8662
imp 8663 95
imp 3878 8664
imp 8665 95
subst 8666 605 1 3270 3270
mp 8641 8655 8667
subst 6127 148 1 8668 3270
mp 8602 8630 8669
intro 8670
subst 8361 605 1 3270 3270
mp 8583 8671 8672
mp 2874 3270 8673
intro 8674
mp 2827 8560 8675
intro 8676
dne 8677
intro 8678
intro 8679
intro 8680
intro 8681
intro 8682
gen 8683
gen 8684
gen 8685
gen 8686
gen 8687
gen 8688
gen 8689
mp 2886 7958 8690
intro 8691
mp 2758 3270 5859
intro 8693
dne 8694
mp 1124 8695 3270
mp 212 3270 8696
intro 8697
imp 1004 1569
imp 8699 95
imp 8700 95
all 8701
imp 8702 95
imp 1575 1022
imp 1015 8704
imp 8705 95
imp 8703 8706
imp 8707 95
imp 8708 95
imp 1567 8709
imp 8710 95
imp 8711 95
imp 952 8712
imp 8713 95
imp 8714 95
all 8715
imp 8716 95
imp 8717 212
spec 2755 8 3270
spec 8718 0 8719
mp 2757 3270 3270
intro 8721
intro 8722
mp 2758 3270 8723
intro 8724
dne 8725
mp 1054 8726 3270
mp 2753 8720 8727
mp 212 3270 8728
intro 8729
mp 1124 8698 8730
intro 8731
dne 8732
intro 8733
gen 8734
gen 8735
mp 2762 8692 8736
intro 8737
imp 1566 953
imp 1773 1569
imp 8740 95
imp 8741 95
all 8742
imp 8743 95
imp 8744 8706
imp 8745 95
imp 8746 95
imp 8739 8747
imp 8748 95
imp 8749 95
imp 1761 8750
imp 8751 95
imp 8752 953
imp 8596 951
all 8754
spec 1589 20 3270
spec 8755 8 8756
spec 8753 0 8757
mp 1586 8758 3270
mp 951 3270 8759
intro 8760
gen 8761
mp 2752 3270 8762
intro 8763
dne 8764
intro 8765
gen 8766
gen 8767
mp 2756 8738 8768
intro 8769
imp 951 1566
* 20 1
+ 8772 0
= 8773 1
imp 8774 95
imp 516 8775
imp 8776 95
imp 8777 95
all 8778
imp 8779 95
imp 334 8780
imp 8781 95
imp 8771 8782
imp 8783 95
= 1977 1
imp 8785 95
imp 1976 8786
imp 8787 95
imp 8788 95
all 8789
imp 8790 95
imp 586 8791
imp 8792 95
imp 954 8793
imp 8794 95
= 1990 1
imp 8796 95
imp 1976 8797
imp 8798 95
imp 8799 95
all 8800
imp 8801 95
imp 586 8802
imp 8803 95
imp 1989 8804
imp 8805 95
imp 8806 125
imp 8795 8807
= 168 1
imp 8809 95
imp 1954 8810
imp 8811 95
imp 8812 95
all 8813
imp 8814 95
imp 453 8815
imp 8816 95
imp 1061 8817
imp 8818 95
imp 1060 212
= 1956 1
imp 8821 95
imp 1954 8822
imp 8823 95
imp 8824 95
all 8825
imp 8826 95
imp 453 8827
imp 8828 95
imp 8820 8829
imp 8830 95
imp 8831 125
imp 8819 8832
all 8833
all 8808
all 8835
spec 2006 1 3270
spec 8836 8 8837
spec 8834 0 8838
spec 8808 1 8839
mp 2747 8840 3270
mp 8771 3270 7701
+ 2939 1
= 8843 1
imp 8844 95
imp 334 8845
imp 8846 95
spec 8778 1 3270
mp 334 3270 3270
+ 8772 1
= 8850 0
+ 1 1
add0 1
law 8853
= 8850 2
mul0 8
law 8856
refl 8843
law 8858
subst 8855 2939 1 8857 8859
subst 8851 8852 1 8854 8860
mp 8844 8849 8861
intro 8862
mp 8847 8848 8863
intro 8864
intro 8865
mp 8781 8842 8866
intro 8867
mp 8784 8841 8868
intro 8869
gen 8870
gen 8871
mp 2750 8770 8872
intro 8873
= 16 1
mp 2717 3270 3270
intro 8876
intro 8877
mp 2719 3270 8878
intro 8879
dne 8880
mp 2711 8881 3270
subst 1048 8 1 8882 5939
= 5 1
mp 2722 3270 3270
intro 8885
intro 8886
mp 2724 3270 8887
intro 8888
dne 8889
mp 2711 8890 3270
subst 1138 0 1 8891 4896
subst 8884 1 0 8892 8854
subst 8875 1 8 8883 8893
subst 8478 11 1 8894 8483
mp 2712 3270 3270
intro 8896
intro 8897
mp 2714 3270 8898
intro 8899
dne 8900
mp 2711 8901 3270
subst 4710 1 11 8895 8902
mp 2686 3270 8903
intro 8904
imp 3074 1602
imp 7959 1602
imp 6924 7962
imp 8908 95
imp 8909 95
all 8910
imp 8911 95
imp 7968 3147
imp 3140 8913
imp 8914 95
imp 8912 8915
imp 8916 95
imp 8917 95
imp 8907 8918
imp 8919 95
imp 8920 95
imp 8906 8921
imp 8922 95
imp 8923 95
all 8924
imp 8925 95
imp 3709 2821
imp 8927 95
imp 8928 95
all 8929
imp 8930 95
imp 8931 7640
imp 8932 95
imp 8933 95
imp 7609 8934
imp 8935 95
imp 8936 95
imp 3695 8937
imp 8938 95
imp 8939 95
all 8940
imp 8941 95
imp 3308 8059
imp 8942 8943
imp 8926 8944
imp 3367 2429
imp 7986 2429
imp 6415 3118
imp 8948 95
imp 8949 95
imp 268 8950
imp 8951 95
imp 8952 95
all 8953
imp 8954 95
imp 8955 95
all 8956
imp 8957 95
imp 8958 7989
imp 8959 95
imp 8960 95
all 8961
imp 8962 95
imp 7995 3414
imp 3408 8964
imp 8965 95
imp 8963 8966
imp 8967 95
imp 8968 95
imp 8947 8969
imp 8970 95
imp 8971 95
imp 8946 8972
imp 8973 95
imp 8974 95
all 8975
imp 8976 95
imp 3399 2792
imp 8978 95
imp 8979 95
all 8980
imp 8981 95
imp 2798 3414
imp 3408 8983
imp 8984 95
imp 8982 8985
imp 8986 95
imp 8987 95
imp 3945 8988
imp 8989 95
imp 8990 95
imp 3368 8991
imp 8992 95
imp 8993 95
all 8994
imp 8995 95
imp 3626 2821
imp 8997 95
imp 8998 95
all 8999
imp 9000 95
imp 9001 3845
imp 9002 95
imp 9003 95
imp 3316 9004
imp 9005 95
imp 9006 95
imp 3612 9007
imp 9008 95
imp 9009 95
all 9010
imp 9011 95
imp 9012 6642
imp 8996 9013
imp 8977 9014
all 9015
imp 8063 1060
imp 8263 8066
imp 9018 95
imp 9019 95
all 9020
imp 9021 95
imp 8072 3496
imp 3490 9023
imp 9024 95
imp 9022 9025
imp 9026 95
imp 9027 95
imp 9017 9028
imp 9029 95
imp 9030 95
imp 8249 9031
imp 9032 95
imp 9033 95
all 9034
imp 9035 95
imp 3959 3131
imp 9037 95
imp 9038 95
all 9039
imp 9040 95
imp 3141 3496
imp 3490 9042
imp 9043 95
imp 9041 9044
imp 9045 95
imp 9046 95
imp 3205 9047
imp 9048 95
imp 9049 95
imp 3944 9050
imp 9051 95
imp 9052 95
all 9053
imp 9054 95
imp 5270 2686
imp 9055 9056
imp 9036 9057
all 9058
all 9059
* 816 148
= 9061 1
imp 9062 1060
= 70 4345
imp 9064 95
imp 4100 9065
imp 9066 95
imp 9067 95
all 9068
imp 9069 95
imp 9062 95
imp 9071 4118
imp 4111 9072
imp 9073 95
imp 9070 9074
imp 9075 95
imp 9076 95
imp 9063 9077
imp 9078 95
imp 9079 95
imp 4067 9080
imp 9081 95
imp 9082 95
all 9083
imp 9084 95
imp 4153 3586
imp 9086 95
imp 9087 95
all 9088
imp 9089 95
imp 3592 4118
imp 4111 9091
imp 9092 95
imp 9090 9093
imp 9094 95
imp 9095 95
imp 4278 9096
imp 9097 95
imp 9098 95
imp 4139 9099
imp 9100 95
imp 9101 95
all 9102
imp 9103 95
imp 4193 1681
imp 9105 95
imp 9106 95
all 9107
imp 9108 95
imp 1646 4118
imp 4111 9110
imp 9111 95
imp 9109 9112
imp 9113 95
imp 9114 95
imp 1665 9115
imp 9116 95
imp 9117 95
imp 4178 9118
imp 9119 95
imp 9120 95
all 9121
imp 9122 95
imp 9123 2686
imp 9104 9124
imp 9085 9125
all 9126
all 9127
all 9128
imp 213 9129
imp 2430 9130
imp 2428 9131
imp 6719 2613
imp 9133 95
imp 9134 95
all 9135
imp 9136 95
imp 2581 4862
imp 4856 9138
imp 9139 95
imp 9137 9140
imp 9141 95
imp 9142 95
imp 2611 9143
imp 9144 95
imp 9145 95
imp 6702 9146
imp 9147 95
imp 9148 95
all 9149
imp 9150 95
imp 5541 2635
imp 9152 95
imp 9153 95
all 9154
imp 9155 95
imp 2430 4862
imp 4856 9157
imp 9158 95
imp 9156 9159
imp 9160 95
imp 9161 95
imp 2633 9162
imp 9163 95
imp 9164 95
imp 5527 9165
imp 9166 95
imp 9167 95
all 9168
imp 9169 95
imp 6788 2686
imp 9170 9171
imp 9151 9172
all 9173
all 9174
all 9175
imp 213 9176
imp 2610 9177
imp 3361 9178
all 9179
spec 2697 288 3270
spec 9180 148 9181
spec 9132 133 9182
mp 2709 9183 3270
mp 1646 9184 3270
mp 1103 9185 3270
spec 9060 20 9186
spec 9016 8 9187
spec 8945 0 9188
mp 2710 3270 3270
intro 9190
intro 9191
mp 2714 3270 9192
intro 9193
dne 9194
mp 2709 9195 3270
mp 2632 9189 9196
mp 2716 3270 3270
intro 9198
intro 9199
mp 2719 3270 9200
intro 9201
dne 9202
mp 2709 9203 3270
mp 2654 9197 9204
mp 2721 3270 3270
intro 9206
intro 9207
mp 2724 3270 9208
intro 9209
dne 9210
mp 2709 9211 3270
mp 2685 9205 9212
mp 2686 3270 9213
intro 9214
mp 2711 8905 9215
intro 9216
dne 9217
intro 9218
intro 9219
intro 9220
gen 9221
gen 9222
gen 9223
intro 9224
intro 9225
gen 9226
gen 9227
gen 9228
mp 2736 8874 9229
intro 9230
= 133 21
imp 3670 2635
imp 9233 95
imp 9234 95
all 9235
imp 9236 95
imp 9237 3297
imp 9238 95
imp 9239 95
imp 2633 9240
imp 9241 95
imp 9242 95
imp 3656 9243
imp 9244 95
imp 9245 95
all 9246
= 148 2529
imp 8063 951
imp 3481 8066
imp 9250 95
imp 9251 95
all 9252
imp 9253 95
imp 9254 9025
imp 9255 95
imp 9256 95
imp 9249 9257
imp 9258 95
imp 9259 95
imp 3450 9260
imp 9261 95
imp 9262 95
all 9263
imp 9264 95
= 0 8501
imp 9265 9266
imp 3074 2530
imp 7959 2530
imp 2539 3098
all 9270
all 9271
imp 9272 2560
imp 9273 95
imp 9274 95
imp 268 9275
imp 9276 95
imp 9277 95
all 9278
imp 9279 95
imp 9280 95
all 9281
imp 9282 95
= 2572 3887
imp 9284 95
imp 9283 9285
imp 9286 95
imp 9287 95
all 9288
imp 9289 95
= 3142 75
imp 9291 95
all 9292
imp 9293 95
imp 9294 95
imp 7968 9295
imp 3140 9296
imp 9297 95
imp 9290 9298
imp 9299 95
imp 9300 95
imp 9269 9301
imp 9302 95
imp 9303 95
imp 9268 9304
imp 9305 95
= 8501 1
imp 3367 9307
imp 7986 9307
+ 1389 816
= 190 9310
imp 9311 95
all 9312
imp 9313 95
imp 9314 3385
all 9315
all 9316
+ 783 612
s 9318
* 9319 8
s 9320
= 758 9321
imp 9322 95
all 9323
imp 9324 95
* 0 9321
+ 9326 133
= 20 9327
imp 9328 95
all 9329
imp 9330 95
imp 9331 95
imp 9325 9332
imp 9333 95
imp 9334 95
imp 9317 9335
imp 9336 95
imp 9337 95
imp 268 9338
imp 9339 95
imp 9340 95
all 9341
imp 9342 95
imp 9343 95
all 9344
imp 9345 95
imp 9346 7989
imp 9347 95
imp 9348 95
all 9349
imp 9350 95
imp 9351 8966
imp 9352 95
imp 9353 95
imp 9309 9354
imp 9355 95
imp 9356 95
imp 9308 9357
imp 9358 95
imp 8116 951
imp 4193 8120
imp 9361 95
imp 9362 95
all 9363
imp 9364 95
imp 8126 4118
imp 4111 9366
imp 9367 95
imp 9365 9368
imp 9369 95
imp 9370 95
imp 9360 9371
imp 9372 95
imp 9373 95
imp 4178 9374
imp 9375 95
imp 9376 95
all 9377
imp 9378 95
+ 288 148
= 0 9380
imp 9379 9381
all 9382
imp 9359 9383
= 8118 1
imp 9385 951
* 1604 1389
= 70 9387
imp 9388 95
imp 4847 9389
imp 9390 95
imp 9391 95
all 9392
imp 9393 95
imp 9385 95
imp 9395 4862
imp 4856 9396
imp 9397 95
imp 9394 9398
imp 9399 95
imp 9400 95
imp 9386 9401
imp 9402 95
imp 9403 95
imp 4816 9404
imp 9405 95
imp 9406 95
all 9407
imp 9408 95
imp 9409 1048
all 9410
imp 9262 9411
all 9412
imp 6896 1048
all 9414
imp 4783 9415
all 9416
all 9417
spec 1834 612 3270
spec 9418 2573 9419
spec 9413 2529 9420
spec 9384 65 9421
imp 3709 7858
imp 9423 95
imp 9424 95
all 9425
imp 9426 95
imp 2827 7914
imp 3140 9428
imp 9429 95
imp 9427 9430
imp 9431 95
imp 9432 95
imp 7609 9433
imp 9434 95
imp 9435 95
imp 3695 9436
imp 9437 95
imp 2789 1602
= 1230 783
imp 9440 95
imp 3810 9441
imp 9442 95
imp 9443 95
all 9444
imp 9445 95
imp 2798 7663
imp 3408 9447
imp 9448 95
imp 9446 9449
imp 9450 95
imp 9451 95
imp 9439 9452
imp 9453 95
imp 9454 95
imp 3773 9455
imp 9456 95
imp 3584 2821
imp 9458 95
imp 9459 95
all 9460
imp 9461 95
imp 9462 3845
imp 9463 95
imp 9464 95
imp 7609 9465
imp 9466 95
imp 9467 95
imp 3568 9468
imp 9469 95
* 0 169
= 9471 4038
imp 9472 95
imp 9346 9473
imp 9474 95
imp 9475 95
all 9476
imp 9477 95
= 3409 169
imp 9479 95
all 9480
imp 9481 95
imp 9482 95
imp 7995 9483
imp 3408 9484
imp 9485 95
imp 9478 9486
imp 9487 95
imp 9488 95
imp 9309 9489
imp 9490 95
imp 9491 95
imp 9308 9492
imp 9493 95
imp 9470 9494
imp 9457 9495
imp 2827 9496
imp 2798 9497
imp 3444 9498
= 1517 816
imp 9500 95
imp 3916 9501
imp 9502 95
imp 9503 95
all 9504
imp 9505 95
= 3491 20
imp 9507 95
all 9508
imp 9509 95
imp 9510 95
imp 3141 9511
imp 3490 9512
imp 9513 95
imp 9506 9514
imp 9515 95
imp 9516 95
imp 3077 9517
imp 9518 95
imp 9519 95
imp 3900 9520
imp 9521 95
imp 4912 2792
imp 9523 95
imp 9524 95
all 9525
imp 9526 95
imp 9527 3967
imp 9528 95
imp 9529 95
imp 9439 9530
imp 9531 95
imp 9532 95
imp 4898 9533
imp 9534 95
= 9380 1
imp 3449 9536
imp 8063 9536
+ 1604 1389
= 190 9539
imp 9540 95
all 9541
imp 9542 95
imp 9543 3467
all 9544
all 9545
s 2535
* 9547 8
s 9548
= 758 9549
imp 9550 95
all 9551
imp 9552 95
* 0 9549
+ 9554 133
= 20 9555
imp 9556 95
all 9557
imp 9558 95
imp 9559 95
imp 9553 9560
imp 9561 95
imp 9562 95
imp 9546 9563
imp 9564 95
imp 9565 95
imp 268 9566
imp 9567 95
imp 9568 95
all 9569
imp 9570 95
imp 9571 95
all 9572
imp 9573 95
= 2572 4238
imp 9575 95
imp 9574 9576
imp 9577 95
imp 9578 95
all 9579
imp 9580 95
= 3491 75
imp 9582 95
all 9583
imp 9584 95
imp 9585 95
imp 8072 9586
imp 3490 9587
imp 9588 95
imp 9581 9589
imp 9590 95
imp 9591 95
imp 9538 9592
imp 9593 95
imp 9594 95
imp 9537 9595
imp 9596 95
imp 9535 9597
imp 9522 9598
imp 2798 9599
imp 3141 9600
imp 4061 9601
all 9602
imp 4066 2818
imp 4506 4086
all 9605
all 9606
imp 9607 4526
imp 9608 95
imp 9609 95
imp 268 9610
imp 9611 95
imp 9612 95
all 9613
imp 9614 95
imp 9615 95
all 9616
imp 9617 95
= 1517 1389
imp 9619 95
imp 9618 9620
imp 9621 95
imp 9622 95
all 9623
imp 9624 95
= 4113 20
imp 9626 95
all 9627
imp 9628 95
imp 9629 95
imp 3592 9630
imp 4111 9631
imp 9632 95
imp 9625 9633
imp 9634 95
imp 9635 95
imp 4502 9636
imp 9637 95
imp 9638 95
imp 9604 9639
imp 9640 95
+ 605 20
= 9642 1
imp 4066 9643
imp 8116 9643
+ 2438 783
= 190 9646
imp 9647 95
all 9648
imp 9649 95
imp 9650 4086
all 9651
all 9652
+ 1389 605
s 9654
* 9655 8
s 9656
= 758 9657
imp 9658 95
all 9659
imp 9660 95
* 0 9657
+ 9662 133
= 20 9663
imp 9664 95
all 9665
imp 9666 95
imp 9667 95
imp 9661 9668
imp 9669 95
imp 9670 95
imp 9653 9671
imp 9672 95
imp 9673 95
imp 268 9674
imp 9675 95
imp 9676 95
all 9677
imp 9678 95
imp 9679 95
all 9680
imp 9681 95
= 2572 8118
imp 9683 95
imp 9682 9684
imp 9685 95
imp 9686 95
all 9687
imp 9688 95
= 4113 75
imp 9690 95
all 9691
imp 9692 95
imp 9693 95
imp 8126 9694
imp 4111 9695
imp 9696 95
imp 9689 9697
imp 9698 95
imp 9699 95
imp 9645 9700
imp 9701 95
imp 9702 95
imp 9644 9703
imp 9704 95
imp 4169 9705
imp 9641 9706
imp 3141 9707
imp 3592 9708
imp 4810 9709
all 9710
all 9711
imp 3774 1060
= 1517 1604
imp 9714 95
imp 6719 9715
imp 9716 95
imp 9717 95
all 9718
imp 9719 95
= 4857 20
imp 9721 95
all 9722
imp 9723 95
imp 9724 95
imp 3818 9725
imp 4856 9726
imp 9727 95
imp 9720 9728
imp 9729 95
imp 9730 95
imp 9713 9731
imp 9732 95
imp 9733 95
imp 6702 9734
imp 9735 95
imp 5541 3586
imp 9737 95
imp 9738 95
all 9739
imp 9740 95
imp 3592 4862
imp 4856 9742
imp 9743 95
imp 9741 9744
imp 9745 95
imp 9746 95
imp 4278 9747
imp 9748 95
imp 9749 95
imp 5527 9750
imp 9751 95
imp 4815 2530
imp 9385 2530
imp 2539 4833
all 9755
all 9756
imp 9757 2560
imp 9758 95
imp 9759 95
imp 268 9760
imp 9761 95
imp 9762 95
all 9763
imp 9764 95
imp 9765 95
all 9766
imp 9767 95
= 2572 9387
imp 9769 95
imp 9768 9770
imp 9771 95
imp 9772 95
all 9773
imp 9774 95
= 4857 75
imp 9776 95
all 9777
imp 9778 95
imp 9779 95
imp 9395 9780
imp 4856 9781
imp 9782 95
imp 9775 9783
imp 9784 95
imp 9785 95
imp 9754 9786
imp 9787 95
imp 9788 95
imp 9753 9789
imp 9790 95
imp 9752 9791
imp 9736 9792
imp 3592 9793
imp 3818 9794
imp 5342 9795
all 9796
all 9797
all 9798
= 65 3369
imp 9800 95
all 9801
imp 9802 95
= 0 3082
imp 1047 9804
imp 9803 9805
all 9806
imp 9807 95
imp 5388 9808
imp 9809 95
= 1517 2438
imp 9811 95
imp 6814 9812
imp 9813 95
imp 9814 95
all 9815
imp 9816 95
= 5389 20
imp 9818 95
all 9819
imp 9820 95
imp 9821 95
imp 3924 9822
imp 5388 9823
imp 9824 95
imp 9817 9825
imp 9826 95
imp 9827 95
imp 5505 9828
imp 9829 95
imp 9830 95
imp 6800 9831
imp 9832 95
imp 6853 1681
imp 9834 95
imp 9835 95
all 9836
imp 9837 95
imp 9838 6885
imp 9839 95
imp 9840 95
imp 1762 9841
imp 9842 95
imp 9843 95
imp 6839 9844
imp 9845 95
imp 5347 2530
* 1604 148
= 9848 1
imp 9849 2530
imp 2539 5365
all 9851
all 9852
imp 9853 2560
imp 9854 95
imp 9855 95
imp 268 9856
imp 9857 95
imp 9858 95
all 9859
imp 9860 95
imp 9861 95
all 9862
imp 9863 95
* 2438 288
= 2572 9865
imp 9866 95
imp 9864 9867
imp 9868 95
imp 9869 95
all 9870
imp 9871 95
imp 9849 95
= 5389 75
imp 9874 95
all 9875
imp 9876 95
imp 9877 95
imp 9873 9878
imp 5388 9879
imp 9880 95
imp 9872 9881
imp 9882 95
imp 9883 95
imp 9850 9884
imp 9885 95
imp 9886 95
imp 9847 9887
imp 9888 95
imp 9846 9889
imp 9833 9890
imp 1646 9891
imp 3924 9892
imp 9810 9893
all 9894
all 9895
all 9896
all 9897
= 253 3369
imp 9899 95
all 9900
imp 9901 95
= 65 3451
imp 9903 95
all 9904
imp 9905 95
= 0 3369
imp 1047 9907
imp 9906 9908
all 9909
imp 9910 95
imp 9902 9911
imp 9912 95
+ 3369 0
= 9914 57
imp 9915 95
all 9916
imp 9917 95
imp 9918 1060
v n19
* 8 9920
s 9921
+ 9922 0
= 9923 294
imp 9924 95
all 9925
imp 9926 95
+ 299 9921
= 148 9928
imp 9929 95
all 9930
imp 9931 95
imp 9932 95
imp 9927 9933
imp 9934 95
imp 287 9935
imp 1431 9936
all 9937
all 9938
imp 9939 1451
imp 9940 95
imp 9941 95
imp 268 9942
imp 9943 95
imp 9944 95
all 9945
imp 9946 95
imp 9947 95
all 9948
imp 9949 95
imp 9950 2470
imp 9951 95
imp 9952 95
all 9953
imp 9954 95
* 3369 0
= 9956 20
imp 9957 95
all 9958
imp 9959 95
imp 9960 95
imp 2430 9961
imp 9902 9962
imp 9963 95
imp 9955 9964
imp 9965 95
imp 9966 95
imp 2437 9967
imp 9968 95
imp 9969 95
imp 9919 9970
imp 9971 95
imp 9918 953
imp 1336 9936
all 9974
all 9975
imp 9976 1505
imp 9977 95
imp 9978 95
imp 268 9979
imp 9980 95
imp 9981 95
all 9982
imp 9983 95
imp 9984 95
all 9985
imp 9986 95
imp 9987 1681
imp 9988 95
imp 9989 95
all 9990
imp 9991 95
= 9956 8
imp 9993 95
all 9994
imp 9995 95
imp 9996 95
imp 1646 9997
imp 9902 9998
imp 9999 95
imp 9992 10000
imp 10001 95
imp 10002 95
imp 1762 10003
imp 10004 95
imp 10005 95
imp 9973 10006
imp 10007 95
imp 9918 2530
imp 2539 9936
all 10010
all 10011
imp 10012 2560
imp 10013 95
imp 10014 95
imp 268 10015
imp 10016 95
imp 10017 95
all 10018
imp 10019 95
imp 10020 95
all 10021
imp 10022 95
imp 10023 2575
imp 10024 95
imp 10025 95
all 10026
imp 10027 95
= 9956 75
imp 10029 95
all 10030
imp 10031 95
imp 10032 95
imp 2581 10033
imp 9902 10034
imp 10035 95
imp 10028 10036
imp 10037 95
imp 10038 95
imp 2534 10039
imp 10040 95
imp 10041 95
imp 10009 10042
imp 10043 95
imp 10008 10044
imp 9972 10045
imp 1646 10046
imp 2430 10047
imp 9913 10048
all 10049
all 10050
all 10051
all 10052
all 10053
spec 2608 612 3270
spec 10054 605 10055
spec 9898 288 10056
spec 9799 133 10057
spec 9712 20 10058
spec 9603 8 10059
spec 9499 0 10060
mp 3361 10061 3270
mp 2827 10062 3270
mp 2430 10063 3270
mp 9438 10064 3270
mp 9245 10065 3270
mp 9306 9422 10066
spec 9267 148 10067
mp 8977 10068 3270
mp 9248 3270 10069
intro 10070
gen 10071
mp 9247 3270 10072
intro 10073
dne 10074
mp 9232 3270 10075
intro 10076
gen 10077
mp 2653 3270 10078
intro 10079
dne 10080
intro 10081
intro 10082
intro 10083
gen 10084
gen 10085
gen 10086
intro 10087
intro 10088
intro 10089
gen 10090
gen 10091
gen 10092
mp 2698 9231 10093
intro 10094
imp 3074 9307
imp 7959 9307
imp 9314 3098
all 10098
all 10099
imp 10100 9335
imp 10101 95
imp 10102 95
imp 268 10103
imp 10104 95
imp 10105 95
all 10106
imp 10107 95
imp 10108 95
all 10109
imp 10110 95
* 0 442
= 10112 3887
imp 10113 95
imp 10111 10114
imp 10115 95
imp 10116 95
all 10117
imp 10118 95
= 3142 442
imp 10120 95
all 10121
imp 10122 95
imp 10123 95
imp 7968 10124
imp 3140 10125
imp 10126 95
imp 10119 10127
imp 10128 95
imp 10129 95
imp 10097 10130
imp 10131 95
imp 10132 95
imp 10096 10133
imp 10134 95
imp 3709 2470
imp 10136 95
imp 10137 95
all 10138
imp 10139 95
imp 2430 7914
imp 3140 10141
imp 10142 95
imp 10140 10143
imp 10144 95
imp 10145 95
imp 2437 10146
imp 10147 95
imp 10148 95
imp 3695 10149
imp 10150 95
imp 3367 9536
imp 7986 9536
imp 9543 3385
all 10154
all 10155
imp 10156 9563
imp 10157 95
imp 10158 95
imp 268 10159
imp 10160 95
imp 10161 95
all 10162
imp 10163 95
imp 10164 95
all 10165
imp 10166 95
* 0 1945
= 10168 4038
imp 10169 95
imp 10167 10170
imp 10171 95
imp 10172 95
all 10173
imp 10174 95
= 3409 1945
imp 10176 95
all 10177
imp 10178 95
imp 10179 95
imp 7995 10180
imp 3408 10181
imp 10182 95
imp 10175 10183
imp 10184 95
imp 10185 95
imp 10153 10186
imp 10187 95
imp 10188 95
imp 10152 10189
imp 10190 95
= 253 57
imp 10192 95
all 10193
imp 10194 95
spec 202 57 3270
= 3445 8
imp 10197 95
all 10198
imp 10199 95
imp 10200 1137
imp 3490 10201
imp 129 1137
imp 1045 10203
all 10204
spec 146 252 3270
spec 10205 783 10206
spec 10202 57 10207
mp 3408 3270 3270
intro 10209
intro 10210
mp 3443 3270 10211
intro 10212
dne 10213
mp 3408 10208 10214
mp 3367 10215 3270
mp 10195 10196 10216
intro 10217
dne 10218
intro 10219
mp 10152 3270 10220
= 1 3887
= 325 4038
imp 10223 95
all 10224
imp 10225 95
spec 5798 3887 5799
* 816 8
= 325 10228
imp 10229 95
all 10230
imp 10231 95
imp 338 10232
imp 4233 10233
spec 345 612 3270
spec 10234 605 10235
mp 4033 10236 6941
= 1 605
imp 10238 95
= 5 612
imp 10240 95
all 10241
imp 10242 95
spec 5745 605 5746
spec 118 605 3270
mp 10243 10244 10245
subst 212 1 605 3270 5754
mp 2818 3270 10247
intro 10248
mp 10239 10246 10249
mp 3882 10237 10250
mp 10226 10227 10251
= 0 4038
refl 3887
law 10254
subst 10253 3887 1 3270 10255
mp 10222 10252 10256
intro 10257
mp 7986 10258 3270
intro 10259
dne 10260
intro 10261
mp 10153 3270 10262
s 1945
+ 10264 0
= 10265 9321
imp 10266 95
all 10267
imp 10268 95
+ 9326 1945
= 20 10270
imp 10271 95
all 10272
imp 10273 95
imp 10274 95
imp 10269 10275
imp 10276 95
imp 10277 95
imp 10100 10278
imp 10279 95
imp 10280 95
imp 268 10281
imp 10282 95
imp 10283 95
all 10284
imp 10285 95
imp 10286 95
all 10287
imp 10288 95
* 65 442
= 10290 3887
imp 10291 95
imp 10289 10292
imp 10293 95
spec 10173 65 3270
= 1296 9549
imp 10296 95
all 10297
imp 10298 95
+ 9554 1294
= 20 10300
imp 10301 95
all 10302
imp 10303 95
imp 10304 95
imp 10299 10305
imp 10306 95
imp 10307 95
imp 10156 10308
imp 10309 95
imp 10310 95
imp 268 10311
imp 10312 95
imp 10313 95
all 10314
imp 10315 95
imp 10316 95
all 10317
imp 10318 95
imp 3810 10319
imp 776 3467
all 10321
all 10322
imp 10323 870
imp 10324 95
imp 10325 95
imp 268 10326
imp 10327 95
imp 10328 95
all 10329
imp 10330 95
imp 10331 95
all 10332
imp 10333 95
+ 2438 605
= 190 10335
imp 10336 95
all 10337
imp 10338 95
imp 10339 3467
all 10340
all 10341
* 605 133
s 10343
+ 10344 0
+ 1389 148
s 10346
* 10347 8
s 10348
= 10345 10349
imp 10350 95
all 10351
imp 10352 95
* 0 10349
+ 10354 10343
= 20 10355
imp 10356 95
all 10357
imp 10358 95
imp 10359 95
imp 10353 10360
imp 10361 95
imp 10362 95
imp 10342 10363
imp 10364 95
imp 10365 95
imp 268 10366
imp 10367 95
imp 10368 95
all 10369
imp 10370 95
imp 10371 95
all 10372
imp 10373 95
imp 10334 10374
all 10375
= 655 3785
imp 10377 95
all 10378
imp 10379 95
+ 3790 148
= 20 10381
imp 10382 95
all 10383
imp 10384 95
imp 10385 95
imp 10380 10386
imp 10387 95
imp 10388 95
imp 6362 10389
imp 10390 95
imp 10391 95
imp 268 10392
imp 10393 95
imp 10394 95
all 10395
imp 10396 95
imp 10397 95
all 10398
imp 10399 95
imp 776 4086
all 10401
all 10402
imp 10403 870
imp 10404 95
imp 10405 95
imp 268 10406
imp 10407 95
imp 10408 95
all 10409
imp 10410 95
imp 10411 95
all 10412
imp 10413 95
+ 3082 605
= 190 10415
imp 10416 95
all 10417
imp 10418 95
imp 10419 4086
all 10420
all 10421
+ 1604 148
s 10423
* 10424 8
s 10425
= 1296 10426
imp 10427 95
all 10428
imp 10429 95
* 0 10426
+ 10431 1294
= 20 10432
imp 10433 95
all 10434
imp 10435 95
imp 10436 95
imp 10430 10437
imp 10438 95
imp 10439 95
imp 10422 10440
imp 10441 95
imp 10442 95
imp 268 10443
imp 10444 95
imp 10445 95
all 10446
imp 10447 95
imp 10448 95
all 10449
imp 10450 95
imp 10414 10451
all 10452
all 10453
imp 8958 10454
imp 776 4833
all 10456
all 10457
imp 10458 870
imp 10459 95
imp 10460 95
imp 268 10461
imp 10462 95
imp 10463 95
all 10464
imp 10465 95
imp 10466 95
all 10467
imp 10468 95
imp 1290 4833
all 10470
all 10471
imp 10472 1314
imp 10473 95
imp 10474 95
imp 268 10475
imp 10476 95
imp 10477 95
all 10478
imp 10479 95
imp 10480 95
all 10481
imp 10482 95
imp 10469 10483
all 10484
all 10485
imp 10334 10486
all 10487
spec 1331 783 3270
spec 10488 288 10489
spec 10455 8 10490
mp 10400 10491 3270
spec 10376 148 10492
spec 10320 0 10493
mp 3709 10494 3270
mp 10289 3270 10495
* 75 1945
= 10497 0
* 8 133
* 10499 1517
* 2338 10499
= 10501 0
* 612 1517
* 783 10499
= 10504 3142
refl 10503
law 10506
subst 10505 1517 605 3270 10507
* 0 10499
= 10501 10509
refl 10500
law 10511
subst 10510 10499 612 3270 10512
subst 10502 10503 3887 10508 10513
* 8 2343
* 0 10515
= 0 10501
* 0 2343
* 8 10518
* 133 148
* 8 10520
* 20 10521
= 10522 0
* 70 2343
* 8 20
* 10525 0
* 8 76
= 10526 10527
spec 92 0 3270
spec 91 8 10529
spec 10528 2343 10530
* 65 2343
* 75 10520
* 0 10520
= 10533 10534
= 76 1517
spec 72 8 3270
spec 10536 0 10537
refl 10532
law 10539
subst 10535 65 70 10538 10540
= 0 10533
* 169 0
* 133 65
= 10543 10544
all 10545
spec 92 8 3270
spec 10546 0 10547
spec 90 2343 10548
subst 10542 10532 10519 10549 10540
subst 10523 10532 10524 10541 10550
subst 10523 10524 10516 10531 10551
* 133 1517
* 8 10553
* 148 10499
* 20 10555
= 10556 76
= 10555 0
* 8 1945
= 10559 65
* 0 148
= 1017 10561
spec 72 133 3270
spec 10562 20 10563
refl 10112
law 10565
subst 10560 442 2343 10564 10566
* 1230 20
* 8 148
* 10569 0
* 8 1017
= 10570 10571
spec 91 133 10529
spec 10572 20 10573
* 347 20
* 1955 133
= 10576 1230
spec 10562 0 10563
refl 10575
law 10579
subst 10577 347 1230 10578 10580
= 0 10576
* 1955 0
* 148 65
= 10583 10584
* 2142 0
* 288 65
= 10586 10587
all 10588
spec 92 133 3270
spec 10589 0 10590
spec 10585 20 10591
subst 10582 10575 10553 10592 10580
subst 10558 10575 10568 10581 10593
subst 10558 10568 10112 10574 10594
subst 10558 10112 10518 10567 10595
refl 10554
law 10597
subst 10557 10553 10518 10596 10598
* 2338 0
* 20 1017
= 10600 10601
spec 10546 133 10547
spec 10602 1517 10603
subst 10502 10554 10519 10599 10604
subst 10502 10519 10516 10552 10605
subst 10517 10500 10516 10606 10512
* 70 442
* 10525 1945
= 10609 10526
refl 10608
law 10611
subst 10610 442 2343 10564 10612
= 10497 10168
refl 10290
law 10615
subst 10614 65 70 10538 10616
subst 10498 10608 10524 10613 10617
subst 10498 10524 10516 10531 10618
subst 10498 10516 10500 10607 10619
subst 10498 10500 3887 10514 10620
mp 10291 10496 10621
intro 10622
mp 10294 10295 10623
intro 10624
mp 10175 3270 10625
= 3409 148
imp 10627 95
all 10628
imp 10629 95
imp 10630 95
= 3491 288
imp 10632 95
all 10633
imp 10634 95
imp 10635 95
= 3491 2142
imp 10637 95
all 10638
imp 10639 95
imp 10640 95
imp 3496 10641
imp 10636 10642
imp 4061 10643
imp 4118 9694
imp 9630 10645
imp 4810 10646
all 10647
spec 2412 783 3270
spec 10648 133 10649
spec 10644 20 10650
mp 3444 10651 3270
imp 2789 2429
= 10561 783
imp 10654 95
imp 8958 10655
imp 10656 95
imp 10657 95
all 10658
imp 10659 95
imp 2798 10631
imp 3408 10661
imp 10662 95
imp 10660 10663
imp 10664 95
imp 10665 95
imp 10653 10666
imp 10667 95
imp 10668 95
imp 8946 10669
imp 10670 95
imp 3449 2818
imp 4506 3467
all 10673
all 10674
imp 10675 4526
imp 10676 95
imp 10677 95
imp 268 10678
imp 10679 95
imp 10680 95
all 10681
imp 10682 95
imp 10683 95
all 10684
imp 10685 95
imp 10686 3131
imp 10687 95
imp 10688 95
all 10689
imp 10690 95
imp 10691 9044
imp 10692 95
imp 10693 95
imp 6476 10694
imp 10695 95
imp 10696 95
imp 10672 10697
imp 10698 95
imp 10699 9043
imp 4193 3586
imp 10701 95
imp 10702 95
all 10703
imp 10704 95
imp 10705 9093
imp 10706 95
imp 10707 95
imp 5142 10708
imp 10709 95
imp 10710 95
imp 4178 10711
imp 10712 95
imp 10713 9092
all 10714
imp 4873 4864
all 10716
all 10717
spec 1557 783 3270
spec 10718 612 10719
spec 10715 288 10720
spec 10700 133 10721
mp 10671 10722 3270
mp 3408 10723 10214
mp 2798 10724 3270
mp 10631 10652 10725
imp 3810 7611
imp 10727 95
imp 10728 95
all 10729
imp 10730 95
imp 2827 7663
imp 3408 10732
imp 10733 95
imp 10731 10734
imp 10735 95
imp 10736 95
imp 7856 10737
imp 10738 95
imp 10739 95
imp 3773 10740
imp 10741 95
imp 3916 2792
imp 10743 95
imp 10744 95
all 10745
imp 10746 95
imp 10747 3967
imp 10748 95
imp 10749 95
imp 10653 10750
imp 10751 95
imp 10752 95
imp 3900 10753
imp 10754 95
imp 10755 3966
imp 4193 3131
imp 10757 95
imp 10758 95
all 10759
imp 10760 95
imp 10761 4161
imp 10762 95
imp 10763 95
imp 4301 10764
imp 10765 95
imp 10766 95
imp 4178 10767
imp 10768 95
imp 10769 4160
all 10770
spec 10718 605 10719
spec 10771 148 10772
spec 10756 20 10773
mp 10742 10774 3270
mp 3408 10775 10214
mp 2827 10776 3270
mp 7663 10726 10777
intro 10778
intro 10779
mp 10182 10626 10780
intro 10781
mp 10185 10263 10782
intro 10783
mp 10188 10221 10784
intro 10785
intro 10786
mp 2469 3270 3270
intro 10788
intro 10789
mp 10136 3270 10790
intro 10791
dne 10792
mp 2469 10787 10793
intro 10794
mp 3709 3270 3270
intro 10796
intro 10797
mp 10136 3270 10798
intro 10799
dne 10800
mp 3709 10795 10801
intro 10802
mp 10137 10803 3270
mp 10191 3270 10804
intro 10805
gen 10806
mp 10139 3270 10807
intro 10808
dne 10809
intro 10810
mp 10142 3270 3270
intro 10812
intro 10813
mp 10144 3270 10814
intro 10815
dne 10816
mp 10142 10811 10817
intro 10818
mp 10140 3270 3270
intro 10820
intro 10821
mp 10144 3270 10822
intro 10823
dne 10824
mp 10140 10819 10825
intro 10826
mp 10145 3270 3270
intro 10828
intro 10829
mp 10147 3270 10830
intro 10831
dne 10832
mp 10145 10827 10833
intro 10834
mp 2437 3270 3270
intro 10836
intro 10837
mp 10147 3270 10838
intro 10839
dne 10840
mp 2437 10835 10841
intro 10842
mp 10148 3270 3270
intro 10844
intro 10845
mp 10150 3270 10846
intro 10847
dne 10848
mp 10148 10843 10849
intro 10850
mp 3695 3270 3270
intro 10852
intro 10853
mp 10150 3270 10854
intro 10855
dne 10856
mp 3695 10851 10857
intro 10858
mp 10151 10859 3270
intro 10860
mp 2471 3270 10790
intro 10862
dne 10863
mp 2469 10861 10864
intro 10865
mp 2468 3270 3270
intro 10867
intro 10868
mp 2471 3270 10869
intro 10870
dne 10871
mp 2468 10866 10872
intro 10873
mp 2472 10874 3270
mp 10135 3270 10875
intro 10876
gen 10877
mp 2474 3270 10878
intro 10879
dne 10880
intro 10881
mp 2483 3270 3270
intro 10883
intro 10884
mp 2485 3270 10885
intro 10886
dne 10887
mp 2483 10882 10888
intro 10889
mp 2475 3270 3270
intro 10891
intro 10892
mp 2485 3270 10893
intro 10894
dne 10895
mp 2475 10890 10896
intro 10897
mp 2486 3270 3270
intro 10899
intro 10900
mp 2488 3270 10901
intro 10902
dne 10903
mp 2486 10898 10904
intro 10905
mp 2488 3270 10838
intro 10907
dne 10908
mp 2437 10906 10909
intro 10910
mp 2489 3270 3270
intro 10912
intro 10913
mp 2491 3270 10914
intro 10915
dne 10916
mp 2489 10911 10917
intro 10918
mp 2436 3270 3270
intro 10920
intro 10921
mp 2491 3270 10922
intro 10923
dne 10924
mp 2436 10919 10925
intro 10926
mp 2492 10927 3270
intro 10928
intro 10929
intro 10930
intro 10931
intro 10932
gen 10933
gen 10934
gen 10935
gen 10936
gen 10937
gen 10938
gen 10939
mp 2609 10095 10940
intro 10941
imp 355 1107
imp 1107 355
imp 10944 95
imp 10943 10945
imp 590 2378
all 10947
imp 461 1046
imp 377 10949
all 10950
= 65 167
imp 10952 95
all 10953
imp 10954 95
imp 10955 377
imp 377 10955
imp 10957 95
imp 10956 10958
imp 10959 95
imp 10951 10960
all 10961
spec 2404 8 3270
spec 10962 0 10963
spec 2402 20 10964
mp 1924 3270 3270
intro 10966
intro 10967
mp 1926 3270 10968
intro 10969
dne 10970
spec 1923 0 10971
mp 590 10972 3270
mp 1047 10973 3270
subst 590 0 133 10974 3270
mp 2199 3270 10975
intro 10976
dne 10977
intro 10978
intro 10979
gen 10980
mp 10948 10965 10981
mp 10943 3270 3270
intro 10983
intro 10984
mp 10946 10982 10985
intro 10986
dne 10987
mp 355 10988 3270
mp 1107 3270 10989
intro 10990
intro 10991
intro 10992
intro 10993
gen 10994
gen 10995
gen 10996
mp 2413 10942 10997
intro 10998
imp 2347 377
imp 377 2347
imp 11001 95
imp 11000 11002
= 65 10520
imp 11004 95
all 11005
imp 11006 95
imp 11007 509
imp 509 11007
imp 11009 95
imp 11008 11010
imp 11011 95
imp 10951 11012
imp 10955 590
imp 590 10955
imp 11015 95
imp 11014 11016
imp 11017 95
imp 2380 11018
all 11019
spec 2392 8 3270
spec 11020 20 11021
spec 11013 0 11022
mp 2396 11023 3270
mp 11000 3270 3270
intro 11025
intro 11026
mp 11003 11024 11027
intro 11028
dne 11029
= 347 1230
spec 72 20 3270
spec 11031 8 11032
subst 1154 75 10525 11033 3270
mp 2347 11030 11034
intro 11035
mp 2397 3270 11036
= 0 442
refl 75
law 11039
subst 11038 75 10525 11033 11040
= 76 169
imp 11042 95
all 11043
imp 11044 95
imp 5809 11045
spec 358 0 3270
spec 357 8 11047
spec 11046 20 11048
mp 377 11049 3270
subst 1154 10525 75 11041 11050
intro 11051
mp 2398 11037 11052
intro 11053
intro 11054
gen 11055
gen 11056
gen 11057
mp 2405 10999 11058
intro 11059
* 20 57
spec 59 20 3270
= 65 169
imp 11063 95
all 11064
imp 11065 95
imp 509 1858
imp 377 11067
all 11068
imp 11069 95
imp 2365 11070
imp 11071 95
imp 11072 95
imp 103 11073
imp 11074 95
= 61 133
imp 11076 95
all 11077
imp 11078 95
imp 590 1858
imp 509 11080
all 11081
imp 11082 95
imp 11079 11083
imp 11084 95
imp 11085 95
imp 2365 11086
imp 11087 95
= 65 1945
imp 11089 95
all 11090
imp 11091 95
* 148 57
= 65 11093
imp 11094 95
all 11095
imp 11096 95
imp 11092 11097
imp 10955 11098
imp 11088 11099
= 61 148
imp 11101 95
all 11102
imp 11103 95
imp 461 1858
imp 590 11105
all 11106
imp 11107 95
imp 11104 11108
imp 11109 95
imp 11110 95
imp 11079 11111
imp 11112 95
= 65 11061
imp 11114 95
all 11115
imp 11116 95
imp 2342 11117
imp 2347 11118
imp 11113 11119
all 11120
imp 2323 590
imp 461 11122
all 11123
imp 11124 95
imp 2315 11125
imp 11126 95
imp 11127 95
imp 2319 11128
imp 11129 95
imp 2337 2347
imp 2342 11131
imp 11130 11132
all 11133
all 11134
spec 2354 0 3270
spec 2353 8 11136
spec 11135 57 11137
spec 11121 20 11138
spec 11100 0 11139
spec 2376 0 3270
spec 2375 8 11141
mp 2380 11142 3270
mp 11075 11140 11143
= 1517 76
spec 11064 20 3270
= 0 169
spec 11031 0 11032
refl 76
law 11149
subst 11147 76 1517 11148 11150
mp 11145 11146 11151
intro 11152
mp 11066 11144 11153
mp 2384 11154 3270
subst 1154 11061 20 11062 11155
intro 11156
mp 2385 3270 11157
= 76 148
imp 11159 95
all 11160
imp 11161 95
= 76 1955
imp 11163 95
all 11164
imp 11165 95
imp 11162 11166
spec 357 20 11047
spec 11167 8 11168
mp 509 11169 3270
intro 11170
mp 2386 11158 11171
intro 11172
intro 11173
gen 11174
gen 11175
gen 11176
mp 2393 11060 11177
intro 11178
spec 103 8 3270
mp 2365 3270 11180
spec 103 0 3270
mp 103 3270 11182
spec 2357 0 3270
spec 2356 57 11184
spec 10947 0 3270
mp 509 11186 3270
mp 377 11187 3270
mp 1046 11185 11188
intro 11189
intro 11190
gen 11191
mp 2368 11183 11192
intro 11193
mp 2371 11181 11194
intro 11195
intro 11196
gen 11197
gen 11198
mp 2377 11179 11199
intro 11200
gen 5948
gen 11202
mp 2358 11201 11203
intro 11204
* 133 605
= 65 11206
imp 11207 95
all 11208
imp 11209 95
= 65 890
imp 11211 95
all 11212
imp 11213 95
* 148 612
= 65 11215
imp 11216 95
all 11217
imp 11218 95
* 148 605
= 65 11220
imp 11221 95
all 11222
imp 11223 95
imp 11224 377
imp 11219 11225
all 11226
imp 11227 95
imp 11214 11228
imp 11229 95
imp 11230 95
imp 11210 11231
imp 11232 95
imp 11233 95
all 11234
* 288 783
= 65 11236
imp 11237 95
all 11238
imp 11239 95
imp 11240 2094
all 11241
imp 11242 95
imp 377 11243
imp 11244 95
imp 11245 95
imp 11219 11246
imp 11247 95
imp 11248 95
all 11249
imp 11250 95
spec 2306 10569 3270
spec 11251 10499 11252
= 76 10520
imp 11254 95
all 11255
imp 11256 95
= 347 890
imp 11258 95
all 11259
imp 11260 95
= 347 11206
imp 11262 95
all 11263
imp 11264 95
mp 11230 3270 3270
intro 11266
intro 11267
mp 11232 3270 11268
intro 11269
dne 11270
mp 11227 3270 3270
intro 11272
intro 11273
mp 11229 11271 11274
intro 11275
dne 11276
spec 11226 20 11277
= 2333 2333
spec 11263 288 3270
refl 2333
law 11281
mp 11279 11280 11282
intro 11283
mp 11265 11278 11284
= 2338 2338
spec 11259 148 3270
refl 2338
law 11288
mp 11286 11287 11289
intro 11290
mp 11261 11285 11291
= 347 6265
imp 11293 95
all 11294
imp 11295 95
= 76 6265
imp 11297 95
all 11298
imp 11299 95
imp 1107 1021
imp 2199 11301
imp 1154 1426
imp 1528 11303
all 11304
spec 1158 20 3270
spec 11305 8 11306
spec 11302 10520 11307
= 347 11220
imp 11309 95
all 11310
imp 11311 95
= 347 11215
imp 11313 95
all 11314
imp 11315 95
* 288 612
= 65 11317
imp 11318 95
all 11319
imp 11320 95
imp 11321 509
imp 11240 11322
= 76 11220
imp 11324 95
all 11325
imp 11326 95
all 11323
imp 11328 95
imp 11327 11329
= 76 11215
imp 11331 95
all 11332
imp 11333 95
imp 11330 95
imp 11335 95
imp 11334 11336
mp 11335 3270 3270
intro 11338
intro 11339
mp 11337 3270 11340
intro 11341
dne 11342
mp 11328 3270 3270
intro 11344
intro 11345
mp 11330 11343 11346
intro 11347
dne 11348
spec 11323 20 11349
mp 11316 11350 3270
mp 11312 11351 3270
mp 351 11308 11352
= 65 6283
imp 11354 95
all 11355
imp 11356 95
* 288 20
* 11358 0
= 11359 2142
imp 11360 95
all 11361
imp 11362 95
imp 1154 11363
* 605 20
* 11365 0
* 605 8
= 11366 11367
imp 11368 95
all 11369
imp 11370 95
imp 1154 11371
all 11372
spec 2310 133 3270
spec 11373 0 11374
spec 11364 148 11375
imp 2702 2323
imp 2421 11377
= 1422 605
imp 11379 95
all 11380
imp 11381 95
all 11378
imp 11383 95
imp 11382 11384
= 1422 612
imp 11386 95
all 11387
imp 11388 95
imp 11385 95
imp 11390 95
imp 11389 11391
mp 11390 3270 3270
intro 11393
intro 11394
mp 11392 3270 11395
intro 11396
dne 11397
mp 11383 3270 3270
intro 11399
intro 11400
mp 11385 11398 11401
intro 11402
dne 11403
spec 11378 0 11404
= 10583 11215
imp 11406 95
all 11407
imp 11408 95
imp 11363 1154
imp 1646 11410
imp 11371 1154
imp 2430 11412
all 11413
spec 1383 133 3270
spec 11414 0 11415
spec 11411 605 11416
mp 1103 11417 3270
= 0 1955
refl 347
law 11420
subst 11419 347 8 3270 11421
mp 11334 3270 3270
intro 11423
intro 11424
mp 11337 3270 11425
intro 11426
dne 11427
subst 11240 8 347 11422 11428
mp 11409 11418 11429
mp 2702 11405 11430
= 10583 11220
imp 11432 95
all 11433
imp 11434 95
spec 11411 288 11416
mp 1103 11436 3270
mp 11327 3270 3270
intro 11438
intro 11439
mp 11330 11343 11440
intro 11441
dne 11442
subst 11321 8 347 11422 11443
mp 11435 11437 11444
mp 2323 11431 11445
mp 461 11376 11446
subst 11357 347 8 3270 11447
mp 11300 11353 11448
mp 11296 3270 11449
intro 11450
gen 11451
mp 1106 11292 11452
intro 11453
dne 11454
mp 11257 3270 11455
intro 11456
gen 11457
mp 11235 11253 11458
intro 11459
dne 11460
mp 2347 3270 11461
intro 11462
= 1230 1
subst 11464 1 8 6947 6035
refl 10525
law 11466
subst 3015 10525 1 11465 11467
spec 108 0 3270
subst 1154 1 10525 11468 11469
mp 2347 3270 11470
intro 11471
mp 2610 11463 11472
intro 11473
dne 11474
intro 11475
intro 11476
intro 11477
gen 11478
gen 11479
gen 11480
gen 11481
gen 11482
mp 2355 11205 11483
intro 11484
* 1945 0
= 11486 167
imp 11487 95
all 11488
imp 11489 95
spec 11488 0 3270
* 1945 8
= 11492 0
* 133 76
* 148 169
= 11495 1017
refl 11494
law 11497
subst 11496 76 8 3270 11498
= 0 11495
= 11495 0
subst 11496 76 1517 11148 11498
subst 11501 10553 10518 10596 11502
subst 11500 11494 10518 11503 11498
* 2343 0
* 10520 8
= 11506 0
* 20 1230
* 133 10569
= 11509 0
* 1517 133
* 10499 0
* 8 347
= 11512 11513
spec 91 20 10529
spec 11514 133 11515
* 76 133
* 169 148
= 11518 10561
refl 11517
law 11520
subst 11519 76 1517 11148 11521
= 0 11518
all 10585
spec 92 20 3270
spec 11524 0 11525
spec 10545 133 11526
subst 11523 11517 11508 11527 11521
subst 11510 11517 11511 11522 11528
subst 11510 11511 10518 11516 11529
* 20 347
* 133 1955
= 11532 347
refl 11531
law 11534
subst 11533 347 1230 10578 11535
* 10520 0
* 133 1017
= 11537 11538
spec 11524 133 11525
spec 11539 0 11540
subst 11507 11531 11508 11536 11541
subst 11507 11508 10518 11530 11542
= 11492 70
refl 1375
law 11545
subst 11544 442 2343 10564 11546
subst 11493 11505 10518 11543 11547
subst 11493 10518 11494 11504 11548
subst 11493 11494 169 11499 11549
mp 1376 11491 11550
intro 11551
mp 11490 3270 11552
intro 11553
gen 11554
mp 1153 3270 11555
intro 11556
dne 11557
intro 11558
gen 11559
gen 11560
gen 11561
mp 2311 11485 11562
intro 11563
= 28 20
imp 11565 95
all 11566
imp 11567 95
= 134 133
imp 11569 95
all 11570
imp 11571 95
imp 461 2094
all 11573
imp 11574 95
imp 377 11575
imp 11576 95
imp 11577 95
imp 590 11578
imp 11579 95
imp 11580 95
all 11581
imp 11582 95
imp 11572 11583
imp 3863 2301
all 11585
spec 2304 8 3270
spec 11586 8 11587
spec 11584 0 11588
spec 113 8 3270
mp 11568 11589 11590
gen 11591
gen 11592
mp 2307 11564 11593
intro 11594
= 28 392
imp 11596 95
all 11597
imp 11598 95
imp 11599 2301
all 11600
all 11601
imp 2304 11602
all 11603
imp 3062 2301
all 11605
all 11606
ind 2304
imp 509 2039
all 11609
imp 11610 95
imp 98 11611
imp 11612 95
imp 11613 95
imp 377 11614
imp 11615 95
spec 2299 0 3270
= 76 20
imp 11618 95
all 11619
imp 11620 95
imp 509 509
imp 377 11622
all 11623
imp 11624 95
imp 11621 11625
imp 11626 95
imp 11627 95
imp 1154 11628
imp 11629 95
mp 3062 8607 3270
subst 1048 8 1 11631 5939
spec 2047 0 3270
subst 11630 1 8 11632 11633
mp 11616 11617 11634
intro 11635
intro 11636
gen 11637
gen 11638
mp 11607 11608 11639
imp 953 1138
= 2059 20
imp 11642 95
all 11643
imp 11644 95
imp 11645 95
imp 516 11646
imp 11647 95
imp 586 11648
imp 11649 95
imp 11641 11650
imp 11651 95
imp 11652 95
all 11653
spec 2092 0 3270
spec 2091 8 11655
imp 2292 95
all 11657
imp 11658 95
imp 2225 95
all 11660
imp 4009 2301
= 28 605
imp 11663 95
all 11664
imp 11665 95
imp 11666 2301
all 11667
spec 11668 0 3270
spec 11662 20 11669
= 10 654
imp 11671 95
all 11672
imp 11673 95
spec 361 0 3270
spec 360 133 11675
= 134 654
imp 11677 95
all 11678
imp 11679 95
imp 728 207
imp 2272 11681
= 758 20
imp 11683 95
all 11684
imp 11685 95
= 758 8
imp 11687 95
all 11688
imp 11689 95
imp 129 11690
imp 11686 11691
all 11692
spec 146 214 3270
spec 11693 20 11694
spec 11682 392 11695
mp 11649 3270 3270
intro 11697
intro 11698
mp 11651 3270 11699
intro 11700
dne 11701
= 1 20
imp 11703 95
spec 5745 20 5746
spec 118 20 3270
mp 5105 11705 11706
subst 212 1 20 3270 5754
mp 953 3270 11708
intro 11709
mp 11704 11707 11710
mp 586 11702 11711
mp 516 3270 3270
intro 11713
intro 11714
mp 11647 11712 11715
intro 11716
dne 11717
mp 516 11696 11718
mp 11680 11719 3270
mp 11674 11676 11720
mp 457 11670 11721
imp 2323 2209
all 11723
imp 11724 95
imp 590 11725
imp 11726 95
imp 11727 95
imp 461 11728
imp 11729 95
imp 11730 95
all 11731
imp 11732 95
spec 11731 0 3270
= 20 133
imp 1602 11735
+ 1422 133
= 11737 148
imp 11738 95
all 11739
imp 11740 95
imp 11741 95
imp 1944 11742
imp 11743 95
imp 3737 11744
imp 11745 95
imp 11736 11746
imp 11747 95
imp 2323 377
imp 590 11749
all 11750
imp 11751 95
imp 461 11752
imp 11753 95
imp 11754 95
imp 509 11755
imp 11756 95
imp 11757 11730
imp 11748 11758
= 8 148
imp 2429 11760
+ 1647 20
= 11762 288
imp 11763 95
all 11764
imp 11765 95
imp 11766 95
imp 776 11767
imp 11768 95
imp 2771 11769
imp 11770 95
imp 11761 11771
imp 11772 95
imp 2702 377
imp 509 11774
all 11775
imp 11776 95
imp 2323 11777
imp 11778 95
imp 11779 95
imp 377 11780
imp 11781 95
imp 2702 11749
all 11783
imp 11784 95
imp 461 11785
imp 11786 95
imp 11787 95
imp 2323 11788
imp 11789 95
imp 11782 11790
imp 11773 11791
all 11792
imp 2818 2267
+ 2476 20
= 11795 133
imp 11796 95
all 11797
imp 11798 95
imp 11799 95
imp 958 11800
imp 11801 95
imp 3882 11802
imp 11803 95
imp 11794 11804
imp 11805 95
imp 2421 377
imp 509 11807
all 11808
imp 11809 95
imp 2702 11810
imp 11811 95
imp 11812 95
imp 377 11813
imp 11814 95
imp 2421 2103
all 11816
imp 11817 95
imp 509 11818
imp 11819 95
imp 11820 95
imp 2702 11821
imp 11822 95
imp 11815 11823
imp 11806 11824
all 11825
all 11826
spec 2297 133 3270
spec 11827 20 11828
spec 11793 8 11829
spec 11759 0 11830
mp 2284 11831 3270
mp 2225 11832 3270
mp 2292 11734 11833
intro 11834
mp 11733 3270 11835
intro 11836
gen 11837
mp 11661 11722 11838
intro 11839
dne 11840
mp 11659 3270 11841
intro 11842
gen 11843
mp 11654 11656 11844
intro 11845
dne 11846
mp 2301 3270 11847
intro 11848
subst 11630 1 8 6947 11633
mp 11616 11617 11850
intro 11851
mp 2301 3270 11852
intro 11853
mp 2610 11849 11854
intro 11855
dne 11856
intro 11857
gen 11858
gen 11859
intro 11860
gen 11861
mp 11604 11640 11862
mp 2305 11595 11863
intro 11864
imp 461 11749
all 11866
imp 11867 95
imp 461 11868
imp 11869 95
imp 11870 95
imp 590 11871
imp 11872 95
imp 11873 11730
imp 2323 2094
all 11875
imp 11876 95
imp 377 11877
imp 11878 95
imp 11879 95
imp 461 11880
imp 11881 95
imp 509 11749
all 11883
imp 11884 95
imp 461 11885
imp 11886 95
imp 11887 95
imp 377 11888
imp 11889 95
imp 11882 11890
all 11891
spec 2114 20 3270
spec 11892 133 11893
spec 11874 0 11894
+ 148 1422
= 2152 11896
imp 11897 95
all 11898
imp 11899 95
imp 11900 95
all 11901
imp 11902 95
+ 148 11367
+ 288 1647
= 11904 11905
imp 11906 95
all 11907
imp 11908 95
imp 11909 95
all 11910
imp 11911 95
imp 11757 11873
imp 11912 11913
+ 288 5191
+ 133 2476
= 11915 11916
imp 11917 95
all 11918
imp 11919 95
imp 11920 95
all 11921
imp 11922 95
imp 461 11774
all 11924
imp 11925 95
imp 2323 11926
imp 11927 95
imp 11928 95
imp 590 11929
imp 11930 95
imp 11931 11782
imp 11923 11932
all 11933
+ 148 8383
+ 133 3142
= 11935 11936
imp 11937 95
all 11938
imp 11939 95
imp 11940 95
all 11941
imp 11942 95
imp 590 11807
all 11944
imp 11945 95
imp 2702 11946
imp 11947 95
imp 11948 95
imp 509 11949
imp 11950 95
imp 11951 11815
imp 11943 11952
all 11953
all 11954
spec 2230 133 3270
spec 11955 8 11956
spec 11934 20 11957
spec 11914 0 11958
imp 1602 1754
+ 1422 8
= 11961 148
imp 11962 95
all 11963
imp 11964 95
imp 11965 95
imp 1954 11966
imp 11967 95
imp 3737 11968
imp 11969 95
imp 11960 11970
imp 11971 95
+ 20 11367
= 11973 11905
imp 11974 95
all 11975
imp 11976 95
imp 11977 95
all 11978
imp 11979 95
imp 11972 11980
imp 951 1921
= 2077 288
imp 11983 95
all 11984
imp 11985 95
imp 11986 95
imp 472 11987
imp 11988 95
imp 334 11989
imp 11990 95
imp 11982 11991
imp 11992 95
+ 605 347
= 2130 11994
imp 11995 95
all 11996
imp 11997 95
imp 11998 95
all 11999
imp 12000 95
imp 11993 12001
all 12002
spec 2265 20 3270
spec 12003 133 12004
spec 11981 8 12005
mp 2284 12006 3270
mp 11903 11959 12007
mp 2225 12008 3270
mp 2217 11895 12009
intro 12010
intro 12011
gen 12012
gen 12013
gen 12014
gen 12015
mp 2298 11865 12016
intro 12017
imp 2001 95
all 12019
= 2008 288
imp 12021 95
imp 516 12022
imp 12023 95
imp 12024 95
all 12025
imp 12026 95
imp 334 12027
imp 12028 95
imp 2232 12029
imp 12030 95
imp 12031 95
all 12032
imp 12033 95
spec 2240 20 3270
spec 12034 8 12035
+ 288 1017
= 2174 12037
imp 12038 95
all 12039
imp 12040 95
imp 12041 95
all 12042
imp 12043 95
spec 12042 0 3270
+ 8 76
+ 133 8772
= 12046 12047
spec 2257 1 3270
= 2130 0
+ 169 20
= 12051 0
* 133 1
+ 148 12053
= 0 12054
= 12054 0
add0 133
law 12057
= 12054 149
mul0 20
law 12060
refl 12047
law 12062
subst 12059 8772 1 12061 12063
subst 12056 7149 133 12058 12064
subst 12055 12047 133 12065 12063
= 8 133
imp 953 12067
+ 347 20
= 12069 148
imp 12070 95
all 12071
imp 12072 95
imp 12073 95
imp 833 12074
imp 12075 95
imp 586 12076
imp 12077 95
imp 12068 12078
imp 12079 95
= 168 288
imp 12081 95
imp 1954 12082
imp 12083 95
imp 12084 95
all 12085
imp 12086 95
imp 453 12087
imp 12088 95
imp 1061 12089
imp 12090 95
imp 1060 1921
+ 1017 8
= 12093 288
imp 12094 95
all 12095
imp 12096 95
imp 12097 95
imp 1976 12098
imp 12099 95
imp 453 12100
imp 12101 95
imp 12092 12102
imp 12103 95
imp 12104 1991
imp 12091 12105
+ 11358 0
= 12107 605
imp 12108 95
imp 3741 12109
imp 12110 95
imp 12111 95
all 12112
imp 12113 95
imp 3737 12114
imp 12115 95
imp 1665 12116
imp 12117 95
imp 1602 2983
= 11961 605
imp 12120 95
all 12121
imp 12122 95
imp 12123 95
imp 1954 12124
imp 12125 95
imp 3737 12126
imp 12127 95
imp 12119 12128
imp 12129 95
imp 12130 1957
imp 12118 12131
all 12132
= 1977 612
imp 12134 95
imp 1976 12135
imp 12136 95
imp 12137 95
all 12138
imp 12139 95
imp 586 12140
imp 12141 95
imp 954 12142
imp 12143 95
imp 953 2703
= 2059 612
imp 12146 95
all 12147
imp 12148 95
imp 12149 95
imp 516 12150
imp 12151 95
imp 586 12152
imp 12153 95
imp 12145 12154
imp 12155 95
= 2008 605
imp 12156 12157
imp 12144 12158
all 12159
all 12160
spec 2253 133 3270
spec 12161 20 12162
spec 12133 0 12163
spec 12106 8 12164
mp 2001 12165 3270
mp 12080 12166 3270
subst 12052 133 12047 12066 12167
+ 1517 8
= 0 12051
= 12051 45
refl 2077
law 12172
subst 12171 76 1517 11148 12173
subst 12170 2077 12169 12174 12173
+ 8 1517
spec 8479 1517 8480
= 2130 28
refl 12046
law 12179
subst 12178 76 1517 11148 12180
subst 12050 12176 12169 12177 12181
subst 12050 12169 2077 12175 12182
subst 12050 2077 12047 12168 12183
mp 12048 12049 12184
intro 12185
mp 2259 12045 12186
intro 12187
mp 12044 3270 12188
intro 12189
gen 12190
mp 12020 12036 12191
intro 12192
dne 12193
intro 12194
gen 12195
gen 12196
gen 12197
mp 2266 12018 12198
intro 12199
= 3193 288
imp 12201 95
imp 1954 12202
imp 12203 95
imp 12204 95
all 12205
imp 12206 95
imp 453 12207
imp 12208 95
imp 1489 12209
imp 12210 95
imp 12104 1981
imp 12211 12212
imp 453 12213
imp 12130 1960
imp 12118 12215
imp 3737 12216
all 12217
imp 12157 95
imp 516 12219
imp 12220 95
imp 12156 12221
imp 12144 12222
imp 586 12223
all 12224
all 12225
spec 2247 133 3270
spec 12226 20 12227
spec 12218 8 12228
spec 12214 0 12229
mp 586 12230 11711
mp 1988 12231 3270
mp 2070 12232 3270
mp 2009 3270 3270
intro 12234
intro 12235
mp 2011 12233 12236
intro 12237
dne 12238
mp 2009 3270 12239
intro 12240
= 538 0
mp 2058 3270 3270
intro 12243
intro 12244
mp 2069 3270 12245
intro 12246
dne 12247
mp 953 12248 3270
= 538 16
= 442 0
* 1 8
spec 55 8 3270
= 442 1517
subst 12254 20 1 3270 11040
subst 12251 12252 1 12253 12255
refl 2008
law 12257
subst 12250 75 1 12256 12258
subst 12242 5 0 5699 12259
subst 12242 0 133 12249 12260
mp 2009 3270 12261
intro 12262
mp 1016 12241 12263
intro 12264
dne 12265
intro 12266
intro 12267
gen 12268
gen 12269
gen 12270
gen 12271
mp 2254 12200 12272
intro 12273
mp 1985 3270 3270
intro 12275
intro 12276
mp 1987 3270 12277
intro 12278
dne 12279
mp 586 12280 3270
= 538 148
imp 12282 95
imp 2272 12283
imp 12284 95
= 2273 288
imp 12286 95
all 12287
imp 12288 95
imp 12289 95
imp 2272 12290
imp 12291 95
imp 1944 12287
imp 12293 95
= 3742 605
imp 12295 95
imp 3741 12296
imp 12297 95
imp 2267 95
imp 4710 12299
+ 1945 8
= 12301 288
imp 12302 95
imp 604 12303
imp 12304 95
= 758 605
imp 12306 95
all 12307
imp 12308 95
+ 2532 20
= 12310 605
imp 12311 95
imp 12309 12312
imp 12313 95
+ 2142 0
= 12315 605
imp 12316 95
imp 3741 12317
imp 12318 95
imp 7604 1962
imp 12320 95
imp 12319 12321
imp 12314 12322
= 655 612
imp 12324 95
all 12325
imp 12326 95
+ 2573 133
= 12328 612
imp 12329 95
imp 12327 12330
imp 12331 95
+ 11367 0
= 12333 612
imp 12334 95
imp 2775 12335
imp 12336 95
= 288 8
imp 4710 95
imp 12338 12339
imp 12340 95
imp 12337 12341
imp 12332 12342
all 12343
= 758 783
imp 12345 95
all 12346
imp 12347 95
+ 3887 20
= 12349 783
imp 12350 95
imp 12348 12351
imp 12352 95
= 605 8
imp 12354 1962
imp 12355 95
imp 8372 12356
imp 12353 12357
all 12358
all 12359
= 758 816
imp 12361 95
all 12362
imp 12363 95
* 783 133
+ 12365 20
= 12366 816
imp 12367 95
imp 12364 12368
imp 12369 95
= 8384 816
imp 12371 95
imp 4037 12372
imp 12373 95
imp 12374 1964
imp 12370 12375
all 12376
all 12377
all 12378
= 1946 1389
imp 12380 95
imp 1944 12381
imp 12382 95
= 1956 1389
imp 12384 95
imp 1954 12385
imp 12386 95
imp 12387 1964
imp 12383 12388
all 12389
all 12390
all 12391
all 12392
spec 1971 288 3270
spec 12393 148 12394
spec 12379 133 12395
spec 12360 8 12396
spec 12344 0 12397
spec 12323 20 12398
mp 12305 12399 3270
mp 12294 12400 3270
mp 2267 3270 3270
intro 12402
intro 12403
mp 12300 12401 12404
intro 12405
dne 12406
subst 12298 8 20 12407 3270
intro 12408
mp 1944 3270 3270
mp 12286 12410 3270
intro 12411
mp 12294 12409 12412
mp 1950 3270 12413
intro 12414
gen 12415
mp 12288 3270 12416
intro 12417
dne 12418
intro 12419
mp 12289 3270 3270
intro 12421
intro 12422
mp 12291 3270 12423
intro 12424
dne 12425
mp 12289 12420 12426
intro 12427
mp 2272 3270 3270
intro 12429
intro 12430
mp 12291 3270 12431
intro 12432
dne 12433
mp 2272 12428 12434
intro 12435
imp 1060 11760
imp 453 12292
imp 12438 95
imp 12437 12439
mp 12438 3270 3270
intro 12441
intro 12442
mp 12440 3270 12443
intro 12444
dne 12445
mp 453 12446 3270
mp 12292 12436 12447
intro 12448
mp 1978 3270 3270
intro 12450
intro 12451
mp 1980 3270 12452
intro 12453
dne 12454
mp 1978 12449 12455
intro 12456
mp 1976 3270 3270
intro 12458
intro 12459
mp 1980 3270 12460
intro 12461
dne 12462
mp 1976 12457 12463
intro 12464
mp 1981 12465 3270
mp 12285 3270 12466
intro 12467
gen 12468
mp 1983 12281 12469
intro 12470
dne 12471
intro 12472
intro 12473
intro 12474
gen 12475
gen 12476
gen 12477
gen 12478
mp 2248 12274 12479
intro 12480
= 2008 148
imp 12482 95
imp 516 12483
imp 12484 95
imp 12485 95
all 12486
imp 12487 95
imp 12488 95
all 12489
imp 12490 95
imp 338 12491
spec 2056 8 3270
spec 12492 0 12493
mp 212 3270 5755
intro 12495
mp 5743 5749 12496
mp 338 12494 12497
imp 12020 95
imp 1960 95
all 12500
imp 12501 95
imp 453 12502
imp 12503 95
imp 8820 12504
imp 12505 95
imp 12506 95
all 12507
imp 12508 95
spec 12507 8 3270
imp 1981 12211
imp 1960 12118
all 12512
imp 12221 12144
all 12514
all 12515
spec 2016 133 3270
spec 12516 20 12517
spec 12513 8 12518
spec 12511 0 12519
mp 2012 12520 3270
mp 1988 12510 12521
intro 12522
mp 12509 3270 12523
intro 12524
gen 12525
mp 2050 3270 12526
intro 12527
dne 12528
mp 12499 3270 12529
intro 12530
gen 12531
mp 2053 12498 12532
intro 12533
dne 12534
mp 2239 3270 12535
intro 12536
imp 212 1566
+ 2939 0
= 12539 20
imp 12540 95
imp 472 12541
imp 12542 95
imp 12543 95
all 12544
imp 12545 95
imp 338 12546
imp 12547 95
imp 12538 12548
imp 12549 95
spec 2237 1 3270
mp 12538 3270 7701
mp 338 5800 3270
subst 1138 0 1 3270 4896
mp 5742 12553 12554
intro 12555
dne 12556
intro 12557
mp 12547 12552 12558
intro 12559
mp 12550 12551 12560
intro 12561
mp 2239 3270 12562
intro 12563
mp 213 12537 12564
intro 12565
dne 12566
gen 12567
gen 12568
mp 2241 12481 12569
intro 12570
+ 133 75
+ 1 76
= 12572 12573
imp 12574 95
all 12575
imp 12576 95
imp 12577 95
all 12578
imp 12579 95
spec 2140 0 3270
spec 2139 8 12581
+ 148 75
= 12583 12573
imp 12584 95
all 12585
imp 12586 95
imp 12587 95
all 12588
imp 12589 95
+ 148 76
= 12572 12591
imp 12592 95
all 12593
imp 12594 95
imp 12595 95
all 12596
imp 12597 95
+ 148 169
+ 288 347
= 12599 12600
imp 12601 95
all 12602
imp 12603 95
imp 12604 95
all 12605
imp 12606 95
+ 288 169
+ 20 347
= 12608 12609
imp 12610 95
all 12611
imp 12612 95
imp 12613 95
all 12614
imp 12615 95
= 12599 12609
imp 12617 95
all 12618
imp 12619 95
imp 12620 95
all 12621
imp 12622 95
imp 12616 12623
imp 12607 12624
+ 288 1955
= 12626 2184
imp 12627 95
all 12628
imp 12629 95
imp 12630 95
all 12631
imp 12632 95
= 12626 2175
imp 12634 95
all 12635
imp 12636 95
imp 12637 95
all 12638
imp 12639 95
imp 2182 12640
imp 12633 12641
all 12642
spec 2172 0 3270
spec 2171 8 12644
spec 12643 20 12645
spec 12625 1 12646
+ 133 76
= 12583 12648
imp 12649 95
all 12650
imp 12651 95
imp 12652 95
all 12653
imp 12654 95
= 2130 12600
imp 12656 95
all 12657
imp 12658 95
imp 12659 95
all 12660
imp 12661 95
imp 12616 12662
spec 2194 0 3270
spec 2193 20 12664
spec 12663 8 12665
+ 288 11367
+ 20 1647
= 12667 12668
imp 12669 95
all 12670
imp 12671 95
imp 12672 95
all 12673
imp 12674 95
imp 12675 12616
imp 7836 12676
= 347 605
imp 12678 95
all 12679
imp 12680 95
+ 133 5191
+ 20 2476
= 12682 12683
imp 12684 95
all 12685
imp 12686 95
imp 12687 95
all 12688
imp 12689 95
imp 12690 2182
imp 12681 12691
all 12692
spec 2204 0 3270
spec 2203 133 12694
spec 12693 20 12695
spec 12677 8 12696
mp 2214 3270 3270
intro 12698
intro 12699
mp 2216 3270 12700
intro 12701
dne 12702
mp 590 3270 3270
intro 12704
intro 12705
mp 2213 12703 12706
intro 12707
dne 12708
mp 590 12697 12709
mp 2151 12710 3270
mp 12655 12666 12711
mp 12598 12647 12712
spec 2207 0 3270
spec 2206 20 12714
mp 509 3270 3270
intro 12716
intro 12717
mp 2216 3270 12718
intro 12719
dne 12720
mp 509 12715 12721
mp 12590 12713 12722
mp 12580 12582 12723
mp 377 3270 12724
mp 590 3270 12709
imp 2323 509
imp 461 12727
all 12728
imp 12729 95
imp 7836 12730
imp 12731 95
imp 12732 95
imp 11162 12733
mp 12732 3270 3270
intro 12735
intro 12736
mp 12734 3270 12737
intro 12738
dne 12739
mp 12729 3270 3270
intro 12741
intro 12742
mp 12731 12740 12743
intro 12744
dne 12745
spec 12728 0 12746
+ 288 75
= 12748 12573
imp 12749 95
all 12750
imp 12751 95
imp 12752 95
all 12753
imp 12754 95
spec 2139 133 12581
= 12748 12591
imp 12757 95
all 12758
imp 12759 95
imp 12760 95
all 12761
imp 12762 95
+ 605 169
= 12764 12600
imp 12765 95
all 12766
imp 12767 95
imp 12768 95
all 12769
imp 12770 95
= 12764 12609
imp 12772 95
all 12773
imp 12774 95
imp 12775 95
all 12776
imp 12777 95
imp 12616 12778
imp 12771 12779
+ 612 1955
= 12781 2184
imp 12782 95
all 12783
imp 12784 95
imp 12785 95
all 12786
imp 12787 95
= 12781 2175
imp 12789 95
all 12790
imp 12791 95
imp 12792 95
all 12793
imp 12794 95
imp 2182 12795
imp 12788 12796
all 12797
spec 2171 133 12644
spec 12798 20 12799
spec 12780 1 12800
+ 288 76
= 12583 12802
imp 12803 95
all 12804
imp 12805 95
imp 12806 95
all 12807
imp 12808 95
spec 12663 133 12665
= 76 605
imp 12811 95
all 12812
imp 12813 95
= 11915 12683
imp 12815 95
all 12816
imp 12817 95
imp 12818 95
all 12819
imp 12820 95
imp 12821 12616
imp 12814 12822
= 347 612
imp 12824 95
all 12825
imp 12826 95
+ 133 8383
+ 20 3142
= 12828 12829
imp 12830 95
all 12831
imp 12832 95
imp 12833 95
all 12834
imp 12835 95
imp 12836 2182
imp 12827 12837
all 12838
spec 2203 148 12694
spec 12839 20 12840
spec 12823 133 12841
mp 461 12842 3270
+ 148 1647
= 12667 12844
imp 12845 95
all 12846
imp 12847 95
imp 12848 95
all 12849
imp 12850 95
+ 605 5191
= 12852 12683
imp 12853 95
all 12854
imp 12855 95
imp 12856 95
all 12857
imp 12858 95
+ 20 5191
+ 605 2476
= 12860 12861
imp 12862 95
all 12863
imp 12864 95
imp 12865 95
all 12866
imp 12867 95
imp 12859 12868
+ 20 8383
= 12870 11936
imp 12871 95
all 12872
imp 12873 95
imp 12874 95
all 12875
imp 12876 95
imp 12836 12877
all 12878
spec 2194 148 3270
spec 12879 133 12880
spec 12869 20 12881
mp 12851 12882 3270
mp 11912 12843 12883
mp 12809 12810 12884
mp 12763 12801 12885
mp 509 12715 3270
mp 12590 12886 12887
mp 12755 12756 12888
mp 590 12747 12889
mp 461 12890 3270
intro 12891
intro 12892
gen 12893
mp 2219 12726 12894
intro 12895
mp 2222 12725 12896
intro 12897
intro 12898
intro 12899
gen 12900
gen 12901
gen 12902
gen 12903
mp 2231 12571 12904
intro 12905
+ 1 1017
= 2174 12907
imp 12908 95
all 12909
imp 12910 95
imp 12911 95
all 12912
imp 12913 95
+ 20 12053
= 12915 2131
imp 12916 95
all 12917
imp 12918 95
spec 12912 1 3270
+ 8 8772
= 12921 12573
spec 12917 0 3270
= 12915 0
= 169 0
+ 1 169
= 0 12926
= 12926 0
+ 1 1517
spec 6 1517 3270
= 12926 5
refl 12573
law 12932
subst 12931 76 1517 11148 12933
subst 12928 12929 1517 12930 12934
subst 12927 12573 1517 12935 12933
subst 12925 1517 12573 12936 11148
subst 11147 76 8 3270 11150
subst 1961 76 12573 12937 12938
add0 8
law 12940
= 12915 28
refl 12921
law 12943
subst 12942 8772 1 12061 12944
subst 12924 8604 8 12941 12945
subst 12924 8 12573 12939 12946
mp 12922 12923 12947
intro 12948
mp 12919 12920 12949
intro 12950
mp 12914 3270 12951
intro 12952
gen 12953
mp 1153 3270 12954
intro 12955
dne 12956
intro 12957
gen 12958
gen 12959
mp 2208 12906 12960
intro 12961
+ 133 1647
= 11904 12963
imp 12964 95
all 12965
imp 12966 95
imp 12967 95
all 12968
imp 12969 95
+ 148 2476
= 11915 12971
imp 12972 95
all 12973
imp 12974 95
imp 12975 95
all 12976
imp 12977 95
+ 605 8383
+ 288 3142
= 12979 12980
imp 12981 95
all 12982
imp 12983 95
imp 12984 95
all 12985
imp 12986 95
* 612 442
+ 288 12988
= 12989 12971
imp 12990 95
all 12991
imp 12992 95
spec 12985 75 3270
* 605 75
+ 148 12995
* 605 76
+ 133 12997
= 12996 12998
spec 12991 76 3270
= 12989 0
* 11365 8
+ 148 13002
* 612 133
* 13004 20
+ 288 13005
= 13006 0
+ 288 11365
= 13008 0
= 11904 0
+ 133 11366
* 13004 8
+ 148 13012
= 13013 0
* 20 605
* 0 13015
+ 13016 133
* 612 169
+ 148 13018
= 0 13019
= 13019 0
+ 133 13016
+ 0 148
= 149 13023
spec 18 133 3270
spec 13024 13016 13025
= 13019 149
= 13018 0
* 605 1517
* 612 10499
= 13030 0
* 0 11365
* 8 13004
= 13033 65
= 2476 6196
spec 72 605 3270
spec 13035 20 13036
refl 13032
law 13038
subst 13034 11365 13015 13037 13039
* 6154 20
* 851 0
* 8 2476
= 13042 13043
spec 91 605 10529
spec 13044 20 13045
* 1647 20
* 5191 133
= 13048 1230
spec 13035 0 13036
refl 13047
law 13051
subst 13049 1647 6154 13050 13052
= 0 13048
* 5191 0
* 612 65
= 13055 13056
* 8383 0
* 783 65
= 13058 13059
all 13060
spec 92 605 3270
spec 13061 0 13062
spec 13057 20 13063
subst 13054 13047 13029 13064 13052
subst 13031 13047 13041 13053 13065
subst 13031 13041 13032 13046 13066
subst 13031 13032 13016 13040 13067
= 13018 2476
refl 12997
law 13070
subst 13069 76 1517 11148 13071
subst 13028 13029 13016 13068 13072
refl 12998
law 13074
subst 13027 12997 13016 13073 13075
subst 13021 13022 13017 13026 13076
subst 13020 12998 13017 13077 13075
= 13013 149
= 13012 0
* 13015 0
* 133 612
* 13082 8
= 13083 0
* 20 6154
* 133 851
= 13086 0
* 1517 605
spec 11514 605 11515
* 76 605
* 169 612
= 13091 6196
refl 13090
law 13093
subst 13092 76 1517 11148 13094
= 0 13091
spec 10545 605 11526
subst 13096 13090 13085 13097 13094
subst 13087 13090 13088 13095 13098
subst 13087 13088 13016 13089 13099
* 20 1647
* 133 5191
= 13102 347
refl 13101
law 13104
subst 13103 1647 6154 13050 13105
* 13082 0
* 133 2476
= 13107 13108
spec 11524 605 11525
spec 13109 0 13110
subst 13084 13101 13085 13106 13111
subst 13084 13085 13016 13100 13112
= 13012 70
refl 11366
law 13115
subst 13114 11365 13015 13037 13116
subst 13080 13081 13016 13113 13117
refl 13011
law 13119
subst 13079 11366 13016 13118 13120
subst 13014 13022 13017 13026 13121
subst 13014 13017 12998 13078 13122
+ 148 70
= 11904 13124
= 0 13004
refl 11365
law 13127
subst 13126 11365 288 3270 13128
refl 2144
law 13130
subst 13125 288 11365 13129 13131
subst 13010 13011 12998 13123 13132
subst 13009 2144 12998 13133 3270
+ 288 1517
= 13006 13135
refl 13003
law 13137
subst 13136 11365 288 3270 13138
subst 13007 2143 12998 13134 13139
* 8 13015
+ 13141 148
= 0 13006
+ 148 13141
spec 6307 13141 6308
= 13006 1483
= 13005 0
* 13015 8
* 13082 20
= 13149 0
* 20 1160
* 20 612
* 133 13152
= 13153 0
* 10525 605
= 11505 11531
spec 10546 20 10547
spec 13156 605 13157
* 75 605
* 442 612
= 13160 6196
refl 13159
law 13162
subst 13161 75 10525 11033 13163
= 0 13160
= 1375 11494
spec 11524 8 11525
spec 13166 605 13167
subst 13165 13159 13151 13168 13163
subst 13154 13159 13155 13164 13169
subst 13154 13155 13141 13158 13170
* 20 11367
* 612 20
* 133 13173
= 13174 347
spec 13035 8 13036
refl 13172
law 13177
subst 13175 11367 1160 13176 13178
spec 13109 8 13110
subst 13150 13172 13151 13179 13180
subst 13150 13151 13141 13171 13181
= 13005 1517
refl 13002
law 13184
subst 13183 11365 13015 13037 13185
subst 13147 13148 13141 13182 13186
subst 13146 13002 13141 13187 13138
subst 13007 13144 13142 13145 13188
subst 13143 13003 13142 13189 13138
= 12989 1483
= 12988 0
* 605 10525
* 612 2343
= 13194 0
* 8 11365
* 20 13004
= 13197 76
refl 13196
law 13199
subst 13198 11365 13015 13037 13200
* 1160 20
* 13152 0
* 20 2476
= 13203 13204
spec 10546 605 10547
spec 13205 20 13206
* 11367 20
* 13173 133
= 13209 1230
refl 13208
law 13211
subst 13210 11367 1160 13176 13212
= 0 13209
* 13173 0
* 612 76
= 13215 13216
spec 13061 8 13062
spec 13217 20 13218
subst 13214 13208 13193 13219 13212
subst 13195 13208 13202 13213 13220
subst 13195 13202 13196 13207 13221
subst 13195 13196 13141 13201 13222
= 12988 2476
refl 12995
law 13225
subst 13224 75 10525 11033 13226
subst 13192 13193 13141 13223 13227
refl 12996
law 13229
subst 13191 12995 13141 13228 13230
subst 13001 13144 13142 13145 13231
subst 13001 13142 13003 13190 13232
subst 13001 13003 12998 13140 13233
mp 12999 13000 13234
intro 13235
mp 12993 12994 13236
intro 13237
mp 12987 3270 13238
intro 13239
gen 13240
mp 2147 3270 13241
intro 13242
dne 13243
mp 12978 3270 13244
intro 13245
gen 13246
mp 2150 3270 13247
intro 13248
dne 13249
mp 12970 3270 13250
intro 13251
gen 13252
mp 2198 3270 13253
intro 13254
dne 13255
intro 13256
intro 13257
gen 13258
gen 13259
gen 13260
gen 13261
mp 2205 12962 13262
intro 13263
spec 11910 0 3270
= 2175 2174
spec 11898 8 3270
+ 148 11358
= 0 13268
refl 2174
law 13270
subst 13269 2174 2175 3270 13271
mp 13266 13267 13272
intro 13273
mp 11900 13265 13274
intro 13275
mp 11912 3270 13276
intro 13277
gen 13278
mp 2178 3270 13279
intro 13280
dne 13281
mp 11903 3270 13282
intro 13283
gen 13284
mp 2181 3270 13285
intro 13286
dne 13287
intro 13288
gen 13289
gen 13290
gen 13291
mp 2195 13264 13292
intro 13293
= 12667 12963
imp 13295 95
all 13296
imp 13297 95
imp 13298 95
all 13299
imp 13300 95
= 12852 12971
imp 13302 95
all 13303
imp 13304 95
imp 13305 95
all 13306
imp 13307 95
+ 612 8383
= 13309 12980
imp 13310 95
all 13311
imp 13312 95
imp 13313 95
all 13314
imp 13315 95
+ 783 10228
+ 605 3409
= 13317 13318
imp 13319 95
all 13320
imp 13321 95
imp 13322 95
all 13323
imp 13324 95
* 783 154
+ 612 13326
= 13327 12980
imp 13328 95
all 13329
imp 13330 95
spec 13323 156 3270
* 612 156
+ 605 13333
* 612 28
+ 148 13335
= 13334 13336
spec 13329 28 3270
= 13327 0
+ 605 13004
+ 13340 5191
* 783 148
+ 612 13342
+ 13343 5301
= 13344 0
+ 288 13173
+ 13346 5191
+ 605 12365
+ 13348 5301
= 13349 0
+ 11915 13173
+ 605 5301
+ 13352 12365
= 13353 0
+ 12971 13173
+ 288 8383
+ 13356 12365
= 13357 0
+ 13152 148
+ 6196 13359
* 783 156
+ 288 13361
= 0 13362
= 13362 0
+ 6196 13152
+ 148 13365
* 133 783
+ 1062 13367
+ 288 13368
= 13369 0
+ 148 13152
+ 6196 13371
+ 288 13367
+ 1062 13373
+ 1062 0
= 13374 13375
spec 6307 13152 6308
refl 13372
law 13378
subst 13376 13371 13359 13377 13379
+ 288 13375
+ 1062 1483
= 13381 13382
+ 605 11
+ 8 1596
= 13384 13385
all 13386
spec 37 148 3270
spec 13387 6196 13388
spec 13383 13152 13389
subst 13370 13372 13360 13380 13390
= 13362 1483
= 13361 0
* 612 45
+ 8 133
* 783 13395
= 13396 0
+ 2476 13173
+ 8383 12365
= 13399 0
+ 6196 13173
+ 1062 12365
= 13402 13375
= 3142 6219
spec 72 612 3270
spec 13404 20 13405
refl 13401
law 13407
subst 13403 13173 13152 13406 13408
+ 0 12365
= 13399 13410
spec 13404 0 13405
refl 13398
law 13413
subst 13411 2476 6196 13412 13414
subst 13400 13401 13365 13409 13415
* 783 11
+ 8383 3142
= 13417 13418
* 816 11
+ 10228 3409
= 13420 13421
all 13422
spec 80 612 3270
spec 13423 0 13424
spec 13419 20 13425
subst 13397 13398 13365 13416 13426
= 13361 3142
spec 7141 0 7142
refl 13335
law 13430
subst 13428 28 45 13429 13431
subst 13393 13394 13365 13427 13432
refl 13336
law 13434
subst 13392 13335 13365 13433 13435
subst 13364 13366 13360 13391 13436
subst 13363 13336 13360 13437 13435
+ 6196 148
+ 13439 13152
+ 1062 288
+ 13441 13367
= 13442 0
+ 13441 0
= 13444 13382
* 20 816
+ 13446 8
+ 13447 0
+ 13446 11
= 13448 13449
all 13450
spec 26 6196 3270
spec 13451 148 13452
spec 13445 13152 13453
subst 13443 13372 13360 13380 13454
+ 13439 13173
+ 13441 12365
= 13457 13444
refl 13456
law 13459
subst 13458 13173 13152 13406 13460
= 13357 13410
= 13356 0
+ 148 6196
spec 6307 6196 6308
= 13356 1483
refl 12971
law 13467
subst 13466 2476 6196 13412 13468
subst 13463 13464 13439 13465 13469
refl 13355
law 13471
subst 13462 12971 13439 13470 13472
subst 13358 13456 13440 13461 13473
subst 13358 13440 13360 13455 13474
subst 13358 13360 13336 13438 13475
= 13353 13410
refl 13351
law 13478
subst 13477 11915 12971 3270 13479
subst 13354 13355 13336 13476 13480
+ 13152 288
+ 851 13482
= 0 13353
+ 851 288
+ 13485 13152
+ 6512 605
+ 13487 13367
= 13488 0
+ 288 13152
+ 851 13490
+ 605 13367
+ 6512 13492
+ 6512 0
= 13493 13494
spec 6277 13152 6278
refl 13491
law 13497
subst 13495 13490 13482 13496 13498
+ 13487 0
+ 6512 1596
= 13500 13501
+ 6515 8
+ 13503 0
+ 6515 11
= 13504 13505
all 13506
spec 26 851 3270
spec 13507 288 13508
spec 13502 13152 13509
subst 13489 13491 13483 13499 13510
+ 13485 13173
+ 13487 12365
= 13513 13500
refl 13512
law 13515
subst 13514 13173 13152 13406 13516
= 13352 0
+ 288 851
spec 6277 851 6278
= 13352 1596
spec 13404 8 13405
refl 11915
law 13523
subst 13521 5191 851 13522 13524
subst 13518 13519 13485 13520 13525
subst 13477 11915 13485 13526 13479
subst 13354 13512 13486 13517 13527
subst 13354 13486 13483 13511 13528
subst 13484 13351 13483 13529 13479
+ 13482 851
+ 13367 605
+ 13532 6512
= 13533 0
+ 13152 13485
+ 13367 13494
+ 13367 0
+ 6512 13537
= 13536 13538
* 148 816
+ 13540 11
+ 13540 0
+ 8 13542
= 13541 13543
all 13544
spec 37 13152 3270
spec 13545 851 13546
spec 13539 288 13547
+ 13152 13519
+ 605 6512
+ 13367 13550
= 13551 13537
refl 13549
law 13553
subst 13552 13519 13485 13520 13554
+ 13532 0
+ 13367 1596
= 13556 13557
+ 13540 8
+ 13559 0
= 13560 13541
all 13561
spec 26 13152 3270
spec 13562 288 13563
spec 13558 851 13564
subst 13534 13549 13535 13555 13565
subst 13534 13535 13483 13548 13566
+ 13482 5191
+ 13532 5301
= 13569 13556
refl 13568
law 13571
subst 13570 5191 851 13522 13572
+ 0 5301
= 13349 13574
= 13348 0
= 13348 1596
refl 13346
law 13578
subst 13577 13173 13152 13406 13579
subst 13576 13490 13482 13496 13580
refl 13347
law 13582
subst 13575 13346 13482 13581 13583
subst 13350 13568 13531 13573 13584
subst 13350 13531 13483 13567 13585
subst 13350 13483 13351 13530 13586
subst 13350 13351 13336 13481 13587
= 13344 13574
refl 13341
law 13590
subst 13589 13340 13346 3270 13591
subst 13345 13347 13336 13588 13592
+ 13082 605
+ 851 13594
= 0 13344
+ 13594 851
* 148 783
+ 13598 612
+ 13599 6512
= 13600 0
+ 851 605
+ 13082 13602
+ 13598 13494
+ 13598 0
+ 6512 13605
= 13604 13606
* 288 816
+ 13608 11
+ 13608 0
+ 8 13610
= 13609 13611
all 13612
spec 37 13082 3270
spec 13613 851 13614
spec 13607 605 13615
+ 605 851
+ 13082 13617
+ 612 6512
+ 13598 13619
= 13620 13605
+ 0 612
= 2431 13622
spec 18 605 3270
spec 13623 851 13624
refl 13618
law 13626
subst 13621 13617 13602 13625 13627
+ 13599 0
+ 13598 2431
= 13629 13630
+ 13608 8
+ 13632 0
= 13633 13609
all 13634
spec 26 13082 3270
spec 13635 605 13636
spec 13631 851 13637
subst 13601 13618 13603 13628 13638
subst 13601 13603 13595 13616 13639
+ 13594 5191
+ 13599 5301
= 13642 13629
refl 13641
law 13644
subst 13643 5191 851 13522 13645
= 13343 0
+ 605 13082
spec 13623 13082 13624
= 13343 2431
spec 13404 133 13405
refl 13340
law 13652
subst 13650 13004 13082 13651 13653
subst 13647 13648 13594 13649 13654
subst 13589 13340 13594 13655 13591
subst 13345 13641 13597 13646 13656
subst 13345 13597 13595 13640 13657
subst 13596 13341 13595 13658 13591
+ 851 13082
+ 605 13660
+ 6512 13598
+ 612 13662
= 13663 0
+ 851 13648
+ 612 13598
+ 6512 13666
= 13667 13494
refl 13665
law 13669
subst 13668 13648 13594 13649 13670
+ 612 13494
+ 6512 2431
= 13672 13673
+ 783 11
+ 8 3070
= 13675 13676
all 13677
spec 37 605 3270
spec 13678 851 13679
spec 13674 13082 13680
subst 13664 13665 13595 13671 13681
= 13327 2431
= 13326 0
* 612 13395
+ 20 148
* 783 13686
= 13687 0
+ 5191 13004
+ 5301 13342
= 13690 0
+ 851 13004
+ 6512 13342
= 13693 13494
refl 13692
law 13695
subst 13694 13004 13082 13651 13696
+ 0 13342
= 13690 13698
refl 13689
law 13700
subst 13699 5191 851 13522 13701
subst 13691 13692 13660 13697 13702
* 783 28
+ 5301 3142
= 13704 13705
spec 13423 8 13424
spec 13706 133 13707
subst 13688 13689 13660 13703 13708
= 13326 3142
spec 13024 8 13025
refl 13333
law 13712
subst 13710 156 13395 13711 13713
subst 13684 13685 13660 13709 13714
refl 13334
law 13716
subst 13683 13333 13660 13715 13717
subst 13339 13661 13595 13682 13718
subst 13339 13595 13341 13659 13719
subst 13339 13341 13336 13593 13720
mp 13337 13338 13721
intro 13722
mp 13331 13332 13723
intro 13724
mp 13325 3270 13725
intro 13726
gen 13727
mp 12974 3270 13728
intro 13729
dne 13730
mp 13316 3270 13731
intro 13732
gen 13733
mp 12977 3270 13734
intro 13735
dne 13736
mp 13308 3270 13737
intro 13738
gen 13739
mp 2147 3270 13740
intro 13741
dne 13742
mp 13301 3270 13743
intro 13744
gen 13745
mp 2150 3270 13746
intro 13747
dne 13748
intro 13749
intro 13750
gen 13751
gen 13752
gen 13753
gen 13754
mp 2173 13294 13755
intro 13756
+ 133 167
= 1017 13758
imp 13759 95
all 13760
imp 13761 95
= 1017 167
imp 13763 95
all 13764
imp 13765 95
+ 148 8
= 1422 13767
imp 13768 95
all 13769
imp 13770 95
= 1422 148
imp 13772 95
all 13773
imp 13774 95
imp 13771 13775
imp 1426 13776
= 1647 21
imp 13778 95
all 13779
imp 13780 95
imp 13781 7867
imp 1690 13782
all 13783
spec 2128 133 3270
spec 13784 20 13785
spec 13777 169 13786
= 169 169
spec 13764 8 3270
refl 169
law 13790
mp 13788 13789 13791
intro 13792
mp 13766 13787 13793
= 347 2130
spec 13760 0 3270
= 1955 0
= 0 13758
refl 2130
law 13799
subst 13798 2130 2131 3270 13800
+ 1 1955
= 0 13802
= 13802 0
+ 1 1230
spec 6 1230 3270
= 13802 5
refl 2131
law 13808
subst 13807 347 1230 10578 13809
subst 13804 13805 1230 13806 13810
subst 13803 2131 1230 13811 13809
subst 13797 1230 2131 13812 10578
subst 13797 2131 2130 13801 13813
mp 13795 13796 13814
intro 13815
mp 13762 13794 13816
mp 2199 3270 13817
intro 13818
gen 13819
mp 2134 3270 13820
intro 13821
dne 13822
mp 351 3270 13823
intro 13824
gen 13825
mp 2137 3270 13826
intro 13827
dne 13828
intro 13829
gen 13830
gen 13831
mp 2141 13757 13832
intro 13833
= 347 8417
imp 13835 95
all 13836
imp 13837 95
= 1017 20
imp 13839 95
all 13840
imp 13841 95
= 1017 21
imp 13843 95
all 13844
imp 13845 95
imp 13846 1021
imp 13842 13847
= 1422 21
imp 13849 95
all 13850
imp 13851 95
imp 13852 1426
imp 1528 13853
all 13854
spec 2123 20 3270
spec 13855 0 13856
spec 13848 8 13857
mp 1107 13858 3270
subst 1021 11 16 8481 3270
mp 13838 13859 13860
intro 13861
intro 13862
gen 13863
gen 13864
gen 13865
mp 2129 13834 13866
intro 13867
= 1017 2529
imp 13869 95
all 13870
= 1422 133
imp 13872 95
all 13873
imp 13874 95
= 8502 148
imp 13876 95
all 13877
imp 13878 95
spec 108 148 3270
subst 1690 1 20 8606 13880
intro 13881
spec 2037 20 3270
+ 1 148
= 8458 13884
imp 13885 95
all 13886
imp 13887 95
+ 13767 0
= 13889 5106
imp 13890 95
all 13891
imp 13892 95
imp 13893 5125
+ 568 0
= 13895 21
imp 13896 95
all 13897
imp 13898 95
imp 13899 4014
all 13900
spec 187 20 3270
spec 13901 1 13902
spec 13894 133 13903
= 8502 13884
imp 13905 95
all 13906
imp 13907 95
= 8458 8501
imp 13909 95
all 13910
imp 13911 95
+ 148 288
+ 13913 0
= 13914 9380
imp 13915 95
all 13916
imp 13917 95
+ 9380 0
= 13919 8
imp 13920 95
all 13921
imp 13922 95
= 13914 8
imp 13924 95
all 13925
imp 13926 95
imp 13923 13927
imp 13918 13928
+ 1 133
+ 288 605
+ 13931 0
= 13932 20
imp 13933 95
all 13934
imp 13935 95
= 13932 8
imp 13937 95
all 13938
imp 13939 95
imp 129 13940
imp 13936 13941
all 13942
spec 146 8440 3270
spec 13943 2529 13944
spec 13929 13930 13945
= 8440 2529
= 8457 0
imp 13948 13927
spec 131 8440 3270
spec 13949 2529 13950
spec 13024 20 13025
refl 2529
law 13953
subst 9266 2529 8440 13952 13954
mp 13947 13951 13955
mp 13912 13946 13956
= 149 13884
imp 13958 95
all 13959
imp 13960 95
= 13919 288
imp 13962 95
all 13963
imp 13964 95
= 1483 8
imp 13966 95
all 13967
imp 13968 95
imp 13969 13923
imp 13965 13970
+ 605 288
+ 13972 0
= 13973 20
imp 13974 95
all 13975
imp 13976 95
= 13973 8
imp 13978 95
all 13979
imp 13980 95
imp 129 13981
imp 13977 13982
all 13983
spec 146 2529 3270
spec 13984 133 13985
spec 13971 13930 13986
mp 13879 13987 3270
= 133 13930
= 148 0
imp 13990 13969
spec 131 133 3270
spec 13991 13930 13992
= 0 13884
spec 6 133 3270
refl 13930
law 13996
subst 13994 13930 133 13995 13997
mp 13989 13993 13998
mp 13961 13988 13999
mp 13908 13957 14000
mp 13888 13904 14001
mp 5112 13883 14002
mp 953 13882 14003
intro 14004
= 12315 148
imp 14006 95
all 14007
imp 14008 95
= 8502 2142
imp 14010 95
all 14011
imp 14012 95
= 13919 11365
imp 14014 95
all 14015
imp 14016 95
+ 11365 0
= 14018 8
imp 14019 95
all 14020
imp 14021 95
imp 14022 13923
imp 14017 14023
spec 13984 1017 13985
spec 14024 133 14025
= 2529 1017
= 8501 0
imp 14028 13923
spec 131 2529 3270
spec 14029 1017 14030
= 0 2142
refl 1017
law 14033
subst 14032 1017 2529 3270 14034
mp 14027 14031 14035
mp 14013 14026 14036
= 12107 148
imp 14038 95
all 14039
imp 14040 95
= 12315 11358
imp 14042 95
all 14043
imp 14044 95
= 14018 10343
imp 14046 95
all 14047
imp 14048 95
+ 10343 0
= 14050 8
imp 14051 95
all 14052
imp 14053 95
imp 14054 14022
imp 14049 14055
+ 13004 0
= 14057 20
imp 14058 95
all 14059
imp 14060 95
= 14057 8
imp 14062 95
all 14063
imp 14064 95
imp 129 14065
imp 14061 14066
all 14067
spec 146 1017 3270
spec 14068 1955 14069
spec 14056 133 14070
= 1483 288
imp 14072 95
all 14073
imp 14074 95
= 1596 605
imp 14076 95
all 14077
imp 14078 95
= 14018 11367
imp 14080 95
all 14081
imp 14082 95
imp 129 14083
imp 14079 14084
= 2431 612
imp 14086 95
all 14087
imp 14088 95
+ 13173 0
= 14090 5191
imp 14091 95
all 14092
imp 14093 95
imp 129 14094
imp 14089 14095
all 14096
= 3070 133
imp 14098 95
all 14099
imp 14100 95
+ 5301 0
= 14102 169
imp 14103 95
all 14104
imp 14105 95
imp 129 14106
imp 14101 14107
all 14108
all 14109
spec 178 148 3270
spec 14110 148 14111
spec 14097 0 14112
spec 14085 8 14113
spec 113 148 3270
mp 14075 14114 14115
imp 381 373
spec 227 8 3270
spec 14117 0 14118
mp 221 14119 3270
mp 225 14116 14120
mp 14045 14071 14121
= 1955 133
= 11358 0
imp 14124 14054
spec 131 1955 3270
spec 14125 133 14126
mp 14123 14127 3270
mp 14041 14122 14128
mp 14009 14037 14129
mp 13879 14005 14130
mp 13875 3270 14131
intro 14132
= 1647 148
imp 14134 95
all 14135
imp 14136 95
spec 14135 0 3270
= 11896 8501
+ 0 11367
= 14140 13023
= 11367 148
imp 14141 14142
+ 0 13173
= 14144 16
= 13173 8
imp 14145 14146
all 14147
spec 49 1422 3270
spec 14148 133 14149
spec 14143 148 14150
= 12667 0
+ 11358 1422
+ 10343 11367
= 14154 0
* 288 28
* 605 156
= 14157 0
= 14157 1647
refl 14156
law 14160
subst 14159 28 8 3270 14161
subst 14158 2142 8501 3270 14162
= 0 14157
* 605 134
+ 10343 1647
= 14165 14166
* 612 11
+ 5191 2476
= 14168 14169
all 14170
spec 80 288 3270
spec 14171 20 14172
spec 14167 0 14173
subst 14164 14156 14153 14174 14161
subst 14155 14156 8501 14163 14175
= 12667 14140
= 0 10343
refl 11358
law 14179
subst 14178 11358 148 3270 14180
refl 11896
law 14182
subst 14177 148 11358 14181 14183
subst 14152 14153 8501 14176 14184
mp 14139 14151 14185
mp 13872 14138 14186
intro 14187
mp 14137 3270 14188
intro 14189
gen 14190
mp 128 3270 14191
intro 14192
dne 14193
mp 13875 3270 14194
intro 14195
mp 221 14133 14196
intro 14197
dne 14198
mp 13875 3270 14199
intro 14200
gen 14201
mp 13871 3270 14202
intro 14203
dne 14204
mp 13842 3270 14205
intro 14206
gen 14207
mp 350 3270 14208
intro 14209
dne 14210
intro 14211
intro 14212
gen 14213
gen 14214
gen 14215
mp 2124 13868 14216
intro 14217
mp 2099 3270 3270
intro 14219
intro 14220
mp 2101 3270 14221
intro 14222
dne 14223
mp 377 3270 3270
intro 14225
intro 14226
mp 2098 14224 14227
intro 14228
dne 14229
mp 377 3270 14230
mp 2101 3270 12718
intro 14232
dne 14233
mp 509 3270 14234
imp 590 509
imp 461 14236
all 14237
imp 14238 95
imp 5809 14239
imp 14240 95
imp 14241 95
imp 11162 14242
mp 14241 3270 3270
intro 14244
intro 14245
mp 14243 3270 14246
intro 14247
dne 14248
mp 14238 3270 3270
intro 14250
intro 14251
mp 14240 14249 14252
intro 14253
dne 14254
spec 14237 0 14255
mp 590 14256 3270
mp 509 14257 3270
intro 14258
intro 14259
gen 14260
mp 2105 14235 14261
intro 14262
mp 2108 14231 14263
intro 14264
intro 14265
gen 14266
gen 14267
gen 14268
mp 2115 14218 14269
intro 14270
imp 2070 95
all 14272
imp 14273 95
imp 12104 95
all 14275
imp 14276 95
spec 14275 0 3270
imp 1981 12104
imp 1960 12130
all 14280
imp 12221 12156
all 14282
all 14283
spec 2074 133 3270
spec 14284 20 14285
spec 14281 8 14286
spec 14279 0 14287
mp 2012 14288 3270
mp 2070 14278 14289
intro 14290
mp 14277 3270 14291
intro 14292
gen 14293
mp 2050 3270 14294
intro 14295
dne 14296
mp 14274 3270 14297
intro 14298
gen 14299
mp 2053 12498 14300
intro 14301
dne 14302
mp 2091 3270 14303
intro 14304
= 8 8
imp 212 14306
+ 65 20
= 14308 20
imp 14309 95
all 14310
imp 14311 95
imp 14312 95
imp 207 14313
imp 14314 95
imp 338 14315
imp 14316 95
imp 14307 14317
imp 14318 95
spec 2089 8 3270
intro 5939
mp 14307 3270 14321
mp 14316 14322 12558
intro 14323
mp 14319 14320 14324
intro 14325
mp 2091 3270 14326
intro 14327
mp 213 14305 14328
intro 14329
dne 14330
gen 14331
gen 14332
mp 2093 14271 14333
intro 14334
spec 5798 20 5799
= 325 189
imp 14337 95
all 14338
imp 14339 95
imp 207 338
imp 14340 14341
imp 129 338
imp 334 14343
all 14344
spec 146 57 3270
spec 14345 214 14346
spec 14342 20 14347
imp 118 329
spec 196 1 3270
spec 14349 0 14350
mp 118 14351 5748
mp 329 14348 14352
mp 2011 3270 11715
intro 14354
dne 14355
mp 516 14353 14356
mp 586 14336 14357
mp 11703 14358 8606
intro 14359
dne 14360
intro 14361
mp 2058 3270 14362
mp 516 3270 14356
spec 2061 8 3270
mp 2011 3270 12236
intro 14366
dne 14367
mp 2009 14365 14368
intro 14369
mp 2063 14364 14370
intro 14371
intro 14372
mp 2067 14363 14373
intro 14374
intro 14375
gen 14376
gen 14377
gen 14378
gen 14379
mp 2075 14335 14380
intro 14381
spec 431 0 3270
mp 338 14383 3270
imp 1997 95
all 14385
imp 14386 95
imp 12027 95
all 14388
imp 14389 95
subst 1048 8 214 3270 5939
= 10 189
imp 14392 95
all 14393
imp 14394 95
* 189 0
+ 14396 8
= 14397 148
imp 14398 95
all 14399
imp 14400 95
imp 14401 95
imp 14395 14402
imp 14403 95
imp 14404 95
all 14405
spec 409 0 3270
spec 408 20 14407
+ 7785 0
= 14409 288
imp 14410 95
imp 11674 14411
imp 14412 95
imp 14413 95
all 14414
imp 14415 95
imp 14416 95
all 14417
imp 14418 95
= 10 656
imp 14420 95
all 14421
imp 14422 95
+ 661 0
= 14424 605
imp 14425 95
imp 14423 14426
imp 14427 95
imp 14428 95
all 14429
imp 14430 95
imp 14431 95
all 14432
imp 14433 95
spec 14432 0 3270
imp 679 14399
imp 14436 95
spec 14414 8 3270
mp 679 3270 3270
mp 14398 14439 3270
intro 14440
mp 14437 14438 14441
intro 14442
mp 14416 14435 14443
intro 14444
mp 14434 3270 14445
intro 14446
gen 14447
mp 14400 3270 14448
intro 14449
dne 14450
intro 14451
mp 14401 3270 3270
intro 14453
intro 14454
mp 14403 3270 14455
intro 14456
dne 14457
mp 14401 14452 14458
intro 14459
mp 14395 3270 3270
intro 14461
intro 14462
mp 14403 3270 14463
intro 14464
dne 14465
mp 14395 14460 14466
intro 14467
mp 14404 14468 3270
mp 14419 3270 14469
intro 14470
gen 14471
mp 14406 14408 14472
intro 14473
dne 14474
subst 14390 214 8 14391 14475
mp 14387 3270 14476
intro 14477
gen 14478
mp 217 14384 14479
intro 14480
dne 14481
intro 14482
gen 14483
gen 14484
mp 2057 14382 14485
intro 14486
mp 108 3270 11469
spec 98 0 3270
mp 98 3270 14489
gen 7733
mp 2041 14490 14491
intro 14492
mp 2044 14488 14493
intro 14494
gen 14495
mp 2048 14487 14496
intro 14497
spec 235 0 3270
spec 234 1 14499
mp 2036 14500 3270
mp 118 14501 5748
intro 14502
gen 14503
mp 2038 14498 14504
intro 14505
= 169 20
= 167 0
= 167 1017
= 1956 133
imp 14510 95
imp 1954 14511
imp 14512 95
imp 14513 95
all 14514
imp 14515 95
imp 453 14516
imp 14517 95
imp 8820 14518
imp 14519 95
= 168 133
imp 14521 95
imp 1954 14522
imp 14523 95
imp 14524 95
all 14525
imp 14526 95
imp 453 14527
imp 14528 95
imp 1061 14529
imp 14530 95
+ 1294 0
= 14532 148
imp 14533 95
imp 3741 14534
imp 14535 95
imp 14536 95
all 14537
imp 14538 95
imp 3737 14539
imp 14540 95
imp 1762 14541
imp 14542 95
imp 1602 212
imp 3741 14007
imp 14545 95
imp 14546 95
all 14547
imp 14548 95
imp 3737 14549
imp 14550 95
imp 14544 14551
imp 14552 95
imp 14553 1961
imp 14543 14554
= 14018 288
imp 14556 95
imp 2775 14557
imp 14558 95
imp 14559 95
all 14560
imp 14561 95
imp 2771 14562
imp 14563 95
imp 2847 14564
imp 14565 95
imp 2429 212
= 12333 288
imp 14568 95
imp 2775 14569
imp 14570 95
imp 14571 95
all 14572
imp 14573 95
imp 2771 14574
imp 14575 95
imp 14567 14576
imp 14577 95
imp 14578 125
imp 14566 14579
all 14580
= 1977 605
imp 14582 95
imp 1976 14583
imp 14584 95
imp 14585 95
all 14586
imp 14587 95
imp 586 14588
imp 14589 95
imp 954 14590
imp 14591 95
= 1990 605
imp 14593 95
imp 1976 14594
imp 14595 95
imp 14596 95
all 14597
imp 14598 95
imp 586 14599
imp 14600 95
imp 1989 14601
imp 14602 95
imp 14603 125
imp 14592 14604
all 14605
all 14606
spec 2006 20 3270
spec 14607 133 14608
spec 14581 8 14609
spec 14555 0 14610
mp 14531 14611 3270
+ 347 1
= 14613 20
imp 14614 95
imp 453 14615
imp 14616 95
imp 3741 14039
imp 14618 95
imp 14619 95
all 14620
imp 14621 95
imp 3737 14622
imp 14623 95
imp 1665 14624
imp 14625 95
imp 14513 14626
imp 14546 14566
all 14628
imp 12024 14592
all 14630
all 14631
spec 2016 20 3270
spec 14632 133 14633
spec 14629 0 14634
spec 14627 1 14635
= 1 133
imp 14637 95
spec 5745 133 5746
spec 118 133 3270
mp 5120 14639 14640
subst 212 1 133 3270 5754
mp 1060 3270 14642
intro 14643
mp 14638 14641 14644
mp 453 3270 14645
+ 1955 1
= 14647 0
subst 11419 347 1230 10578 11421
+ 1230 1
add0 1230
law 14651
= 14647 2
refl 14613
law 14654
subst 14653 347 1230 10578 14655
subst 14648 14650 1230 14652 14656
subst 14648 1230 347 14649 14657
subst 14648 347 20 3270 14658
mp 14614 14646 14659
intro 14660
mp 14617 14636 14661
mp 14520 14612 14662
subst 14509 8 0 14663 13791
subst 14508 347 20 3270 14664
mp 14507 3270 14665
intro 14666
= 6026 0
= 12252 0
= 12252 70
subst 1921 133 1 3270 7126
refl 54
law 14672
subst 14670 1 133 14671 14673
subst 14669 347 20 3270 14674
= 0 12252
subst 14676 54 1 5193 14673
subst 14668 1 54 14677 12253
subst 14668 54 20 14675 14678
= 167 1517
subst 14680 133 1 3270 13791
subst 14508 12252 20 14679 14681
mp 14507 3270 14682
intro 14683
mp 1103 14667 14684
intro 14685
dne 14686
mp 14507 3270 14687
intro 14688
gen 14689
mp 350 3270 14690
intro 14691
dne 14692
intro 14693
intro 14694
gen 14695
gen 14696
gen 14697
mp 2033 14506 14698
intro 14699
mp 954 3270 14362
spec 1982 0 3270
mp 2012 14702 3270
intro 14703
intro 14704
mp 1985 14701 14705
intro 14706
intro 14707
gen 14708
gen 14709
gen 14710
gen 14711
mp 2017 14700 14712
intro 14713
mp 586 12280 11711
mp 12088 3270 3270
intro 14716
intro 14717
mp 12090 3270 14718
intro 14719
dne 14720
mp 453 14721 14645
= 133 20
imp 14723 208
= 14532 605
imp 14725 95
imp 3741 14726
imp 14727 95
= 148 133
imp 14729 1962
imp 14730 95
imp 14728 14731
imp 12314 14732
spec 12344 20 12397
spec 14733 0 14734
mp 12305 14735 3270
mp 12084 14736 3270
mp 14723 3270 3270
intro 14738
intro 14739
mp 14724 14737 14740
intro 14741
dne 14742
intro 14743
mp 12081 3270 3270
intro 14745
intro 14746
mp 12083 3270 14747
intro 14748
dne 14749
mp 12081 14744 14750
intro 14751
mp 1954 3270 3270
intro 14753
intro 14754
mp 12083 3270 14755
intro 14756
dne 14757
mp 1954 14752 14758
intro 14759
mp 12084 14760 3270
mp 14723 3270 14761
intro 14762
gen 14763
mp 12086 14722 14764
intro 14765
dne 14766
intro 14767
mp 1978 14768 12455
intro 14769
mp 1976 14770 12463
intro 14771
mp 1981 14772 3270
mp 40 3270 14773
intro 14774
gen 14775
mp 1983 14715 14776
intro 14777
dne 14778
mp 125 3270 14779
intro 14780
mp 1989 3270 3270
intro 14782
intro 14783
mp 2000 3270 14784
intro 14785
dne 14786
mp 953 14787 3270
subst 1138 0 1 14788 4896
mp 954 3270 3270
intro 14790
intro 14791
mp 1987 3270 14792
intro 14793
dne 14794
mp 953 14795 3270
subst 1961 1 0 14789 14796
mp 125 3270 14797
intro 14798
mp 1016 14781 14799
intro 14800
dne 14801
intro 14802
intro 14803
gen 14804
gen 14805
gen 14806
gen 14807
mp 2007 14714 14808
intro 14809
= 288 214
imp 14811 95
all 14812
spec 431 148 3270
= 325 392
imp 14815 95
all 14816
imp 14817 95
= 325 654
imp 14819 95
all 14820
imp 14821 95
= 655 8
imp 14823 95
all 14824
imp 14825 95
imp 14826 338
imp 14822 14827
spec 14345 189 14346
spec 14828 148 14829
spec 14349 20 14350
mp 5105 14831 11706
mp 14818 14830 14832
intro 12410
intro 14834
mp 1949 3270 14835
intro 14836
dne 14837
mp 1944 14833 14838
mp 3737 14814 14839
= 148 20
imp 1703 95
imp 14841 14842
imp 14843 95
= 655 9
imp 14845 95
all 14846
imp 14847 95
* 214 148
+ 14849 133
= 14850 605
imp 14851 95
imp 14848 14852
imp 14853 95
* 214 20
+ 14855 8
= 14856 605
imp 14857 95
imp 194 14858
imp 14859 95
= 134 288
imp 14861 95
all 14862
imp 14863 95
= 1483 133
imp 14865 95
all 14866
imp 14867 95
= 1596 8
imp 14869 95
all 14870
imp 14871 95
= 11 605
imp 14873 95
all 14874
imp 14875 95
= 288 0
imp 14876 14877
imp 14872 14878
spec 235 148 3270
spec 14879 20 14880
= 758 189
imp 14882 95
all 14883
imp 14884 95
* 9 133
+ 14886 20
= 14887 612
+ 64 148
= 14889 612
imp 14890 457
imp 14888 14891
imp 14885 14892
= 655 392
imp 14894 95
all 14895
imp 14896 95
* 189 8
+ 14898 133
= 14899 783
+ 14396 288
= 14901 783
imp 14902 225
imp 14900 14903
imp 14897 14904
all 14905
= 6363 654
imp 14907 95
all 14908
imp 14909 95
+ 7785 148
= 14911 816
= 680 816
imp 14913 225
imp 14912 14914
imp 14910 14915
all 14916
all 14917
= 662 1389
= 665 1389
imp 14920 225
imp 14919 14921
imp 660 14922
all 14923
all 14924
all 14925
= 662 1604
= 665 1604
imp 14928 225
imp 14927 14929
imp 660 14930
all 14931
all 14932
all 14933
all 14934
spec 674 605 3270
spec 14935 0 14936
spec 14926 8 14937
spec 14918 133 14938
spec 14906 20 14939
spec 14893 148 14940
mp 194 14941 3270
mp 14857 14942 3270
mp 14851 14943 3270
mp 14868 14881 14944
= 6363 189
imp 14946 95
all 14947
imp 14948 95
* 9 288
+ 14950 148
= 14951 612
+ 64 20
= 14953 612
imp 14954 14876
imp 14952 14955
imp 14949 14956
= 3168 392
imp 14958 95
all 14959
imp 14960 95
+ 14898 288
= 14962 783
+ 14396 133
= 14964 783
imp 14965 225
imp 14963 14966
imp 14961 14967
all 14968
= 4476 654
imp 14970 95
all 14971
imp 14972 95
+ 7785 605
= 14974 816
imp 14975 14914
imp 14973 14976
all 14977
all 14978
spec 14926 133 14937
spec 14979 8 14980
spec 14969 148 14981
spec 14957 20 14982
mp 14848 14983 3270
mp 14851 14984 3270
mp 14857 14985 3270
mp 14864 14945 14986
mp 14841 3270 14987
+ 14849 8
= 14850 14989
= 13023 45
imp 14991 14841
= 6262 16
imp 14993 12338
all 14994
spec 49 133 3270
spec 14995 8 14996
spec 14992 14849 14997
= 14951 0
= 14887 14953
refl 148
law 15001
subst 2983 148 20 14987 15002
refl 14856
law 15004
subst 15000 20 148 15003 15005
= 0 14887
subst 15007 14856 605 3270 15005
subst 8537 14856 14989 15006 15008
subst 14999 605 14989 15009 3270
mp 14990 14998 15010
mp 1703 14988 15011
intro 15012
intro 15013
mp 14857 3270 3270
intro 15015
intro 15016
mp 14859 3270 15017
intro 15018
dne 15019
mp 14857 15014 15020
intro 15021
mp 194 3270 3270
intro 15023
intro 15024
mp 14859 3270 15025
intro 15026
dne 15027
mp 194 15022 15028
intro 15029
+ 1230 20
= 15031 612
imp 15032 95
imp 11690 15033
imp 15034 95
subst 15035 288 214 3270 3270
mp 14860 15030 15036
intro 15037
mp 14851 3270 3270
intro 15039
intro 15040
mp 14853 3270 15041
intro 15042
dne 15043
mp 14851 15038 15044
intro 15045
mp 14848 3270 3270
intro 15047
intro 15048
mp 14853 3270 15049
intro 15050
dne 15051
mp 14848 15046 15052
intro 15053
= 6363 8
imp 15055 95
all 15056
imp 15057 95
* 0 288
+ 15059 148
= 15060 612
imp 15061 95
imp 15058 15062
imp 15063 95
subst 15064 288 214 3270 3270
mp 14854 15054 15065
mp 14844 3270 15066
intro 15067
gen 15068
mp 14813 14840 15069
intro 15070
dne 15071
intro 15072
intro 15073
gen 15074
gen 15075
gen 15076
gen 15077
gen 15078
gen 15079
mp 1972 14810 15080
intro 15081
= 6363 1341
imp 15083 95
all 15084
imp 15085 95
+ 1346 288
= 20 15087
imp 15088 95
all 15089
imp 15090 95
imp 15091 95
imp 15086 15092
imp 15093 95
imp 15094 95
imp 1339 15095
imp 15096 95
imp 15097 95
imp 268 15098
imp 15099 95
imp 15100 95
all 15101
imp 15102 95
imp 15103 95
all 15104
imp 15105 95
imp 1679 1093
imp 15107 95
imp 15108 95
all 15109
imp 15110 95
imp 1103 1691
imp 1645 15112
imp 15113 95
imp 15111 15114
imp 15115 95
imp 15116 95
imp 1061 15117
imp 15118 95
imp 15119 95
imp 1664 15120
imp 15121 95
imp 15122 95
all 15123
imp 15124 95
imp 15125 1754
imp 15106 15126
imp 1434 6348
imp 15128 95
imp 15129 95
imp 268 15130
imp 15131 95
imp 15132 95
all 15133
imp 15134 95
imp 15135 95
all 15136
imp 15137 95
imp 7484 95
all 15139
imp 15140 95
imp 15141 1921
imp 15138 15142
all 15143
imp 1668 1254
imp 15145 95
imp 15146 95
imp 268 15147
imp 15148 95
imp 15149 95
all 15150
imp 15151 95
imp 15152 95
all 15153
imp 15154 95
imp 6252 1048
imp 15155 15156
all 15157
all 15158
imp 1388 15159
spec 1914 133 3270
spec 15160 20 15161
mp 1015 3270 3270
intro 15163
intro 15164
mp 1926 3270 15165
intro 15166
dne 15167
mp 1015 15162 15168
spec 15144 8 15169
spec 15127 0 15170
mp 1265 15171 3270
imp 2989 15125
imp 15173 3012
imp 15174 95
imp 15175 15125
imp 2989 15176
imp 5736 5733
imp 1054 15178
all 15179
spec 1919 8 3270
spec 15180 133 15181
spec 15177 0 15182
mp 1927 15183 3270
mp 1933 15184 3270
mp 1908 15172 15185
intro 15186
intro 15187
gen 15188
gen 15189
intro 15190
gen 15191
gen 15192
mp 1940 15082 15193
intro 15194
intro 5880
intro 15196
gen 15197
gen 15198
gen 15199
mp 1920 15195 15200
intro 15201
= 58 20
imp 15203 95
imp 1773 15204
imp 15205 95
imp 15206 95
all 15207
imp 15208 95
= 1017 57
imp 15210 95
all 15211
imp 15212 95
imp 15213 95
imp 2610 15214
imp 1015 15215
imp 15216 95
imp 15209 15217
imp 15218 95
imp 15219 95
imp 6087 15220
imp 15221 95
imp 15222 95
imp 1761 15223
imp 15224 95
imp 953 1060
imp 1462 1006
imp 15227 95
imp 15228 95
all 15229
imp 15230 95
imp 15231 1897
imp 15232 95
imp 15233 95
imp 15226 15234
imp 15235 95
imp 15236 95
imp 2788 15237
imp 15238 95
imp 2685 1921
all 15240
imp 15239 15241
imp 3308 1048
all 15243
imp 15122 15244
all 15245
imp 8237 1048
all 15247
imp 7484 15248
all 15249
all 15250
spec 1834 133 3270
spec 15251 8 15252
spec 15246 20 15253
spec 15242 57 15254
imp 212 1060
imp 1462 1863
imp 15257 95
imp 15258 95
all 15259
imp 15260 95
= 1422 57
imp 15262 95
all 15263
imp 15264 95
imp 15265 95
imp 213 15266
imp 1388 15267
imp 15268 95
imp 15261 15269
imp 15270 95
imp 15271 95
imp 15256 15272
imp 15273 95
imp 15274 95
imp 2788 15275
imp 15276 95
imp 1773 15277
imp 1388 15278
imp 776 1405
all 15280
all 15281
imp 15282 870
imp 15283 95
imp 15284 95
imp 268 15285
imp 15286 95
imp 15287 95
all 15288
imp 15289 95
imp 15290 95
all 15291
imp 15292 95
imp 1679 1863
imp 15294 95
imp 15295 95
all 15296
imp 15297 95
= 1647 57
imp 15299 95
all 15300
imp 15301 95
imp 15302 95
imp 213 15303
imp 1645 15304
imp 15305 95
imp 15298 15306
imp 15307 95
imp 15308 95
imp 1861 15309
imp 15310 95
imp 15311 95
imp 1664 15312
imp 15313 95
imp 15293 15314
imp 1645 15315
all 15316
spec 1888 133 3270
spec 15317 20 15318
spec 15279 8 15319
mp 1015 15320 3270
mp 1265 15321 3270
mp 15225 15255 15322
spec 15126 0 15323
mp 1908 15324 3270
intro 15325
intro 15326
gen 15327
gen 15328
intro 15329
gen 15330
gen 15331
mp 1915 15202 15332
intro 15333
imp 728 1137
imp 1015 15335
spec 10205 20 10206
spec 15336 57 15337
mp 1102 15338 3270
mp 1058 15339 3270
mp 10195 10196 15340
intro 15341
dne 15342
intro 15343
mp 1059 3270 15344
imp 1091 338
imp 1285 338
all 15347
spec 1839 20 3270
= 325 252
imp 15350 95
all 15351
imp 15352 95
imp 1137 338
imp 15353 15354
spec 14345 252 14346
spec 15355 20 15356
spec 123 57 3270
mp 15353 15357 15358
mp 1102 15359 3270
mp 586 15349 15360
spec 15348 8 15361
spec 15346 0 15362
mp 881 15363 3270
mp 338 5800 15364
mp 5742 15365 12554
intro 15366
mp 212 15367 3270
intro 15368
dne 15369
intro 15370
mp 1861 3270 15371
imp 59 95
imp 881 15373
imp 15374 95
spec 1866 0 3270
mp 881 3270 3270
spec 59 0 3270
mp 59 15377 15378
intro 15379
mp 15375 15376 15380
intro 15381
mp 1868 3270 15382
= 20 57
= 57 20
spec 5928 20 5929
mp 1102 15386 3270
subst 1754 20 57 3270 8412
mp 15385 15387 15388
intro 15389
spec 1859 20 3270
mp 1872 15391 3270
mp 15384 15390 15392
intro 15393
intro 15394
intro 15395
mp 1875 15383 15396
intro 15397
mp 1878 15372 15398
intro 15399
mp 1881 15345 15400
intro 15401
intro 15402
intro 15403
gen 15404
gen 15405
gen 15406
mp 1889 15334 15407
intro 15408
spec 1853 0 3270
spec 1852 57 15410
mp 1858 15411 3270
mp 103 15412 11182
intro 15413
gen 15414
mp 1860 15409 15415
intro 15416
imp 373 1961
imp 142 15418
spec 235 8 3270
spec 15419 0 15420
imp 213 142
imp 1107 15422
spec 1843 8 3270
spec 15423 0 15424
mp 1154 15425 3270
mp 213 15426 3270
mp 129 15421 15427
spec 1843 0 3270
spec 1842 8 15429
mp 377 15430 3270
mp 2610 15431 3270
mp 225 15428 15432
mp 125 3270 15433
intro 15434
subst 125 1 8 6947 3270
intro 15436
= 54 20
imp 15438 95
all 15439
imp 15440 95
spec 1849 8 3270
subst 509 0 1 3270 3270
mp 15441 15442 15443
mp 951 15437 15444
subst 1138 0 8 15445 4896
mp 125 3270 15446
intro 15447
mp 213 15435 15448
intro 15449
dne 15450
mp 125 3270 15451
intro 15452
subst 1961 1 0 12554 3270
intro 15454
spec 1849 0 3270
subst 377 8 1 3270 3270
mp 1848 15456 15457
mp 212 15455 15458
mp 125 3270 15459
intro 15460
mp 2610 15453 15461
intro 15462
dne 15463
intro 15464
intro 15465
gen 15466
gen 15467
mp 1854 15417 15468
intro 15469
subst 14676 54 8 3270 14673
subst 1961 54 1 5193 15471
mp 951 3270 15472
intro 15473
gen 15474
mp 1847 3270 15475
intro 15476
dne 15477
intro 15478
gen 15479
mp 1850 15470 15480
intro 15481
all 2019
imp 15483 95
= 134 169
imp 15485 95
all 15486
imp 15487 95
= 149 167
imp 15489 95
all 15490
imp 15491 95
= 168 8
imp 15493 95
all 15494
imp 15495 95
imp 15496 728
imp 15492 15497
imp 129 13969
imp 4014 15499
all 15500
spec 146 20 3270
spec 15501 76 15502
spec 15498 8 15503
= 149 1955
imp 15505 95
all 15506
imp 15507 95
imp 338 15508
spec 368 20 3270
spec 15509 0 15510
mp 338 15511 12497
mp 15488 15504 15512
imp 12925 15496
spec 131 76 3270
spec 15514 8 15515
mp 1151 15516 3270
mp 15484 15513 15517
intro 15518
= 169 347
subst 15520 0 1 3270 11150
subst 12925 8772 1 12061 15521
subst 1961 76 1 15522 12938
mp 951 3270 15523
intro 15524
mp 213 15519 15525
mp 138 3270 15526
intro 15527
gen 15528
mp 1153 3270 15529
intro 15530
dne 15531
intro 15532
intro 15533
gen 15534
gen 15535
mp 1844 15482 15536
intro 15537
imp 1229 338
all 15539
imp 1837 15540
all 15541
imp 1202 338
all 15543
ind 1837
imp 7767 1046
spec 1204 8 3270
spec 15546 0 15547
mp 1202 15548 3270
subst 1138 0 57 15549 4896
spec 113 57 3270
subst 338 57 0 15550 15551
intro 15552
gen 15553
mp 15544 15545 15554
imp 5960 1077
all 15556
all 15557
imp 15558 7320
imp 15559 95
imp 15560 95
imp 268 15561
imp 15562 95
imp 15563 95
all 15564
imp 15565 95
imp 15566 95
all 15567
imp 15568 95
= 8 10561
imp 15570 95
imp 1773 15571
imp 15572 95
imp 15573 95
all 15574
imp 15575 95
imp 15569 15576
imp 886 974
all 15578
all 15579
imp 15580 1218
imp 15581 95
imp 15582 95
imp 268 15583
imp 15584 95
imp 15585 95
all 15586
imp 15587 95
imp 15588 95
all 15589
imp 15590 95
= 8 15059
imp 15592 95
imp 1419 15593
imp 15594 95
imp 15595 95
all 15596
imp 15597 95
imp 15591 15598
all 15599
spec 1240 20 3270
spec 15600 8 15601
spec 15577 0 15602
mp 1229 15603 3270
mp 1231 3270 3270
intro 15605
intro 15606
mp 1233 3270 15607
intro 15608
dne 15609
subst 1048 8 1230 15610 5939
spec 345 0 3270
spec 344 133 15612
imp 1773 338
spec 15614 0 3270
mp 1091 3270 3270
intro 15616
intro 15617
mp 1233 3270 15618
intro 15619
dne 15620
mp 1091 15615 15621
mp 338 15613 15622
mp 453 15623 3270
subst 338 1230 8 15611 15624
mp 334 3270 15625
intro 15626
gen 15627
mp 1236 15604 15628
intro 15629
dne 15630
intro 15631
gen 15632
intro 15633
gen 15634
mp 15542 15555 15635
intro 15636
gen 15637
mp 1840 15538 15638
intro 15639
imp 2507 2470
imp 15641 95
imp 15642 95
all 15643
imp 15644 95
imp 15645 2484
imp 15646 95
imp 15647 95
imp 2633 15648
imp 15649 95
imp 15650 95
imp 2493 15651
imp 15652 95
imp 7567 2635
imp 15654 95
imp 15655 95
all 15656
imp 15657 95
imp 15658 2643
imp 15659 95
imp 15660 95
imp 2767 15661
imp 15662 95
imp 15663 95
imp 7556 15664
imp 15665 95
= 20 148
imp 15666 15667
imp 15653 15668
imp 3626 2792
imp 15670 95
imp 15671 95
all 15672
imp 15673 95
imp 15674 8985
imp 15675 95
imp 15676 95
imp 4179 15677
imp 15678 95
imp 15679 95
imp 3612 15680
imp 15681 95
imp 15682 7604
imp 9457 15683
all 15684
all 15685
imp 3076 1060
= 1230 816
imp 15688 95
imp 8263 15689
imp 15690 95
imp 15691 95
all 15692
imp 15693 95
= 3491 133
imp 15695 95
all 15696
imp 15697 95
imp 15698 95
imp 3141 15699
imp 3490 15700
imp 15701 95
imp 15694 15702
imp 15703 95
imp 15704 95
imp 15687 15705
imp 15706 95
imp 15707 95
imp 8249 15708
imp 15709 95
imp 3481 3131
imp 15711 95
imp 15712 95
all 15713
imp 15714 95
imp 15715 9044
imp 15716 95
imp 15717 95
imp 4301 15718
imp 15719 95
imp 15720 95
imp 3450 15721
imp 15722 95
imp 15723 1703
imp 15710 15724
all 15725
all 15726
all 15727
imp 4100 1636
imp 15729 95
imp 15730 95
all 15731
imp 15732 95
= 4113 133
imp 15734 95
all 15735
imp 15736 95
imp 15737 95
imp 1646 15738
imp 4111 15739
imp 15740 95
imp 15733 15741
imp 15742 95
imp 15743 95
imp 1603 15744
imp 15745 95
imp 15746 95
imp 4067 15747
imp 15748 95
imp 9120 1703
imp 15749 15750
all 15751
all 15752
all 15753
all 15754
spec 1710 288 3270
spec 15755 148 15756
spec 15728 8 15757
spec 15686 0 15758
spec 7651 133 15759
spec 15669 20 15760
mp 1702 15761 3270
mp 1663 15762 3270
mp 12067 3270 15763
intro 15764
gen 15765
mp 1827 3270 15766
intro 15767
dne 15768
intro 15769
gen 15770
intro 15771
gen 15772
gen 15773
gen 15774
gen 15775
mp 1835 15640 15776
intro 15777
mp 1816 3270 3270
intro 15779
intro 15780
mp 1818 3270 15781
intro 15782
dne 15783
mp 1794 15784 3270
subst 1138 0 1 15785 4896
subst 1961 1 0 15786 7818
mp 125 3270 15787
intro 15788
imp 1462 2635
imp 15790 95
imp 15791 95
all 15792
imp 15793 95
imp 15794 2855
imp 15795 95
imp 15796 95
imp 2437 15797
imp 15798 95
imp 15799 95
imp 2788 15800
imp 15801 95
imp 15802 95
all 15803
imp 15804 95
imp 2866 1961
imp 15805 15806
imp 6101 2821
imp 15808 95
imp 15809 95
all 15810
imp 15811 95
imp 15812 8044
imp 15813 95
imp 15814 95
imp 2819 15815
imp 15816 95
imp 15817 95
imp 6086 15818
imp 15819 95
imp 15820 95
all 15821
imp 15822 95
imp 8055 125
imp 15823 15824
all 15825
imp 2507 1093
imp 15827 95
imp 15828 95
all 15829
imp 15830 95
imp 15831 3235
imp 15832 95
imp 15833 95
imp 1489 15834
imp 15835 95
imp 15836 95
imp 2493 15837
imp 15838 95
imp 15839 95
all 15840
imp 15841 95
imp 3246 125
imp 15842 15843
all 15844
all 15845
spec 1752 20 3270
spec 15846 133 15847
spec 15826 8 15848
spec 15807 0 15849
mp 1792 15850 7832
mp 1815 3270 3270
intro 15852
intro 15853
mp 1818 3270 15854
intro 15855
dne 15856
mp 1760 15857 3270
mp 1814 15851 15858
mp 125 3270 15859
intro 15860
mp 1794 15789 15861
intro 15862
dne 15863
intro 15864
intro 15865
gen 15866
gen 15867
gen 15868
gen 15869
mp 1825 15778 15870
intro 15871
imp 6101 1681
imp 15873 95
imp 15874 95
all 15875
imp 15876 95
imp 15877 1694
imp 15878 95
imp 15879 95
imp 1762 15880
imp 15881 95
imp 15882 95
imp 6086 15883
imp 15884 95
imp 15885 95
all 15886
= 1517 288
imp 15888 95
imp 1634 15889
imp 15890 95
imp 15891 95
all 15892
imp 15893 95
imp 1646 7868
imp 1645 15895
imp 15896 95
imp 15894 15897
imp 15898 95
imp 15899 95
imp 1603 15900
imp 15901 95
imp 15902 95
imp 1601 15903
imp 15904 95
imp 2468 2635
imp 15906 95
imp 15907 95
all 15908
imp 15909 95
imp 15910 2643
imp 15911 95
imp 15912 95
imp 2437 15913
imp 15914 95
imp 15915 95
imp 2436 15916
imp 15917 95
imp 15918 14729
imp 7590 15919
= 10561 612
imp 15921 95
imp 3129 15922
imp 15923 95
imp 15924 95
all 15925
imp 15926 95
= 3142 148
imp 15928 95
all 15929
imp 15930 95
imp 15931 95
imp 2827 15932
imp 3140 15933
imp 15934 95
imp 15927 15935
imp 15936 95
imp 15937 95
imp 3878 15938
imp 15939 95
imp 15940 95
imp 3075 15941
imp 15942 95
imp 7648 12338
imp 15943 15944
all 15945
imp 4537 9441
imp 15947 95
imp 15948 95
all 15949
imp 15950 95
imp 15951 9449
imp 15952 95
imp 15953 95
imp 4029 15954
imp 15955 95
imp 15956 95
imp 4501 15957
imp 15958 95
imp 15682 12354
imp 15959 15960
all 15961
all 15962
spec 15728 133 15757
spec 15963 8 15964
spec 15946 20 15965
spec 15920 0 15966
mp 15905 15967 3270
mp 15885 15968 3270
mp 14723 3270 15969
intro 15970
gen 15971
mp 15887 3270 15972
intro 15973
dne 15974
mp 40 3270 15975
intro 15976
gen 15977
mp 1729 3270 15978
intro 15979
dne 15980
intro 15981
intro 15982
gen 15983
gen 15984
gen 15985
gen 15986
mp 1753 15872 15987
intro 15988
imp 1600 95
= 11 288
imp 15991 95
all 15992
imp 15993 95
imp 15994 13990
imp 13969 15995
spec 235 133 3270
spec 15996 8 15997
imp 1634 2323
all 15999
imp 16000 1468
imp 1468 16000
imp 16002 95
imp 16001 16003
imp 1679 1680
all 16005
imp 2507 2634
all 16007
imp 7567 2702
all 16009
imp 16010 14868
imp 14868 16010
imp 16012 95
imp 16011 16013
imp 16014 95
imp 2517 16015
imp 16008 16016
imp 2430 16017
imp 2417 16018
imp 3289 2820
all 16020
imp 3129 2421
all 16022
= 1596 20
imp 16024 95
all 16025
imp 16026 95
imp 16023 16027
imp 16027 16023
imp 16029 95
imp 16028 16030
imp 16031 95
imp 3147 16032
imp 16021 16033
imp 2827 16034
imp 3140 16035
all 16036
imp 3626 1005
all 16038
imp 4537 590
all 16040
= 2431 20
imp 16042 95
all 16043
imp 16044 95
imp 16041 16045
imp 16045 16041
imp 16047 95
imp 16046 16048
imp 16049 95
imp 3414 16050
imp 16039 16051
imp 1016 16052
imp 3408 16053
all 16054
all 16055
imp 3481 1005
all 16057
imp 8263 590
all 16059
imp 16060 1468
imp 1468 16060
imp 16062 95
imp 16061 16063
imp 16064 95
imp 3496 16065
imp 16058 16066
imp 1016 16067
imp 3490 16068
all 16069
all 16070
all 16071
spec 1481 288 3270
spec 16072 133 16073
spec 16056 148 16074
spec 16037 8 16075
spec 16019 0 16076
= 2431 8
imp 16078 95
all 16079
imp 16080 95
imp 16081 95
imp 16082 2775
spec 652 288 3270
spec 16083 57 16084
mp 15990 16085 3270
mp 1645 16077 16086
mp 1646 16087 3270
imp 2651 16008
imp 7648 16021
all 16090
imp 3626 1006
imp 16092 95
imp 16093 95
all 16094
imp 16095 95
imp 1016 3414
imp 3408 16097
imp 16098 95
imp 16096 16099
imp 16100 95
imp 16101 95
imp 954 16102
imp 16103 95
imp 16104 95
imp 3612 16105
imp 16106 95
imp 16107 16039
all 16108
all 16109
spec 1552 288 3270
spec 16110 148 16111
spec 16091 8 16112
spec 16089 0 16113
mp 1702 16114 3270
mp 16006 16088 16115
imp 2651 2642
imp 7648 7639
all 16118
imp 16107 16098
all 16120
all 16121
spec 1557 288 3270
spec 16122 148 16123
spec 16119 8 16124
spec 16117 0 16125
mp 1702 16126 3270
mp 1645 16127 16086
mp 1646 16128 3270
mp 1691 16116 16129
mp 16001 3270 3270
intro 16131
intro 16132
mp 16004 16130 16133
intro 16134
dne 16135
imp 15666 16010
imp 3289 2421
all 16138
imp 7648 16139
all 16140
imp 3626 590
all 16142
imp 16107 16143
all 16144
all 16145
spec 1564 288 3270
spec 16146 148 16147
spec 16141 133 16148
spec 16137 20 16149
mp 1663 16150 3270
mp 16000 16136 16151
mp 1468 15998 16152
imp 1679 2323
all 16154
imp 16155 3863
imp 3863 16155
imp 16157 95
imp 16156 16158
imp 1634 1635
all 16160
imp 7567 2634
all 16162
imp 2507 2702
all 16164
imp 16165 14864
imp 14864 16165
imp 16167 95
imp 16166 16168
imp 16169 95
imp 2517 16170
imp 16163 16171
imp 2430 16172
imp 2417 16173
imp 3709 2421
all 16175
imp 16176 1468
imp 1468 16176
imp 16178 95
imp 16177 16179
imp 16180 95
imp 3147 16181
imp 16021 16182
imp 2827 16183
imp 3140 16184
all 16185
imp 3810 590
all 16187
imp 16188 4014
imp 4014 16188
imp 16190 95
imp 16189 16191
imp 16192 95
imp 3414 16193
imp 16039 16194
imp 1016 16195
imp 3408 16196
all 16197
all 16198
spec 16072 8 16073
spec 16199 148 16200
spec 16186 133 16201
spec 16174 20 16202
mp 1645 16203 16086
mp 1646 16204 3270
imp 15666 16163
spec 16091 133 16112
spec 16206 20 16207
mp 1663 16208 3270
mp 16161 16205 16209
imp 15666 2642
spec 16119 133 16124
spec 16211 20 16212
mp 1663 16213 3270
mp 1645 16214 16086
mp 1646 16215 3270
mp 1652 16210 16216
mp 16156 3270 3270
intro 16218
intro 16219
mp 16159 16217 16220
intro 16221
dne 16222
imp 2651 16165
spec 16141 8 16148
spec 16224 0 16225
mp 1702 16226 3270
mp 16155 16223 16227
mp 3863 16153 16228
mp 1703 3270 16229
intro 16230
imp 2507 1569
imp 16232 95
imp 16233 95
all 16234
imp 16235 95
imp 16236 7065
imp 16237 95
imp 16238 95
imp 8739 16239
imp 16240 95
imp 16241 95
imp 2493 16242
imp 16243 95
imp 16244 953
imp 3289 1569
imp 16246 95
imp 16247 95
all 16248
imp 16249 95
imp 1575 3147
imp 3140 16251
imp 16252 95
imp 16250 16253
imp 16254 95
imp 16255 95
imp 1567 16256
imp 16257 95
imp 16258 95
imp 3275 16259
imp 16260 95
imp 16261 951
all 16262
spec 1589 288 3270
spec 16263 8 16264
spec 16245 0 16265
imp 212 953
= 1517 8
imp 16268 95
imp 2507 16269
imp 16270 95
imp 16271 95
all 16272
imp 16273 95
imp 213 2481
imp 2417 16275
imp 16276 95
imp 16274 16277
imp 16278 95
imp 16279 95
imp 16267 16280
imp 16281 95
imp 16282 95
imp 2493 16283
imp 16284 95
subst 16285 148 1 3270 3270
mp 7180 16266 16286
subst 1048 8 1 16287 5939
imp 11464 95
imp 1634 16289
imp 16290 95
imp 16291 95
all 16292
imp 16293 95
imp 1575 1652
imp 1645 16295
imp 16296 95
imp 16294 16297
imp 16298 95
imp 16299 95
imp 8561 16300
imp 16301 95
imp 16302 95
imp 1601 16303
imp 16304 95
imp 7567 1569
imp 16306 95
imp 16307 95
all 16308
imp 16309 95
imp 16310 7065
imp 16311 95
imp 16312 95
imp 7019 16313
imp 16314 95
imp 16315 95
imp 7556 16316
imp 16317 95
imp 16318 1602
spec 16263 133 16264
spec 16319 20 16320
imp 212 1602
= 10561 8
imp 16323 95
imp 7567 16324
imp 16325 95
imp 16326 95
all 16327
imp 16328 95
= 2476 148
imp 16330 95
all 16331
imp 16332 95
imp 16333 95
imp 213 16334
imp 2417 16335
imp 16336 95
imp 16329 16337
imp 16338 95
imp 16339 95
imp 16322 16340
imp 16341 95
imp 16342 95
imp 7556 16343
imp 16344 95
subst 16345 148 1 3270 3270
mp 16305 16321 16346
subst 13990 1 8 16288 16347
mp 1703 3270 16348
intro 16349
mp 1646 16231 16350
intro 16351
dne 16352
mp 1703 3270 16353
intro 16354
imp 2651 2493
imp 7648 3275
all 16357
imp 16107 3612
all 16359
all 16360
spec 1594 288 3270
spec 16361 148 16362
spec 16358 8 16363
spec 16356 0 16364
mp 1702 16365 3270
mp 1600 16366 3270
subst 1048 8 1 16367 5939
imp 15666 7556
spec 16358 133 16363
spec 16369 20 16370
mp 1663 16371 3270
mp 1600 16372 3270
subst 13990 1 8 16368 16373
mp 1703 3270 16374
intro 16375
mp 15990 16355 16376
intro 16377
dne 16378
intro 16379
intro 16380
gen 16381
gen 16382
gen 16383
gen 16384
gen 16385
gen 16386
mp 1711 15989 16387
intro 16388
mp 950 3270 3270
intro 16390
mp 1024 3270 3270
intro 16392
intro 16393
mp 1026 3270 16394
intro 16395
dne 16396
mp 1024 16391 16397
intro 16398
mp 1011 3270 3270
intro 16400
intro 16401
mp 1026 3270 16402
intro 16403
dne 16404
mp 1011 16399 16405
intro 16406
mp 1027 3270 3270
intro 16408
intro 16409
mp 1029 3270 16410
intro 16411
dne 16412
mp 1027 16407 16413
intro 16414
mp 1029 3270 14792
intro 16416
dne 16417
mp 954 16415 16418
intro 16419
mp 1030 3270 3270
intro 16421
intro 16422
mp 1032 3270 16423
intro 16424
dne 16425
mp 1030 16420 16426
intro 16427
mp 952 3270 3270
intro 16429
intro 16430
mp 1032 3270 16431
intro 16432
dne 16433
mp 952 16428 16434
intro 16435
mp 1033 16436 3270
intro 16437
intro 16438
gen 16439
gen 16440
gen 16441
gen 16442
mp 1595 16389 16443
intro 16444
mp 1566 3270 5754
intro 16446
mp 1577 3270 3270
intro 16448
intro 16449
mp 1579 3270 16450
intro 16451
dne 16452
mp 1577 16447 16453
intro 16454
mp 1574 3270 3270
intro 16456
intro 16457
mp 1579 3270 16458
intro 16459
dne 16460
mp 1574 16455 16461
intro 16462
mp 1580 3270 3270
intro 16464
intro 16465
mp 1582 3270 16466
intro 16467
dne 16468
mp 1580 16463 16469
intro 16470
mp 1567 3270 3270
intro 16472
intro 16473
mp 1582 3270 16474
intro 16475
dne 16476
mp 1567 16471 16477
intro 16478
mp 1583 3270 3270
intro 16480
intro 16481
mp 1585 3270 16482
intro 16483
dne 16484
mp 1583 16479 16485
intro 16486
mp 1059 3270 3270
intro 16488
intro 16489
mp 1585 3270 16490
intro 16491
dne 16492
mp 1059 16487 16493
intro 16494
mp 1586 16495 3270
intro 16496
gen 16497
gen 16498
gen 16499
mp 1590 16445 16500
intro 16501
spec 588 8 3270
imp 1516 1518
imp 1663 16504
imp 7567 2470
imp 16506 95
imp 16507 95
all 16508
imp 16509 95
imp 16510 2484
imp 16511 95
imp 16512 95
imp 2767 16513
imp 16514 95
imp 16515 95
imp 7556 16516
imp 16517 95
imp 1634 1680
imp 16518 16519
all 16520
imp 3670 7858
imp 16522 95
imp 16523 95
all 16524
imp 16525 95
imp 16526 9430
imp 16527 95
imp 16528 95
imp 2819 16529
imp 16530 95
imp 16531 95
imp 3656 16532
imp 16533 95
imp 2669 2634
imp 16534 16535
all 16536
all 16537
imp 3399 1519
imp 16539 95
imp 16540 95
all 16541
imp 16542 95
= 3409 20
imp 16544 95
all 16545
imp 16546 95
imp 16547 95
imp 1103 16548
imp 3408 16549
imp 16550 95
imp 16543 16551
imp 16552 95
imp 16553 95
imp 1489 16554
imp 16555 95
imp 16556 95
imp 3368 16557
imp 16558 95
imp 3289 1005
imp 16559 16560
all 16561
all 16562
all 16563
spec 1546 148 3270
spec 16564 133 16565
spec 16538 20 16566
spec 16521 8 16567
spec 16505 0 16568
mp 1540 16569 3270
mp 1004 16570 3270
mp 1005 16503 16571
intro 16572
intro 16573
gen 16574
intro 16575
gen 16576
gen 16577
gen 16578
gen 16579
mp 1565 16502 16580
intro 16581
mp 1016 15163 3270
intro 16583
mp 1024 16584 16397
intro 16585
mp 1011 16586 16405
intro 16587
mp 1027 16588 16413
intro 16589
mp 954 16590 16418
intro 16591
mp 1030 16592 16426
intro 16593
mp 952 16594 16434
intro 16595
mp 1033 16596 3270
intro 16597
intro 16598
intro 16599
gen 16600
gen 16601
gen 16602
gen 16603
mp 1558 16582 16604
intro 16605
intro 16571
gen 16607
intro 16608
gen 16609
gen 16610
gen 16611
gen 16612
mp 1553 16606 16613
intro 16614
= 10525 148
imp 1492 1355
imp 16617 95
imp 16618 95
imp 268 16619
imp 16620 95
imp 16621 95
all 16622
imp 16623 95
imp 16624 95
all 16625
imp 16626 95
imp 1623 6348
imp 16628 95
imp 16629 95
imp 268 16630
imp 16631 95
imp 16632 95
all 16633
imp 16634 95
imp 16635 95
all 16636
imp 16637 95
imp 1634 125
imp 16638 16639
imp 4475 10389
imp 16641 95
imp 16642 95
imp 268 16643
imp 16644 95
imp 16645 95
all 16646
imp 16647 95
imp 16648 95
all 16649
imp 16650 95
imp 7567 125
imp 16651 16652
all 16653
imp 3278 1254
imp 16655 95
imp 16656 95
imp 268 16657
imp 16658 95
imp 16659 95
all 16660
imp 16661 95
imp 16662 95
all 16663
imp 16664 95
imp 3289 125
imp 16665 16666
all 16667
all 16668
spec 1270 288 3270
spec 16669 133 16670
spec 16654 0 16671
spec 16640 8 16672
mp 1516 16673 3270
mp 16627 16674 3270
subst 1635 0 8 16675 3270
intro 16676
mp 1518 3270 3270
intro 16678
intro 16679
mp 1520 3270 16680
intro 16681
dne 16682
mp 1518 16677 16683
intro 16684
mp 1516 3270 3270
intro 16686
intro 16687
mp 1520 3270 16688
intro 16689
dne 16690
mp 1516 16685 16691
intro 16692
mp 1521 16693 3270
mp 16616 3270 16694
intro 16695
gen 16696
mp 1523 3270 16697
intro 16698
dne 16699
intro 16700
mp 1531 3270 3270
intro 16702
intro 16703
mp 1533 3270 16704
intro 16705
dne 16706
mp 1531 16701 16707
intro 16708
mp 1524 3270 3270
intro 16710
intro 16711
mp 1533 3270 16712
intro 16713
dne 16714
mp 1524 16709 16715
intro 16716
mp 1534 3270 3270
intro 16718
intro 16719
mp 1536 3270 16720
intro 16721
dne 16722
mp 1534 16717 16723
intro 16724
mp 1489 3270 3270
intro 16726
intro 16727
mp 1536 3270 16728
intro 16729
dne 16730
mp 1489 16725 16731
intro 16732
mp 1537 3270 3270
intro 16734
intro 16735
mp 1539 3270 16736
intro 16737
dne 16738
mp 1537 16733 16739
intro 16740
mp 1488 3270 3270
intro 16742
intro 16743
mp 1539 3270 16744
intro 16745
dne 16746
mp 1488 16741 16747
intro 16748
mp 1540 16749 3270
intro 16750
intro 16751
gen 16752
gen 16753
gen 16754
gen 16755
gen 16756
mp 1547 16615 16757
intro 16758
imp 1419 95
all 16760
imp 776 1620
all 16762
all 16763
imp 16764 870
imp 16765 95
imp 16766 95
imp 268 16767
imp 16768 95
imp 16769 95
all 16770
imp 16771 95
imp 16772 95
all 16773
imp 16774 95
imp 16775 95
all 16776
imp 16777 95
spec 928 148 3270
spec 16778 8 16779
imp 7033 95
all 16781
imp 776 2454
all 16783
all 16784
imp 16785 870
imp 16786 95
imp 16787 95
imp 268 16788
imp 16789 95
imp 16790 95
all 16791
imp 16792 95
imp 16793 95
all 16794
imp 16795 95
imp 16796 95
all 16797
imp 16798 95
spec 928 288 3270
spec 16799 148 16800
= 13203 288
imp 16802 95
all 16803
imp 16804 95
= 13203 2343
imp 16806 95
all 16807
imp 16808 95
* 13367 0
= 16810 169
imp 16811 95
all 16812
imp 16813 95
imp 16814 3146
imp 1016 16815
* 167 0
= 16817 1955
imp 16818 95
all 16819
imp 16820 95
imp 16821 1154
imp 1103 16822
all 16823
spec 1383 8 3270
spec 16824 605 16825
spec 16816 20 16826
subst 3015 10525 148 3270 11467
subst 14877 10525 1 11465 16828
mp 1602 3270 16829
intro 16830
mp 2610 16827 16831
= 16810 8
imp 16833 95
all 16834
imp 16835 95
subst 16836 148 10525 16828 3270
mp 16809 16832 16837
mp 7578 3270 16838
intro 16839
= 13203 8
imp 16841 95
all 16842
imp 16843 95
= 16810 20
imp 16845 95
all 16846
imp 16847 95
imp 1154 16836
imp 16848 16849
* 13540 0
= 16851 20
imp 16852 95
all 16853
imp 16854 95
= 16851 8
imp 16856 95
all 16857
imp 16858 95
imp 1154 16859
imp 16855 16860
all 16861
spec 1158 1160 3270
spec 16862 0 16863
spec 16850 148 16864
s 13540
+ 16866 0
= 16867 6170
imp 16868 95
all 16869
imp 16870 95
+ 6175 13540
= 20 16872
imp 16873 95
all 16874
imp 16875 95
imp 16876 95
imp 16871 16877
imp 16878 95
imp 16879 95
imp 6167 16880
imp 16881 95
imp 16882 95
imp 268 16883
imp 16884 95
imp 16885 95
all 16886
imp 16887 95
imp 16888 95
all 16889
imp 16890 95
= 655 605
imp 16892 95
all 16893
imp 16894 95
= 6363 612
imp 16896 95
all 16897
imp 16898 95
= 190 3102
imp 16900 95
all 16901
imp 16902 95
imp 16903 2454
all 16904
all 16905
* 288 1389
s 16907
+ 16908 0
s 1435
* 16910 8
s 16911
= 16909 16912
imp 16913 95
all 16914
imp 16915 95
* 0 16912
+ 16917 16907
= 20 16918
imp 16919 95
all 16920
imp 16921 95
imp 16922 95
imp 16916 16923
imp 16924 95
imp 16925 95
imp 16906 16926
imp 16927 95
imp 16928 95
imp 268 16929
imp 16930 95
imp 16931 95
all 16932
imp 16933 95
imp 16934 95
all 16935
imp 16936 95
imp 7098 16836
imp 16937 16938
imp 16899 16939
= 3168 783
imp 16941 95
all 16942
imp 16943 95
= 190 4510
imp 16945 95
all 16946
imp 16947 95
imp 16948 3098
all 16949
all 16950
s 3783
* 16952 8
s 16953
= 655 16954
imp 16955 95
all 16956
imp 16957 95
* 0 16954
+ 16959 148
= 20 16960
imp 16961 95
all 16962
imp 16963 95
imp 16964 95
imp 16958 16965
imp 16966 95
imp 16967 95
imp 16951 16968
imp 16969 95
imp 16970 95
imp 268 16971
imp 16972 95
imp 16973 95
all 16974
imp 16975 95
imp 16976 95
all 16977
imp 16978 95
imp 6490 1154
imp 16979 16980
imp 16944 16981
all 16982
= 4476 133
imp 16984 95
all 16985
imp 16986 95
= 190 4568
imp 16988 95
all 16989
imp 16990 95
imp 16991 3385
all 16992
all 16993
s 3102
* 16995 8
s 16996
= 655 16997
imp 16998 95
all 16999
imp 17000 95
* 0 16997
+ 17002 148
= 20 17003
imp 17004 95
all 17005
imp 17006 95
imp 17007 95
imp 17001 17008
imp 17009 95
imp 17010 95
imp 16994 17011
imp 17012 95
imp 17013 95
imp 268 17014
imp 17015 95
imp 17016 95
all 17017
imp 17018 95
imp 17019 95
all 17020
imp 17021 95
imp 3626 1154
imp 17022 17023
imp 16987 17024
all 17025
all 17026
imp 3948 1355
imp 17028 95
imp 17029 95
imp 268 17030
imp 17031 95
imp 17032 95
all 17033
imp 17034 95
imp 17035 95
all 17036
imp 17037 95
imp 3481 1154
imp 17038 17039
imp 153 17040
all 17041
all 17042
all 17043
spec 1373 605 3270
spec 17044 392 17045
spec 17027 288 17046
spec 16983 1160 17047
spec 16940 0 17048
= 1596 148
imp 17050 95
all 17051
imp 17052 95
imp 17053 95
spec 16083 133 16084
mp 17054 17055 3270
mp 16895 17049 17056
imp 6090 1355
imp 17058 95
imp 17059 95
imp 268 17060
imp 17061 95
imp 17062 95
all 17063
imp 17064 95
imp 17065 95
all 17066
imp 17067 95
* 133 1389
s 17069
+ 17070 0
= 17071 16912
imp 17072 95
all 17073
imp 17074 95
+ 16917 17069
= 20 17076
imp 17077 95
all 17078
imp 17079 95
imp 17080 95
imp 17075 17081
imp 17082 95
imp 17083 95
imp 16906 17084
imp 17085 95
imp 17086 95
imp 268 17087
imp 17088 95
imp 17089 95
all 17090
imp 17091 95
imp 17092 95
all 17093
imp 17094 95
imp 2468 17095
imp 776 3098
all 17097
all 17098
imp 17099 870
imp 17100 95
imp 17101 95
imp 268 17102
imp 17103 95
imp 17104 95
all 17105
imp 17106 95
imp 17107 95
all 17108
imp 17109 95
imp 886 3098
all 17111
all 17112
* 133 1604
s 17114
+ 17115 0
= 17116 895
imp 17117 95
all 17118
imp 17119 95
+ 900 17114
= 20 17121
imp 17122 95
all 17123
imp 17124 95
imp 17125 95
imp 17120 17126
imp 17127 95
imp 17128 95
imp 17113 17129
imp 17130 95
imp 17131 95
imp 268 17132
imp 17133 95
imp 17134 95
all 17135
imp 17136 95
imp 17137 95
all 17138
imp 17139 95
imp 17110 17140
all 17141
spec 923 605 3270
spec 17142 133 17143
spec 17096 8 17144
mp 17068 17145 3270
mp 16891 17057 17146
mp 7033 17147 3270
mp 16844 16865 17148
imp 7098 2323
spec 17150 0 3270
mp 7033 17151 3270
mp 461 17149 17152
mp 16805 16840 17153
intro 17154
imp 2468 1635
spec 17156 8 3270
mp 17068 17157 3270
mp 16616 17155 17158
mp 95 3270 17159
intro 17160
gen 17161
mp 16782 16801 17162
intro 17163
dne 17164
mp 95 3270 17165
intro 17166
gen 17167
mp 16761 16780 17168
intro 17169
dne 17170
intro 17171
dne 17172
intro 17173
mp 1469 3270 17174
imp 6101 95
all 17176
spec 16799 20 16800
imp 1154 1021
imp 13842 17179
all 17180
spec 1158 8 3270
spec 17181 0 17182
spec 1156 148 17183
imp 7022 10389
imp 17185 95
imp 17186 95
imp 268 17187
imp 17188 95
imp 17189 95
all 17190
imp 17191 95
imp 17192 95
all 17193
imp 17194 95
= 2431 288
imp 17196 95
all 17197
imp 17198 95
= 6363 3104
imp 17200 95
all 17201
imp 17202 95
+ 3109 288
= 20 17204
imp 17205 95
all 17206
imp 17207 95
imp 17208 95
imp 17203 17209
imp 17210 95
imp 17211 95
imp 7087 17212
imp 17213 95
imp 17214 95
imp 268 17215
imp 17216 95
imp 17217 95
all 17218
imp 17219 95
imp 17220 95
all 17221
imp 17222 95
imp 2468 1107
imp 17223 17224
imp 17199 17225
= 3070 605
imp 17227 95
all 17228
imp 17229 95
imp 6479 4756
imp 17231 95
imp 17232 95
imp 268 17233
imp 17234 95
imp 17235 95
all 17236
imp 17237 95
imp 17238 95
all 17239
imp 17240 95
imp 6924 1154
imp 17241 17242
imp 17230 17243
all 17244
= 3363 133
imp 17246 95
all 17247
imp 17248 95
imp 4564 3385
all 17250
all 17251
imp 17252 5289
imp 17253 95
imp 17254 95
imp 268 17255
imp 17256 95
imp 17257 95
all 17258
imp 17259 95
imp 17260 95
all 17261
imp 17262 95
imp 17263 17023
imp 17249 17264
all 17265
all 17266
spec 17044 288 17045
spec 17267 133 17268
spec 17245 8 17269
spec 17226 0 17270
mp 17053 17271 3270
mp 17195 17272 3270
mp 6101 17273 3270
mp 1154 17184 17274
spec 459 20 3270
spec 17156 0 3270
mp 6101 17277 3270
mp 1518 17276 17278
intro 17279
mp 461 17275 17280
mp 7836 3270 17281
intro 17282
gen 17283
mp 17177 17178 17284
intro 17285
dne 17286
intro 17287
gen 17288
intro 17289
mp 1470 17175 17290
intro 17291
intro 17292
intro 17293
intro 17294
intro 17295
gen 17296
gen 17297
gen 17298
gen 17299
gen 17300
mp 1482 16759 17301
intro 17302
spec 349 0 3270
= 148 214
imp 17305 95
all 17306
spec 219 133 3270
mp 1103 17308 3270
* 169 214
= 17310 241
* 167 214
* 133 214
= 17312 17313
= 167 133
imp 17314 17315
* 1294 214
= 17317 242
= 1294 8
imp 17318 17319
all 17320
spec 250 169 3270
spec 17321 20 17322
spec 17316 0 17323
= 16817 347
* 167 288
= 17326 0
* 2532 20
= 17328 0
= 1422 15059
spec 72 148 3270
spec 17330 20 17331
subst 17329 167 2338 17332 3270
= 0 17328
* 6265 20
= 17335 0
* 148 2333
= 17337 0
* 10499 148
spec 10602 148 10603
= 17326 15059
spec 10562 8 10563
refl 11518
law 17343
subst 17341 169 10499 17342 17344
= 0 17326
* 148 76
= 16817 17347
spec 10589 8 10590
spec 17348 148 17349
subst 17346 11518 11509 17350 17344
subst 17338 11518 17339 17345 17351
subst 17338 17339 10521 17340 17352
* 148 11358
= 17354 1017
spec 17330 8 17331
refl 11532
law 17357
subst 17355 1955 10569 17356 17358
* 6265 0
* 148 1422
= 17360 17361
spec 10589 148 10590
spec 17362 8 17363
subst 17336 11532 11509 17359 17364
subst 17336 11509 10521 17353 17365
= 17328 1517
spec 17330 133 17331
refl 11492
law 17369
subst 17367 1945 10520 17368 17370
subst 17329 11506 10521 17366 17371
subst 17334 11492 10521 17372 17370
subst 17327 17339 10521 17340 17345
subst 17327 10521 11492 17373 17374
subst 17327 11492 2338 17333 17375
subst 17325 148 214 3270 17376
mp 17311 17324 17377
mp 14507 3270 17378
intro 17379
gen 17380
mp 17307 17309 17381
intro 17382
dne 17383
mp 1151 17304 17384
intro 17385
mp 351 3270 17386
intro 17387
gen 17388
mp 1378 3270 17389
intro 17390
dne 17391
intro 17392
intro 17393
gen 17394
gen 17395
gen 17396
mp 1384 17303 17397
intro 17398
spec 16799 0 16800
= 6363 1437
imp 17401 95
all 17402
imp 17403 95
+ 1442 288
= 20 17405
imp 17406 95
all 17407
imp 17408 95
imp 17409 95
imp 17404 17410
imp 17411 95
imp 17412 95
imp 1623 17413
imp 17414 95
imp 17415 95
imp 268 17416
imp 17417 95
imp 17418 95
all 17419
imp 17420 95
imp 17421 95
all 17422
imp 17423 95
= 10345 1437
imp 17425 95
all 17426
imp 17427 95
+ 1442 10343
= 20 17429
imp 17430 95
all 17431
imp 17432 95
imp 17433 95
imp 17428 17434
imp 17435 95
imp 17436 95
imp 1623 17437
imp 17438 95
imp 17439 95
imp 268 17440
imp 17441 95
imp 17442 95
all 17443
imp 17444 95
imp 17445 95
all 17446
imp 17447 95
* 612 148
s 17449
+ 17450 0
= 17451 3785
imp 17452 95
all 17453
imp 17454 95
+ 3790 17449
= 20 17456
imp 17457 95
all 17458
imp 17459 95
imp 17460 95
imp 17455 17461
imp 17462 95
imp 17463 95
imp 4475 17464
imp 17465 95
imp 17466 95
imp 268 17467
imp 17468 95
imp 17469 95
all 17470
imp 17471 95
imp 17472 95
all 17473
imp 17474 95
imp 7567 13797
imp 17475 17476
imp 3101 6428
imp 17478 95
imp 17479 95
imp 268 17480
imp 17481 95
imp 17482 95
all 17483
imp 17484 95
imp 17485 95
all 17486
imp 17487 95
imp 3129 125
imp 17488 17489
all 17490
imp 3615 1254
imp 17492 95
imp 17493 95
imp 268 17494
imp 17495 95
imp 17496 95
all 17497
imp 17498 95
imp 17499 95
all 17500
imp 17501 95
imp 3626 125
imp 17502 17503
all 17504
all 17505
spec 1270 605 3270
spec 17506 148 17507
spec 17491 347 17508
spec 17477 20 17509
imp 604 2454
all 17511
all 17512
= 17451 7786
imp 17514 95
all 17515
imp 17516 95
+ 7791 17449
= 20 17518
imp 17519 95
all 17520
imp 17521 95
imp 17522 95
imp 17517 17523
imp 17524 95
imp 17525 95
imp 17513 17526
imp 17527 95
imp 17528 95
imp 268 17529
imp 17530 95
imp 17531 95
all 17532
imp 17533 95
imp 17534 95
all 17535
imp 17536 95
+ 1604 612
= 190 17538
imp 17539 95
all 17540
imp 17541 95
imp 17542 2454
all 17543
all 17544
s 13004
+ 17546 0
+ 816 288
s 17548
* 17549 8
s 17550
= 17547 17551
imp 17552 95
all 17553
imp 17554 95
* 0 17551
+ 17556 13004
= 20 17557
imp 17558 95
all 17559
imp 17560 95
imp 17561 95
imp 17555 17562
imp 17563 95
imp 17564 95
imp 17545 17565
imp 17566 95
imp 17567 95
imp 268 17568
imp 17569 95
imp 17570 95
all 17571
imp 17572 95
imp 17573 95
all 17574
imp 17575 95
imp 2669 17576
imp 10339 3098
all 17578
all 17579
s 12365
+ 17581 0
= 17582 10349
imp 17583 95
all 17584
imp 17585 95
+ 10354 12365
= 20 17587
imp 17588 95
all 17589
imp 17590 95
imp 17591 95
imp 17586 17592
imp 17593 95
imp 17594 95
imp 17580 17595
imp 17596 95
imp 17597 95
imp 268 17598
imp 17599 95
imp 17600 95
all 17601
imp 17602 95
imp 17603 95
all 17604
imp 17605 95
imp 17110 17606
all 17607
= 3168 3785
imp 17609 95
all 17610
imp 17611 95
+ 3790 605
= 20 17613
imp 17614 95
all 17615
imp 17616 95
imp 17617 95
imp 17612 17618
imp 17619 95
imp 17620 95
imp 7022 17621
imp 17622 95
imp 17623 95
imp 268 17624
imp 17625 95
imp 17626 95
all 17627
imp 17628 95
imp 17629 95
all 17630
imp 17631 95
imp 10419 3385
all 17633
all 17634
imp 17635 10440
imp 17636 95
imp 17637 95
imp 268 17638
imp 17639 95
imp 17640 95
all 17641
imp 17642 95
imp 17643 95
all 17644
imp 17645 95
imp 4658 17646
all 17647
all 17648
imp 7098 17649
imp 1290 3467
all 17651
all 17652
imp 17653 1314
imp 17654 95
imp 17655 95
imp 268 17656
imp 17657 95
imp 17658 95
all 17659
imp 17660 95
imp 17661 95
all 17662
imp 17663 95
imp 10334 17664
all 17665
all 17666
imp 17110 17667
all 17668
spec 1331 605 3270
spec 17669 288 17670
spec 17650 133 17671
mp 17632 17672 3270
spec 17608 8 17673
spec 17577 0 17674
mp 16775 17675 3270
subst 17537 568 148 3270 17676
mp 17448 17510 17677
mp 17424 17678 3270
= 347 347
= 1017 1955
imp 17681 95
spec 17682 0 3270
mp 17680 17683 11421
intro 17684
subst 1426 347 20 17679 17685
mp 2199 3270 17686
intro 17687
gen 17688
mp 16777 17400 17689
intro 17690
dne 17691
mp 351 3270 17692
intro 17693
gen 17694
mp 152 3270 17695
intro 17696
dne 17697
intro 17698
intro 17699
intro 17700
gen 17701
gen 17702
gen 17703
gen 17704
gen 17705
mp 1374 17399 17706
intro 17707
+ 783 882
= 190 17709
imp 17710 95
all 17711
imp 17712 95
imp 17713 974
all 17714
all 17715
+ 605 654
s 17717
* 17718 8
s 17719
= 1296 17720
imp 17721 95
all 17722
imp 17723 95
* 0 17720
+ 17725 1294
= 20 17726
imp 17727 95
all 17728
imp 17729 95
imp 17730 95
imp 17724 17731
imp 17732 95
imp 17733 95
imp 17716 17734
imp 17735 95
imp 17736 95
imp 268 17737
imp 17738 95
imp 17739 95
all 17740
imp 17741 95
imp 17742 95
all 17743
imp 17744 95
imp 15591 17745
all 17746
imp 1327 17747
all 17748
+ 612 1
= 190 17750
imp 17751 95
all 17752
imp 17753 95
imp 17754 1077
all 17755
all 17756
* 6316 8
s 17758
= 10265 17759
imp 17760 95
all 17761
imp 17762 95
* 0 17759
+ 17764 1945
= 20 17765
imp 17766 95
all 17767
imp 17768 95
imp 17769 95
imp 17763 17770
imp 17771 95
imp 17772 95
imp 17757 17773
imp 17774 95
imp 17775 95
imp 268 17776
imp 17777 95
imp 17778 95
all 17779
imp 17780 95
imp 17781 95
all 17782
imp 17783 95
imp 7778 17784
all 17785
ind 1327
+ 783 1
= 190 17788
imp 17789 95
all 17790
imp 17791 95
imp 17792 974
all 17793
all 17794
+ 605 1
s 17796
* 17797 8
s 17798
= 758 17799
imp 17800 95
all 17801
imp 17802 95
* 0 17799
+ 17804 133
= 20 17805
imp 17806 95
all 17807
imp 17808 95
imp 17809 95
imp 17803 17810
imp 17811 95
imp 17812 95
imp 17795 17813
imp 17814 95
imp 17815 95
imp 268 17816
imp 17817 95
imp 17818 95
all 17819
imp 17820 95
imp 17821 95
all 17822
imp 17823 95
= 0 75
imp 7519 1046
spec 1204 133 3270
spec 17826 0 17827
mp 7778 17828 3270
subst 1138 0 57 17829 4896
spec 59 8 3270
subst 11618 57 0 17830 17831
refl 65
law 17833
subst 17825 65 8 17832 17834
imp 604 974
all 17836
all 17837
= 6363 7786
imp 17839 95
all 17840
imp 17841 95
+ 7791 288
= 20 17843
imp 17844 95
all 17845
imp 17846 95
imp 17847 95
imp 17842 17848
imp 17849 95
imp 17850 95
imp 17838 17851
imp 17852 95
imp 17853 95
imp 268 17854
imp 17855 95
imp 17856 95
all 17857
imp 17858 95
imp 17859 95
all 17860
imp 17861 95
= 0 7149
refl 7147
law 17864
subst 17863 7147 20 7153 17865
subst 17862 20 7147 17866 3270
subst 17824 8 65 17835 17867
intro 17868
gen 17869
mp 17786 17787 17870
imp 5963 7320
imp 17872 95
imp 17873 95
imp 268 17874
imp 17875 95
imp 17876 95
all 17877
imp 17878 95
imp 17879 95
all 17880
imp 17881 95
= 8 6154
imp 17883 95
imp 6101 17884
imp 17885 95
imp 17886 95
all 17887
imp 17888 95
imp 17882 17889
imp 886 1620
all 17891
all 17892
imp 17893 1218
imp 17894 95
imp 17895 95
imp 268 17896
imp 17897 95
imp 17898 95
all 17899
imp 17900 95
imp 17901 95
all 17902
imp 17903 95
imp 2669 6198
imp 17905 95
imp 17906 95
all 17907
imp 17908 95
imp 17904 17909
all 17910
spec 1240 148 3270
spec 17911 8 17912
spec 17890 0 17913
mp 15591 17914 3270
+ 816 1435
= 190 17916
imp 17917 95
all 17918
imp 17919 95
imp 17920 1405
all 17921
all 17922
s 6703
+ 17924 0
+ 612 656
s 17926
* 17927 8
s 17928
= 17925 17929
imp 17930 95
all 17931
imp 17932 95
* 0 17929
+ 17934 6703
= 20 17935
imp 17936 95
all 17937
imp 17938 95
imp 17939 95
imp 17933 17940
imp 17941 95
imp 17942 95
imp 17923 17943
imp 17944 95
imp 17945 95
imp 268 17946
imp 17947 95
imp 17948 95
all 17949
imp 17950 95
imp 17951 95
all 17952
imp 17953 95
+ 1389 3783
= 190 17955
imp 17956 95
all 17957
imp 17958 95
imp 17959 1620
all 17960
all 17961
s 17709
* 17963 8
s 17964
= 758 17965
imp 17966 95
all 17967
imp 17968 95
* 0 17965
+ 17970 133
= 20 17971
imp 17972 95
all 17973
imp 17974 95
imp 17975 95
imp 17969 17976
imp 17977 95
imp 17978 95
imp 17962 17979
imp 17980 95
imp 17981 95
imp 268 17982
imp 17983 95
imp 17984 95
all 17985
imp 17986 95
imp 17987 95
all 17988
imp 17989 95
* 347 288
* 1955 605
= 17992 0
* 133 15059
* 148 1160
= 17995 1017
subst 1048 8 15059 3270 5939
refl 17994
law 17998
subst 17996 15059 8 17997 17999
* 0 890
= 0 17995
= 17995 0
* 1230 288
spec 10572 288 10573
= 17992 6154
refl 17991
law 18007
subst 18006 347 1230 10578 18008
= 0 17992
spec 10585 288 10591
subst 18010 17991 17994 18011 18008
subst 18003 17991 18004 18009 18012
subst 18003 18004 18001 18005 18013
subst 18002 17994 18001 18014 17999
subst 17993 18004 18001 18005 18009
subst 17993 18001 17994 18015 18016
subst 17993 17994 169 18000 18017
imp 604 1620
all 18019
all 18020
* 17449 816
s 18022
+ 18023 0
= 18024 7786
imp 18025 95
all 18026
imp 18027 95
+ 7791 18022
= 20 18029
imp 18030 95
all 18031
imp 18032 95
imp 18033 95
imp 18028 18034
imp 18035 95
imp 18036 95
imp 18021 18037
imp 18038 95
imp 18039 95
imp 268 18040
imp 18041 95
imp 18042 95
all 18043
imp 18044 95
imp 18045 95
all 18046
imp 18047 95
s 154
+ 148 189
+ 288 133
s 18051
= 18052 0
+ 57 13686
+ 288 392
= 0 18055
= 18055 0
+ 148 7133
+ 57 133
+ 288 18059
= 18060 0
+ 57 154
+ 57 18051
= 18063 325
spec 6307 20 6308
refl 18062
law 18066
subst 18064 154 13686 18065 18067
+ 288 325
+ 57 1483
= 18069 18070
spec 13387 57 13388
spec 18071 20 18072
subst 18061 18062 18054 18068 18073
= 18055 1483
refl 18050
law 18076
subst 18075 189 7133 7163 18077
subst 18057 18058 18054 18074 18078
subst 18056 18050 18054 18079 18077
+ 13686 57
+ 133 288
+ 18082 57
= 18083 0
+ 20 6270
+ 133 325
+ 57 134
= 18086 18087
+ 148 11
+ 8 149
= 18089 18090
all 18091
spec 37 20 3270
spec 18092 57 18093
spec 18088 148 18094
+ 20 6306
+ 133 6310
= 18097 134
refl 18096
law 18099
subst 18098 6306 6270 6309 18100
+ 18082 0
+ 133 1483
= 18102 18103
= 13889 18089
all 18105
spec 26 20 3270
spec 18106 148 18107
spec 18104 57 18108
subst 18084 18096 18085 18101 18109
subst 18084 18085 18054 18095 18110
s 13686
= 0 18083
+ 13686 1
s 18114
+ 18082 1
s 18116
= 18117 214
add0 13686
law 18119
refl 18115
law 18121
subst 18118 18114 13686 18120 18122
addS 13686 1
law 18124
subst 18084 18115 18112 18123 18125
refl 18081
law 18127
subst 18113 18081 18112 18126 18128
= 18052 214
refl 18049
law 18131
subst 18130 154 13686 18065 18132
subst 18053 18112 18081 18129 18133
subst 18053 18081 18054 18111 18134
subst 18053 18054 18050 18080 18135
+ 816 612
= 190 18137
imp 18138 95
all 18139
imp 18140 95
imp 18141 1405
all 18142
all 18143
+ 612 288
s 18145
* 18146 8
s 18147
= 10345 18148
imp 18149 95
all 18150
imp 18151 95
* 0 18148
+ 18153 10343
= 20 18154
imp 18155 95
all 18156
imp 18157 95
imp 18158 95
imp 18152 18159
imp 18160 95
imp 18161 95
imp 18144 18162
imp 18163 95
imp 18164 95
imp 268 18165
imp 18166 95
imp 18167 95
all 18168
imp 18169 95
imp 18170 95
all 18171
imp 18172 95
+ 1389 783
= 190 18174
imp 18175 95
all 18176
imp 18177 95
imp 18178 1620
all 18179
all 18180
s 1286
* 18182 8
s 18183
= 758 18184
imp 18185 95
all 18186
imp 18187 95
* 0 18184
+ 18189 133
= 20 18190
imp 18191 95
all 18192
imp 18193 95
imp 18194 95
imp 18188 18195
imp 18196 95
imp 18197 95
imp 18181 18198
imp 18199 95
imp 18200 95
imp 268 18201
imp 18202 95
imp 18203 95
all 18204
imp 18205 95
imp 18206 95
all 18207
imp 18208 95
s 18174
= 190 18210
imp 18211 95
all 18212
imp 18213 95
imp 18214 1620
all 18215
all 18216
s 6515
+ 18218 0
s 18182
* 18220 8
s 18221
= 18219 18222
imp 18223 95
all 18224
imp 18225 95
* 0 18222
+ 18227 6515
= 20 18228
imp 18229 95
all 18230
imp 18231 95
imp 18232 95
imp 18226 18233
imp 18234 95
imp 18235 95
imp 18217 18236
imp 18237 95
imp 18238 95
imp 268 18239
imp 18240 95
imp 18241 95
all 18242
imp 18243 95
imp 18244 95
all 18245
imp 18246 95
imp 18209 18247
= 17071 895
imp 18249 95
all 18250
imp 18251 95
+ 900 17069
= 20 18253
imp 18254 95
all 18255
imp 18256 95
imp 18257 95
imp 18252 18258
imp 18259 95
imp 18260 95
imp 6207 18261
imp 18262 95
imp 18263 95
imp 268 18264
imp 18265 95
imp 18266 95
all 18267
imp 18268 95
imp 18269 95
all 18270
imp 18271 95
imp 16796 18272
all 18273
spec 923 288 3270
spec 18274 154 18275
spec 18248 347 18276
= 17547 18184
imp 18278 95
all 18279
imp 18280 95
+ 18189 13004
= 20 18282
imp 18283 95
all 18284
imp 18285 95
imp 18286 95
imp 18281 18287
imp 18288 95
imp 18289 95
imp 18181 18290
imp 18291 95
imp 18292 95
imp 268 18293
imp 18294 95
imp 18295 95
all 18296
imp 18297 95
imp 18298 95
all 18299
imp 18300 95
imp 6101 18301
spec 18302 0 3270
mp 1419 18303 3270
mp 18173 18277 18304
subst 18048 18049 18050 18136 18305
subst 17990 17991 169 18018 18306
intro 18307
mp 15592 3270 3270
intro 18309
intro 18310
mp 15594 3270 18311
intro 18312
dne 18313
mp 15592 18308 18314
intro 18315
mp 1419 3270 3270
intro 18317
intro 18318
mp 15594 3270 18319
intro 18320
dne 18321
mp 1419 18316 18322
intro 18323
mp 15595 18324 3270
mp 17954 3270 18325
intro 18326
gen 18327
mp 15597 17915 18328
intro 18329
dne 18330
intro 18331
gen 18332
intro 18333
gen 18334
mp 17749 17871 18335
intro 18336
gen 18337
gen 18338
gen 18339
mp 1332 17708 18340
intro 18341
imp 15558 5980
imp 18343 95
imp 18344 95
imp 268 18345
imp 18346 95
imp 18347 95
all 18348
imp 18349 95
imp 18350 95
all 18351
imp 18352 95
imp 15569 125
imp 18353 18354
all 18355
all 18356
imp 1269 18357
all 18358
imp 7756 6014
imp 18360 95
imp 18361 95
imp 268 18362
imp 18363 95
imp 18364 95
all 18365
imp 18366 95
imp 18367 95
all 18368
imp 18369 95
imp 7767 125
imp 18370 18371
all 18372
all 18373
ind 1269
mp 7767 7781 3270
subst 1138 0 57 18376 4896
spec 7779 8 7780
mp 18370 18378 3270
subst 1961 57 0 18377 18379
intro 18380
intro 18381
gen 18382
gen 18383
mp 18374 18375 18384
= 20 10561
imp 18386 95
imp 1773 18387
imp 18388 95
imp 18389 95
all 18390
imp 6164 974
all 18392
all 18393
imp 18394 6184
imp 18395 95
imp 18396 95
imp 268 18397
imp 18398 95
imp 18399 95
all 18400
imp 18401 95
imp 18402 95
all 18403
imp 18404 95
imp 1462 15593
imp 18406 95
imp 18407 95
all 18408
imp 18409 95
imp 18405 18410
imp 886 1405
all 18412
all 18413
imp 18414 1218
imp 18415 95
imp 18416 95
imp 268 18417
imp 18418 95
imp 18419 95
all 18420
imp 18421 95
imp 18422 95
all 18423
imp 18424 95
imp 1679 17884
imp 18426 95
imp 18427 95
all 18428
imp 18429 95
imp 18425 18430
all 18431
spec 1240 133 3270
spec 18432 20 18433
spec 18411 8 18434
mp 18353 18435 3270
= 20 15059
imp 18437 95
imp 1462 18438
imp 18439 95
imp 18440 95
all 18441
= 655 6170
imp 18443 95
all 18444
imp 18445 95
+ 6175 148
= 20 18447
imp 18448 95
all 18449
imp 18450 95
imp 18451 95
imp 18446 18452
imp 18453 95
imp 18454 95
imp 18394 18455
imp 18456 95
imp 18457 95
imp 268 18458
imp 18459 95
imp 18460 95
all 18461
imp 18462 95
imp 18463 95
all 18464
imp 18465 95
imp 16903 1405
all 18467
all 18468
= 758 16912
imp 18470 95
all 18471
imp 18472 95
+ 16917 133
= 20 18474
imp 18475 95
all 18476
imp 18477 95
imp 18478 95
imp 18473 18479
imp 18480 95
imp 18481 95
imp 18469 18482
imp 18483 95
imp 18484 95
imp 268 18485
imp 18486 95
imp 18487 95
all 18488
imp 18489 95
imp 18490 95
all 18491
imp 18492 95
imp 7033 17884
imp 18494 95
imp 18495 95
all 18496
imp 18497 95
imp 18493 18498
spec 17911 133 17912
spec 18499 8 18500
mp 18466 18501 3270
= 13015 0
mp 18437 3270 3270
intro 18504
intro 18505
mp 18439 3270 18506
intro 18507
dne 18508
subst 1754 20 15059 18509 8412
= 13015 6154
imp 7022 6376
imp 18512 95
imp 18513 95
imp 268 18514
imp 18515 95
imp 18516 95
all 18517
imp 18518 95
imp 18519 95
all 18520
imp 18521 95
imp 7033 1961
imp 18522 18523
imp 7087 6428
imp 18525 95
imp 18526 95
imp 268 18527
imp 18528 95
imp 18529 95
all 18530
imp 18531 95
imp 18532 95
all 18533
imp 18534 95
imp 7098 125
imp 18535 18536
all 18537
spec 18538 8 3270
spec 18524 0 18539
= 133 289
imp 18541 95
imp 15138 18542
mp 15138 3270 3270
intro 18544
intro 18545
mp 18543 3270 18546
intro 18547
dne 18548
mp 15138 18540 18549
mp 1462 3270 3270
intro 18551
intro 18552
mp 18439 3270 18553
intro 18554
dne 18555
mp 1462 18550 18556
refl 289
law 18558
subst 18511 8 0 18557 18559
subst 18503 15059 20 18510 18560
mp 18541 3270 3270
intro 18562
intro 18563
mp 18543 3270 18564
intro 18565
dne 18566
subst 13990 289 20 18561 18567
mp 14723 3270 18568
intro 18569
gen 18570
mp 18442 18502 18571
intro 18572
dne 18573
mp 40 3270 18574
intro 18575
gen 18576
mp 18391 18436 18577
intro 18578
dne 18579
intro 18580
intro 18581
gen 18582
gen 18583
intro 18584
gen 18585
mp 18359 18385 18586
gen 18587
mp 1271 18342 18588
intro 18589
imp 18391 95
= 133 15059
imp 18592 95
imp 1462 18593
imp 18594 95
imp 18595 95
all 18596
imp 18597 95
* 656 20
s 18599
= 10 18600
imp 18601 95
all 18602
imp 18603 95
* 0 18600
+ 18605 8
= 133 18606
imp 18607 95
all 18608
imp 18609 95
imp 18610 95
imp 18604 18611
imp 18612 95
imp 18613 95
all 18614
= 288 280
imp 18616 95
all 18617
imp 18618 95
imp 18619 95
imp 278 18620
imp 18621 95
imp 18622 95
all 18623
imp 18624 95
all 18625
spec 429 8 3270
spec 18626 0 18627
spec 427 133 18628
= 148 6154
imp 18630 95
imp 7033 18631
imp 18632 95
imp 18633 95
all 18634
imp 18635 95
spec 18634 0 3270
= 148 261
imp 18638 95
all 18639
imp 18640 95
imp 18641 95
imp 259 18642
imp 18643 95
= 605 280
imp 18645 95
all 18646
imp 18647 95
imp 18648 95
imp 278 18649
imp 18650 95
= 605 966
imp 18652 95
all 18653
imp 18654 95
imp 18655 95
imp 965 18656
imp 18657 95
imp 18651 18658
imp 1336 18659
all 18660
all 18661
= 190 1341
imp 18663 95
all 18664
imp 18665 95
+ 1346 20
= 148 18667
imp 18668 95
all 18669
imp 18670 95
imp 18671 95
imp 18666 18672
imp 18673 95
imp 18674 95
imp 18662 18675
imp 18676 95
imp 18677 95
imp 18644 18678
imp 18679 95
imp 18680 95
all 18681
imp 18682 95
spec 1460 20 3270
s 7718
= 253 18685
imp 18686 95
all 18687
imp 18688 95
* 0 18685
+ 18690 57
= 133 18691
imp 18692 95
all 18693
imp 18694 95
imp 18695 95
imp 18689 18696
imp 18697 95
* 292 148
s 18699
= 1064 18700
imp 18701 95
all 18702
imp 18703 95
* 0 18700
+ 18705 1062
= 288 18706
imp 18707 95
all 18708
imp 18709 95
imp 18710 95
imp 18704 18711
imp 18712 95
imp 840 18713
imp 958 18714
all 18715
all 18716
imp 18717 18614
imp 18718 95
imp 18719 95
imp 18698 18720
imp 18721 95
spec 18681 8 3270
mp 18698 3270 3270
= 758 3783
imp 18725 95
all 18726
imp 18727 95
= 10 477
imp 18729 95
all 18730
imp 18731 95
* 0 477
+ 18733 8
= 605 18734
imp 18735 95
all 18736
imp 18737 95
imp 18738 95
imp 18732 18739
imp 18740 95
s 392
* 18742 288
s 18743
= 961 18744
imp 18745 95
all 18746
imp 18747 95
* 0 18744
+ 18749 959
= 605 18750
imp 18751 95
all 18752
imp 18753 95
imp 18754 95
imp 18748 18755
imp 18756 95
imp 18741 18757
imp 18728 18758
* 292 605
s 18760
= 1392 18761
imp 18762 95
all 18763
imp 18764 95
* 0 18761
+ 18766 1390
= 612 18767
imp 18768 95
all 18769
imp 18770 95
imp 18771 95
imp 18765 18772
imp 18773 95
imp 621 18774
imp 16903 18775
all 18776
spec 18777 8 3270
spec 18759 0 18778
= 2431 1435
imp 18780 95
all 18781
imp 18782 95
= 3070 8
imp 18784 95
all 18785
imp 18786 95
imp 18787 11690
imp 12348 18788
= 655 20
imp 18790 95
all 18791
imp 18792 95
imp 129 14826
imp 18793 18794
all 18795
spec 146 9 3270
spec 18796 605 18797
spec 18789 882 18798
mp 958 18799 3270
spec 123 605 3270
mp 18783 18800 18801
mp 5960 18779 18802
mp 840 18803 3270
intro 18804
intro 18805
gen 18806
gen 18807
mp 18717 3270 18808
mp 18613 18809 3270
intro 18810
mp 18719 18724 18811
intro 18812
mp 18722 18723 18813
intro 18814
mp 18683 18684 18815
intro 18816
mp 1462 3270 18817
* 5964 20
s 18819
= 1162 18820
imp 18821 95
all 18822
imp 18823 95
* 0 18820
+ 18825 1160
= 133 18826
imp 18827 95
all 18828
imp 18829 95
imp 18830 95
imp 18824 18831
imp 18832 95
= 655 18820
imp 18834 95
all 18835
imp 18836 95
+ 18825 148
= 133 18838
imp 18839 95
all 18840
imp 18841 95
imp 18842 95
imp 18837 18843
imp 18844 95
* 6168 133
s 18846
= 6363 18847
imp 18848 95
all 18849
imp 18850 95
* 0 18847
+ 18852 288
= 148 18853
imp 18854 95
all 18855
imp 18856 95
imp 18857 95
imp 18851 18858
imp 18859 95
= 10 18847
imp 18861 95
all 18862
imp 18863 95
+ 18852 8
= 148 18865
imp 18866 95
all 18867
imp 18868 95
imp 18869 95
imp 18864 18870
imp 18871 95
imp 18872 13990
imp 18860 18873
* 16910 148
s 18875
= 190 18876
imp 18877 95
all 18878
imp 18879 95
* 0 18876
+ 18881 20
= 288 18882
imp 18883 95
all 18884
imp 18885 95
imp 18886 95
imp 18880 18887
imp 18888 95
= 10 18876
imp 18890 95
all 18891
imp 18892 95
+ 18881 8
= 288 18894
imp 18895 95
all 18896
imp 18897 95
imp 18898 95
imp 18893 18899
imp 18900 95
imp 18901 125
imp 18889 18902
all 18903
= 190 477
imp 18905 95
all 18906
imp 18907 95
+ 18733 20
= 605 18909
imp 18910 95
all 18911
imp 18912 95
imp 18913 95
imp 18908 18914
imp 18915 95
imp 18741 125
imp 18916 18917
all 18918
all 18919
= 612 555
imp 18921 95
all 18922
imp 18923 95
imp 18924 95
imp 553 18925
imp 18926 95
= 612 710
imp 18928 95
all 18929
imp 18930 95
imp 18931 95
imp 709 18932
imp 18933 95
imp 18934 125
imp 18927 18935
all 18936
all 18937
all 18938
spec 723 20 3270
spec 18939 8 18940
spec 18920 654 18941
spec 18904 133 18942
spec 18874 15059 18943
mp 18845 18944 3270
= 6363 656
imp 18946 95
all 18947
imp 18948 95
= 3168 882
imp 18950 95
all 18951
imp 18952 95
* 882 133
s 18954
= 10 18955
imp 18956 95
all 18957
imp 18958 95
* 0 18955
+ 18960 8
= 148 18961
imp 18962 95
all 18963
imp 18964 95
imp 18965 95
imp 18959 18966
imp 18967 95
= 853 18847
imp 18969 95
all 18970
imp 18971 95
+ 18852 851
= 148 18973
imp 18974 95
all 18975
imp 18976 95
imp 18977 95
imp 18972 18978
imp 18979 95
imp 18968 18980
imp 18953 18981
imp 5960 18714
all 18983
spec 18984 148 3270
spec 18982 0 18985
spec 113 654 3270
mp 18949 18986 18987
mp 18613 18988 3270
mp 18833 18945 18989
mp 18592 18818 18990
intro 18991
mp 18595 18637 18992
intro 18993
mp 18636 3270 18994
intro 18995
gen 18996
mp 18615 18629 18997
intro 18998
dne 18999
intro 19000
mp 1217 3270 3270
intro 19002
intro 19003
mp 1219 3270 19004
intro 19005
dne 19006
mp 1217 19001 19007
intro 19008
mp 889 3270 3270
intro 19010
intro 19011
mp 1219 3270 19012
intro 19013
dne 19014
mp 889 19009 19015
intro 19016
mp 1220 3270 3270
intro 19018
intro 19019
mp 1222 3270 19020
intro 19021
dne 19022
mp 1220 19017 19023
intro 19024
mp 268 3270 3270
intro 19026
intro 19027
mp 1222 3270 19028
intro 19029
dne 19030
mp 268 19025 19031
intro 19032
mp 1223 19033 3270
mp 18598 3270 19034
intro 19035
gen 19036
mp 1225 3270 19037
intro 19038
dne 19039
mp 18591 3270 19040
intro 19041
gen 19042
mp 1228 3270 19043
intro 19044
dne 19045
intro 19046
gen 19047
gen 19048
gen 19049
mp 1241 18590 19050
intro 19051
= 655 18685
imp 19053 95
all 19054
imp 19055 95
+ 18690 148
= 133 19057
imp 19058 95
all 19059
imp 19060 95
imp 19061 95
imp 19056 19062
imp 19063 95
= 10 18685
imp 19065 95
all 19066
imp 19067 95
+ 18690 8
= 133 19069
imp 19070 95
all 19071
imp 19072 95
imp 19073 95
imp 19068 19074
imp 19075 95
imp 19076 4710
imp 19064 19077
* 57 133
s 19079
= 190 19080
imp 19081 95
all 19082
imp 19083 95
* 0 19080
+ 19085 20
= 148 19086
imp 19087 95
all 19088
imp 19089 95
imp 19090 95
imp 19084 19091
imp 19092 95
= 10 19080
imp 19094 95
all 19095
imp 19096 95
+ 19085 8
= 148 19098
imp 19099 95
all 19100
imp 19101 95
imp 19102 95
imp 19097 19103
imp 19104 95
imp 19105 125
imp 19093 19106
all 19107
= 605 555
imp 19109 95
all 19110
imp 19111 95
imp 19112 95
imp 553 19113
imp 19114 95
= 605 710
imp 19116 95
all 19117
imp 19118 95
imp 19119 95
imp 709 19120
imp 19121 95
imp 19122 125
imp 19115 19123
all 19124
all 19125
all 19126
spec 723 8 3270
spec 19127 0 19128
spec 721 1 19129
spec 19108 20 19130
spec 19078 57 19131
mp 1190 19132 3270
mp 268 19133 3270
intro 19134
mp 1190 3270 3270
intro 19136
intro 19137
mp 1192 3270 19138
intro 19139
dne 19140
mp 1190 19135 19141
intro 19142
mp 1178 3270 3270
intro 19144
intro 19145
mp 1192 3270 19146
intro 19147
dne 19148
mp 1178 19143 19149
intro 19150
mp 1193 3270 3270
intro 19152
intro 19153
mp 1195 3270 19154
intro 19155
dne 19156
mp 1193 19151 19157
intro 19158
mp 1195 3270 19028
intro 19160
dne 19161
mp 268 19159 19162
intro 19163
mp 1196 19164 3270
mp 15384 3270 19165
intro 19166
gen 19167
mp 1198 3270 19168
intro 19169
dne 19170
mp 5915 3270 19171
intro 19172
gen 19173
mp 1201 3270 19174
intro 19175
dne 19176
intro 19177
gen 19178
gen 19179
mp 1205 19052 19180
intro 19181
= 10584 20
spec 13873 65 3270
* 288 75
= 19185 0
* 11358 8
= 19187 0
= 19187 70
refl 10583
law 19190
subst 19189 1955 133 3270 19191
subst 19188 347 20 3270 19192
= 0 19187
* 288 76
= 11359 19195
* 11367 0
* 605 65
= 19197 19198
all 19199
spec 92 148 3270
spec 19200 8 19201
spec 19196 0 19202
subst 19194 10583 10584 19203 19191
subst 19186 10583 20 19193 19204
mp 19183 19184 19205
intro 19206
mp 13875 3270 19207
intro 19208
gen 19209
mp 350 3270 19210
intro 19211
dne 19212
mp 13842 3270 19213
intro 19214
gen 19215
mp 350 3270 19216
intro 19217
dne 19218
intro 19219
intro 19220
gen 19221
gen 19222
gen 19223
mp 1159 19182 19224
intro 19225
intro 5863
gen 19227
intro 19228
gen 19229
gen 19230
mp 1150 19226 19231
intro 19232
imp 2902 1566
imp 7767 1006
imp 19235 95
imp 19236 95
all 19237
imp 19238 95
imp 1016 2893
imp 1045 19240
imp 19241 95
imp 19239 19242
imp 19243 95
imp 19244 95
imp 7508 19245
imp 19246 95
imp 19247 95
imp 19234 19248
imp 19249 95
imp 19250 95
all 19251
imp 19252 95
imp 1144 19253
imp 1145 1566
imp 19255 95
imp 19254 19256
imp 19257 95
spec 1129 1 3270
mp 1144 3270 3270
intro 19260
dne 19261
intro 19262
mp 19254 3270 19263
mp 19255 19264 7701
intro 19265
mp 19258 19259 19266
intro 19267
mp 1131 3270 19268
intro 19269
imp 1122 95
all 19271
spec 1040 0 3270
spec 1039 8 19273
imp 1819 95
all 19275
imp 19276 95
spec 19275 0 3270
mp 1123 3270 7732
mp 1054 3270 3270
intro 19280
dne 19281
intro 19282
mp 1125 19279 19283
intro 19284
mp 1128 19278 19285
intro 19286
mp 19277 3270 19287
intro 19288
gen 19289
mp 19272 19274 19290
intro 19291
dne 19292
mp 1131 3270 19293
intro 19294
mp 1145 19270 19295
intro 19296
dne 19297
gen 19298
gen 19299
mp 1133 19233 19300
intro 19301
imp 1908 95
all 19303
imp 19304 95
spec 1040 8 3270
spec 19305 0 19306
imp 1747 95
all 19308
imp 19309 95
imp 1828 95
all 19311
imp 19312 95
spec 19311 8 3270
spec 1728 0 3270
mp 1033 19315 3270
intro 19316
mp 1730 19314 19317
intro 19318
mp 19313 3270 19319
intro 19320
gen 19321
mp 1035 3270 19322
intro 19323
dne 19324
mp 19310 3270 19325
intro 19326
gen 19327
mp 1038 19307 19328
intro 19329
dne 19330
gen 19331
gen 19332
mp 1041 19302 19333
intro 19334
imp 472 19305
all 19336
all 19337
= 10 9
imp 19339 95
all 19340
imp 19341 95
imp 14395 19305
imp 3008 95
all 19344
imp 19345 95
imp 472 19346
all 19347
spec 19348 214 3270
spec 19343 0 19349
spec 113 214 3270
mp 19342 19350 19351
gen 19352
intro 19353
all 19343
imp 19337 19355
all 19356
= 10 1
imp 19358 95
all 19359
imp 19360 95
imp 19361 1039
all 19362
ind 19337
spec 202 0 3270
imp 118 207
imp 272 19366
spec 11693 1 11694
spec 19367 0 19368
mp 19361 19369 3270
mp 118 19370 5748
mp 201 19365 19371
intro 19372
dne 19373
intro 19374
gen 19375
mp 19363 19364 19376
imp 1058 95
imp 7519 6103
imp 19379 95
imp 19380 95
all 19381
imp 19382 95
imp 2610 1022
imp 1015 19384
imp 19385 95
imp 19383 19386
imp 19387 95
imp 19388 95
imp 8771 19389
imp 19390 95
imp 19391 95
imp 7507 19392
imp 19393 95
imp 19394 95
all 19395
imp 19396 95
spec 19303 1 3270
imp 1058 1566
= 70 8
imp 19400 95
imp 7778 19401
imp 19402 95
imp 19403 95
all 19404
imp 19405 95
imp 213 1108
imp 1102 19407
imp 19408 95
imp 19406 19409
imp 19410 95
imp 19411 95
imp 12538 19412
imp 19413 95
imp 19414 95
imp 19399 19415
imp 19416 95
spec 19395 0 3270
mp 19399 3270 7701
imp 7756 312
imp 19420 95
imp 19421 95
imp 268 19422
imp 19423 95
imp 19424 95
all 19425
imp 19426 95
imp 19427 95
all 19428
imp 19429 95
imp 62 95
imp 19430 19431
imp 19432 95
spec 19404 57 3270
spec 323 20 3270
mp 19430 3270 19435
spec 62 0 3270
mp 62 19436 19437
intro 19438
mp 19433 19434 19439
intro 19440
mp 19406 3270 19441
mp 19408 19442 7733
intro 19443
mp 19411 12552 19444
intro 19445
mp 19414 19419 19446
intro 19447
mp 19417 19418 19448
intro 19449
mp 19397 19398 19450
intro 19451
mp 19305 3270 19452
intro 19453
imp 15125 95
all 19455
imp 19456 95
imp 15141 95
all 19458
imp 19459 95
imp 516 19460
spec 19461 0 3270
+ 255 0
= 19463 20
imp 19464 95
all 19465
imp 19466 95
= 10 255
imp 19468 95
all 19469
imp 19470 95
= 190 18685
imp 19472 95
all 19473
imp 19474 95
+ 18685 0
= 19476 8
imp 19477 95
all 19478
imp 19479 95
imp 19480 207
imp 19475 19481
s 61
spec 11693 19483 11694
spec 19482 8 19484
= 214 19483
= 9 0
imp 19487 207
spec 131 214 3270
spec 19488 19483 19489
= 0 255
= 255 0
+ 0 57
spec 18 0 3270
spec 17 57 19494
+ 8 57
= 0 19496
= 19496 0
s 2
s 8604
= 19500 214
add0 0
law 19502
refl 19499
law 19504
subst 19501 2 0 19503 19505
addS 0 1
law 19507
subst 19498 19499 214 19506 19508
refl 19493
law 19510
subst 19497 19493 214 19509 19511
= 255 214
refl 19483
law 19514
subst 19513 61 0 19437 19515
subst 19492 214 19493 19512 19516
subst 19492 19493 325 19495 19517
subst 19491 19483 325 19518 19515
subst 19487 19493 325 19495 19512
subst 19487 325 19483 19519 19520
mp 19486 19490 19521
mp 19471 19485 19522
= 1956 20
imp 19524 95
all 19525
imp 19526 95
= 19463 1955
imp 19528 95
all 19529
imp 19530 95
= 19476 11358
imp 19532 95
all 19533
imp 19534 95
= 12107 8
imp 19536 95
all 19537
imp 19538 95
imp 19539 19480
imp 19535 19540
+ 19080 0
= 19542 20
imp 19543 95
all 19544
imp 19545 95
= 19542 8
imp 19547 95
all 19548
imp 19549 95
imp 129 19550
imp 19546 19551
all 19552
spec 146 19483 3270
spec 19553 347 19554
spec 19541 8 19555
= 19476 2142
imp 19557 95
all 19558
imp 19559 95
imp 129 19560
imp 334 19561
imp 1388 19562
= 19476 11367
imp 19564 95
all 19565
imp 19566 95
imp 129 19567
imp 334 19568
imp 1645 19569
all 19570
= 19476 169
imp 19572 95
all 19573
imp 19574 95
imp 129 19575
imp 334 19576
imp 1102 19577
all 19578
all 19579
spec 945 57 3270
spec 19580 133 19581
spec 19571 0 19582
spec 19563 0 19583
imp 950 95
imp 13969 95
imp 19586 1954
spec 652 133 3270
spec 19587 57 19588
mp 19585 19589 3270
mp 1015 19584 19590
= 1017 1
mul0 133
law 19593
subst 19592 1 0 12554 19594
subst 1961 347 1 19595 11422
mp 951 3270 19596
intro 19597
mp 212 19598 5755
intro 19599
mp 5743 5749 19600
mp 338 19591 19601
spec 113 0 3270
mp 113 19602 19603
mp 19531 19556 19604
imp 13797 19539
spec 131 347 3270
spec 19606 8 19607
mp 1104 19608 3270
mp 19527 19605 19609
mp 19467 19523 19610
mp 472 19462 19611
imp 2685 95
all 19613
imp 19614 95
imp 3308 95
all 19616
imp 19617 95
imp 9012 95
all 19619
imp 19620 95
= 392 1
imp 3074 19622
imp 2429 19622
imp 16903 3098
all 19625
all 19626
imp 19627 18482
imp 19628 95
imp 19629 95
imp 268 19630
imp 19631 95
imp 19632 95
all 19633
imp 19634 95
imp 19635 95
all 19636
imp 19637 95
imp 19638 2635
imp 19639 95
imp 19640 95
all 19641
imp 19642 95
imp 19643 3297
imp 19644 95
imp 19645 95
imp 19624 19646
imp 19647 95
imp 19648 95
imp 19623 19649
imp 19650 95
imp 19651 95
all 19652
imp 19653 95
spec 19619 189 3270
= 189 1
imp 2435 19656
imp 1602 19656
imp 6164 2454
all 19659
all 19660
imp 19661 6184
imp 19662 95
imp 19663 95
imp 268 19664
imp 19665 95
imp 19666 95
all 19667
imp 19668 95
imp 19669 95
all 19670
imp 19671 95
imp 19672 15889
imp 19673 95
imp 19674 95
all 19675
imp 19676 95
imp 1646 2481
imp 2417 19678
imp 19679 95
imp 19677 19680
imp 19681 95
imp 19682 95
imp 19658 19683
imp 19684 95
imp 19685 95
imp 19657 19686
imp 19687 95
spec 19652 8 3270
mp 2435 3270 3270
intro 19690
dne 19691
intro 19692
mp 19657 3270 19693
mp 1602 3270 3270
intro 19695
dne 19696
intro 19697
mp 19658 3270 19698
imp 5960 1620
all 19700
all 19701
= 18219 5966
imp 19703 95
all 19704
imp 19705 95
+ 5971 6515
= 20 19707
imp 19708 95
all 19709
imp 19710 95
imp 19711 95
imp 19706 19712
imp 19713 95
imp 19714 95
imp 19702 19715
imp 19716 95
imp 19717 95
imp 268 19718
imp 19719 95
imp 19720 95
all 19721
imp 19722 95
imp 19723 95
all 19724
imp 19725 95
* 6154 8
= 19727 148
imp 19728 95
imp 19726 19729
imp 19730 95
spec 19675 6154 3270
= 17071 6170
imp 19733 95
all 19734
imp 19735 95
+ 6175 17069
= 20 19737
imp 19738 95
all 19739
imp 19740 95
imp 19741 95
imp 19736 19742
imp 19743 95
imp 19744 95
imp 19661 19745
imp 19746 95
imp 19747 95
imp 268 19748
imp 19749 95
imp 19750 95
all 19751
imp 19752 95
imp 19753 95
all 19754
imp 19755 95
imp 2507 19756
spec 17142 20 17143
spec 19757 0 19758
mp 1679 19759 3270
mp 19726 3270 19760
* 851 20
= 19762 0
* 605 70
* 612 10525
= 19765 0
= 19765 2476
refl 19764
law 19768
subst 19767 70 133 3270 19769
subst 19766 10343 148 3270 19770
* 0 1160
= 0 19765
* 0 11367
* 8 13173
= 19775 65
refl 19774
law 19777
subst 19776 11367 1160 13176 19778
spec 13044 8 13045
* 1647 8
* 5191 20
= 19782 1517
refl 19781
law 19784
subst 19783 1647 6154 13050 19785
= 0 19782
spec 13057 8 13063
subst 19787 19781 19764 19788 19785
subst 19766 19781 19727 19786 19789
subst 19766 19727 19774 19780 19790
subst 19766 19774 19772 19779 19791
subst 19773 19764 19772 19792 19769
subst 19763 19774 19772 19779 19780
subst 19763 19772 19764 19793 19794
subst 19763 19764 148 19771 19795
mp 19728 19761 19796
intro 19797
mp 19731 19732 19798
intro 19799
mp 19677 3270 19800
mp 2417 3270 3270
= 2476 1
mul0 605
law 19804
subst 19803 1 133 14671 19805
= 0 17449
refl 10343
law 19808
subst 19807 10343 148 3270 19809
subst 14877 10343 1 19806 19810
mp 1602 3270 19811
intro 19812
mp 1103 19802 19813
intro 19814
intro 19815
mp 19679 19801 19816
intro 19817
mp 19682 19699 19818
intro 19819
mp 19685 19694 19820
intro 19821
mp 19688 19689 19822
intro 19823
mp 19654 19655 19824
intro 19825
intro 19826
mp 1005 3270 3270
intro 19828
intro 19829
mp 2990 3270 19830
intro 19831
dne 19832
mp 1005 19827 19833
intro 19834
mp 1679 3270 3270
intro 19836
intro 19837
mp 2990 3270 19838
intro 19839
dne 19840
mp 1679 19835 19841
intro 19842
mp 2991 19843 3270
mp 19621 3270 19844
intro 19845
gen 19846
mp 2993 3270 19847
intro 19848
dne 19849
intro 19850
mp 2996 3270 3270
intro 19852
intro 19853
mp 2998 3270 19854
intro 19855
dne 19856
mp 2996 19851 19857
intro 19858
mp 2994 3270 3270
intro 19860
intro 19861
mp 2998 3270 19862
intro 19863
dne 19864
mp 2994 19859 19865
intro 19866
mp 2999 3270 3270
intro 19868
intro 19869
mp 3001 3270 19870
intro 19871
dne 19872
mp 2999 19867 19873
intro 19874
mp 3001 3270 14792
intro 19876
dne 19877
mp 954 19875 19878
intro 19879
mp 3002 3270 3270
intro 19881
intro 19882
mp 3004 3270 19883
intro 19884
dne 19885
mp 3002 19880 19886
intro 19887
mp 1664 3270 3270
intro 19889
intro 19890
mp 3004 3270 19891
intro 19892
dne 19893
mp 1664 19888 19894
intro 19895
mp 3005 19896 3270
mp 19618 3270 19897
intro 19898
gen 19899
mp 3007 3270 19900
intro 19901
dne 19902
mp 19615 3270 19903
intro 19904
gen 19905
mp 19345 19612 19906
intro 19907
dne 19908
mp 19457 3270 19909
intro 19910
gen 19911
mp 1106 3270 19912
intro 19913
dne 19914
mp 19305 3270 19915
intro 19916
mp 1108 19454 19917
intro 19918
dne 19919
mp 19305 3270 19920
intro 19921
mp 212 3270 3270
intro 19923
dne 19924
intro 19925
intro 19926
mp 19408 19442 19927
intro 19928
mp 19411 12552 19929
intro 19930
mp 19414 19419 19931
intro 19932
mp 19417 19418 19933
intro 19934
mp 19397 19398 19935
intro 19936
mp 19305 3270 19937
intro 19938
mp 213 19922 19939
intro 19940
dne 19941
mp 19305 3270 19942
intro 19943
intro 15344
mp 19408 19442 19945
intro 19946
mp 19411 12552 19947
intro 19948
mp 19414 19419 19949
intro 19950
mp 19417 19418 19951
intro 19952
mp 19397 19398 19953
intro 19954
mp 19305 3270 19955
intro 19956
mp 19378 19944 19957
intro 19958
dne 19959
intro 19960
imp 1976 19460
spec 19962 0 3270
imp 142 207
imp 833 19964
spec 11693 8 11694
spec 19965 20 19966
mp 472 19967 3270
= 758 9
imp 19969 95
all 19970
imp 19971 95
imp 19972 142
spec 361 8 3270
spec 19973 20 19974
mp 679 19975 3270
mp 468 19968 19976
mp 516 19963 19977
intro 19978
gen 19979
mp 19348 19961 19980
intro 19981
gen 19982
intro 19983
gen 19984
mp 19357 19377 19985
mp 19338 19354 19986
gen 19987
mp 1041 19335 19988
intro 19989
* 654 20
+ 19991 0
= 19992 169
imp 19993 95
all 19994
imp 19995 95
= 935 19991
imp 19997 95
all 19998
imp 19999 95
* 656 133
= 1296 20001
imp 20002 95
all 20003
imp 20004 95
+ 20001 0
= 20006 8
imp 20007 95
all 20008
imp 20009 95
= 1296 8
imp 20011 95
all 20012
imp 20013 95
imp 20010 20014
imp 20005 20015
= 17925 20
imp 20017 95
all 20018
imp 20019 95
= 17925 8
imp 20021 95
all 20022
imp 20023 95
imp 129 20024
imp 20020 20025
all 20026
s 169
spec 146 20028 3270
spec 20027 7785 20029
spec 20016 76 20030
+ 167 57
+ 20032 0
= 20033 19991
imp 20034 95
all 20035
imp 20036 95
= 935 20032
imp 20038 95
all 20039
imp 20040 95
+ 1294 57
= 1296 20042
imp 20043 95
all 20044
imp 20045 95
+ 20042 0
= 20047 8
imp 20048 95
all 20049
imp 20050 95
imp 20051 20014
imp 20046 20052
+ 169 57
spec 20027 20054 20029
spec 20053 7785 20055
= 20028 20054
= 934 0
imp 20058 20014
spec 131 20028 3270
spec 20059 20054 20060
+ 57 10499
= 0 20032
= 20032 0
+ 10499 57
+ 2338 0
+ 0 2338
= 20066 20067
spec 18 10499 3270
spec 20068 57 20069
= 20032 19493
refl 20054
law 20072
subst 20071 169 10499 17342 20073
subst 20064 20065 20062 20070 20074
subst 20063 20054 20062 20075 20073
s 10499
+ 2338 57
= 0 20078
= 20078 0
+ 10499 1
s 20081
+ 2338 1
s 20083
= 20084 214
add0 10499
law 20086
refl 20082
law 20088
subst 20085 20081 10499 20087 20089
addS 10499 1
law 20091
subst 20080 20082 20077 20090 20092
refl 20065
law 20094
subst 20079 20065 20077 20093 20095
= 934 214
refl 20028
law 20098
subst 20097 169 10499 17342 20099
subst 20058 20077 20065 20096 20100
subst 20058 20065 20062 20070 20101
subst 20058 20062 20054 20076 20102
mp 20057 20061 20103
mp 20041 20056 20104
+ 167 20
+ 20106 0
= 20107 19991
imp 20108 95
all 20109
imp 20110 95
= 20033 20106
imp 20112 95
all 20113
imp 20114 95
+ 1294 133
= 20047 20116
imp 20117 95
all 20118
imp 20119 95
+ 20116 0
= 20121 8
imp 20122 95
all 20123
imp 20124 95
imp 20125 20051
imp 20120 20126
+ 6703 57
+ 20128 0
= 20129 20
imp 20130 95
all 20131
imp 20132 95
= 20129 8
imp 20134 95
all 20135
imp 20136 95
imp 129 20137
imp 20133 20138
all 20139
+ 169 8
spec 146 20054 3270
spec 20140 20141 20142
spec 20127 7785 20143
= 168 167
imp 20145 95
all 20146
imp 20147 95
= 14532 1294
imp 20149 95
all 20150
imp 20151 95
+ 1294 8
= 20047 20153
imp 20154 95
all 20155
imp 20156 95
imp 338 20157
imp 20152 20158
+ 6703 0
= 20160 6703
imp 20161 95
all 20162
imp 20163 95
+ 6703 20
+ 20165 0
+ 6703 8
= 20166 20167
imp 20168 95
all 20169
imp 20170 95
imp 129 20171
imp 20164 20172
all 20173
+ 6720 0
= 20175 133
imp 20176 95
all 20177
imp 20178 95
+ 6720 20
+ 20180 0
= 20181 156
imp 20182 95
all 20183
imp 20184 95
imp 129 20185
imp 20179 20186
all 20187
all 20188
spec 165 169 3270
spec 20189 169 20190
spec 20174 57 20191
spec 20159 8 20192
spec 113 169 3270
mp 20148 20193 20194
mp 334 20195 3270
mp 20115 20144 20196
= 20141 7785
= 20106 0
imp 20199 20125
spec 131 20141 3270
spec 20200 7785 20201
+ 8 10499
= 0 19991
= 19991 0
* 18059 8
* 6270 20
= 20207 0
+ 254 169
+ 7718 167
= 20210 0
+ 8 169
+ 20 167
= 20213 28
refl 20212
law 20215
subst 20214 169 10499 17342 20216
+ 0 167
= 20210 20218
spec 62 8 3270
refl 20209
law 20221
subst 20219 254 8 20220 20222
subst 20211 20212 20203 20217 20223
* 6270 0
+ 61 1017
= 20225 20226
spec 6298 133 6299
spec 20227 8 20228
subst 20208 20209 20203 20224 20229
= 19991 1517
= 654 0
spec 13024 57 13025
= 0 6306
= 6306 0
= 6314 214
refl 7150
law 20237
subst 20236 7149 133 12058 20238
addS 133 1
law 20240
subst 20235 7150 392 20239 20241
refl 7144
law 20243
subst 20234 7144 392 20242 20244
subst 20232 7144 18059 20233 20245
refl 7785
law 20247
subst 20231 392 18059 20246 20248
subst 20205 20206 20203 20230 20249
subst 20204 7785 20203 20250 20248
+ 10499 8
spec 20068 8 20069
= 20106 45
refl 20141
law 20255
subst 20254 169 10499 17342 20256
subst 20199 20252 20203 20253 20257
subst 20199 20203 7785 20251 20258
mp 20198 20202 20259
mp 20111 20197 20260
mp 20037 20105 20261
mp 20000 20031 20262
= 6363 148
imp 20264 95
all 20265
imp 20266 95
= 20006 1955
imp 20268 95
all 20269
imp 20270 95
imp 142 20271
imp 20267 20272
= 3168 288
imp 20274 95
all 20275
imp 20276 95
* 882 20
+ 20278 0
= 20279 2142
imp 20280 95
all 20281
imp 20282 95
imp 129 20283
imp 20277 20284
all 20285
* 1435 20
+ 20287 0
= 20288 169
imp 20289 95
all 20290
imp 20291 95
imp 129 20292
imp 16987 20293
all 20294
all 20295
spec 178 392 3270
spec 20296 20 20297
spec 20286 8 20298
spec 20273 0 20299
mp 933 20300 3270
mp 129 20301 3270
mp 19996 20263 20302
intro 20303
intro 20304
intro 20305
gen 20306
gen 20307
gen 20308
gen 20309
mp 946 19990 20310
intro 20311
imp 1229 95
all 20313
imp 20314 95
imp 927 20315
all 20316
imp 1202 95
all 20318
imp 20319 95
ind 927
spec 20318 57 3270
spec 323 0 3270
mp 323 20322 20323
intro 20324
mp 20320 20321 20325
imp 15569 95
all 20327
imp 20328 95
spec 20327 1517 3270
s 11206
+ 20331 0
= 20332 5966
imp 20333 95
all 20334
imp 20335 95
+ 5971 11206
= 20 20337
imp 20338 95
all 20339
imp 20340 95
imp 20341 95
imp 20336 20342
imp 20343 95
imp 20344 95
imp 15558 20345
imp 20346 95
imp 20347 95
imp 268 20348
imp 20349 95
imp 20350 95
all 20351
imp 20352 95
imp 20353 95
all 20354
imp 20355 95
imp 1091 20356
s 13082
+ 20358 0
= 20359 895
imp 20360 95
all 20361
imp 20362 95
+ 900 13082
= 20 20364
imp 20365 95
all 20366
imp 20367 95
imp 20368 95
imp 20363 20369
imp 20370 95
imp 20371 95
imp 15580 20372
imp 20373 95
imp 20374 95
imp 268 20375
imp 20376 95
imp 20377 95
all 20378
imp 20379 95
imp 20380 95
all 20381
imp 20382 95
imp 1285 20383
all 20384
spec 923 20 3270
spec 20385 8 20386
spec 20357 0 20387
mp 881 20388 3270
mp 920 20330 20389
intro 20390
mp 20329 3270 20391
intro 20392
gen 20393
mp 926 3270 20394
intro 20395
dne 20396
intro 20397
gen 20398
mp 20317 20326 20399
gen 20400
mp 929 20312 20401
intro 20402
s 11220
+ 20404 0
= 20405 5966
imp 20406 95
all 20407
imp 20408 95
+ 5971 11220
= 20 20410
imp 20411 95
all 20412
imp 20413 95
imp 20414 95
imp 20409 20415
imp 20416 95
imp 20417 95
imp 15558 20418
imp 20419 95
imp 20420 95
imp 268 20421
imp 20422 95
imp 20423 95
all 20424
imp 20425 95
imp 20426 95
all 20427
imp 20428 95
s 11317
+ 20430 0
= 20431 6170
imp 20432 95
all 20433
imp 20434 95
+ 6175 11317
= 20 20436
imp 20437 95
all 20438
imp 20439 95
imp 20440 95
imp 20435 20441
imp 20442 95
imp 20443 95
imp 18394 20444
imp 20445 95
imp 20446 95
imp 268 20447
imp 20448 95
imp 20449 95
all 20450
imp 20451 95
imp 20452 95
all 20453
imp 20454 95
= 10 474
imp 20456 95
all 20457
imp 20458 95
* 0 474
+ 20460 8
= 605 20461
imp 20462 95
all 20463
imp 20464 95
imp 20465 95
imp 20459 20466
imp 20467 95
imp 20468 287
imp 6164 20469
all 20470
all 20471
imp 20472 95
imp 20443 20473
imp 20474 95
imp 20475 95
all 20476
imp 20477 95
imp 20478 95
all 20479
imp 621 287
imp 16903 20481
all 20482
all 20483
imp 20484 95
imp 18481 20485
imp 20486 95
imp 20487 95
all 20488
imp 20489 95
imp 20490 95
all 20491
imp 20492 95
= 816 785
imp 20494 95
all 20495
imp 20496 95
imp 20497 95
imp 782 20498
imp 20499 95
imp 20500 287
imp 776 20501
all 20502
all 20503
imp 20504 95
imp 772 20505
imp 20506 95
imp 20507 95
all 20508
imp 20509 95
imp 20510 95
all 20511
imp 20512 95
all 20513
all 20514
spec 808 8 3270
spec 20515 0 20516
spec 806 392 20517
spec 20493 2338 20518
* 605 783
s 20520
+ 20521 0
= 20522 16912
imp 20523 95
all 20524
imp 20525 95
+ 16917 20520
= 20 20527
imp 20528 95
all 20529
imp 20530 95
imp 20531 95
imp 20526 20532
imp 20533 95
imp 20534 95
imp 18469 20535
imp 20536 95
imp 20537 95
imp 268 20538
imp 20539 95
imp 20540 95
all 20541
imp 20542 95
imp 20543 95
all 20544
imp 20545 95
imp 16948 1620
all 20547
all 20548
* 612 816
s 20550
+ 20551 0
= 20552 16954
imp 20553 95
all 20554
imp 20555 95
+ 16959 20550
= 20 20557
imp 20558 95
all 20559
imp 20560 95
imp 20561 95
imp 20556 20562
imp 20563 95
imp 20564 95
imp 20549 20565
imp 20566 95
imp 20567 95
imp 268 20568
imp 20569 95
imp 20570 95
all 20571
imp 20572 95
imp 20573 95
all 20574
imp 20575 95
= 133 261
imp 20577 95
all 20578
imp 20579 95
imp 20580 95
imp 259 20581
imp 20582 95
= 288 1397
imp 20584 95
all 20585
imp 20586 95
imp 20587 95
imp 1396 20588
imp 20589 95
imp 18622 20590
imp 16903 20591
all 20592
all 20593
= 133 20527
imp 20595 95
all 20596
imp 20597 95
imp 20598 95
imp 20526 20599
imp 20600 95
imp 20601 95
imp 20594 20602
imp 20603 95
imp 20604 95
imp 20583 20605
imp 20606 95
imp 20607 95
all 20608
imp 20609 95
spec 20574 8 3270
spec 20608 0 3270
= 253 19080
imp 20613 95
all 20614
imp 20615 95
+ 19085 57
= 148 20617
imp 20618 95
all 20619
imp 20620 95
imp 20621 95
imp 20616 20622
imp 20623 95
= 325 882
imp 20625 95
all 20626
imp 20627 95
= 325 1435
imp 20629 95
all 20630
imp 20631 95
* 57 148
s 20633
= 10 20634
imp 20635 95
all 20636
imp 20637 95
* 0 20634
+ 20639 8
= 288 20640
imp 20641 95
all 20642
imp 20643 95
imp 20644 95
imp 20638 20645
imp 20646 95
imp 20647 19076
imp 20632 20648
spec 20471 1 3270
spec 20649 57 20650
spec 329 288 3270
mp 20628 20651 20652
mp 20624 20653 3270
mp 268 3270 20654
= 8 612
imp 20656 95
* 292 288
s 20658
= 961 20659
imp 20660 95
all 20661
imp 20662 95
* 0 20659
+ 20664 959
= 605 20665
imp 20666 95
all 20667
imp 20668 95
imp 20669 95
imp 20663 20670
imp 20671 95
+ 292 0
= 20673 3783
imp 20674 95
all 20675
imp 20676 95
+ 18742 0
= 20678 3102
imp 20679 95
all 20680
imp 20681 95
* 18742 605
s 20683
= 10 20684
imp 20685 95
all 20686
imp 20687 95
* 0 20684
+ 20689 8
= 612 20690
imp 20691 95
all 20692
imp 20693 95
imp 20694 95
imp 20688 20695
imp 20696 95
* 18742 148
s 20698
= 10 20699
imp 20700 95
all 20701
imp 20702 95
* 0 20699
+ 20704 8
= 288 20705
imp 20706 95
all 20707
imp 20708 95
imp 20709 95
imp 20703 20710
imp 20711 95
imp 20697 20712
imp 20682 20713
imp 792 20468
imp 16948 20715
all 20716
spec 20717 9 3270
spec 20714 6219 20718
= 20678 9
imp 20720 95
all 20721
imp 20722 95
imp 11690 20723
spec 196 9 3270
spec 20724 612 20725
mp 1336 20726 3270
mp 20677 20719 20727
* 392 605
s 20729
= 10 20730
imp 20731 95
all 20732
imp 20733 95
* 0 20730
+ 20735 8
= 612 20736
imp 20737 95
all 20738
imp 20739 95
imp 20740 95
imp 20734 20741
imp 20742 95
= 1392 20684
imp 20744 95
all 20745
imp 20746 95
+ 20689 1390
= 612 20748
imp 20749 95
all 20750
imp 20751 95
imp 20752 95
imp 20747 20753
imp 20754 95
imp 20743 20755
imp 12364 20756
* 292 612
s 20758
= 1607 20759
imp 20760 95
all 20761
imp 20762 95
* 0 20759
+ 20764 1605
= 783 20765
imp 20766 95
all 20767
imp 20768 95
imp 20769 95
imp 20763 20770
imp 20771 95
imp 792 20772
imp 3779 20773
all 20774
spec 20775 8 3270
spec 20757 0 20776
mp 1336 20777 3270
all 20717
imp 16991 826
all 20780
all 20781
= 758 3102
imp 20783 95
all 20784
imp 20785 95
imp 717 20743
imp 20786 20787
imp 20782 20788
s 2438
= 190 20790
imp 20791 95
all 20792
imp 20793 95
* 189 816
s 20795
= 10 20796
imp 20797 95
all 20798
imp 20799 95
* 0 20796
+ 20801 8
= 1389 20802
imp 20803 95
all 20804
imp 20805 95
imp 20806 95
imp 20800 20807
imp 20808 95
imp 20809 792
imp 20794 20810
all 20811
all 20812
imp 20468 792
imp 16948 20814
imp 20813 20815
all 20816
* 189 1389
s 20818
= 10 20819
imp 20820 95
all 20821
imp 20822 95
* 0 20819
+ 20824 8
= 1604 20825
imp 20826 95
all 20827
imp 20828 95
imp 20829 95
imp 20823 20830
imp 20831 95
imp 20832 825
imp 604 20833
all 20834
all 20835
imp 621 825
imp 833 20837
imp 20836 20838
all 20839
all 20840
* 189 1604
s 20842
= 10 20843
imp 20844 95
all 20845
imp 20846 95
* 0 20843
+ 20848 8
= 2438 20849
imp 20850 95
all 20851
imp 20852 95
imp 20853 95
imp 20847 20854
imp 20855 95
= 1389 614
imp 20857 95
all 20858
imp 20859 95
imp 20860 95
imp 611 20861
imp 20862 95
imp 20856 20863
imp 604 20864
all 20865
all 20866
= 783 736
imp 20868 95
all 20869
imp 20870 95
imp 20871 95
imp 734 20872
imp 20873 95
imp 20874 20809
imp 833 20875
imp 20867 20876
all 20877
all 20878
all 20879
* 189 2438
s 20881
= 10 20882
imp 20883 95
all 20884
imp 20885 95
* 0 20882
+ 20887 8
= 3082 20888
imp 20889 95
all 20890
imp 20891 95
imp 20892 95
imp 20886 20893
imp 20894 95
imp 20895 621
imp 604 20896
all 20897
all 20898
imp 840 20832
imp 833 20900
imp 20899 20901
all 20902
all 20903
all 20904
all 20905
= 3369 818
imp 20907 95
all 20908
imp 20909 95
imp 20910 95
imp 815 20911
imp 20912 95
imp 20913 621
imp 604 20914
all 20915
all 20916
= 2438 614
imp 20918 95
all 20919
imp 20920 95
imp 20921 95
imp 611 20922
imp 20923 95
imp 840 20924
imp 833 20925
imp 20917 20926
all 20927
all 20928
all 20929
all 20930
all 20931
spec 849 288 3270
spec 20932 148 20933
spec 20906 133 20934
spec 20880 20 20935
spec 20841 1435 20936
spec 20817 8 20937
spec 20789 0 20938
mp 20779 20939 3270
mp 6164 20940 3270
mp 287 20941 3270
mp 20468 20778 20942
mp 20672 20728 20943
intro 20944
= 28 783
imp 20946 95
all 20947
imp 20948 95
imp 1962 11690
imp 142 20950
spec 231 8 3270
spec 20951 612 20952
spec 19973 612 19974
mp 6164 20954 3270
mp 20949 20953 20955
mp 20657 20956 3270
mp 1336 20945 20957
mp 973 3270 20958
intro 20959
* 20 1389
s 20961
+ 20962 0
s 9
* 20964 148
s 20965
= 20963 20966
imp 20967 95
all 20968
imp 20969 95
* 0 20966
+ 20971 20961
= 288 20972
imp 20973 95
all 20974
imp 20975 95
imp 20976 95
imp 20970 20977
imp 20978 95
subst 1048 8 612 3270 5939
* 16995 148
s 20981
= 1392 20982
imp 20983 95
all 20984
imp 20985 95
* 0 20982
+ 20987 1390
= 288 20988
imp 20989 95
all 20990
imp 20991 95
imp 20992 95
imp 20986 20993
imp 20994 95
* 3783 133
s 20996
= 10 20997
imp 20998 95
all 20999
imp 21000 95
* 0 20997
+ 21002 8
= 148 21003
imp 21004 95
all 21005
imp 21006 95
imp 21007 95
imp 21001 21008
imp 21009 95
= 4476 20997
imp 21011 95
all 21012
imp 21013 95
+ 21002 612
= 148 21015
imp 21016 95
all 21017
imp 21018 95
imp 21019 95
imp 21014 21020
imp 21021 95
* 3102 148
s 21023
= 4717 21024
imp 21025 95
all 21026
imp 21027 95
* 0 21024
+ 21029 783
= 288 21030
imp 21031 95
all 21032
imp 21033 95
imp 21034 95
imp 21028 21035
imp 21036 95
= 10 21024
imp 21038 95
all 21039
imp 21040 95
+ 21029 8
= 288 21042
imp 21043 95
all 21044
imp 21045 95
imp 21046 95
imp 21041 21047
imp 21048 95
imp 21049 8537
imp 21037 21050
* 4510 288
s 21052
= 190 21053
imp 21054 95
all 21055
imp 21056 95
* 0 21053
+ 21058 20
= 605 21059
imp 21060 95
all 21061
imp 21062 95
imp 21063 95
imp 21057 21064
imp 21065 95
= 10 21053
imp 21067 95
all 21068
imp 21069 95
+ 21058 8
= 605 21071
imp 21072 95
all 21073
imp 21074 95
imp 21075 95
imp 21070 21076
imp 21077 95
imp 21078 125
imp 21066 21079
all 21080
= 190 20730
imp 21082 95
all 21083
imp 21084 95
+ 20735 20
= 612 21086
imp 21087 95
all 21088
imp 21089 95
imp 21090 95
imp 21085 21091
imp 21092 95
imp 20743 125
imp 21093 21094
all 21095
all 21096
= 783 555
imp 21098 95
all 21099
imp 21100 95
imp 21101 95
imp 553 21102
imp 21103 95
= 783 710
imp 21105 95
all 21106
imp 21107 95
imp 21108 95
imp 709 21109
imp 21110 95
imp 21111 125
imp 21104 21112
all 21113
all 21114
all 21115
spec 723 133 3270
spec 21116 20 21117
spec 21097 612 21118
spec 21081 605 21119
spec 21051 0 21120
* 3783 288
s 21122
= 4476 21123
imp 21124 95
all 21125
imp 21126 95
* 0 21123
+ 21128 612
= 605 21129
imp 21130 95
all 21131
imp 21132 95
imp 21133 95
imp 21127 21134
imp 21135 95
= 4717 3783
imp 21137 95
all 21138
imp 21139 95
= 5230 3102
imp 21141 95
all 21142
imp 21143 95
* 3102 605
s 21145
= 10 21146
imp 21147 95
all 21148
imp 21149 95
* 0 21146
+ 21151 8
= 612 21152
imp 21153 95
all 21154
imp 21155 95
imp 21156 95
imp 21150 21157
imp 21158 95
imp 21159 21049
imp 21144 21160
spec 20717 612 3270
spec 21161 605 21162
spec 113 1435 3270
mp 21140 21163 21164
mp 21136 21165 3270
mp 21022 21121 21166
= 190 518
imp 21168 95
all 21169
imp 21170 95
* 0 518
+ 21172 20
= 288 21173
imp 21174 95
all 21175
imp 21176 95
imp 21177 95
imp 21171 21178
imp 21179 95
subst 21180 8 612 3270 3270
mp 21010 21167 21181
subst 20995 605 0 21182 3270
subst 20979 612 8 20980 21183
mp 973 3270 21184
intro 21185
mp 20657 20960 21186
intro 21187
dne 21188
intro 21189
intro 21190
gen 21191
gen 21192
mp 18394 3270 21193
mp 20443 21194 3270
intro 21195
mp 20446 20655 21196
intro 21197
mp 20449 20612 21198
intro 21199
mp 20610 20611 21200
intro 21201
intro 21202
mp 20472 3270 3270
intro 21204
intro 21205
mp 20474 3270 21206
intro 21207
dne 21208
mp 20472 21203 21209
intro 21210
mp 20443 3270 3270
intro 21212
intro 21213
mp 20474 3270 21214
intro 21215
dne 21216
mp 20443 21211 21217
intro 21218
mp 20475 21219 3270
mp 20576 3270 21220
intro 21221
gen 21222
mp 20477 3270 21223
intro 21224
dne 21225
mp 20546 3270 21226
intro 21227
gen 21228
mp 20480 20519 21229
intro 21230
dne 21231
intro 21232
mp 772 3270 3270
intro 21234
intro 21235
mp 871 3270 21236
intro 21237
dne 21238
mp 772 21233 21239
intro 21240
mp 869 3270 3270
intro 21242
intro 21243
mp 871 3270 21244
intro 21245
dne 21246
mp 869 21241 21247
intro 21248
mp 872 3270 3270
intro 21250
intro 21251
mp 874 3270 21252
intro 21253
dne 21254
mp 872 21249 21255
intro 21256
mp 874 3270 19028
intro 21258
dne 21259
mp 268 21257 21260
intro 21261
mp 875 21262 3270
mp 20455 3270 21263
intro 21264
gen 21265
mp 877 3270 21266
intro 21267
dne 21268
mp 20429 3270 21269
intro 21270
gen 21271
mp 880 3270 21272
intro 21273
dne 21274
intro 21275
gen 21276
gen 21277
gen 21278
mp 924 20403 21279
intro 21280
* 392 612
s 21282
= 10 21283
imp 21284 95
all 21285
imp 21286 95
* 0 21283
+ 21288 8
= 783 21289
imp 21290 95
all 21291
imp 21292 95
imp 21293 95
imp 21287 21294
imp 21295 95
imp 21296 95
all 21297
imp 825 95
all 21299
imp 21300 95
= 1389 280
imp 21302 95
all 21303
imp 21304 95
imp 21305 95
imp 278 21306
imp 21307 95
imp 21308 95
all 21309
imp 21310 95
all 21311
spec 429 605 3270
spec 21312 288 21313
spec 21301 8 21314
= 190 21283
imp 21316 95
all 21317
imp 21318 95
+ 21288 20
= 783 21320
imp 21321 95
all 21322
imp 21323 95
imp 21324 95
imp 21319 21325
imp 21326 95
* 654 783
s 21328
= 10 21329
imp 21330 95
all 21331
imp 21332 95
* 0 21329
+ 21334 8
= 816 21335
imp 21336 95
all 21337
imp 21338 95
imp 21339 95
imp 21333 21340
imp 21341 95
* 654 605
s 21343
= 190 21344
imp 21345 95
all 21346
imp 21347 95
* 0 21344
+ 21349 20
= 612 21350
imp 21351 95
all 21352
imp 21353 95
imp 21354 95
imp 21348 21355
imp 21356 95
= 10 21344
imp 21358 95
all 21359
imp 21360 95
+ 21349 8
= 612 21362
imp 21363 95
all 21364
imp 21365 95
imp 21366 95
imp 21361 21367
imp 21368 95
imp 21369 125
imp 21357 21370
* 656 612
s 21372
= 190 21373
imp 21374 95
all 21375
imp 21376 95
* 0 21373
+ 21378 20
= 783 21379
imp 21380 95
all 21381
imp 21382 95
imp 21383 95
imp 21377 21384
imp 21385 95
= 10 21373
imp 21387 95
all 21388
imp 21389 95
+ 21378 8
= 783 21391
imp 21392 95
all 21393
imp 21394 95
imp 21395 95
imp 21390 21396
imp 21397 95
imp 21398 125
imp 21386 21399
all 21400
* 392 783
s 21402
= 190 21403
imp 21404 95
all 21405
imp 21406 95
* 0 21403
+ 21408 20
= 816 21409
imp 21410 95
all 21411
imp 21412 95
imp 21413 95
imp 21407 21414
imp 21415 95
= 10 21403
imp 21417 95
all 21418
imp 21419 95
+ 21408 8
= 816 21421
imp 21422 95
all 21423
imp 21424 95
imp 21425 95
imp 21420 21426
imp 21427 95
imp 21428 125
imp 21416 21429
all 21430
all 21431
= 1389 555
imp 21433 95
all 21434
imp 21435 95
imp 21436 95
imp 553 21437
imp 21438 95
= 1389 710
imp 21440 95
all 21441
imp 21442 95
imp 21443 95
imp 709 21444
imp 21445 95
imp 21446 125
imp 21439 21447
all 21448
all 21449
all 21450
spec 723 288 3270
spec 21451 148 21452
spec 21432 20 21453
spec 21401 0 21454
spec 21371 8 21455
= 758 148
imp 21457 95
all 21458
imp 21459 95
= 655 288
imp 21461 95
all 21462
imp 21463 95
imp 21342 21369
imp 21464 21465
imp 776 20810
all 21467
spec 21468 20 3270
spec 21466 0 21469
mp 21460 21470 3270
mp 21296 21471 3270
mp 18741 21456 21472
mp 18916 21473 3270
subst 21342 0 8 21474 3270
mp 21327 3270 21475
intro 21476
gen 21477
mp 21298 21315 21478
intro 21479
dne 21480
intro 21481
intro 21482
intro 21483
gen 21484
gen 21485
gen 21486
gen 21487
gen 21488
gen 21489
gen 21490
mp 850 21281 21491
intro 21492
imp 457 377
imp 338 21494
all 21495
+ 288 20
+ 21497 0
= 21498 8
imp 21499 95
all 21500
imp 21501 95
imp 21502 95
imp 21496 21503
imp 21504 95
imp 21505 95
imp 338 21506
imp 21507 95
imp 21508 95
all 21509
+ 605 133
+ 21511 0
= 21512 8
imp 21513 95
all 21514
imp 21515 95
imp 21516 95
imp 380 21517
imp 21518 95
imp 21519 95
imp 338 21520
imp 21521 95
imp 21522 95
all 21523
imp 21524 95
spec 390 134 3270
spec 21525 8 21526
imp 825 287
imp 958 21528
all 21529
all 21530
imp 21531 95
imp 1253 21532
imp 21533 95
imp 21534 95
all 21535
imp 21536 95
imp 21537 95
all 21538
imp 21539 95
imp 792 743
imp 776 21541
all 21542
all 21543
imp 21544 95
all 21545
imp 15994 377
imp 338 21547
all 21548
imp 825 743
imp 958 21550
all 21551
all 21552
imp 21553 95
all 21554
imp 21555 95
imp 14872 21556
imp 21549 21557
imp 338 21558
imp 20809 743
imp 604 21560
all 21561
all 21562
imp 21563 95
all 21564
imp 21565 95
imp 16081 21566
imp 380 21567
imp 338 21568
all 21569
= 1604 614
imp 21571 95
all 21572
imp 21573 95
imp 21574 95
imp 611 21575
imp 21576 95
imp 21577 743
imp 604 21578
all 21579
all 21580
imp 21581 95
all 21582
imp 21583 95
imp 18787 21584
imp 380 21585
imp 338 21586
all 21587
all 21588
spec 756 148 3270
spec 21589 133 21590
spec 21570 20 21591
spec 21559 0 21592
mp 338 21593 3270
mp 21496 21594 3270
= 1483 21497
imp 21596 95
all 21597
imp 21598 95
= 1596 21511
imp 21600 95
all 21601
imp 21602 95
imp 21516 14872
imp 21603 21604
imp 129 16081
imp 16045 21606
all 21607
spec 146 148 3270
spec 21608 13767 21609
spec 21605 0 21610
= 13767 13767
spec 21597 8 3270
refl 13767
law 21614
mp 21612 21613 21615
intro 21616
mp 21599 21611 21617
mp 21502 21618 3270
mp 13969 21595 21619
imp 20809 287
imp 1336 21621
all 21622
all 21623
imp 21624 95
imp 15094 21625
imp 21626 95
imp 21627 95
all 21628
imp 21629 95
imp 21630 95
all 21631
imp 21632 95
s 20001
= 655 21634
imp 21635 95
all 21636
imp 21637 95
* 0 21634
+ 21639 148
= 8 21640
imp 21641 95
all 21642
imp 21643 95
imp 21644 95
imp 21638 21645
imp 21646 95
= 148 20461
imp 21648 95
all 21649
imp 21650 95
imp 21651 95
imp 20459 21652
imp 21653 95
= 133 20461
imp 21655 95
all 21656
imp 21657 95
imp 21658 95
imp 20459 21659
imp 21660 95
imp 21654 21661
imp 958 21662
all 21663
all 21664
imp 21665 95
imp 21647 21666
imp 21667 95
imp 21668 95
all 21669
imp 15994 509
imp 338 21671
all 21672
imp 14876 590
imp 338 21674
all 21675
* 882 148
s 21677
= 190 21678
imp 21679 95
all 21680
imp 21681 95
* 0 21678
+ 21683 20
= 8 21684
imp 21685 95
all 21686
imp 21687 95
imp 21688 95
imp 21682 21689
imp 21690 95
= 288 614
imp 21692 95
all 21693
imp 21694 95
imp 21695 95
imp 611 21696
imp 21697 95
imp 21698 628
imp 1336 21699
all 21700
all 21701
imp 21702 95
imp 21691 21703
imp 21704 95
imp 21705 95
all 21706
imp 21707 95
imp 373 21708
imp 21676 21709
imp 586 21710
imp 373 461
imp 338 21712
all 21713
= 8 18909
imp 21715 95
all 21716
imp 21717 95
imp 21718 95
imp 18908 21719
imp 21720 95
= 605 785
imp 21722 95
all 21723
imp 21724 95
imp 21725 95
imp 782 21726
imp 21727 95
= 133 785
imp 21729 95
all 21730
imp 21731 95
imp 21732 95
imp 782 21733
imp 21734 95
imp 21728 21735
imp 604 21736
all 21737
all 21738
imp 21739 95
imp 21721 21740
imp 21741 95
imp 21742 95
all 21743
imp 21744 95
imp 457 21745
imp 21714 21746
imp 453 21747
all 21748
spec 644 0 3270
spec 643 8 21750
spec 21749 133 21751
spec 21711 20 21752
mp 334 21753 3270
mp 21673 21754 3270
= 21512 20
imp 21756 95
all 21757
imp 21758 95
= 134 21511
imp 21760 95
all 21761
imp 21762 95
+ 612 148
= 149 21764
imp 21765 95
all 21766
imp 21767 95
+ 21764 0
= 21769 8
imp 21770 95
all 21771
imp 21772 95
imp 21773 728
imp 21768 21774
spec 15501 21497 15502
spec 21775 8 21776
+ 20 288
= 21778 21497
spec 21761 288 3270
spec 7141 288 7142
mp 21779 21780 21781
intro 21782
mp 21763 21777 21783
mp 21759 21784 3270
mp 138 21755 21785
imp 20832 287
imp 1431 21787
all 21788
all 21789
imp 21790 95
imp 3180 21791
imp 21792 95
imp 21793 95
all 21794
imp 21795 95
imp 21796 95
all 21797
imp 21798 95
spec 21797 0 3270
imp 825 21661
imp 958 21801
all 21802
all 21803
imp 21804 95
imp 21647 21805
imp 21806 95
spec 21628 20 3270
mp 21647 3270 3270
= 288 20736
imp 21810 95
all 21811
imp 21812 95
imp 21813 95
imp 20734 21814
imp 21815 95
= 148 20736
imp 21817 95
all 21818
imp 21819 95
imp 21820 95
imp 20734 21821
imp 21822 95
imp 21816 21823
imp 12348 21824
= 288 785
imp 21826 95
all 21827
imp 21828 95
imp 21829 95
imp 782 21830
imp 21831 95
imp 21728 21832
imp 1431 21833
all 21834
spec 21835 8 3270
spec 21825 0 21836
mp 958 21837 3270
* 392 816
s 21839
= 10 21840
imp 21841 95
all 21842
imp 21843 95
* 0 21840
+ 21845 8
= 1389 21846
imp 21847 95
all 21848
imp 21849 95
imp 21850 95
imp 21844 21851
imp 21852 95
imp 21853 21816
imp 12348 21854
imp 20832 21728
imp 1431 21856
all 21857
spec 21858 8 3270
spec 21855 0 21859
mp 958 21860 3270
mp 825 21861 3270
mp 21654 21838 21862
intro 21863
intro 21864
gen 21865
gen 21866
mp 21804 21809 21867
intro 21868
mp 21807 21808 21869
intro 21870
mp 21630 21800 21871
intro 21872
intro 21873
mp 21665 3270 3270
intro 21875
intro 21876
mp 21667 3270 21877
intro 21878
dne 21879
mp 21665 21874 21880
intro 21881
intro 21809
intro 21883
mp 21667 3270 21884
intro 21885
dne 21886
mp 21647 21882 21887
intro 21888
mp 21668 21889 3270
mp 21799 3270 21890
intro 21891
gen 21892
mp 21670 21786 21893
intro 21894
dne 21895
mp 21633 3270 21896
intro 21897
gen 21898
mp 21546 21620 21899
intro 21900
dne 21901
intro 21902
mp 21502 3270 3270
intro 21904
intro 21905
mp 21504 3270 21906
intro 21907
dne 21908
mp 21502 21903 21909
intro 21910
mp 21496 3270 3270
intro 21912
intro 21913
mp 21504 3270 21914
intro 21915
dne 21916
mp 21496 21911 21917
intro 21918
mp 21505 3270 3270
intro 21920
intro 21921
mp 21507 3270 21922
intro 21923
dne 21924
mp 21505 21919 21925
intro 21926
mp 338 3270 3270
intro 21928
intro 21929
mp 21507 3270 21930
intro 21931
dne 21932
mp 338 21927 21933
intro 21934
mp 21508 21935 3270
mp 21540 3270 21936
intro 21937
gen 21938
mp 21510 21527 21939
intro 21940
dne 21941
gen 21942
gen 21943
gen 21944
gen 21945
mp 809 21493 21946
intro 21947
imp 792 21661
imp 2272 21949
all 21950
all 21951
imp 21952 95
all 21953
imp 21954 95
imp 373 21955
all 21956
spec 21956 8 3270
mp 11568 21958 11590
intro 21959
= 190 654
imp 21961 95
all 21962
imp 21963 95
imp 21964 21949
all 21965
all 21966
imp 21967 95
all 21968
imp 21969 95
imp 516 21970
imp 21956 21971
all 21972
imp 272 744
all 21974
all 21975
imp 21976 95
all 21977
imp 21978 95
imp 3057 21979
ind 21956
= 1 280
imp 21982 95
all 21983
imp 21984 95
imp 21985 95
imp 278 21986
imp 21987 95
imp 20468 21988
imp 272 21989
all 21990
all 21991
spec 21977 1 3270
= 190 20
imp 21994 95
all 21995
imp 21996 95
spec 202 8 3270
= 758 1
imp 21999 95
all 22000
imp 22001 95
imp 118 11690
imp 22002 22003
spec 18796 1 18797
spec 22004 8 22005
mp 272 22006 3270
mp 3057 22007 5696
mp 21997 21998 22008
intro 22009
dne 22010
intro 22011
intro 22012
gen 22013
gen 22014
mp 21992 21993 22015
intro 22016
intro 22017
mp 21980 21981 22018
mp 373 3270 3270
= 190 656
imp 22021 95
all 22022
imp 22023 95
imp 825 628
imp 22024 22025
all 22026
all 22027
imp 22028 95
all 22029
imp 22030 95
imp 20743 95
all 22032
imp 792 95
all 22034
imp 22035 95
= 816 280
imp 22037 95
all 22038
imp 22039 95
imp 22040 95
imp 278 22041
imp 22042 95
imp 22043 95
all 22044
imp 22045 95
all 22046
spec 429 288 3270
spec 22047 148 22048
spec 22036 8 22049
imp 20809 21735
imp 886 22051
all 22052
all 22053
imp 22054 95
all 22055
imp 22056 95
s 6260
= 190 22058
imp 22059 95
all 22060
imp 22061 95
* 0 22058
+ 22063 20
= 8 22064
imp 22065 95
all 22066
imp 22067 95
imp 22068 95
imp 22062 22069
imp 22070 95
imp 21832 21735
imp 776 22072
all 22073
all 22074
imp 22075 95
imp 22071 22076
imp 22077 95
imp 22078 95
all 22079
imp 15994 2323
imp 338 22081
all 22082
s 6267
= 190 22084
imp 22085 95
all 22086
imp 22087 95
* 0 22084
+ 22089 20
= 8 22090
imp 22091 95
all 22092
imp 22093 95
imp 22094 95
imp 22088 22095
imp 22096 95
= 605 818
imp 22098 95
all 22099
imp 22100 95
imp 22101 95
imp 815 22102
imp 22103 95
= 133 818
imp 22105 95
all 22106
imp 22107 95
imp 22108 95
imp 815 22109
imp 22110 95
imp 22104 22111
imp 958 22112
all 22113
all 22114
imp 22115 95
imp 22097 22116
imp 22117 95
imp 22118 95
all 22119
imp 22120 95
imp 15994 22121
imp 22083 22122
imp 3737 22123
imp 373 2702
imp 338 22125
all 22126
= 8 21320
imp 22128 95
all 22129
imp 22130 95
imp 22131 95
imp 21319 22132
imp 22133 95
= 612 20802
imp 22135 95
all 22136
imp 22137 95
imp 22138 95
imp 20800 22139
imp 22140 95
= 133 20802
imp 22142 95
all 22143
imp 22144 95
imp 22145 95
imp 20800 22146
imp 22147 95
imp 22141 22148
imp 604 22149
all 22150
all 22151
imp 22152 95
imp 22134 22153
imp 22154 95
imp 22155 95
all 22156
imp 22157 95
imp 14876 22158
imp 22127 22159
imp 2771 22160
all 22161
= 783 614
imp 22163 95
all 22164
imp 22165 95
imp 22166 95
imp 611 22167
imp 22168 95
imp 22169 628
imp 604 22170
all 22171
all 22172
imp 22173 95
imp 600 22174
imp 22175 95
imp 22176 95
all 22177
imp 22178 95
imp 373 22179
imp 593 22180
imp 586 22181
all 22182
all 22183
spec 644 8 3270
spec 22184 133 22185
spec 22162 20 22186
spec 22124 0 22187
mp 453 22188 3270
= 11 612
imp 22190 95
all 22191
imp 22192 95
imp 22193 2323
imp 338 22194
spec 22195 0 3270
mp 338 22196 3270
= 149 605
imp 22198 95
all 22199
imp 22200 95
imp 13969 129
imp 4009 22202
spec 146 0 3270
spec 145 133 22204
spec 22203 288 22205
mp 457 22206 3270
mp 22201 22207 3270
mp 14876 22197 22208
intro 22209
intro 22210
gen 22211
mp 464 22189 22212
= 2431 148
imp 22214 95
all 22215
imp 22216 95
imp 18787 129
imp 20949 22218
spec 145 605 22204
spec 22219 133 22220
* 654 612
s 22222
= 10 22223
imp 22224 95
all 22225
imp 22226 95
* 0 22223
+ 22228 8
= 783 22229
imp 22230 95
all 22231
imp 22232 95
imp 22233 95
imp 22227 22234
imp 22235 95
= 11 783
imp 22237 95
all 22238
imp 22239 95
imp 22236 22240
= 11 816
imp 22242 95
all 22243
imp 22244 95
imp 825 22245
all 22246
= 11 1389
imp 22248 95
all 22249
imp 22250 95
imp 21308 22251
all 22252
all 22253
spec 649 605 3270
spec 22254 288 22255
spec 22247 20 22256
spec 22241 0 22257
mp 20743 22258 3270
mp 22193 22221 22259
mp 22217 22260 3270
mp 457 22213 22261
imp 20832 22111
imp 5960 22263
all 22264
all 22265
imp 22266 95
all 22267
imp 22268 95
spec 22267 0 3270
= 8 288
imp 22271 95
= 758 612
imp 22273 95
all 22274
imp 22275 95
= 605 21421
imp 22277 95
all 22278
imp 22279 95
imp 22280 95
imp 21420 22281
imp 22282 95
= 148 21421
imp 22284 95
all 22285
imp 22286 95
imp 22287 95
imp 21420 22288
imp 22289 95
imp 22283 22290
imp 22276 22291
= 288 20802
imp 22293 95
all 22294
imp 22295 95
imp 22296 95
imp 20800 22297
imp 22298 95
imp 22141 22299
imp 1336 22300
all 22301
spec 22302 8 3270
spec 22292 0 22303
mp 776 22304 3270
* 392 1389
s 22306
= 10 22307
imp 22308 95
all 22309
imp 22310 95
* 0 22307
+ 22312 8
= 1604 22313
imp 22314 95
all 22315
imp 22316 95
imp 22317 95
imp 22311 22318
imp 22319 95
imp 22320 22283
imp 22276 22321
imp 20856 22141
imp 1336 22323
all 22324
spec 22325 8 3270
spec 22322 0 22326
mp 776 22327 3270
mp 20809 22328 3270
mp 21832 22305 22329
intro 22330
spec 20951 288 20952
spec 19973 288 19974
mp 886 22333 3270
mp 11666 22332 22334
mp 22272 22335 3270
mp 776 22331 22336
mp 21735 3270 22337
intro 22338
* 9 783
s 22340
= 190 22341
imp 22342 95
all 22343
imp 22344 95
* 0 22341
+ 22346 20
= 148 22347
imp 22348 95
all 22349
imp 22350 95
imp 22351 95
imp 22345 22352
imp 22353 95
subst 1048 8 288 3270 5939
* 882 816
s 22356
= 10 22357
imp 22358 95
all 22359
imp 22360 95
* 0 22357
+ 22362 8
= 1389 22363
imp 22364 95
all 22365
imp 22366 95
imp 22367 95
imp 22361 22368
imp 22369 95
* 1435 783
s 22371
= 10 22372
imp 22373 95
all 22374
imp 22375 95
* 0 22372
+ 22377 8
= 148 22378
imp 22379 95
all 22380
imp 22381 95
imp 22382 95
imp 22376 22383
imp 22384 95
= 655 22357
imp 22386 95
all 22387
imp 22388 95
+ 22362 148
= 1389 22390
imp 22391 95
all 22392
imp 22393 95
imp 22394 95
imp 22389 22395
imp 22396 95
* 1435 1389
s 22398
= 6363 22399
imp 22400 95
all 22401
imp 22402 95
* 0 22399
+ 22404 288
= 1604 22405
imp 22406 95
all 22407
imp 22408 95
imp 22409 95
imp 22403 22410
imp 22411 95
= 10 22399
imp 22413 95
all 22414
imp 22415 95
+ 22404 8
= 1604 22417
imp 22418 95
all 22419
imp 22420 95
imp 22421 95
imp 22416 22422
imp 22423 95
imp 22424 13990
imp 22412 22425
* 3783 1604
s 22427
= 190 22428
imp 22429 95
all 22430
imp 22431 95
* 0 22428
+ 22433 20
= 2438 22434
imp 22435 95
all 22436
imp 22437 95
imp 22438 95
imp 22432 22439
imp 22440 95
= 10 22428
imp 22442 95
all 22443
imp 22444 95
+ 22433 8
= 2438 22446
imp 22447 95
all 22448
imp 22449 95
imp 22450 95
imp 22445 22451
imp 22452 95
imp 22453 125
imp 22441 22454
all 22455
* 392 2438
s 22457
= 190 22458
imp 22459 95
all 22460
imp 22461 95
* 0 22458
+ 22463 20
= 3082 22464
imp 22465 95
all 22466
imp 22467 95
imp 22468 95
imp 22462 22469
imp 22470 95
= 10 22458
imp 22472 95
all 22473
imp 22474 95
+ 22463 8
= 3082 22476
imp 22477 95
all 22478
imp 22479 95
imp 22480 95
imp 22475 22481
imp 22482 95
imp 22483 125
imp 22471 22484
all 22485
all 22486
= 3369 555
imp 22488 95
all 22489
imp 22490 95
imp 22491 95
imp 553 22492
imp 22493 95
= 3369 710
imp 22495 95
all 22496
imp 22497 95
imp 22498 95
imp 709 22499
imp 22500 95
imp 22501 125
imp 22494 22502
all 22503
all 22504
all 22505
spec 723 816 3270
spec 22506 783 22507
spec 22487 288 22508
spec 22456 133 22509
spec 22426 0 22510
mp 22397 22511 3270
mp 22370 22512 3270
subst 22385 133 0 22513 3270
intro 22514
* 9 1389
s 22516
= 190 22517
imp 22518 95
all 22519
imp 22520 95
* 0 22517
+ 22522 20
= 1604 22523
imp 22524 95
all 22525
imp 22526 95
imp 22527 95
imp 22521 22528
imp 22529 95
refl 288
law 22531
subst 2703 288 8 22355 22532
subst 22530 8 288 22533 3270
mp 22370 22515 22534
subst 22354 288 8 22355 22535
mp 21735 3270 22536
intro 22537
mp 22272 22339 22538
intro 22539
dne 22540
intro 22541
intro 22542
gen 22543
gen 22544
mp 22054 22270 22545
intro 22546
intro 22547
mp 22075 3270 3270
intro 22549
intro 22550
mp 22077 3270 22551
intro 22552
dne 22553
mp 22075 22548 22554
intro 22555
mp 22071 3270 3270
intro 22557
intro 22558
mp 22077 3270 22559
intro 22560
dne 22561
mp 22071 22556 22562
intro 22563
mp 22078 22564 3270
mp 22269 3270 22565
intro 22566
gen 22567
mp 22080 22262 22568
intro 22569
dne 22570
mp 22057 3270 22571
intro 22572
gen 22573
mp 22033 22050 22574
intro 22575
dne 22576
mp 22031 3270 22577
intro 22578
gen 22579
mp 21954 22020 22580
intro 22581
dne 22582
intro 22583
= 28 189
imp 22585 95
all 22586
imp 22587 95
imp 207 129
imp 22588 22589
spec 145 214 22204
spec 22590 20 22591
spec 123 0 3270
mp 123 22592 22593
mp 516 22594 3270
mp 373 22584 22595
intro 22596
intro 22597
gen 22598
mp 21973 22019 22599
mp 21957 21960 22600
intro 22601
intro 22602
intro 22603
gen 22604
gen 22605
gen 22606
gen 22607
mp 757 21948 22608
intro 22609
+ 563 8
= 22611 288
imp 22612 95
all 22613
imp 22614 95
imp 22615 95
imp 709 22616
imp 22617 95
+ 563 20
= 22619 288
imp 22620 95
all 22621
imp 22622 95
imp 22623 95
imp 553 22624
imp 22625 95
= 758 22058
imp 22627 95
all 22628
imp 22629 95
* 22058 0
+ 22631 133
= 22632 605
imp 22633 95
all 22634
imp 22635 95
imp 22636 95
imp 22630 22637
imp 22638 95
= 10 22058
imp 22640 95
all 22641
imp 22642 95
+ 22631 8
= 22644 605
imp 22645 95
all 22646
imp 22647 95
imp 22648 95
imp 22643 22649
imp 22650 95
imp 22651 1961
imp 22639 22652
* 22084 0
+ 22654 20
= 22655 612
imp 22656 95
all 22657
imp 22658 95
imp 22659 95
imp 22088 22660
imp 22661 95
= 10 22084
imp 22663 95
all 22664
imp 22665 95
+ 22654 8
= 22667 612
imp 22668 95
all 22669
imp 22670 95
imp 22671 95
imp 22666 22672
imp 22673 95
imp 22674 125
imp 22662 22675
all 22676
= 680 783
imp 22678 95
all 22679
imp 22680 95
imp 22681 95
imp 679 22682
imp 22683 95
= 398 783
imp 22685 95
all 22686
imp 22687 95
imp 22688 95
imp 396 22689
imp 22690 95
imp 22691 125
imp 22684 22692
all 22693
all 22694
spec 699 148 3270
spec 22695 273 22696
spec 22677 8 22697
spec 22653 0 22698
+ 22063 8
= 605 22700
imp 22701 95
all 22702
imp 22703 95
imp 22704 95
imp 22643 22705
imp 22706 95
imp 22707 22651
* 607 0
+ 22709 8
= 22710 612
imp 22711 95
all 22712
imp 22713 95
imp 22714 95
imp 611 22715
imp 22716 95
imp 621 22717
all 22718
= 783 280
imp 22720 95
all 22721
imp 22722 95
imp 22723 95
imp 278 22724
imp 22725 95
= 412 783
imp 22727 95
all 22728
imp 22729 95
imp 22730 95
imp 278 22731
imp 22732 95
imp 22726 22733
all 22734
all 22735
spec 704 148 3270
spec 22736 133 22737
spec 22719 20 22738
spec 22708 8 22739
mp 562 22740 3270
mp 22626 22699 22741
spec 22708 0 22739
mp 717 22743 3270
mp 22618 22742 22744
intro 22745
intro 22746
gen 22747
gen 22748
gen 22749
gen 22750
gen 22751
mp 724 22610 22752
intro 22753
mp 278 3270 3270
intro 22755
intro 22756
mp 286 3270 22757
intro 22758
dne 22759
mp 278 3270 22760
mp 284 3270 3270
intro 22762
intro 22763
mp 286 3270 22764
intro 22765
dne 22766
spec 22621 0 3270
* 521 8
+ 22769 20
= 22770 0
subst 2983 148 280 3270 15002
= 22770 45
= 563 554
spec 72 274 3270
spec 22774 0 22775
refl 412
law 22777
subst 22773 411 279 22776 22778
subst 22771 280 148 22772 22779
mp 413 22768 22780
intro 22781
mp 22623 3270 22782
intro 22783
gen 22784
mp 283 22767 22785
intro 22786
dne 22787
mp 416 22761 22788
intro 22789
intro 22790
gen 22791
gen 22792
gen 22793
gen 22794
mp 705 22754 22795
intro 22796
imp 666 95
all 22798
+ 661 20
= 662 22800
= 13023 7140
imp 22802 14729
spec 14995 20 14996
spec 22803 661 22804
+ 18599 148
= 22806 0
= 605 0
* 656 0
+ 22809 133
+ 18599 133
= 22810 22811
= 758 656
imp 22813 95
all 22814
imp 22815 95
= 655 882
imp 22817 95
all 22818
imp 22819 95
+ 978 133
= 22821 605
+ 22809 148
= 22823 605
imp 22824 225
imp 22822 22825
imp 22820 22826
= 6363 1435
imp 22828 95
all 22829
imp 22830 95
+ 1340 148
= 22832 612
* 882 0
+ 22834 288
= 22835 612
imp 22836 225
imp 22833 22837
imp 22831 22838
all 22839
= 3168 3783
imp 22841 95
all 22842
imp 22843 95
+ 1436 288
= 22845 783
* 1435 0
+ 22847 20
= 22848 783
imp 22849 225
imp 22846 22850
imp 22844 22851
all 22852
all 22853
= 655 3102
imp 22855 95
all 22856
imp 22857 95
+ 3784 133
= 22859 816
* 3783 0
+ 22861 20
= 22862 816
imp 22863 225
imp 22860 22864
imp 22858 22865
all 22866
all 22867
all 22868
all 14926
spec 674 288 3270
spec 22870 148 22871
spec 22869 20 22872
spec 22854 133 22873
spec 22840 0 22874
spec 22827 8 22875
mp 22816 22876 3270
mp 666 22877 3270
mp 663 22878 3270
mp 129 15421 22879
= 6363 882
imp 22881 95
all 22882
imp 22883 95
= 22806 605
= 22810 605
imp 22886 373
imp 22885 22887
imp 22884 22888
= 3168 1435
imp 22890 95
all 22891
imp 22892 95
+ 1340 288
= 22894 612
+ 22834 148
= 22896 612
imp 22897 225
imp 22895 22898
imp 22893 22899
all 22900
= 4476 3783
imp 22902 95
all 22903
imp 22904 95
+ 1436 605
= 22906 783
imp 22907 22850
imp 22905 22908
all 22909
all 22910
spec 22869 133 22872
spec 22911 20 22912
spec 22901 8 22913
spec 22889 0 22914
mp 660 22915 3270
mp 663 22916 3270
mp 666 22917 3270
mp 225 22880 22918
subst 1048 8 0 22919 5939
subst 1138 0 8 22920 4896
refl 22800
law 22922
subst 22812 8 0 22921 22923
= 0 22821
refl 665
law 22926
subst 22925 665 288 3270 22927
subst 22808 665 22800 22924 22928
subst 22807 288 22800 22929 3270
mp 22801 22805 22930
mp 14723 3270 22931
intro 22932
gen 22933
mp 22799 3270 22934
intro 22935
dne 22936
mp 40 3270 22937
intro 22938
gen 22939
mp 683 3270 22940
intro 22941
dne 22942
intro 22943
mp 691 3270 3270
intro 22945
intro 22946
mp 693 3270 22947
intro 22948
dne 22949
mp 691 22944 22950
intro 22951
mp 396 3270 3270
intro 22953
intro 22954
mp 693 3270 22955
intro 22956
dne 22957
mp 396 22952 22958
intro 22959
mp 694 22960 3270
intro 22961
mp 684 3270 3270
intro 22963
intro 22964
mp 686 3270 22965
intro 22966
dne 22967
mp 684 22962 22968
intro 22969
intro 14439
intro 22971
mp 686 3270 22972
intro 22973
dne 22974
mp 679 22970 22975
intro 22976
mp 687 22977 3270
intro 22978
intro 22979
gen 22980
gen 22981
gen 22982
gen 22983
mp 700 22797 22984
intro 22985
s 22806
+ 22987 0
= 22988 22806
imp 22989 95
all 22990
imp 22991 95
spec 202 662 3270
+ 22821 0
= 22994 22806
imp 22995 95
all 22996
imp 22997 95
= 22988 22821
imp 22999 95
all 23000
imp 23001 95
+ 18954 288
s 23003
+ 23004 0
+ 20278 148
= 23005 23006
imp 23007 95
all 23008
imp 23009 95
+ 23006 0
= 23011 8
imp 23012 95
all 23013
imp 23014 95
= 23005 8
imp 23016 95
all 23017
imp 23018 95
imp 23015 23019
imp 23010 23020
* 1435 148
+ 23022 605
s 23023
+ 23024 0
= 23025 20
imp 23026 95
all 23027
imp 23028 95
= 23025 8
imp 23030 95
all 23031
imp 23032 95
imp 129 23033
imp 23029 23034
all 23035
s 662
spec 146 23037 3270
spec 23036 665 23038
spec 23021 662 23039
+ 18599 656
+ 23041 0
= 23042 22821
imp 23043 95
all 23044
imp 23045 95
= 22988 23041
imp 23047 95
all 23048
imp 23049 95
+ 18954 882
= 23005 23051
imp 23052 95
all 23053
imp 23054 95
+ 23051 0
= 23056 8
imp 23057 95
all 23058
imp 23059 95
imp 23060 23019
imp 23055 23061
+ 661 654
spec 23036 23063 23038
spec 23062 665 23064
+ 18599 654
+ 23066 0
= 23067 23041
imp 23068 95
all 23069
imp 23070 95
= 22988 23066
imp 23072 95
all 23073
imp 23074 95
+ 18954 656
= 23005 23076
imp 23077 95
all 23078
imp 23079 95
+ 23076 0
= 23081 8
imp 23082 95
all 23083
imp 23084 95
imp 23085 23019
imp 23080 23086
+ 661 392
spec 23036 23088 23038
spec 23087 23063 23089
= 23037 23088
= 22987 0
imp 23092 23019
spec 131 23037 3270
spec 23093 23088 23094
= 0 23066
addS 661 133
law 23097
refl 23088
law 23099
subst 23096 23088 23037 23098 23100
mp 23091 23095 23101
mp 23075 23090 23102
+ 18599 0
= 23104 18599
imp 23105 95
all 23106
imp 23107 95
+ 18954 0
= 23109 18954
imp 23110 95
all 23111
imp 23112 95
+ 18954 8
= 23081 23114
imp 23115 95
all 23116
imp 23117 95
imp 15058 23118
imp 23113 23119
+ 23022 0
= 23121 23022
imp 23122 95
all 23123
imp 23124 95
+ 23022 20
+ 23126 0
+ 23022 8
= 23127 23128
imp 23129 95
all 23130
imp 23131 95
imp 129 23132
imp 23125 23133
all 23134
+ 21122 0
= 23136 133
imp 23137 95
all 23138
imp 23139 95
+ 21122 20
+ 23141 0
= 23142 156
imp 23143 95
all 23144
imp 23145 95
imp 129 23146
imp 23140 23147
all 23148
all 23149
spec 165 661 3270
spec 23150 661 23151
spec 23135 392 23152
spec 23120 654 23153
spec 113 661 3270
mp 23108 23154 23155
mp 660 23156 3270
mp 23071 23103 23157
mp 23050 23065 23158
+ 978 0
= 23160 22821
imp 23161 95
all 23162
imp 23163 95
= 23042 978
imp 23165 95
all 23166
imp 23167 95
= 23056 20278
imp 23169 95
all 23170
imp 23171 95
= 20279 8
imp 23173 95
all 23174
imp 23175 95
imp 23176 23060
imp 23172 23177
+ 23022 1435
+ 23179 0
= 23180 20
imp 23181 95
all 23182
imp 23183 95
= 23180 8
imp 23185 95
all 23186
imp 23187 95
imp 129 23188
imp 23184 23189
all 23190
spec 146 23063 3270
spec 23191 664 23192
spec 23178 665 23193
* 656 189
+ 23195 0
= 23196 978
imp 23197 95
all 23198
imp 23199 95
= 23042 23195
imp 23201 95
all 23202
imp 23203 95
* 882 392
= 23056 23205
imp 23206 95
all 23207
imp 23208 95
+ 23205 0
= 23210 8
imp 23211 95
all 23212
imp 23213 95
imp 23214 23060
imp 23209 23215
* 654 9
spec 23191 23217 23192
spec 23216 664 23218
= 23063 23217
= 23041 0
imp 23221 23060
spec 131 23063 3270
spec 23222 23217 23223
= 0 23195
mulS 654 8
law 23226
refl 23217
law 23228
subst 23225 23217 23063 23227 23229
mp 23220 23224 23230
mp 23204 23219 23231
= 23210 1340
imp 23233 95
all 23234
imp 23235 95
imp 11690 23236
imp 18953 23237
= 4476 1435
imp 23239 95
all 23240
imp 23241 95
= 20288 1436
imp 23243 95
all 23244
imp 23245 95
imp 129 23246
imp 23242 23247
all 23248
= 4717 133
imp 23250 95
all 23251
imp 23252 95
* 3783 20
+ 23254 0
= 23255 169
imp 23256 95
all 23257
imp 23258 95
imp 129 23259
imp 23253 23260
all 23261
all 23262
spec 178 654 3270
spec 23263 654 23264
spec 23249 9 23265
spec 23238 0 23266
mp 18949 23267 18987
mp 207 23268 3270
mp 23200 23232 23269
mp 23168 23194 23270
= 665 665
spec 23162 20 3270
mp 23272 23273 22927
intro 23274
mp 23164 23271 23275
mp 23046 23159 23276
mp 23002 23040 23277
= 665 662
= 22821 0
imp 23280 23015
spec 131 665 3270
spec 23281 662 23282
= 0 22806
refl 662
law 23285
subst 23284 662 288 3270 23286
subst 23280 288 662 23287 3270
mp 23279 23283 23288
mp 22998 23278 23289
mp 22992 22993 23290
intro 23291
imp 225 95
spec 652 0 3270
spec 651 8 23294
mp 23293 23295 3270
mp 207 23292 23296
intro 23297
dne 23298
intro 23299
intro 23300
intro 23301
gen 23302
gen 23303
gen 23304
gen 23305
gen 23306
gen 23307
mp 675 22986 23308
intro 23309
imp 1138 95
spec 231 0 3270
spec 230 8 23312
mp 225 23313 14120
spec 8520 0 8521
subst 1138 0 8 3270 4896
mp 125 23315 23316
mp 129 3270 23317
intro 23318
mp 23311 23314 23319
intro 23320
gen 23321
gen 23322
mp 653 23310 23323
intro 23324
+ 8 279
= 23326 148
spec 4007 279 3270
* 8 521
+ 20 23329
= 23330 0
spec 8479 279 8480
subst 23331 280 148 22772 23332
mp 23327 23328 23333
intro 23334
mp 4009 3270 23335
intro 23336
gen 23337
mp 283 22767 23338
intro 23339
dne 23340
intro 23341
gen 23342
gen 23343
gen 23344
gen 23345
mp 650 23325 23346
intro 23347
s 14950
* 23349 0
* 22058 20
s 23351
= 23350 23352
imp 23353 95
all 23354
imp 23355 95
imp 1976 23356
all 23357
imp 23358 95
all 23359
imp 225 461
imp 338 23361
all 23362
* 9 605
s 23364
* 23365 0
* 20730 20
s 23367
= 23366 23368
imp 23369 95
all 23370
imp 23371 95
imp 516 23372
all 23373
imp 23374 95
all 23375
imp 23376 95
imp 23363 23377
imp 453 23378
spec 535 20 3270
spec 23379 8 23380
mp 586 23381 3270
mp 593 23382 3270
+ 22063 133
= 8 23384
imp 23385 95
all 23386
imp 23387 95
imp 23388 95
imp 22630 23389
imp 23390 95
imp 792 21735
imp 776 23392
all 23393
all 23394
imp 23395 95
imp 23391 23396
imp 23397 95
imp 23398 95
all 23399
imp 23400 95
s 22769
* 520 288
+ 23403 20
* 23402 23404
+ 288 23405
= 23406 555
imp 23407 95
all 23408
imp 23409 95
imp 23410 95
imp 553 23411
imp 23412 95
* 22084 133
s 23414
* 6267 612
+ 23416 148
* 23415 23417
+ 612 23418
= 23419 614
imp 23420 95
all 23421
imp 23422 95
imp 23423 95
imp 611 23424
imp 23425 95
imp 621 23426
imp 604 23427
all 23428
all 23429
imp 23430 95
imp 23413 23431
imp 23432 95
s 411
* 273 148
+ 23435 8
* 23434 23436
+ 148 23437
spec 23399 23438 3270
= 28 520
imp 23440 95
all 23441
imp 23442 95
imp 142 19972
spec 196 8 3270
spec 23444 273 23445
= 149 520
imp 23447 95
all 23448
imp 23449 95
imp 13969 142
imp 14864 23451
imp 129 728
imp 1468 23453
all 23454
spec 146 8 3270
spec 23455 133 23456
spec 23452 273 23457
mp 3863 23458 3270
+ 20633 0
= 23460 520
imp 23461 95
all 23462
imp 23463 95
= 149 20633
imp 23465 95
all 23466
imp 23467 95
= 1483 6280
imp 23469 95
all 23470
imp 23471 95
+ 6280 0
= 23473 8
imp 23474 95
all 23475
imp 23476 95
imp 23477 13969
imp 23472 23478
imp 129 14872
imp 16027 23480
all 23481
spec 146 133 3270
spec 23482 19079 23483
spec 23479 273 23484
= 133 19079
spec 13991 19079 13992
= 0 20633
spec 62 133 3270
refl 19079
law 23490
subst 23488 19079 133 23489 23491
mp 23486 23487 23492
mp 23468 23485 23493
= 149 148
imp 23495 95
all 23496
imp 23497 95
= 23473 661
imp 23499 95
all 23500
imp 23501 95
imp 13969 23502
imp 14822 23503
= 325 656
imp 23505 95
all 23506
imp 23507 95
+ 7718 0
= 23509 978
imp 23510 95
all 23511
imp 23512 95
imp 129 23513
imp 23508 23514
all 23515
= 23509 169
imp 23517 95
all 23518
imp 23519 95
imp 129 23520
imp 586 23521
all 23522
all 23523
spec 178 57 3270
spec 23524 189 23525
spec 23516 133 23526
spec 23504 133 23527
spec 329 20 3270
mp 14818 23528 23529
spec 113 133 3270
mp 23498 23530 23531
mp 23464 23494 23532
mp 23450 23459 23533
mp 23443 23446 23534
mp 553 3270 23535
* 0 23436
+ 23537 148
* 23538 274
+ 23539 8
= 23438 23540
spec 23408 23538 3270
s 563
* 23543 23404
+ 288 23544
* 0 23404
+ 23546 288
* 23547 521
+ 23548 20
= 23545 23549
s 22631
* 6260 605
+ 23552 8
* 23551 23553
+ 605 23554
* 0 23553
+ 23556 605
* 23557 22058
+ 23558 8
= 23555 23559
all 23560
s 22654
* 6267 20
+ 23563 8
* 23562 23564
+ 20 23565
* 0 23564
+ 23567 20
* 23568 22084
+ 23569 8
= 23566 23570
all 23571
all 23572
spec 548 273 3270
spec 23573 148 23574
spec 23561 8 23575
spec 23550 0 23576
mp 23541 23542 23577
intro 23578
mp 23410 23536 23579
intro 23580
mp 23413 3270 23581
= 22709 23418
imp 23583 95
all 23584
imp 23585 95
* 21283 0
= 23587 8
imp 23588 95
all 23589
imp 23590 95
+ 783 8
= 23592 21320
imp 23593 95
all 23594
imp 23595 95
imp 23596 95
imp 21319 23597
imp 23598 95
imp 23591 23599
imp 21327 23600
+ 23552 133
* 23352 23602
= 190 21329
imp 23604 95
all 23605
imp 23606 95
+ 21334 20
= 816 23608
imp 23609 95
all 23610
imp 23611 95
imp 23612 95
imp 23607 23613
imp 23614 95
* 21329 0
= 23616 8
imp 23617 95
all 23618
imp 23619 95
+ 816 8
= 23621 23608
imp 23622 95
all 23623
imp 23624 95
imp 23625 95
imp 23607 23626
imp 23627 95
imp 23620 23628
imp 23615 23629
all 23630
= 190 21840
imp 23632 95
all 23633
imp 23634 95
+ 21845 20
= 1389 23636
imp 23637 95
all 23638
imp 23639 95
imp 23640 95
imp 23635 23641
imp 23642 95
* 21840 0
= 23644 8
imp 23645 95
all 23646
imp 23647 95
+ 1389 8
= 23649 23636
imp 23650 95
all 23651
imp 23652 95
imp 23653 95
imp 23635 23654
imp 23655 95
imp 23648 23656
imp 23643 23657
all 23658
all 23659
= 1604 555
imp 23661 95
all 23662
imp 23663 95
imp 23664 95
imp 553 23665
imp 23666 95
+ 1604 8
= 23668 555
imp 23669 95
all 23670
imp 23671 95
imp 23672 95
imp 553 23673
imp 23674 95
imp 567 23675
imp 23667 23676
all 23677
all 23678
all 23679
spec 581 605 3270
spec 23680 288 23681
spec 23660 8 23682
spec 23631 0 23683
spec 23601 23603 23684
mp 621 23685 3270
= 22709 23415
imp 23687 95
all 23688
imp 23689 95
* 882 612
s 23691
* 23692 148
s 23693
= 23587 23694
imp 23695 95
all 23696
imp 23697 95
* 23694 8
= 23587 23699
imp 23700 95
all 23701
imp 23702 95
imp 23698 23703
= 23616 20
imp 23705 95
all 23706
imp 23707 95
= 23616 75
imp 23709 95
all 23710
imp 23711 95
imp 23708 23712
all 23713
spec 358 23349 3270
spec 23714 23352 23715
spec 23704 23602 23716
* 9 612
s 23718
* 23719 0
= 23720 23694
imp 23721 95
all 23722
imp 23723 95
imp 3741 23724
spec 23725 8 3270
mp 604 23726 3270
mp 23690 23717 23727
mp 23586 23686 23728
intro 23729
intro 23730
gen 23731
gen 23732
mp 23430 23582 23733
intro 23734
mp 23433 23439 23735
intro 23736
mp 23401 3270 23737
intro 23738
gen 23739
mp 23360 23383 23740
intro 23741
dne 23742
intro 23743
intro 23744
intro 23745
gen 23746
gen 23747
gen 23748
gen 23749
mp 645 23348 23750
intro 23751
mp 553 3270 3270
intro 23753
intro 23754
mp 561 3270 23755
intro 23756
dne 23757
mp 553 3270 23758
mp 559 3270 3270
intro 23760
intro 23761
mp 561 3270 23762
intro 23763
dne 23764
= 9642 23384
imp 23766 95
all 23767
imp 23768 95
= 22631 20
imp 23770 95
all 23771
+ 612 133
+ 22089 148
= 23773 23774
imp 23775 95
all 23776
imp 23777 95
* 11 22058
+ 23779 133
= 9642 23780
spec 23776 11 3270
* 21 22084
+ 23783 148
= 7140 23784
* 8 22058
+ 23786 133
refl 605
law 23788
subst 2422 605 23787 3270 23789
* 20 22084
+ 23791 148
+ 23792 0
= 23793 23784
* 22084 8
= 0 23795
refl 22631
law 23797
subst 23796 22631 20 3270 23798
subst 1754 20 22631 23799 8412
+ 23792 23795
= 23801 0
* 0 6265
* 8 6265
+ 289 133
+ 23804 23805
+ 8 23806
+ 15059 23807
+ 23803 23808
+ 0 23809
= 0 23784
= 23784 0
+ 23804 289
+ 8 23813
+ 15059 23814
+ 23803 23815
+ 0 23816
+ 23817 133
* 8 6283
* 20 6283
+ 23820 13015
+ 20 23821
+ 1160 23822
+ 23819 23823
+ 8 23824
+ 23825 148
= 23826 0
+ 23816 133
+ 0 23828
+ 23824 148
+ 8 23830
= 23831 11
= 23830 0
+ 23815 133
+ 23803 23834
+ 23823 148
+ 23819 23836
+ 23819 0
= 23837 23838
= 23836 0
+ 23814 133
+ 15059 23841
+ 23822 148
+ 1160 23843
+ 1160 0
= 23844 23845
= 23843 0
+ 23813 133
+ 8 23848
+ 23821 148
+ 20 23850
= 23851 28
+ 23821 0
+ 13015 0
+ 23820 23854
= 23853 23855
* 133 6462
+ 23857 8
+ 23858 0
+ 23857 11
= 23859 23860
all 23861
spec 26 23804 3270
spec 23862 289 23863
spec 23856 133 23864
refl 23849
law 23866
subst 23852 23848 23806 23865 23867
+ 23822 0
+ 20 23853
= 23869 23870
+ 133 11
= 180 23872
all 23873
spec 26 8 3270
spec 23874 23813 23875
spec 23871 133 23876
subst 23847 23849 23807 23868 23877
refl 23842
law 23879
subst 23846 23841 23807 23878 23880
+ 23823 0
+ 1160 23869
= 23882 23883
+ 13152 8
+ 23885 0
+ 13152 11
= 23886 23887
all 23888
spec 26 15059 3270
spec 23889 23814 23890
spec 23884 133 23891
subst 23840 23842 23808 23881 23892
refl 23835
law 23894
subst 23839 23834 23808 23893 23895
+ 23824 0
+ 23819 23882
= 23897 23898
* 20 6462
+ 23900 8
+ 23901 0
+ 23900 11
= 23902 23903
all 23904
spec 26 23803 3270
spec 23905 23815 23906
spec 23899 133 23907
subst 23833 23835 23809 23896 23908
refl 23829
law 23910
subst 23832 23828 23809 23909 23911
+ 23825 0
+ 8 23897
= 23913 23914
spec 26 0 3270
spec 25 23816 23916
spec 23915 133 23917
subst 23827 23829 23810 23912 23918
= 23784 13023
= 23783 0
+ 57 6266
* 16 23922
+ 6283 605
+ 57 23924
* 8417 23925
= 23926 0
+ 23803 15059
+ 0 23928
+ 23929 23814
+ 23819 1160
+ 8 23931
+ 23932 23822
= 23933 0
+ 23928 23814
+ 0 23935
+ 23931 23822
+ 8 23937
= 23938 11
+ 23931 0
+ 23819 23845
= 23940 23941
spec 23905 15059 23906
spec 23942 23814 23943
refl 23936
law 23945
subst 23939 23935 23816 23944 23946
+ 23932 0
+ 8 23940
= 23948 23949
spec 25 23928 23916
spec 23950 23814 23951
subst 23934 23936 23817 23947 23952
* 0 23922
* 8 23922
+ 23954 23955
* 8 23925
* 20 23925
+ 23957 23958
= 23959 0
+ 23929 23955
+ 23932 23958
= 23962 23948
= 23958 0
* 8 57
* 8 6266
+ 23965 23966
* 20 23924
+ 11061 23968
= 23969 0
+ 8 23966
+ 20 23968
= 23972 28
+ 6283 0
* 20 23974
+ 23820 76
= 23975 23976
* 133 11
+ 169 347
= 23978 23979
all 23980
spec 80 8 3270
spec 23981 6265 23982
spec 23977 288 23983
refl 23971
law 23985
subst 23973 23966 23813 23984 23986
+ 0 23968
= 23969 23988
refl 23967
law 23990
subst 23989 23965 8 17831 23991
subst 23970 23971 23814 23987 23992
* 20 325
+ 11061 76
= 23994 23995
spec 23981 57 23982
spec 23996 6266 23997
subst 23964 23967 23814 23993 23998
refl 23961
law 24000
subst 23963 23955 23814 23999 24001
+ 0 23958
= 23959 24003
= 23957 0
* 0 6266
+ 58 24006
* 8 23924
+ 23965 24008
= 24009 0
+ 0 24006
+ 8 24008
= 24012 11
* 8 23974
+ 23819 65
= 24014 24015
spec 80 0 3270
spec 79 6265 24017
spec 24016 288 24018
refl 24011
law 24020
subst 24013 24006 23928 24019 24021
+ 0 24008
= 24009 24023
refl 24007
law 24025
subst 24024 58 0 15378 24026
subst 24010 24011 23929 24022 24027
* 8 325
+ 23965 65
= 24029 24030
spec 79 57 24017
spec 24031 6266 24032
subst 24005 24007 23929 24028 24033
refl 23956
law 24035
subst 24004 23954 23929 24034 24036
subst 23960 23961 23930 24002 24037
* 8417 0
+ 65 76
= 24039 24040
spec 86 0 3270
spec 85 8 24042
spec 24041 23922 24043
subst 23927 23956 23930 24038 24044
subst 23927 23930 23817 23953 24045
* 16 22058
* 8417 22084
= 24048 24039
= 22084 0
+ 6266 57
+ 23924 57
= 24052 0
+ 6265 6272
+ 6283 325
+ 57 23974
= 24055 24056
+ 6462 11
+ 6462 0
+ 8 24059
= 24058 24060
all 24061
spec 37 6265 3270
spec 24062 57 24063
spec 24057 288 24064
+ 6265 6310
+ 605 57
+ 6283 24067
= 24068 23974
spec 6277 57 6278
refl 24066
law 24071
subst 24069 6310 6272 24070 24072
+ 23924 0
+ 6283 1596
= 24074 24075
+ 6462 8
+ 24077 0
= 24078 24058
all 24079
spec 26 6265 3270
spec 24080 288 24081
spec 24076 57 24082
subst 24053 24066 24054 24073 24083
subst 24053 24054 23922 24065 24084
s 6266
= 0 24052
+ 6266 1
s 24088
+ 23924 1
s 24090
= 24091 214
add0 6266
law 24093
refl 24089
law 24095
subst 24092 24088 6266 24094 24096
addS 6266 1
law 24098
subst 24053 24089 24086 24097 24099
refl 24051
law 24101
subst 24087 24051 24086 24100 24102
= 22084 214
refl 22058
law 24105
subst 24104 6260 6266 6333 24106
subst 24050 24086 24051 24103 24107
subst 24050 24051 23922 24085 24108
refl 24047
law 24110
subst 24049 22058 23922 24109 24111
= 23783 22089
refl 23779
law 24114
subst 24113 11 16 8481 24115
subst 23921 24047 23923 24112 24116
subst 23921 23923 23817 24046 24117
refl 23780
law 24119
subst 23920 23779 23817 24118 24120
subst 23812 23818 23810 23919 24121
subst 23811 23780 23810 24122 24120
+ 23807 23929
+ 13015 148
+ 23820 24125
+ 20 24126
+ 24127 23932
= 24128 0
+ 15059 23806
+ 23803 24130
+ 0 24131
+ 8 24132
+ 1160 24126
+ 23819 24134
+ 8 24135
+ 20 24136
= 24137 0
+ 8 24131
+ 0 24139
+ 20 24135
+ 8 24141
= 24142 11
= 24141 0
+ 8 24130
+ 23803 24145
+ 20 24134
+ 23819 24147
= 24148 23838
+ 20 23845
+ 1160 28
= 24150 24151
+ 8 134
= 23872 24153
all 24154
spec 37 8 3270
spec 24155 15059 24156
spec 24152 23806 24157
refl 24146
law 24159
subst 24149 24145 23808 24158 24160
+ 20 23838
+ 23819 28
= 24162 24163
spec 24155 23803 24156
spec 24164 24130 24165
subst 24144 24146 23809 24161 24166
refl 24140
law 24168
subst 24143 24139 23809 24167 24169
spec 24155 0 24156
spec 35 24131 24171
subst 24138 24140 23810 24170 24172
+ 23806 23929
+ 8 24174
+ 24126 23932
+ 20 24176
= 24177 28
= 24176 0
+ 15059 23805
+ 23803 24180
+ 0 24181
+ 23804 24182
+ 1160 24125
+ 23819 24184
+ 8 24185
+ 23820 24186
= 24187 0
+ 23804 24181
+ 0 24189
+ 23820 24185
+ 8 24191
= 24192 11
= 24191 0
+ 23804 24180
+ 23803 24195
+ 23820 24184
+ 23819 24197
= 24198 23838
+ 23820 23845
+ 23820 0
+ 1160 24201
= 24200 24202
+ 23857 0
+ 8 24204
= 23860 24205
all 24206
spec 37 23804 3270
spec 24207 15059 24208
spec 24203 23805 24209
refl 24196
law 24211
subst 24199 24195 24130 24210 24212
+ 23820 23838
+ 23819 24201
= 24214 24215
spec 24207 23803 24208
spec 24216 24180 24217
subst 24194 24196 24131 24213 24218
refl 24190
law 24220
subst 24193 24189 24131 24219 24221
+ 23820 11
+ 8 24201
= 24223 24224
spec 24207 0 24208
spec 24225 24181 24226
subst 24188 24190 24132 24222 24227
+ 23805 23929
+ 23804 24229
+ 24125 23932
+ 23820 24231
= 24232 24201
= 24231 0
+ 15059 133
+ 23803 24235
+ 0 24236
+ 289 24237
+ 1160 148
+ 23819 24239
+ 8 24240
+ 13015 24241
= 24242 0
+ 289 24236
+ 0 24244
+ 13015 24240
+ 8 24246
= 24247 11
= 24246 0
+ 289 24235
+ 23803 24250
+ 13015 24239
+ 23819 24252
= 24253 23838
+ 13015 23845
+ 1160 23854
= 24255 24256
+ 13082 11
+ 13082 0
+ 8 24259
= 24258 24260
all 24261
spec 37 289 3270
spec 24262 15059 24263
spec 24257 133 24264
refl 24251
law 24266
subst 24254 24250 24180 24265 24267
+ 13015 23838
+ 23819 23854
= 24269 24270
spec 24262 23803 24263
spec 24271 24235 24272
subst 24249 24251 24181 24268 24273
refl 24245
law 24275
subst 24248 24244 24181 24274 24276
+ 13015 11
+ 8 23854
= 24278 24279
spec 24262 0 24263
spec 24280 24236 24281
subst 24243 24245 24182 24277 24282
+ 133 23929
+ 289 24284
+ 148 23932
+ 13015 24286
= 24287 23854
= 24286 0
+ 133 23928
+ 0 24290
+ 148 23931
+ 8 24292
= 24293 11
= 24292 0
+ 133 15059
+ 23803 24296
+ 148 1160
+ 23819 24298
= 24299 23838
spec 13024 15059 13025
refl 24297
law 24302
subst 24300 24296 24235 24301 24303
+ 148 23838
+ 23819 149
= 24305 24306
+ 288 11
+ 8 1483
= 24308 24309
all 24310
spec 37 133 3270
spec 24311 23803 24312
spec 24307 15059 24313
subst 24295 24297 24236 24304 24314
refl 24291
law 24316
subst 24294 24290 24236 24315 24317
spec 24311 0 24312
spec 18091 23928 24319
subst 24289 24291 24237 24318 24320
refl 24285
law 24322
subst 24288 24284 24237 24321 24323
+ 24125 0
+ 13015 149
= 24325 24326
+ 13082 8
+ 24328 0
= 24329 24258
all 24330
spec 26 289 3270
spec 24331 133 24332
spec 24327 23929 24333
subst 24234 24285 24238 24324 24334
subst 24234 24238 24182 24283 24335
refl 24230
law 24337
subst 24233 24229 24182 24336 24338
+ 24126 0
+ 23820 24325
= 24340 24341
spec 23862 23805 23863
spec 24342 23929 24343
subst 24179 24230 24183 24339 24344
subst 24179 24183 24132 24228 24345
refl 24175
law 24347
subst 24178 24174 24132 24346 24348
+ 24127 0
+ 20 24340
= 24350 24351
spec 23874 23806 23875
spec 24352 23929 24353
subst 24129 24175 24133 24349 24354
subst 24129 24133 23810 24173 24355
+ 23807 22631
+ 24127 23795
= 24358 24350
= 23795 0
* 23922 0
* 23925 8
= 24362 0
* 6266 0
+ 61 24364
* 23924 8
+ 254 24366
= 24367 0
+ 0 24364
+ 8 24366
= 24370 11
= 24366 0
+ 17360 1422
* 6283 8
+ 24374 11367
= 24375 0
+ 23803 1422
+ 23819 11367
= 24378 23838
= 1647 6154
spec 72 288 3270
spec 24380 0 24381
refl 24377
law 24383
subst 24379 1422 15059 24382 24384
= 24375 14140
= 24374 0
* 148 15059
* 288 1160
= 24389 0
* 10561 288
* 289 0
* 8 1422
= 24392 24393
spec 91 148 10529
spec 24394 288 24395
* 1017 288
* 2142 605
= 24398 6154
spec 17330 0 17331
refl 24397
law 24401
subst 24399 1017 10561 24400 24402
= 0 24398
spec 19200 0 19201
spec 10588 288 24405
subst 24404 24397 24388 24406 24402
subst 24390 24397 24391 24403 24407
subst 24390 24391 23803 24396 24408
* 288 11367
= 24410 1422
refl 17361
law 24412
subst 24411 1422 15059 24382 24413
* 6283 0
* 288 1647
= 24415 24416
spec 19200 288 19201
spec 24417 0 24418
subst 24387 17361 24388 24414 24419
subst 24387 24388 23803 24409 24420
refl 24373
law 24422
subst 24386 17360 23803 24421 24423
subst 24376 24377 23928 24385 24424
* 23924 0
+ 24415 1647
= 24426 24427
* 24077 0
* 6462 0
+ 24430 65
= 24429 24431
all 24432
spec 86 6265 3270
spec 24433 288 24434
spec 24428 0 24435
subst 24372 24373 23928 24425 24436
refl 24369
law 24438
subst 24371 24364 23928 24437 24439
+ 0 24366
= 24367 24441
refl 24365
law 24443
subst 24442 61 0 19437 24444
subst 24368 24369 23929 24440 24445
* 23925 0
+ 61 24426
= 24447 24448
spec 6298 6266 6299
spec 24449 0 24450
subst 24363 24365 23929 24446 24451
= 23795 70
subst 24453 22058 23922 24109 23798
subst 24360 24361 23929 24452 24454
refl 24357
law 24456
subst 24359 22631 23929 24455 24457
+ 0 23795
= 23801 24459
= 23792 0
= 23792 13023
= 23791 0
= 23791 76
refl 23786
law 24465
subst 24464 22058 23922 24109 24466
subst 24463 23955 23814 23999 24467
refl 23787
law 24469
subst 24462 23786 23814 24468 24470
subst 24461 23841 23807 23878 24471
+ 23787 22631
refl 24473
law 24474
subst 24460 23787 23807 24472 24475
subst 23802 24357 24124 24458 24476
subst 23802 24124 23810 24356 24477
subst 23802 23810 23780 24123 24478
subst 23794 22631 20 23800 24479
subst 23785 23787 605 23790 24480
mp 23781 23782 24481
intro 24482
mp 23778 3270 24483
intro 24484
gen 24485
mp 23772 3270 24486
intro 24487
dne 24488
mp 23769 3270 24489
intro 24490
gen 24491
mp 558 23765 24492
intro 24493
dne 24494
mp 572 23759 24495
intro 24496
intro 24497
intro 24498
gen 24499
gen 24500
gen 24501
gen 24502
gen 24503
mp 582 23752 24504
intro 24505
* 759 1946
+ 133 24507
= 24508 0
* 133 133
* 20 24510
* 0 24511
+ 20 2343
+ 8 24513
+ 24512 24514
+ 10518 24515
+ 10509 24516
+ 70 24517
* 8 1946
+ 24519 133
* 24520 654
+ 24521 20
= 0 24522
= 24522 0
+ 24512 24513
+ 10518 24525
+ 10509 24526
+ 70 24527
+ 24528 8
* 8 2338
* 148 148
* 133 24531
* 8 24532
+ 133 10520
+ 24533 24534
+ 10521 24535
+ 24530 24536
+ 10525 24537
+ 24538 20
= 24539 0
+ 24527 8
+ 70 24541
+ 24537 20
+ 10525 24543
+ 10525 0
= 24544 24545
= 24543 0
+ 24526 8
+ 10509 24548
+ 24536 20
+ 24530 24550
+ 24530 0
= 24551 24552
= 24550 0
+ 24525 8
+ 10518 24555
+ 24535 20
+ 10521 24557
+ 10521 0
= 24558 24559
= 24557 0
+ 24513 8
+ 24512 24562
+ 24534 20
+ 24533 24564
+ 24533 0
= 24565 24566
= 24564 0
+ 8 2343
+ 20 24569
+ 133 28
+ 20 134
= 24571 24572
spec 18092 8 18093
spec 24573 2343 24574
+ 2343 8
+ 20 24576
+ 10520 20
+ 133 24578
= 24579 134
+ 10520 0
+ 0 10520
= 24581 24582
spec 18 2343 3270
spec 24583 8 24584
refl 24577
law 24586
subst 24580 24576 24569 24585 24587
+ 24534 0
+ 133 24581
= 24589 24590
spec 18106 2343 18107
spec 24591 8 24592
subst 24568 24577 24570 24588 24593
subst 24568 24570 24514 24575 24594
refl 24563
law 24596
subst 24567 24562 24514 24595 24597
+ 24535 0
+ 24533 24589
= 24599 24600
* 288 288
* 148 24602
* 20 24603
+ 24604 8
+ 24605 0
+ 24604 11
= 24606 24607
all 24608
spec 26 24512 3270
spec 24609 24513 24610
spec 24601 8 24611
subst 24561 24563 24515 24598 24612
refl 24556
law 24614
subst 24560 24555 24515 24613 24615
+ 24536 0
+ 10521 24599
= 24617 24618
* 20 6265
+ 24620 8
+ 24621 0
+ 24620 11
= 24622 24623
all 24624
spec 26 10518 3270
spec 24625 24525 24626
spec 24619 8 24627
subst 24554 24556 24516 24616 24628
refl 24549
law 24630
subst 24553 24548 24516 24629 24631
+ 24537 0
+ 24530 24617
= 24633 24634
* 20 890
+ 24636 8
+ 24637 0
+ 24636 11
= 24638 24639
all 24640
spec 26 10509 3270
spec 24641 24526 24642
spec 24635 8 24643
subst 24547 24549 24517 24632 24644
refl 24542
law 24646
subst 24546 24541 24517 24645 24647
+ 24538 0
+ 10525 24633
= 24649 24650
+ 24576 0
+ 2343 11
= 24652 24653
all 24654
spec 26 70 3270
spec 24655 24527 24656
spec 24651 8 24657
subst 24540 24542 24518 24648 24658
= 24522 45
= 24521 0
+ 10518 20
+ 70 24662
* 24663 18059
+ 10521 133
+ 10525 24665
* 24666 6270
= 24667 0
+ 70 10509
+ 24669 24526
+ 10525 24530
+ 24671 0
+ 10525 24552
= 24672 24673
spec 24655 10509 24656
spec 24674 24526 24675
* 70 18059
* 24662 18059
+ 24677 24678
* 10525 6270
* 24665 6270
+ 24680 24681
= 24682 0
+ 24669 24678
+ 24671 24681
= 24685 24672
= 24681 0
+ 10518 24512
+ 24688 24513
+ 10521 24533
+ 24690 0
+ 10521 24566
= 24691 24692
spec 24625 24512 24626
spec 24693 24513 24694
* 10518 18059
* 20 18059
+ 24696 24697
* 10521 6270
* 133 6270
+ 24699 24700
= 24701 0
+ 24688 24697
+ 24690 24700
= 24704 24691
= 24700 0
+ 11061 2343
* 133 57
+ 24708 10520
= 24709 24582
refl 24707
law 24711
subst 24710 11061 20 11062 24712
* 133 325
+ 24708 347
= 24714 24715
* 148 11
+ 1955 1017
= 24717 24718
all 24719
spec 80 20 3270
spec 24720 57 24721
spec 24716 133 24722
subst 24706 24707 24513 24713 24723
refl 24703
law 24725
subst 24705 24697 24513 24724 24726
+ 0 24700
= 24701 24728
= 24699 0
* 10518 57
* 10518 133
+ 24731 24732
* 10521 57
* 10521 148
+ 24734 24735
= 24736 0
+ 10518 24732
+ 10521 24735
= 24739 24559
= 24735 0
* 2343 133
* 0 24742
* 10520 148
* 8 24744
= 24745 65
spec 11539 133 11540
refl 24743
law 24748
subst 24746 24742 24511 24747 24749
* 10521 0
* 8 11537
= 24751 24752
spec 91 2343 10529
spec 24753 133 24754
subst 24741 24743 24512 24750 24755
refl 24738
law 24757
subst 24740 24732 24512 24756 24758
+ 0 24735
= 24736 24760
spec 59 10518 3270
refl 24733
law 24763
subst 24761 24731 10518 24762 24764
subst 24737 24738 24688 24759 24765
* 10521 325
+ 24734 24751
= 24767 24768
* 24620 11
* 24620 8
* 24620 0
+ 24771 24772
= 24770 24773
all 24774
spec 80 10518 3270
spec 24775 57 24776
spec 24769 133 24777
subst 24730 24733 24688 24766 24778
refl 24698
law 24780
subst 24729 24696 24688 24779 24781
subst 24702 24703 24689 24727 24782
* 24665 0
+ 24751 347
= 24784 24785
* 24621 0
+ 24772 65
= 24787 24788
all 24789
spec 86 10518 3270
spec 24790 20 24791
spec 24786 18059 24792
subst 24687 24698 24689 24783 24793
subst 24687 24689 24526 24695 24794
refl 24684
law 24796
subst 24686 24678 24526 24795 24797
+ 0 24681
= 24682 24799
= 24680 0
* 70 57
* 70 133
+ 24802 24803
* 10525 57
* 10525 148
+ 24805 24806
= 24807 0
+ 70 24803
+ 10525 24806
= 24810 24545
spec 10528 133 10530
refl 24809
law 24813
subst 24811 24803 10509 24812 24814
+ 0 24806
= 24807 24816
spec 59 70 3270
refl 24804
law 24819
subst 24817 24802 70 24818 24820
subst 24808 24809 24669 24815 24821
* 10525 325
+ 24805 10526
= 24823 24824
* 2343 11
* 2343 8
+ 24827 11505
= 24826 24828
all 24829
spec 80 70 3270
spec 24830 57 24831
spec 24825 133 24832
subst 24801 24804 24669 24822 24833
refl 24679
law 24835
subst 24800 24677 24669 24834 24836
subst 24683 24684 24670 24798 24837
* 24666 0
+ 10526 24784
= 24839 24840
* 24576 0
+ 11505 65
= 24842 24843
all 24844
spec 86 70 3270
spec 24845 24662 24846
spec 24841 18059 24847
subst 24668 24679 24670 24838 24848
subst 24668 24670 24528 24676 24849
* 24663 392
* 24666 654
= 24852 24839
refl 24851
law 24854
subst 24853 392 18059 20246 24855
* 0 654
= 24521 24857
= 24520 0
+ 70 10518
+ 24860 20
+ 10525 10521
+ 24862 0
+ 10525 24559
= 24863 24864
spec 24655 10518 24656
spec 24865 20 24866
= 24520 7140
= 24519 0
* 0 24569
* 8 28
+ 10525 65
= 24871 24872
spec 79 8 24017
spec 24873 2343 24874
= 24519 65
= 1946 0
= 1946 45
refl 538
law 24879
subst 24878 442 2343 10564 24880
subst 24877 24576 24569 24585 24881
refl 541
law 24883
subst 24876 538 24569 24882 24884
subst 24869 24870 24860 24875 24885
refl 542
law 24887
subst 24868 541 24860 24886 24888
subst 24859 24861 24663 24867 24889
refl 543
law 24891
subst 24858 542 24663 24890 24892
subst 24661 24851 24664 24856 24893
subst 24661 24664 24528 24850 24894
refl 544
law 24896
subst 24660 543 24528 24895 24897
subst 24524 24529 24518 24659 24898
subst 24523 544 24518 24899 24897
+ 24512 24569
+ 10518 24901
+ 10509 24902
+ 70 24903
+ 20 24904
+ 20 10520
+ 24533 24906
+ 10521 24907
+ 24530 24908
+ 10525 24909
+ 133 24910
= 24911 0
+ 20 24903
+ 70 24913
+ 133 24909
+ 10525 24915
= 24916 24545
= 24915 0
+ 20 24902
+ 10509 24919
+ 133 24908
+ 24530 24921
= 24922 24552
= 24921 0
+ 20 24901
+ 10518 24925
+ 133 24907
+ 10521 24927
= 24928 24559
= 24927 0
+ 24512 24570
+ 133 24906
+ 24533 24932
= 24933 24566
refl 24931
law 24935
subst 24934 24570 24514 24575 24936
+ 133 24566
+ 24533 134
= 24938 24939
spec 18092 24512 18093
spec 24940 24569 24941
subst 24930 24931 24515 24937 24942
refl 24926
law 24944
subst 24929 24925 24515 24943 24945
+ 133 24559
+ 10521 134
= 24947 24948
spec 18092 10518 18093
spec 24949 24901 24950
subst 24924 24926 24516 24946 24951
refl 24920
law 24953
subst 24923 24919 24516 24952 24954
+ 133 24552
+ 24530 134
= 24956 24957
spec 18092 10509 18093
spec 24958 24902 24959
subst 24918 24920 24517 24955 24960
refl 24914
law 24962
subst 24917 24913 24517 24961 24963
+ 133 24545
+ 10525 134
= 24965 24966
spec 18092 70 18093
spec 24967 24903 24968
subst 24912 24914 24518 24964 24969
= 24508 134
= 24507 0
+ 0 1230
+ 57 24973
* 24974 24569
+ 8 10569
+ 57 24976
* 24977 24906
= 24978 0
+ 10509 24688
+ 70 24980
+ 24569 24981
+ 24530 24690
+ 10525 24983
+ 24906 24984
= 24985 0
+ 24512 2343
+ 10518 24987
+ 10509 24988
+ 70 24989
+ 8 24990
+ 24533 10520
+ 10521 24992
+ 24530 24993
+ 10525 24994
+ 20 24995
= 24996 0
+ 8 24989
+ 70 24998
+ 20 24994
+ 10525 25000
= 25001 24545
= 25000 0
+ 8 24988
+ 10509 25004
+ 20 24993
+ 24530 25006
= 25007 24552
= 25006 0
+ 8 24987
+ 10518 25010
+ 20 24992
+ 10521 25012
= 25013 24559
+ 20 24566
+ 24533 28
= 25015 25016
spec 24155 24512 24156
spec 25017 2343 25018
refl 25011
law 25020
subst 25014 25010 24901 25019 25021
+ 20 24559
+ 10521 28
= 25023 25024
spec 24155 10518 24156
spec 25025 24987 25026
subst 25009 25011 24902 25022 25027
refl 25005
law 25029
subst 25008 25004 24902 25028 25030
+ 20 24552
+ 24530 28
= 25032 25033
spec 24155 10509 24156
spec 25034 24988 25035
subst 25003 25005 24903 25031 25036
refl 24999
law 25038
subst 25002 24998 24903 25037 25039
+ 20 24545
+ 10525 28
= 25041 25042
spec 24155 70 24156
spec 25043 24989 25044
subst 24997 24999 24904 25040 25045
+ 2343 24981
+ 8 25047
+ 10520 24984
+ 20 25049
= 25050 28
= 25049 0
+ 2343 24980
+ 70 25053
+ 10520 24983
+ 10525 25055
= 25056 24545
= 25055 0
+ 2343 24688
+ 10509 25059
+ 10520 24690
+ 24530 25061
= 25062 24552
= 25061 0
+ 2343 24512
+ 10518 25065
+ 10520 24533
+ 10521 25067
= 25068 24559
spec 24583 24512 24584
refl 25066
law 25071
subst 25069 25065 24987 25070 25072
+ 10520 24559
+ 10521 24581
= 25074 25075
+ 6265 11
+ 6265 0
+ 8 25078
= 25077 25079
all 25080
spec 37 2343 3270
spec 25081 10518 25082
spec 25076 24512 25083
subst 25064 25066 24988 25073 25084
refl 25060
law 25086
subst 25063 25059 24988 25085 25087
+ 10520 24552
+ 24530 24581
= 25089 25090
spec 25081 10509 25082
spec 25091 24688 25092
subst 25058 25060 24989 25088 25093
refl 25054
law 25095
subst 25057 25053 24989 25094 25096
+ 10520 24545
+ 10525 24581
= 25098 25099
spec 25081 70 25082
spec 25100 24980 25101
subst 25052 25054 24990 25097 25102
refl 25048
law 25104
subst 25051 25047 24990 25103 25105
+ 24906 0
+ 20 24581
= 25107 25108
spec 23874 2343 23875
spec 25109 24981 25110
subst 24986 25048 24991 25106 25111
subst 24986 24991 24904 25046 25112
* 57 24569
* 24973 24569
+ 25114 25115
* 57 24906
* 24976 24906
+ 25117 25118
= 25119 0
+ 24569 25115
+ 24906 25118
= 25122 25107
= 25118 0
+ 10509 24512
+ 24860 25125
+ 24530 24533
+ 24862 25127
= 25128 0
+ 10518 25125
+ 70 25130
+ 10521 25127
+ 10525 25132
= 25133 24545
+ 10521 24552
+ 24530 24559
= 25135 25136
+ 24620 0
+ 8 25138
= 24623 25139
all 25140
spec 37 10518 3270
spec 25141 10509 25142
spec 25137 24512 25143
refl 25131
law 25145
subst 25134 25130 24980 25144 25146
spec 24865 25125 24866
subst 25129 25131 24981 25147 25148
* 1230 24569
+ 24870 25150
* 8 24906
* 10569 24906
+ 25152 25153
= 25154 0
+ 24860 25150
+ 24862 25153
= 25157 24863
= 25153 0
* 1230 8
* 1230 2343
+ 25160 25161
* 10569 20
* 10569 10520
+ 25163 25164
= 25165 0
+ 10509 25161
+ 24530 25164
= 25168 24552
= 25164 0
* 133 2343
* 0 25171
* 148 10520
* 8 25173
= 25174 65
= 25173 0
* 442 133
* 1945 148
= 25178 10561
refl 25177
law 25180
subst 25179 442 2343 10564 25181
= 0 25178
* 148 347
= 11486 25184
spec 10589 20 10590
spec 25185 133 25186
subst 25183 25177 25171 25187 25181
subst 25176 25177 24742 25182 25188
subst 25176 24742 24511 24747 25189
refl 25172
law 25191
subst 25175 25171 24511 25190 25192
spec 10572 2343 10573
subst 25170 25172 24512 25193 25194
refl 25167
law 25196
subst 25169 25161 24512 25195 25197
+ 0 25164
= 25165 25199
= 25163 0
* 8 167
= 25202 65
refl 9471
law 25204
subst 25203 169 10499 17342 25205
spec 10572 8 10573
subst 25201 9471 10509 25206 25207
refl 25162
law 25209
subst 25200 25160 10509 25208 25210
subst 25166 25167 25125 25198 25211
* 10569 28
+ 25163 10570
= 25213 25214
* 2333 11
* 2333 8
* 2333 0
+ 25217 25218
= 25216 25219
all 25220
spec 80 1230 3270
spec 25221 8 25222
spec 25215 2343 25223
subst 25159 25162 25125 25212 25224
refl 25156
law 25226
subst 25158 25150 25125 25225 25227
+ 0 25153
= 25154 25229
refl 25151
law 25231
subst 25230 24870 24860 24875 25232
subst 25155 25156 25126 25228 25233
* 24976 0
+ 65 10570
= 25235 25236
spec 85 1230 24042
spec 25237 24569 25238
subst 25124 25151 25126 25234 25239
subst 25124 25126 24981 25149 25240
refl 25121
law 25242
subst 25123 25115 24981 25241 25243
+ 0 25118
= 25119 25245
= 25117 0
* 57 2343
+ 254 25248
* 57 10520
+ 7718 25250
= 25251 0
+ 8 25248
+ 20 25250
= 25254 28
spec 62 2343 3270
refl 25253
law 25257
subst 25255 25248 2343 25256 25258
+ 0 25250
= 25251 25260
refl 25249
law 25262
subst 25261 254 8 20220 25263
subst 25252 25253 24569 25259 25264
* 57 28
+ 7718 61
= 25266 25267
* 57 11
+ 254 61
= 25269 25270
all 25271
spec 80 57 3270
spec 25272 8 25273
spec 25268 2343 25274
subst 25247 25249 24569 25265 25275
refl 25116
law 25277
subst 25246 25114 24569 25276 25278
subst 25120 25121 24982 25244 25279
* 24977 0
+ 61 25235
= 25281 25282
spec 6298 24973 6299
spec 25283 24569 25284
subst 24979 25116 24982 25280 25285
subst 24979 24982 24904 25113 25286
* 24974 538
* 24977 1946
= 25289 25281
refl 25288
law 25291
subst 25290 538 24569 24882 25292
* 0 1946
= 24507 25294
= 759 0
+ 24973 57
+ 24976 57
= 25298 0
+ 57 1230
+ 0 25300
+ 8 325
+ 57 11
= 25302 25303
spec 37 0 3270
spec 36 57 25305
spec 25304 1230 25306
+ 1230 57
+ 0 25308
+ 10569 57
+ 8 25310
= 25311 11
+ 10569 0
+ 0 10569
= 25313 25314
spec 18 1230 3270
spec 25315 57 25316
refl 25309
law 25318
subst 25312 25308 25300 25317 25319
+ 24976 0
+ 8 25313
= 25321 25322
spec 25 1230 23916
spec 25323 57 25324
subst 25299 25309 25301 25320 25325
subst 25299 25301 24974 25307 25326
s 24973
= 0 25298
+ 24973 1
s 25330
+ 24976 1
s 25332
= 25333 214
add0 24973
law 25335
refl 25331
law 25337
subst 25334 25330 24973 25336 25338
addS 24973 1
law 25340
subst 25299 25331 25328 25339 25341
refl 25297
law 25343
subst 25329 25297 25328 25342 25344
= 759 214
= 661 0
* 18059 0
* 6270 8
= 25349 0
+ 61 347
+ 254 1955
= 25352 0
+ 0 347
+ 8 1955
= 25355 11
refl 25354
law 25357
subst 25356 347 1230 10578 25358
+ 0 1955
= 25352 25360
refl 25351
law 25362
subst 25361 61 0 19437 25363
subst 25353 25354 24973 25359 25364
spec 20227 0 20228
subst 25350 25351 24973 25365 25366
= 661 70
refl 397
law 25369
subst 25368 392 18059 20246 25370
subst 25347 25348 24973 25367 25371
refl 537
law 25373
subst 25346 397 24973 25372 25374
subst 25296 25328 25297 25345 25375
subst 25296 25297 24974 25327 25376
refl 539
law 25378
subst 25295 537 24974 25377 25379
subst 24972 25288 24975 25293 25380
subst 24972 24975 24904 25287 25381
refl 540
law 25383
subst 24971 539 24904 25382 25384
subst 24509 24905 24518 24970 25385
subst 24509 24518 544 24900 25386
gen 25387
gen 25388
gen 25389
gen 25390
mp 549 24506 25391
intro 25392
imp 516 23356
all 25394
imp 25395 95
all 25396
imp 25397 95
imp 225 25398
all 25399
spec 25399 0 3270
mp 113 25401 19603
intro 25402
imp 396 23356
all 25404
imp 25405 95
all 25406
imp 25407 95
imp 472 25408
imp 25399 25409
all 25410
imp 19361 527
all 25412
imp 25413 95
all 25414
imp 25415 95
imp 118 25416
ind 25399
s 14886
* 25419 0
* 274 1
s 25421
= 25420 25422
imp 25423 95
all 25424
imp 25425 95
imp 19361 25426
all 25427
spec 25414 1 3270
mp 25428 25429 19376
intro 25430
intro 25431
mp 25417 25418 25432
spec 22590 8 22591
mp 123 25434 22593
mp 472 25435 3270
mp 225 3270 25436
* 22084 20
s 25438
= 23366 25439
imp 25440 95
all 25441
imp 25442 95
imp 11674 25443
all 25444
imp 25445 95
all 25446
imp 25447 95
* 477 8
= 25449 23551
imp 25450 95
all 25451
imp 25452 95
imp 25453 95
all 25454
* 607 8
= 25456 23562
imp 25457 95
all 25458
imp 25459 95
imp 25460 95
all 25461
imp 25462 95
imp 1976 25463
imp 23498 25464
imp 22083 25465
imp 3737 25466
imp 14876 2702
imp 338 25468
all 25469
* 778 8
s 23587
= 25471 25472
imp 25473 95
all 25474
imp 25475 95
imp 25476 95
all 25477
imp 25478 95
imp 472 25479
imp 4009 25480
imp 25470 25481
imp 2771 25482
all 25483
imp 457 2421
imp 338 25485
all 25486
* 811 8
* 21403 0
s 25489
= 25488 25490
imp 25491 95
all 25492
imp 25493 95
imp 25494 95
all 25495
imp 25496 95
imp 472 25497
imp 468 25498
imp 25487 25499
imp 3882 25500
all 25501
all 25502
spec 493 133 3270
spec 25503 20 25504
spec 25484 20 25505
spec 25467 8 25506
mp 453 25507 3270
mp 464 25508 3270
spec 113 20 3270
mp 11572 25509 25510
mp 833 25511 3270
* 23692 20
s 25513
= 23720 25514
imp 25515 95
all 25516
imp 25517 95
imp 14423 25518
all 25519
imp 25520 95
all 25521
imp 25522 95
= 10 882
imp 25524 95
all 25525
imp 25526 95
* 22341 0
* 22372 20
s 25529
= 25528 25530
imp 25531 95
all 25532
imp 25533 95
imp 25527 25534
all 25535
imp 25536 95
all 25537
imp 25538 95
* 148 25514
+ 25540 20
* 23692 25541
s 25542
= 23720 25543
imp 25544 95
all 25545
imp 25546 95
imp 14423 25547
all 25548
* 20 23551
+ 25550 0
spec 25537 25551 3270
* 811 0
= 25553 8
imp 25554 95
all 25555
imp 25556 95
s 23795
* 23415 25558
* 133 25558
+ 25560 8
* 22084 25561
s 25562
= 0 25543
* 23692 0
s 25565
* 148 25566
+ 25567 0
* 23692 25568
s 25569
* 23694 25566
= 25570 25571
* 22372 0
s 25573
* 8 25574
+ 25575 0
* 22372 25576
s 25577
* 22372 8
s 25579
* 25580 25574
= 25578 25581
all 25582
spec 504 22084 3270
spec 25583 133 25584
spec 25572 8 25585
refl 25563
law 25587
subst 25564 25563 25559 25586 25588
imp 1921 95
* 23694 25514
= 23720 25591
imp 25592 95
all 25593
imp 25594 95
* 22372 288
s 25596
= 25553 25597
imp 25598 95
all 25599
imp 25600 95
* 25597 8
= 25553 25602
imp 25603 95
all 25604
imp 25605 95
imp 25601 25606
= 23644 20
imp 25608 95
all 25609
imp 25610 95
= 23644 75
imp 25612 95
all 25613
imp 25614 95
imp 25611 25615
all 25616
* 214 605
s 25618
spec 358 25619 3270
spec 25617 23415 25620
spec 25607 25558 25621
= 25528 25597
imp 25623 95
all 25624
imp 25625 95
imp 3741 25626
spec 25627 0 3270
spec 230 148 23312
spec 360 148 11675
mp 14423 25630 3270
mp 15994 25629 25631
mp 25590 25632 3270
mp 1954 25628 25633
mp 23724 25622 25634
mp 25595 3270 25635
intro 25636
* 22372 133
s 25638
* 25597 25639
= 25528 25640
imp 25641 95
all 25642
imp 25643 95
subst 1138 0 148 3270 4896
* 882 783
s 25646
* 25647 0
= 25648 8
imp 25649 95
all 25650
imp 25651 95
* 25558 23415
= 0 25591
* 23694 0
* 0 23694
= 25655 25656
spec 72 23415 3270
spec 25657 25558 25658
refl 25559
law 25660
subst 25654 25559 25653 25659 25661
* 21373 0
= 25663 25514
imp 25664 95
all 25665
imp 25666 95
= 25648 25639
imp 25668 95
all 25669
imp 25670 95
* 25639 8
= 25648 25672
imp 25673 95
all 25674
imp 25675 95
imp 25671 25676
* 1435 816
s 25678
* 25679 0
= 25680 20
imp 25681 95
all 25682
imp 25683 95
= 25680 75
imp 25685 95
all 25686
imp 25687 95
imp 25684 25688
all 25689
spec 358 21344 3270
spec 25690 25558 25691
spec 25677 23415 25692
* 21344 20
= 25694 25558
spec 25665 20 3270
mp 25695 25696 3270
intro 25697
mp 25667 25693 25698
subst 25652 25653 25559 25662 25699
subst 25644 148 0 25645 25700
mp 25595 3270 25701
intro 25702
mp 25590 25637 25703
intro 25704
dne 25705
subst 25557 25559 25563 25589 25706
intro 25707
gen 25708
mp 25549 25552 25709
intro 25710
mp 25539 3270 25711
intro 25712
gen 25713
mp 25452 3270 25714
intro 25715
dne 25716
mp 25523 3270 25717
intro 25718
gen 25719
mp 25455 25512 25720
intro 25721
dne 25722
mp 25448 3270 25723
intro 25724
gen 25725
mp 25397 25437 25726
intro 25727
dne 25728
intro 25729
intro 25730
gen 25731
mp 25411 25433 25732
mp 25400 25403 25733
intro 25734
intro 25735
gen 25736
gen 25737
mp 536 25393 25738
intro 25739
* 20 20028
+ 25741 8
* 133 25742
s 25743
= 25744 0
* 20 20
* 8 25746
* 0 25747
+ 1517 10525
+ 25748 25749
+ 57 25750
s 442
* 25752 20028
= 0 25753
= 25753 0
+ 57 10525
+ 57 1517
* 25756 25757
+ 57 2343
* 25759 20062
= 25760 0
+ 25748 10525
+ 25757 25762
* 8 24511
+ 25764 2343
+ 20062 25765
= 25766 0
+ 1517 25762
+ 57 25768
+ 10499 25765
+ 57 25770
= 25771 325
+ 25764 0
+ 10499 25773
+ 10499 0
+ 25764 25775
= 25774 25776
+ 2338 11
+ 8 20066
= 25778 25779
all 25780
spec 37 1517 3270
spec 25781 25748 25782
spec 25777 10525 25783
refl 25769
law 25785
subst 25772 25768 25750 25784 25786
+ 20062 0
+ 57 25775
= 25788 25789
+ 6294 0
= 25791 25303
all 25792
spec 26 57 3270
spec 25793 1517 25794
spec 25790 25762 25795
subst 25767 25769 25751 25787 25796
* 57 25757
* 10525 25757
+ 25798 25799
* 57 20062
* 2343 20062
+ 25801 25802
= 25803 0
+ 25757 25799
+ 20062 25802
= 25806 25788
= 25802 0
+ 10525 25748
+ 2343 0
+ 0 2343
= 25810 25811
spec 18 10525 3270
spec 25812 25748 25813
* 10525 1517
+ 24805 25815
* 2343 57
* 2343 10499
+ 25817 25818
= 25819 0
+ 10525 25815
+ 2343 25818
= 25822 25810
= 25818 0
* 0 25746
* 8 25825
* 8 24510
* 20 25827
= 25828 0
* 70 25746
spec 10528 25746 10530
* 65 25746
* 75 24510
* 0 24510
= 25833 25834
refl 25832
law 25836
subst 25835 65 70 10538 25837
= 0 25833
spec 90 25746 10548
subst 25839 25832 25826 25840 25837
subst 25829 25832 25830 25838 25841
subst 25829 25830 25748 25831 25842
* 20 1517
* 8 25844
* 133 10499
* 20 25846
= 25847 76
= 25846 0
* 1517 20
spec 11514 20 11515
* 76 20
* 169 133
= 25853 1230
refl 25852
law 25855
subst 25854 76 1517 11148 25856
= 0 25853
spec 10545 20 11526
subst 25858 25852 25844 25859 25856
subst 25849 25852 25850 25857 25860
subst 25849 25850 25825 25851 25861
refl 25845
law 25863
subst 25848 25844 25825 25862 25864
spec 13156 1517 13157
subst 25824 25845 25826 25865 25866
subst 25824 25826 25748 25843 25867
refl 25821
law 25869
subst 25823 25815 25748 25868 25870
+ 0 25818
= 25819 25872
spec 59 10525 3270
refl 25816
law 25875
subst 25873 24805 10525 25874 25876
subst 25820 25821 25809 25871 25877
* 2343 325
+ 25817 11505
= 25879 25880
* 10520 11
+ 11506 11537
= 25882 25883
all 25884
spec 80 10525 3270
spec 25885 57 25886
spec 25881 1517 25887
subst 25808 25816 25809 25878 25888
subst 25808 25809 25762 25814 25889
refl 25805
law 25891
subst 25807 25799 25762 25890 25892
+ 0 25802
= 25803 25894
= 25801 0
* 57 57
* 57 1517
+ 25897 25898
* 57 10499
+ 25897 25900
= 25901 0
+ 57 25898
+ 57 25900
= 25904 325
spec 62 1517 3270
refl 25903
law 25907
subst 25905 25898 1517 25906 25908
+ 0 25900
= 25901 25910
spec 62 57 3270
refl 25899
law 25913
subst 25911 25897 57 25912 25914
subst 25902 25903 25757 25909 25915
* 57 325
+ 25897 61
= 25917 25918
spec 25272 57 25273
spec 25919 1517 25920
subst 25896 25899 25757 25916 25921
refl 25800
law 25923
subst 25895 25798 25757 25922 25924
subst 25804 25805 25763 25893 25925
* 25759 0
+ 61 11505
= 25927 25928
spec 6298 10525 6299
spec 25929 25757 25930
subst 25761 25800 25763 25926 25931
subst 25761 25763 25751 25797 25932
* 25756 495
* 25759 20028
= 25935 25927
= 20028 0
+ 1517 57
+ 0 10499
= 25775 25939
spec 18 1517 3270
spec 25940 57 25941
s 1517
= 0 20065
= 20065 0
+ 1517 1
s 25946
= 20082 214
add0 1517
law 25949
refl 25947
law 25951
subst 25948 25946 1517 25950 25952
addS 1517 1
law 25954
subst 25945 25947 25943 25953 25955
refl 25938
law 25957
subst 25944 25938 25943 25956 25958
= 20028 214
refl 495
law 25961
subst 25960 76 1517 11148 25962
subst 25937 25943 25938 25959 25963
subst 25937 25938 25757 25942 25964
refl 25934
law 25966
subst 25936 495 25757 25965 25967
* 0 20028
= 25753 25969
= 25752 0
+ 10525 57
spec 25812 57 25813
s 10525
+ 2343 57
= 0 25975
= 25975 0
+ 10525 1
s 25978
+ 2343 1
s 25980
= 25981 214
add0 10525
law 25983
refl 25979
law 25985
subst 25982 25978 10525 25984 25986
addS 10525 1
law 25988
subst 25977 25979 25974 25987 25989
refl 25972
law 25991
subst 25976 25972 25974 25990 25992
= 25752 214
refl 500
law 25995
subst 25994 75 10525 11033 25996
subst 25971 25974 25972 25993 25997
subst 25971 25972 25756 25973 25998
refl 501
law 26000
subst 25970 500 25756 25999 26001
subst 25755 25934 25758 25968 26002
subst 25755 25758 25751 25933 26003
subst 25754 501 25751 26004 26001
+ 25750 57
+ 10499 2343
+ 25764 26007
+ 26008 57
= 26009 0
+ 57 25749
+ 25748 26011
+ 25764 325
+ 57 25773
= 26013 26014
* 20 24532
+ 26016 11
+ 26016 0
+ 8 26018
= 26017 26019
all 26020
spec 37 25748 3270
spec 26021 57 26022
spec 26015 25749 26023
+ 25749 57
+ 25748 26025
+ 26007 57
+ 25764 26027
= 26028 25773
= 26027 0
+ 1517 25756
+ 10499 325
= 26032 25789
spec 25781 57 25782
spec 26033 10525 26034
+ 1517 25972
+ 10499 25975
= 26037 25775
refl 26036
law 26039
subst 26038 25972 25756 25973 26040
+ 26007 0
+ 10499 25810
= 26042 26043
+ 2338 8
+ 26045 0
= 26046 25778
all 26047
spec 26 1517 3270
spec 26048 10525 26049
spec 26044 57 26050
subst 26030 26036 26031 26041 26051
subst 26030 26031 26011 26035 26052
refl 26026
law 26054
subst 26029 26025 26011 26053 26055
+ 26008 0
+ 25764 26042
= 26057 26058
+ 26016 8
+ 26060 0
= 26061 26017
all 26062
spec 26 25748 3270
spec 26063 25749 26064
spec 26059 57 26065
subst 26010 26026 26012 26056 26066
subst 26010 26012 25751 26024 26067
s 25750
= 0 26009
+ 25750 1
s 26071
+ 26008 1
s 26073
= 26074 214
add0 25750
law 26076
refl 26072
law 26078
subst 26075 26071 25750 26077 26079
addS 25750 1
law 26081
subst 26010 26072 26069 26080 26082
refl 26006
law 26084
subst 26070 26006 26069 26083 26085
= 25744 214
= 25743 0
* 0 10525
+ 26089 8
+ 0 26090
* 20 26091
+ 10515 20
+ 8 26093
* 133 26094
= 26095 0
* 20 26090
+ 76 26097
* 133 26093
+ 169 26099
= 26100 0
+ 1517 26097
+ 10499 26099
= 26103 25775
= 26099 0
* 20 26089
+ 26106 75
* 133 10515
+ 26108 442
= 26109 0
+ 25748 75
+ 25764 442
= 26112 25773
refl 26111
law 26114
subst 26113 75 10525 11033 26115
+ 0 442
= 26109 26117
= 26108 0
* 20 10525
* 0 26120
* 8 25171
= 26122 65
= 25171 0
* 10525 20
spec 13156 20 13157
* 75 20
= 25177 1230
refl 26127
law 26129
subst 26128 75 10525 11033 26130
= 0 25177
spec 13166 20 13167
subst 26132 26127 26120 26133 26130
subst 26124 26127 26125 26131 26134
subst 26124 26125 25747 26126 26135
refl 26121
law 26137
subst 26123 26120 25747 26136 26138
* 1517 10525
spec 11514 10525 11515
* 76 10525
* 169 2343
= 26143 10518
refl 26142
law 26145
subst 26144 76 1517 11148 26146
= 0 26143
spec 10545 10525 11526
subst 26148 26142 26106 26149 26146
subst 26119 26142 26140 26147 26150
subst 26119 26140 26121 26141 26151
subst 26119 26121 25748 26139 26152
refl 26107
law 26154
subst 26118 26106 25748 26153 26155
subst 26110 26111 25762 26116 26156
+ 10515 0
* 133 26158
+ 26108 347
= 26159 26160
spec 24720 26089 24721
spec 26161 8 26162
subst 26105 26107 25762 26157 26163
refl 26102
law 26165
subst 26104 26097 25762 26164 26166
+ 0 26099
= 26100 26168
refl 26098
law 26170
subst 26169 76 1517 11148 26171
subst 26101 26102 25768 26167 26172
spec 24720 0 24721
spec 23980 26090 26174
subst 26096 26098 25768 26173 26175
subst 26096 25768 25750 25784 26176
= 25743 347
= 25742 0
+ 26090 0
+ 26093 8
= 26181 0
+ 26089 16
+ 10515 11
+ 8 26158
= 26184 26185
* 20 10520
+ 26187 11
+ 26187 0
+ 8 26189
= 26188 26190
all 26191
spec 37 26089 3270
spec 26192 0 26193
spec 26186 8 26194
+ 26089 11
+ 10515 21
= 26197 26158
refl 26196
law 26199
subst 26198 11 16 8481 26200
+ 26093 0
+ 10515 28
= 26202 26203
+ 26187 8
+ 26205 0
= 26206 26188
all 26207
spec 26 26089 3270
spec 26208 8 26209
spec 26204 0 26210
subst 26182 26196 26183 26201 26211
subst 26182 26183 26091 26195 26212
= 25742 16
= 25741 0
* 8 25757
* 20 20062
= 26217 0
+ 8 26089
spec 8479 26089 8480
* 8 1517
+ 23965 26221
* 20 10499
+ 11061 26223
= 26224 0
+ 8 26221
+ 20 26223
= 26227 28
= 26223 0
* 70 20
spec 10528 20 10530
* 65 20
* 75 133
= 26233 1230
refl 26232
law 26235
subst 26234 65 70 10538 26236
= 0 26233
spec 90 20 10548
subst 26238 26232 26221 26239 26236
subst 26229 26232 26230 26237 26240
subst 26229 26230 26089 26231 26241
refl 26226
law 26243
subst 26228 26221 26089 26242 26244
+ 0 26223
= 26224 26246
refl 26222
law 26248
subst 26247 23965 8 17831 26249
subst 26225 26226 26219 26245 26250
spec 23996 1517 23997
subst 26218 26222 26219 26251 26252
subst 26218 26219 26090 26220 26253
= 25741 76
refl 496
law 26256
subst 26255 495 25757 25965 26257
subst 26215 26216 26090 26254 26258
refl 497
law 26260
subst 26214 496 26090 26259 26261
subst 26179 26180 26091 26213 26262
refl 498
law 26264
subst 26178 497 26091 26263 26265
subst 26088 26092 25750 26177 26266
refl 499
law 26268
subst 26087 498 25750 26267 26269
subst 25745 26069 26006 26086 26270
subst 25745 26006 25751 26068 26271
subst 25745 25751 501 26005 26272
gen 26273
gen 26274
gen 26275
mp 505 25740 26276
intro 26277
* 20730 8
* 21344 0
s 26280
= 26279 26281
imp 26282 95
all 26283
imp 26284 95
imp 26285 95
all 26286
imp 26287 95
= 64 288
imp 26289 95
all 26290
spec 22082 214 3270
spec 329 0 3270
mp 329 26292 26293
= 134 148
imp 26295 95
all 26296
imp 26297 95
spec 11682 133 11695
+ 214 8
= 26300 20
spec 514 8 3270
+ 9 20
= 26303 0
+ 57 16
+ 189 8
= 0 26306
= 26306 0
+ 7133 8
= 26309 0
+ 57 21
= 26311 325
refl 25303
law 26313
subst 26312 11 16 8481 26314
+ 7133 0
+ 57 28
= 26316 26317
spec 25793 8 25794
spec 26318 0 26319
subst 26310 25303 26305 26315 26320
= 26306 16
= 189 0
spec 8479 57 8480
= 0 7139
= 7139 0
= 7148 214
refl 19500
law 26328
subst 26327 8604 8 12941 26329
addS 8 1
law 26331
subst 26326 19500 9 26330 26332
refl 19496
law 26334
subst 26325 19496 9 26333 26335
subst 26323 19496 6294 26324 26336
refl 10
law 26338
subst 26322 9 6294 26337 26339
subst 26308 25791 26305 26321 26340
subst 26307 10 26305 26341 26339
+ 325 8
spec 25793 0 25794
spec 25792 8 26344
= 26303 45
refl 26300
law 26347
subst 26346 214 325 19520 26348
subst 26304 26343 26305 26345 26349
subst 26304 26305 10 26342 26350
subst 26304 10 20 3270 26351
mp 26301 26302 26352
intro 26353
mp 516 26299 26354
mp 26298 26355 3270
mp 1976 26294 26356
* 22223 8
s 25663
= 26358 26359
imp 26360 95
all 26361
imp 26362 95
imp 26363 95
all 26364
imp 26365 95
* 20730 0
* 20729 20729
* 20729 26368
s 26369
= 26367 26370
imp 26371 95
all 26372
= 325 20729
imp 26374 95
all 26375
imp 26376 95
spec 440 473 3270
= 325 661
imp 26379 95
all 26380
imp 26381 95
imp 338 26382
imp 14822 26383
spec 345 189 3270
spec 26384 288 26385
mp 14818 26386 23529
mp 2771 26387 3270
mp 26377 26378 26388
* 656 783
s 26390
* 26391 8
s 25648
= 26392 26393
imp 26394 95
all 26395
imp 26396 95
imp 26397 95
all 26398
imp 26399 95
* 654 22222
* 19991 26401
+ 26402 8
* 22223 26403
= 26404 26359
imp 26405 95
all 26406
imp 26407 95
* 392 20729
* 7785 26409
+ 26410 0
spec 26398 26411 3270
* 20730 26411
* 21344 26410
s 26414
= 26413 26415
spec 26406 26410 3270
= 26404 0
* 20730 26410
+ 26419 26367
* 22223 26402
+ 26421 26358
= 26422 0
+ 26419 26370
* 22222 22222
* 22222 26425
s 26426
+ 26421 26427
= 26428 0
* 606 26410
s 26430
+ 26419 26431
* 21282 26402
s 26433
+ 26421 26434
= 26435 0
+ 20730 606
* 26437 26410
s 26438
+ 22223 21282
* 26440 26402
s 26441
* 0 26402
s 26443
= 26442 26444
= 0 21373
= 21373 0
+ 392 189
* 26448 605
s 26449
+ 654 392
* 26451 612
s 26452
= 26453 0
+ 20729 606
s 26455
= 0 26440
+ 22223 0
+ 22222 0
s 26459
= 26458 26460
spec 14 20729 3270
spec 26461 606 26462
refl 26437
law 26464
subst 26457 26437 26456 26463 26465
= 26453 214
* 26451 0
+ 664 397
= 26468 26469
+ 656 8
* 26471 0
+ 22809 65
= 26472 26473
all 26474
spec 86 392 3270
spec 26475 189 26476
spec 26470 605 26477
refl 26450
law 26479
subst 26467 26449 26455 26478 26480
subst 26454 26456 26437 26466 26481
s 6196
= 21373 26483
+ 392 20
s 26485
= 0 26451
addS 392 20
law 26488
refl 26448
law 26490
subst 26487 26448 26486 26489 26491
= 656 214
+ 654 133
= 0 26494
refl 26485
law 26496
subst 26495 26485 148 3270 26497
refl 654
law 26499
subst 26493 148 26485 26498 26500
subst 6305 26486 26448 26492 26501
refl 21344
law 26503
subst 26484 654 26448 26502 26504
subst 26447 26450 26437 26482 26505
subst 26446 21344 26437 26506 26504
refl 26439
law 26508
subst 26445 26437 21344 26507 26509
+ 26419 26430
s 26511
+ 26421 26433
s 26513
= 26514 214
= 0 26441
* 26440 0
* 22223 0
* 21282 0
+ 26518 26519
= 26517 26520
+ 26391 8
* 26522 0
* 26391 0
+ 26524 65
= 26523 26525
all 26526
spec 86 20730 3270
spec 26527 606 26528
spec 26521 26410 26529
refl 26438
law 26531
subst 26516 26438 26511 26530 26532
refl 26512
law 26534
subst 26515 26511 26438 26533 26535
addS 26419 26430
law 26537
subst 26436 26512 26439 26536 26538
subst 26436 26439 26415 26510 26539
+ 26421 214
= 26428 26541
= 0 26433
= 26433 0
* 189 7785
* 605 26409
* 26545 26546
* 612 26401
* 0 26548
= 26549 26426
* 392 19991
= 0 26551
= 26551 0
* 392 14898
* 392 20
* 654 26555
= 26556 664
refl 26554
law 26558
subst 26557 14898 605 3270 26559
+ 10515 10499
+ 10525 26561
+ 8 26562
= 0 26556
= 26556 0
+ 8 10525
* 18059 26566
* 6270 24513
= 26568 0
+ 26566 26561
+ 24513 0
+ 20 25810
= 26571 26572
spec 23874 10525 23875
spec 26573 26561 26574
* 57 26566
* 133 26566
+ 26576 26577
* 57 24513
* 148 24513
+ 26579 26580
= 26581 0
+ 26566 26577
+ 24513 26580
= 26584 26571
= 26580 0
+ 10499 10515
spec 20068 10515 20069
* 133 10525
+ 169 26589
* 148 2343
+ 167 26591
= 26592 0
+ 10499 26589
+ 2338 26591
= 26595 20066
= 26591 0
* 8 442
* 20 1945
= 26599 76
refl 26598
law 26601
subst 26600 442 2343 10564 26602
* 10499 20
spec 10602 20 10603
* 169 20
* 167 133
= 26607 1230
refl 26606
law 26609
subst 26608 169 10499 17342 26610
= 0 26607
spec 17348 20 17349
subst 26612 26606 26589 26613 26610
subst 26597 26606 26604 26611 26614
subst 26597 26604 26598 26605 26615
subst 26597 26598 10515 26603 26616
refl 26594
law 26618
subst 26596 26589 10515 26617 26619
+ 0 26591
= 26592 26621
refl 26590
law 26623
subst 26622 169 10499 17342 26624
subst 26593 26594 26587 26620 26625
* 148 28
+ 167 1017
= 26627 26628
* 288 11
+ 2142 1422
= 26630 26631
all 26632
spec 80 133 3270
spec 26633 8 26634
spec 26629 10525 26635
subst 26586 26590 26587 26626 26636
subst 26586 26587 26561 26588 26637
refl 26583
law 26639
subst 26585 26577 26561 26638 26640
+ 0 26580
= 26581 26642
= 26579 0
* 57 10525
+ 254 26645
+ 7718 25248
= 26647 0
+ 8 26645
+ 20 25248
= 26650 28
spec 62 10525 3270
refl 26649
law 26653
subst 26651 26645 10525 26652 26654
+ 0 25248
= 26647 26656
refl 26646
law 26658
subst 26657 254 8 20220 26659
subst 26648 26649 26566 26655 26660
spec 25268 10525 25274
subst 26644 26646 26566 26661 26662
refl 26578
law 26664
subst 26643 26576 26566 26663 26665
subst 26582 26583 26570 26641 26666
spec 20227 26566 20228
subst 26569 26578 26570 26667 26668
subst 26569 26570 26563 26575 26669
* 18059 14898
* 6270 26555
= 26672 20225
= 26555 0
* 7133 8
* 18059 20
= 26676 0
+ 254 75
+ 7718 442
= 26679 0
+ 8 75
+ 20 442
= 26682 28
refl 26681
law 26684
subst 26683 75 10525 11033 26685
= 26679 26117
refl 26678
law 26688
subst 26687 254 8 20220 26689
subst 26680 26681 26566 26686 26690
= 25348 25351
spec 6298 20 6299
spec 26692 8 26693
subst 26677 26678 26566 26691 26694
= 26555 1517
refl 14898
law 26697
subst 26696 189 7133 7163 26698
subst 26674 26675 26566 26695 26699
refl 26671
law 26701
subst 26673 14898 26566 26700 26702
* 0 26555
= 26556 26704
subst 26705 392 18059 20246 26559
subst 26565 26671 26567 26703 26706
subst 26565 26567 26563 26670 26707
subst 26564 26554 26563 26708 26559
* 7133 20203
+ 20 2338
* 18059 26711
= 26712 0
+ 10525 10515
+ 20203 26714
+ 2343 26187
+ 26711 26716
= 26717 0
+ 10499 26714
+ 8 26719
+ 2338 26716
+ 20 26721
= 26722 28
= 26721 0
+ 10525 26587
+ 2338 26187
+ 2343 26726
= 26727 25810
refl 26725
law 26729
subst 26728 26587 26561 26588 26730
+ 2338 25810
+ 2343 20066
= 26732 26733
+ 890 11
+ 890 0
+ 8 26736
= 26735 26737
all 26738
spec 37 10499 3270
spec 26739 10525 26740
spec 26734 10515 26741
subst 26724 26725 26562 26731 26742
refl 26720
law 26744
subst 26723 26719 26562 26743 26745
+ 26711 0
+ 20 20066
= 26747 26748
spec 23874 10499 23875
spec 26749 26714 26750
subst 26718 26720 26563 26746 26751
* 57 20203
* 20 20203
+ 26753 26754
* 57 26711
* 133 26711
+ 26756 26757
= 26758 0
+ 20203 26754
+ 26711 26757
= 26761 26747
= 26757 0
+ 75 26223
* 133 2338
+ 442 26765
= 26766 0
+ 10525 26223
+ 2343 26765
= 26769 25810
= 26765 0
* 10525 133
spec 13156 133 13157
* 442 148
= 26774 10561
refl 26233
law 26776
subst 26775 75 10525 11033 26777
= 0 26774
spec 13166 133 13167
subst 26779 26233 26223 26780 26777
subst 26771 26233 26772 26778 26781
subst 26771 26772 10515 26773 26782
refl 26768
law 26784
subst 26770 26223 10515 26783 26785
+ 0 26765
= 26766 26787
refl 26764
law 26789
subst 26788 75 10525 11033 26790
subst 26767 26768 26714 26786 26791
* 133 28
+ 442 347
= 26793 26794
spec 24720 8 24721
spec 26795 10499 26796
subst 26763 26764 26714 26792 26797
refl 26760
law 26799
subst 26762 26754 26714 26798 26800
+ 0 26757
= 26758 26802
= 26756 0
+ 254 25900
* 57 2338
+ 7718 26806
= 26807 0
+ 8 25900
+ 20 26806
= 26810 28
spec 62 10499 3270
refl 26809
law 26813
subst 26811 25900 10499 26812 26814
+ 0 26806
= 26807 26816
refl 26805
law 26818
subst 26817 254 8 20220 26819
subst 26808 26809 20203 26815 26820
spec 25268 10499 25274
subst 26804 26805 20203 26821 26822
refl 26755
law 26824
subst 26803 26753 20203 26823 26825
subst 26759 26760 26715 26801 26826
spec 26692 20203 26693
subst 26713 26755 26715 26827 26828
subst 26713 26715 26563 26752 26829
* 7133 7785
* 18059 19991
= 26832 25348
refl 26831
law 26834
subst 26833 7785 20203 20250 26835
* 0 19991
= 26551 26837
refl 26545
law 26839
subst 26838 189 7133 7163 26840
subst 26553 26831 26710 26836 26841
subst 26553 26710 26563 26830 26842
subst 26553 26563 26554 26709 26843
subst 26553 26554 20729 26560 26844
subst 26552 26545 20729 26845 26840
* 22222 0
= 26847 26426
= 0 26548
= 26548 0
* 605 392
* 26851 20729
* 612 654
* 26853 22222
* 0 22222
= 26854 26855
spec 13035 392 13036
refl 26852
law 26858
subst 26856 26851 20729 26857 26859
= 0 26854
* 26853 0
* 612 664
= 26862 26863
spec 13061 392 13062
spec 26864 20729 26865
subst 26861 26852 26546 26866 26859
subst 26850 26852 26368 26860 26867
refl 26546
law 26869
subst 26849 26546 26368 26868 26870
refl 26369
law 26872
subst 26848 26368 26546 26871 26873
subst 26550 20729 26545 26846 26874
* 19991 0
* 21282 26876
* 26551 2476
= 26877 26878
* 21328 65
* 661 3142
= 26880 26881
all 26882
* 18599 65
* 978 76
= 26884 26885
all 26886
all 26887
spec 448 189 3270
spec 26888 605 26889
spec 26883 7785 26890
spec 26879 26409 26891
subst 26544 26547 26369 26875 26892
refl 26430
law 26894
subst 26543 26430 26369 26893 26895
refl 26424
law 26897
subst 26542 26369 26430 26896 26898
subst 26429 26432 26415 26540 26899
+ 26421 0
= 26422 26901
refl 26420
law 26903
subst 26902 26367 26370 3270 26904
subst 26423 26424 26415 26900 26905
+ 26402 0
* 22223 26907
+ 26421 26518
= 26908 26909
* 26391 11
+ 26392 26524
= 26911 26912
all 26913
spec 80 20730 3270
spec 26914 26410 26915
spec 26910 0 26916
subst 26418 26420 26415 26906 26917
mp 26416 26417 26918
intro 26919
mp 26408 26412 26920
intro 26921
mp 26400 3270 26922
intro 26923
gen 26924
mp 26373 26389 26925
intro 26926
dne 26927
mp 26366 3270 26928
intro 26929
gen 26930
mp 26291 26357 26931
intro 26932
dne 26933
mp 26288 3270 26934
intro 26935
gen 26936
mp 471 3270 26937
intro 26938
dne 26939
intro 26940
intro 26941
intro 26942
intro 26943
gen 26944
gen 26945
gen 26946
gen 26947
mp 494 26278 26948
intro 26949
* 1945 75
= 26951 0
* 133 89
* 133 75
* 148 26954
= 26955 0
* 133 10527
* 167 169
= 0 26958
spec 17348 76 17349
refl 444
law 26961
subst 26959 444 26957 26960 26962
= 26955 1017
= 26954 0
* 20 169
= 0 26966
= 26966 0
= 26966 76
refl 10527
law 26970
subst 26969 76 1517 11148 26971
subst 26968 26221 26089 26242 26972
subst 26967 10527 26089 26973 26971
* 20 70
= 26589 0
= 26598 65
refl 2572
law 26978
subst 26977 75 10525 11033 26979
* 1517 8
spec 11514 8 11515
* 76 8
= 26606 1517
refl 26983
law 26985
subst 26984 76 1517 11148 26986
= 0 26606
spec 10545 8 11526
subst 26988 26983 26975 26989 26986
subst 26976 26983 26981 26987 26990
subst 26976 26981 2572 26982 26991
subst 26976 2572 26089 26980 26992
= 26954 347
refl 89
law 26995
subst 26994 65 70 10538 26996
subst 26965 26975 26089 26993 26997
subst 26965 26089 10527 26974 26998
refl 26953
law 27000
subst 26964 89 10527 26999 27001
subst 26956 26957 444 26963 27002
spec 25185 65 25186
subst 26952 26953 444 27003 27004
gen 27005
gen 27006
gen 27007
gen 27008
mp 449 26950 27009
intro 27010
* 20 25746
s 27012
= 14396 27013
imp 27014 95
all 27015
imp 27016 95
s 65
* 9 27018
= 27019 435
spec 27015 27018 3270
s 70
* 214 27022
* 0 0
* 0 27024
s 27025
= 27023 27026
* 9 8
s 27028
* 20964 27029
= 27030 0
+ 27024 27025
+ 27024 27032
+ 27024 27033
+ 0 27034
+ 0 27035
+ 0 27036
+ 57 27037
+ 57 27038
* 214 214
* 214 27040
s 27041
* 9 9
* 9 27043
s 27044
= 0 27045
= 27045 0
+ 27038 57
+ 433 434
+ 433 27049
+ 433 27050
+ 8 27051
+ 8 27052
+ 8 27053
+ 57 27054
+ 27055 57
= 27056 0
+ 27037 57
+ 57 27058
+ 27054 57
+ 57 27060
= 27061 325
= 27060 0
+ 57 27036
+ 0 27064
spec 25304 27036 25306
+ 27036 57
+ 0 27067
+ 27053 57
+ 8 27069
= 27070 11
= 27069 0
+ 57 27035
+ 0 27073
spec 25304 27035 25306
+ 27035 57
+ 0 27076
+ 27052 57
+ 8 27078
= 27079 11
= 27078 0
+ 57 27034
+ 0 27082
spec 25304 27034 25306
+ 27034 57
+ 0 27085
+ 27051 57
+ 8 27087
= 27088 11
= 27087 0
+ 57 27033
+ 27024 27091
+ 433 325
+ 433 0
+ 57 27094
= 27093 27095
+ 25746 11
+ 25746 0
+ 8 27098
= 27097 27099
all 27100
spec 37 27024 3270
spec 27101 57 27102
spec 27096 27033 27103
+ 27033 57
+ 27024 27105
+ 27050 57
+ 433 27107
= 27108 27094
= 27107 0
+ 57 27032
+ 27024 27111
spec 27096 27032 27103
+ 27032 57
+ 27024 27114
+ 27049 57
+ 433 27116
= 27117 27094
= 27116 0
+ 57 27025
+ 27024 27120
spec 27096 27025 27103
+ 27025 57
+ 27024 27123
+ 434 57
+ 433 27125
= 27126 27094
+ 434 0
+ 0 434
= 27128 27129
spec 18 27025 3270
spec 27130 57 27131
refl 27124
law 27133
subst 27127 27123 27120 27132 27134
+ 27049 0
+ 433 27128
= 27136 27137
+ 25746 8
+ 27139 0
= 27140 27097
all 27141
spec 26 27024 3270
spec 27142 27025 27143
spec 27138 57 27144
subst 27119 27124 27121 27135 27145
subst 27119 27121 27111 27122 27146
refl 27115
law 27148
subst 27118 27114 27111 27147 27149
+ 27050 0
+ 433 27136
= 27151 27152
spec 27142 27032 27143
spec 27153 57 27154
subst 27110 27115 27112 27150 27155
subst 27110 27112 27091 27113 27156
refl 27106
law 27158
subst 27109 27105 27091 27157 27159
+ 27051 0
+ 433 27151
= 27161 27162
spec 27142 27033 27143
spec 27163 57 27164
subst 27090 27106 27092 27160 27165
subst 27090 27092 27082 27104 27166
refl 27086
law 27168
subst 27089 27085 27082 27167 27169
+ 27052 0
+ 8 27161
= 27171 27172
spec 25 27034 23916
spec 27173 57 27174
subst 27081 27086 27083 27170 27175
subst 27081 27083 27073 27084 27176
refl 27077
law 27178
subst 27080 27076 27073 27177 27179
+ 27053 0
+ 8 27171
= 27181 27182
spec 25 27035 23916
spec 27183 57 27184
subst 27072 27077 27074 27180 27185
subst 27072 27074 27064 27075 27186
refl 27068
law 27188
subst 27071 27067 27064 27187 27189
+ 27054 0
+ 8 27181
= 27191 27192
spec 25 27036 23916
spec 27193 57 27194
subst 27063 27068 27065 27190 27195
subst 27063 27065 27038 27066 27196
refl 27059
law 27198
subst 27062 27058 27038 27197 27199
+ 27055 0
+ 57 27191
= 27201 27202
spec 25793 27037 25794
spec 27203 57 27204
subst 27057 27059 27039 27200 27205
s 27038
= 0 27056
+ 27038 1
s 27209
+ 27055 1
s 27211
= 27212 214
add0 27038
law 27214
refl 27210
law 27216
subst 27213 27209 27038 27215 27217
addS 27038 1
law 27219
subst 27057 27210 27207 27218 27220
refl 27048
law 27222
subst 27208 27048 27207 27221 27223
= 27045 214
= 27044 0
+ 0 27024
+ 0 27227
+ 57 27228
* 325 27229
+ 8 433
+ 8 27231
+ 57 27232
* 6294 27233
= 27234 0
+ 0 27033
+ 27229 27236
+ 8 27050
+ 27233 27238
= 27239 0
+ 27228 27236
+ 57 27241
+ 27232 27238
+ 57 27243
= 27244 325
= 27243 0
+ 27227 27236
+ 0 27247
+ 27231 27238
+ 8 27249
= 27250 11
= 27249 0
+ 27024 27236
+ 0 27253
+ 433 27238
+ 8 27255
= 27256 11
+ 433 11
+ 8 27094
= 27258 27259
spec 27101 0 27102
spec 27260 27033 27261
refl 27254
law 27263
subst 27257 27253 27035 27262 27264
+ 27231 0
= 27266 27259
spec 25 27024 23916
spec 27267 27236 27268
subst 27252 27254 27036 27265 27269
refl 27248
law 27271
subst 27251 27247 27036 27270 27272
+ 27232 0
+ 8 27266
= 27274 27275
spec 25 27227 23916
spec 27276 27236 27277
subst 27246 27248 27037 27273 27278
refl 27242
law 27280
subst 27245 27241 27037 27279 27281
+ 27233 0
+ 57 27274
= 27283 27284
spec 25793 27228 25794
spec 27285 27236 27286
subst 27240 27242 27038 27282 27287
* 57 27229
* 0 27229
+ 27289 27290
* 57 27233
* 8 27233
+ 27292 27293
= 27294 0
+ 27229 27290
+ 27233 27293
= 27297 27283
= 27293 0
* 0 27228
+ 58 27300
* 8 27232
+ 23965 27302
= 27303 0
+ 0 27300
+ 8 27302
= 27306 11
= 27302 0
* 0 27227
+ 27024 27309
* 8 27231
+ 433 27311
= 27312 27094
* 8 11
+ 433 65
= 27314 27315
spec 79 0 24017
spec 27316 27024 27317
refl 27310
law 27319
subst 27313 27309 27032 27318 27320
spec 27316 27227 27317
subst 27308 27310 27033 27321 27322
refl 27305
law 27324
subst 27307 27300 27033 27323 27325
+ 0 27302
= 27303 27327
refl 27301
law 27329
subst 27328 58 0 15378 27330
subst 27304 27305 27236 27326 27331
spec 24031 27228 24032
subst 27299 27301 27236 27332 27333
refl 27296
law 27335
subst 27298 27290 27236 27334 27336
+ 0 27293
= 27294 27338
= 27292 0
* 57 27228
+ 25897 27341
* 57 27232
+ 25897 27343
= 27344 0
+ 57 27341
+ 57 27343
= 27347 325
= 27343 0
* 57 27227
+ 61 27350
* 57 27231
+ 254 27352
= 27353 0
+ 0 27350
+ 8 27352
= 27356 11
= 27352 0
* 57 27024
+ 61 27359
* 57 433
+ 254 27361
= 27362 0
+ 0 27359
+ 8 27361
= 27365 11
spec 62 27024 3270
refl 27364
law 27368
subst 27366 27359 27024 27367 27369
+ 0 27361
= 27362 27371
refl 27360
law 27373
subst 27372 61 0 19437 27374
subst 27363 27364 27227 27370 27375
spec 25272 0 25273
spec 25271 27024 27377
subst 27358 27360 27227 27376 27378
refl 27355
law 27380
subst 27357 27350 27227 27379 27381
+ 0 27352
= 27353 27383
refl 27351
law 27385
subst 27384 61 0 19437 27386
subst 27354 27355 27228 27382 27387
spec 25271 27227 27377
subst 27349 27351 27228 27388 27389
refl 27346
law 27391
subst 27348 27341 27228 27390 27392
+ 0 27343
= 27344 27394
refl 27342
law 27396
subst 27395 25897 57 25912 27397
subst 27345 27346 27229 27393 27398
spec 25919 27228 25920
subst 27340 27342 27229 27399 27400
refl 27291
law 27402
subst 27339 27289 27229 27401 27403
subst 27295 27296 27237 27337 27404
spec 6298 0 6299
spec 6297 27229 27406
subst 27235 27291 27237 27405 27407
subst 27235 27237 27038 27288 27408
* 325 27040
* 6294 27043
= 27411 6295
= 27043 0
* 325 325
* 6294 6294
= 27415 0
+ 325 27227
spec 25792 27227 26344
* 0 325
+ 25917 27419
* 57 6294
* 8 6294
+ 27421 27422
= 27423 0
+ 325 27419
+ 6294 27422
= 27426 25791
= 27422 0
+ 58 27024
+ 23965 433
+ 0 433
= 27430 27431
refl 27429
law 27433
subst 27432 58 0 15378 27434
spec 24031 0 24032
subst 27428 27429 27227 27435 27436
refl 27425
law 27438
subst 27427 27419 27227 27437 27439
+ 0 27422
= 27423 27441
= 27421 0
+ 25897 254
= 27444 0
+ 57 61
+ 57 254
= 27447 325
refl 27446
law 27449
subst 27448 61 0 19437 27450
+ 0 254
= 27444 27452
refl 25918
law 27454
subst 27453 25897 57 25912 27455
subst 27445 27446 325 27451 27456
spec 25919 0 25920
subst 27443 25918 325 27457 27458
refl 27420
law 27460
subst 27442 25917 325 27459 27461
subst 27424 27425 27417 27440 27462
spec 6297 325 27406
subst 27416 27420 27417 27463 27464
subst 27416 27417 27229 27418 27465
* 325 214
* 6294 9
= 27468 6295
refl 27467
law 27470
subst 27469 214 325 19520 27471
* 0 9
= 27043 27473
refl 27040
law 27475
subst 27474 214 325 19520 27476
subst 27413 27467 27414 27472 27477
subst 27413 27414 27229 27466 27478
refl 27410
law 27480
subst 27412 27040 27229 27479 27481
* 0 27043
= 27044 27483
refl 27041
law 27485
subst 27484 214 325 19520 27486
subst 27226 27410 27230 27482 27487
subst 27226 27230 27038 27409 27488
refl 27042
law 27490
subst 27225 27041 27038 27489 27491
subst 27047 27207 27048 27224 27492
subst 27047 27048 27039 27206 27493
subst 27046 27042 27039 27494 27491
+ 57 325
+ 57 27227
* 27496 27497
+ 57 6294
+ 57 27231
* 27499 27500
= 27501 0
+ 0 27236
+ 57 27503
+ 27497 27504
+ 8 27238
+ 57 27506
+ 27500 27507
= 27508 0
+ 27227 27504
+ 57 27510
+ 27231 27507
+ 57 27512
= 27513 325
= 27512 0
+ 27024 27504
+ 0 27516
+ 433 27507
+ 8 27518
= 27519 11
= 27518 0
+ 27024 27503
+ 57 27522
+ 433 27506
+ 57 27524
= 27525 325
= 27524 0
spec 27260 27236 27261
subst 27527 27254 27036 27265 27528
refl 27523
law 27530
subst 27526 27522 27036 27529 27531
spec 27096 27503 27103
subst 27521 27523 27064 27532 27533
refl 27517
law 27535
subst 27520 27516 27064 27534 27536
spec 27267 27504 27268
subst 27515 27517 27065 27537 27538
subst 27515 27065 27038 27066 27539
refl 27511
law 27541
subst 27514 27510 27038 27540 27542
+ 27500 0
+ 57 27266
= 27544 27545
spec 25793 27227 25794
spec 27546 27504 27547
subst 27509 27511 27039 27543 27548
* 57 27497
* 325 27497
+ 27550 27551
* 57 27500
* 6294 27500
+ 27553 27554
= 27555 0
+ 27497 27551
+ 27500 27554
= 27558 27544
= 27554 0
+ 0 27032
+ 27497 27561
+ 8 27049
+ 27500 27563
= 27564 0
+ 27227 27561
+ 57 27566
+ 27231 27563
+ 57 27568
= 27569 325
= 27568 0
+ 27024 27561
+ 0 27572
+ 433 27563
+ 8 27574
= 27575 11
spec 27260 27032 27261
refl 27573
law 27578
subst 27576 27572 27236 27577 27579
spec 27267 27561 27268
subst 27571 27573 27503 27580 27581
refl 27567
law 27583
subst 27570 27566 27503 27582 27584
spec 27546 27561 27547
subst 27565 27567 27504 27585 27586
* 0 27497
+ 27550 27588
* 8 27500
+ 27553 27590
= 27591 0
+ 27497 27588
+ 27500 27590
= 27594 27544
= 27590 0
+ 58 27309
+ 23965 27311
= 27598 0
+ 0 27309
+ 8 27311
= 27601 11
refl 27600
law 27603
subst 27602 27309 27032 27318 27604
+ 0 27311
= 27598 27606
refl 27597
law 27608
subst 27607 58 0 15378 27609
subst 27599 27600 27561 27605 27610
spec 24031 27227 24032
subst 27596 27597 27561 27611 27612
refl 27593
law 27614
subst 27595 27588 27561 27613 27615
+ 0 27590
= 27591 27617
= 27553 0
+ 25897 27350
+ 25897 27352
= 27621 0
+ 57 27350
+ 57 27352
= 27624 325
refl 27623
law 27626
subst 27625 27350 27227 27379 27627
= 27621 27383
refl 27620
law 27630
subst 27629 25897 57 25912 27631
subst 27622 27623 27497 27628 27632
spec 25919 27227 25920
subst 27619 27620 27497 27633 27634
refl 27589
law 27636
subst 27618 27550 27497 27635 27637
subst 27592 27593 27562 27616 27638
spec 6297 27497 27406
subst 27560 27589 27562 27639 27640
subst 27560 27562 27504 27587 27641
refl 27557
law 27643
subst 27559 27551 27504 27642 27644
+ 0 27554
= 27555 27646
refl 27552
law 27648
subst 27647 27550 27497 27635 27649
subst 27556 27557 27505 27645 27650
* 27499 0
+ 61 6295
= 27652 27653
spec 6298 325 6299
spec 27654 27497 27655
subst 27502 27552 27505 27651 27656
subst 27502 27505 27039 27549 27657
* 214 0
s 27659
* 27496 27660
* 27499 27029
= 27662 27652
= 27029 0
+ 27227 57
+ 27231 57
= 27666 0
+ 57 27024
+ 0 27668
spec 25304 27024 25306
+ 27024 57
+ 0 27671
+ 433 57
+ 8 27673
= 27674 11
= 27094 27431
spec 18 27024 3270
spec 27676 57 27677
refl 27672
law 27679
subst 27675 27671 27668 27678 27680
spec 27267 57 27268
subst 27667 27672 27669 27681 27682
subst 27667 27669 27497 27670 27683
s 27227
= 0 27666
+ 27227 1
s 27687
+ 27231 1
s 27689
= 27690 214
add0 27227
law 27692
refl 27688
law 27694
subst 27691 27687 27227 27693 27695
addS 27227 1
law 27697
subst 27667 27688 27685 27696 27698
refl 27665
law 27700
subst 27686 27665 27685 27699 27701
= 27029 214
= 27028 0
* 325 0
* 6294 8
= 27706 0
+ 61 27024
+ 254 433
= 27709 27431
refl 27708
law 27711
subst 27710 61 0 19437 27712
spec 6297 0 27406
subst 27707 27708 27227 27713 27714
= 27028 70
refl 27659
law 27717
subst 27716 214 325 19520 27718
subst 27704 27705 27227 27715 27719
refl 27660
law 27721
subst 27703 27659 27227 27720 27722
subst 27664 27685 27665 27702 27723
subst 27664 27665 27497 27684 27724
refl 27661
law 27726
subst 27663 27660 27497 27725 27727
* 0 27029
= 27030 27729
s 214
= 20964 0
+ 325 57
+ 6294 57
= 27734 0
+ 57 19493
+ 57 19496
= 27737 325
refl 27736
law 27739
subst 27738 19493 325 19495 27740
spec 25792 57 26344
subst 27735 27736 27496 27741 27742
s 325
= 0 27734
+ 325 1
s 27746
+ 6294 1
s 27748
= 27749 214
add0 325
law 27751
refl 27747
law 27753
subst 27750 27746 325 27752 27754
addS 325 1
law 27756
subst 27735 27747 27744 27755 27757
refl 27733
law 27759
subst 27745 27733 27744 27758 27760
= 20964 214
refl 27731
law 27763
subst 27762 214 325 19520 27764
subst 27732 27744 27733 27761 27765
subst 27732 27733 27496 27743 27766
* 27731 27660
refl 27768
law 27769
subst 27730 27731 27496 27767 27770
subst 27031 27661 27498 27728 27771
subst 27031 27498 27039 27658 27772
subst 27031 27039 27042 27495 27773
subst 27027 214 8 14391 27774
mp 27020 27021 27775
intro 27776
mp 27017 3270 27777
intro 27778
gen 27779
mp 217 14384 27780
intro 27781
dne 27782
intro 27783
gen 27784
mp 441 27011 27785
intro 27786
spec 219 0 3270
mp 213 27788 12556
intro 27789
gen 27790
mp 432 27787 27791
intro 27792
imp 419 95
all 27794
= 22611 20
imp 27796 95
all 27797
imp 27798 95
imp 27799 95
imp 709 27800
imp 27801 95
imp 27802 95
all 27803
imp 27804 95
* 214 8
spec 409 27806 3270
spec 27805 20 27807
imp 717 95
all 27809
imp 27810 95
spec 27809 0 3270
imp 22618 717
* 474 0
+ 27814 8
= 27815 605
imp 27816 95
all 27817
imp 27818 95
imp 27819 95
imp 20459 27820
imp 27821 95
imp 27822 20468
all 27823
= 412 612
imp 27825 95
all 27826
imp 27827 95
imp 27828 95
imp 278 27829
imp 27830 95
= 612 280
imp 27832 95
all 27833
imp 27834 95
imp 27835 95
imp 278 27836
imp 27837 95
imp 27831 27838
all 27839
all 27840
spec 423 133 3270
spec 27841 20 27842
spec 27824 8 27843
spec 27813 0 27844
mp 419 27845 3270
mp 287 27812 27846
intro 27847
mp 27811 3270 27848
intro 27849
gen 27850
mp 27795 27808 27851
intro 27852
dne 27853
gen 27854
gen 27855
gen 27856
mp 430 27793 27857
intro 27858
mp 418 3270 22757
intro 27860
dne 27861
mp 278 3270 27862
mp 416 3270 3270
intro 27864
intro 27865
mp 418 3270 27866
intro 27867
dne 27868
spec 557 0 3270
= 0 22770
subst 27871 412 148 3270 22778
subst 14877 412 280 22779 27872
mp 281 27870 27873
intro 27874
mp 559 3270 27875
intro 27876
gen 27877
mp 415 27869 27878
intro 27879
dne 27880
mp 284 27863 27881
intro 27882
intro 27883
gen 27884
gen 27885
gen 27886
gen 27887
mp 424 27859 27888
intro 27889
= 398 189
imp 27891 95
all 27892
imp 27893 95
imp 27894 95
imp 396 27895
imp 27896 95
imp 27897 95
all 27898
imp 27899 95
imp 408 27900
all 27901
= 14397 1
imp 27903 95
all 27904
imp 27905 95
imp 27906 95
imp 14395 27907
imp 27908 95
imp 27909 95
all 27910
imp 27911 95
ind 408
+ 64 1
= 27914 1
imp 27915 95
all 27916
imp 27917 95
imp 27918 95
imp 329 27919
imp 27920 95
spec 27910 1 3270
mp 329 3270 26293
* 214 1
+ 27924 1
= 27925 1
spec 27916 1 3270
* 9 1
+ 27928 1
= 27929 0
mul0 214
law 27931
add0 27924
law 27933
subst 27930 27924 1 27932 27934
mp 27926 27927 27935
intro 27936
mp 27918 27923 27937
intro 27938
mp 27921 27922 27939
intro 27940
mp 27912 27913 27941
+ 664 8
= 27943 392
imp 27944 95
all 27945
imp 27946 95
imp 27947 95
imp 11674 27948
imp 27949 95
imp 27950 95
all 27951
imp 27952 95
mp 402 3270 3270
intro 27954
intro 27955
mp 404 3270 27956
intro 27957
dne 27958
+ 22809 8
= 27960 654
imp 27961 95
all 27962
imp 27963 95
imp 27964 95
imp 14423 27965
imp 27966 95
imp 27967 95
all 27968
imp 27969 95
= 9 392
imp 27971 95
= 20673 654
imp 27973 95
all 27974
imp 27975 95
+ 664 189
= 27977 392
imp 27978 95
all 27979
imp 27980 95
imp 27981 95
imp 27976 27982
imp 27983 95
spec 27968 9 3270
imp 26323 95
= 20678 8
imp 27987 95
all 27988
imp 27989 95
imp 27986 27990
imp 11690 27991
spec 231 9 3270
spec 27992 392 27993
mp 21964 27994 3270
mp 27972 27995 3270
mp 27976 3270 27996
+ 397 9
= 27998 189
spec 27979 0 3270
+ 661 189
= 28001 0
s 398
s 22800
= 28004 214
refl 28003
law 28006
subst 28005 398 20 3270 28007
addS 397 8
law 28009
subst 28002 28003 189 28008 28010
mp 27999 28000 28011
intro 28012
mp 27981 27997 28013
intro 28014
mp 27984 27985 28015
intro 28016
mp 27970 3270 28017
intro 28018
+ 664 1
= 28020 392
imp 28021 95
all 28022
imp 28023 95
imp 28024 95
imp 14822 28025
imp 28026 95
spec 27968 1 3270
spec 329 133 3270
mp 14822 3270 28029
* 392 214
+ 28031 1
= 28032 189
spec 28022 214 3270
+ 23217 1
= 28035 0
+ 397 392
= 23063 0
+ 70 0
+ 70 189
= 28039 28040
= 0 654
= 0 189
refl 9
law 28044
subst 28043 9 392 3270 28045
refl 392
law 28047
subst 28042 392 9 28046 28048
+ 64 9
refl 28050
law 28051
subst 28041 9 392 28049 28052
subst 28038 27998 189 28011 28053
mulS 392 0
law 28055
add0 28031
law 28057
subst 28036 28031 28037 28056 28058
subst 28036 28037 189 28054 28059
mp 28033 28034 28060
intro 28061
mp 28024 28030 28062
intro 28063
mp 28027 28028 28064
intro 28065
mp 27970 3270 28066
intro 28067
mp 27972 28019 28068
intro 28069
dne 28070
mp 27970 3270 28071
intro 28072
gen 28073
mp 401 27959 28074
intro 28075
dne 28076
intro 28077
mp 404 3270 22955
intro 28079
dne 28080
mp 396 28078 28081
mp 27953 3270 28082
intro 28083
gen 28084
mp 407 3270 28085
intro 28086
dne 28087
intro 28088
gen 28089
mp 27902 27942 28090
gen 28091
mp 410 27890 28092
intro 28093
= 11 392
imp 28095 95
all 28096
imp 28097 95
imp 28098 377
imp 338 28099
all 28100
imp 28101 381
imp 28102 95
imp 28103 95
imp 338 28104
imp 28105 95
imp 28106 95
all 28107
imp 28108 95
imp 389 28109
all 28110
imp 2036 377
imp 338 28112
all 28113
imp 28114 221
imp 28115 95
imp 28116 95
imp 338 28117
imp 28118 95
imp 28119 95
all 28120
imp 28121 95
ind 389
= 65 189
imp 28124 95
all 28125
imp 28126 95
imp 2036 28127
imp 338 28128
all 28129
imp 123 95
imp 28130 28131
imp 28132 95
imp 28133 95
imp 329 28134
imp 28135 95
spec 28120 214 3270
= 325 1
imp 28138 95
all 28139
imp 28140 95
spec 202 1 3270
spec 14345 0 14346
spec 14344 1 28143
mp 338 28144 3270
mp 2036 28145 3270
mp 28141 28142 28146
intro 28147
dne 28148
intro 28149
intro 28150
gen 28151
mp 28130 3270 28152
mp 123 28153 22593
intro 28154
mp 28133 27923 28155
intro 28156
mp 28136 28137 28157
intro 28158
mp 28122 28123 28159
= 11 654
imp 28161 95
all 28162
imp 28163 95
imp 28164 377
imp 338 28165
all 28166
imp 728 95
imp 28167 28168
imp 28169 95
imp 28170 95
imp 338 28171
imp 28172 95
imp 28173 95
all 28174
imp 28175 95
* 8 189
= 325 28177
imp 28178 95
all 28179
imp 28180 95
* 20 392
= 65 28182
imp 28183 95
all 28184
imp 28185 95
imp 28098 28186
imp 338 28187
all 28188
= 134 28177
imp 28190 95
all 28191
imp 28192 95
imp 28193 95
imp 28189 28194
imp 28195 95
imp 28196 95
imp 28181 28197
imp 28198 95
spec 28174 27473 3270
spec 344 9 15612
mp 338 28201 3270
spec 329 8 3270
mp 14340 28202 28203
mp 28181 3270 28204
imp 28043 95
spec 11046 189 11048
imp 457 509
imp 338 28208
spec 28209 0 3270
mp 338 28210 3270
spec 360 20 11675
spec 230 189 23312
mp 28098 28213 3270
mp 28206 28214 3270
mp 396 28212 28215
mp 373 28211 28216
mp 377 28207 28217
mp 28186 3270 28218
intro 28219
= 70 28177
spec 28184 8 3270
= 1517 28182
subst 1138 0 189 3270 4896
* 0 392
= 397 28225
spec 72 189 3270
spec 28226 8 28227
subst 28223 189 0 28224 28228
mp 28221 28222 28229
intro 28230
mp 28186 3270 28231
intro 28232
mp 28206 28220 28233
intro 28234
dne 28235
intro 28236
intro 28237
gen 28238
mp 28189 3270 28239
= 11 28177
imp 28241 95
all 28242
imp 28243 95
spec 15501 0 15502
spec 23454 27473 28245
mp 142 28246 3270
spec 368 0 3270
spec 367 9 28248
mp 14340 28249 28203
mp 28244 28247 28250
mp 28193 28240 28251
intro 28252
mp 28196 28205 28253
intro 28254
mp 28199 28200 28255
intro 28256
intro 28257
mp 142 3270 3270
intro 28259
intro 28260
mp 382 3270 28261
intro 28262
dne 28263
mp 142 28258 28264
intro 28265
mp 380 3270 3270
intro 28267
intro 28268
mp 382 3270 28269
intro 28270
dne 28271
mp 380 28266 28272
intro 28273
mp 383 3270 3270
intro 28275
intro 28276
mp 385 3270 28277
intro 28278
dne 28279
mp 383 28274 28280
intro 28281
mp 385 3270 21930
intro 28283
dne 28284
mp 338 28282 28285
intro 28286
mp 386 28287 3270
mp 28176 3270 28288
intro 28289
gen 28290
mp 388 3270 28291
intro 28292
dne 28293
intro 28294
gen 28295
mp 28111 28160 28296
gen 28297
mp 391 28094 28298
intro 28299
+ 11061 0
= 28301 75
imp 28302 95
all 28303
imp 28304 95
= 28 11061
imp 28306 95
all 28307
imp 28308 95
= 134 24708
imp 28310 95
all 28311
imp 28312 95
+ 24708 0
= 28314 8
imp 28315 95
all 28316
imp 28317 95
imp 28318 142
imp 28313 28319
spec 23455 23965 23456
spec 28320 65 28321
= 8 23965
spec 8520 23965 8521
= 0 11061
refl 23965
law 28326
subst 28325 23965 8 17831 28327
mp 28323 28324 28328
mp 28309 28322 28329
= 28314 169
imp 28331 95
all 28332
imp 28333 95
imp 338 28334
imp 11572 28335
= 168 1955
imp 28337 95
all 28338
imp 28339 95
imp 129 28340
imp 23498 28341
all 28342
= 12107 169
imp 28344 95
all 28345
imp 28346 95
imp 129 28347
imp 14868 28348
all 28349
all 28350
spec 178 8 3270
spec 28351 8 28352
spec 28343 57 28353
spec 28336 0 28354
mp 11568 28355 11590
mp 338 28356 3270
mp 28305 28330 28357
intro 28358
gen 28359
gen 28360
mp 369 28300 28361
intro 28362
+ 7139 0
= 28364 19496
imp 28365 95
all 28366
imp 28367 95
= 13889 21
imp 28369 95
all 28370
imp 28371 95
imp 28372 1468
all 28373
spec 187 8 3270
spec 28374 0 28375
spec 185 57 28376
= 190 19496
imp 28378 95
all 28379
imp 28380 95
= 28364 189
imp 28382 95
all 28383
imp 28384 95
+ 7144 0
= 28386 392
imp 28387 95
all 28388
imp 28389 95
= 28386 8
imp 28391 95
all 28392
imp 28393 95
imp 11690 28394
imp 28390 28395
+ 6306 0
= 28397 20
imp 28398 95
all 28399
imp 28400 95
= 28397 8
imp 28402 95
all 28403
imp 28404 95
imp 129 28405
imp 28401 28406
all 28407
spec 146 19496 3270
spec 28408 9 28409
spec 28396 19493 28410
= 19496 9
imp 26326 28394
spec 131 19496 3270
spec 28413 9 28414
subst 28043 9 6294 26337 28045
subst 26326 6294 9 28416 26324
mp 28412 28415 28417
mp 28385 28411 28418
= 10 19496
imp 28420 95
all 28421
imp 28422 95
imp 207 11690
imp 14885 28424
spec 18796 214 18797
spec 28425 19493 28426
mp 194 28427 3270
= 214 19493
spec 19488 19493 19489
subst 19497 19493 325 19495 19511
subst 19487 325 19493 28431 19520
mp 28429 28430 28432
mp 28423 28428 28433
mp 28381 28419 28434
mp 28368 28377 28435
intro 28436
gen 28437
gen 28438
mp 362 28363 28439
intro 28440
= 1017 442
imp 28442 95
all 28443
imp 28444 95
* 133 70
= 28446 75
spec 28443 70 3270
* 148 10525
= 28449 0
* 347 8
* 1955 20
= 28452 1517
refl 28451
law 28454
subst 28453 347 20 3270 28455
= 0 28452
spec 10585 8 10591
subst 28457 28451 28446 28458 28455
subst 28450 28451 75 28456 28459
mp 28447 28448 28460
intro 28461
mp 28445 3270 28462
intro 28463
gen 28464
mp 350 3270 28465
intro 28466
dne 28467
intro 28468
gen 28469
gen 28470
gen 28471
mp 359 28441 28472
intro 28473
+ 25897 0
= 28475 75
imp 28476 95
all 28477
imp 28478 95
= 325 25897
imp 28480 95
all 28481
imp 28482 95
= 28475 8
imp 28484 95
all 28485
imp 28486 95
imp 28487 338
imp 28483 28488
spec 14345 25897 14346
spec 28489 65 28490
= 57 25897
imp 5926 338
spec 131 57 3270
spec 28493 25897 28494
= 0 25897
refl 25897
law 28497
subst 28496 25897 57 25912 28498
mp 28492 28495 28499
mp 28483 28491 28500
= 28475 169
imp 28502 95
all 28503
imp 28504 95
imp 338 28505
imp 586 28506
= 23509 1955
imp 28508 95
all 28509
imp 28510 95
imp 129 28511
imp 453 28512
all 28513
spec 23524 8 23525
spec 28514 57 28515
spec 28507 0 28516
mp 334 28517 3270
mp 338 28518 3270
mp 28479 28501 28519
intro 28520
intro 28521
gen 28522
gen 28523
mp 346 28474 28524
intro 28525
gen 14352
mp 330 28526 28527
intro 28528
= 57 261
imp 28530 95
all 28531
imp 28532 95
imp 28533 95
imp 259 28534
imp 28535 95
= 57 280
imp 28537 95
all 28538
imp 28539 95
imp 28540 95
imp 278 28541
imp 28542 95
s 10569
+ 28544 0
= 28545 294
imp 28546 95
all 28547
imp 28548 95
+ 299 10569
= 57 28550
imp 28551 95
all 28552
imp 28553 95
imp 28554 95
imp 28549 28555
imp 28556 95
imp 28543 28557
imp 272 28558
all 28559
all 28560
imp 28536 95
imp 28561 28562
imp 28563 95
imp 28564 95
imp 28536 28565
imp 28566 95
imp 28567 95
all 28568
imp 28569 95
spec 321 57 3270
s 25897
= 253 28572
imp 28573 95
all 28574
imp 28575 95
* 0 28572
+ 28577 57
= 57 28578
imp 28579 95
all 28580
imp 28581 95
imp 28582 95
imp 28576 28583
imp 28584 95
* 189 57
s 28586
= 10 28587
imp 28588 95
all 28589
imp 28590 95
* 0 28587
+ 28592 8
= 57 28593
imp 28594 95
all 28595
imp 28596 95
imp 28597 95
imp 28591 28598
imp 28599 95
+ 20077 0
* 292 57
s 28602
= 28601 28603
imp 28604 95
all 28605
imp 28606 95
* 0 28603
+ 28608 10499
= 57 28609
imp 28610 95
all 28611
imp 28612 95
imp 28613 95
imp 28607 28614
imp 28615 95
imp 28600 28616
imp 272 28617
all 28618
all 28619
imp 28585 95
imp 28620 28621
imp 28622 95
imp 28623 95
imp 28585 28624
imp 28625 95
spec 28568 57 3270
+ 252 1
= 28628 28572
spec 28574 1 3270
= 28628 0
+ 57 57
= 0 28572
= 28572 0
= 0 28632
= 28632 0
+ 57 1
s 28637
= 28638 214
add0 57
law 28640
refl 28638
law 28642
subst 28639 28637 57 28641 28643
addS 57 1
law 28645
subst 28636 28638 252 28644 28646
refl 28632
law 28648
subst 28635 28632 252 28647 28649
= 28572 214
refl 28572
law 28652
subst 28651 25897 57 25912 28653
subst 28634 252 28632 28650 28654
subst 28633 28572 28632 28655 28653
+ 28632 1
add0 28632
law 28658
= 28628 2
refl 28628
law 28661
subst 28660 252 28632 28650 28662
subst 28631 28657 28632 28659 28663
subst 28631 28632 28572 28656 28664
mp 28629 28630 28665
intro 28666
mp 28576 3270 28667
* 1 28572
+ 28669 57
= 57 28670
spec 28580 1 3270
= 0 28670
= 28670 0
+ 1 57
spec 6 57 3270
= 28670 19493
= 28669 0
* 1 28632
spec 55 28632 3270
= 28669 54
refl 28669
law 28682
subst 28681 28572 28632 28655 28683
subst 28678 28679 1 28680 28684
refl 28670
law 28686
subst 28677 28669 1 28685 28687
subst 28674 28675 57 28676 28688
subst 28673 28670 57 28689 28687
mp 28671 28672 28690
intro 28691
mp 28582 28668 28692
intro 28693
mp 28585 3270 28694
mp 28620 3270 22015
mp 28585 28696 28694
intro 28697
mp 28623 28695 28698
intro 28699
mp 28626 28627 28700
intro 28701
mp 28570 28571 28702
intro 28703
gen 28704
mp 324 28529 28705
intro 28706
imp 138 95
= 242 241
= 241 17313
imp 28710 11735
imp 26298 28711
= 17313 242
imp 28713 1703
imp 1468 28714
all 28715
spec 247 8 3270
spec 28716 20 28717
spec 28712 0 28718
imp 28168 457
spec 227 20 3270
spec 28720 8 28721
mp 28708 28722 3270
mp 468 28719 28723
* 133 9
= 0 28725
refl 241
law 28727
subst 28726 241 242 3270 28728
mp 28709 28724 28729
subst 1048 8 20 28730 5939
mp 40 3270 28731
intro 28732
= 17313 241
imp 28734 14723
imp 153 28735
* 148 214
= 28737 242
imp 28738 7604
imp 4014 28739
all 28740
spec 247 20 3270
spec 28741 8 28742
spec 28736 0 28743
mp 138 28744 3270
mp 243 28745 3270
mp 40 3270 28746
intro 28747
mp 28708 28733 28748
intro 28749
dne 28750
intro 28751
gen 28752
gen 28753
gen 28754
mp 251 28707 28755
intro 28756
= 27473 1
= 148 149
= 0 6313
refl 7149
law 28761
subst 28760 7149 133 12058 28762
subst 28759 1 0 12554 28763
subst 13990 134 20 3270 28764
intro 28765
= 28039 1
= 24545 1
imp 28768 212
spec 239 70 3270
spec 28769 0 28770
+ 10525 8
= 28772 0
= 0 28177
mulS 0 8
law 28775
refl 27473
law 28777
subst 28774 27473 28039 28776 28778
subst 28773 27473 1 3270 28779
mp 28767 28771 28780
mp 212 28766 28781
intro 28782
+ 28725 27473
+ 28725 1
= 28784 28785
+ 0 28177
= 28787 2
= 28177 1
imp 28788 28789
+ 0 28182
= 28791 16
= 28182 8
imp 28792 28793
all 28794
spec 49 27473 3270
spec 28795 1 28796
spec 28790 28725 28797
* 148 189
+ 28799 28177
= 28800 0
* 134 9
* 13767 189
= 28803 0
* 20 9
* 133 189
= 28806 0
+ 28799 1
= 0 28808
add0 28725
law 28810
refl 28785
law 28812
subst 28809 28785 28725 28811 28813
= 0 28799
refl 28725
law 28816
subst 28815 28725 28805 3270 28817
subst 28807 28725 28785 28814 28818
* 0 189
= 28803 28820
refl 28802
law 28822
subst 28821 134 20 3270 28823
subst 28804 28805 28785 28819 28824
+ 10499 133
+ 70 28826
+ 0 28827
= 0 28803
* 7140 6294
+ 8 148
* 28831 7133
= 28832 0
+ 0 70
+ 28834 28826
+ 26566 0
+ 8 24545
= 28836 28837
spec 25 70 23916
spec 28838 28826 28839
* 0 6294
* 133 6294
+ 28841 28842
* 8 7133
* 148 7133
+ 28844 28845
= 28846 0
+ 28834 28842
+ 26566 28845
= 28849 28836
= 28845 0
+ 133 10499
spec 13024 10499 13025
+ 24708 169
+ 11093 167
= 28855 0
+ 133 169
+ 148 167
= 28858 149
refl 28857
law 28860
subst 28859 169 10499 17342 28861
= 28855 20218
spec 59 133 3270
refl 28854
law 28865
subst 28863 24708 133 28864 28866
subst 28856 28857 28852 28862 28867
* 148 325
+ 11093 1017
= 28869 28870
spec 26633 57 26634
spec 28871 8 28872
subst 28851 28854 28852 28868 28873
subst 28851 28852 28826 28853 28874
refl 28848
law 28876
subst 28850 28842 28826 28875 28877
+ 0 28845
= 28846 28879
= 28844 0
+ 58 70
+ 23965 10525
+ 0 10525
= 28883 28884
refl 28882
law 28886
subst 28885 58 0 15378 28887
spec 24031 8 24032
subst 28881 28882 28834 28888 28889
refl 28843
law 28891
subst 28880 28841 28834 28890 28892
subst 28847 28848 28835 28878 28893
* 28831 0
+ 65 1017
= 28895 28896
spec 85 133 24042
spec 28897 6294 28898
subst 28833 28843 28835 28894 28899
subst 28833 28835 28828 28840 28900
* 7140 9
* 28831 189
= 28903 28895
refl 28902
law 28905
subst 28904 9 6294 26337 28906
spec 13024 0 13025
subst 28821 134 7140 28908 28823
subst 28804 28902 28830 28907 28909
subst 28804 28830 28828 28901 28910
subst 28829 28802 28828 28911 28823
+ 28826 28834
+ 2338 148
+ 28914 26566
= 28915 0
+ 70 133
+ 0 28917
+ 10499 28918
+ 10525 148
+ 8 28920
+ 2338 28921
= 28922 0
+ 10499 28917
+ 0 28924
+ 2338 28920
+ 8 28926
= 28927 11
+ 2338 24545
+ 10525 20066
= 28929 28930
spec 26739 70 26740
spec 28931 133 28932
refl 28925
law 28934
subst 28928 28924 28827 28933 28935
spec 26739 0 26740
spec 25780 28917 28937
subst 28923 28925 28828 28936 28938
+ 133 28834
+ 10499 28940
+ 148 26566
+ 2338 28942
= 28943 20066
= 28942 0
+ 133 70
+ 0 28946
+ 148 10525
+ 8 28948
= 28949 11
spec 13024 70 13025
refl 28947
law 28952
subst 28950 28946 28917 28951 28953
spec 18091 70 24319
subst 28945 28947 28918 28954 28955
refl 28941
law 28957
subst 28944 28940 28918 28956 28958
+ 28914 0
+ 2338 149
= 28960 28961
+ 890 8
+ 28963 0
= 28964 26735
all 28965
spec 26 10499 3270
spec 28966 133 28967
spec 28962 28834 28968
subst 28916 28941 28919 28959 28969
subst 28916 28919 28828 28939 28970
+ 28826 27473
+ 28914 28177
= 28973 28960
= 28177 0
= 28177 65
subst 28976 9 6294 26337 28778
subst 28975 28841 28834 28890 28977
refl 28972
law 28979
subst 28974 27473 28834 28978 28980
= 28800 28787
= 28799 0
= 28799 1017
subst 28984 9 6294 26337 28817
subst 28983 28842 28826 28875 28985
refl 28784
law 28987
subst 28982 28725 28826 28986 28988
subst 28801 28972 28913 28981 28989
subst 28801 28913 28828 28971 28990
subst 28801 28828 28802 28912 28991
subst 28801 28802 28785 28825 28992
mp 28786 28798 28993
mp 28758 28783 28994
mp 14723 3270 28995
intro 28996
gen 28997
mp 137 3270 28998
intro 28999
dne 29000
intro 29001
intro 29002
gen 29003
gen 29004
gen 29005
mp 248 28757 29006
intro 29007
+ 8 214
= 29009 1
= 214 1
imp 29010 29011
imp 238 29012
all 29013
= 2 1
imp 29015 1566
ind 238
mp 29016 29017 7701
= 12 1
nz 11
law 29020
s 21
= 29022 0
+ 20 9
= 0 29024
addS 8 0
law 29026
refl 29009
law 29028
subst 29025 29009 12 29027 29029
subst 29023 29009 1 3270 29030
mp 29019 29021 29031
intro 29032
dne 29033
intro 29034
intro 29035
gen 29036
mp 29014 29018 29037
gen 29038
mp 240 29008 29039
intro 29040
spec 18796 0 18797
spec 11692 8 29042
spec 20951 0 20952
mp 129 29044 3270
mp 208 29045 3270
mp 207 29043 29046
mp 225 29047 3270
mp 21997 21998 29048
intro 29049
dne 29050
intro 29051
intro 29052
gen 29053
gen 29054
mp 236 29041 29055
intro 29056
mp 213 27788 3270
spec 931 0 3270
+ 654 8
= 29060 0
= 0 154
refl 156
law 29063
subst 29062 156 20 3270 29064
subst 1754 20 156 29065 8412
= 29060 149
+ 57 7140
+ 133 214
+ 148 9
= 0 29070
= 29070 0
+ 148 6294
= 29073 0
+ 57 13767
= 29075 325
refl 18087
law 29077
subst 29076 134 7140 28908 29078
+ 148 325
+ 57 149
= 29080 29081
spec 24311 57 24312
spec 29082 0 29083
subst 29074 18087 29068 29079 29084
= 29070 149
refl 29069
law 29087
subst 29086 214 325 19520 29088
subst 29072 18086 29068 29085 29089
subst 29071 29069 29068 29090 29088
+ 18059 0
+ 6270 8
= 29093 0
+ 6270 0
= 29095 29081
spec 25793 133 25794
spec 29096 0 29097
subst 29094 18087 29068 29079 29098
= 29060 16
refl 758
law 29101
subst 29100 392 18059 20246 29102
subst 29061 29092 29068 29099 29103
subst 29061 29068 29069 29091 29104
subst 29067 214 8 14391 29105
subst 29061 156 20 29066 29106
mp 11683 29059 29107
intro 29108
mp 933 3270 29109
intro 29110
gen 29111
mp 217 29058 29112
intro 29113
dne 29114
mp 11686 3270 29115
intro 29116
= 133 134
subst 29118 1 0 12554 17866
subst 4710 28 8 3270 29119
mp 40 3270 29120
intro 29121
dne 29122
mp 11686 3270 29123
intro 29124
mp 213 29117 29125
intro 29126
dne 29127
mp 11686 3270 29128
intro 29129
gen 29130
mp 128 3270 29131
intro 29132
dne 29133
intro 29134
intro 29135
gen 29136
gen 29137
mp 232 29057 29138
intro 29139
imp 207 95
= 11 189
imp 29142 95
all 29143
imp 29144 95
imp 29141 29145
all 29146
imp 227 29147
all 29148
imp 118 95
imp 29150 2036
all 29151
ind 227
mp 118 3270 5748
intro 29154
dne 29155
intro 29156
gen 29157
mp 29152 29153 29158
spec 196 0 3270
spec 195 20 29160
spec 28720 0 3270
imp 728 14848
spec 196 20 3270
spec 29163 0 29164
mp 142 29165 3270
subst 14826 214 8 14391 29166
mp 11686 3270 29167
intro 29168
mp 381 29162 29169
mp 373 29161 29170
subst 28164 214 8 14391 29171
mp 11599 3270 29172
intro 29173
gen 29174
mp 217 29058 29175
intro 29176
dne 29177
mp 29145 3270 29178
intro 29179
spec 118 9 3270
subst 28098 1 0 12554 29181
mp 29145 3270 29182
intro 29183
mp 213 29180 29184
intro 29185
dne 29186
intro 29187
gen 29188
intro 29189
gen 29190
mp 29149 29159 29191
mp 228 29140 29192
intro 29193
imp 29011 95
= 9 214
imp 29196 95
all 29197
imp 29198 95
imp 29195 29199
imp 219 29200
all 29201
= 1 214
imp 29203 95
all 29204
imp 29205 95
imp 1575 29206
ind 219
dne 16447
intro 29209
mp 29207 29208 29210
= 214 214
spec 29197 0 3270
refl 214
law 29214
mp 29212 29213 29215
intro 29216
intro 29217
intro 29218
gen 29219
mp 29202 29211 29220
mp 220 29194 29221
intro 29222
mp 207 29043 3270
spec 130 8 7445
subst 1048 8 0 3270 5939
mp 1138 29225 29226
mp 225 29224 29227
mp 21997 21998 29228
intro 29229
intro 29230
gen 29231
gen 29232
mp 211 29223 29233
intro 29234
nz 0
law 29236
= 29009 8604
+ 0 9
= 29239 2
= 9 1
imp 29240 29241
+ 0 189
= 29243 16
= 189 8
imp 29244 29245
all 29246
spec 49 214 3270
spec 29247 1 29248
spec 29242 8 29249
= 29024 0
= 0 7147
refl 8604
law 29253
subst 29252 8604 8 12941 29254
subst 26308 8 8604 29255 3270
+ 20 6294
= 29257 0
+ 20 325
= 29259 26317
spec 24155 57 24156
spec 29260 0 29261
subst 29258 25303 26305 26315 29262
= 29024 28
subst 29264 214 325 19520 29029
subst 29251 25302 26305 29263 29265
subst 29251 26305 10 26342 29266
subst 29251 10 8604 29256 29267
mp 29238 29250 29268
mp 29011 29237 29269
mp 95 3270 29270
intro 29271
gen 29272
mp 200 3270 29273
intro 29274
dne 29275
intro 29276
gen 29277
mp 203 29235 29278
intro 29279
spec 14883 0 3270
+ 392 8
= 29282 214
= 0 156
refl 28
law 29285
subst 29284 28 8 3270 29286
subst 1048 8 28 29287 5939
= 29282 0
+ 57 45
s 28
s 156
= 0 29292
= 29292 0
+ 45 57
+ 13395 57
= 29296 0
+ 0 7133
spec 25304 20 25306
+ 0 7139
+ 8 7144
= 29301 11
refl 29300
law 29303
subst 29302 7139 7133 7143 29304
+ 13395 0
= 29306 24153
spec 25 20 23916
spec 29307 57 29308
subst 29297 29300 29298 29305 29309
subst 29297 29298 29290 29299 29310
s 45
= 0 29296
+ 45 1
s 29314
+ 13395 1
s 29316
= 29317 214
add0 45
law 29319
refl 29315
law 29321
subst 29318 29314 45 29320 29322
addS 45 1
law 29324
subst 29297 29315 29312 29323 29325
refl 29295
law 29327
subst 29313 29295 29312 29326 29328
= 29292 214
refl 29291
law 29331
subst 29330 28 45 13429 29332
subst 29294 29312 29295 29329 29333
subst 29294 29295 29290 29311 29334
subst 29293 29291 29290 29335 29332
+ 18059 8
= 29337 0
+ 57 156
= 29339 325
refl 26317
law 29341
subst 29340 28 45 13429 29342
= 29092 18087
spec 25793 20 25794
spec 29344 0 29345
subst 29338 26317 29290 29343 29346
= 29282 16
refl 190
law 29349
subst 29348 189 7133 7163 29350
subst 29289 26316 29290 29347 29351
subst 29289 29290 29291 29336 29352
subst 29283 28 8 29288 29353
mp 191 29281 29354
intro 29355
mp 14885 3270 29356
intro 29357
gen 29358
mp 128 3270 29359
intro 29360
dne 29361
intro 29362
gen 29363
gen 29364
mp 197 29280 29365
intro 29366
spec 151 0 3270
+ 134 8
= 29369 21
= 13889 134
= 13767 133
imp 29371 29372
= 21498 11
= 21497 8
imp 29374 29375
all 29376
spec 43 134 3270
spec 29377 20 29378
spec 29373 8 29379
+ 13767 20
= 29381 0
+ 0 13395
+ 154 8
= 0 29384
= 29384 0
+ 13686 8
= 29387 0
+ 8 7140
spec 35 133 24171
+ 20 13767
= 29391 28
refl 24153
law 29393
subst 29392 134 7140 28908 29394
+ 13686 0
+ 20 149
= 29396 29397
spec 23874 133 23875
spec 29398 0 29399
subst 29388 24153 29389 29395 29400
subst 29388 29389 29383 29390 29401
= 29384 16
refl 180
law 29404
subst 29403 156 13395 13711 29405
subst 29386 29306 29383 29402 29406
subst 29385 180 29383 29407 29405
+ 7140 8
+ 28831 20
= 29410 0
+ 0 156
+ 8 154
= 29413 11
refl 29412
law 29415
subst 29414 156 13395 13711 29416
+ 28831 0
= 29418 18090
spec 25 133 23916
spec 29419 8 29420
subst 29411 29412 29383 29417 29421
= 29381 45
refl 29369
law 29424
subst 29423 134 7140 28908 29425
subst 29382 29409 29383 29422 29426
subst 29382 29383 180 29408 29427
subst 29382 180 21 3270 29428
mp 29370 29380 29429
mp 135 29368 29430
intro 29431
mp 153 3270 29432
intro 29433
gen 29434
mp 183 3270 29435
intro 29436
dne 29437
intro 29438
gen 29439
gen 29440
gen 29441
mp 188 29367 29442
intro 29443
= 14532 167
imp 29445 95
all 29446
imp 29447 95
= 20160 1294
imp 29449 95
all 29450
imp 29451 95
+ 10499 1017
+ 1294 29453
= 29454 167
spec 29450 29453 3270
+ 2338 70
+ 6703 29457
= 29458 1230
= 0 9642
refl 568
law 29461
subst 29460 568 148 3270 29462
subst 2983 148 568 29463 15002
* 9642 8
+ 2338 29465
+ 6703 29466
* 9642 0
= 29467 29468
= 0 13767
refl 134
law 29471
subst 29470 134 20 3270 29472
subst 1754 20 134 29473 8412
= 29467 0
+ 10499 890
+ 15059 29476
+ 70 29477
* 568 134
* 9642 13767
= 0 29480
= 29480 0
+ 8 288
* 29483 7140
+ 20 605
* 29485 28831
= 29486 0
+ 70 10499
+ 15059 890
+ 29488 29489
+ 10525 2338
+ 1160 11220
+ 29491 29492
= 29493 0
+ 10499 29489
+ 70 29495
+ 2338 29492
+ 10525 29497
= 29498 24545
+ 2338 23845
+ 1160 20066
= 29500 29501
spec 26739 15059 26740
spec 29502 890 29503
refl 29496
law 29505
subst 29499 29495 29477 29504 29506
+ 29491 0
= 29508 28930
spec 24655 10499 24656
spec 29509 29489 29510
subst 29494 29496 29478 29507 29511
* 8 7140
* 288 7140
+ 29513 29514
* 20 28831
* 605 28831
+ 29516 29517
= 29518 0
+ 29488 29514
+ 29491 29517
= 29521 29508
= 29517 0
+ 1422 1294
+ 11367 6703
= 29525 0
+ 15059 1294
+ 1160 6703
= 29528 23845
spec 24380 133 24381
refl 29527
law 29531
subst 29529 1294 890 29530 29532
+ 0 6703
= 29525 29534
refl 29524
law 29536
subst 29535 1422 15059 24382 29537
subst 29526 29527 29489 29533 29538
* 605 11
+ 11367 1647
= 29540 29541
spec 14171 0 14172
spec 29542 133 29543
subst 29523 29524 29489 29539 29544
refl 29520
law 29546
subst 29522 29514 29489 29545 29547
+ 0 29517
= 29518 29549
= 29516 0
+ 65 10499
+ 75 2338
= 29553 20067
refl 29552
law 29555
subst 29554 65 70 10538 29556
spec 23981 0 23982
spec 78 133 29558
subst 29551 29552 29488 29557 29559
refl 29515
law 29561
subst 29550 29513 29488 29560 29562
subst 29519 29520 29490 29548 29563
* 29485 0
+ 76 1647
= 29565 29566
* 156 0
+ 347 65
= 29568 29569
all 29570
spec 86 8 3270
spec 29571 288 29572
spec 29567 7140 29573
subst 29487 29515 29490 29564 29574
subst 29487 29490 29478 29512 29575
* 29483 134
* 29485 13767
= 29578 29565
refl 29577
law 29580
subst 29579 134 7140 28908 29581
* 0 13767
= 29480 29583
spec 6277 8 6278
refl 29479
law 29586
subst 29584 568 29483 29585 29587
subst 29482 29577 29484 29582 29588
subst 29482 29484 29478 29576 29589
subst 29481 29479 29478 29590 29587
+ 15059 10499
+ 70 29592
+ 890 29593
+ 1160 2338
+ 10525 29595
+ 11220 29596
= 29597 0
+ 890 29592
+ 70 29599
+ 11220 29595
+ 10525 29601
= 29602 24545
= 29601 0
+ 890 10499
+ 15059 29605
+ 11220 2338
+ 1160 29607
= 29608 23845
+ 11220 0
+ 0 11220
= 29610 29611
spec 18 890 3270
spec 29612 10499 29613
refl 29606
law 29615
subst 29609 29605 29476 29614 29616
+ 11220 23845
+ 1160 29610
= 29618 29619
+ 11317 11
+ 11317 0
+ 8 29622
= 29621 29623
all 29624
spec 37 890 3270
spec 29625 15059 29626
spec 29620 10499 29627
subst 29604 29606 29477 29617 29628
refl 29600
law 29630
subst 29603 29599 29477 29629 29631
+ 11220 24545
+ 10525 29610
= 29633 29634
spec 29625 70 29626
spec 29635 29592 29636
subst 29598 29600 29478 29632 29637
* 568 0
+ 10499 29639
+ 890 29640
+ 11220 29466
= 29642 29610
= 29466 0
+ 70 15059
+ 10499 29645
+ 10525 1160
+ 2338 29647
= 29648 0
+ 10499 15059
+ 70 29650
+ 2338 1160
+ 10525 29652
= 29653 24545
spec 20068 15059 20069
refl 29651
law 29656
subst 29654 29650 29592 29655 29657
spec 28931 15059 28932
subst 29649 29651 29593 29658 29659
= 29466 20066
= 29465 0
* 29483 0
* 29485 8
= 29664 0
+ 65 1422
+ 75 11367
= 29667 0
+ 70 1422
+ 10525 11367
= 29670 24545
refl 29669
law 29672
subst 29671 1422 15059 24382 29673
= 29667 14140
refl 29666
law 29676
subst 29675 65 70 10538 29677
subst 29668 29669 29645 29674 29678
spec 29567 0 29573
subst 29665 29666 29645 29679 29680
= 29465 70
refl 29639
law 29683
subst 29682 568 29483 29585 29684
subst 29662 29663 29645 29681 29685
refl 29640
law 29687
subst 29661 29639 29645 29686 29688
subst 29644 29646 29593 29660 29689
refl 29641
law 29691
subst 29643 29640 29593 29690 29692
+ 0 29466
= 29467 29694
+ 1294 29640
refl 29696
law 29697
subst 29695 1294 890 29530 29698
subst 29475 29641 29594 29693 29699
subst 29475 29594 29478 29638 29700
subst 29475 29478 29479 29591 29701
subst 29469 134 20 29474 29702
subst 29459 568 148 29464 29703
mp 29455 29456 29704
intro 29705
mp 29452 3270 29706
intro 29707
gen 29708
mp 137 3270 29709
intro 29710
dne 29711
mp 29448 3270 29712
intro 29713
gen 29714
mp 152 3270 29715
intro 29716
dne 29717
intro 29718
intro 29719
gen 29720
gen 29721
gen 29722
gen 29723
mp 179 29444 29724
intro 29725
+ 18051 0
= 29727 154
imp 29728 95
all 29729
imp 29730 95
+ 1297 0
= 29732 18051
imp 29733 95
all 29734
imp 29735 95
+ 18051 11
= 29737 154
spec 29734 11 3270
+ 1297 21
= 29740 7140
+ 9642 0
= 29740 29742
= 29740 0
+ 8 18082
+ 0 29745
+ 568 134
+ 9642 13767
= 0 29748
= 29748 0
+ 29483 7140
+ 29485 28831
= 29752 0
+ 0 18082
+ 8 29754
spec 35 18082 24171
+ 288 7140
+ 8 29757
+ 605 28831
+ 20 29759
= 29760 28
= 29759 0
+ 0 18051
+ 8 1297
= 29764 11
spec 6277 133 6278
refl 29763
law 29767
subst 29765 18051 18082 29766 29768
+ 612 11
+ 8 2431
= 29770 29771
all 29772
spec 37 288 3270
spec 29773 0 29774
spec 13386 133 29775
subst 29762 29763 29754 29769 29776
refl 29758
law 29778
subst 29761 29757 29754 29777 29779
+ 29485 0
+ 20 1596
= 29781 29782
spec 23874 288 23875
spec 29783 7140 29784
subst 29753 29758 29755 29780 29785
subst 29753 29755 29746 29756 29786
+ 29483 134
+ 29485 13767
= 29789 29781
refl 29788
law 29791
subst 29790 134 7140 28908 29792
+ 0 13767
= 29748 29794
refl 29747
law 29796
subst 29795 568 29483 29585 29797
subst 29750 29788 29751 29793 29798
subst 29750 29751 29746 29787 29799
subst 29749 29747 29746 29800 29797
+ 18082 16
+ 148 605
+ 29803 8417
= 29804 0
+ 0 29483
+ 133 29806
+ 8 29485
+ 148 29808
= 29809 0
+ 133 29483
+ 0 29811
+ 148 29485
+ 8 29813
= 29814 11
+ 148 28
= 29816 29397
spec 24311 8 24312
spec 29817 288 29818
refl 29812
law 29820
subst 29815 29811 29745 29819 29821
spec 18091 29483 24319
subst 29810 29812 29746 29822 29823
+ 288 16
+ 133 29825
+ 605 8417
+ 148 29827
= 29828 149
= 29827 0
+ 0 568
+ 8 9642
= 29832 11
refl 29831
law 29834
subst 29833 568 29483 29585 29835
spec 13386 8 29775
subst 29830 29831 29806 29836 29837
refl 29826
law 29839
subst 29829 29825 29806 29838 29840
+ 29803 0
+ 148 1596
= 29842 29843
= 13895 24308
all 29845
spec 26 133 3270
spec 29846 288 29847
spec 29844 16 29848
subst 29805 29826 29807 29841 29849
subst 29805 29807 29746 29824 29850
+ 18082 11
+ 29803 21
= 29853 29842
refl 29852
law 29855
subst 29854 11 16 8481 29856
+ 0 21
= 29740 29858
refl 29737
law 29860
subst 29859 18051 18082 29766 29861
subst 29744 29852 29802 29857 29862
subst 29744 29802 29746 29851 29863
subst 29744 29746 29747 29801 29864
subst 29743 134 20 29474 29865
subst 29741 568 148 29464 29866
mp 29738 29739 29867
intro 29868
mp 29736 3270 29869
intro 29870
gen 29871
mp 137 3270 29872
intro 29873
dne 29874
mp 29731 3270 29875
intro 29876
gen 29877
mp 152 3270 29878
intro 29879
dne 29880
intro 29881
intro 29882
gen 29883
gen 29884
gen 29885
gen 29886
mp 166 29726 29887
intro 29888
= 18089 20
spec 14866 11 3270
+ 288 21
= 29892 0
= 29892 16
= 0 21497
subst 29895 13767 133 3270 21615
subst 1921 133 13767 29896 7126
+ 0 28831
+ 21497 8
= 0 29899
= 29899 0
+ 21778 8
= 29902 0
+ 8 13023
spec 35 148 24171
+ 20 568
= 29906 28
spec 6307 0 6308
refl 18090
law 29909
subst 29907 149 13023 29908 29910
+ 21778 0
+ 20 1483
= 29912 29913
spec 23874 148 23875
spec 29914 0 29915
subst 29903 18090 29904 29911 29916
subst 29903 29904 29898 29905 29917
= 29899 16
spec 6307 8 6308
refl 13889
law 29921
subst 29919 13767 28831 29920 29922
subst 29901 29418 29898 29918 29923
subst 29900 13889 29898 29924 29922
+ 148 16
+ 288 8417
= 29927 0
+ 8 21497
= 29929 11
refl 29794
law 29931
subst 29930 13767 28831 29920 29932
spec 13387 0 13388
spec 24310 8 29934
subst 29928 29794 29898 29933 29935
= 29892 1483
refl 18089
law 29938
subst 29937 11 16 8481 29939
subst 29893 29926 29898 29936 29940
subst 29893 29898 13889 29925 29941
subst 29894 13767 133 29897 29942
subst 29893 134 20 29474 29943
mp 29890 29891 29944
intro 29945
mp 14868 3270 29946
intro 29947
gen 29948
mp 137 3270 29949
intro 29950
dne 29951
mp 1468 3270 29952
intro 29953
gen 29954
mp 137 3270 29955
intro 29956
dne 29957
intro 29958
intro 29959
gen 29960
gen 29961
gen 29962
mp 147 29889 29963
intro 29964
= 8604 0
spec 127 1 3270
subst 8605 8 0 3270 12941
mp 29966 29967 29968
intro 29969
intro 29970
gen 29971
gen 29972
mp 132 29965 29973
intro 29974
= 19493 214
spec 121 57 3270
= 0 9
subst 29978 214 325 19520 29215
subst 19498 325 214 29979 19495
mp 29976 29977 29980
intro 29981
gen 29982
mp 124 29975 29983
intro 29984
spec 116 0 3270
mp 6 29986 5699
intro 29987
gen 29988
mp 119 29985 29989
intro 29990
spec 111 1 3270
mp 3 29992 19503
intro 29993
gen 29994
mp 114 29991 29995
intro 29996
spec 106 1 3270
mp 52 29998 7360
intro 29999
gen 30000
mp 109 29997 30001
intro 30002
spec 101 0 3270
mp 62 30004 19437
intro 30005
gen 30006
mp 104 30003 30007
intro 30008
spec 96 57 3270
mp 59 30010 15378
intro 30011
gen 30012
mp 99 30009 30013
intro 30014
* 75 214
* 20 242
= 30016 30017
imp 90 30018
all 30019
* 65 1
* 8 51
= 30021 30022
ind 90
* 75 1
= 30025 0
= 8772 76
= 0 2939
refl 51
law 30029
subst 30028 51 1 7360 30030
refl 2939
law 30032
subst 30027 1 51 30031 30033
= 0 8772
subst 30035 2939 1 8857 30033
subst 5742 2939 30022 30034 30036
mul0 65
law 30038
subst 30026 1 30022 30037 30039
mp 30023 30024 30040
* 442 9
= 30042 0
+ 88 75
* 442 8
+ 30045 442
= 30046 0
+ 89 75
+ 26954 442
= 30049 0
+ 65 8
* 20 30051
+ 75 20
* 133 30053
= 30054 347
= 0 28805
mulS 8 0
law 30057
refl 242
law 30059
subst 30056 242 30051 30058 30060
refl 30052
law 30062
subst 30055 30051 242 30061 30063
= 0 30054
* 133 2008
+ 26954 347
= 30066 30067
spec 24720 65 24721
spec 30068 8 30069
subst 30065 30052 30048 30070 30063
subst 30050 30052 30017 30064 30071
= 30046 26117
refl 30044
law 30074
subst 30073 88 89 3270 30075
subst 30047 30048 30017 30072 30076
mulS 75 0
law 30078
subst 30043 30044 30017 30077 30079
intro 30080
gen 30081
mp 30020 30041 30082
gen 30083
gen 30084
mp 93 30015 30085
intro 30086
* 2529 8
= 30088 0
* 0 21
* 8 2529
= 30091 0
+ 1517 70
+ 10499 10525
= 30094 0
+ 76 70
+ 169 10525
= 30097 1990
spec 72 0 3270
spec 71 8 30099
refl 30096
law 30101
subst 30098 70 65 30100 30102
= 30094 28884
spec 71 20 30099
refl 30093
law 30106
subst 30104 1517 76 30105 30107
subst 30095 30096 83 30103 30108
* 8 134
+ 10499 65
= 30110 30111
spec 79 20 24017
spec 30112 8 30113
subst 30092 30093 83 30109 30114
* 2529 0
* 0 2529
= 30116 30117
spec 72 21 3270
spec 30118 0 30119
subst 30089 30090 83 30115 30120
gen 30121
gen 30122
gen 30123
mp 87 30087 30124
intro 30125
* 20 29009
+ 75 241
= 30127 30128
imp 78 30129
all 30130
* 8 2
+ 65 2939
= 30132 30133
ind 78
* 20 8604
= 30136 0
= 75 0
+ 65 1
+ 75 1
= 30140 2008
refl 30139
law 30142
subst 30141 1 2939 30036 30143
= 0 30140
add0 65
law 30146
subst 30145 30139 65 30147 30143
subst 30138 30139 30133 30144 30148
= 30136 76
refl 30132
law 30151
subst 30150 2 0 19503 30152
subst 30137 65 30133 30149 30153
mp 30134 30135 30154
* 133 29024
= 30156 0
* 20 12
* 133 29022
= 30159 0
+ 74 20
* 133 21
+ 30162 133
= 30163 0
+ 77 20
+ 442 169
+ 30166 133
= 30167 0
+ 76 20
+ 75 30169
+ 169 133
+ 442 30171
= 30172 1977
mulS 20 0
law 30174
subst 28726 241 30169 30175 28728
refl 30170
law 30177
subst 30173 30169 241 30176 30178
+ 30166 0
+ 442 1990
= 30180 30181
+ 12301 0
+ 1945 11
= 30183 30184
all 30185
spec 26 75 3270
spec 30186 76 30187
spec 30182 20 30188
subst 30168 30170 30128 30179 30189
= 30163 7140
refl 30161
law 30192
subst 30191 74 77 3270 30193
subst 30164 30165 30128 30190 30194
mulS 20 11
law 30196
subst 30160 30161 30128 30195 30197
= 30156 347
refl 30127
law 30200
subst 30199 29009 12 29027 30201
subst 30157 30158 30128 30198 30202
intro 30203
gen 30204
mp 30131 30155 30205
gen 30206
gen 30207
mp 81 30126 30208
intro 30209
= 242 27806
imp 71 30211
all 30212
= 51 54
ind 71
= 2939 0
subst 30216 1 54 14677 7360
mp 30214 30215 30217
= 28805 0
= 30053 0
+ 70 8
* 9 20
= 0 30222
spec 68 0 3270
spec 67 8 30224
refl 27806
law 30226
subst 30223 27806 30221 30225 30227
= 30053 45
refl 30051
law 30230
subst 30229 65 70 3270 30231
subst 30220 30221 27806 30228 30232
subst 30219 30051 27806 30233 30058
intro 30234
gen 30235
mp 30213 30218 30236
gen 30237
mp 73 30210 30238
intro 30239
* 9 214
+ 242 214
= 30241 30242
imp 67 30243
all 30244
+ 51 1
= 27924 30246
ind 67
= 27928 0
= 0 8843
add0 51
law 30251
refl 30246
law 30253
subst 30250 30246 51 30252 30254
subst 5742 51 30246 30255 30031
subst 30249 1 30246 30256 27932
mp 30247 30248 30257
* 189 9
= 30259 0
+ 14898 189
= 30261 0
+ 66 9
+ 75 8
+ 30264 189
= 30265 0
+ 66 8
s 30267
+ 30264 20
s 30269
= 30270 0
+ 30051 0
s 30272
+ 30053 8
s 30274
= 30275 0
+ 30051 214
+ 30053 9
= 30278 29239
refl 30277
law 30280
subst 30279 30051 242 30061 30281
= 0 30278
addS 30051 0
law 30284
subst 30283 30277 30273 30285 30281
subst 30276 30277 30242 30282 30286
= 30270 214
+ 30264 0
+ 2008 8
= 30289 30290
+ 538 0
+ 1977 8
= 30292 30293
all 30294
spec 32 65 3270
spec 30295 0 30296
spec 30291 8 30297
refl 30268
law 30299
subst 30288 30267 30272 30298 30300
subst 30271 30273 30242 30287 30301
addS 66 8
law 30303
subst 30266 30268 30242 30302 30304
= 30261 29243
subst 30306 64 66 3270 28052
subst 30262 30263 30242 30305 30307
mulS 9 0
law 30309
subst 30260 28050 30242 30308 30310
intro 30311
gen 30312
mp 30245 30258 30313
gen 30314
mp 69 30240 30315
intro 30316
* 57 214
= 30318 214
imp 62 30319
all 30320
* 57 1
= 30322 1
ind 62
mul0 57
law 30325
mp 30323 30324 30326
* 57 9
= 30328 0
+ 61 57
+ 254 57
= 30331 0
+ 61 1
s 30333
+ 254 1
s 30335
= 30336 0
subst 19513 61 0 3270 19515
= 30336 214
add0 61
law 30340
refl 30334
law 30342
subst 30339 30333 61 30341 30343
subst 30337 19483 214 30338 30344
addS 61 1
law 30346
subst 30332 30334 214 30345 30347
mulS 57 0
law 30349
subst 30329 30330 214 30348 30350
intro 30351
gen 30352
mp 30321 30327 30353
mp 63 30317 30354
intro 30355
= 23965 0
+ 51 0
+ 2939 8
= 30359 0
= 30359 16
refl 30358
law 30362
subst 30361 51 1 7360 30363
subst 30360 5 0 5699 30364
mulS 0 1
law 30366
subst 30357 30358 0 30365 30367
gen 30368
mp 60 30356 30369
intro 30370
* 1 214
= 30372 1
imp 55 30373
all 30374
* 1 1
= 30376 1
ind 55
mul0 1
law 30379
mp 30377 30378 30380
* 1 9
= 30382 0
+ 54 1
+ 12252 1
= 30385 0
add0 54
law 30387
subst 30386 54 1 3270 30388
mulS 1 0
law 30390
subst 30383 30384 1 30389 30391
intro 30392
gen 30393
mp 30375 30381 30394
mp 56 30371 30395
intro 30396
gen 7360
mp 53 30397 30398
intro 30399
= 134 28
imp 30401 14723
= 149 11
imp 30403 7604
all 30404
spec 43 20 3270
spec 30405 8 30406
spec 30402 0 30407
= 156 0
= 13395 0
spec 17 8 19494
subst 30410 16 11 30411 3270
subst 30409 45 11 30412 13429
mp 39 30408 30413
intro 30414
gen 30415
gen 30416
gen 30417
mp 50 30400 30418
intro 30419
+ 20 214
= 30421 29009
imp 30422 40
imp 41 30423
all 30424
= 8604 2
imp 30426 125
ind 41
subst 8605 2 0 19503 3270
subst 1961 8604 0 30429 29255
intro 30430
mp 30427 30428 30431
= 29291 12
inj 28 11
law 30434
+ 133 9
= 30436 0
subst 30437 29009 12 29027 3270
= 0 30436
addS 20 0
law 30440
refl 30421
law 30442
subst 30439 30421 29291 30441 30443
subst 29294 30421 12 30438 30444
mp 30433 30435 30445
mp 39 3270 30446
intro 30447
intro 30448
gen 30449
mp 30425 30432 30450
gen 30451
gen 30452
mp 44 30420 30453
intro 30454
+ 133 21
= 30456 0
+ 2529 8
= 30458 0
= 8441 24572
spec 23874 20 23875
spec 30460 0 30461
= 30458 16
spec 7141 8 7142
refl 22
law 30465
subst 30463 21 8417 30464 30466
subst 30459 8418 34 30462 30467
= 0 30458
= 8446 24571
spec 18106 8 18107
spec 30470 0 30471
subst 30469 22 23 30472 30466
subst 30457 22 34 30468 30473
gen 30474
gen 30475
gen 30476
mp 38 30455 30477
intro 30478
+ 20 16
+ 156 20
= 0 30481
spec 18106 0 18107
spec 23873 8 30483
refl 29
law 30485
subst 30482 29 30480 30484 30486
= 30456 134
refl 23
law 30489
subst 30488 11 16 8481 30490
subst 30457 30480 29 30487 30491
subst 30459 23 29 30492 30472
gen 30493
gen 30494
gen 30495
mp 33 30479 30496
intro 30497
+ 21 214
+ 20 29009
= 30499 30500
imp 24 30501
all 30502
+ 11 1
+ 8 2
= 30504 30505
ind 24
+ 21 1
= 30508 0
= 0 8604
refl 2
law 30511
subst 30510 2 0 19503 30512
subst 8613 0 2 30513 8483
add0 11
law 30515
subst 30509 11 30505 30514 30516
mp 30506 30507 30517
+ 2529 9
= 30519 0
s 22
s 30458
= 30522 0
s 23
s 30456
= 30525 0
+ 20 12
+ 133 29022
= 30528 134
refl 30527
law 30530
subst 30529 12 29009 29030 30531
= 0 30528
addS 20 11
law 30534
subst 30533 30527 30524 30535 30531
subst 30526 30527 30500 30532 30536
= 30522 214
refl 30521
law 30539
subst 30538 22 23 3270 30540
subst 30523 30524 30500 30537 30541
addS 21 0
law 30543
subst 30520 30521 30500 30542 30544
intro 30545
gen 30546
mp 30503 30518 30547
gen 30548
gen 30549
mp 27 30498 30550
intro 30551
= 29009 26300
imp 17 30553
all 30554
= 2 5
ind 17
subst 29966 0 5 5702 19503
mp 30556 30557 30558
s 16
= 0 26303
spec 14 0 3270
spec 13 8 30562
subst 30561 26300 30560 30563 26348
= 29022 214
refl 12
law 30566
subst 30565 11 16 3270 30567
subst 29023 30560 26300 30564 30568
subst 29251 12 26300 30569 29027
intro 30570
gen 30571
mp 30555 30559 30572
gen 30573
mp 19 30552 30574
intro 30575
+ 9 214
s 29009
= 30577 30578
imp 13 30579
all 30580
+ 214 1
= 30582 19499
ind 13
+ 9 1
= 30585 0
subst 29196 0 2 30513 29215
add0 214
law 30588
subst 30586 214 19499 30587 30589
mp 30583 30584 30590
+ 189 9
= 30592 0
s 10
s 26306
= 30595 0
s 12
s 29022
= 30598 214
refl 30597
law 30600
subst 30599 12 29009 29030 30601
= 30595 214
refl 30594
law 30604
subst 30603 10 12 3270 30605
subst 30596 30597 30578 30602 30606
addS 9 0
law 30608
subst 30593 30594 30578 30607 30609
intro 30610
gen 30611
mp 30581 30591 30612
gen 30613
mp 15 30576 30614
intro 30615
+ 1 214
= 30617 214
imp 6 30618
all 30619
= 8852 1
ind 6
mp 30621 30622 8854
+ 1 9
= 30624 0
s 5
s 5106
= 30627 214
refl 30626
law 30629
subst 30628 5 0 3270 30630
addS 1 0
law 30632
subst 30625 30626 214 30631 30633
intro 30634
gen 30635
mp 30620 30623 30636
mp 7 30616 30637
intro 30638
gen 19503
mp 4 30639 30640"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n1)))) → False)) → False) → ((∀ n8 : Nat, ((((((∀ n9 : Nat, (((n1 + n9) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → (((((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n3) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n1)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n9 * n8) = n0) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n9 : Nat, (((n1 * n9) = n8) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n1)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n4) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n4) → False)) → False) → ((((n4 * n5) + n8) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n2) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n2)))) → False)) → False) → ((∀ n8 : Nat, ((((((∀ n9 : Nat, (((n2 + n9) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n0 = 0) → (n6 = 0)) → (((((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n2)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n9 * n8) = n0) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n2) → False)) → False) → (((n0 = 0) → False) → (((∀ n9 : Nat, (((n2 * n9) = n8) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n2) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n2)))) → False)) → False) → False) → (n6 = 0)) → False)) → False) → ((((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n2) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n2)))) → False)) → False) → ((∀ n8 : Nat, ((((((∀ n9 : Nat, (((n2 + n9) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → (((((n5 = 0) → (n7 = 0)) → (((((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n7) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n2)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n7) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n9 * n8) = n5) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n2) → False)) → False) → (((n5 = 0) → False) → (((∀ n9 : Nat, (((n2 * n9) = n8) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n2) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n2)))) → False)) → False) → False) → (n7 = 0)) → False)) → False) → ((((n2 = n1) → (n7 = 0)) → ((((n2 = n1) → False) → (n7 = n6)) → False)) → False)))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n1)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n1))))) → (∃ n8 : Nat, (((∃ n9 : Nat, ((n1 + n9) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n3)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n1)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n1))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n9)))))))) ∧ ((n9 * n8) = n0))) ∧ ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n1)) → (((n0 = 0) → False) → ((∃ n9 : Nat, ((n1 * n9) = n8)) → False)))))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n1)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n1))))) → False) → (n3 = 0))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n4)))))))) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n4)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n4)) ∧ (((n4 * n5) + n8) = n0))))) → (((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n2)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n2)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n2))))) → (∃ n8 : Nat, (((∃ n9 : Nat, ((n2 + n9) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n0 = 0) → (n6 = 0)) ∧ ((∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n2)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n2))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ ((n9 * n8) = n0))) ∧ ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n2)) → (((n0 = 0) → False) → ((∃ n9 : Nat, ((n2 * n9) = n8)) → False)))))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n2)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n2)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n2))))) → False) → (n6 = 0))) → (((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n2)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n2)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n2))))) → (∃ n8 : Nat, (((∃ n9 : Nat, ((n2 + n9) = (Nat.succ 0))) → (n7 = 0)) ∧ (((n5 = 0) → (n7 = 0)) ∧ ((∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n7)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n2)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n2))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n7) * n11))) + n9)))))))) ∧ ((n9 * n8) = n5))) ∧ ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n2)) → (((n5 = 0) → False) → ((∃ n9 : Nat, ((n2 * n9) = n8)) → False)))))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n2)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n2)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n2))))) → False) → (n7 = 0))) → (((n2 = n1) → (n7 = 0)) ∧ (((n2 = n1) → False) → (n7 = n6))))))))))))))))) :=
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
