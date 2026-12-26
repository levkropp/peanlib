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
= 4 39
imp 108 9
all 109
imp 110 9
* 5 3
v n5
= 112 113
imp 114 9
all 115
imp 116 9
= 3 1
imp 118 9
= 3 39
imp 119 120
imp 117 121
all 122
imp 123 9
imp 111 124
imp 125 9
= 32 2
imp 127 9
v n9
= 24 129
imp 130 9
all 131
imp 132 9
* 5 2
s 134
+ 135 3
= 136 55
imp 137 9
all 138
imp 139 9
+ 60 134
= 39 141
imp 142 9
all 143
imp 144 9
imp 145 9
imp 140 146
imp 147 9
imp 48 148
imp 133 149
all 150
all 151
s 113
+ 153 3
s 49
* 155 5
s 156
= 154 157
imp 158 9
all 159
imp 160 9
* 3 157
+ 162 113
= 13 163
imp 164 9
all 165
imp 166 9
imp 167 9
imp 161 168
imp 169 9
imp 170 9
imp 152 171
imp 172 9
imp 173 9
imp 22 174
imp 175 9
imp 176 9
all 177
imp 178 9
imp 179 9
all 180
imp 181 9
= 24 49
imp 183 9
all 184
imp 185 9
v n10
* 5 187
s 188
+ 189 3
= 190 55
imp 191 9
all 192
imp 193 9
+ 60 188
= 39 195
imp 196 9
all 197
imp 198 9
imp 199 9
imp 194 200
imp 201 9
imp 48 202
imp 186 203
all 204
all 205
+ 75 3
* 153 5
s 208
= 207 209
imp 210 9
all 211
imp 212 9
* 3 209
+ 214 39
= 13 215
imp 216 9
all 217
imp 218 9
imp 219 9
imp 213 220
imp 221 9
imp 222 9
imp 206 223
imp 224 9
imp 225 9
imp 22 226
imp 227 9
imp 228 9
all 229
imp 230 9
imp 231 9
all 232
imp 233 9
* 39 3
+ 13 1
= 235 236
imp 237 9
all 238
imp 239 9
s 129
= 24 241
imp 242 9
all 243
imp 244 9
imp 245 149
all 246
all 247
s 155
* 249 5
s 250
= 74 251
imp 252 9
all 253
imp 254 9
* 3 251
+ 256 32
= 13 257
imp 258 9
all 259
imp 260 9
imp 261 9
imp 255 262
imp 263 9
imp 264 9
imp 248 265
imp 266 9
imp 267 9
imp 22 268
imp 269 9
imp 270 9
all 271
imp 272 9
imp 273 9
all 274
imp 275 9
* 3 5
+ 277 1
= 39 278
imp 279 9
all 280
imp 281 9
imp 276 282
imp 240 283
imp 234 284
imp 182 285
imp 128 286
imp 126 287
all 288
all 289
all 290
all 291
all 292
all 293
imp 294 9
imp 107 295
imp 296 9
= 4 113
imp 298 9
all 299
imp 300 9
imp 186 149
all 302
all 303
imp 304 223
imp 305 9
imp 306 9
imp 22 307
imp 308 9
imp 309 9
all 310
imp 311 9
imp 312 9
all 313
imp 314 9
s 241
= 24 316
imp 317 9
all 318
imp 319 9
imp 320 149
all 321
all 322
s 249
* 324 5
s 325
= 74 326
imp 327 9
all 328
imp 329 9
* 3 326
+ 331 32
= 13 332
imp 333 9
all 334
imp 335 9
imp 336 9
imp 330 337
imp 338 9
imp 339 9
imp 323 340
imp 341 9
imp 342 9
imp 22 343
imp 344 9
imp 345 9
all 346
imp 347 9
imp 348 9
all 349
imp 350 9
imp 351 282
imp 240 352
imp 315 353
imp 182 354
imp 126 355
imp 301 356
all 357
all 358
all 359
all 360
all 361
imp 297 362"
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
= 55 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
s 51
+ 226 1
* 51 5
s 228
= 227 229
imp 230 89
all 231
imp 232 89
* 1 229
+ 234 51
= 17 235
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 179 0
imp 243 89
all 244
imp 245 89
* 178 122
s 247
= 7 248
imp 249 89
all 250
imp 251 89
* 1 248
+ 253 5
= 137 254
imp 255 89
all 256
imp 257 89
imp 258 89
imp 252 259
imp 260 89
v n5
* 5 262
s 263
+ 264 1
s 178
* 266 122
s 267
= 265 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 263
= 137 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
imp 261 281
imp 246 282
all 283
all 284
imp 242 89
imp 285 286
imp 287 89
imp 288 89
imp 242 289
imp 290 89
imp 291 89
all 292
imp 293 89
imp 294 89
all 295
imp 296 89
all 297
+ 51 1
= 299 6
imp 300 89
all 301
imp 302 89
all 303
= 299 17
imp 305 89
all 306
imp 307 89
= 299 5
imp 309 89
all 310
imp 311 89
= 299 69
imp 313 89
all 314
imp 315 89
imp 312 316
imp 308 317
all 318
all 319
* 122 1
= 321 17
imp 322 89
all 323
imp 324 89
= 321 69
imp 326 89
all 327
imp 328 89
imp 325 329
all 330
all 331
all 332
imp 183 118
all 334
all 335
= 25 69
imp 337 89
all 338
imp 339 89
imp 312 340
all 341
all 342
= 8 122
imp 344 89
all 345
imp 346 89
= 59 17
imp 348 89
all 349
imp 350 89
imp 347 351
imp 312 352
all 353
imp 131 89
imp 354 355
imp 356 89
imp 357 89
imp 312 358
imp 359 89
imp 360 89
all 361
imp 362 89
all 363
all 364
s 122
= 7 366
imp 367 89
all 368
imp 369 89
* 366 1
+ 371 5
= 372 17
imp 373 89
all 374
imp 375 89
imp 376 89
imp 370 377
imp 378 89
imp 379 89
all 380
imp 381 89
all 382
all 383
* 248 1
+ 385 5
= 386 137
imp 387 89
all 388
imp 389 89
imp 390 89
imp 252 391
imp 392 89
imp 393 261
all 394
all 395
all 396
all 397
imp 261 89
all 399
imp 400 89
all 401
all 402
all 403
imp 312 207
all 405
* 5 5
* 5 407
s 408
= 58 409
imp 410 89
all 411
imp 412 89
imp 312 413
all 414
* 122 17
* 416 59
* 158 70
= 417 418
all 419
all 420
all 421
all 422
= 299 137
imp 424 89
all 425
imp 426 89
= 8 137
imp 428 89
all 429
imp 430 89
= 59 262
imp 432 89
all 433
imp 434 89
imp 431 435
imp 312 436
all 437
= 25 122
imp 439 89
all 440
imp 441 89
= 7 17
imp 443 89
all 444
imp 445 89
* 178 262
s 447
* 448 5
* 366 262
s 450
* 451 1
s 452
= 449 453
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 446 460
imp 442 461
imp 438 462
imp 427 463
all 464
all 465
all 466
all 467
s 70
* 5 469
+ 470 1
* 17 471
s 472
s 69
* 474 469
= 473 475
all 476
all 477
all 478
= 59 122
imp 480 89
all 481
imp 482 89
imp 214 483
imp 312 484
all 485
= 7 122
imp 487 89
all 488
imp 489 89
* 6 137
s 491
* 492 1
* 366 137
s 494
* 495 17
s 496
= 493 497
imp 498 89
all 499
imp 500 89
imp 490 501
all 502
imp 503 89
all 504
imp 505 89
imp 486 506
imp 308 507
all 508
all 509
s 371
+ 416 5
* 511 512
+ 17 513
* 1 512
+ 515 17
* 516 366
+ 517 5
= 514 518
all 519
all 520
all 521
all 522
= 179 495
imp 524 89
all 525
imp 526 89
* 1 495
+ 528 17
= 262 529
imp 530 89
all 531
imp 532 89
imp 533 89
imp 527 534
imp 535 89
* 495 1
= 537 5
imp 538 89
all 539
imp 540 89
+ 262 5
= 542 529
imp 543 89
all 544
imp 545 89
imp 546 89
imp 527 547
imp 548 89
imp 541 549
imp 536 550
all 551
all 552
all 553
all 554
all 555
= 299 122
imp 557 89
all 558
imp 559 89
= 59 137
imp 561 89
all 562
imp 563 89
imp 347 564
imp 312 565
all 566
= 5 529
imp 568 89
all 569
imp 570 89
imp 571 89
imp 527 572
imp 573 89
= 179 262
imp 575 89
all 576
imp 577 89
v n6
* 178 579
s 580
= 7 581
imp 582 89
all 583
imp 584 89
v n7
* 1 581
+ 587 5
= 586 588
imp 589 89
all 590
imp 591 89
imp 592 89
imp 585 593
imp 594 89
= 122 588
imp 596 89
all 597
imp 598 89
imp 599 89
imp 585 600
imp 601 89
imp 595 602
imp 578 603
all 604
all 605
imp 606 89
imp 574 607
imp 608 89
imp 609 89
all 610
imp 611 89
imp 347 612
imp 567 613
imp 560 614
all 615
all 616
all 617
all 618
imp 261 431
all 620
all 621
all 622
all 623
imp 210 446
all 625
all 626
s 137
+ 628 1
s 262
= 629 630
imp 631 89
all 632
imp 633 89
* 628 5
+ 635 122
= 636 262
* 628 1
+ 638 17
= 639 262
imp 640 214
imp 637 641
imp 634 642
all 643
all 644
all 645
all 646
all 647
all 648
= 179 366
imp 650 89
all 651
imp 652 89
+ 371 17
= 654 137
imp 655 89
all 656
imp 657 89
imp 658 89
imp 653 659
imp 660 89
= 372 137
imp 662 89
all 663
imp 664 89
imp 665 89
imp 370 666
imp 667 89
imp 668 114
imp 661 669
all 670
all 671
all 672
all 673
imp 261 393
all 675
all 676
all 677
all 678
= 7 495
imp 680 89
all 681
imp 682 89
+ 528 5
= 262 684
imp 685 89
all 686
imp 687 89
imp 688 89
imp 683 689
imp 690 89
imp 691 114
imp 536 692
all 693
all 694
all 695
all 696
all 697
= 138 5
imp 699 89
all 700
imp 701 89
* 178 137
s 703
= 7 704
imp 705 89
all 706
imp 707 89
* 1 704
+ 709 5
= 122 710
imp 711 89
all 712
imp 713 89
imp 714 89
imp 708 715
imp 716 89
imp 595 717
imp 578 718
all 719
all 720
imp 721 89
all 722
imp 723 89
imp 702 724
imp 354 725
imp 312 726
all 727
all 728
all 729
all 730
+ 366 1
s 635
= 732 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 122
= 17 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
= 179 579
imp 747 89
all 748
imp 749 89
* 178 586
s 751
= 7 752
imp 753 89
all 754
imp 755 89
v n8
* 1 752
+ 758 5
= 757 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 756 764
imp 765 89
imp 766 261
imp 750 767
all 768
all 769
imp 770 89
imp 746 771
imp 772 89
imp 773 89
all 774
imp 775 89
imp 776 89
all 777
imp 778 89
all 779
all 780
all 781
all 782
* 178 757
s 784
= 7 785
imp 786 89
all 787
imp 788 89
v n9
* 1 785
+ 791 5
= 790 792
imp 793 89
all 794
imp 795 89
imp 796 89
imp 789 797
imp 798 89
imp 799 595
imp 578 800
all 801
all 802
= 179 122
imp 804 89
all 805
imp 806 89
= 262 710
imp 808 89
all 809
imp 810 89
imp 811 89
imp 708 812
imp 813 89
imp 814 595
imp 807 815
imp 803 816
all 817
all 818
all 819
all 820
all 821
all 822
all 823
* 5 586
s 825
+ 826 1
= 827 268
imp 828 89
all 829
imp 830 89
+ 273 825
= 137 832
imp 833 89
all 834
imp 835 89
imp 836 89
imp 831 837
imp 838 89
imp 261 839
imp 750 840
all 841
all 842
imp 746 89
imp 843 844
imp 845 89
imp 846 89
imp 242 847
imp 848 89
imp 849 89
all 850
imp 851 89
imp 852 89
all 853
imp 854 89
s 579
= 179 856
imp 857 89
all 858
imp 859 89
imp 860 840
all 861
all 862
* 122 262
s 864
+ 865 1
s 628
* 867 5
s 868
= 866 869
imp 870 89
all 871
imp 872 89
* 1 869
+ 874 864
= 17 875
imp 876 89
all 877
imp 878 89
imp 879 89
imp 873 880
imp 881 89
imp 882 89
imp 863 883
imp 884 89
imp 885 89
imp 242 886
imp 887 89
imp 888 89
all 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 855 894
all 895
all 896
all 897
imp 855 89
all 899
imp 900 89
all 901
all 902
* 262 5
+ 143 904
+ 122 17
* 262 1
+ 906 907
= 905 908
imp 909 89
all 910
imp 911 89
imp 912 89
all 913
imp 914 89
+ 137 904
+ 122 907
= 916 917
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 915 924
all 925
all 926
all 927
all 928
+ 122 904
+ 17 907
= 930 931
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
= 916 931
imp 939 89
all 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 938 945
imp 924 946
all 947
all 948
all 949
all 950
= 70 5
imp 952 89
all 953
imp 954 89
+ 17 158
+ 0 321
= 956 957
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 955 964
all 965
all 966
* 137 5
+ 122 968
* 137 1
+ 17 970
= 969 971
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
+ 17 968
+ 122 970
= 979 980
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 978 987
all 988
all 989
all 990
* 407 407
+ 992 51
= 70 993
imp 994 89
all 995
imp 996 89
* 17 17
+ 998 968
+ 226 970
= 999 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 997 1010
imp 312 1011
all 1012
all 1013
* 5 579
s 1015
+ 1016 1
= 1017 268
imp 1018 89
all 1019
imp 1020 89
+ 273 1015
= 137 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1021 1027
imp 1028 89
imp 261 1029
imp 246 1030
all 1031
all 1032
= 732 229
imp 1034 89
all 1035
imp 1036 89
+ 234 122
= 17 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1037 1043
imp 1044 89
imp 1045 89
imp 1033 1046
imp 1047 89
imp 1048 89
imp 242 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
= 1 51
imp 1057 1058
all 1059
all 1060
= 732 869
imp 1062 89
all 1063
imp 1064 89
+ 874 122
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1065 1071
imp 1072 89
imp 1073 89
imp 863 1074
imp 1075 89
imp 1076 89
imp 242 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
= 179 586
imp 1086 89
all 1087
imp 1088 89
* 5 757
s 1090
+ 1091 1
= 1092 268
imp 1093 89
all 1094
imp 1095 89
+ 273 1090
= 137 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1096 1102
imp 1103 89
imp 261 1104
imp 1089 1105
all 1106
all 1107
* 630 5
s 1109
= 732 1110
imp 1111 89
all 1112
imp 1113 89
* 1 1110
+ 1115 122
= 17 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1114 1121
imp 1122 89
imp 1123 89
imp 1108 1124
imp 1125 89
imp 1126 89
imp 242 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
* 1 122
= 5 1136
imp 1137 89
imp 1135 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1085 1143
all 1144
all 1145
all 1146
imp 855 312
all 1148
all 1149
imp 312 1150
all 1151
= 629 1110
imp 1153 89
all 1154
imp 1155 89
+ 1115 137
= 17 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
imp 1156 1162
imp 1163 89
imp 1164 89
imp 1108 1165
imp 1166 89
imp 1167 89
imp 242 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1135 114
imp 1176 1177
all 1178
all 1179
all 1180
all 1181
* 5 790
s 1183
+ 1184 1
= 1185 268
imp 1186 89
all 1187
imp 1188 89
+ 273 1183
= 137 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1189 1195
imp 1196 89
imp 261 1197
imp 750 1198
all 1199
all 1200
imp 1201 844
imp 1202 89
imp 1203 89
imp 242 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
+ 757 579
= 179 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 1198
all 1218
all 1219
* 262 122
s 1221
+ 1222 1
+ 579 137
s 1224
* 1225 5
s 1226
= 1223 1227
imp 1228 89
all 1229
imp 1230 89
* 1 1227
+ 1232 1221
= 17 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1231 1238
imp 1239 89
imp 1240 89
imp 1220 1241
imp 1242 89
imp 1243 89
imp 242 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1212 1252
all 1253
all 1254
imp 855 1255
all 1256
all 1257
all 1258
imp 202 118
imp 955 1260
all 1261
all 1262
= 48 5
imp 1264 89
all 1265
imp 1266 89
imp 1267 201
all 1268
imp 351 114
imp 955 1270
all 1271
all 1272
= 59 51
imp 1274 89
all 1275
imp 1276 89
imp 1277 1058
all 1278
= 8 0
imp 1280 89
all 1281
imp 1282 89
imp 1283 201
all 1284
= 321 18
imp 1286 89
all 1287
imp 1288 89
= 321 5
imp 1290 89
all 1291
imp 1292 89
imp 1289 1293
imp 325 1294
all 1295
all 1296
all 1297
= 179 757
imp 1299 89
all 1300
imp 1301 89
imp 1302 1198
all 1303
all 1304
* 856 5
s 1306
= 629 1307
imp 1308 89
all 1309
imp 1310 89
* 1 1307
+ 1312 137
= 17 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
imp 1311 1318
imp 1319 89
imp 1320 89
imp 1305 1321
imp 1322 89
imp 1323 89
imp 242 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1089 1198
all 1333
all 1334
imp 1335 1124
imp 1336 89
imp 1337 89
imp 242 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 955
imp 1332 1347
imp 142 1348
all 1349
all 1350
all 1351
all 1352
all 1353
= 179 51
imp 1355 89
all 1356
imp 1357 89
imp 1358 282
all 1359
all 1360
* 226 5
s 1362
= 732 1363
imp 1364 89
all 1365
imp 1366 89
* 1 1363
+ 1368 122
= 17 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1367 1374
imp 1375 89
imp 1376 89
imp 1361 1377
imp 1378 89
imp 1379 89
imp 242 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
all 1388
* 5 226
s 1390
+ 1391 1
= 1392 268
imp 1393 89
all 1394
imp 1395 89
+ 273 1390
= 137 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1396 1402
imp 1403 89
imp 261 1404
imp 1089 1405
all 1406
all 1407
imp 1408 1165
imp 1409 89
imp 1410 89
imp 242 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 750 1405
all 1420
all 1421
imp 1422 844
imp 1423 89
imp 1424 89
imp 242 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
+ 5 51
= 970 1434
imp 1435 89
all 1436
imp 1437 89
= 122 226
imp 1439 89
imp 1438 1440
imp 1433 1441
imp 1419 1442
all 1443
all 1444
all 1445
all 1446
* 757 579
= 179 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 1198
all 1453
all 1454
* 579 137
s 1456
* 1457 5
s 1458
= 732 1459
imp 1460 89
all 1461
imp 1462 89
* 1 1459
+ 1464 122
= 17 1465
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1463 1470
imp 1471 89
imp 1472 89
imp 1455 1473
imp 1474 89
imp 1475 89
imp 242 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 855 1484
all 1485
all 1486
imp 855 1487
all 1488
all 1489
all 1490
= 179 226
imp 1492 89
all 1493
imp 1494 89
imp 1495 282
all 1496
all 1497
* 122 122
s 1499
+ 1500 1
s 226
* 1502 5
s 1503
= 1501 1504
imp 1505 89
all 1506
imp 1507 89
* 1 1504
+ 1509 1499
= 17 1510
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
imp 1508 1515
imp 1516 89
imp 1517 89
imp 1498 1518
imp 1519 89
imp 1520 89
imp 242 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
all 1529
imp 1289 325
imp 1293 1531
all 1532
all 1533
all 1534
imp 964 955
all 1536
all 1537
imp 924 915
all 1539
all 1540
all 1541
all 1542
+ 17 321
= 956 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
all 1551
all 1552
+ 156 904
+ 416 907
= 1554 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 924 1562
all 1563
all 1564
all 1565
all 1566
* 17 137
+ 1568 904
* 17 122
+ 1570 907
= 1569 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 924 1578
all 1579
all 1580
all 1581
all 1582
* 579 5
+ 262 1584
* 579 1
+ 137 1586
= 1585 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
+ 122 1584
+ 17 1586
= 1595 1596
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
+ 1221 1584
+ 156 1586
= 1604 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1603 1612
imp 1594 1613
all 1614
all 1615
all 1616
all 1617
all 1618
imp 1335 1165
imp 1620 89
imp 1621 89
imp 242 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
* 586 5
+ 122 1631
* 586 1
+ 17 1633
= 1632 1634
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1135 1641
imp 1630 1642
all 1643
all 1644
all 1645
imp 978 1646
all 1647
all 1648
all 1649
= 227 262
imp 1651 89
all 1652
hyp
* 1 17
+ 1655 51
= 262 1656
imp 1657 89
all 1658
imp 1659 89
imp 1433 89
all 1661
imp 1662 89
spec 902 226 1654
spec 1663 1 1664
+ 1136 51
= 579 1666
imp 1667 89
all 1668
imp 1669 89
* 1 137
+ 1671 51
= 586 1672
imp 1673 89
all 1674
imp 1675 89
* 790 5
+ 998 1677
* 790 1
+ 226 1679
= 1678 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
all 1688
= 1633 993
imp 1690 89
all 1691
imp 1692 89
* 757 1
= 1694 993
imp 1695 89
all 1696
imp 1697 89
v n10
* 1699 5
+ 998 1700
* 1699 1
+ 226 1702
= 1701 1703
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1698 1713
imp 312 1714
spec 1013 579 1654
spec 1715 1 1716
imp 1408 1124
imp 1718 89
imp 1719 89
imp 242 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 312
imp 1433 312
all 1730
= 299 226
imp 1732 89
all 1733
imp 1734 89
spec 1151 226 1654
spec 303 51 1654
mp 1735 1736 1737
spec 1731 5 1738
spec 1729 1 1739
mp 1433 1740 1654
mp 312 1717 1741
= 1694 1434
imp 1743 89
all 1744
imp 1745 89
* 1 1
* 1747 1747
= 179 1699
imp 1749 89
all 1750
imp 1751 89
imp 1752 1405
all 1753
all 1754
* 1499 1499
s 1756
+ 1757 1
s 757
* 1759 5
s 1760
= 1758 1761
imp 1762 89
all 1763
imp 1764 89
* 1 1761
+ 1766 1756
= 17 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 1765 1772
imp 1773 89
imp 1774 89
imp 1755 1775
imp 1776 89
imp 1777 89
imp 242 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
s 586
+ 1787 1
= 1788 1761
imp 1789 89
all 1790
imp 1791 89
+ 1766 586
= 17 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1792 1798
imp 1799 89
imp 1800 89
imp 1755 1801
imp 1802 89
imp 1803 89
imp 242 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
v n11
= 179 1813
imp 1814 89
all 1815
imp 1816 89
imp 1817 1405
all 1818
all 1819
+ 1759 1
s 790
* 1822 5
s 1823
= 1821 1824
imp 1825 89
all 1826
imp 1827 89
* 1 1824
+ 1829 757
= 17 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1828 1835
imp 1836 89
imp 1837 89
imp 1820 1838
imp 1839 89
imp 1840 89
imp 242 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
= 732 1824
imp 1850 89
all 1851
imp 1852 89
+ 1829 122
= 17 1854
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
imp 1853 1859
imp 1860 89
imp 1861 89
imp 1820 1862
imp 1863 89
imp 1864 89
imp 242 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
= 262 1
imp 1873 1874
imp 1849 1875
v n12
= 179 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 1405
all 1882
all 1883
s 1699
* 1885 5
s 1886
= 629 1887
imp 1888 89
all 1889
imp 1890 89
* 1 1887
+ 1892 137
= 17 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1891 1898
imp 1899 89
imp 1900 89
imp 1884 1901
imp 1902 89
imp 1903 89
imp 242 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
= 732 1887
imp 1913 89
all 1914
imp 1915 89
+ 1892 122
= 17 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1916 1922
imp 1923 89
imp 1924 89
imp 1884 1925
imp 1926 89
imp 1927 89
imp 242 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 114
imp 1912 1937
all 1938
imp 1728 114
imp 1419 1940
all 1941
all 1942
spec 1181 226 1654
spec 1943 262 1944
spec 1939 137 1945
spec 1876 1748 1946
mp 1812 1947 1654
imp 578 1405
all 1949
all 1950
* 137 137
* 1952 1952
s 1953
+ 1954 1
* 366 5
s 1956
= 1955 1957
imp 1958 89
all 1959
imp 1960 89
* 1 1957
+ 1962 1953
= 17 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1961 1968
imp 1969 89
imp 1970 89
imp 1951 1971
imp 1972 89
imp 1973 89
imp 242 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
+ 5 5
+ 1983 1983
+ 17 17
+ 1985 1985
= 1986 1
* 1390 226
= 1 579
* 137 226
* 1990 226
s 1991
+ 1992 1
= 1993 1887
imp 1994 89
all 1995
imp 1996 89
+ 1892 1991
= 17 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1997 2003
imp 2004 89
imp 2005 89
imp 1884 2006
imp 2007 89
imp 2008 89
imp 242 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
= 1821 1887
imp 2018 89
all 2019
imp 2020 89
+ 1892 757
= 17 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2021 2027
imp 2028 89
imp 2029 89
imp 1884 2030
imp 2031 89
imp 2032 89
imp 242 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
v n13
= 179 2042
imp 2043 89
all 2044
imp 2045 89
imp 2046 1405
all 2047
all 2048
+ 1822 1
s 1813
* 2051 5
s 2052
= 2050 2053
imp 2054 89
all 2055
imp 2056 89
* 1 2053
+ 2058 790
= 17 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2057 2064
imp 2065 89
imp 2066 89
imp 2049 2067
imp 2068 89
imp 2069 89
imp 242 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
= 732 2053
imp 2079 89
all 2080
imp 2081 89
+ 2058 122
= 17 2083
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 2082 2088
imp 2089 89
imp 2090 89
imp 2049 2091
imp 2092 89
imp 2093 89
imp 242 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
= 579 1
imp 2102 2103
imp 2078 2104
v n14
= 179 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 1405
all 2111
all 2112
s 1877
* 2114 5
s 2115
= 629 2116
imp 2117 89
all 2118
imp 2119 89
* 1 2116
+ 2121 137
= 17 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 2120 2127
imp 2128 89
imp 2129 89
imp 2113 2130
imp 2131 89
imp 2132 89
imp 242 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
= 732 2116
imp 2142 89
all 2143
imp 2144 89
+ 2121 122
= 17 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2145 2151
imp 2152 89
imp 2153 89
imp 2113 2154
imp 2155 89
imp 2156 89
imp 242 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 114
imp 2141 2166
all 2167
spec 1943 586 1944
spec 2168 262 2169
spec 2105 1988 2170
mp 2041 2171 1654
* 262 226
* 2173 226
s 2174
+ 2175 1
= 2176 1957
imp 2177 89
all 2178
imp 2179 89
+ 1962 2174
= 17 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2180 2186
imp 2187 89
imp 2188 89
imp 1951 2189
imp 2190 89
imp 2191 89
imp 242 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
s 366
= 2201 1
+ 226 17
+ 51 17
+ 51 2204
+ 226 122
= 1 2206
= 2206 1
+ 51 51
+ 2209 17
+ 2209 1
+ 51 299
= 2211 2212
+ 51 5
+ 2214 1
+ 51 8
= 2215 2216
all 2217
spec 23 51 1654
spec 2218 51 2219
spec 2213 17 2220
+ 1 122
= 2206 2222
= 1 2209
= 2209 1
+ 51 0
s 2226
= 2227 203
add0 51
law 2229
refl 2227
law 2231
subst 2228 2226 51 2230 2232
addS 51 0
law 2234
subst 2225 2227 226 2233 2235
refl 2209
law 2237
subst 2224 2209 226 2236 2238
refl 2203
law 2240
subst 2223 226 2209 2239 2241
subst 2208 2210 2205 2221 2242
subst 2207 2203 2205 2243 2241
+ 2204 51
+ 51 122
+ 2246 51
= 2247 1
+ 17 51
+ 51 2249
+ 122 51
+ 51 2251
= 2252 299
= 123 2222
spec 15 17 1654
spec 2254 51 2255
refl 2250
law 2257
subst 2253 2249 2204 2256 2258
+ 2246 1
+ 51 123
= 2260 2261
spec 2218 17 2219
spec 2262 51 2263
subst 2248 2250 2205 2259 2264
s 2204
= 1 2247
+ 2204 0
s 2268
+ 2246 0
s 2270
= 2271 203
add0 2204
law 2273
refl 2269
law 2275
subst 2272 2268 2204 2274 2276
addS 2204 0
law 2278
subst 2248 2269 2266 2277 2279
refl 2245
law 2281
subst 2267 2245 2266 2280 2282
= 2201 203
= 366 1
= 1 2251
= 2251 1
+ 17 0
s 2288
+ 122 0
s 2290
= 2291 203
add0 17
law 2293
refl 2289
law 2295
subst 2292 2288 17 2294 2296
addS 17 0
law 2298
subst 2287 2289 178 2297 2299
refl 2249
law 2301
subst 2286 2249 178 2300 2302
subst 2285 2249 2204 2256 2303
refl 266
law 2305
subst 2284 178 2204 2304 2306
subst 2202 2266 2245 2283 2307
subst 2202 2245 2205 2265 2308
subst 2202 2205 2203 2244 2309
subst 2202 2203 586 1654 2310
= 179 1787
imp 2312 89
all 2313
imp 2314 89
imp 2315 1405
all 2316
all 2317
s 1990
+ 2319 1
s 630
* 2321 5
s 2322
= 2320 2323
imp 2324 89
all 2325
imp 2326 89
* 1 2323
+ 2328 1990
= 17 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 2327 2334
imp 2335 89
imp 2336 89
imp 2318 2337
imp 2338 89
imp 2339 89
imp 242 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
= 179 1759
imp 2349 89
all 2350
imp 2351 89
imp 2352 1405
all 2353
all 2354
s 856
* 2356 5
s 2357
= 732 2358
imp 2359 89
all 2360
imp 2361 89
* 1 2358
+ 2363 122
= 17 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2362 2369
imp 2370 89
imp 2371 89
imp 2355 2372
imp 2373 89
imp 2374 89
imp 242 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
s 1759
= 179 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 1405
all 2389
all 2390
* 122 226
s 2392
+ 2393 1
s 2356
* 2395 5
s 2396
= 2394 2397
imp 2398 89
all 2399
imp 2400 89
* 1 2397
+ 2402 2392
= 17 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 2401 2408
imp 2409 89
imp 2410 89
imp 2391 2411
imp 2412 89
imp 2413 89
imp 242 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2383 2422
imp 860 1405
all 2424
all 2425
= 2394 869
imp 2427 89
all 2428
imp 2429 89
+ 874 2392
= 17 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2430 2436
imp 2437 89
imp 2438 89
imp 2426 2439
imp 2440 89
imp 2441 89
imp 242 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 1433 2450
all 2451
spec 897 226 1654
spec 2452 178 2453
spec 2423 1390 2454
imp 1302 1405
all 2456
all 2457
= 732 1307
imp 2459 89
all 2460
imp 2461 89
+ 1312 122
= 17 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2462 2468
imp 2469 89
imp 2470 89
imp 2458 2471
imp 2472 89
imp 2473 89
imp 242 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
= 2394 2358
imp 2483 89
all 2484
imp 2485 89
+ 2363 2392
= 17 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2486 2492
imp 2493 89
imp 2494 89
imp 2355 2495
imp 2496 89
imp 2497 89
imp 242 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2482 2506
spec 2452 17 2453
spec 2507 5 2508
mp 1419 2509 1654
mp 2348 2455 2510
subst 2200 266 586 2311 2511
mp 2017 2172 2512
refl 262
law 2514
subst 1989 262 1988 2513 2515
+ 5 1983
+ 5 2517
* 17 226
* 2519 226
= 1 2520
= 2520 1
* 1983 2209
* 1985 2209
= 2524 1
+ 1985 1
+ 17 25
= 2526 2527
+ 122 8
= 169 2529
all 2530
spec 23 5 1654
spec 2531 5 2532
spec 2528 1983 2533
* 5 2209
+ 2535 2535
* 17 2209
+ 2537 2537
= 2538 1
+ 1983 2535
+ 1985 2537
= 2541 2526
= 2537 1
* 5 51
+ 2544 2544
* 17 51
+ 2546 2546
= 2547 1
+ 5 2544
+ 17 2546
= 2550 25
spec 53 5 1654
refl 2549
law 2553
subst 2551 2544 5 2552 2554
+ 1 2546
= 2547 2556
refl 2545
law 2558
subst 2557 2544 5 2552 2559
subst 2548 2549 1983 2555 2560
* 17 299
+ 2546 70
= 2562 2563
* 122 8
+ 158 321
= 2565 2566
all 2567
spec 74 5 1654
spec 2568 51 2569
spec 2564 51 2570
subst 2543 2545 1983 2561 2571
refl 2540
law 2573
subst 2542 2535 1983 2572 2574
+ 1 2537
= 2538 2576
refl 2536
law 2578
subst 2577 2535 1983 2572 2579
subst 2539 2540 1984 2575 2580
* 1985 1
+ 70 70
= 2582 2583
* 145 1
+ 321 59
= 2585 2586
all 2587
spec 80 5 1654
spec 2588 5 2589
spec 2584 2209 2590
subst 2525 2536 1984 2581 2591
subst 2525 1984 2518 2534 2592
* 1983 226
* 1985 226
= 2595 2582
refl 2594
law 2597
subst 2596 226 2209 2239 2598
* 1 226
= 2520 2600
= 2519 1
= 2519 70
refl 1390
law 2604
subst 2603 226 2209 2239 2605
subst 2602 2535 1983 2572 2606
refl 1988
law 2608
subst 2601 1390 1983 2607 2609
subst 2522 2594 2523 2599 2610
subst 2522 2523 2518 2593 2611
subst 2521 1988 2518 2612 2609
subst 1987 2518 1988 2613 2534
subst 1987 1988 262 2516 2614
+ 579 579
= 179 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 1405
all 2621
all 2622
+ 137 137
s 2624
* 2625 5
s 2626
= 1501 2627
imp 2628 89
all 2629
imp 2630 89
* 1 2627
+ 2632 1499
= 17 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 2631 2638
imp 2639 89
imp 2640 89
imp 2623 2641
imp 2642 89
imp 2643 89
imp 242 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
+ 586 586
= 179 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 1405
all 2658
all 2659
+ 262 262
s 2661
* 2662 5
s 2663
= 732 2664
imp 2665 89
all 2666
imp 2667 89
* 1 2664
+ 2669 122
= 17 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2668 2675
imp 2676 89
imp 2677 89
imp 2660 2678
imp 2679 89
imp 2680 89
imp 242 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
+ 2653 2653
= 179 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 1405
all 2695
all 2696
* 1952 122
s 2698
+ 2699 1
+ 2661 2661
s 2701
* 2702 5
s 2703
= 2700 2704
imp 2705 89
all 2706
imp 2707 89
* 1 2704
+ 2709 2698
= 17 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2708 2715
imp 2716 89
imp 2717 89
imp 2697 2718
imp 2719 89
imp 2720 89
imp 242 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2689 2729
+ 757 757
+ 2731 579
= 179 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 1405
all 2737
all 2738
* 262 262
* 2740 122
s 2741
+ 2742 1
+ 2616 137
s 2744
* 2745 5
s 2746
= 2743 2747
imp 2748 89
all 2749
imp 2750 89
* 1 2747
+ 2752 2741
= 17 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2751 2758
imp 2759 89
imp 2760 89
imp 2739 2761
imp 2762 89
imp 2763 89
imp 242 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 1433 2772
all 2773
+ 790 790
+ 2775 579
= 179 2776
imp 2777 89
all 2778
imp 2779 89
imp 2780 1405
all 2781
all 2782
+ 2653 137
s 2784
* 2785 5
s 2786
= 1223 2787
imp 2788 89
all 2789
imp 2790 89
* 1 2787
+ 2792 1221
= 17 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2791 2798
imp 2799 89
imp 2800 89
imp 2783 2801
imp 2802 89
imp 2803 89
imp 242 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 1433 2812
all 2813
all 2814
imp 2689 2815
imp 1217 1405
all 2817
all 2818
imp 2819 1241
imp 2820 89
imp 2821 89
imp 242 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 1433 2830
all 2831
all 2832
imp 1433 2833
all 2834
spec 1258 226 1654
spec 2835 1983 2836
spec 2816 1747 2837
* 137 122
s 2839
+ 2840 1
= 2841 2664
imp 2842 89
all 2843
imp 2844 89
+ 2669 2839
= 17 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 2845 2851
imp 2852 89
imp 2853 89
imp 2660 2854
imp 2855 89
imp 2856 89
imp 242 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 1728 2865
+ 790 579
= 179 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 1405
all 2872
all 2873
+ 586 137
s 2875
* 2876 5
s 2877
= 1223 2878
imp 2879 89
all 2880
imp 2881 89
* 1 2878
+ 2883 1221
= 17 2884
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 2882 2889
imp 2890 89
imp 2891 89
imp 2874 2892
imp 2893 89
imp 2894 89
imp 242 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 1433 2903
all 2904
all 2905
imp 1728 2906
spec 2835 5 2836
spec 2907 1 2908
mp 1433 2909 1654
spec 2832 5 2910
spec 2866 1 2911
mp 1433 2912 1654
mp 2652 2838 2913
spec 2774 1983 2914
spec 2730 1747 2915
mp 2652 2916 2913
subst 1982 1984 262 2615 2917
mp 1786 1948 2918
subst 1746 137 1748 2919 1654
mp 1693 1742 2920
* 1 262
+ 2922 51
= 757 2923
imp 2924 89
all 2925
imp 2926 89
* 579 579
* 5 2928
s 2929
+ 2930 1
= 2931 268
imp 2932 89
all 2933
imp 2934 89
+ 273 2929
= 137 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2935 2941
imp 2942 89
imp 261 2943
imp 1881 2944
all 2945
all 2946
imp 2947 1925
imp 2948 89
imp 2949 89
imp 242 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
* 586 586
* 5 2961
s 2962
+ 2963 1
= 2964 268
imp 2965 89
all 2966
imp 2967 89
+ 273 2962
= 137 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2968 2974
imp 2975 89
imp 261 2976
imp 750 2977
all 2978
all 2979
imp 2980 844
imp 2981 89
imp 2982 89
imp 242 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
spec 902 1747 1654
spec 2994 579 2995
* 1 579
+ 2997 51
= 790 2998
imp 2999 89
all 3000
imp 3001 89
s 2106
s 3003
= 179 3004
imp 3005 89
all 3006
imp 3007 89
imp 3008 1405
all 3009
all 3010
s 2114
s 3012
* 3013 5
s 3014
= 1821 3015
imp 3016 89
all 3017
imp 3018 89
* 1 3015
+ 3020 757
= 17 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3019 3026
imp 3027 89
imp 3028 89
imp 3011 3029
imp 3030 89
imp 3031 89
imp 242 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
= 1679 1434
imp 3041 89
all 3042
imp 3043 89
* 1877 226
= 179 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 1030
all 3050
all 3051
* 1699 226
s 3053
* 3054 5
s 3055
= 732 3056
imp 3057 89
all 3058
imp 3059 89
* 1 3056
+ 3061 122
= 17 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3060 3067
imp 3068 89
imp 3069 89
imp 3052 3070
imp 3071 89
imp 3072 89
imp 242 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
= 179 3003
imp 3082 89
all 3083
imp 3084 89
imp 3085 1405
all 3086
all 3087
+ 3054 1
* 3012 5
s 3090
= 3089 3091
imp 3092 89
all 3093
imp 3094 89
* 1 3091
+ 3096 3053
= 17 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3095 3102
imp 3103 89
imp 3104 89
imp 3088 3105
imp 3106 89
imp 3107 89
imp 242 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
= 757 226
imp 3117 89
= 227 790
imp 3119 89
all 3120
imp 3121 89
= 59 1699
imp 3123 89
all 3124
imp 3125 89
imp 1058 89
= 1 790
imp 3127 3128
imp 3126 3129
all 3130
imp 3131 89
imp 3122 3132
imp 3133 89
= 227 1699
imp 3135 89
all 3136
imp 3137 89
= 59 1813
imp 3139 89
all 3140
imp 3141 89
= 1 1699
imp 3127 3143
imp 3142 3144
all 3145
imp 3146 89
imp 3138 3147
imp 3148 89
= 790 226
imp 3150 89
v n15
s 3152
= 179 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 1405
all 3158
all 3159
* 1813 226
s 3161
+ 3162 1
s 2042
s 3164
* 3165 5
s 3166
= 3163 3167
imp 3168 89
all 3169
imp 3170 89
* 1 3167
+ 3172 3161
= 17 3173
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
imp 3171 3178
imp 3179 89
imp 3180 89
imp 3160 3181
imp 3182 89
imp 3183 89
imp 242 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
* 2042 226
= 179 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 840
all 3198
all 3199
* 3162 5
s 3201
= 629 3202
imp 3203 89
all 3204
imp 3205 89
* 1 3202
+ 3207 137
= 17 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 3206 3213
imp 3214 89
imp 3215 89
imp 3200 3216
imp 3217 89
imp 3218 89
imp 242 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
= 1702 2249
imp 3228 89
all 3229
imp 3230 89
s 3153
= 179 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 1405
all 3237
all 3238
s 3165
* 3240 5
s 3241
= 732 3242
imp 3243 89
all 3244
imp 3245 89
* 1 3242
+ 3247 122
= 17 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3246 3253
imp 3254 89
imp 3255 89
imp 3239 3256
imp 3257 89
imp 3258 89
imp 242 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
+ 64 51
= 1699 3268
imp 3269 89
all 3270
imp 3271 89
imp 3267 3272
imp 3231 3273
imp 3227 3274
imp 3192 3275
imp 3151 3276
imp 3149 3277
= 227 1813
imp 3279 89
all 3280
imp 3281 89
= 59 1877
imp 3283 89
all 3284
imp 3285 89
= 1 1813
imp 3127 3287
imp 3286 3288
all 3289
imp 3290 89
imp 3282 3291
imp 3292 89
= 1699 226
imp 3294 89
v n16
s 3296
= 179 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 1405
all 3302
all 3303
s 3045
+ 3305 1
* 3004 5
s 3307
= 3306 3308
imp 3309 89
all 3310
imp 3311 89
* 1 3308
+ 3313 3045
= 17 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3312 3319
imp 3320 89
imp 3321 89
imp 3304 3322
imp 3323 89
imp 3324 89
imp 242 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
* 2106 226
= 179 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 1105
all 3339
all 3340
* 3305 5
s 3342
= 629 3343
imp 3344 89
all 3345
imp 3346 89
* 1 3343
+ 3348 137
= 17 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3347 3354
imp 3355 89
imp 3356 89
imp 3341 3357
imp 3358 89
imp 3359 89
imp 242 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
* 1813 1
= 3369 2249
imp 3370 89
all 3371
imp 3372 89
s 3297
= 179 3374
imp 3375 89
all 3376
imp 3377 89
imp 3378 1405
all 3379
all 3380
s 3004
* 3382 5
s 3383
= 732 3384
imp 3385 89
all 3386
imp 3387 89
* 1 3384
+ 3389 122
= 17 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 3388 3395
imp 3396 89
imp 3397 89
imp 3381 3398
imp 3399 89
imp 3400 89
imp 242 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
= 1813 3268
imp 3410 89
all 3411
imp 3412 89
imp 3409 3413
imp 3373 3414
imp 3368 3415
imp 3333 3416
imp 3295 3417
imp 3293 3418
all 3419
= 227 1877
imp 3421 89
all 3422
imp 3423 89
= 59 2042
imp 3425 89
all 3426
imp 3427 89
= 1 1877
imp 3127 3429
imp 3428 3430
all 3431
imp 3432 89
imp 3424 3433
imp 3434 89
= 1813 226
imp 3436 89
v n17
s 3438
= 179 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 1405
all 3444
all 3445
+ 630 1
* 3232 5
s 3448
= 3447 3449
imp 3450 89
all 3451
imp 3452 89
* 1 3449
+ 3454 262
= 17 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3453 3460
imp 3461 89
imp 3462 89
imp 3446 3463
imp 3464 89
imp 3465 89
imp 242 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
* 1877 1
= 3475 2249
imp 3476 89
all 3477
imp 3478 89
s 3439
= 179 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 1405
all 3485
all 3486
s 3232
* 3488 5
s 3489
= 732 3490
imp 3491 89
all 3492
imp 3493 89
* 1 3490
+ 3495 122
= 17 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 3494 3501
imp 3502 89
imp 3503 89
imp 3487 3504
imp 3505 89
imp 3506 89
imp 242 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
= 1877 3268
imp 3516 89
all 3517
imp 3518 89
imp 3515 3519
imp 3479 3520
imp 1630 3521
imp 3474 3522
imp 3437 3523
imp 3435 3524
all 3525
all 3526
* 586 226
= 227 137
imp 3529 89
all 3530
imp 3531 89
= 1 137
imp 3127 3533
imp 435 3534
all 3535
imp 3536 89
imp 3532 3537
imp 3538 89
v n18
s 3540
= 179 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 1405
all 3546
all 3547
* 3374 5
s 3549
= 3447 3550
imp 3551 89
all 3552
imp 3553 89
* 1 3550
+ 3555 262
= 17 3556
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
imp 3554 3561
imp 3562 89
imp 3563 89
imp 3548 3564
imp 3565 89
imp 3566 89
imp 242 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
* 5 1699
s 3576
+ 3577 1
= 3578 268
imp 3579 89
all 3580
imp 3581 89
+ 273 3576
= 137 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3582 3588
imp 3589 89
imp 261 3590
imp 1089 3591
all 3592
all 3593
imp 3594 1165
imp 3595 89
imp 3596 89
imp 242 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
= 970 2249
imp 3606 89
all 3607
imp 3608 89
s 3541
= 179 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 1405
all 3615
all 3616
s 3374
* 3618 5
s 3619
= 732 3620
imp 3621 89
all 3622
imp 3623 89
* 1 3620
+ 3625 122
= 17 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3624 3631
imp 3632 89
imp 3633 89
imp 3617 3634
imp 3635 89
imp 3636 89
imp 242 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
= 137 3268
imp 3646 89
all 3647
imp 3648 89
imp 3645 3649
imp 3609 3650
imp 3605 3651
imp 3575 3652
imp 1440 3653
imp 3539 3654
all 3655
all 3656
all 3657
= 179 790
imp 3659 89
all 3660
imp 3661 89
imp 3662 1405
all 3663
all 3664
* 1787 5
s 3666
= 3447 3667
imp 3668 89
all 3669
imp 3670 89
* 1 3667
+ 3672 262
= 17 3673
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 3671 3678
imp 3679 89
imp 3680 89
imp 3665 3681
imp 3682 89
imp 3683 89
imp 242 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
* 5 1813
s 3693
+ 3694 1
= 3695 268
imp 3696 89
all 3697
imp 3698 89
+ 273 3693
= 137 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3699 3705
imp 3706 89
imp 261 3707
imp 1089 3708
all 3709
all 3710
imp 3711 1165
imp 3712 89
imp 3713 89
imp 242 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
= 179 1822
imp 3723 89
all 3724
imp 3725 89
imp 3726 1405
all 3727
all 3728
s 1787
* 3730 5
s 3731
= 732 3732
imp 3733 89
all 3734
imp 3735 89
* 1 3732
+ 3737 122
= 17 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3736 3743
imp 3744 89
imp 3745 89
imp 3729 3746
imp 3747 89
imp 3748 89
imp 242 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 3649
imp 3609 3758
imp 3722 3759
imp 3692 3760
imp 1440 3761
imp 3539 3762
all 3763
all 3764
all 3765
all 3766
imp 3605 3759
imp 3692 3768
imp 1440 3769
imp 3539 3770
all 3771
all 3772
all 3773
all 3774
all 3775
all 3776
imp 3777 89
imp 903 3778
mp 3777 1654 1654
intro 3780
intro 3781
mp 3779 1654 3782
intro 3783
dne 3784
spec 3776 5 3785
spec 3767 1822 3786
spec 3658 757 3787
spec 3527 3528 3788
spec 3420 1 3789
spec 3278 262 3790
mp 3134 3791 1654
+ 586 51
= 1679 3793
imp 3794 89
all 3795
imp 3796 89
= 2050 1887
imp 3798 89
all 3799
imp 3800 89
+ 1892 790
= 17 3802
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
imp 3801 3807
imp 3808 89
imp 3809 89
imp 1884 3810
imp 3811 89
imp 3812 89
imp 242 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
+ 1885 1
= 3822 2116
imp 3823 89
all 3824
imp 3825 89
+ 2121 1699
= 17 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 3826 3832
imp 3833 89
imp 3834 89
imp 2113 3835
imp 3836 89
imp 3837 89
imp 242 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
= 179 3152
imp 3847 89
all 3848
imp 3849 89
imp 3850 1405
all 3851
all 3852
+ 2051 1
* 3164 5
s 3855
= 3854 3856
imp 3857 89
all 3858
imp 3859 89
* 1 3856
+ 3861 1813
= 17 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3860 3867
imp 3868 89
imp 3869 89
imp 3853 3870
imp 3871 89
imp 3872 89
imp 242 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
= 1702 1434
imp 3882 89
all 3883
imp 3884 89
imp 3885 3151
imp 2102 3886
imp 3881 3887
= 179 3296
imp 3889 89
all 3890
imp 3891 89
imp 3892 1405
all 3893
all 3894
* 3003 5
s 3896
= 629 3897
imp 3898 89
all 3899
imp 3900 89
* 1 3897
+ 3902 137
= 17 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3901 3908
imp 3909 89
imp 3910 89
imp 3895 3911
imp 3912 89
imp 3913 89
imp 242 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
= 3369 1434
imp 3923 89
all 3924
imp 3925 89
imp 3926 3295
imp 1433 3927
imp 3922 3928
all 3929
= 3475 1434
imp 3931 89
all 3932
imp 3933 89
imp 3934 3437
imp 1433 3935
imp 1419 3936
all 3937
all 3938
spec 1446 757 1654
spec 3939 790 3940
spec 3930 586 3941
spec 3888 579 3942
mp 3846 3943 1654
mp 3821 3944 1654
mp 3797 3945 1654
mp 3118 3792 3946
= 732 3856
imp 3948 89
all 3949
imp 3950 89
+ 3861 122
= 17 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3951 3957
imp 3958 89
imp 3959 89
imp 3853 3960
imp 3961 89
imp 3962 89
imp 242 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
= 2394 3167
imp 3972 89
all 3973
imp 3974 89
+ 3172 2392
= 17 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3975 3981
imp 3982 89
imp 3983 89
imp 3160 3984
imp 3985 89
imp 3986 89
imp 242 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3971 3995
spec 2452 790 2453
spec 3996 586 3997
mp 3846 3998 1654
mp 3116 3947 3999
imp 578 840
all 4001
all 4002
= 629 1957
imp 4004 89
all 4005
imp 4006 89
+ 1962 137
= 17 4008
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 4007 4013
imp 4014 89
imp 4015 89
imp 4003 4016
imp 4017 89
imp 4018 89
imp 242 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
* 226 586
* 226 757
= 4029 1
* 757 226
= 1 4031
= 4031 1
* 586 2209
* 757 2209
= 4035 1
* 586 51
+ 4037 4037
* 757 51
+ 4039 4039
= 4040 1
+ 586 4037
+ 757 4039
+ 757 1
= 4043 4044
spec 53 586 1654
refl 4042
law 4047
subst 4045 4037 586 4046 4048
+ 1 4039
= 4040 4050
refl 4038
law 4052
subst 4051 4037 586 4046 4053
subst 4041 4042 2653 4049 4054
* 757 299
+ 4039 1694
= 4056 4057
* 790 8
+ 1677 1679
= 4059 4060
all 4061
spec 74 586 1654
spec 4062 51 4063
spec 4058 51 4064
subst 4036 4038 2653 4055 4065
= 4031 1694
refl 3528
law 4068
subst 4067 226 2209 2239 4069
subst 4033 4034 2653 4066 4070
subst 4032 3528 2653 4071 4069
* 2209 586
* 2209 757
= 4074 1
* 51 586
+ 4076 4076
* 51 757
+ 4078 4078
= 4079 1
+ 586 4076
+ 757 4078
= 4082 4044
spec 56 586 1654
refl 4081
law 4085
subst 4083 4076 586 4084 4086
+ 1 4078
= 4079 4088
refl 4077
law 4090
subst 4089 4076 586 4084 4091
subst 4080 4081 2653 4087 4092
* 2209 1
+ 55 55
= 4094 4095
* 2214 1
+ 55 59
= 4097 4098
all 4099
spec 80 51 1654
spec 4100 51 4101
spec 4096 586 4102
subst 4075 4077 2653 4093 4103
* 1 757
= 4029 4105
refl 4028
law 4107
subst 4106 226 2209 2239 4108
subst 4030 4073 2653 4104 4109
subst 4030 2653 3528 4072 4110
imp 2046 2977
all 4112
all 4113
imp 4114 2091
imp 4115 89
imp 4116 89
imp 242 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
* 226 2042
= 179 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 840
all 4131
all 4132
* 226 1813
s 4134
* 4135 5
s 4136
= 732 4137
imp 4138 89
all 4139
imp 4140 89
* 1 4137
+ 4142 122
= 17 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4141 4148
imp 4149 89
imp 4150 89
imp 4133 4151
imp 4152 89
imp 4153 89
imp 242 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4125 4162
* 757 757
* 5 4164
s 4165
+ 4166 1
= 4167 268
imp 4168 89
all 4169
imp 4170 89
+ 273 4165
= 137 4172
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
imp 4171 4177
imp 4178 89
imp 261 4179
imp 750 4180
all 4181
all 4182
imp 4183 844
imp 4184 89
imp 4185 89
imp 242 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
* 226 579
= 179 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 1105
all 4200
all 4201
* 226 137
s 4203
* 4204 5
s 4205
= 732 4206
imp 4207 89
all 4208
imp 4209 89
* 1 4206
+ 4211 122
= 17 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 4210 4217
imp 4218 89
imp 4219 89
imp 4202 4220
imp 4221 89
imp 4222 89
imp 242 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4194 4231
all 4232
imp 1495 1030
all 4234
all 4235
s 1952
+ 4237 1
= 4238 1504
imp 4239 89
all 4240
imp 4241 89
+ 1509 1952
= 17 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 4242 4248
imp 4249 89
imp 4250 89
imp 4236 4251
imp 4252 89
imp 4253 89
imp 242 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 1495 840
all 4263
all 4264
= 732 1504
imp 4266 89
all 4267
imp 4268 89
+ 1509 122
= 17 4270
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
imp 4269 4275
imp 4276 89
imp 4277 89
imp 4265 4278
imp 4279 89
imp 4280 89
imp 242 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4199 1198
all 4290
all 4291
imp 4292 4220
imp 4293 89
imp 4294 89
imp 242 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 855 4303
all 4304
all 4305
imp 4289 4306
imp 750 1105
all 4308
all 4309
imp 4310 844
imp 4311 89
imp 4312 89
imp 242 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 1452 3591
all 4322
all 4323
imp 4324 1473
imp 4325 89
imp 4326 89
imp 242 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 855 4335
all 4336
all 4337
imp 4321 4338
all 4339
spec 1490 5 1654
spec 4340 226 4341
spec 4307 407 4342
spec 1529 5 1654
mp 4262 4343 4344
spec 4233 586 4345
spec 4163 1 4346
mp 2958 4347 1654
subst 4027 4028 3528 4111 4348
mp 3081 4000 4349
+ 2249 1700
+ 0 1702
= 4351 4352
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
* 1813 5
+ 17 4360
+ 0 3369
= 4361 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
= 1702 5
imp 4370 89
all 4371
imp 4372 89
imp 4369 4373
+ 1 51
spec 1537 757 1654
spec 4374 4375 4376
+ 757 51
+ 4378 1700
= 4379 4352
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
+ 4378 1702
= 4351 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
+ 2251 4360
+ 790 51
+ 4396 3369
= 4395 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
+ 4396 4360
+ 17 3369
= 4405 4406
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
= 4395 4406
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4413 4420
imp 4404 4421
+ 137 51
* 1877 5
+ 4423 4424
+ 122 3475
= 4425 4426
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
+ 122 4424
+ 17 3475
= 4434 4435
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
= 4425 4435
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4442 4449
imp 4433 4450
all 4451
+ 579 51
* 2042 5
+ 137 4454
* 2042 1
+ 122 4456
= 4455 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
+ 122 4454
+ 17 4456
= 4465 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
= 4455 4466
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4473 4480
imp 4464 4481
all 4482
all 4483
spec 950 757 1654
spec 4484 4375 4485
spec 4452 4453 4486
spec 4422 0 4487
+ 17 1700
+ 757 1702
= 4489 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
+ 122 4360
+ 790 3369
= 4498 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
+ 906 4360
+ 790 17
+ 4508 3369
= 4507 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4506 4516
+ 137 4424
= 4518 4426
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
+ 143 4424
+ 906 3475
= 4526 4527
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4525 4534
all 4535
+ 143 4454
+ 906 4456
= 4537 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4464 4545
all 4546
all 4547
spec 1542 757 1654
spec 4548 1 4549
spec 4536 579 4550
spec 4517 51 4551
= 629 2053
imp 4553 89
all 4554
imp 4555 89
+ 2058 137
= 17 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4556 4562
imp 4563 89
imp 4564 89
imp 4114 4565
imp 4566 89
imp 4567 89
imp 242 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
= 4498 4406
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 2102 4583
imp 4576 4584
imp 2110 4180
all 4586
all 4587
imp 4588 2130
imp 4589 89
imp 4590 89
imp 242 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 2165 4442
imp 4599 4600
all 4601
* 790 790
* 5 4603
s 4604
+ 4605 1
= 4606 268
imp 4607 89
all 4608
imp 4609 89
+ 273 4604
= 137 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4610 4616
imp 4617 89
imp 261 4618
imp 1089 4619
all 4620
all 4621
imp 4622 1165
imp 4623 89
imp 4624 89
imp 242 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 1728 4473
imp 4633 4634
all 4635
all 4636
+ 1499 1700
= 4638 1703
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
+ 1952 4360
= 4646 4406
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
* 1699 1699
* 5 4654
s 4655
+ 4656 1
= 4657 268
imp 4658 89
all 4659
imp 4660 89
+ 273 4655
= 137 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 4661 4667
imp 4668 89
imp 261 4669
imp 1089 4670
all 4671
all 4672
imp 4673 1165
imp 4674 89
imp 4675 89
imp 242 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
* 2106 5
+ 122 4685
* 2106 1
+ 17 4687
= 4686 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 1135 4695
imp 4684 4696
all 4697
all 4698
all 4699
imp 4653 4700
* 3152 5
+ 122 4702
* 3152 1
+ 17 4704
= 4703 4705
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 1135 4712
imp 1630 4713
all 4714
all 4715
all 4716
imp 4442 4717
all 4718
spec 1649 757 1654
spec 4719 407 4720
spec 4701 226 4721
mp 4645 4722 1654
spec 4637 586 4723
spec 4602 1 4724
spec 4585 579 4725
mp 2958 4726 1654
mp 3821 4727 1654
mp 4497 4552 4728
mp 4394 4488 4729
imp 4373 4369
spec 966 757 1654
spec 4731 4453 4732
mp 3797 4733 1654
mp 4386 4730 4734
mp 4359 4377 4735
mp 3044 4350 4736
mp 3040 4737 1654
mp 3002 1654 4738
intro 4739
gen 4740
mp 2960 2996 4741
intro 4742
dne 4743
mp 2927 1654 4744
intro 4745
gen 4746
mp 1689 2921 4747
intro 4748
dne 4749
mp 1676 1654 4750
intro 4751
gen 4752
mp 1662 1665 4753
intro 4754
dne 4755
mp 1670 1654 4756
intro 4757
gen 4758
mp 1662 1665 4759
intro 4760
dne 4761
mp 1660 1654 4762
intro 4763
gen 4764
mp 1653 1654 4765
intro 4766
dne 4767
intro 4768
intro 4769
intro 4770
intro 4771
intro 4772
intro 4773
gen 4774
gen 4775
gen 4776
gen 4777
gen 4778
intro 4779
intro 4780
imp 2315 1198
all 4782
all 4783
= 629 2323
imp 4785 89
all 4786
imp 4787 89
+ 2328 137
= 17 4789
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 4788 4794
imp 4795 89
imp 4796 89
imp 4784 4797
imp 4798 89
imp 4799 89
imp 242 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 2315 1105
all 4809
all 4810
= 732 2323
imp 4812 89
all 4813
imp 4814 89
+ 2328 122
= 17 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4815 4821
imp 4822 89
imp 4823 89
imp 4811 4824
imp 4825 89
imp 4826 89
imp 242 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 1641
imp 4808 4836
all 4837
all 4838
imp 1645 4839
all 4840
imp 246 1105
all 4842
all 4843
= 629 229
imp 4845 89
all 4846
imp 4847 89
+ 234 137
= 17 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4848 4854
imp 4855 89
imp 4856 89
imp 4844 4857
imp 4858 89
imp 4859 89
imp 242 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 246 840
all 4869
all 4870
imp 4871 1046
imp 4872 89
imp 4873 89
imp 242 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 1603
imp 4868 4883
all 4884
all 4885
ind 1645
+ 137 1631
= 4888 1634
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
= 1 5
imp 4844 1046
imp 4897 89
imp 4898 89
imp 242 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 1058
spec 1060 17 1654
spec 4908 1 4909
mp 4882 4910 1654
refl 1
law 4912
subst 4896 1 51 4911 4913
+ 17 1631
+ 51 1633
= 4915 4916
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
= 1 17
imp 246 1198
all 4925
all 4926
imp 4927 1046
imp 4928 89
imp 4929 89
imp 242 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 1058
spec 1060 122 1654
spec 4939 5 4940
mp 4868 4941 1654
refl 5
law 4943
subst 4924 5 51 4942 4944
= 4915 1634
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
spec 1552 137 1654
spec 4952 51 4953
subst 4923 51 5 4945 4954
subst 4895 51 1 4914 4955
intro 4956
intro 4957
gen 4958
gen 4959
mp 4886 4887 4960
imp 1302 3591
all 4962
all 4963
imp 4964 2471
imp 4965 89
imp 4966 89
imp 242 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
= 17 2922
imp 4976 89
imp 4975 4977
imp 4978 89
imp 4979 89
all 4980
imp 2352 3591
all 4982
all 4983
imp 4984 2372
imp 4985 89
imp 4986 89
imp 242 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 3662 3708
all 4996
all 4997
= 732 3667
imp 4999 89
all 5000
imp 5001 89
+ 3672 122
= 17 5003
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
imp 5002 5008
imp 5009 89
imp 5010 89
imp 4998 5011
imp 5012 89
imp 5013 89
imp 242 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
= 5 2997
imp 5023 89
imp 5022 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 4995 5029
imp 860 3708
all 5031
all 5032
imp 5033 1074
imp 5034 89
imp 5035 89
imp 242 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
* 5 1877
s 5045
+ 5046 1
= 5047 268
imp 5048 89
all 5049
imp 5050 89
+ 273 5045
= 137 5052
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 5051 5057
imp 5058 89
imp 261 5059
imp 1089 5060
all 5061
all 5062
imp 5063 1124
imp 5064 89
imp 5065 89
imp 242 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
* 1 586
= 5 5075
imp 5076 89
imp 5074 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5044 5082
all 5083
spec 1146 137 1654
spec 5084 17 5085
spec 5030 5 5086
mp 4808 5087 1654
* 757 5
+ 137 5089
+ 122 1694
= 5090 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 3662 3591
all 5099
all 5100
imp 5101 5011
imp 5102 89
imp 5103 89
imp 242 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 4977
imp 5113 89
imp 5114 89
all 5115
imp 2352 1198
all 5117
all 5118
= 629 2358
imp 5120 89
all 5121
imp 5122 89
+ 2363 137
= 17 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 5123 5129
imp 5130 89
imp 5131 89
imp 5119 5132
imp 5133 89
imp 5134 89
imp 242 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 3726 3591
all 5144
all 5145
imp 5146 3746
imp 5147 89
imp 5148 89
imp 242 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 1752 3708
all 5158
all 5159
= 732 1761
imp 5161 89
all 5162
imp 5163 89
+ 1766 122
= 17 5165
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
imp 5164 5170
imp 5171 89
imp 5172 89
imp 5160 5173
imp 5174 89
imp 5175 89
imp 242 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 5024
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5157 5189
spec 5084 122 5085
spec 5190 5 5191
mp 5143 5192 1654
+ 262 1677
+ 137 1679
= 5194 5195
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
+ 579 1700
+ 17 1702
= 5203 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
= 1 122
refl 17
law 5213
subst 5212 17 2922 1654 5214
* 122 757
+ 5216 1702
= 4489 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
refl 122
law 5225
subst 3533 122 1015 1654 5226
+ 757 1677
+ 586 1679
= 5228 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
+ 122 1677
+ 17 1679
= 5237 5238
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
+ 137 1700
+ 122 1702
= 5246 5247
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
+ 790 1700
= 5255 5204
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
* 137 790
+ 5263 1700
+ 416 1702
= 5264 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5262 5272
imp 5254 5273
+ 262 4360
+ 137 3369
= 5275 5276
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
+ 1221 4360
+ 156 3369
= 5284 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 4583 5292
imp 5283 5293
all 5294
+ 579 4424
+ 137 3475
= 5296 5297
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
* 579 122
+ 5305 4424
+ 156 3475
= 5306 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 4442 5314
imp 5304 5315
all 5316
all 5317
+ 262 4454
+ 137 4456
= 5319 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
+ 1221 4454
+ 156 4456
= 5328 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 4473 5336
imp 5327 5337
all 5338
all 5339
all 5340
spec 1618 586 1654
spec 5341 5 5342
spec 5318 1 5343
spec 5295 579 5344
spec 5274 262 5345
= 629 3667
imp 5347 89
all 5348
imp 5349 89
+ 3672 137
= 17 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5350 5356
imp 5357 89
imp 5358 89
imp 4998 5359
imp 5360 89
imp 5361 89
imp 242 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 1752 5060
all 5371
all 5372
= 3447 1761
imp 5374 89
all 5375
imp 5376 89
+ 1766 262
= 17 5378
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
imp 5377 5383
imp 5384 89
imp 5385 89
imp 5373 5386
imp 5387 89
imp 5388 89
imp 242 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
= 5246 5204
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5184 5404
imp 5397 5405
* 5 2042
s 5407
+ 5408 1
= 5409 268
imp 5410 89
all 5411
imp 5412 89
+ 273 5407
= 137 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5413 5419
imp 5420 89
imp 261 5421
imp 1817 5422
all 5423
all 5424
= 629 1824
imp 5426 89
all 5427
imp 5428 89
+ 1829 137
= 17 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5429 5435
imp 5436 89
imp 5437 89
imp 5425 5438
imp 5439 89
imp 5440 89
imp 242 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 1817 5060
all 5450
all 5451
imp 5452 1862
imp 5453 89
imp 5454 89
imp 242 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 4583
imp 5449 5464
all 5465
spec 5466 5 1654
spec 5406 1 5467
mp 5370 5468 1654
mp 5112 5469 1654
mp 5245 5346 5470
mp 5236 5471 1654
subst 5224 1015 122 5227 5472
subst 5211 2922 17 5215 5473
intro 5474
mp 4976 1654 1654
intro 5476
intro 5477
mp 5113 1654 5478
intro 5479
dne 5480
mp 4976 5475 5481
intro 5482
mp 5112 1654 1654
intro 5484
intro 5485
mp 5113 1654 5486
intro 5487
dne 5488
mp 5112 5483 5489
intro 5490
mp 5114 5491 1654
mp 5202 1654 5492
intro 5493
gen 5494
mp 5116 5193 5495
intro 5496
dne 5497
intro 5498
mp 4978 1654 5478
intro 5500
dne 5501
mp 4976 5499 5502
intro 5503
mp 4975 1654 1654
intro 5505
intro 5506
mp 4978 1654 5507
intro 5508
dne 5509
mp 4975 5504 5510
intro 5511
mp 4979 5512 1654
mp 5098 1654 5513
intro 5514
gen 5515
mp 4981 5088 5516
intro 5517
dne 5518
intro 5519
intro 5520
gen 5521
gen 5522
intro 5523
gen 5524
mp 4841 4961 5525
intro 5526
gen 5527
gen 5528
gen 5529
mp 1650 4781 5530
intro 5531
+ 2839 1584
= 5533 1605
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
+ 2839 1586
= 1604 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
+ 1456 1631
* 262 137
+ 5550 1633
= 5549 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
+ 5550 1631
= 5559 1634
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
= 5549 1634
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5566 5573
imp 5558 5574
* 586 262
+ 5576 5089
= 5577 5091
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
+ 122 5089
+ 17 1694
= 5585 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
= 5577 5586
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5593 5600
imp 5584 5601
all 5602
+ 137 1677
+ 122 1679
= 5604 5605
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
= 5604 5238
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5245 5619
imp 5612 5620
all 5621
all 5622
spec 950 137 1654
spec 5623 158 5624
spec 5603 69 5625
spec 5575 70 5626
+ 579 1631
+ 262 1633
= 5628 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
* 579 17
+ 5637 1631
* 262 17
+ 5639 1633
= 5638 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5636 5647
+ 586 5089
= 5649 5091
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
* 586 17
+ 5657 5089
+ 416 1694
= 5658 5659
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5656 5666
all 5667
+ 156 1677
+ 416 1679
= 5669 5670
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5612 5677
all 5678
all 5679
spec 1566 137 1654
spec 5680 122 5681
spec 5668 17 5682
spec 5648 5 5683
mp 1594 5684 1654
mp 5548 5627 5685
+ 122 1633
= 4888 5687
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
+ 1568 1631
+ 1570 1633
= 5695 5696
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5694 5703
+ 262 5089
= 5705 5091
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
* 17 262
+ 5713 5089
+ 1570 1694
= 5714 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5712 5722
all 5723
+ 1568 1677
+ 1570 1679
= 5725 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5612 5733
all 5734
all 5735
spec 1582 137 1654
spec 5736 5 5737
spec 5724 1 5738
spec 5704 17 5739
mp 1603 5740 1654
mp 5540 5686 5741
intro 5742
intro 5743
gen 5744
gen 5745
gen 5746
gen 5747
gen 5748
mp 1619 5532 5749
intro 5750
+ 864 1584
* 122 137
+ 5753 1586
= 5752 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
* 137 579
+ 5762 1631
* 137 262
+ 5764 1633
= 5763 5765
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
* 579 416
+ 864 5773
= 5774 5754
imp 5775 89
all 5776
imp 5777 89
spec 5770 69 1654
* 262 69
+ 1568 5780
* 262 70
+ 1570 5782
= 5781 5783
spec 5776 70 1654
= 5774 1
* 17 916
+ 262 5637
* 122 5788
= 5789 1
* 17 917
+ 137 1584
* 122 5792
= 5793 1
* 1 5713
+ 5795 1570
* 579 158
+ 5753 5797
= 1 5798
= 5798 1
+ 1570 5795
+ 5753 1
+ 1 5753
= 5802 5803
spec 15 1570 1654
spec 5804 5795 5805
= 5798 5802
= 5797 1
* 262 1655
* 5 122
* 579 5810
= 5811 1
* 1 5639
* 5 5305
= 5814 59
= 1586 2997
spec 66 262 1654
spec 5816 17 5817
refl 5813
law 5819
subst 5815 5639 5713 5818 5820
* 2922 17
* 1015 1
* 5 1586
= 5823 5824
spec 86 1 1654
spec 85 262 5826
spec 5825 17 5827
* 907 17
* 1584 122
= 5830 1136
spec 5816 1 5817
refl 5829
law 5833
subst 5831 907 2922 5832 5834
= 1 5830
* 1584 1
* 579 59
= 5837 5838
* 1631 1
* 586 59
= 5840 5841
all 5842
spec 86 262 1654
spec 5843 1 5844
spec 5839 17 5845
subst 5836 5829 5809 5846 5834
subst 5812 5829 5822 5835 5847
subst 5812 5822 5813 5828 5848
subst 5812 5813 5795 5821 5849
= 5797 1586
= 321 1136
spec 66 17 1654
spec 5852 1 5853
refl 5782
law 5855
subst 5851 70 1655 5854 5856
subst 5808 5809 5795 5850 5857
refl 5783
law 5859
subst 5807 5782 5795 5858 5860
subst 5800 5801 5796 5806 5861
subst 5799 5783 5796 5862 5860
+ 2922 122
* 17 5864
+ 1015 137
* 122 5866
= 5867 1
* 17 2922
+ 5869 1570
* 122 1015
+ 5871 5753
= 5872 5803
= 5871 1
* 1655 262
* 5810 1
* 5 321
= 5876 5877
spec 85 17 5826
spec 5878 262 5879
* 70 262
* 158 579
= 5882 2997
refl 5881
law 5884
subst 5883 70 1655 5854 5885
= 1 5882
* 158 1
* 122 59
= 5888 5889
* 968 1
* 137 59
= 5891 5892
all 5893
spec 86 17 1654
spec 5894 1 5895
spec 5890 262 5896
subst 5887 5881 5869 5897 5885
subst 5874 5881 5875 5886 5898
subst 5874 5875 5795 5880 5899
refl 5870
law 5901
subst 5873 5869 5795 5900 5902
+ 1015 1
* 122 5904
+ 5871 321
= 5905 5906
* 137 8
+ 968 970
= 5908 5909
all 5910
spec 74 17 1654
spec 5911 2922 5912
spec 5907 122 5913
subst 5868 5870 5796 5903 5914
= 5793 321
= 5792 1
+ 122 2922
+ 1 137
= 138 5919
spec 15 122 1654
spec 5920 2922 5921
= 5792 138
refl 917
law 5924
subst 5923 907 2922 5832 5925
subst 5917 5918 5864 5922 5926
refl 5791
law 5928
subst 5916 917 5864 5927 5929
subst 5794 5865 5796 5915 5930
subst 5794 5796 5783 5863 5931
= 5789 321
refl 5787
law 5934
subst 5933 916 917 1654 5935
subst 5790 5791 5783 5932 5936
* 5 5713
+ 5938 1568
= 1 5789
+ 263 137
* 17 5941
* 17 579
+ 5943 262
* 122 5944
= 5945 1
* 17 263
+ 5947 1568
* 122 5943
+ 5949 864
+ 1 864
= 5950 5951
= 5949 1
* 5 17
* 5954 262
* 1570 1
* 17 321
= 5956 5957
all 5890
spec 86 5 1654
spec 5959 17 5960
spec 5958 262 5961
* 69 262
* 416 579
= 5964 2997
spec 5852 5 5853
refl 5963
law 5967
subst 5965 69 5954 5966 5968
= 1 5964
* 416 1
* 122 70
= 5971 5972
spec 5894 5 5895
spec 5973 262 5974
subst 5970 5963 5947 5975 5968
subst 5953 5963 5955 5969 5976
subst 5953 5955 5938 5962 5977
refl 5948
law 5979
subst 5952 5947 5938 5978 5980
+ 5943 1
* 122 5982
+ 5949 321
= 5983 5984
spec 5911 263 5912
spec 5985 137 5986
subst 5946 5948 5939 5981 5987
= 5788 1
+ 137 263
+ 262 1
+ 1 262
= 5991 5992
spec 15 137 1654
spec 5993 263 5994
= 5788 5991
spec 5816 5 5817
refl 916
law 5998
subst 5996 904 263 5997 5999
subst 5989 5990 5941 5995 6000
subst 5933 916 5941 6001 5935
subst 5790 5942 5939 5988 6002
subst 5940 5787 5939 6003 5935
+ 1568 5938
+ 864 1
= 6006 5951
spec 15 1568 1654
spec 6007 5938 6008
= 5774 6006
= 5773 1
* 262 5954
* 579 1570
= 6013 1
* 5 5639
* 17 5305
= 6016 70
refl 6015
law 6018
subst 6017 5639 5713 5818 6019
* 263 17
* 5943 1
* 17 1586
= 6022 6023
spec 5959 262 5960
spec 6024 17 6025
* 904 17
* 5637 122
= 6028 1136
refl 6027
law 6030
subst 6029 904 263 5997 6031
= 1 6028
* 5637 1
* 579 70
= 6034 6035
spec 5843 5 5844
spec 6036 17 6037
subst 6033 6027 6012 6038 6031
subst 6014 6027 6021 6032 6039
subst 6014 6021 6015 6026 6040
subst 6014 6015 5938 6020 6041
= 5773 1586
refl 5780
law 6044
subst 6043 69 5954 5966 6045
subst 6011 6012 5938 6042 6046
refl 5781
law 6048
subst 6010 5780 5938 6047 6049
subst 5786 6005 5939 6009 6050
subst 5786 5939 5787 6004 6051
subst 5786 5787 5783 5937 6052
mp 5784 5785 6053
intro 6054
mp 5778 5779 6055
intro 6056
mp 5772 1654 6057
intro 6058
gen 6059
mp 920 1654 6060
intro 6061
dne 6062
mp 5761 1654 6063
intro 6064
gen 6065
mp 923 1654 6066
intro 6067
dne 6068
intro 6069
gen 6070
gen 6071
gen 6072
gen 6073
mp 1583 5751 6074
intro 6075
+ 1221 5773
= 6077 5541
imp 6078 89
all 6079
imp 6080 89
spec 5556 69 1654
+ 156 5780
+ 416 5782
= 6083 6084
spec 6079 70 1654
= 6077 1
* 916 17
* 5788 122
= 6089 1
* 917 17
* 5792 122
= 6092 1
+ 2839 5797
= 1 6094
= 6094 1
+ 1 5797
= 6094 6097
= 970 1671
spec 66 122 1654
spec 6099 17 6100
refl 6084
law 6102
subst 6098 416 1570 6101 6103
subst 6096 5783 5801 5861 6104
subst 6096 5801 5796 5806 6105
subst 6095 6084 5796 6106 6103
* 5864 17
* 5866 122
= 6109 1
+ 5822 416
* 1015 122
+ 6112 2839
= 6113 1
+ 5795 416
* 122 579
* 5 6116
+ 6117 2839
+ 6117 1
= 6118 6119
refl 6115
law 6121
subst 6120 416 1570 6101 6122
+ 1 2839
= 6113 6124
= 6112 1
subst 6126 5813 5795 5821 5828
refl 6111
law 6128
subst 6125 5822 5795 6127 6129
subst 6114 6115 5796 6123 6130
* 5866 1
+ 5823 970
= 6132 6133
* 17 586
+ 6135 5
* 6136 1
* 6135 1
+ 6138 59
= 6137 6139
all 6140
spec 80 2922 1654
spec 6141 122 6142
spec 6134 17 6143
subst 6110 6111 5796 6131 6144
= 6092 1136
refl 6091
law 6147
subst 6146 917 5864 5927 6148
subst 6093 6108 5796 6145 6149
subst 6093 5796 6084 6107 6150
= 6089 1136
refl 6088
law 6153
subst 6152 916 917 1654 6154
subst 6090 6091 6084 6151 6155
= 1 6089
* 5941 17
* 5944 122
= 6159 1
+ 6021 156
* 5943 122
+ 6162 1221
= 6163 1
+ 5938 156
* 17 6116
+ 6166 1221
+ 6166 1
= 6167 6168
= 907 2922
spec 66 137 1654
spec 6170 17 6171
refl 6165
law 6173
subst 6169 156 1568 6172 6174
+ 1 1221
= 6163 6176
= 6162 1
subst 6178 6015 5938 6020 6026
refl 6161
law 6180
subst 6177 6021 5938 6179 6181
subst 6164 6165 5939 6175 6182
* 5944 1
+ 6022 907
= 6184 6185
* 122 586
+ 6187 5
* 6188 1
* 6187 1
+ 6190 59
= 6189 6191
all 6192
spec 80 263 1654
spec 6193 137 6194
spec 6186 17 6195
subst 6160 6161 5939 6183 6196
subst 6152 916 5941 6001 6154
subst 6090 6158 5939 6197 6198
subst 6157 6088 5939 6199 6154
+ 1 5773
= 6077 6201
refl 6083
law 6203
subst 6202 156 1568 6172 6204
subst 6087 5781 6005 6050 6205
subst 6087 6005 5939 6009 6206
subst 6087 5939 6088 6200 6207
subst 6087 6088 6084 6156 6208
mp 6085 6086 6209
intro 6210
mp 6081 6082 6211
intro 6212
mp 5558 1654 6213
intro 6214
gen 6215
mp 920 1654 6216
intro 6217
dne 6218
mp 5548 1654 6219
intro 6220
gen 6221
mp 923 1654 6222
intro 6223
dne 6224
intro 6225
gen 6226
gen 6227
gen 6228
gen 6229
mp 1567 6076 6230
intro 6231
* 17 0
+ 5 6233
+ 5 70
= 6234 6235
imp 6236 89
all 6237
imp 6238 89
spec 1549 0 1654
* 5 0
+ 1 6241
= 6242 6242
spec 6237 0 1654
refl 6242
law 6245
mp 6243 6244 6246
intro 6247
mp 6239 6240 6248
intro 6249
gen 6250
gen 6251
mp 1553 6232 6252
intro 6253
+ 262 122
+ 6255 1584
+ 137 122
+ 6257 1586
= 6256 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
+ 1224 1631
+ 262 137
+ 6267 1633
= 6266 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
+ 6255 5637
= 6276 6258
imp 6277 89
all 6278
imp 6279 89
spec 6273 5 1654
spec 6278 1 1654
= 6276 1
+ 916 17
+ 5788 122
= 6285 1
+ 917 17
+ 5792 122
= 6288 1
+ 17 122
+ 2922 6290
+ 6257 1584
= 1 6292
= 6292 1
+ 6290 2922
+ 122 137
+ 6296 1015
= 6297 1
+ 17 5864
+ 122 5904
+ 1015 123
= 6300 6301
+ 137 8
+ 5 138
= 6303 6304
all 6305
spec 34 17 1654
spec 6306 2922 6307
spec 6302 122 6308
+ 17 5918
+ 137 1015
+ 122 6311
= 6312 123
refl 6310
law 6314
subst 6313 5918 5864 5922 6315
+ 6296 1
+ 122 138
= 6317 6318
+ 137 5
+ 6320 1
= 6321 6303
all 6322
spec 23 17 1654
spec 6323 122 6324
spec 6319 2922 6325
subst 6298 6310 6299 6316 6326
subst 6298 6299 6291 6309 6327
+ 6290 907
+ 6296 1584
= 6330 6317
refl 6329
law 6332
subst 6331 907 2922 5832 6333
+ 1 1584
= 6292 6335
spec 5920 17 5921
refl 908
law 6338
subst 6336 906 6290 6337 6339
subst 6294 6329 6295 6334 6340
subst 6294 6295 6291 6328 6341
subst 6293 908 6291 6342 6339
+ 5864 17
+ 5866 122
= 6345 1
+ 2922 906
+ 1015 6257
= 6348 5904
refl 6347
law 6350
subst 6349 906 6290 6337 6351
+ 5866 1
+ 1015 138
= 6353 6354
+ 6136 1
+ 6135 8
= 6356 6357
all 6358
spec 23 2922 1654
spec 6359 122 6360
spec 6355 17 6361
subst 6346 6347 6291 6352 6362
= 6288 2222
refl 6287
law 6365
subst 6364 917 5864 5927 6366
subst 6289 6344 6291 6363 6367
subst 6289 6291 908 6343 6368
= 6285 2222
refl 6284
law 6371
subst 6370 916 917 1654 6372
subst 6286 6287 908 6369 6373
+ 17 137
+ 263 6375
= 1 6285
+ 5941 17
+ 5944 122
= 6379 1
+ 263 143
+ 5943 6255
= 6382 5982
spec 5993 17 5994
refl 6381
law 6385
subst 6383 143 6375 6384 6386
+ 5944 1
+ 5943 5991
= 6388 6389
+ 6188 1
+ 6187 8
= 6391 6392
all 6393
spec 23 263 1654
spec 6394 137 6395
spec 6390 17 6396
subst 6380 6381 6376 6387 6397
subst 6370 916 5941 6001 6372
subst 6286 6378 6376 6398 6399
subst 6377 6284 6376 6400 6372
+ 6375 263
+ 122 262
+ 6403 5943
= 6404 1
+ 17 5941
+ 122 5982
+ 5943 123
= 6407 6408
spec 6306 263 6307
spec 6409 137 6410
+ 17 5990
+ 262 5943
+ 122 6413
= 6414 123
refl 6412
law 6416
subst 6415 5990 5941 5995 6417
+ 6403 1
+ 122 5991
= 6419 6420
spec 6323 137 6324
spec 6421 263 6422
subst 6405 6412 6406 6418 6423
subst 6405 6406 6376 6411 6424
+ 6375 904
+ 6403 5637
= 6427 6419
refl 6426
law 6429
subst 6428 904 263 5997 6430
+ 1 5637
= 6276 6432
refl 905
law 6434
subst 6433 143 6375 6384 6435
subst 6283 6426 6402 6431 6436
subst 6283 6402 6376 6425 6437
subst 6283 6376 6284 6401 6438
subst 6283 6284 908 6374 6439
mp 909 6282 6440
intro 6441
mp 6280 6281 6442
intro 6443
mp 6275 1654 6444
intro 6445
gen 6446
mp 920 1654 6447
intro 6448
dne 6449
mp 6265 1654 6450
intro 6451
gen 6452
mp 923 1654 6453
intro 6454
dne 6455
intro 6456
gen 6457
gen 6458
gen 6459
gen 6460
mp 1543 6254 6461
intro 6462
= 970 122
imp 6464 89
all 6465
imp 6466 89
+ 122 156
= 970 6468
imp 6469 89
all 6470
imp 6471 89
= 970 156
imp 6473 89
all 6474
imp 6475 89
= 907 5
imp 6477 89
all 6478
imp 6479 89
= 907 6320
imp 6481 89
all 6482
imp 6483 89
= 907 137
imp 6485 89
all 6486
imp 6487 89
imp 6484 6488
imp 6480 6489
= 1586 5
imp 6491 89
all 6492
imp 6493 89
= 1586 18
imp 6495 89
all 6496
imp 6497 89
= 1586 17
imp 6499 89
all 6500
imp 6501 89
imp 6498 6502
imp 6494 6503
all 6504
spec 1534 122 1654
spec 6505 17 6506
spec 6490 158 6507
= 158 158
spec 6474 5 1654
refl 158
law 6511
mp 6509 6510 6512
intro 6513
mp 6476 6508 6514
= 321 956
spec 6470 1 1654
= 968 1
= 1 6468
refl 956
law 6520
subst 6519 956 957 1654 6521
+ 0 968
= 1 6523
= 6523 1
+ 0 1136
spec 3 1136 1654
= 6523 2
spec 6099 1 6100
refl 957
law 6530
subst 6528 321 1136 6529 6531
subst 6525 6526 1136 6527 6532
subst 6524 957 1136 6533 6531
subst 6518 1136 957 6534 6529
subst 6518 957 956 6522 6535
mp 6516 6517 6536
intro 6537
mp 6472 6515 6538
mp 6467 1654 6539
intro 6540
gen 6541
mp 960 1654 6542
intro 6543
dne 6544
mp 325 1654 6545
intro 6546
gen 6547
mp 963 1654 6548
intro 6549
dne 6550
intro 6551
gen 6552
gen 6553
mp 1538 6463 6554
intro 6555
+ 5 17
= 321 6557
imp 6558 89
all 6559
imp 6560 89
= 970 17
imp 6562 89
all 6563
imp 6564 89
= 970 18
imp 6566 89
all 6567
imp 6568 89
= 970 5
imp 6570 89
all 6571
imp 6572 89
imp 6569 6573
imp 6565 6574
= 907 17
imp 6576 89
all 6577
imp 6578 89
= 907 18
imp 6580 89
all 6581
imp 6582 89
imp 6583 6480
imp 6579 6584
all 6585
spec 1297 17 1654
spec 6586 1 6587
spec 6575 5 6588
mp 1293 6589 1654
= 25 42
spec 15 5 1654
spec 6591 1 6592
subst 6573 8 13 6593 1654
mp 6561 6590 6594
intro 6595
intro 6596
gen 6597
gen 6598
gen 6599
mp 1535 6556 6600
intro 6601
imp 1358 1030
all 6603
all 6604
imp 6605 1377
imp 6606 89
imp 6607 89
imp 242 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
s 5753
+ 6617 1
= 6618 1504
imp 6619 89
all 6620
imp 6621 89
+ 1509 5753
= 17 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 6622 6628
imp 6629 89
imp 6630 89
imp 4236 6631
imp 6632 89
imp 6633 89
imp 242 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6616 6642
spec 897 1 1654
spec 896 51 6644
spec 6643 1 6645
spec 1388 1 1654
mp 1388 6646 6647
gen 6648
mp 1530 6602 6649
intro 6650
* 757 856
= 179 6652
imp 6653 89
all 6654
imp 6655 89
imp 6656 1198
all 6657
all 6658
* 579 628
s 6660
* 6661 5
s 6662
= 732 6663
imp 6664 89
all 6665
imp 6666 89
* 1 6663
+ 6668 122
= 17 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 6667 6674
imp 6675 89
imp 6676 89
imp 6659 6677
imp 6678 89
imp 6679 89
imp 242 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 1085 6688
all 6689
imp 1486 6690
all 6691
* 586 0
= 179 6693
imp 6694 89
all 6695
imp 6696 89
imp 6697 1105
all 6698
all 6699
* 262 0
s 6701
* 6702 5
s 6703
= 732 6704
imp 6705 89
all 6706
imp 6707 89
* 1 6704
+ 6709 122
= 17 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6708 6715
imp 6716 89
imp 6717 89
imp 6700 6718
imp 6719 89
imp 6720 89
imp 242 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 1057 6729
all 6730
ind 1486
* 757 0
= 179 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 1198
all 6738
all 6739
* 579 0
s 6741
* 6742 5
s 6743
= 732 6744
imp 6745 89
all 6746
imp 6747 89
* 1 6744
+ 6749 122
= 17 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6748 6755
imp 6756 89
imp 6757 89
imp 6740 6758
imp 6759 89
imp 6760 89
imp 242 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 4882 1058
spec 1060 5 1654
spec 6770 1 6771
mp 1057 6772 1654
subst 4896 1 51 6773 4913
imp 578 1198
all 6775
all 6776
= 227 1957
imp 6778 89
all 6779
imp 6780 89
+ 1962 51
= 17 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6781 6787
imp 6788 89
imp 6789 89
imp 6777 6790
imp 6791 89
imp 6792 89
imp 242 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
* 122 0
= 1 6802
mul0 17
law 6804
refl 6233
law 6806
subst 6803 6233 0 6805 6807
spec 297 122 1654
subst 6801 0 6233 6808 6809
subst 6769 51 1 6774 6810
intro 6811
gen 6812
mp 6731 6732 6813
imp 1305 2471
imp 6815 89
imp 6816 89
imp 242 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
= 5 1671
imp 6826 89
imp 6825 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 4835 6832
imp 860 1198
all 6834
all 6835
imp 6836 1074
imp 6837 89
imp 6838 89
imp 242 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 3594 1124
imp 6848 89
imp 6849 89
imp 242 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
= 5 2922
imp 6859 89
imp 6858 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6847 6865
all 6866
spec 1146 17 1654
spec 6867 5 6868
spec 6833 1 6869
mp 1085 6870 1654
* 790 1787
= 179 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 3591
all 6877
all 6878
* 586 630
s 6880
* 6881 5
s 6882
= 629 6883
imp 6884 89
all 6885
imp 6886 89
* 1 6883
+ 6888 137
= 17 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 6887 6894
imp 6895 89
imp 6896 89
imp 6879 6897
imp 6898 89
imp 6899 89
imp 242 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
* 1699 1759
= 179 6909
imp 6910 89
all 6911
imp 6912 89
imp 6913 3708
all 6914
all 6915
s 6652
* 6917 5
s 6918
= 732 6919
imp 6920 89
all 6921
imp 6922 89
* 1 6919
+ 6924 122
= 17 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6923 6930
imp 6931 89
imp 6932 89
imp 6916 6933
imp 6934 89
imp 6935 89
imp 242 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
subst 4924 5 1136 1654 4944
imp 578 3708
all 6946
all 6947
* 137 586
s 6949
+ 6950 1
= 6951 1957
imp 6952 89
all 6953
imp 6954 89
+ 1962 6949
= 17 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 6955 6961
imp 6962 89
imp 6963 89
imp 6948 6964
imp 6965 89
imp 6966 89
imp 242 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
+ 156 137
* 137 178
+ 1221 262
= 6978 1
+ 1568 137
* 262 366
= 1 6981
= 6981 1
* 137 2204
* 262 2246
= 6985 1
+ 137 1568
spec 5993 1568 5994
* 137 51
+ 6989 156
* 262 51
+ 6991 1221
= 6992 1
+ 137 156
+ 262 1221
= 6995 5991
refl 6994
law 6997
subst 6996 156 1568 6172 6998
= 6992 6176
spec 53 137 1654
refl 6990
law 7002
subst 7000 6989 137 7001 7003
subst 6993 6994 6987 6999 7004
* 262 299
+ 6991 907
= 7006 7007
* 579 8
+ 1584 1586
= 7009 7010
all 7011
spec 74 137 1654
spec 7012 51 7013
spec 7008 17 7014
subst 6986 6990 6987 7005 7015
subst 6986 6987 6980 6988 7016
= 6981 907
refl 6977
law 7019
subst 7018 178 2204 2304 7020
subst 6983 6984 6980 7017 7021
subst 6982 6977 6980 7022 7020
= 6978 5992
refl 6976
law 7025
subst 7024 156 1568 6172 7026
subst 6979 6980 6977 7023 7027
+ 856 1
= 7029 3667
imp 7030 89
all 7031
imp 7032 89
+ 3672 579
= 17 7034
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 7033 7039
imp 7040 89
imp 7041 89
imp 5101 7042
imp 7043 89
imp 7044 89
imp 242 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
* 1699 757
+ 7054 1699
= 179 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 3708
all 7060
all 7061
+ 1448 757
s 7063
* 7064 5
s 7065
= 2841 7066
imp 7067 89
all 7068
imp 7069 89
* 1 7066
+ 7071 2839
= 17 7072
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
imp 7070 7077
imp 7078 89
imp 7079 89
imp 7062 7080
imp 7081 89
imp 7082 89
imp 242 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 5184 7091
imp 750 5060
all 7093
all 7094
imp 7095 844
imp 7096 89
imp 7097 89
imp 242 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
* 1813 790
+ 7107 579
= 179 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 5060
all 7113
all 7114
* 790 586
+ 7116 137
s 7117
* 7118 5
s 7119
= 1223 7120
imp 7121 89
all 7122
imp 7123 89
* 1 7120
+ 7125 1221
= 17 7126
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 7124 7131
imp 7132 89
imp 7133 89
imp 7115 7134
imp 7135 89
imp 7136 89
imp 242 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7106 7145
all 7146
= 179 7116
imp 7148 89
all 7149
imp 7150 89
imp 7151 3591
all 7152
all 7153
s 5576
* 7155 5
s 7156
= 732 7157
imp 7158 89
all 7159
imp 7160 89
* 1 7157
+ 7162 122
= 17 7163
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 7161 7168
imp 7169 89
imp 7170 89
imp 7154 7171
imp 7172 89
imp 7173 89
imp 242 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
= 179 7054
imp 7183 89
all 7184
imp 7185 89
imp 7186 3708
all 7187
all 7188
s 1448
* 7190 5
s 7191
= 732 7192
imp 7193 89
all 7194
imp 7195 89
* 1 7192
+ 7197 122
= 17 7198
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
imp 7196 7203
imp 7204 89
imp 7205 89
imp 7189 7206
imp 7207 89
imp 7208 89
imp 242 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 750 5422
all 7218
all 7219
imp 7220 844
imp 7221 89
imp 7222 89
imp 242 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
* 1877 1699
+ 7232 579
= 179 7233
imp 7234 89
all 7235
imp 7236 89
imp 7237 5422
all 7238
all 7239
+ 7054 137
s 7241
* 7242 5
s 7243
= 1223 7244
imp 7245 89
all 7246
imp 7247 89
* 1 7244
+ 7249 1221
= 17 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 7248 7255
imp 7256 89
imp 7257 89
imp 7240 7258
imp 7259 89
imp 7260 89
imp 242 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 7231 7269
all 7270
all 7271
imp 7217 7272
* 5 2106
s 7274
+ 7275 1
= 7276 268
imp 7277 89
all 7278
imp 7279 89
+ 273 7274
= 137 7281
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
imp 7280 7286
imp 7287 89
imp 261 7288
imp 750 7289
all 7290
all 7291
imp 7292 844
imp 7293 89
imp 7294 89
imp 242 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 1217 7289
all 7304
all 7305
imp 7306 1241
imp 7307 89
imp 7308 89
imp 242 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7303 7317
all 7318
all 7319
imp 7106 7320
all 7321
spec 1258 262 1654
spec 7322 156 7323
spec 7273 1 7324
imp 6825 7217
spec 7326 1 1654
mp 1135 7327 1654
mp 7182 7325 7328
spec 7147 137 7329
spec 7092 122 7330
mp 7053 7331 1654
subst 6975 6976 6977 7028 7332
subst 6944 1136 5 6945 7333
intro 7334
mp 1137 1654 1654
intro 7336
intro 7337
mp 1139 1654 7338
intro 7339
dne 7340
mp 1137 7335 7341
intro 7342
mp 1135 1654 1654
intro 7344
intro 7345
mp 1139 1654 7346
intro 7347
dne 7348
mp 1135 7343 7349
intro 7350
mp 1140 7351 1654
mp 6908 1654 7352
intro 7353
gen 7354
mp 1142 6871 7355
intro 7356
dne 7357
intro 7358
gen 7359
intro 7360
gen 7361
mp 6692 6814 7362
intro 7363
gen 7364
gen 7365
gen 7366
mp 1491 6651 7367
intro 7368
= 226 51
= 51 226
= 227 226
imp 7372 89
all 7373
imp 7374 89
= 227 5
imp 7376 89
all 7377
imp 7378 89
= 51 1
imp 7380 89
imp 7379 7381
spec 199 51 1654
spec 7382 226 7383
spec 102 226 1654
mp 7375 7384 7385
= 1 226
refl 226
law 7388
subst 7387 226 51 1654 7389
mp 7371 7386 7390
intro 7391
* 226 1
= 7393 51
imp 7394 89
all 7395
imp 7396 89
spec 1278 226 1654
= 7393 1434
imp 7399 89
all 7400
imp 7401 89
= 7393 5
imp 7403 89
all 7404
imp 7405 89
= 7393 17
imp 7407 89
all 7408
imp 7409 89
= 7393 18
imp 7411 89
all 7412
imp 7413 89
imp 7414 7406
imp 7410 7415
all 7416
spec 1297 226 1654
spec 7417 1 7418
spec 7416 51 7419
imp 1358 1405
all 7421
all 7422
+ 1502 1
= 7424 1363
imp 7425 89
all 7426
imp 7427 89
+ 1368 226
= 17 7429
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 7428 7434
imp 7435 89
imp 7436 89
imp 7423 7437
imp 7438 89
imp 7439 89
imp 242 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 1728 7406
imp 7448 7449
imp 560 7450
= 629 1363
imp 7452 89
all 7453
imp 7454 89
+ 1368 137
= 17 7456
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 7455 7461
imp 7462 89
imp 7463 89
imp 7423 7464
imp 7465 89
imp 7466 89
imp 242 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 2482 955
imp 7475 7476
imp 427 7477
all 7478
imp 1728 955
imp 7475 7480
imp 560 7481
all 7482
all 7483
imp 2458 1321
imp 7485 89
imp 7486 89
imp 242 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
imp 7495 7480
imp 142 7496
all 7497
all 7498
all 7499
spec 1353 226 1654
spec 7500 51 7501
spec 7484 5 7502
spec 7479 226 7503
spec 7451 1 7504
imp 2482 312
spec 1731 17 1738
spec 7506 5 7507
mp 1419 7508 1654
mp 308 7505 7509
spec 1388 226 1654
mp 7448 7510 7511
mp 1433 7512 1654
mp 7406 7420 7513
= 59 2249
imp 7515 89
all 7516
imp 7517 89
subst 7518 122 226 1654 1654
mp 7402 7514 7519
mp 7397 7398 7520
mp 7370 7392 7521
intro 7522
intro 7523
intro 7524
intro 7525
gen 7526
gen 7527
gen 7528
gen 7529
mp 1447 7369 7530
intro 7531
spec 56 1 1654
= 6618 1363
imp 7534 89
all 7535
imp 7536 89
+ 1368 5753
= 17 7538
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
imp 7537 7543
imp 7544 89
imp 7545 89
imp 6605 7546
imp 7547 89
imp 7548 89
imp 242 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 1057 7557
spec 896 0 6644
spec 7558 51 7559
spec 297 1 1654
mp 297 7560 7561
subst 6616 55 1 7533 7562
gen 7563
mp 1389 7532 7564
intro 7565
imp 750 3708
all 7567
all 7568
imp 7569 844
imp 7570 89
imp 7571 89
imp 242 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
all 7581
imp 7106 89
all 7583
imp 7584 89
spec 902 262 1654
spec 7585 1 7586
imp 4998 3681
imp 7588 89
imp 7589 89
imp 242 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
s 5305
+ 7599 1
= 7600 3667
imp 7601 89
all 7602
imp 7603 89
+ 3672 5305
= 17 7605
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
imp 7604 7610
imp 7611 89
imp 7612 89
imp 4998 7613
imp 7614 89
imp 7615 89
imp 242 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
* 586 137
s 7625
+ 7626 1
= 7627 1761
imp 7628 89
all 7629
imp 7630 89
+ 1766 7625
= 17 7632
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 7631 7637
imp 7638 89
imp 7639 89
imp 5373 7640
imp 7641 89
imp 7642 89
imp 242 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 5373 5173
imp 7652 89
imp 7653 89
imp 242 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 7662 6518
imp 7651 7663
imp 5425 1862
imp 7665 89
imp 7666 89
imp 242 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 114
imp 5449 7676
all 7677
imp 1089 7289
all 7679
all 7680
imp 7681 1165
imp 7682 89
imp 7683 89
imp 242 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7681 1124
imp 7693 89
imp 7694 89
imp 242 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 114
imp 7692 7704
all 7705
all 7706
spec 1181 579 1654
spec 7707 137 7708
spec 7678 321 7709
spec 7664 17 7710
imp 578 5060
all 7712
all 7713
= 7627 1957
imp 7715 89
all 7716
imp 7717 89
+ 1962 7625
= 17 7719
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
imp 7718 7724
imp 7725 89
imp 7726 89
imp 7714 7727
imp 7728 89
imp 7729 89
imp 242 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
+ 1813 586
= 179 7739
imp 7740 89
all 7741
imp 7742 89
imp 7743 5060
all 7744
all 7745
* 586 122
s 7747
+ 7748 1
+ 790 262
s 7750
* 7751 5
s 7752
= 7749 7753
imp 7754 89
all 7755
imp 7756 89
* 1 7753
+ 7758 7747
= 17 7759
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 7757 7764
imp 7765 89
imp 7766 89
imp 7746 7767
imp 7768 89
imp 7769 89
imp 242 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 5074 7778
+ 1877 579
= 179 7780
imp 7781 89
all 7782
imp 7783 89
imp 7784 5422
all 7785
all 7786
* 757 122
s 7788
+ 7789 1
+ 1699 137
s 7791
* 7792 5
s 7793
= 7790 7794
imp 7795 89
all 7796
imp 7797 89
* 1 7794
+ 7799 7788
= 17 7800
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
imp 7798 7805
imp 7806 89
imp 7807 89
imp 7787 7808
imp 7809 89
imp 7810 89
imp 242 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 7231 7819
all 7820
= 7029 1761
imp 7822 89
all 7823
imp 7824 89
+ 1766 579
= 17 7826
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
imp 7825 7831
imp 7832 89
imp 7833 89
imp 5160 7834
imp 7835 89
imp 7836 89
imp 242 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
+ 2042 579
= 179 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 7289
all 7851
all 7852
+ 1813 137
s 7854
* 7855 5
s 7856
= 1223 7857
imp 7858 89
all 7859
imp 7860 89
* 1 7857
+ 7862 1221
= 17 7863
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
imp 7861 7868
imp 7869 89
imp 7870 89
imp 7853 7871
imp 7872 89
imp 7873 89
imp 242 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7303 7882
all 7883
all 7884
imp 5463 7885
* 5 3152
s 7887
+ 7888 1
= 7889 268
imp 7890 89
all 7891
imp 7892 89
+ 273 7887
= 137 7894
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
imp 7893 7899
imp 7900 89
imp 261 7901
imp 750 7902
all 7903
all 7904
imp 7905 844
imp 7906 89
imp 7907 89
imp 242 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 1217 7902
all 7917
all 7918
imp 7919 1241
imp 7920 89
imp 7921 89
imp 242 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7916 7930
all 7931
all 7932
imp 7231 7933
all 7934
spec 1258 579 1654
spec 7935 262 7936
spec 7886 122 7937
mp 7845 7938 1654
spec 7821 5 7939
spec 7779 1 7940
mp 7580 7941 1654
subst 7738 542 137 1654 7942
mp 7624 7711 7943
mp 7598 7944 1654
= 321 321
= 970 968
imp 7947 89
spec 7948 1 1654
refl 321
law 7950
mp 7946 7949 7951
intro 7952
subst 6480 321 17 7945 7953
mp 6467 1654 7954
intro 7955
gen 7956
mp 7582 7587 7957
intro 7958
dne 7959
mp 325 1654 7960
intro 7961
gen 7962
mp 141 1654 7963
intro 7964
dne 7965
intro 7966
intro 7967
intro 7968
gen 7969
gen 7970
gen 7971
gen 7972
gen 7973
mp 1354 7566 7974
intro 7975
= 970 906
imp 7977 89
all 7978
= 907 122
imp 7980 89
all 7981
imp 7982 89
+ 6257 1
= 7984 137
imp 7985 89
all 7986
imp 7987 89
= 17 0
subst 5212 17 0 1654 5214
spec 97 137 1654
subst 6494 0 17 7990 7991
intro 7992
= 123 0
imp 7994 89
all 7995
imp 7996 89
spec 1284 17 1654
+ 0 137
= 6317 7999
imp 8000 89
all 8001
imp 8002 89
+ 0 5
= 6321 8004
imp 8005 89
all 8006
imp 8007 89
= 138 0
imp 8009 89
all 8010
imp 8011 89
imp 8008 8012
+ 542 1
= 8014 18
imp 8015 89
all 8016
imp 8017 89
= 5991 17
imp 8019 89
all 8020
imp 8021 89
imp 8018 8022
all 8023
spec 176 17 1654
spec 8024 0 8025
spec 8013 122 8026
= 7984 7999
imp 8028 89
all 8029
imp 8030 89
= 6317 6257
imp 8032 89
all 8033
imp 8034 89
+ 137 262
+ 8036 1
= 8037 6267
imp 8038 89
all 8039
imp 8040 89
+ 6267 1
= 8042 5
imp 8043 89
all 8044
imp 8045 89
= 8037 5
imp 8047 89
all 8048
imp 8049 89
imp 8046 8050
imp 8041 8051
+ 0 122
+ 262 579
+ 8054 1
= 8055 17
imp 8056 89
all 8057
imp 8058 89
= 8055 5
imp 8060 89
all 8061
imp 8062 89
imp 118 8063
imp 8059 8064
all 8065
spec 135 6290 1654
spec 8066 906 8067
spec 8052 8053 8068
= 6290 906
= 6296 1
imp 8071 8050
spec 120 6290 1654
spec 8072 906 8073
= 1 6257
refl 906
law 8076
subst 8075 906 6290 6337 8077
mp 8070 8074 8078
mp 8035 8069 8079
= 138 7999
imp 8081 89
all 8082
imp 8083 89
= 8042 262
imp 8085 89
all 8086
imp 8087 89
= 5991 5
imp 8089 89
all 8090
imp 8091 89
imp 8092 8046
imp 8088 8093
+ 579 262
+ 8095 1
= 8096 17
imp 8097 89
all 8098
imp 8099 89
= 8096 5
imp 8101 89
all 8102
imp 8103 89
imp 118 8104
imp 8100 8105
all 8106
spec 135 906 1654
spec 8107 122 8108
spec 8094 8053 8109
mp 7988 8110 1654
= 122 8053
= 137 1
imp 8113 8092
spec 120 122 1654
spec 8114 8053 8115
= 1 7999
spec 3 122 1654
refl 8053
law 8119
subst 8117 8053 122 8118 8120
mp 8112 8116 8121
mp 8084 8111 8122
mp 8031 8080 8123
mp 8003 8027 8124
mp 7997 7998 8125
mp 7989 7993 8126
intro 8127
+ 904 1
= 8129 137
imp 8130 89
all 8131
imp 8132 89
= 7984 904
imp 8134 89
all 8135
imp 8136 89
= 8042 5637
imp 8138 89
all 8139
imp 8140 89
+ 5637 1
= 8142 5
imp 8143 89
all 8144
imp 8145 89
imp 8146 8046
imp 8141 8147
spec 8107 970 8108
spec 8148 122 8149
= 906 970
= 6257 1
imp 8152 8046
spec 120 906 1654
spec 8153 970 8154
= 1 904
refl 970
law 8157
subst 8156 970 906 1654 8158
mp 8151 8155 8159
mp 8137 8150 8160
+ 5639 1
= 8162 137
imp 8163 89
all 8164
imp 8165 89
= 8129 5639
imp 8167 89
all 8168
imp 8169 89
= 8142 5305
imp 8171 89
all 8172
imp 8173 89
+ 5305 1
= 8175 5
imp 8176 89
all 8177
imp 8178 89
imp 8179 8146
imp 8174 8180
+ 7747 1
= 8182 17
imp 8183 89
all 8184
imp 8185 89
= 8182 5
imp 8187 89
all 8188
imp 8189 89
imp 118 8190
imp 8186 8191
all 8192
spec 135 970 1654
spec 8193 968 8194
spec 8181 122 8195
= 5991 262
imp 8197 89
all 8198
imp 8199 89
+ 579 1
= 8201 579
imp 8202 89
all 8203
imp 8204 89
= 8142 1584
imp 8206 89
all 8207
imp 8208 89
imp 118 8209
imp 8205 8210
+ 586 1
= 8212 586
imp 8213 89
all 8214
imp 8215 89
+ 5657 1
= 8217 1631
imp 8218 89
all 8219
imp 8220 89
imp 118 8221
imp 8216 8222
all 8223
= 4044 122
imp 8225 89
all 8226
imp 8227 89
* 757 17
+ 8229 1
= 8230 158
imp 8231 89
all 8232
imp 8233 89
imp 118 8234
imp 8228 8235
all 8236
all 8237
spec 167 137 1654
spec 8238 137 8239
spec 8224 1 8240
spec 8211 5 8241
spec 102 137 1654
mp 8200 8242 8243
imp 355 347
spec 216 5 1654
spec 8245 1 8246
mp 210 8247 1654
mp 214 8244 8248
mp 8170 8196 8249
= 968 122
= 5639 1
imp 8252 8179
spec 120 968 1654
spec 8253 122 8254
mp 8251 8255 1654
mp 8166 8250 8256
mp 8133 8161 8257
mp 7988 8128 8258
mp 7983 1654 8259
intro 8260
= 1586 137
imp 8262 89
all 8263
imp 8264 89
spec 8263 1 1654
+ 137 907
= 8267 6257
= 6335 5919
= 1584 137
imp 8269 8270
+ 1 5657
= 8272 13
= 5657 5
imp 8273 8274
all 8275
spec 46 907 1654
spec 8276 122 8277
spec 8271 137 8278
= 1585 1
+ 5639 907
+ 5305 1584
= 8282 1
* 262 25
* 579 145
= 8285 1
= 8285 1586
refl 8284
law 8288
subst 8287 25 5 1654 8289
subst 8286 904 6257 1654 8290
= 1 8285
* 579 123
+ 5305 1586
= 8293 8294
* 586 8
+ 1631 1633
= 8296 8297
all 8298
spec 74 262 1654
spec 8299 17 8300
spec 8295 1 8301
subst 8292 8284 8281 8302 8289
subst 8283 8284 6257 8291 8303
= 1585 6335
= 1 5305
refl 5639
law 8307
subst 8306 5639 137 1654 8308
refl 8267
law 8310
subst 8305 137 5639 8309 8311
subst 8280 8281 6257 8304 8312
mp 8268 8279 8313
mp 7980 8266 8314
intro 8315
mp 8265 1654 8316
intro 8317
gen 8318
mp 117 1654 8319
intro 8320
dne 8321
mp 7983 1654 8322
intro 8323
mp 210 8261 8324
intro 8325
dne 8326
mp 7983 1654 8327
intro 8328
gen 8329
mp 7979 1654 8330
intro 8331
dne 8332
mp 6565 1654 8333
intro 8334
gen 8335
mp 324 1654 8336
intro 8337
dne 8338
intro 8339
intro 8340
gen 8341
gen 8342
gen 8343
mp 1298 7976 8344
intro 8345
spec 224 1 1654
spec 223 0 8347
mp 1283 8348 1654
spec 107 1 1654
mp 107 8349 8350
intro 8351
gen 8352
mp 1285 8346 8353
intro 8354
spec 1272 1 1654
spec 1271 51 8356
mp 1277 8357 1654
spec 92 1 1654
mp 92 8358 8359
intro 8360
gen 8361
mp 1279 8355 8362
intro 8363
= 5 0
imp 8365 89
= 17 1
imp 347 8367
imp 131 8368
spec 224 5 1654
spec 8369 1 8370
imp 202 131
imp 1293 8372
spec 1262 5 1654
spec 8373 1 8374
mp 955 8375 1654
mp 202 8376 1654
mp 118 8371 8377
spec 1262 1 1654
spec 1261 5 8379
mp 351 8380 1654
mp 8366 8381 1654
mp 214 8378 8382
mp 114 1654 8383
intro 8384
subst 4924 5 0 1654 4944
subst 114 0 5 8386 1654
intro 8387
= 48 17
imp 8389 89
all 8390
imp 8391 89
spec 1268 5 1654
subst 483 1 0 1654 1654
mp 8392 8393 8394
mp 8365 8388 8395
subst 4896 1 5 8396 4913
mp 114 1654 8397
intro 8398
mp 202 8385 8399
intro 8400
dne 8401
mp 114 1654 8402
intro 8403
subst 4896 1 0 1654 4913
subst 8367 0 1 8405 1654
intro 8406
spec 1268 1 1654
subst 351 5 0 1654 1654
mp 1267 8408 8409
mp 201 8407 8410
mp 114 1654 8411
intro 8412
mp 8366 8404 8413
intro 8414
dne 8415
intro 8416
intro 8417
gen 8418
gen 8419
mp 1273 8364 8420
intro 8421
spec 49 1 1654
* 0 5
= 1 8424
refl 48
law 8426
subst 8425 48 5 1654 8427
subst 8367 48 0 8423 8428
mp 8365 1654 8429
intro 8430
gen 8431
mp 1266 1654 8432
intro 8433
dne 8434
intro 8435
gen 8436
mp 1269 8422 8437
intro 8438
+ 158 1
= 8440 17
imp 8441 89
all 8442
imp 8443 89
= 123 158
imp 8445 89
all 8446
imp 8447 89
= 138 156
imp 8449 89
all 8450
imp 8451 89
= 157 5
imp 8453 89
all 8454
imp 8455 89
imp 8456 702
imp 8452 8457
imp 118 8092
imp 8022 8459
all 8460
spec 135 17 1654
spec 8461 70 8462
spec 8458 5 8463
= 138 968
imp 8465 89
all 8466
imp 8467 89
imp 312 8468
spec 342 17 1654
spec 8469 1 8470
= 0 1
imp 8472 89
imp 8473 312
imp 107 8474
spec 220 0 1654
spec 8475 1 8476
mp 107 8477 8350
refl 0
law 8479
subst 201 0 1 1654 8480
mp 201 1654 8481
intro 8482
mp 8473 8478 8483
mp 312 8471 8484
mp 8448 8464 8485
= 158 1
imp 8487 8456
spec 120 70 1654
spec 8488 5 8489
mp 952 8490 1654
mp 8444 8486 8491
intro 8492
= 158 321
refl 70
law 8495
subst 8494 1 0 1654 8496
subst 8487 6233 0 6805 8497
= 1 158
subst 8499 70 5 1654 8496
subst 8367 70 0 8498 8500
mp 8365 1654 8501
intro 8502
mp 202 8493 8503
mp 127 1654 8504
intro 8505
gen 8506
mp 954 1654 8507
intro 8508
dne 8509
intro 8510
intro 8511
gen 8512
gen 8513
mp 1263 8439 8514
intro 8515
+ 757 856
= 179 8517
imp 8518 89
all 8519
imp 8520 89
imp 8521 1198
all 8522
all 8523
+ 579 628
s 8525
* 8526 5
s 8527
= 1223 8528
imp 8529 89
all 8530
imp 8531 89
* 1 8528
+ 8533 1221
= 17 8534
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
imp 8532 8539
imp 8540 89
imp 8541 89
imp 8524 8542
imp 8543 89
imp 8544 89
imp 242 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 6847 8553
all 8554
imp 1254 8555
all 8556
+ 586 0
= 179 8558
imp 8559 89
all 8560
imp 8561 89
imp 8562 1105
all 8563
all 8564
+ 262 0
s 8566
* 8567 5
s 8568
= 2841 8569
imp 8570 89
all 8571
imp 8572 89
* 1 8569
+ 8574 2839
= 17 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8573 8580
imp 8581 89
imp 8582 89
imp 8565 8583
imp 8584 89
imp 8585 89
imp 242 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 4907 8594
all 8595
ind 1254
+ 757 0
= 179 8598
imp 8599 89
all 8600
imp 8601 89
imp 8602 1198
all 8603
all 8604
+ 579 0
s 8606
* 8607 5
s 8608
= 732 8609
imp 8610 89
all 8611
imp 8612 89
* 1 8609
+ 8614 122
= 17 8615
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 8613 8620
imp 8621 89
imp 8622 89
imp 8605 8623
imp 8624 89
imp 8625 89
imp 242 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
= 1 69
= 70 17
spec 4939 1 4940
mp 4907 8637 1654
subst 4896 1 51 8638 4913
subst 8636 51 1 8639 2552
refl 59
law 8641
subst 8635 59 5 8640 8642
= 3447 1957
imp 8644 89
all 8645
imp 8646 89
+ 1962 262
= 17 8648
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
imp 8647 8653
imp 8654 89
imp 8655 89
imp 6777 8656
imp 8657 89
imp 8658 89
imp 242 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
= 1 2290
refl 2288
law 8669
subst 8668 2288 17 2294 8670
subst 8667 17 2288 8671 1654
subst 8634 5 59 8643 8672
intro 8673
gen 8674
mp 8596 8597 8675
imp 2315 3591
all 8677
all 8678
imp 8679 4824
imp 8680 89
imp 8681 89
imp 242 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 1302 3708
all 8691
all 8692
imp 8693 2471
imp 8694 89
imp 8695 89
imp 242 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 5024
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 8690 8709
spec 5084 5 5085
spec 8710 1 8711
mp 6847 8712 1654
+ 790 1787
= 179 8714
imp 8715 89
all 8716
imp 8717 89
imp 8718 3591
all 8719
all 8720
+ 1457 1
+ 586 630
s 8723
* 8724 5
s 8725
= 8722 8726
imp 8727 89
all 8728
imp 8729 89
* 1 8726
+ 8731 1456
= 17 8732
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
imp 8730 8737
imp 8738 89
imp 8739 89
imp 8721 8740
imp 8741 89
imp 8742 89
imp 242 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
+ 1699 1759
= 179 8752
imp 8753 89
all 8754
imp 8755 89
imp 8756 3708
all 8757
all 8758
s 8517
* 8760 5
s 8761
= 732 8762
imp 8763 89
all 8764
imp 8765 89
* 1 8762
+ 8767 122
= 17 8768
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 8766 8773
imp 8774 89
imp 8775 89
imp 8759 8776
imp 8777 89
imp 8778 89
imp 242 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
* 321 262
* 968 579
= 8789 1
* 122 2922
* 137 1015
= 8792 970
subst 4924 5 2922 1654 4944
refl 8791
law 8795
subst 8793 2922 5 8794 8796
* 1 864
= 1 8792
= 8792 1
* 1136 262
* 5 137
* 8802 1
* 5 970
= 8803 8804
spec 85 122 5826
spec 8805 262 8806
= 8789 2997
refl 8788
law 8809
subst 8808 321 1136 6529 8810
= 1 8789
* 904 1
* 262 59
= 8813 8814
all 8815
spec 86 122 1654
spec 8816 1 8817
spec 5893 262 8818
subst 8812 8788 8791 8819 8810
subst 8800 8788 8801 8811 8820
subst 8800 8801 8798 8807 8821
subst 8799 8791 8798 8822 8796
subst 8790 8801 8798 8807 8811
subst 8790 8798 8791 8823 8824
subst 8790 8791 158 8797 8825
* 7625 790
s 8827
+ 8828 1
= 8829 1957
imp 8830 89
all 8831
imp 8832 89
+ 1962 8827
= 17 8834
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
imp 8833 8839
imp 8840 89
imp 8841 89
imp 6948 8842
imp 8843 89
imp 8844 89
imp 242 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
s 143
+ 137 178
s 6255
= 8856 1
+ 51 6375
+ 262 366
= 1 8859
= 8859 1
+ 137 2204
+ 262 2246
= 8863 1
+ 51 143
+ 51 6255
= 8866 299
refl 8865
law 8868
subst 8867 143 6375 6384 8869
+ 262 299
+ 51 5991
= 8871 8872
+ 579 8
+ 5 8201
= 8874 8875
all 8876
spec 34 137 1654
spec 8877 51 8878
spec 8873 17 8879
subst 8864 8865 8858 8870 8880
= 8859 5991
refl 8855
law 8883
subst 8882 178 2204 2304 8884
subst 8861 8862 8858 8881 8885
subst 8860 8855 8858 8886 8884
+ 6375 51
+ 6403 51
= 8889 1
+ 51 137
+ 17 8891
+ 122 299
= 8893 2261
spec 6306 51 6307
spec 8894 137 8895
+ 17 4423
+ 262 51
+ 122 8898
= 8899 123
spec 5993 51 5994
refl 8897
law 8902
subst 8900 4423 8891 8901 8903
spec 6421 51 6422
subst 8890 8897 8892 8904 8905
subst 8890 8892 8858 8896 8906
s 6375
= 1 8889
+ 6375 0
s 8910
+ 6403 0
s 8912
= 8913 203
add0 6375
law 8915
refl 8911
law 8917
subst 8914 8910 6375 8916 8918
addS 6375 0
law 8920
subst 8890 8911 8908 8919 8921
refl 8888
law 8923
subst 8909 8888 8908 8922 8924
= 8856 203
refl 8854
law 8927
subst 8926 143 6375 6384 8928
subst 8857 8908 8888 8925 8929
subst 8857 8888 8858 8907 8930
subst 8857 8858 8855 8887 8931
+ 790 586
= 179 8933
imp 8934 89
all 8935
imp 8936 89
imp 8937 3591
all 8938
all 8939
+ 586 262
s 8941
* 8942 5
s 8943
= 7600 8944
imp 8945 89
all 8946
imp 8947 89
* 1 8944
+ 8949 5305
= 17 8950
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
imp 8948 8955
imp 8956 89
imp 8957 89
imp 8940 8958
imp 8959 89
imp 8960 89
imp 242 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
+ 1699 757
= 179 8970
imp 8971 89
all 8972
imp 8973 89
imp 8974 3708
all 8975
all 8976
s 1213
* 8978 5
s 8979
= 732 8980
imp 8981 89
all 8982
imp 8983 89
* 1 8980
+ 8985 122
= 17 8986
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 8984 8991
imp 8992 89
imp 8993 89
imp 8977 8994
imp 8995 89
imp 8996 89
imp 242 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
s 8970
= 179 9006
imp 9007 89
all 9008
imp 9009 89
imp 9010 3708
all 9011
all 9012
* 122 790
s 9014
+ 9015 1
s 8978
* 9017 5
s 9018
= 9016 9019
imp 9020 89
all 9021
imp 9022 89
* 1 9019
+ 9024 9014
= 17 9025
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 9023 9030
imp 9031 89
imp 9032 89
imp 9013 9033
imp 9034 89
imp 9035 89
imp 242 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
imp 9005 9044
imp 860 5060
all 9046
all 9047
* 122 1699
s 9049
+ 9050 1
= 9051 869
imp 9052 89
all 9053
imp 9054 89
+ 874 9049
= 17 9056
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
imp 9055 9061
imp 9062 89
imp 9063 89
imp 9048 9064
imp 9065 89
imp 9066 89
imp 242 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
imp 7106 9075
all 9076
spec 897 262 1654
spec 9077 143 9078
spec 9045 321 9079
= 7749 8980
imp 9081 89
all 9082
imp 9083 89
+ 8985 7747
= 17 9085
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
imp 9084 9090
imp 9091 89
imp 9092 89
imp 8977 9093
imp 9094 89
imp 9095 89
imp 242 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
imp 8704 9104
spec 9105 1 1654
mp 6858 9106 1654
mp 8969 9080 9107
subst 8853 8854 8855 8932 9108
subst 8787 8788 158 8826 9109
intro 9110
mp 6859 1654 1654
intro 9112
intro 9113
mp 6861 1654 9114
intro 9115
dne 9116
mp 6859 9111 9117
intro 9118
mp 6858 1654 1654
intro 9120
intro 9121
mp 6861 1654 9122
intro 9123
dne 9124
mp 6858 9119 9125
intro 9126
mp 6862 9127 1654
mp 8751 1654 9128
intro 9129
gen 9130
mp 6864 8713 9131
intro 9132
dne 9133
intro 9134
gen 9135
intro 9136
gen 9137
mp 8557 8676 9138
intro 9139
gen 9140
gen 9141
gen 9142
mp 1259 8516 9143
intro 9144
imp 4811 4797
imp 9146 89
imp 9147 89
imp 242 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 4835 114
imp 9156 9157
all 9158
all 9159
imp 1180 9160
all 9161
imp 4871 4857
imp 9163 89
imp 9164 89
imp 242 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 4882 114
imp 9173 9174
all 9175
all 9176
ind 1180
spec 4908 5 4909
mp 9173 9179 1654
subst 8367 51 1 4914 9180
intro 9181
intro 9182
gen 9183
gen 9184
mp 9177 9178 9185
= 17 1671
imp 9187 89
imp 6825 9188
imp 9189 89
imp 9190 89
all 9191
imp 5119 2372
imp 9193 89
imp 9194 89
imp 242 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
imp 5112 6860
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 9203 9208
imp 860 3591
all 9210
all 9211
imp 9212 1074
imp 9213 89
imp 9214 89
imp 242 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 3711 1124
imp 9224 89
imp 9225 89
imp 242 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9234 5024
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
imp 9223 9239
all 9240
spec 1146 122 1654
spec 9241 17 9242
spec 9209 5 9243
mp 9156 9244 1654
= 122 17
= 5943 1
subst 5212 17 2922 5481 5214
= 5943 2997
imp 5101 5359
imp 9250 89
imp 9251 89
imp 242 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 5160 5386
imp 9261 89
imp 9262 89
imp 242 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 5184 8367
imp 9271 9272
imp 5452 5438
imp 9274 89
imp 9275 89
imp 242 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 5463 114
imp 9284 9285
all 9286
spec 9287 5 1654
spec 9273 1 9288
= 122 263
imp 9290 89
imp 9260 9291
mp 9260 1654 1654
intro 9293
intro 9294
mp 9292 1654 9295
intro 9296
dne 9297
mp 9260 9289 9298
mp 5112 9299 5489
refl 263
law 9301
subst 9249 5 1 9300 9302
subst 9247 2922 17 9248 9303
mp 9290 1654 1654
intro 9305
intro 9306
mp 9292 1654 9307
intro 9308
dne 9309
subst 8113 263 17 9304 9310
mp 9246 1654 9311
intro 9312
gen 9313
mp 5116 5193 9314
intro 9315
dne 9316
mp 37 1654 9317
intro 9318
gen 9319
mp 9192 9245 9320
intro 9321
dne 9322
intro 9323
intro 9324
gen 9325
gen 9326
intro 9327
gen 9328
mp 9162 9186 9329
gen 9330
mp 1182 9145 9331
intro 9332
imp 1085 312
all 9334
imp 1149 9335
all 9336
imp 1057 312
all 9338
ind 1149
spec 102 51 1654
subst 312 51 1 6774 9341
intro 9342
gen 9343
mp 9339 9340 9344
subst 4924 5 1136 7341 4944
spec 319 1 1654
spec 318 122 9347
imp 6825 312
spec 9349 1 1654
mp 1135 9350 7349
mp 312 9348 9351
mp 427 9352 1654
subst 312 1136 5 9346 9353
mp 308 1654 9354
intro 9355
gen 9356
mp 1142 6871 9357
intro 9358
dne 9359
intro 9360
gen 9361
intro 9362
gen 9363
mp 9337 9345 9364
intro 9365
gen 9366
mp 1152 9333 9367
intro 9368
imp 9192 89
= 122 2922
imp 9371 89
imp 5112 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
* 630 17
s 9378
= 7 9379
imp 9380 89
all 9381
imp 9382 89
* 1 9379
+ 9384 5
= 122 9385
imp 9386 89
all 9387
imp 9388 89
imp 9389 89
imp 9383 9390
imp 9391 89
imp 9392 89
all 9393
= 262 254
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
imp 252 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
all 9404
spec 403 5 1654
spec 9405 1 9406
spec 401 122 9407
= 137 2997
imp 9409 89
imp 5184 9410
imp 9411 89
imp 9412 89
all 9413
imp 9414 89
spec 9413 1 1654
= 137 235
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
imp 233 9421
imp 9422 89
= 579 254
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
imp 252 9428
imp 9429 89
= 579 1190
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
imp 1189 9435
imp 9436 89
imp 9430 9437
imp 1302 9438
all 9439
all 9440
= 179 1307
imp 9442 89
all 9443
imp 9444 89
+ 1312 17
= 137 9446
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
imp 9445 9451
imp 9452 89
imp 9453 89
imp 9441 9454
imp 9455 89
imp 9456 89
imp 9423 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
spec 5110 17 1654
* 51 17
s 9464
= 227 9465
imp 9466 89
all 9467
imp 9468 89
* 1 9465
+ 9470 51
= 122 9471
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
imp 9469 9476
imp 9477 89
* 266 137
s 9479
= 1092 9480
imp 9481 89
all 9482
imp 9483 89
* 1 9480
+ 9485 1090
= 262 9486
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
imp 9484 9491
imp 9492 89
imp 814 9493
imp 1089 9494
all 9495
all 9496
imp 9497 9393
imp 9498 89
imp 9499 89
imp 9478 9500
imp 9501 89
spec 9460 5 1654
mp 9478 1654 1654
= 732 1759
imp 9505 89
all 9506
imp 9507 89
= 7 451
imp 9509 89
all 9510
imp 9511 89
* 1 451
+ 9513 5
= 579 9514
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
imp 9512 9519
imp 9520 89
* 2201 262
s 9522
= 1185 9523
imp 9524 89
all 9525
imp 9526 89
* 1 9523
+ 9528 1183
= 579 9529
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
imp 9527 9534
imp 9535 89
imp 9521 9536
imp 9508 9537
* 266 579
s 9539
= 3578 9540
imp 9541 89
all 9542
imp 9543 89
* 1 9540
+ 9545 3576
= 586 9546
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
imp 9544 9551
imp 9552 89
imp 595 9553
imp 3726 9554
all 9555
spec 9556 5 1654
spec 9538 1 9557
= 8212 1787
imp 9559 89
all 9560
imp 9561 89
= 732 757
imp 9563 89
all 9564
imp 9565 89
= 4044 5
imp 9567 89
all 9568
imp 9569 89
= 732 5
imp 9571 89
all 9572
imp 9573 89
imp 9570 9574
imp 9566 9575
= 629 17
imp 9577 89
all 9578
imp 9579 89
= 629 5
imp 9581 89
all 9582
imp 9583 89
imp 118 9584
imp 9580 9585
all 9586
spec 135 6 1654
spec 9587 579 9588
spec 9576 856 9589
mp 1089 9590 1654
spec 112 579 1654
mp 9562 9591 9592
mp 2315 9558 9593
mp 814 9594 1654
intro 9595
intro 9596
gen 9597
gen 9598
mp 9497 1654 9599
mp 9392 9600 1654
intro 9601
mp 9499 9504 9602
intro 9603
mp 9502 9503 9604
intro 9605
mp 9462 9463 9606
intro 9607
mp 5112 1654 9608
* 2321 17
s 9610
= 1017 9611
imp 9612 89
all 9613
imp 9614 89
* 1 9611
+ 9616 1015
= 122 9617
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
imp 9615 9622
imp 9623 89
= 629 9611
imp 9625 89
all 9626
imp 9627 89
+ 9616 137
= 122 9629
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
imp 9628 9634
imp 9635 89
* 2356 122
s 9637
= 3447 9638
imp 9639 89
all 9640
imp 9641 89
* 1 9638
+ 9643 262
= 137 9644
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
imp 9642 9649
imp 9650 89
= 7 9638
imp 9652 89
all 9653
imp 9654 89
+ 9643 5
= 137 9656
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
imp 9655 9661
imp 9662 89
imp 9663 8113
imp 9651 9664
* 3730 137
s 9666
= 179 9667
imp 9668 89
all 9669
imp 9670 89
* 1 9667
+ 9672 17
= 262 9673
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
imp 9671 9678
imp 9679 89
= 7 9667
imp 9681 89
all 9682
imp 9683 89
+ 9672 5
= 262 9685
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 9684 9690
imp 9691 89
imp 9692 114
imp 9680 9693
all 9694
= 179 451
imp 9696 89
all 9697
imp 9698 89
+ 9513 17
= 579 9700
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
imp 9699 9705
imp 9706 89
imp 9521 114
imp 9707 9708
all 9709
all 9710
= 586 529
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 527 9716
imp 9717 89
= 586 684
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
imp 683 9723
imp 9724 89
imp 9725 114
imp 9718 9726
all 9727
all 9728
all 9729
spec 697 17 1654
spec 9730 5 9731
spec 9711 628 9732
spec 9695 122 9733
spec 9665 2922 9734
mp 9636 9735 1654
= 3447 630
imp 9737 89
all 9738
imp 9739 89
= 7029 856
imp 9741 89
all 9742
imp 9743 89
* 856 122
s 9745
= 7 9746
imp 9747 89
all 9748
imp 9749 89
* 1 9746
+ 9751 5
= 137 9752
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 9750 9757
imp 9758 89
= 827 9638
imp 9760 89
all 9761
imp 9762 89
+ 9643 825
= 137 9764
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
imp 9763 9769
imp 9770 89
imp 9759 9771
imp 9744 9772
imp 2315 9494
all 9774
spec 9775 137 1654
spec 9773 1 9776
spec 102 628 1654
mp 9740 9777 9778
mp 9392 9779 1654
mp 9624 9736 9780
mp 9371 9609 9781
intro 9782
mp 9374 9416 9783
intro 9784
mp 9415 1654 9785
intro 9786
gen 9787
mp 9394 9408 9788
intro 9789
dne 9790
intro 9791
mp 1073 1654 1654
intro 9793
intro 9794
mp 1075 1654 9795
intro 9796
dne 9797
mp 1073 9792 9798
intro 9799
mp 863 1654 1654
intro 9801
intro 9802
mp 1075 1654 9803
intro 9804
dne 9805
mp 863 9800 9806
intro 9807
mp 1076 1654 1654
intro 9809
intro 9810
mp 1078 1654 9811
intro 9812
dne 9813
mp 1076 9808 9814
intro 9815
mp 242 1654 1654
intro 9817
intro 9818
mp 1078 1654 9819
intro 9820
dne 9821
mp 242 9816 9822
intro 9823
mp 1079 9824 1654
mp 9377 1654 9825
intro 9826
gen 9827
mp 1081 1654 9828
intro 9829
dne 9830
mp 9370 1654 9831
intro 9832
gen 9833
mp 1084 1654 9834
intro 9835
dne 9836
intro 9837
gen 9838
gen 9839
gen 9840
mp 1147 9369 9841
intro 9842
= 5 51
= 17 51
= 629 9465
imp 9846 89
all 9847
imp 9848 89
+ 9470 137
= 122 9850
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
imp 9849 9855
imp 9856 89
= 7 9465
imp 9858 89
all 9859
imp 9860 89
+ 9470 5
= 122 9862
imp 9863 89
all 9864
imp 9865 89
imp 9866 89
imp 9861 9867
imp 9868 89
= 122 1
imp 9869 9870
imp 9857 9871
* 51 122
s 9873
= 179 9874
imp 9875 89
all 9876
imp 9877 89
* 1 9874
+ 9879 17
= 137 9880
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
imp 9878 9885
imp 9886 89
= 7 9874
imp 9888 89
all 9889
imp 9890 89
+ 9879 5
= 137 9892
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
imp 9891 9897
imp 9898 89
imp 9899 114
imp 9887 9900
all 9901
= 579 529
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
imp 527 9907
imp 9908 89
= 579 684
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
imp 683 9914
imp 9915 89
imp 9916 114
imp 9909 9917
all 9918
all 9919
all 9920
spec 697 5 1654
spec 9921 1 9922
spec 695 0 9923
spec 9902 17 9924
spec 9872 51 9925
mp 1045 9926 1654
mp 242 9927 1654
intro 9928
mp 1045 1654 1654
intro 9930
intro 9931
mp 1047 1654 9932
intro 9933
dne 9934
mp 1045 9929 9935
intro 9936
mp 1033 1654 1654
intro 9938
intro 9939
mp 1047 1654 9940
intro 9941
dne 9942
mp 1033 9937 9943
intro 9944
mp 1048 1654 1654
intro 9946
intro 9947
mp 1050 1654 9948
intro 9949
dne 9950
mp 1048 9945 9951
intro 9952
mp 1050 1654 9819
intro 9954
dne 9955
mp 242 9953 9956
intro 9957
mp 1051 9958 1654
mp 9845 1654 9959
intro 9960
gen 9961
mp 1053 1654 9962
intro 9963
dne 9964
mp 9844 1654 9965
intro 9966
gen 9967
mp 1056 1654 9968
intro 9969
dne 9970
intro 9971
gen 9972
gen 9973
mp 1061 9843 9974
intro 9975
= 299 407
imp 9977 89
all 9978
spec 318 1 9347
mp 312 9980 1654
mp 312 9981 1654
+ 998 904
+ 226 907
= 9983 9984
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
* 416 416
+ 9995 968
= 9996 1000
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
spec 9992 59 1654
* 226 1756
+ 9995 10005
+ 10006 968
+ 226 10005
+ 10008 970
= 10007 10009
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
* 2839 2839
+ 10017 17
+ 10018 904
+ 2203 907
= 10019 10020
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
+ 10017 904
= 10028 9984
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
all 10033
imp 10034 89
imp 10027 10035
* 226 992
* 5550 5550
+ 10038 17
+ 10039 1584
+ 906 1586
= 10040 10041
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
+ 10038 1584
+ 122 1586
= 10049 10050
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 10048 10057
all 10058
+ 143 1631
+ 906 1633
= 10060 10061
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
imp 10068 5694
all 10069
all 10070
* 59 59
spec 928 17 1654
spec 10071 10072 10073
spec 10059 226 10074
spec 10036 10037 10075
= 6523 10009
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
+ 0 970
= 10007 10084
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
* 226 1953
+ 10017 10092
+ 10093 904
+ 0 907
= 10094 10095
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
+ 0 904
= 10103 931
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
= 10094 931
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
imp 10110 10117
imp 10102 10118
+ 226 10037
* 2740 2740
* 226 10121
+ 10038 10122
+ 10123 1584
= 10124 10050
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
= 10124 1596
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
imp 1603 10138
imp 10131 10139
all 10140
imp 1641 4895
imp 5694 10142
all 10143
all 10144
+ 10072 10037
spec 950 17 1654
spec 10145 10146 10147
spec 10141 0 10148
spec 10119 10120 10149
+ 17 904
= 10151 10095
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
* 993 407
* 69 69
* 998 998
* 226 10161
+ 10160 10162
= 1 10163
= 10163 1
* 407 1747
+ 10166 10037
* 1 407
* 226 1747
+ 10168 10169
+ 1747 51
* 10171 1
= 10170 10172
= 1 998
= 1 2214
refl 299
law 10176
subst 10175 299 407 1654 10177
refl 407
law 10179
subst 10174 407 299 10178 10180
* 2214 407
* 2214 2214
* 226 10183
+ 10182 10184
= 10185 1
* 1 1747
+ 1747 10187
+ 1747 10188
+ 1747 10189
+ 1 10190
+ 1 10191
+ 1 10192
+ 1 10193
+ 51 10194
+ 51 10195
* 299 299
+ 10197 51
* 10198 299
+ 10183 51
* 10200 2214
= 1 10201
= 10201 1
+ 1 1747
+ 1 10204
+ 51 10205
+ 51 10206
* 10207 299
+ 5 407
+ 5 10209
+ 51 10210
+ 51 10211
* 10212 2214
= 10213 1
+ 51 10193
+ 299 10215
+ 407 408
+ 407 10217
+ 407 10218
+ 5 10219
+ 5 10220
+ 5 10221
+ 51 10222
+ 2214 10223
= 10224 1
+ 1 10215
+ 51 10226
+ 5 10223
+ 51 10228
= 10229 299
+ 5 299
= 10231 2216
spec 34 1 1654
spec 33 51 10233
spec 10232 10193 10234
refl 10227
law 10236
subst 10230 10226 10195 10235 10237
spec 2218 1 2219
spec 2217 10215 10239
subst 10225 10227 10196 10238 10240
* 51 299
* 10206 299
+ 10242 10243
* 51 2214
* 10211 2214
+ 10245 10246
= 10247 1
+ 299 10243
+ 2214 10246
= 10250 2215
= 10246 1
+ 299 10192
spec 2217 10192 10239
* 10205 299
+ 10242 10255
* 10210 2214
+ 10245 10257
= 10258 1
+ 299 10255
+ 2214 10257
= 10261 2215
= 10257 1
+ 1 10189
+ 10204 10264
+ 5 10218
+ 10209 10266
= 10267 1
+ 1747 10264
+ 1 10269
+ 407 10266
+ 5 10271
= 10272 8
+ 407 8
+ 407 1
+ 5 10275
= 10274 10276
+ 998 8
+ 998 1
+ 5 10279
= 10278 10280
all 10281
spec 34 1747 1654
spec 10282 1 10283
spec 10277 10189 10284
refl 10270
law 10286
subst 10273 10269 10191 10285 10287
+ 10209 1
= 10289 10276
spec 23 1 1654
spec 22 1747 10291
spec 10290 10264 10292
subst 10268 10270 10192 10288 10293
* 1 299
* 10204 299
+ 10295 10296
* 5 2214
* 10209 2214
+ 10298 10299
= 10300 1
+ 10204 10296
+ 10209 10299
= 10303 10289
= 10299 1
+ 10204 10188
spec 10290 10188 10292
* 1747 299
+ 10295 10308
* 407 2214
+ 10298 10310
= 10311 1
+ 10204 10308
+ 10209 10310
= 10314 10289
= 10310 1
* 1747 51
* 1747 1
+ 10317 10318
* 407 51
* 407 5
+ 10320 10321
= 10322 1
+ 1747 10318
+ 407 10321
= 10325 10275
* 407 1
* 5 59
= 10327 10328
spec 85 1 5826
spec 10329 1 10330
refl 10324
law 10332
subst 10326 10318 10187 10331 10333
+ 1 10321
= 10322 10335
spec 53 1747 1654
refl 10319
law 10338
subst 10336 10317 1747 10337 10339
subst 10323 10324 10188 10334 10340
* 407 299
+ 10320 10327
= 10342 10343
* 998 8
* 998 5
* 998 1
+ 10346 10347
= 10345 10348
all 10349
spec 74 1747 1654
spec 10350 51 10351
spec 10344 1 10352
subst 10316 10319 10188 10341 10353
refl 10313
law 10355
subst 10315 10308 10188 10354 10356
+ 1 10310
= 10311 10358
= 10298 1
+ 52 1747
+ 2544 407
+ 1 407
= 10362 10363
spec 53 1 1654
refl 10361
law 10366
subst 10364 52 1 10365 10367
* 5 299
+ 2544 59
= 10369 10370
spec 74 1 1654
spec 73 51 10372
spec 10371 1 10373
subst 10360 10361 10204 10368 10374
refl 10309
law 10376
subst 10359 10295 10204 10375 10377
subst 10312 10313 10306 10357 10378
* 10209 1
+ 59 10327
= 10380 10381
spec 80 1 1654
spec 79 1747 10383
spec 10382 299 10384
subst 10305 10309 10306 10379 10385
subst 10305 10306 10264 10307 10386
refl 10302
law 10388
subst 10304 10296 10264 10387 10389
+ 1 10299
= 10300 10391
refl 10297
law 10393
subst 10392 10295 10204 10375 10394
subst 10301 10302 10265 10390 10395
* 10210 1
+ 59 10380
= 10397 10398
spec 79 10204 10383
spec 10399 299 10400
subst 10263 10297 10265 10396 10401
subst 10263 10265 10192 10294 10402
refl 10260
law 10404
subst 10262 10255 10192 10403 10405
+ 1 10257
= 10258 10407
= 10245 1
* 51 51
+ 10410 55
+ 10410 228
= 10412 1
+ 51 55
+ 51 228
= 10415 299
refl 10414
law 10417
subst 10416 55 1 7533 10418
+ 1 228
= 10412 10420
spec 56 51 1654
refl 10411
law 10423
subst 10421 10410 51 10422 10424
subst 10413 10414 299 10419 10425
= 10242 10411
* 51 8
+ 228 55
= 10428 10429
all 10430
spec 74 51 1654
spec 10431 51 10432
spec 10427 1 10433
subst 10409 10411 299 10426 10434
refl 10256
law 10436
subst 10408 10242 299 10435 10437
subst 10259 10260 10253 10406 10438
* 10211 1
+ 55 10397
= 10440 10441
spec 4100 10205 4101
spec 10442 299 10443
subst 10252 10256 10253 10439 10444
subst 10252 10253 10215 10254 10445
refl 10249
law 10447
subst 10251 10243 10215 10446 10448
+ 1 10246
= 10247 10450
refl 10244
law 10452
subst 10451 10242 299 10435 10453
subst 10248 10249 10216 10449 10454
* 10212 1
+ 55 10440
= 10456 10457
spec 4100 10206 4101
spec 10458 299 10459
subst 10214 10244 10216 10455 10460
subst 10214 10216 10196 10241 10461
* 1 2214
= 10201 10463
= 10200 1
+ 10206 51
+ 10211 51
= 10467 1
+ 10205 51
+ 51 10469
+ 10210 51
+ 51 10471
= 10472 299
= 10471 1
+ 51 10204
+ 1 10475
spec 10232 10204 10234
+ 10204 51
+ 1 10478
+ 10209 51
+ 5 10480
= 10481 8
= 10480 1
+ 51 1747
+ 1 10484
spec 10232 1747 10234
+ 1 10171
+ 407 51
+ 5 10488
= 10489 8
= 10275 10363
spec 15 1747 1654
spec 10491 51 10492
refl 10487
law 10494
subst 10490 10171 10484 10493 10495
spec 10290 51 10292
subst 10483 10487 10485 10496 10497
subst 10483 10485 10475 10486 10498
refl 10479
law 10500
subst 10482 10478 10475 10499 10501
+ 10210 1
+ 5 10289
= 10503 10504
spec 22 10204 10291
spec 10505 51 10506
subst 10474 10479 10476 10502 10507
subst 10474 10476 10206 10477 10508
refl 10470
law 10510
subst 10473 10469 10206 10509 10511
+ 10211 1
+ 51 10503
= 10513 10514
spec 2218 10205 2219
spec 10515 51 10516
subst 10468 10470 10207 10512 10517
= 10200 4375
= 10183 1
+ 299 10204
spec 2217 10204 10239
+ 10242 10295
+ 10245 10298
= 10524 1
+ 299 10295
+ 2214 10298
= 10527 2215
refl 10526
law 10529
subst 10528 10295 10204 10375 10530
+ 1 10298
= 10524 10532
refl 10523
law 10534
subst 10533 10242 299 10435 10535
subst 10525 10526 10521 10531 10536
spec 4100 1 4101
spec 4099 299 10538
subst 10520 10523 10521 10537 10539
subst 10520 10521 10206 10522 10540
refl 10198
law 10542
subst 10519 10197 10206 10541 10543
subst 10465 10466 10207 10518 10544
refl 10199
law 10546
subst 10464 10198 10207 10545 10547
subst 10203 10208 10196 10462 10548
subst 10202 10199 10196 10549 10547
+ 1747 1747
+ 1 10551
+ 1 10552
+ 1 10553
+ 1 10554
+ 51 10555
+ 51 10556
+ 10188 10557
+ 407 407
+ 5 10559
+ 5 10560
+ 5 10561
+ 5 10562
+ 51 10563
+ 51 10564
+ 10217 10565
= 10566 1
+ 1 10264
+ 1 10568
+ 1 10569
+ 51 10570
+ 51 10571
+ 1747 10572
+ 5 10266
+ 5 10574
+ 5 10575
+ 51 10576
+ 51 10577
+ 407 10578
= 10579 1
+ 1747 10571
+ 51 10581
+ 407 10577
+ 51 10583
= 10584 299
= 10583 1
+ 1747 10570
+ 51 10587
+ 407 10576
+ 51 10589
= 10590 299
= 10589 1
+ 1747 10569
+ 1 10593
+ 407 10575
+ 5 10595
= 10596 8
= 10595 1
+ 1747 10568
+ 1 10599
+ 407 10574
+ 5 10601
= 10602 8
= 10601 1
spec 10277 10264 10284
subst 10604 10270 10192 10288 10605
refl 10600
law 10607
subst 10603 10599 10192 10606 10608
spec 10277 10568 10284
subst 10598 10600 10193 10609 10610
refl 10594
law 10612
subst 10597 10593 10193 10611 10613
spec 10277 10569 10284
subst 10592 10594 10194 10614 10615
refl 10588
law 10617
subst 10591 10587 10194 10616 10618
+ 407 299
+ 51 10275
= 10620 10621
spec 10282 51 10283
spec 10622 10570 10623
subst 10586 10588 10195 10619 10624
refl 10582
law 10626
subst 10585 10581 10195 10625 10627
spec 10622 10571 10623
subst 10580 10582 10196 10628 10629
+ 10187 10557
+ 1747 10631
+ 408 10565
+ 407 10633
= 10634 10275
= 10633 1
+ 10187 10556
+ 51 10637
+ 408 10564
+ 51 10639
= 10640 299
= 10639 1
+ 10187 10555
+ 51 10643
+ 408 10563
+ 51 10645
= 10646 299
= 10645 1
+ 10187 10554
+ 1 10649
+ 408 10562
+ 5 10651
= 10652 8
= 10651 1
+ 10187 10553
+ 1 10655
+ 408 10561
+ 5 10657
= 10658 8
= 10657 1
+ 10187 10552
+ 1 10661
+ 408 10560
+ 5 10663
= 10664 8
= 10663 1
+ 10187 10551
+ 1 10667
+ 408 10559
+ 5 10669
= 10670 8
= 10669 1
+ 10187 1747
+ 1747 10673
+ 408 407
+ 407 10675
= 10676 10275
+ 408 1
+ 1 408
= 10678 10679
spec 15 10187 1654
spec 10680 1747 10681
refl 10674
law 10683
subst 10677 10673 10188 10682 10684
+ 408 10275
+ 407 10678
= 10686 10687
* 17 998
+ 10689 8
+ 10689 1
+ 5 10691
= 10690 10692
all 10693
spec 34 10187 1654
spec 10694 1747 10695
spec 10688 1747 10696
subst 10672 10674 10189 10685 10697
refl 10668
law 10699
subst 10671 10667 10189 10698 10700
+ 408 8
+ 5 10678
= 10702 10703
spec 10694 1 10695
spec 10704 10551 10705
subst 10666 10668 10264 10701 10706
refl 10662
law 10708
subst 10665 10661 10264 10707 10709
spec 10704 10552 10705
subst 10660 10662 10568 10710 10711
refl 10656
law 10713
subst 10659 10655 10568 10712 10714
spec 10704 10553 10705
subst 10654 10656 10569 10715 10716
refl 10650
law 10718
subst 10653 10649 10569 10717 10719
spec 10704 10554 10705
subst 10648 10650 10570 10720 10721
refl 10644
law 10723
subst 10647 10643 10570 10722 10724
+ 408 299
+ 51 10678
= 10726 10727
spec 10694 51 10695
spec 10728 10555 10729
subst 10642 10644 10571 10725 10730
refl 10638
law 10732
subst 10641 10637 10571 10731 10733
spec 10728 10556 10729
subst 10636 10638 10572 10734 10735
refl 10632
law 10737
subst 10635 10631 10572 10736 10738
+ 10217 1
= 10740 10687
+ 998 5
+ 10742 1
= 10743 10278
all 10744
spec 23 1747 1654
spec 10745 10187 10746
spec 10741 10557 10747
subst 10567 10632 10573 10739 10748
subst 10567 10573 10196 10630 10749
* 226 10197
+ 10188 10751
+ 10217 10184
= 10753 10740
= 10184 1
* 2209 10206
* 2209 10211
= 10757 1
+ 10206 10206
+ 10211 10211
= 10760 1
+ 10205 10206
+ 51 10762
+ 10210 10211
+ 51 10764
= 10765 299
= 10764 1
+ 51 10554
+ 1 10768
spec 10232 10554 10234
+ 10204 10206
+ 1 10771
+ 10209 10211
+ 5 10773
= 10774 8
= 10773 1
+ 51 10553
+ 1 10777
spec 10232 10553 10234
+ 1747 10206
+ 1 10780
+ 407 10211
+ 5 10782
= 10783 8
= 10782 1
+ 1747 10205
+ 51 10786
+ 407 10210
+ 51 10788
= 10789 299
= 10788 1
+ 1747 10204
+ 1 10792
+ 407 10209
+ 5 10794
= 10795 8
spec 10277 1747 10284
refl 10793
law 10798
subst 10796 10792 10552 10797 10799
spec 10277 10204 10284
subst 10791 10793 10553 10800 10801
refl 10787
law 10803
subst 10790 10786 10553 10802 10804
spec 10622 10205 10623
subst 10785 10787 10777 10805 10806
refl 10781
law 10808
subst 10784 10780 10777 10807 10809
spec 10290 10206 10292
subst 10776 10781 10778 10810 10811
subst 10776 10778 10768 10779 10812
refl 10772
law 10814
subst 10775 10771 10768 10813 10815
spec 10505 10206 10506
subst 10767 10772 10769 10816 10817
subst 10767 10769 10556 10770 10818
refl 10763
law 10820
subst 10766 10762 10556 10819 10821
spec 10515 10206 10516
subst 10761 10763 10557 10822 10823
* 51 10206
+ 10825 10825
* 51 10211
+ 10827 10827
= 10828 1
+ 10206 10825
+ 10211 10827
= 10831 10513
= 10827 1
* 51 10205
+ 10410 10834
* 51 10210
+ 10410 10836
= 10837 1
+ 51 10834
+ 51 10836
= 10840 299
= 10836 1
* 51 10204
+ 55 10843
* 51 10209
+ 228 10845
= 10846 1
+ 1 10843
+ 5 10845
= 10849 8
= 10845 1
* 51 1747
+ 55 10852
* 51 407
+ 228 10854
= 10855 1
+ 1 10852
+ 5 10854
= 10858 8
spec 56 1747 1654
refl 10857
law 10861
subst 10859 10852 1747 10860 10862
+ 1 10854
= 10855 10864
refl 10853
law 10866
subst 10865 55 1 7533 10867
subst 10856 10857 10204 10863 10868
spec 10431 1 10432
spec 10430 1747 10870
subst 10851 10853 10204 10869 10871
refl 10848
law 10873
subst 10850 10843 10204 10872 10874
+ 1 10845
= 10846 10876
refl 10844
law 10878
subst 10877 55 1 7533 10879
subst 10847 10848 10205 10875 10880
spec 10430 10204 10870
subst 10842 10844 10205 10881 10882
refl 10839
law 10884
subst 10841 10834 10205 10883 10885
+ 1 10836
= 10837 10887
refl 10835
law 10889
subst 10888 10410 51 10422 10890
subst 10838 10839 10206 10886 10891
spec 10427 10205 10433
subst 10833 10835 10206 10892 10893
refl 10830
law 10895
subst 10832 10825 10206 10894 10896
+ 1 10827
= 10828 10898
refl 10826
law 10900
subst 10899 10825 10206 10894 10901
subst 10829 10830 10759 10897 10902
spec 4096 10206 4102
subst 10758 10826 10759 10903 10904
subst 10758 10759 10557 10824 10905
* 2209 10197
* 2209 10183
= 10908 4094
refl 10907
law 10910
subst 10909 10197 10206 10541 10911
* 1 10183
= 10184 10913
refl 10751
law 10915
subst 10914 226 2209 2239 10916
subst 10755 10907 10756 10912 10917
subst 10755 10756 10557 10906 10918
refl 10752
law 10920
subst 10754 10751 10557 10919 10921
+ 1 10184
= 10185 10923
* 299 1747
= 10182 1
+ 10852 10187
+ 10854 408
= 10928 10679
refl 10927
law 10930
subst 10929 10852 1747 10860 10931
spec 4099 1747 10538
subst 10926 10927 10188 10932 10933
+ 10925 10751
refl 10935
law 10936
subst 10924 10925 10188 10934 10937
subst 10186 10752 10558 10922 10938
subst 10186 10558 10196 10750 10939
subst 10186 10196 10199 10550 10940
subst 10173 299 407 10181 10941
* 1 10168
* 5 408
+ 10944 10944
+ 10943 10945
* 998 407
+ 10947 10162
= 1 10948
= 10948 1
+ 10943 10037
* 5 998
* 5 10952
+ 10953 10162
+ 10953 1
= 10954 10955
= 10162 1
* 2209 10944
* 17 10689
* 2209 10959
= 10960 1
* 51 10944
+ 10962 10962
* 51 10959
+ 10964 10964
= 10965 1
+ 10944 10962
+ 10959 10964
+ 10959 1
= 10968 10969
spec 56 10944 1654
refl 10967
law 10972
subst 10970 10962 10944 10971 10973
+ 1 10964
= 10965 10975
refl 10963
law 10977
subst 10976 10962 10944 10971 10978
subst 10966 10967 10945 10974 10979
spec 4096 10944 4102
subst 10961 10963 10945 10980 10981
* 2209 992
* 2209 10161
= 10984 4094
* 17 70
= 10347 10986
spec 5959 5 5960
spec 10987 407 10988
refl 10983
law 10990
subst 10985 992 10944 10989 10991
* 1 10161
= 10162 10993
refl 10037
law 10995
subst 10994 226 2209 2239 10996
subst 10957 10983 10958 10992 10997
subst 10957 10958 10945 10982 10998
refl 10951
law 11000
subst 10956 10037 10945 10999 11001
+ 1 10162
= 10948 11003
= 10947 1
* 1 64
* 5 11006
* 5 5954
* 17 11008
= 11009 1
* 5 64
* 1 11011
* 17 5954
* 5 11013
= 11014 59
= 11013 1
* 64 5
* 5954 1
* 5 70
= 11018 11019
spec 85 5 5826
spec 11020 5 11021
* 59 5
* 69 17
= 11024 1655
= 70 1655
spec 66 5 1654
spec 11026 1 11027
refl 11023
law 11029
subst 11025 59 64 11028 11030
= 1 11024
spec 5959 1 5960
spec 84 5 11033
subst 11032 11023 11011 11034 11030
subst 11016 11023 11017 11031 11035
subst 11016 11017 10168 11022 11036
refl 11012
law 11038
subst 11015 11011 10168 11037 11039
* 64 64
spec 11020 64 11021
* 59 64
* 69 5954
* 1 5954
= 11044 11045
refl 11043
law 11047
subst 11046 59 64 11028 11048
= 1 11044
spec 84 64 11033
subst 11050 11043 11007 11051 11048
subst 11010 11043 11041 11049 11052
subst 11010 11041 11012 11042 11053
subst 11010 11012 10943 11040 11054
* 5 1747
* 5 11056
* 17 407
* 17 11058
= 11059 70
= 11058 1
* 1 59
* 5 69
= 11063 59
refl 11062
law 11065
subst 11064 59 64 11028 11066
* 64 1
spec 11020 1 11021
* 59 1
* 69 5
= 11071 64
refl 11070
law 11073
subst 11072 59 64 11028 11074
= 1 11071
spec 84 1 11033
subst 11076 11070 11056 11077 11074
subst 11061 11070 11068 11075 11078
subst 11061 11068 11062 11069 11079
subst 11061 11062 11006 11067 11080
refl 11057
law 11082
subst 11060 11056 11006 11081 11083
spec 10987 1747 10988
subst 11005 11057 11007 11084 11085
subst 11005 11007 10943 11055 11086
refl 10167
law 11088
subst 11004 10166 10943 11087 11089
subst 10950 10951 10946 11002 11090
subst 10949 10167 10946 11091 11089
= 10163 11003
= 10160 1
* 5954 5954
= 11095 1
subst 11096 11012 10943 11040 11042
* 64 59
* 5954 69
= 11099 11018
refl 11098
law 11101
subst 11100 59 64 11028 11102
* 1 69
= 10160 11104
refl 10072
law 11106
subst 11105 59 64 11028 11107
subst 11094 11098 11041 11103 11108
subst 11094 11041 10943 11097 11109
refl 10146
law 11111
subst 11093 10072 10943 11110 11112
subst 10165 10951 10946 11002 11113
subst 10165 10946 10167 11092 11114
subst 10165 10167 10159 10942 11115
subst 10164 10146 10159 11116 11112
+ 10161 51
* 11118 998
= 321 11119
imp 11120 89
all 11121
imp 11122 89
imp 6573 10158
spec 966 17 1654
spec 11124 10159 11125
= 321 11118
imp 11127 89
all 11128
imp 11129 89
+ 1756 51
= 970 11131
imp 11132 89
all 11133
imp 11134 89
* 11131 5
= 970 11136
imp 11137 89
all 11138
imp 11139 89
imp 11135 11140
= 907 69
imp 11142 89
all 11143
imp 11144 89
imp 6579 11145
all 11146
spec 332 17 1654
spec 11147 993 11148
spec 11141 407 11149
mp 11130 11150 1654
mp 11123 11126 11151
subst 10158 10159 10146 11117 11152
mp 10091 10150 11153
+ 10008 968
= 11155 10084
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
+ 226 10092
+ 11163 904
= 11164 931
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
+ 11163 907
= 10151 11172
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11171 11179
+ 17 1584
= 11181 10050
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 1603 11188
all 11189
spec 990 17 1654
spec 11190 10120 11191
spec 11180 0 11192
* 993 226
* 11118 226
= 11195 1
+ 51 10945
+ 51 11197
+ 226 10162
= 1 11199
= 11199 1
+ 2209 10945
spec 2213 10945 2220
+ 2209 10037
+ 2209 10162
= 11205 2211
refl 11204
law 11207
subst 11206 10037 10945 10999 11208
= 11199 11003
refl 10120
law 11211
subst 11210 226 2209 2239 11212
subst 11201 11204 11202 11209 11213
subst 11201 11202 11198 11203 11214
subst 11200 10120 11198 11215 11212
+ 51 10944
* 11217 2209
+ 51 10959
* 11219 2209
= 11220 1
* 51 2209
* 10944 2209
+ 11222 11223
* 10959 2209
+ 11222 11225
= 11226 1
+ 2209 11223
+ 2209 11225
= 11229 2211
= 11225 1
* 10944 51
+ 11232 11232
* 10959 51
+ 11234 11234
= 11235 1
+ 10944 11232
+ 10959 11234
= 11238 10969
spec 53 10944 1654
refl 11237
law 11241
subst 11239 11232 10944 11240 11242
+ 1 11234
= 11235 11244
refl 11233
law 11246
subst 11245 11232 10944 11240 11247
subst 11236 11237 10945 11243 11248
* 10959 299
* 10959 1
+ 11234 11251
= 11250 11252
* 122 1499
* 122 11254
* 11255 8
* 11255 5
* 11255 1
+ 11257 11258
= 11256 11259
all 11260
spec 74 10944 1654
spec 11261 51 11262
spec 11253 51 11263
subst 11231 11233 10945 11249 11264
refl 11228
law 11266
subst 11230 11223 10945 11265 11267
+ 1 11225
= 11226 11269
= 11222 1
+ 10410 10410
= 11272 1
+ 51 10410
= 11274 299
refl 11274
law 11276
subst 11275 10410 51 10422 11277
+ 1 10410
= 11272 11279
refl 11272
law 11281
subst 11280 10410 51 10422 11282
subst 11273 11274 2209 11278 11283
spec 10427 51 10433
subst 11271 11272 2209 11284 11285
refl 11224
law 11287
subst 11270 11222 2209 11286 11288
subst 11227 11228 11202 11268 11289
* 11219 1
+ 55 11251
= 11291 11292
spec 4100 10944 4101
spec 11293 2209 11294
subst 11221 11224 11202 11290 11295
subst 11221 11202 11198 11203 11296
* 11217 226
* 11219 226
= 11299 11291
refl 11298
law 11301
subst 11300 226 2209 2239 11302
= 11195 2600
= 11118 1
+ 10944 51
+ 1 10959
= 10969 11307
spec 15 10944 1654
spec 11308 51 11309
= 11118 4375
refl 993
law 11312
subst 11311 992 10944 10989 11313
subst 11305 11306 11217 11310 11314
refl 11194
law 11316
subst 11304 993 11217 11315 11317
subst 11196 11298 11218 11303 11318
subst 11196 11218 11198 11297 11319
subst 11196 11198 10120 11216 11320
= 321 11195
imp 11322 89
all 11323
imp 11324 89
spec 11124 11194 11125
spec 11141 226 11149
mp 11130 11327 1654
mp 11325 11326 11328
subst 10158 11194 10120 11321 11329
mp 11162 11193 11330
mp 10083 11154 11331
mp 10016 10076 11332
mp 10003 10004 11333
intro 11334
mp 9994 1654 11335
intro 11336
gen 11337
mp 9979 9982 11338
intro 11339
dne 11340
intro 11341
intro 11342
gen 11343
gen 11344
mp 1014 9976 11345
intro 11346
= 930 8267
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
+ 262 1586
= 5792 11355
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
spec 11360 1 1654
= 971 969
spec 11349 5 1654
+ 137 5639
= 1 11366
refl 969
law 11368
subst 11367 969 971 1654 11369
mp 11364 11365 11370
intro 11371
mp 11351 11363 11372
intro 11373
mp 11362 1654 11374
intro 11375
gen 11376
mp 974 1654 11377
intro 11378
dne 11379
mp 11354 1654 11380
intro 11381
gen 11382
mp 977 1654 11383
intro 11384
dne 11385
intro 11386
gen 11387
gen 11388
gen 11389
mp 991 11347 11390
intro 11391
= 969 10084
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
all 11397
imp 11398 89
+ 17 6802
= 11400 957
imp 11401 89
all 11402
imp 11403 89
spec 11397 0 1654
+ 0 70
= 6234 11406
spec 11402 1 1654
= 11400 1
+ 0 158
= 1 11410
= 11410 1
+ 0 1655
spec 3 1655 1654
= 11410 2
refl 11406
law 11416
subst 11415 70 1655 5854 11417
subst 11412 11413 1655 11414 11418
subst 11411 11406 1655 11419 11417
subst 8487 1655 11406 11420 5854
subst 8367 70 11406 11421 8500
+ 5 0
add0 5
law 11424
= 11400 25
refl 6234
law 11427
subst 11426 6233 0 6805 11428
subst 11409 11423 5 11425 11429
subst 11409 5 11406 11422 11430
mp 11407 11408 11431
intro 11432
mp 11404 11405 11433
intro 11434
mp 11399 1654 11435
intro 11436
gen 11437
mp 954 1654 11438
intro 11439
dne 11440
intro 11441
gen 11442
gen 11443
mp 967 11392 11444
intro 11445
= 1585 10050
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
all 11451
imp 11452 89
+ 137 1633
= 5628 11454
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
+ 262 1631
= 11462 11454
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
all 11467
+ 262 1694
= 5649 11469
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
+ 579 1679
= 5228 11477
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
all 11482
imp 11483 89
* 757 143
+ 586 11485
= 11486 11469
imp 11487 89
all 11488
imp 11489 89
spec 11482 145 1654
* 586 145
+ 579 11492
* 586 25
+ 137 11494
= 11493 11495
spec 11488 25 1654
= 11486 1
+ 579 7747
+ 11499 1631
* 757 137
+ 586 11501
+ 11502 8229
= 11503 1
+ 262 5657
+ 11505 1631
+ 579 7788
+ 11507 8229
= 11508 1
+ 11462 5657
+ 579 8229
+ 11511 7788
= 11512 1
+ 11454 5657
+ 5705 7788
= 11515 1
+ 6135 137
+ 5075 11517
* 757 145
+ 262 11519
= 1 11520
= 11520 1
+ 5075 6135
+ 137 11523
+ 1090 5216
+ 262 11525
= 11526 1
+ 137 6135
+ 5075 11528
+ 262 5216
+ 1090 11530
+ 1090 1
= 11531 11532
spec 5993 6135 5994
refl 11529
law 11535
subst 11533 11528 11517 11534 11536
+ 262 11532
+ 1090 5991
= 11538 11539
spec 8877 5075 8878
spec 11540 6135 11541
subst 11527 11529 11518 11537 11542
= 11520 5991
= 11519 1
* 586 42
+ 5 122
* 757 11547
= 11548 1
+ 1633 5657
+ 5089 7788
= 11551 1
+ 5075 5657
+ 1090 7788
= 11554 11532
= 1694 4105
spec 66 586 1654
spec 11556 17 11557
refl 11553
law 11559
subst 11555 5657 6135 11558 11560
+ 1 7788
= 11551 11562
spec 11556 1 11557
refl 11550
law 11565
subst 11563 1633 5075 11564 11566
subst 11552 11553 11523 11561 11567
* 757 8
+ 5089 1694
= 11569 11570
spec 4062 1 4063
spec 11571 17 11572
subst 11549 11550 11523 11568 11573
= 11519 1694
spec 2254 1 2255
refl 11494
law 11577
subst 11575 25 42 11576 11578
subst 11545 11546 11523 11574 11579
refl 11495
law 11581
subst 11544 11494 11523 11580 11582
subst 11522 11524 11518 11543 11583
subst 11521 11495 11518 11584 11582
+ 5075 137
+ 11586 6135
+ 1090 262
+ 11588 5216
= 11589 1
+ 11588 1
= 11591 11539
* 17 790
+ 11593 5
+ 11594 1
+ 11593 8
= 11595 11596
all 11597
spec 23 5075 1654
spec 11598 137 11599
spec 11592 6135 11600
subst 11590 11529 11518 11537 11601
+ 11586 5657
+ 11588 7788
= 11604 11591
refl 11603
law 11606
subst 11605 5657 6135 11558 11607
= 11515 11562
= 5705 1
+ 137 5075
spec 5993 5075 5994
= 5705 5991
refl 11454
law 11614
subst 11613 1633 5075 11564 11615
subst 11610 11611 11586 11612 11616
refl 11514
law 11618
subst 11609 11454 11586 11617 11619
subst 11516 11603 11587 11608 11620
subst 11516 11587 11518 11602 11621
subst 11516 11518 11495 11585 11622
= 11512 11562
refl 11510
law 11625
subst 11624 11462 11454 1654 11626
subst 11513 11514 11495 11623 11627
+ 6135 262
+ 825 11629
= 1 11512
+ 825 262
+ 11632 6135
* 17 757
+ 11634 579
+ 11635 5216
= 11636 1
+ 262 6135
+ 825 11638
+ 579 5216
+ 11634 11640
+ 11634 1
= 11641 11642
+ 1 579
= 8201 11644
spec 15 262 1654
spec 11645 6135 11646
refl 11639
law 11648
subst 11643 11638 11629 11647 11649
+ 11635 1
+ 11634 8201
= 11651 11652
+ 9014 5
+ 11654 1
+ 9014 8
= 11655 11656
all 11657
spec 23 825 1654
spec 11658 262 11659
spec 11653 6135 11660
subst 11637 11639 11630 11650 11661
+ 11632 5657
+ 11635 7788
= 11664 11651
refl 11663
law 11666
subst 11665 5657 6135 11558 11667
= 11511 1
+ 262 825
spec 11645 825 11646
= 11511 8201
spec 11556 5 11557
refl 11462
law 11674
subst 11672 1631 825 11673 11675
subst 11669 11670 11632 11671 11676
subst 11624 11462 11632 11677 11626
subst 11513 11663 11633 11668 11678
subst 11513 11633 11630 11662 11679
subst 11631 11510 11630 11680 11626
+ 11629 825
+ 5216 579
+ 11683 11634
= 11684 1
+ 6135 11632
+ 5216 11642
+ 5216 1
+ 11634 11688
= 11687 11689
+ 5263 8
+ 5263 1
+ 5 11692
= 11691 11693
all 11694
spec 34 6135 1654
spec 11695 825 11696
spec 11690 262 11697
+ 6135 11670
+ 579 11634
+ 5216 11700
= 11701 11688
refl 11699
law 11703
subst 11702 11670 11632 11671 11704
+ 11683 1
+ 5216 8201
= 11706 11707
+ 5263 5
+ 11709 1
= 11710 11691
all 11711
spec 23 6135 1654
spec 11712 262 11713
spec 11708 825 11714
subst 11685 11699 11686 11705 11715
subst 11685 11686 11630 11698 11716
+ 11629 1631
+ 11683 8229
= 11719 11706
refl 11718
law 11721
subst 11720 1631 825 11673 11722
+ 1 8229
= 11508 11724
= 11507 1
= 11507 8201
refl 11505
law 11728
subst 11727 5657 6135 11558 11729
subst 11726 11638 11629 11647 11730
refl 11506
law 11732
subst 11725 11505 11629 11731 11733
subst 11509 11718 11682 11723 11734
subst 11509 11682 11630 11717 11735
subst 11509 11630 11510 11681 11736
subst 11509 11510 11495 11628 11737
= 11503 11724
refl 11500
law 11740
subst 11739 11499 11505 1654 11741
subst 11504 11506 11495 11738 11742
+ 6187 579
+ 825 11744
= 1 11503
+ 11744 825
* 137 757
+ 11748 586
+ 11749 11634
= 11750 1
+ 825 579
+ 6187 11752
+ 11748 11642
+ 11748 1
+ 11634 11755
= 11754 11756
* 262 790
+ 11758 8
+ 11758 1
+ 5 11760
= 11759 11761
all 11762
spec 34 6187 1654
spec 11763 825 11764
spec 11757 579 11765
+ 579 825
+ 6187 11767
+ 586 11634
+ 11748 11769
= 11770 11755
+ 1 586
= 8212 11772
spec 15 579 1654
spec 11773 825 11774
refl 11768
law 11776
subst 11771 11767 11752 11775 11777
+ 11749 1
+ 11748 8212
= 11779 11780
+ 11758 5
+ 11782 1
= 11783 11759
all 11784
spec 23 6187 1654
spec 11785 579 11786
spec 11781 825 11787
subst 11751 11768 11753 11778 11788
subst 11751 11753 11745 11766 11789
+ 11744 1631
+ 11749 8229
= 11792 11779
refl 11791
law 11794
subst 11793 1631 825 11673 11795
= 11502 1
+ 579 6187
spec 11773 6187 11774
= 11502 8212
spec 11556 122 11557
refl 11499
law 11802
subst 11800 7747 6187 11801 11803
subst 11797 11798 11744 11799 11804
subst 11739 11499 11744 11805 11741
subst 11504 11791 11747 11796 11806
subst 11504 11747 11745 11790 11807
subst 11746 11500 11745 11808 11741
+ 825 6187
+ 579 11810
+ 11634 11748
+ 586 11812
= 11813 1
+ 825 11798
+ 586 11748
+ 11634 11816
= 11817 11642
refl 11815
law 11819
subst 11818 11798 11744 11799 11820
+ 586 11642
+ 11634 8212
= 11822 11823
+ 757 8
+ 5 4044
= 11825 11826
all 11827
spec 34 579 1654
spec 11828 825 11829
spec 11824 6187 11830
subst 11814 11815 11745 11821 11831
= 11486 8212
= 11485 1
* 586 11547
* 757 6375
= 11836 1
+ 1631 7747
+ 8229 11501
= 11839 1
+ 825 7747
+ 11634 11501
= 11842 11642
refl 11841
law 11844
subst 11843 7747 6187 11801 11845
+ 1 11501
= 11839 11847
refl 11838
law 11849
subst 11848 1631 825 11673 11850
subst 11840 11841 11810 11846 11851
* 757 25
+ 8229 1694
= 11853 11854
spec 4062 5 4063
spec 11855 122 11856
subst 11837 11838 11810 11852 11857
= 11485 1694
spec 5920 5 5921
refl 11492
law 11861
subst 11859 145 11547 11860 11862
subst 11834 11835 11810 11858 11863
refl 11493
law 11865
subst 11833 11492 11810 11864 11866
subst 11498 11811 11745 11832 11867
subst 11498 11745 11500 11809 11868
subst 11498 11500 11495 11743 11869
mp 11496 11497 11870
intro 11871
mp 11490 11491 11872
intro 11873
mp 11484 1654 11874
intro 11875
gen 11876
mp 11465 1654 11877
intro 11878
dne 11879
mp 11476 1654 11880
intro 11881
gen 11882
mp 11468 1654 11883
intro 11884
dne 11885
mp 11461 1654 11886
intro 11887
gen 11888
mp 920 1654 11889
intro 11890
dne 11891
mp 11453 1654 11892
intro 11893
gen 11894
mp 923 1654 11895
intro 11896
dne 11897
intro 11898
intro 11899
gen 11900
gen 11901
gen 11902
gen 11903
mp 951 11446 11904
intro 11905
= 5788 1587
imp 11907 89
all 11908
imp 11909 89
spec 5634 5 1654
spec 11908 1 1654
+ 17 916
+ 17 917
= 11913 11914
+ 1 5788
+ 1 5792
= 11916 11917
= 5788 5792
imp 11918 11919
+ 1 11499
= 11921 13
= 11499 5
imp 11922 11923
all 11924
spec 46 916 1654
spec 11925 917 11926
spec 11920 17 11927
+ 122 5788
= 11929 1
+ 122 5792
= 1 11931
= 11931 1
= 11931 123
refl 11914
law 11935
subst 11934 917 5864 5927 11936
subst 11933 6299 6291 6309 11937
subst 11932 11914 6291 11938 11936
subst 6294 6291 11914 11939 6342
subst 6283 908 11914 11940 1654
= 1 6276
subst 11942 905 6376 6438 6435
= 11929 123
refl 11913
law 11945
subst 11944 916 5941 6001 11946
subst 11930 6406 6376 6411 11947
subst 11930 6376 905 11943 11948
subst 11930 905 11914 11941 11949
mp 11915 11928 11950
mp 918 11912 11951
intro 11952
mp 11910 11911 11953
intro 11954
mp 5636 1654 11955
intro 11956
gen 11957
mp 911 1654 11958
intro 11959
dne 11960
mp 1594 1654 11961
intro 11962
gen 11963
mp 914 1654 11964
intro 11965
dne 11966
intro 11967
gen 11968
gen 11969
gen 11970
gen 11971
mp 929 11906 11972
intro 11973
imp 1085 89
all 11975
imp 11976 89
imp 901 11977
all 11978
imp 1057 89
all 11980
imp 11981 89
ind 901
spec 11980 51 1654
mp 297 11984 7561
intro 11985
mp 11982 11983 11986
imp 4835 89
all 11988
imp 11989 89
spec 11988 1655 1654
s 6116
+ 11992 1
= 11993 2323
imp 11994 89
all 11995
imp 11996 89
+ 2328 6116
= 17 11998
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
imp 11997 12003
imp 12004 89
imp 12005 89
imp 4811 12006
imp 12007 89
imp 12008 89
imp 242 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
imp 1135 12017
s 6187
+ 12019 1
= 12020 869
imp 12021 89
all 12022
imp 12023 89
+ 874 6187
= 17 12025
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
imp 12024 12030
imp 12031 89
imp 12032 89
imp 6836 12033
imp 12034 89
imp 12035 89
imp 242 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 1212 12044
all 12045
spec 897 17 1654
spec 12046 5 12047
spec 12018 1 12048
mp 855 12049 1654
mp 894 11991 12050
intro 12051
mp 11990 1654 12052
intro 12053
gen 12054
mp 900 1654 12055
intro 12056
dne 12057
intro 12058
gen 12059
mp 11979 11987 12060
gen 12061
mp 903 11974 12062
intro 12063
s 5762
+ 12065 1
= 12066 2323
imp 12067 89
all 12068
imp 12069 89
+ 2328 5762
= 17 12071
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
imp 12070 12076
imp 12077 89
imp 12078 89
imp 4811 12079
imp 12080 89
imp 12081 89
imp 242 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
* 262 586
s 12091
+ 12092 1
= 12093 2358
imp 12094 89
all 12095
imp 12096 89
+ 2363 12091
= 17 12098
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
imp 12097 12103
imp 12104 89
imp 12105 89
imp 5119 12106
imp 12107 89
imp 12108 89
imp 242 12109
imp 12110 89
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
all 12115
imp 12116 89
= 7 448
imp 12118 89
all 12119
imp 12120 89
* 1 448
+ 12122 5
= 579 12123
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
imp 12121 12128
imp 12129 89
imp 12130 261
imp 2352 12131
all 12132
all 12133
imp 12134 89
imp 12105 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
all 12141
imp 595 261
imp 3726 12143
all 12144
all 12145
imp 12146 89
imp 3745 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
= 790 759
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
imp 756 12160
imp 12161 89
imp 12162 261
imp 750 12163
all 12164
all 12165
imp 12166 89
imp 746 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
all 12175
all 12176
spec 782 5 1654
spec 12177 1 12178
spec 780 366 12179
spec 12155 1568 12180
* 579 757
s 12182
+ 12183 1
= 12184 3732
imp 12185 89
all 12186
imp 12187 89
+ 3737 12182
= 17 12189
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
imp 12188 12194
imp 12195 89
imp 12196 89
imp 5146 12197
imp 12198 89
imp 12199 89
imp 242 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
= 179 1885
imp 12209 89
all 12210
imp 12211 89
imp 12212 3708
all 12213
all 12214
* 586 790
s 12216
+ 12217 1
* 2384 5
s 12219
= 12218 12220
imp 12221 89
all 12222
imp 12223 89
* 1 12220
+ 12225 12216
= 17 12226
imp 12227 89
all 12228
imp 12229 89
imp 12230 89
imp 12224 12231
imp 12232 89
imp 12233 89
imp 12215 12234
imp 12235 89
imp 12236 89
imp 242 12237
imp 12238 89
imp 12239 89
all 12240
imp 12241 89
imp 12242 89
all 12243
imp 12244 89
= 122 235
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
imp 233 12250
imp 12251 89
= 262 3583
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
imp 3582 12257
imp 12258 89
imp 9401 12259
imp 3726 12260
all 12261
all 12262
= 122 12189
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
imp 12188 12268
imp 12269 89
imp 12270 89
imp 12263 12271
imp 12272 89
imp 12273 89
imp 12252 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
spec 12243 5 1654
spec 12277 1 1654
= 227 9874
imp 12282 89
all 12283
imp 12284 89
+ 9879 51
= 137 12286
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
imp 12285 12291
imp 12292 89
= 299 856
imp 12294 89
all 12295
imp 12296 89
= 299 1787
imp 12298 89
all 12299
imp 12300 89
* 51 137
s 12302
= 7 12303
imp 12304 89
all 12305
imp 12306 89
* 1 12303
+ 12308 5
= 262 12309
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
imp 12307 12314
imp 12315 89
imp 12316 9869
imp 12301 12317
spec 12133 0 1654
spec 12318 51 12319
spec 303 262 1654
mp 12297 12320 12321
mp 12293 12322 1654
mp 242 1654 12323
= 5 586
imp 12325 89
* 266 262
s 12327
= 1185 12328
imp 12329 89
all 12330
imp 12331 89
* 1 12328
+ 12333 1183
= 579 12334
imp 12335 89
all 12336
imp 12337 89
imp 12338 89
imp 12332 12339
imp 12340 89
+ 266 1
= 12342 1759
imp 12343 89
all 12344
imp 12345 89
+ 2201 1
= 12347 1822
imp 12348 89
all 12349
imp 12350 89
* 2201 579
s 12352
= 7 12353
imp 12354 89
all 12355
imp 12356 89
* 1 12353
+ 12358 5
= 586 12359
imp 12360 89
all 12361
imp 12362 89
imp 12363 89
imp 12357 12364
imp 12365 89
* 2201 137
s 12367
= 7 12368
imp 12369 89
all 12370
imp 12371 89
* 1 12368
+ 12373 5
= 262 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12372 12379
imp 12380 89
imp 12366 12381
imp 12351 12382
imp 766 12130
imp 12212 12384
all 12385
spec 12386 6 1654
spec 12383 4105 12387
= 12347 6
imp 12389 89
all 12390
imp 12391 89
imp 9574 12392
spec 185 6 1654
spec 12393 586 12394
mp 1302 12395 1654
mp 12346 12388 12396
= 732 790
imp 12398 89
all 12399
imp 12400 89
* 366 579
s 12402
= 7 12403
imp 12404 89
all 12405
imp 12406 89
* 1 12403
+ 12408 5
= 586 12409
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
imp 12407 12414
imp 12415 89
= 3578 12353
imp 12417 89
all 12418
imp 12419 89
+ 12358 3576
= 586 12421
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
imp 12420 12426
imp 12427 89
imp 12416 12428
imp 12401 12429
* 266 586
s 12431
= 3695 12432
imp 12433 89
all 12434
imp 12435 89
* 1 12432
+ 12437 3693
= 757 12438
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
imp 12436 12443
imp 12444 89
imp 766 12445
imp 1752 12446
all 12447
spec 12448 5 1654
spec 12430 1 12449
mp 1302 12450 1654
all 12386
= 179 2051
imp 12453 89
all 12454
imp 12455 89
imp 12456 800
all 12457
all 12458
= 732 1822
imp 12460 89
all 12461
imp 12462 89
imp 691 12416
imp 12463 12464
imp 12459 12465
= 179 2114
imp 12467 89
all 12468
imp 12469 89
* 178 790
s 12471
= 7 12472
imp 12473 89
all 12474
imp 12475 89
* 1 12472
+ 12477 5
= 1699 12478
imp 12479 89
all 12480
imp 12481 89
imp 12482 89
imp 12476 12483
imp 12484 89
imp 12485 766
imp 12470 12486
all 12487
all 12488
imp 12130 766
imp 12212 12490
imp 12489 12491
all 12492
* 178 1699
s 12494
= 7 12495
imp 12496 89
all 12497
imp 12498 89
* 1 12495
+ 12500 5
= 1813 12501
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
imp 12499 12506
imp 12507 89
imp 12508 799
imp 578 12509
all 12510
all 12511
imp 595 799
imp 807 12513
imp 12512 12514
all 12515
all 12516
* 178 1813
s 12518
= 7 12519
imp 12520 89
all 12521
imp 12522 89
* 1 12519
+ 12524 5
= 1877 12525
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
imp 12523 12530
imp 12531 89
= 1699 588
imp 12533 89
all 12534
imp 12535 89
imp 12536 89
imp 585 12537
imp 12538 89
imp 12532 12539
imp 578 12540
all 12541
all 12542
= 757 710
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
imp 708 12548
imp 12549 89
imp 12550 12485
imp 807 12551
imp 12543 12552
all 12553
all 12554
all 12555
* 178 1877
s 12557
= 7 12558
imp 12559 89
all 12560
imp 12561 89
* 1 12558
+ 12563 5
= 2042 12564
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
imp 12562 12569
imp 12570 89
imp 12571 595
imp 578 12572
all 12573
all 12574
imp 814 12508
imp 807 12576
imp 12575 12577
all 12578
all 12579
all 12580
all 12581
= 2106 792
imp 12583 89
all 12584
imp 12585 89
imp 12586 89
imp 789 12587
imp 12588 89
imp 12589 595
imp 578 12590
all 12591
all 12592
= 1877 588
imp 12594 89
all 12595
imp 12596 89
imp 12597 89
imp 585 12598
imp 12599 89
imp 814 12600
imp 807 12601
imp 12593 12602
all 12603
all 12604
all 12605
all 12606
all 12607
spec 823 262 1654
spec 12608 137 12609
spec 12582 122 12610
spec 12556 17 12611
spec 12517 1787 12612
spec 12493 5 12613
spec 12466 1 12614
mp 12452 12615 1654
mp 2352 12616 1654
mp 261 12617 1654
mp 12130 12451 12618
mp 12341 12397 12619
intro 12620
= 25 757
imp 12622 89
all 12623
imp 12624 89
imp 8367 89
imp 12626 9574
imp 131 12627
spec 220 5 1654
spec 12628 586 12629
= 732 6
imp 12631 89
all 12632
imp 12633 89
imp 12634 131
spec 335 5 1654
spec 12635 586 12636
mp 2352 12637 1654
mp 12625 12630 12638
mp 12326 12639 1654
mp 1302 12621 12640
mp 1197 1654 12641
intro 12642
* 17 1699
s 12644
+ 12645 1
s 6
* 12647 137
s 12648
= 12646 12649
imp 12650 89
all 12651
imp 12652 89
* 1 12649
+ 12654 12644
= 262 12655
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
imp 12653 12660
imp 12661 89
subst 4924 5 586 1654 4944
s 1822
* 12664 137
s 12665
= 3578 12666
imp 12667 89
all 12668
imp 12669 89
* 1 12666
+ 12671 3576
= 262 12672
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
imp 12670 12677
imp 12678 89
* 1759 122
s 12680
= 7 12681
imp 12682 89
all 12683
imp 12684 89
* 1 12681
+ 12686 5
= 137 12687
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
imp 12685 12692
imp 12693 89
= 1788 12681
imp 12695 89
all 12696
imp 12697 89
+ 12686 586
= 137 12699
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
imp 12698 12704
imp 12705 89
* 1822 137
s 12707
= 1821 12708
imp 12709 89
all 12710
imp 12711 89
* 1 12708
+ 12713 757
= 262 12714
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
imp 12712 12719
imp 12720 89
= 7 12708
imp 12722 89
all 12723
imp 12724 89
+ 12713 5
= 262 12726
imp 12727 89
all 12728
imp 12729 89
imp 12730 89
imp 12725 12731
imp 12732 89
= 586 1
imp 12733 12734
imp 12721 12735
* 1885 262
s 12737
= 179 12738
imp 12739 89
all 12740
imp 12741 89
* 1 12738
+ 12743 17
= 579 12744
imp 12745 89
all 12746
imp 12747 89
imp 12748 89
imp 12742 12749
imp 12750 89
= 7 12738
imp 12752 89
all 12753
imp 12754 89
+ 12743 5
= 579 12756
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
imp 12755 12761
imp 12762 89
imp 12763 114
imp 12751 12764
all 12765
= 179 12403
imp 12767 89
all 12768
imp 12769 89
+ 12408 17
= 586 12771
imp 12772 89
all 12773
imp 12774 89
imp 12775 89
imp 12770 12776
imp 12777 89
imp 12416 114
imp 12778 12779
all 12780
all 12781
= 757 529
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
imp 527 12787
imp 12788 89
= 757 684
imp 12790 89
all 12791
imp 12792 89
imp 12793 89
imp 683 12794
imp 12795 89
imp 12796 114
imp 12789 12797
all 12798
all 12799
all 12800
spec 697 122 1654
spec 12801 17 12802
spec 12782 586 12803
spec 12766 579 12804
spec 12736 1 12805
* 1759 262
s 12807
= 1788 12808
imp 12809 89
all 12810
imp 12811 89
* 1 12808
+ 12813 586
= 579 12814
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
imp 12812 12819
imp 12820 89
= 1821 1759
imp 12822 89
all 12823
imp 12824 89
= 2050 1822
imp 12826 89
all 12827
imp 12828 89
* 1822 579
s 12830
= 7 12831
imp 12832 89
all 12833
imp 12834 89
* 1 12831
+ 12836 5
= 586 12837
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
imp 12835 12842
imp 12843 89
imp 12844 12733
imp 12829 12845
spec 12386 586 1654
spec 12846 579 12847
spec 102 1787 1654
mp 12825 12848 12849
mp 12821 12850 1654
mp 12706 12806 12851
= 179 492
imp 12853 89
all 12854
imp 12855 89
* 1 492
+ 12857 17
= 262 12858
imp 12859 89
all 12860
imp 12861 89
imp 12862 89
imp 12856 12863
imp 12864 89
subst 12865 5 586 1654 1654
mp 12694 12852 12866
subst 12679 579 1 12867 1654
subst 12662 586 5 12663 12868
mp 1197 1654 12869
intro 12870
mp 12326 12643 12871
intro 12872
dne 12873
intro 12874
intro 12875
gen 12876
gen 12877
mp 5119 1654 12878
mp 12105 12879 1654
intro 12880
mp 12108 12324 12881
intro 12882
mp 12111 12281 12883
intro 12884
mp 12279 12280 12885
intro 12886
intro 12887
mp 12134 1654 1654
intro 12889
intro 12890
mp 12136 1654 12891
intro 12892
dne 12893
mp 12134 12888 12894
intro 12895
mp 12105 1654 1654
intro 12897
intro 12898
mp 12136 1654 12899
intro 12900
dne 12901
mp 12105 12896 12902
intro 12903
mp 12137 12904 1654
mp 12245 1654 12905
intro 12906
gen 12907
mp 12139 1654 12908
intro 12909
dne 12910
mp 12208 1654 12911
intro 12912
gen 12913
mp 12142 12181 12914
intro 12915
dne 12916
intro 12917
mp 746 1654 1654
intro 12919
intro 12920
mp 845 1654 12921
intro 12922
dne 12923
mp 746 12918 12924
intro 12925
mp 843 1654 1654
intro 12927
intro 12928
mp 845 1654 12929
intro 12930
dne 12931
mp 843 12926 12932
intro 12933
mp 846 1654 1654
intro 12935
intro 12936
mp 848 1654 12937
intro 12938
dne 12939
mp 846 12934 12940
intro 12941
mp 848 1654 9819
intro 12943
dne 12944
mp 242 12942 12945
intro 12946
mp 849 12947 1654
mp 12117 1654 12948
intro 12949
gen 12950
mp 851 1654 12951
intro 12952
dne 12953
mp 12090 1654 12954
intro 12955
gen 12956
mp 854 1654 12957
intro 12958
dne 12959
intro 12960
gen 12961
gen 12962
gen 12963
mp 898 12064 12964
intro 12965
* 366 586
s 12967
= 7 12968
imp 12969 89
all 12970
imp 12971 89
* 1 12968
+ 12973 5
= 757 12974
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
imp 12972 12979
imp 12980 89
imp 12981 89
all 12982
imp 799 89
all 12984
imp 12985 89
= 1699 254
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
imp 252 12991
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
all 12996
spec 403 579 1654
spec 12997 262 12998
spec 12986 5 12999
= 179 12968
imp 13001 89
all 13002
imp 13003 89
+ 12973 17
= 757 13005
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
imp 13004 13010
imp 13011 89
* 628 757
s 13013
= 7 13014
imp 13015 89
all 13016
imp 13017 89
* 1 13014
+ 13019 5
= 790 13020
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
imp 13018 13025
imp 13026 89
* 628 579
s 13028
= 179 13029
imp 13030 89
all 13031
imp 13032 89
* 1 13029
+ 13034 17
= 586 13035
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
imp 13033 13040
imp 13041 89
= 7 13029
imp 13043 89
all 13044
imp 13045 89
+ 13034 5
= 586 13047
imp 13048 89
all 13049
imp 13050 89
imp 13051 89
imp 13046 13052
imp 13053 89
imp 13054 114
imp 13042 13055
* 630 586
s 13057
= 179 13058
imp 13059 89
all 13060
imp 13061 89
* 1 13058
+ 13063 17
= 757 13064
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
imp 13062 13069
imp 13070 89
= 7 13058
imp 13072 89
all 13073
imp 13074 89
+ 13063 5
= 757 13076
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
imp 13075 13081
imp 13082 89
imp 13083 114
imp 13071 13084
all 13085
* 366 757
s 13087
= 179 13088
imp 13089 89
all 13090
imp 13091 89
* 1 13088
+ 13093 17
= 790 13094
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
imp 13092 13099
imp 13100 89
= 7 13088
imp 13102 89
all 13103
imp 13104 89
+ 13093 5
= 790 13106
imp 13107 89
all 13108
imp 13109 89
imp 13110 89
imp 13105 13111
imp 13112 89
imp 13113 114
imp 13101 13114
all 13115
all 13116
= 1699 529
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
imp 527 13122
imp 13123 89
= 1699 684
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
imp 683 13129
imp 13130 89
imp 13131 114
imp 13124 13132
all 13133
all 13134
all 13135
spec 697 262 1654
spec 13136 137 13137
spec 13117 17 13138
spec 13086 1 13139
spec 13056 5 13140
= 732 137
imp 13142 89
all 13143
imp 13144 89
= 629 262
imp 13146 89
all 13147
imp 13148 89
imp 13027 13054
imp 13149 13150
imp 750 12486
all 13152
spec 13153 17 1654
spec 13151 1 13154
mp 13145 13155 1654
mp 12981 13156 1654
mp 9521 13141 13157
mp 9707 13158 1654
subst 13027 1 5 13159 1654
mp 13012 1654 13160
intro 13161
gen 13162
mp 12983 13000 13163
intro 13164
dne 13165
intro 13166
intro 13167
intro 13168
gen 13169
gen 13170
gen 13171
gen 13172
gen 13173
gen 13174
gen 13175
mp 824 12966 13176
intro 13177
imp 431 351
imp 312 13179
all 13180
+ 262 17
+ 13182 1
= 13183 5
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
imp 13181 13188
imp 13189 89
imp 13190 89
imp 312 13191
imp 13192 89
imp 13193 89
all 13194
+ 579 122
+ 13196 1
= 13197 5
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
imp 354 13202
imp 13203 89
imp 13204 89
imp 312 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
spec 364 123 1654
spec 13210 5 13211
imp 799 261
imp 1089 13213
all 13214
all 13215
imp 13216 89
imp 1164 13217
imp 13218 89
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 766 717
imp 750 13226
all 13227
all 13228
imp 13229 89
all 13230
= 8 262
imp 13232 89
all 13233
imp 13234 89
imp 13235 351
imp 312 13236
all 13237
= 8201 5
imp 13239 89
all 13240
imp 13241 89
imp 799 717
imp 1089 13243
all 13244
all 13245
imp 13246 89
all 13247
imp 13248 89
imp 13242 13249
imp 13238 13250
imp 312 13251
= 8212 5
imp 13253 89
all 13254
imp 13255 89
imp 12485 717
imp 578 13257
all 13258
all 13259
imp 13260 89
all 13261
imp 13262 89
imp 13256 13263
imp 354 13264
imp 312 13265
all 13266
= 1813 588
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
imp 585 13272
imp 13273 89
imp 13274 717
imp 578 13275
all 13276
all 13277
imp 13278 89
all 13279
imp 13280 89
imp 9570 13281
imp 354 13282
imp 312 13283
all 13284
all 13285
spec 730 137 1654
spec 13286 122 13287
spec 13267 17 13288
spec 13252 1 13289
mp 312 13290 1654
mp 13181 13291 1654
= 5991 13182
imp 13293 89
all 13294
imp 13295 89
= 8201 13196
imp 13297 89
all 13298
imp 13299 89
imp 13201 13242
imp 13300 13301
= 8212 17
imp 13303 89
all 13304
imp 13305 89
imp 118 13256
imp 13306 13307
all 13308
spec 135 137 1654
spec 13309 6320 13310
spec 13302 1 13311
= 6320 6320
spec 13294 5 1654
refl 6320
law 13315
mp 13313 13314 13316
intro 13317
mp 13296 13312 13318
mp 13187 13319 1654
mp 8092 13292 13320
= 3447 1307
imp 13322 89
all 13323
imp 13324 89
+ 1312 262
= 17 13326
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
imp 13325 13331
imp 13332 89
imp 12485 261
imp 1302 13334
all 13335
all 13336
imp 13337 89
imp 13333 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
* 630 122
s 13347
= 629 13348
imp 13349 89
all 13350
imp 13351 89
* 1 13348
+ 13353 137
= 5 13354
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
imp 13352 13359
imp 13360 89
= 137 12123
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
imp 12121 13366
imp 13367 89
= 122 12123
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
imp 12121 13373
imp 13374 89
imp 13368 13375
imp 1089 13376
all 13377
all 13378
imp 13379 89
imp 13361 13380
imp 13381 89
imp 13382 89
all 13383
imp 13235 483
imp 312 13385
all 13386
= 8 579
imp 13388 89
all 13389
imp 13390 89
imp 13391 564
imp 312 13392
all 13393
* 856 137
s 13395
= 179 13396
imp 13397 89
all 13398
imp 13399 89
* 1 13396
+ 13401 17
= 5 13402
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
imp 13400 13407
imp 13408 89
= 262 588
imp 13410 89
all 13411
imp 13412 89
imp 13413 89
imp 585 13414
imp 13415 89
imp 13416 602
imp 1302 13417
all 13418
all 13419
imp 13420 89
imp 13409 13421
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
imp 347 13426
imp 13394 13427
imp 560 13428
imp 347 435
imp 312 13430
all 13431
= 5 9700
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
imp 9699 13437
imp 13438 89
= 579 759
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
imp 756 13444
imp 13445 89
= 122 759
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
imp 756 13451
imp 13452 89
imp 13446 13453
imp 578 13454
all 13455
all 13456
imp 13457 89
imp 13439 13458
imp 13459 89
imp 13460 89
all 13461
imp 13462 89
imp 431 13463
imp 13432 13464
imp 427 13465
all 13466
spec 618 1 1654
spec 617 5 13468
spec 13467 122 13469
spec 13429 17 13470
mp 308 13471 1654
mp 13387 13472 1654
= 13197 17
imp 13474 89
all 13475
imp 13476 89
= 123 13196
imp 13478 89
all 13479
imp 13480 89
= 138 2875
imp 13482 89
all 13483
imp 13484 89
+ 2875 1
= 13486 5
imp 13487 89
all 13488
imp 13489 89
imp 13490 702
imp 13485 13491
spec 8461 13182 8462
spec 13492 5 13493
+ 17 262
= 13495 13182
spec 13479 262 1654
spec 2254 262 2255
mp 13496 13497 13498
intro 13499
mp 13481 13494 13500
mp 13477 13501 1654
mp 127 13473 13502
imp 12508 261
imp 3662 13504
all 13505
all 13506
imp 13507 89
imp 7041 13508
imp 13509 89
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
spec 13514 1 1654
imp 799 13375
imp 1089 13518
all 13519
all 13520
imp 13521 89
imp 13361 13522
imp 13523 89
spec 13341 17 1654
mp 13361 1654 1654
= 262 12409
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
imp 12407 13531
imp 13532 89
= 137 12409
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
imp 12407 13538
imp 13539 89
imp 13533 13540
imp 9566 13541
= 262 759
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
imp 756 13547
imp 13548 89
imp 13446 13549
imp 3662 13550
all 13551
spec 13552 5 1654
spec 13542 1 13553
mp 1089 13554 1654
* 366 790
s 13556
= 7 13557
imp 13558 89
all 13559
imp 13560 89
* 1 13557
+ 13562 5
= 1699 13563
imp 13564 89
all 13565
imp 13566 89
imp 13567 89
imp 13561 13568
imp 13569 89
imp 13570 13533
imp 9566 13571
imp 12508 13446
imp 3662 13573
all 13574
spec 13575 5 1654
spec 13572 1 13576
mp 1089 13577 1654
mp 799 13578 1654
mp 13368 13555 13579
intro 13580
intro 13581
gen 13582
gen 13583
mp 13521 13526 13584
intro 13585
mp 13524 13525 13586
intro 13587
mp 13343 13517 13588
intro 13589
intro 13590
mp 13379 1654 1654
intro 13592
intro 13593
mp 13381 1654 13594
intro 13595
dne 13596
mp 13379 13591 13597
intro 13598
intro 13526
intro 13600
mp 13381 1654 13601
intro 13602
dne 13603
mp 13361 13599 13604
intro 13605
mp 13382 13606 1654
mp 13516 1654 13607
intro 13608
gen 13609
mp 13384 13503 13610
intro 13611
dne 13612
mp 13346 1654 13613
intro 13614
gen 13615
mp 13231 13321 13616
intro 13617
dne 13618
intro 13619
mp 13187 1654 1654
intro 13621
intro 13622
mp 13189 1654 13623
intro 13624
dne 13625
mp 13187 13620 13626
intro 13627
mp 13181 1654 1654
intro 13629
intro 13630
mp 13189 1654 13631
intro 13632
dne 13633
mp 13181 13628 13634
intro 13635
mp 13190 1654 1654
intro 13637
intro 13638
mp 13192 1654 13639
intro 13640
dne 13641
mp 13190 13636 13642
intro 13643
mp 312 1654 1654
intro 13645
intro 13646
mp 13192 1654 13647
intro 13648
dne 13649
mp 312 13644 13650
intro 13651
mp 13193 13652 1654
mp 13225 1654 13653
intro 13654
gen 13655
mp 13195 13212 13656
intro 13657
dne 13658
gen 13659
gen 13660
gen 13661
gen 13662
mp 783 13178 13663
intro 13664
= 179 137
imp 13666 89
all 13667
imp 13668 89
imp 766 13375
imp 13669 13670
all 13671
all 13672
imp 13673 89
all 13674
imp 13675 89
imp 347 13676
all 13677
= 25 17
imp 13679 89
all 13680
imp 13681 89
spec 13677 5 1654
spec 102 5 1654
mp 13682 13683 13684
intro 13685
= 179 628
imp 13687 89
all 13688
imp 13689 89
imp 13690 13670
all 13691
all 13692
imp 13693 89
all 13694
imp 13695 89
imp 490 13696
imp 13677 13697
all 13698
= 2 17
imp 13700 89
all 13701
imp 13702 89
imp 246 718
all 13704
all 13705
imp 13706 89
all 13707
imp 13708 89
imp 13703 13709
ind 13677
= 0 254
imp 13712 89
all 13713
imp 13714 89
imp 13715 89
imp 252 13716
imp 13717 89
imp 12130 13718
imp 246 13719
all 13720
all 13721
spec 13707 0 1654
= 179 17
imp 13724 89
all 13725
imp 13726 89
spec 191 5 1654
= 732 0
imp 13729 89
all 13730
imp 13731 89
imp 107 9574
imp 13732 13733
spec 9587 0 9588
spec 13734 5 13735
mp 246 13736 1654
spec 107 5 1654
mp 13703 13737 13738
mp 13727 13728 13739
intro 13740
dne 13741
intro 13742
intro 13743
gen 13744
gen 13745
mp 13722 13723 13746
intro 13747
intro 13748
mp 13710 13711 13749
mp 347 1654 1654
= 179 630
imp 13752 89
all 13753
imp 13754 89
imp 799 602
imp 13755 13756
all 13757
all 13758
imp 13759 89
all 13760
imp 13761 89
imp 12416 89
all 13763
imp 766 89
all 13765
imp 13766 89
= 790 254
imp 13768 89
all 13769
imp 13770 89
imp 13771 89
imp 252 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
all 13777
spec 403 262 1654
spec 13778 137 13779
spec 13767 5 13780
imp 12485 13453
imp 860 13782
all 13783
all 13784
imp 13785 89
all 13786
imp 13787 89
* 628 262
s 13789
= 179 13790
imp 13791 89
all 13792
imp 13793 89
* 1 13790
+ 13795 17
= 5 13796
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
imp 13794 13801
imp 13802 89
imp 13549 13453
imp 750 13804
all 13805
all 13806
imp 13807 89
imp 13803 13808
imp 13809 89
imp 13810 89
all 13811
= 299 262
imp 13813 89
all 13814
imp 13815 89
= 59 579
imp 13817 89
all 13818
imp 13819 89
imp 13235 13820
imp 312 13821
all 13822
* 630 579
s 13824
= 179 13825
imp 13826 89
all 13827
imp 13828 89
* 1 13825
+ 13830 17
= 5 13831
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
imp 13829 13836
imp 13837 89
= 579 792
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
imp 789 13843
imp 13844 89
= 122 792
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
imp 789 13850
imp 13851 89
imp 13845 13852
imp 1089 13853
all 13854
all 13855
imp 13856 89
imp 13838 13857
imp 13858 89
imp 13859 89
all 13860
imp 13861 89
imp 13235 13862
imp 13823 13863
imp 13816 13864
= 299 579
imp 13866 89
all 13867
imp 13868 89
= 59 586
imp 13870 89
all 13871
imp 13872 89
imp 347 13873
imp 312 13874
all 13875
= 5 13005
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
imp 13004 13881
imp 13882 89
= 586 12478
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
imp 12476 13888
imp 13889 89
= 122 12478
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
imp 12476 13895
imp 13896 89
imp 13890 13897
imp 578 13898
all 13899
all 13900
imp 13901 89
imp 13883 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
imp 13391 13907
imp 13876 13908
imp 13869 13909
all 13910
= 757 588
imp 13912 89
all 13913
imp 13914 89
imp 13915 89
imp 585 13916
imp 13917 89
imp 13918 602
imp 578 13919
all 13920
all 13921
imp 13922 89
imp 574 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
imp 347 13928
imp 567 13929
imp 560 13930
all 13931
all 13932
spec 618 5 1654
spec 13933 122 13934
spec 13911 17 13935
spec 13865 1 13936
mp 427 13937 1654
= 8 586
imp 13939 89
all 13940
imp 13941 89
imp 13942 13820
imp 312 13943
spec 13944 1 1654
mp 312 13945 1654
= 138 579
imp 13947 89
all 13948
imp 13949 89
= 25 262
imp 13951 89
all 13952
imp 13953 89
imp 8092 118
imp 13954 13955
spec 135 1 1654
spec 134 122 13957
spec 13956 262 13958
mp 431 13959 1654
mp 13950 13960 1654
mp 13391 13946 13961
intro 13962
intro 13963
gen 13964
mp 438 13938 13965
= 8212 137
imp 13967 89
all 13968
imp 13969 89
imp 9570 118
imp 12625 13971
spec 134 579 13957
spec 13972 122 13973
* 628 586
s 13975
= 7 13976
imp 13977 89
all 13978
imp 13979 89
* 1 13976
+ 13981 5
= 757 13982
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
imp 13980 13987
imp 13988 89
= 8 757
imp 13990 89
all 13991
imp 13992 89
imp 13989 13993
= 8 790
imp 13995 89
all 13996
imp 13997 89
imp 799 13998
all 13999
= 8 1699
imp 14001 89
all 14002
imp 14003 89
imp 12993 14004
all 14005
all 14006
spec 623 579 1654
spec 14007 262 14008
spec 14000 17 14009
spec 13994 1 14010
mp 12416 14011 1654
mp 13942 13974 14012
mp 13970 14013 1654
mp 431 13966 14014
imp 12508 13852
imp 2315 14016
all 14017
all 14018
imp 14019 89
all 14020
imp 14021 89
spec 14020 1 1654
= 5 262
imp 14024 89
= 732 586
imp 14026 89
all 14027
imp 14028 89
= 579 13106
imp 14030 89
all 14031
imp 14032 89
imp 14033 89
imp 13105 14034
imp 14035 89
= 137 13106
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
imp 13105 14041
imp 14042 89
imp 14036 14043
imp 14029 14044
= 262 12478
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
imp 12476 14050
imp 14051 89
imp 13890 14052
imp 1302 14053
all 14054
spec 14055 5 1654
spec 14045 1 14056
mp 750 14057 1654
* 366 1699
s 14059
= 7 14060
imp 14061 89
all 14062
imp 14063 89
* 1 14060
+ 14065 5
= 1813 14066
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
imp 14064 14071
imp 14072 89
imp 14073 14036
imp 14029 14074
imp 12532 13890
imp 1302 14076
all 14077
spec 14078 5 1654
spec 14075 1 14079
mp 750 14080 1654
mp 12485 14081 1654
mp 13549 14058 14082
intro 14083
= 25 579
imp 14085 89
all 14086
imp 14087 89
spec 12628 262 12629
spec 12635 262 12636
mp 860 14090 1654
mp 14088 14089 14091
mp 14025 14092 1654
mp 750 14084 14093
mp 13453 1654 14094
intro 14095
* 6 757
s 14097
= 179 14098
imp 14099 89
all 14100
imp 14101 89
* 1 14098
+ 14103 17
= 137 14104
imp 14105 89
all 14106
imp 14107 89
imp 14108 89
imp 14102 14109
imp 14110 89
subst 4924 5 262 1654 4944
* 856 790
s 14113
= 7 14114
imp 14115 89
all 14116
imp 14117 89
* 1 14114
+ 14119 5
= 1699 14120
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
imp 14118 14125
imp 14126 89
* 1787 757
s 14128
= 7 14129
imp 14130 89
all 14131
imp 14132 89
* 1 14129
+ 14134 5
= 137 14135
imp 14136 89
all 14137
imp 14138 89
imp 14139 89
imp 14133 14140
imp 14141 89
= 629 14114
imp 14143 89
all 14144
imp 14145 89
+ 14119 137
= 1699 14147
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
imp 14146 14152
imp 14153 89
* 1787 1699
s 14155
= 3447 14156
imp 14157 89
all 14158
imp 14159 89
* 1 14156
+ 14161 262
= 1813 14162
imp 14163 89
all 14164
imp 14165 89
imp 14166 89
imp 14160 14167
imp 14168 89
= 7 14156
imp 14170 89
all 14171
imp 14172 89
+ 14161 5
= 1813 14174
imp 14175 89
all 14176
imp 14177 89
imp 14178 89
imp 14173 14179
imp 14180 89
imp 14181 8113
imp 14169 14182
* 1759 1813
s 14184
= 179 14185
imp 14186 89
all 14187
imp 14188 89
* 1 14185
+ 14190 17
= 1877 14191
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
imp 14189 14196
imp 14197 89
= 7 14185
imp 14199 89
all 14200
imp 14201 89
+ 14190 5
= 1877 14203
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
imp 14202 14208
imp 14209 89
imp 14210 114
imp 14198 14211
all 14212
* 366 1877
s 14214
= 179 14215
imp 14216 89
all 14217
imp 14218 89
* 1 14215
+ 14220 17
= 2042 14221
imp 14222 89
all 14223
imp 14224 89
imp 14225 89
imp 14219 14226
imp 14227 89
= 7 14215
imp 14229 89
all 14230
imp 14231 89
+ 14220 5
= 2042 14233
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
imp 14232 14238
imp 14239 89
imp 14240 114
imp 14228 14241
all 14242
all 14243
= 2106 529
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
imp 527 14249
imp 14250 89
= 2106 684
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
imp 683 14256
imp 14257 89
imp 14258 114
imp 14251 14259
all 14260
all 14261
all 14262
spec 697 790 1654
spec 14263 757 14264
spec 14244 262 14265
spec 14213 122 14266
spec 14183 1 14267
mp 14154 14268 1654
mp 14127 14269 1654
subst 14142 122 1 14270 1654
intro 14271
* 6 1699
s 14273
= 179 14274
imp 14275 89
all 14276
imp 14277 89
* 1 14274
+ 14279 17
= 1813 14280
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
imp 14278 14285
imp 14286 89
subst 1989 262 5 14112 2515
subst 14287 5 262 14288 1654
mp 14127 14272 14289
subst 14111 262 5 14112 14290
mp 13453 1654 14291
intro 14292
mp 14025 14096 14293
intro 14294
dne 14295
intro 14296
intro 14297
gen 14298
gen 14299
mp 13785 14023 14300
intro 14301
intro 14302
mp 13807 1654 1654
intro 14304
intro 14305
mp 13809 1654 14306
intro 14307
dne 14308
mp 13807 14303 14309
intro 14310
mp 13803 1654 1654
intro 14312
intro 14313
mp 13809 1654 14314
intro 14315
dne 14316
mp 13803 14311 14317
intro 14318
mp 13810 14319 1654
mp 14022 1654 14320
intro 14321
gen 14322
mp 13812 14015 14323
intro 14324
dne 14325
mp 13788 1654 14326
intro 14327
gen 14328
mp 13764 13781 14329
intro 14330
dne 14331
mp 13762 1654 14332
intro 14333
gen 14334
mp 13675 13751 14335
intro 14336
dne 14337
intro 14338
= 25 178
imp 14340 89
all 14341
imp 14342 89
imp 196 118
imp 14343 14344
spec 134 203 13957
spec 14345 17 14346
spec 112 1 1654
mp 112 14347 14348
mp 490 14349 1654
mp 347 14339 14350
intro 14351
intro 14352
gen 14353
mp 13699 13750 14354
mp 13678 13686 14355
intro 14356
intro 14357
intro 14358
gen 14359
gen 14360
gen 14361
gen 14362
mp 731 13665 14363
intro 14364
+ 537 5
= 14366 262
imp 14367 89
all 14368
imp 14369 89
imp 14370 89
imp 683 14371
imp 14372 89
+ 537 17
= 14374 262
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
imp 527 14379
imp 14380 89
= 732 13790
imp 14382 89
all 14383
imp 14384 89
* 13790 1
+ 14386 122
= 14387 579
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
imp 14385 14392
imp 14393 89
= 7 13790
imp 14395 89
all 14396
imp 14397 89
+ 14386 5
= 14399 579
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
imp 14398 14404
imp 14405 89
imp 14406 8367
imp 14394 14407
* 13825 1
+ 14409 17
= 14410 586
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 13829 14415
imp 14416 89
= 7 13825
imp 14418 89
all 14419
imp 14420 89
+ 14409 5
= 14422 586
imp 14423 89
all 14424
imp 14425 89
imp 14426 89
imp 14421 14427
imp 14428 89
imp 14429 114
imp 14417 14430
all 14431
= 654 757
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
imp 653 14437
imp 14438 89
= 372 757
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
imp 370 14444
imp 14445 89
imp 14446 114
imp 14439 14447
all 14448
all 14449
spec 673 137 1654
spec 14450 247 14451
spec 14432 5 14452
spec 14408 1 14453
+ 13795 5
= 579 14455
imp 14456 89
all 14457
imp 14458 89
imp 14459 89
imp 14398 14460
imp 14461 89
imp 14462 14406
* 581 1
+ 14464 5
= 14465 586
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
imp 585 14470
imp 14471 89
imp 595 14472
all 14473
= 757 254
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
imp 252 14479
imp 14480 89
= 386 757
imp 14482 89
all 14483
imp 14484 89
imp 14485 89
imp 252 14486
imp 14487 89
imp 14481 14488
all 14489
all 14490
spec 678 137 1654
spec 14491 122 14492
spec 14474 17 14493
spec 14463 5 14494
mp 536 14495 1654
mp 14381 14454 14496
spec 14463 1 14494
mp 691 14498 1654
mp 14373 14497 14499
intro 14500
intro 14501
gen 14502
gen 14503
gen 14504
gen 14505
gen 14506
mp 698 14365 14507
intro 14508
mp 252 1654 1654
intro 14510
intro 14511
mp 260 1654 14512
intro 14513
dne 14514
mp 252 1654 14515
mp 258 1654 1654
intro 14517
intro 14518
mp 260 1654 14519
intro 14520
dne 14521
spec 14376 1 1654
* 495 5
+ 14524 17
= 14525 1
= 1 262
refl 137
law 14528
subst 14527 137 254 1654 14529
= 14525 42
= 537 528
spec 66 248 1654
spec 14532 1 14533
refl 386
law 14535
subst 14531 385 253 14534 14536
subst 14526 254 137 14530 14537
mp 387 14523 14538
intro 14539
mp 14378 1654 14540
intro 14541
gen 14542
mp 257 14522 14543
intro 14544
dne 14545
mp 390 14516 14546
intro 14547
intro 14548
gen 14549
gen 14550
gen 14551
gen 14552
mp 679 14509 14553
intro 14554
imp 640 89
all 14556
+ 635 17
= 636 14558
= 5919 2222
= 137 122
imp 14560 14561
= 5992 13
= 262 5
imp 14563 14564
all 14565
spec 46 122 1654
spec 14566 17 14567
spec 14562 635 14568
+ 9378 137
= 14570 1
* 630 1
+ 14572 122
+ 9378 122
= 14573 14574
= 732 630
imp 14576 89
all 14577
imp 14578 89
= 629 856
imp 14580 89
all 14581
imp 14582 89
+ 1109 122
= 14584 579
+ 14572 137
= 14586 579
imp 14587 214
imp 14585 14588
imp 14583 14589
= 3447 1787
imp 14591 89
all 14592
imp 14593 89
+ 1306 137
= 14595 586
* 856 1
+ 14597 262
= 14598 586
imp 14599 214
imp 14596 14600
imp 14594 14601
all 14602
= 7029 1759
imp 14604 89
all 14605
imp 14606 89
+ 3666 262
= 14608 757
* 1787 1
+ 14610 17
= 14611 757
imp 14612 214
imp 14609 14613
imp 14607 14614
all 14615
all 14616
= 629 1822
imp 14618 89
all 14619
imp 14620 89
+ 1760 122
= 14622 790
* 1759 1
+ 14624 17
= 14625 790
imp 14626 214
imp 14623 14627
imp 14621 14628
all 14629
all 14630
all 14631
= 636 1699
= 639 1699
imp 14634 214
imp 14633 14635
imp 634 14636
all 14637
all 14638
all 14639
all 14640
spec 648 262 1654
spec 14641 137 14642
spec 14632 17 14643
spec 14617 122 14644
spec 14603 1 14645
spec 14590 5 14646
mp 14579 14647 1654
mp 640 14648 1654
mp 637 14649 1654
mp 118 8371 14650
= 3447 856
imp 14652 89
all 14653
imp 14654 89
= 14570 579
= 14573 579
imp 14657 347
imp 14656 14658
imp 14655 14659
= 7029 1787
imp 14661 89
all 14662
imp 14663 89
+ 1306 262
= 14665 586
+ 14597 137
= 14667 586
imp 14668 214
imp 14666 14669
imp 14664 14670
all 14671
= 1788 1759
imp 14673 89
all 14674
imp 14675 89
+ 3666 579
= 14677 757
imp 14678 14613
imp 14676 14679
all 14680
all 14681
spec 14632 122 14643
spec 14682 17 14683
spec 14672 5 14684
spec 14660 1 14685
mp 634 14686 1654
mp 637 14687 1654
mp 640 14688 1654
mp 214 14651 14689
subst 4924 5 1 14690 4944
subst 4896 1 5 14691 4913
refl 14558
law 14693
subst 14575 5 1 14692 14694
= 1 14584
refl 639
law 14697
subst 14696 639 262 1654 14698
subst 2103 639 14558 14695 14699
subst 14571 262 14558 14700 1654
mp 14559 14569 14701
mp 9246 1654 14702
intro 14703
gen 14704
mp 14557 1654 14705
intro 14706
dne 14707
mp 37 1654 14708
intro 14709
gen 14710
mp 657 1654 14711
intro 14712
dne 14713
intro 14714
mp 665 1654 1654
intro 14716
intro 14717
mp 667 1654 14718
intro 14719
dne 14720
mp 665 14715 14721
intro 14722
mp 370 1654 1654
intro 14724
intro 14725
mp 667 1654 14726
intro 14727
dne 14728
mp 370 14723 14729
intro 14730
mp 668 14731 1654
intro 14732
mp 658 1654 1654
intro 14734
intro 14735
mp 660 1654 14736
intro 14737
dne 14738
mp 658 14733 14739
intro 14740
mp 653 1654 1654
intro 14742
intro 14743
mp 660 1654 14744
intro 14745
dne 14746
mp 653 14741 14747
intro 14748
mp 661 14749 1654
intro 14750
intro 14751
gen 14752
gen 14753
gen 14754
gen 14755
mp 674 14555 14756
intro 14757
s 14570
+ 14759 1
= 14760 14570
imp 14761 89
all 14762
imp 14763 89
spec 191 636 1654
+ 14584 1
= 14766 14570
imp 14767 89
all 14768
imp 14769 89
= 14760 14584
imp 14771 89
all 14772
imp 14773 89
+ 9745 262
s 14775
+ 14776 1
* 856 17
+ 14778 137
= 14777 14779
imp 14780 89
all 14781
imp 14782 89
+ 14779 1
= 14784 5
imp 14785 89
all 14786
imp 14787 89
= 14777 5
imp 14789 89
all 14790
imp 14791 89
imp 14788 14792
imp 14783 14793
* 1787 137
+ 14795 579
s 14796
+ 14797 1
= 14798 17
imp 14799 89
all 14800
imp 14801 89
= 14798 5
imp 14803 89
all 14804
imp 14805 89
imp 118 14806
imp 14802 14807
all 14808
s 636
spec 135 14810 1654
spec 14809 639 14811
spec 14794 636 14812
+ 9378 630
+ 14814 1
= 14815 14584
imp 14816 89
all 14817
imp 14818 89
= 14760 14814
imp 14820 89
all 14821
imp 14822 89
+ 9745 856
= 14777 14824
imp 14825 89
all 14826
imp 14827 89
+ 14824 1
= 14829 5
imp 14830 89
all 14831
imp 14832 89
imp 14833 14792
imp 14828 14834
+ 635 628
spec 14809 14836 14811
spec 14835 639 14837
+ 9378 628
+ 14839 1
= 14840 14814
imp 14841 89
all 14842
imp 14843 89
= 14760 14839
imp 14845 89
all 14846
imp 14847 89
+ 9745 630
= 14777 14849
imp 14850 89
all 14851
imp 14852 89
+ 14849 1
= 14854 5
imp 14855 89
all 14856
imp 14857 89
imp 14858 14792
imp 14853 14859
+ 635 366
spec 14809 14861 14811
spec 14860 14836 14862
= 14810 14861
= 14759 1
imp 14865 14792
spec 120 14810 1654
spec 14866 14861 14867
= 1 14839
addS 635 122
law 14870
refl 14861
law 14872
subst 14869 14861 14810 14871 14873
mp 14864 14868 14874
mp 14848 14863 14875
+ 9378 1
= 14877 9378
imp 14878 89
all 14879
imp 14880 89
+ 9745 1
= 14882 9745
imp 14883 89
all 14884
imp 14885 89
= 3447 5
imp 14887 89
all 14888
imp 14889 89
+ 9745 5
= 14854 14891
imp 14892 89
all 14893
imp 14894 89
imp 14890 14895
imp 14886 14896
+ 14795 1
= 14898 14795
imp 14899 89
all 14900
imp 14901 89
+ 14795 17
+ 14903 1
+ 14795 5
= 14904 14905
imp 14906 89
all 14907
imp 14908 89
imp 118 14909
imp 14902 14910
all 14911
+ 12807 1
= 14913 122
imp 14914 89
all 14915
imp 14916 89
+ 12807 17
+ 14918 1
= 14919 145
imp 14920 89
all 14921
imp 14922 89
imp 118 14923
imp 14917 14924
all 14925
all 14926
spec 154 635 1654
spec 14927 635 14928
spec 14912 366 14929
spec 14897 628 14930
spec 102 635 1654
mp 14881 14931 14932
mp 634 14933 1654
mp 14844 14876 14934
mp 14823 14838 14935
+ 1109 1
= 14937 14584
imp 14938 89
all 14939
imp 14940 89
= 14815 1109
imp 14942 89
all 14943
imp 14944 89
= 14829 14778
imp 14946 89
all 14947
imp 14948 89
+ 14778 1
= 14950 5
imp 14951 89
all 14952
imp 14953 89
imp 14954 14833
imp 14949 14955
+ 14795 1787
+ 14957 1
= 14958 17
imp 14959 89
all 14960
imp 14961 89
= 14958 5
imp 14963 89
all 14964
imp 14965 89
imp 118 14966
imp 14962 14967
all 14968
spec 135 14836 1654
spec 14969 638 14970
spec 14956 639 14971
* 630 178
+ 14973 1
= 14974 1109
imp 14975 89
all 14976
imp 14977 89
= 14815 14973
imp 14979 89
all 14980
imp 14981 89
* 856 366
= 14829 14983
imp 14984 89
all 14985
imp 14986 89
+ 14983 1
= 14988 5
imp 14989 89
all 14990
imp 14991 89
imp 14992 14833
imp 14987 14993
* 628 6
spec 14969 14995 14970
spec 14994 638 14996
= 14836 14995
= 14814 1
imp 14999 14833
spec 120 14836 1654
spec 15000 14995 15001
= 1 14973
mulS 628 5
law 15004
refl 14995
law 15006
subst 15003 14995 14836 15005 15007
mp 14998 15002 15008
mp 14982 14997 15009
= 14988 1306
imp 15011 89
all 15012
imp 15013 89
imp 9574 15014
imp 9744 15015
= 1788 1787
imp 15017 89
all 15018
imp 15019 89
* 1787 17
+ 15021 1
= 15022 3666
imp 15023 89
all 15024
imp 15025 89
imp 118 15026
imp 15020 15027
all 15028
= 1821 122
imp 15030 89
all 15031
imp 15032 89
* 1759 17
+ 15034 1
= 15035 158
imp 15036 89
all 15037
imp 15038 89
imp 118 15039
imp 15033 15040
all 15041
all 15042
spec 167 628 1654
spec 15043 628 15044
spec 15029 6 15045
spec 15016 1 15046
mp 9740 15047 9778
mp 196 15048 1654
mp 14978 15010 15049
mp 14945 14972 15050
= 639 639
spec 14939 17 1654
mp 15052 15053 14698
intro 15054
mp 14941 15051 15055
mp 14819 14936 15056
mp 14774 14813 15057
= 639 636
= 14584 1
imp 15060 14788
spec 120 639 1654
spec 15061 636 15062
= 1 14570
refl 636
law 15065
subst 15064 636 262 1654 15066
subst 15060 262 636 15067 1654
mp 15059 15063 15068
mp 14770 15058 15069
mp 14764 14765 15070
intro 15071
imp 214 89
spec 626 1 1654
spec 625 5 15074
mp 15073 15075 1654
mp 196 15072 15076
intro 15077
dne 15078
intro 15079
intro 15080
intro 15081
gen 15082
gen 15083
gen 15084
gen 15085
gen 15086
gen 15087
mp 649 14758 15088
intro 15089
imp 4896 89
spec 220 1 1654
spec 219 5 15092
mp 214 15093 8248
imp 8367 131
spec 120 5 1654
spec 15095 1 15096
subst 4896 1 5 1654 4913
mp 114 15097 15098
mp 118 1654 15099
intro 15100
mp 15091 15094 15101
intro 15102
gen 15103
gen 15104
mp 627 15090 15105
intro 15106
+ 5 253
= 15108 137
spec 13952 253 1654
* 5 495
+ 17 15111
= 15112 1
spec 6591 253 6592
subst 15113 254 137 14530 15114
mp 15109 15110 15115
intro 15116
mp 13954 1654 15117
intro 15118
gen 15119
mp 257 14522 15120
intro 15121
dne 15122
intro 15123
gen 15124
gen 15125
gen 15126
gen 15127
mp 624 15107 15128
intro 15129
= 7 137
imp 15131 89
all 15132
imp 15133 89
* 6 262
s 15135
* 15136 1
* 13790 17
s 15138
= 15137 15139
imp 15140 89
all 15141
imp 15142 89
imp 15134 15143
all 15144
imp 15145 89
all 15146
imp 214 435
imp 312 15148
all 15149
* 6 579
s 15151
* 15152 1
* 12403 17
s 15154
= 15153 15155
imp 15156 89
all 15157
imp 15158 89
imp 490 15159
all 15160
imp 15161 89
all 15162
imp 15163 89
imp 15150 15164
imp 427 15165
spec 509 17 1654
spec 15166 5 15167
mp 560 15168 1654
mp 567 15169 1654
+ 13795 122
= 5 15171
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
imp 14385 15176
imp 15177 89
imp 766 13453
imp 750 15179
all 15180
all 15181
imp 15182 89
imp 15178 15183
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
s 14524
* 494 262
+ 15190 17
* 15189 15191
+ 262 15192
= 15193 529
imp 15194 89
all 15195
imp 15196 89
imp 15197 89
imp 527 15198
imp 15199 89
* 13825 122
s 15201
* 13824 586
+ 15203 137
* 15202 15204
+ 586 15205
= 15206 588
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
imp 585 15211
imp 15212 89
imp 595 15213
imp 578 15214
all 15215
all 15216
imp 15217 89
imp 15200 15218
imp 15219 89
s 385
* 247 137
+ 15222 5
* 15221 15223
+ 137 15224
spec 15186 15225 1654
= 25 494
imp 15227 89
all 15228
imp 15229 89
imp 131 12634
spec 185 5 1654
spec 15231 247 15232
= 138 494
imp 15234 89
all 15235
imp 15236 89
= 25 137
imp 15238 89
all 15239
imp 15240 89
= 123 262
imp 15242 89
all 15243
imp 15244 89
imp 8092 131
imp 15245 15246
= 138 17
imp 15248 89
all 15249
imp 15250 89
imp 118 702
imp 15251 15252
all 15253
spec 135 5 1654
spec 15254 122 15255
spec 15247 247 15256
mp 15241 15257 1654
+ 12302 1
= 15259 494
imp 15260 89
all 15261
imp 15262 89
= 138 12302
imp 15264 89
all 15265
imp 15266 89
* 51 262
= 5991 15268
imp 15269 89
all 15270
imp 15271 89
+ 15268 1
= 15273 5
imp 15274 89
all 15275
imp 15276 89
imp 15277 8092
imp 15272 15278
= 8201 17
imp 15280 89
all 15281
imp 15282 89
imp 118 13242
imp 15283 15284
all 15285
spec 135 122 1654
spec 15286 9873 15287
spec 15279 247 15288
= 122 9873
spec 8114 9873 8115
= 1 12302
spec 56 122 1654
refl 9873
law 15294
subst 15292 9873 122 15293 15295
mp 15290 15291 15296
mp 15267 15289 15297
= 138 137
imp 15299 89
all 15300
imp 15301 89
= 299 366
imp 15303 89
all 15304
imp 15305 89
= 299 628
imp 15307 89
all 15308
imp 15309 89
= 15273 635
imp 15311 89
all 15312
imp 15313 89
imp 8092 15314
imp 15310 15315
= 299 630
imp 15317 89
all 15318
imp 15319 89
+ 9464 1
= 15321 1109
imp 15322 89
all 15323
imp 15324 89
imp 118 15325
imp 15320 15326
all 15327
= 15321 158
imp 15329 89
all 15330
imp 15331 89
imp 118 15332
imp 560 15333
all 15334
all 15335
spec 167 51 1654
spec 15336 178 15337
spec 15328 122 15338
spec 15316 122 15339
spec 303 17 1654
mp 15306 15340 15341
spec 102 122 1654
mp 15302 15342 15343
mp 15263 15298 15344
mp 15237 15258 15345
mp 15230 15233 15346
mp 527 1654 15347
* 1 15223
+ 15349 137
* 15350 248
+ 15351 5
= 15225 15352
spec 15195 15350 1654
s 537
* 15355 15191
+ 262 15356
* 1 15191
+ 15358 262
* 15359 495
+ 15360 17
= 15357 15361
s 14386
* 13789 579
+ 15364 5
* 15363 15365
+ 579 15366
* 1 15365
+ 15368 579
* 15369 13790
+ 15370 5
= 15367 15371
all 15372
s 14409
* 13824 17
+ 15375 5
* 15374 15376
+ 17 15377
* 1 15376
+ 15379 17
* 15380 13825
+ 15381 5
= 15378 15382
all 15383
all 15384
spec 522 247 1654
spec 15385 137 15386
spec 15373 5 15387
spec 15362 1 15388
mp 15353 15354 15389
intro 15390
mp 15197 15348 15391
intro 15392
mp 15200 1654 15393
= 14464 15205
imp 15395 89
all 15396
imp 15397 89
* 12968 1
= 15399 5
imp 15400 89
all 15401
imp 15402 89
+ 757 5
= 15404 13005
imp 15405 89
all 15406
imp 15407 89
imp 15408 89
imp 13004 15409
imp 15410 89
imp 15403 15411
imp 13012 15412
+ 15364 122
* 15139 15414
= 179 13014
imp 15416 89
all 15417
imp 15418 89
+ 13019 17
= 790 15420
imp 15421 89
all 15422
imp 15423 89
imp 15424 89
imp 15419 15425
imp 15426 89
* 13014 1
= 15428 5
imp 15429 89
all 15430
imp 15431 89
+ 790 5
= 15433 15420
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
imp 15419 15438
imp 15439 89
imp 15432 15440
imp 15427 15441
all 15442
= 179 13557
imp 15444 89
all 15445
imp 15446 89
+ 13562 17
= 1699 15448
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
imp 15447 15453
imp 15454 89
* 13557 1
= 15456 5
imp 15457 89
all 15458
imp 15459 89
+ 1699 5
= 15461 15448
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
imp 15447 15466
imp 15467 89
imp 15460 15468
imp 15455 15469
all 15470
all 15471
= 1813 529
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
imp 527 15477
imp 15478 89
+ 1813 5
= 15480 529
imp 15481 89
all 15482
imp 15483 89
imp 15484 89
imp 527 15485
imp 15486 89
imp 541 15487
imp 15479 15488
all 15489
all 15490
all 15491
spec 555 579 1654
spec 15492 262 15493
spec 15472 5 15494
spec 15443 1 15495
spec 15413 15415 15496
mp 595 15497 1654
= 14464 15202
imp 15499 89
all 15500
imp 15501 89
* 856 586
s 15503
* 15504 137
s 15505
= 15399 15506
imp 15507 89
all 15508
imp 15509 89
* 15506 5
= 15399 15511
imp 15512 89
all 15513
imp 15514 89
imp 15510 15515
= 15428 17
imp 15517 89
all 15518
imp 15519 89
= 15428 69
imp 15521 89
all 15522
imp 15523 89
imp 15520 15524
all 15525
spec 332 15136 1654
spec 15526 15139 15527
spec 15516 15414 15528
= 7 579
imp 15530 89
all 15531
imp 15532 89
* 6 586
s 15534
* 15535 1
= 15536 15506
imp 15537 89
all 15538
imp 15539 89
imp 15533 15540
spec 15541 5 1654
mp 578 15542 1654
mp 15502 15529 15543
mp 15398 15498 15544
intro 15545
intro 15546
gen 15547
gen 15548
mp 15217 15394 15549
intro 15550
mp 15220 15226 15551
intro 15552
mp 15188 1654 15553
intro 15554
gen 15555
mp 15147 15170 15556
intro 15557
dne 15558
intro 15559
intro 15560
intro 15561
gen 15562
gen 15563
gen 15564
gen 15565
mp 619 15130 15566
intro 15567
mp 527 1654 1654
intro 15569
intro 15570
mp 535 1654 15571
intro 15572
dne 15573
mp 527 1654 15574
mp 533 1654 1654
intro 15576
intro 15577
mp 535 1654 15578
intro 15579
dne 15580
+ 579 17
= 15582 15171
imp 15583 89
all 15584
imp 15585 89
= 14386 17
imp 15587 89
all 15588
+ 586 122
+ 13830 137
= 15590 15591
imp 15592 89
all 15593
imp 15594 89
* 8 13790
+ 15596 122
= 15582 15597
spec 15593 8 1654
* 18 13825
+ 15600 137
= 2222 15601
* 5 13790
+ 15603 122
= 1 586
refl 579
law 15606
subst 15605 579 15604 1654 15607
* 17 13825
+ 15609 137
+ 15610 1
= 15611 15601
* 13825 5
= 1 15613
refl 14386
law 15615
subst 15614 14386 17 1654 15616
subst 5212 17 14386 15617 5214
+ 15610 15613
= 15619 1
* 1 5764
* 5 5764
+ 263 122
+ 15622 15623
+ 5 15624
+ 2922 15625
+ 15621 15626
+ 1 15627
= 1 15601
= 15601 1
+ 15622 263
+ 5 15631
+ 2922 15632
+ 15621 15633
+ 1 15634
+ 15635 122
* 262 579
* 5 15637
* 17 15637
+ 15639 5943
+ 17 15640
+ 1015 15641
+ 15638 15642
+ 5 15643
+ 15644 137
= 15645 1
+ 15634 122
+ 1 15647
+ 15643 137
+ 5 15649
= 15650 8
= 15649 1
+ 15633 122
+ 15621 15653
+ 15642 137
+ 15638 15655
+ 15638 1
= 15656 15657
= 15655 1
+ 15632 122
+ 2922 15660
+ 15641 137
+ 1015 15662
= 15663 5904
= 15662 1
+ 15631 122
+ 5 15666
+ 15640 137
+ 17 15668
= 15669 25
+ 15640 1
+ 15639 5982
= 15671 15672
* 579 586
* 122 15674
+ 15675 5
+ 15676 1
+ 15675 8
= 15677 15678
all 15679
spec 23 15622 1654
spec 15680 263 15681
spec 15673 122 15682
refl 15667
law 15684
subst 15670 15666 15624 15683 15685
+ 15641 1
+ 17 15671
= 15687 15688
spec 2531 15631 2532
spec 15689 122 15690
subst 15665 15667 15625 15686 15691
refl 15661
law 15693
subst 15664 15660 15625 15692 15694
+ 15642 1
+ 1015 15687
= 15696 15697
spec 6359 15632 6360
spec 15698 122 15699
subst 15659 15661 15626 15695 15700
refl 15654
law 15702
subst 15658 15653 15626 15701 15703
+ 15643 1
+ 15638 15696
= 15705 15706
* 17 15674
+ 15708 5
+ 15709 1
+ 15708 8
= 15710 15711
all 15712
spec 23 15621 1654
spec 15713 15633 15714
spec 15707 122 15715
subst 15652 15654 15627 15704 15716
refl 15648
law 15718
subst 15651 15647 15627 15717 15719
+ 15644 1
+ 5 15705
= 15721 15722
spec 22 15634 10291
spec 15723 122 15724
subst 15646 15648 15628 15720 15725
= 15601 5919
= 15600 1
+ 5764 262
+ 51 15729
* 13 15730
+ 15637 579
+ 51 15732
* 6557 15733
= 15734 1
+ 15621 2922
+ 1 15736
+ 15737 15632
+ 15638 1015
+ 5 15739
+ 15740 15641
= 15741 1
+ 15736 15632
+ 1 15743
+ 15739 15641
+ 5 15745
= 15746 8
+ 15739 1
+ 15638 5904
= 15748 15749
spec 15713 2922 15714
spec 15750 15632 15751
refl 15744
law 15753
subst 15747 15743 15634 15752 15754
+ 15740 1
+ 5 15748
= 15756 15757
spec 22 15736 10291
spec 15758 15632 15759
subst 15742 15744 15635 15755 15760
* 1 15730
* 5 15730
+ 15762 15763
* 5 15733
* 17 15733
+ 15765 15766
= 15767 1
+ 15737 15763
+ 15740 15766
= 15770 15756
= 15766 1
* 5 15729
+ 2544 15773
* 17 15732
+ 2546 15775
= 15776 1
+ 5 15773
+ 17 15775
= 15779 25
+ 15637 1
* 17 15781
+ 15639 70
= 15782 15783
spec 2568 5764 2569
spec 15784 262 15785
refl 15778
law 15787
subst 15780 15773 15631 15786 15788
+ 1 15775
= 15776 15790
refl 15774
law 15792
subst 15791 2544 5 2552 15793
subst 15777 15778 15632 15789 15794
spec 2564 15729 2570
subst 15772 15774 15632 15795 15796
refl 15769
law 15798
subst 15771 15763 15632 15797 15799
+ 1 15766
= 15767 15801
= 15765 1
* 1 15729
+ 52 15804
* 5 15732
+ 2544 15806
= 15807 1
+ 1 15804
+ 5 15806
= 15810 8
* 5 15781
+ 15638 59
= 15812 15813
spec 73 5764 10372
spec 15814 262 15815
refl 15809
law 15817
subst 15811 15804 15736 15816 15818
+ 1 15806
= 15807 15820
refl 15805
law 15822
subst 15821 52 1 10365 15823
subst 15808 15809 15737 15819 15824
spec 10371 15729 10373
subst 15803 15805 15737 15825 15826
refl 15764
law 15828
subst 15802 15762 15737 15827 15829
subst 15768 15769 15738 15800 15830
* 6557 1
+ 59 70
= 15832 15833
spec 79 5 10383
spec 15834 15730 15835
subst 15735 15764 15738 15831 15836
subst 15735 15738 15635 15761 15837
* 13 13790
* 6557 13825
= 15840 15832
= 13825 1
+ 15729 51
+ 15732 51
= 15844 1
+ 51 262
+ 5764 15846
+ 15637 299
+ 51 15781
= 15848 15849
+ 15674 8
+ 15674 1
+ 5 15852
= 15851 15853
all 15854
spec 34 5764 1654
spec 15855 51 15856
spec 15850 262 15857
+ 5764 8898
+ 15637 4453
= 15860 15781
spec 11645 51 11646
refl 15859
law 15863
subst 15861 8898 15846 15862 15864
+ 15732 1
+ 15637 8201
= 15866 15867
+ 15674 5
+ 15869 1
= 15870 15851
all 15871
spec 23 5764 1654
spec 15872 262 15873
spec 15868 51 15874
subst 15845 15859 15847 15865 15875
subst 15845 15847 15730 15858 15876
s 15729
= 1 15844
+ 15729 0
s 15880
+ 15732 0
s 15882
= 15883 203
add0 15729
law 15885
refl 15881
law 15887
subst 15884 15880 15729 15886 15888
addS 15729 0
law 15890
subst 15845 15881 15878 15889 15891
refl 15843
law 15893
subst 15879 15843 15878 15892 15894
= 13825 203
= 13824 1
* 8891 262
* 15846 579
= 15899 1
+ 262 5764
spec 11645 5764 11646
+ 15268 5764
* 51 579
+ 15904 15637
+ 1 15637
= 15905 15906
spec 56 262 1654
refl 15903
law 15909
subst 15907 15268 262 15908 15910
* 15846 1
+ 55 907
= 15912 15913
spec 4100 137 4101
spec 15914 262 15915
subst 15900 15903 15901 15911 15916
subst 15900 15901 15729 15902 15917
= 13824 2997
= 630 1
= 1 8898
= 8898 1
+ 137 0
s 15923
= 8567 203
add0 137
law 15926
refl 15924
law 15928
subst 15925 15923 137 15927 15929
addS 137 0
law 15931
subst 15922 15924 628 15930 15932
refl 4423
law 15934
subst 15921 4423 628 15933 15935
subst 15920 4423 8891 8901 15936
refl 13789
law 15938
subst 15919 628 8891 15937 15939
subst 15897 15898 15729 15918 15940
refl 13790
law 15942
subst 15896 13789 15729 15941 15943
subst 15842 15878 15843 15895 15944
subst 15842 15843 15730 15877 15945
refl 15839
law 15947
subst 15841 13790 15730 15946 15948
= 15600 13830
refl 15596
law 15951
subst 15950 8 13 6593 15952
subst 15728 15839 15731 15949 15953
subst 15728 15731 15635 15838 15954
refl 15597
law 15956
subst 15727 15596 15635 15955 15957
subst 15630 15636 15628 15726 15958
subst 15629 15597 15628 15959 15957
+ 15625 15737
+ 5943 137
+ 15639 15962
+ 17 15963
+ 15964 15740
= 15965 1
+ 2922 15624
+ 15621 15967
+ 1 15968
+ 5 15969
+ 1015 15963
+ 15638 15971
+ 5 15972
+ 17 15973
= 15974 1
+ 5 15968
+ 1 15976
+ 17 15972
+ 5 15978
= 15979 8
= 15978 1
+ 5 15967
+ 15621 15982
+ 17 15971
+ 15638 15984
= 15985 15657
+ 17 5904
+ 1015 25
= 15987 15988
+ 5 123
= 2529 15990
all 15991
spec 34 5 1654
spec 15992 2922 15993
spec 15989 15624 15994
refl 15983
law 15996
subst 15986 15982 15626 15995 15997
+ 17 15657
+ 15638 25
= 15999 16000
spec 15992 15621 15993
spec 16001 15967 16002
subst 15981 15983 15627 15998 16003
refl 15977
law 16005
subst 15980 15976 15627 16004 16006
spec 15992 1 15993
spec 32 15968 16008
subst 15975 15977 15628 16007 16009
+ 15624 15737
+ 5 16011
+ 15963 15740
+ 17 16013
= 16014 25
= 16013 1
+ 2922 15623
+ 15621 16017
+ 1 16018
+ 15622 16019
+ 1015 15962
+ 15638 16021
+ 5 16022
+ 15639 16023
= 16024 1
+ 15622 16018
+ 1 16026
+ 15639 16022
+ 5 16028
= 16029 8
= 16028 1
+ 15622 16017
+ 15621 16032
+ 15639 16021
+ 15638 16034
= 16035 15657
+ 15639 5904
+ 15639 1
+ 1015 16038
= 16037 16039
+ 15675 1
+ 5 16041
= 15678 16042
all 16043
spec 34 15622 1654
spec 16044 2922 16045
spec 16040 15623 16046
refl 16033
law 16048
subst 16036 16032 15967 16047 16049
+ 15639 15657
+ 15638 16038
= 16051 16052
spec 16044 15621 16045
spec 16053 16017 16054
subst 16031 16033 15968 16050 16055
refl 16027
law 16057
subst 16030 16026 15968 16056 16058
+ 15639 8
+ 5 16038
= 16060 16061
spec 16044 1 16045
spec 16062 16018 16063
subst 16025 16027 15969 16059 16064
+ 15623 15737
+ 15622 16066
+ 15962 15740
+ 15639 16068
= 16069 16038
= 16068 1
+ 15621 5864
+ 1 16072
+ 263 16073
+ 15638 5866
+ 5 16075
+ 5943 16076
= 16077 1
+ 263 16072
+ 1 16079
+ 5943 16075
+ 5 16081
= 16082 8
= 16081 1
+ 263 5864
+ 15621 16085
+ 5943 5866
+ 15638 16087
= 16088 15657
+ 5943 5904
+ 1015 5982
= 16090 16091
+ 6187 1
+ 5 16093
= 6392 16094
all 16095
spec 34 263 1654
spec 16096 2922 16097
spec 16092 122 16098
refl 16086
law 16100
subst 16089 16085 16017 16099 16101
+ 5943 15657
+ 15638 5982
= 16103 16104
spec 16096 15621 16097
spec 16105 5864 16106
subst 16084 16086 16018 16102 16107
refl 16080
law 16109
subst 16083 16079 16018 16108 16110
+ 5943 8
+ 5 5982
= 16112 16113
spec 16096 1 16097
spec 16114 16072 16115
subst 16078 16080 16019 16111 16116
+ 122 15737
+ 263 16118
+ 137 15740
+ 5943 16120
= 16121 5982
= 16120 1
+ 122 15736
+ 1 16124
+ 137 15739
+ 5 16126
= 16127 8
= 16126 1
+ 15621 5918
+ 15638 6311
= 16131 15657
refl 16130
law 16133
subst 16132 5918 5864 5922 16134
+ 137 15657
+ 15638 138
= 16136 16137
+ 262 8
+ 5 5991
= 16139 16140
all 16141
spec 34 122 1654
spec 16142 15621 16143
spec 16138 2922 16144
subst 16129 16130 16072 16135 16145
refl 16125
law 16147
subst 16128 16124 16072 16146 16148
spec 16142 1 16143
spec 6305 15736 16150
subst 16123 16125 16073 16149 16151
refl 16119
law 16153
subst 16122 16118 16073 16152 16154
+ 15962 1
+ 5943 138
= 16156 16157
spec 6394 122 6395
spec 16158 15737 16159
subst 16071 16119 16074 16155 16160
subst 16071 16074 16019 16117 16161
refl 16067
law 16163
subst 16070 16066 16019 16162 16164
+ 15963 1
+ 15639 16156
= 16166 16167
spec 15680 15623 15681
spec 16168 15737 16169
subst 16016 16067 16020 16165 16170
subst 16016 16020 15969 16065 16171
refl 16012
law 16173
subst 16015 16011 15969 16172 16174
+ 15964 1
+ 17 16166
= 16176 16177
spec 2531 15624 2532
spec 16178 15737 16179
subst 15966 16012 15970 16175 16180
subst 15966 15970 15628 16010 16181
+ 15625 14386
+ 15964 15613
= 16184 16176
= 15613 1
* 15730 1
* 15733 5
= 16188 1
* 15729 1
+ 55 16190
* 15732 5
+ 228 16192
= 16193 1
+ 1 16190
+ 5 16192
= 16196 8
= 16192 1
* 5764 1
+ 16199 907
* 15637 5
+ 16201 1584
= 16202 1
+ 15621 907
+ 15638 1584
= 16205 15657
refl 16204
law 16207
subst 16206 907 2922 5832 16208
= 16202 6335
= 16201 1
* 137 2922
* 262 1015
= 16213 1
* 1671 262
* 263 1
* 5 907
= 16216 16217
spec 85 137 5826
spec 16218 262 16219
* 970 262
* 904 579
= 16222 2997
spec 6170 1 6171
refl 16221
law 16225
subst 16223 970 1671 16224 16226
= 1 16222
all 5839
spec 86 137 1654
spec 16229 1 16230
spec 8815 262 16231
subst 16228 16221 16212 16232 16226
subst 16214 16221 16215 16227 16233
subst 16214 16215 15621 16220 16234
* 137 907
* 262 1584
= 16237 907
refl 16236
law 16239
subst 16238 907 2922 5832 16240
* 15637 1
* 262 1586
= 16242 16243
spec 16229 262 16230
spec 16244 1 16245
subst 16211 16236 16212 16241 16246
subst 16211 16212 15621 16235 16247
refl 16200
law 16249
subst 16210 16199 15621 16248 16250
subst 16203 16204 15736 16209 16251
* 15732 1
+ 16242 1586
= 16253 16254
* 15869 1
* 15674 1
+ 16257 59
= 16256 16258
all 16259
spec 80 5764 1654
spec 16260 262 16261
spec 16255 1 16262
subst 16198 16200 15736 16252 16263
refl 16195
law 16265
subst 16197 16190 15736 16264 16266
+ 1 16192
= 16193 16268
refl 16191
law 16270
subst 16269 55 1 7533 16271
subst 16194 16195 15737 16267 16272
* 15733 1
+ 55 16253
= 16274 16275
spec 4100 15729 4101
spec 16276 1 16277
subst 16189 16191 15737 16273 16278
= 15613 64
subst 16280 13790 15730 15946 15616
subst 16186 16187 15737 16279 16281
refl 16183
law 16283
subst 16185 14386 15737 16282 16284
+ 1 15613
= 15619 16286
= 15610 1
= 15610 5919
= 15609 1
= 15609 70
refl 15603
law 16292
subst 16291 13790 15730 15946 16293
subst 16290 15763 15632 15797 16294
refl 15604
law 16296
subst 16289 15603 15632 16295 16297
subst 16288 15660 15625 15692 16298
+ 15604 14386
refl 16300
law 16301
subst 16287 15604 15625 16299 16302
subst 15620 16183 15961 16285 16303
subst 15620 15961 15628 16182 16304
subst 15620 15628 15597 15960 16305
subst 15612 14386 17 15618 16306
subst 15602 15604 579 15608 16307
mp 15598 15599 16308
intro 16309
mp 15595 1654 16310
intro 16311
gen 16312
mp 15589 1654 16313
intro 16314
dne 16315
mp 15586 1654 16316
intro 16317
gen 16318
mp 532 15581 16319
intro 16320
dne 16321
mp 546 15575 16322
intro 16323
intro 16324
intro 16325
gen 16326
gen 16327
gen 16328
gen 16329
gen 16330
mp 556 15568 16331
intro 16332
+ 2839 17
* 733 16334
+ 122 16335
= 16336 1
* 1 5810
* 1 1570
* 17 1499
* 1 16340
+ 17 1570
+ 5 16342
+ 16341 16343
+ 16339 16344
+ 16338 16345
+ 64 16346
* 5 16334
+ 16348 122
* 16349 628
+ 16350 17
= 1 16351
= 16351 1
+ 16341 16342
+ 16339 16354
+ 16338 16355
+ 64 16356
+ 16357 5
* 5 1568
* 5 5753
* 122 1952
* 5 16361
+ 122 5753
+ 16362 16363
+ 16360 16364
+ 16359 16365
+ 5954 16366
+ 16367 17
= 16368 1
+ 16356 5
+ 64 16370
+ 16366 17
+ 5954 16372
+ 5954 1
= 16373 16374
= 16372 1
+ 16355 5
+ 16338 16377
+ 16365 17
+ 16359 16379
+ 16359 1
= 16380 16381
= 16379 1
+ 16354 5
+ 16339 16384
+ 16364 17
+ 16360 16386
+ 16360 1
= 16387 16388
= 16386 1
+ 16342 5
+ 16341 16391
+ 16363 17
+ 16362 16393
+ 16362 1
= 16394 16395
= 16393 1
+ 5 1570
+ 17 16398
+ 122 25
+ 17 123
= 16400 16401
spec 6306 5 6307
spec 16402 1570 16403
+ 1570 5
+ 17 16405
+ 5753 17
+ 122 16407
= 16408 123
spec 5804 5 5805
refl 16406
law 16411
subst 16409 16405 16398 16410 16412
+ 16363 1
+ 122 5802
= 16414 16415
spec 6323 1570 6324
spec 16416 5 16417
subst 16397 16406 16399 16413 16418
subst 16397 16399 16343 16404 16419
refl 16392
law 16421
subst 16396 16391 16343 16420 16422
+ 16364 1
+ 16362 16414
= 16424 16425
* 137 2740
* 17 16427
+ 16428 5
+ 16429 1
+ 16428 8
= 16430 16431
all 16432
spec 23 16341 1654
spec 16433 16342 16434
spec 16426 5 16435
subst 16390 16392 16344 16423 16436
refl 16385
law 16438
subst 16389 16384 16344 16437 16439
+ 16365 1
+ 16360 16424
= 16441 16442
* 17 5764
+ 16444 5
+ 16445 1
+ 16444 8
= 16446 16447
all 16448
spec 23 16339 1654
spec 16449 16354 16450
spec 16443 5 16451
subst 16383 16385 16345 16440 16452
refl 16378
law 16454
subst 16382 16377 16345 16453 16455
+ 16366 1
+ 16359 16441
= 16457 16458
* 17 864
+ 16460 5
+ 16461 1
+ 16460 8
= 16462 16463
all 16464
spec 23 16338 1654
spec 16465 16355 16466
spec 16459 5 16467
subst 16376 16378 16346 16456 16468
refl 16371
law 16470
subst 16375 16370 16346 16469 16471
+ 16367 1
+ 5954 16457
= 16473 16474
+ 16405 1
+ 1570 8
= 16476 16477
all 16478
spec 23 64 1654
spec 16479 16356 16480
spec 16475 5 16481
subst 16369 16371 16347 16472 16482
= 16351 42
= 16350 1
+ 16339 17
+ 64 16486
* 16487 2246
+ 16360 122
+ 5954 16489
* 16490 8891
= 16491 1
+ 64 16338
+ 16493 16355
+ 5954 16359
+ 16495 1
+ 5954 16381
= 16496 16497
spec 16479 16338 16480
spec 16498 16355 16499
* 64 2246
* 16486 2246
+ 16501 16502
* 5954 8891
* 16489 8891
+ 16504 16505
= 16506 1
+ 16493 16502
+ 16495 16505
= 16509 16496
= 16505 1
+ 16339 16341
+ 16512 16342
+ 16360 16362
+ 16514 1
+ 16360 16395
= 16515 16516
spec 16449 16341 16450
spec 16517 16342 16518
* 16339 2246
* 17 2246
+ 16520 16521
* 16360 8891
* 122 8891
+ 16523 16524
= 16525 1
+ 16512 16521
+ 16514 16524
= 16528 16515
= 16524 1
+ 2546 1570
* 122 51
+ 16532 5753
= 16533 5803
spec 53 17 1654
refl 16531
law 16536
subst 16534 2546 17 16535 16537
* 122 299
+ 16532 321
= 16539 16540
spec 5911 51 5912
spec 16541 122 16542
subst 16530 16531 16342 16538 16543
refl 16527
law 16545
subst 16529 16521 16342 16544 16546
+ 1 16524
= 16525 16548
= 16523 1
* 16339 51
* 16339 122
+ 16551 16552
* 16360 51
* 16360 137
+ 16554 16555
= 16556 1
+ 16339 16552
+ 16360 16555
= 16559 16388
= 16555 1
* 1570 122
* 1 16562
* 5753 137
* 5 16564
= 16565 59
* 5753 1
* 122 970
= 16567 16568
spec 5894 122 5895
spec 16569 122 16570
refl 16563
law 16572
subst 16566 16562 16340 16571 16573
* 16360 1
* 5 16567
= 16575 16576
spec 85 1570 5826
spec 16577 122 16578
subst 16561 16563 16341 16574 16579
refl 16558
law 16581
subst 16560 16552 16341 16580 16582
+ 1 16555
= 16556 16584
spec 53 16339 1654
refl 16553
law 16587
subst 16585 16551 16339 16586 16588
subst 16557 16558 16512 16583 16589
* 16360 299
+ 16554 16575
= 16591 16592
* 16444 8
* 16444 5
* 16444 1
+ 16595 16596
= 16594 16597
all 16598
spec 74 16339 1654
spec 16599 51 16600
spec 16593 122 16601
subst 16550 16553 16512 16590 16602
refl 16522
law 16604
subst 16549 16520 16512 16603 16605
subst 16526 16527 16513 16547 16606
* 16489 1
+ 16575 321
= 16608 16609
* 16445 1
+ 16596 59
= 16611 16612
all 16613
spec 80 16339 1654
spec 16614 17 16615
spec 16610 2246 16616
subst 16511 16522 16513 16607 16617
subst 16511 16513 16355 16519 16618
refl 16508
law 16620
subst 16510 16502 16355 16619 16621
+ 1 16505
= 16506 16623
= 16504 1
* 64 51
* 64 122
+ 16626 16627
* 5954 51
* 5954 137
+ 16629 16630
= 16631 1
+ 64 16627
+ 5954 16630
= 16634 16374
spec 11020 122 11021
refl 16633
law 16637
subst 16635 16627 16338 16636 16638
+ 1 16630
= 16631 16640
spec 53 64 1654
refl 16628
law 16643
subst 16641 16626 64 16642 16644
subst 16632 16633 16493 16639 16645
* 5954 299
+ 16629 11018
= 16647 16648
* 1570 8
* 1570 5
+ 16651 5956
= 16650 16652
all 16653
spec 74 64 1654
spec 16654 51 16655
spec 16649 122 16656
subst 16625 16628 16493 16646 16657
refl 16503
law 16659
subst 16624 16501 16493 16658 16660
subst 16507 16508 16494 16622 16661
* 16490 1
+ 11018 16608
= 16663 16664
* 16405 1
+ 5956 59
= 16666 16667
all 16668
spec 80 64 1654
spec 16669 16486 16670
spec 16665 2246 16671
subst 16492 16503 16494 16662 16672
subst 16492 16494 16357 16500 16673
* 16487 366
* 16490 628
= 16676 16663
= 628 1
spec 5920 51 5921
= 1 4423
= 4423 1
= 15924 203
add0 122
law 16683
refl 2291
law 16685
subst 16682 2290 122 16684 16686
addS 122 0
law 16688
subst 16681 2291 366 16687 16689
refl 2251
law 16691
subst 16680 2251 366 16690 16692
subst 16678 2251 2246 16679 16693
refl 16675
law 16695
subst 16677 366 2246 16694 16696
* 1 628
= 16350 16698
= 16349 1
+ 64 16339
+ 16701 17
+ 5954 16360
+ 16703 1
+ 5954 16388
= 16704 16705
spec 16479 16339 16480
spec 16706 17 16707
= 16349 2222
= 16348 1
* 1 16398
* 5 25
+ 5954 59
= 16712 16713
spec 73 5 10372
spec 16714 1570 16715
= 16348 59
= 16334 1
= 16334 42
refl 512
law 16720
subst 16719 416 1570 6101 16721
subst 16718 16405 16398 16410 16722
refl 515
law 16724
subst 16717 512 16398 16723 16725
subst 16710 16711 16701 16716 16726
refl 516
law 16728
subst 16709 515 16701 16727 16729
subst 16700 16702 16487 16708 16730
refl 517
law 16732
subst 16699 516 16487 16731 16733
subst 16485 16675 16488 16697 16734
subst 16485 16488 16357 16674 16735
refl 518
law 16737
subst 16484 517 16357 16736 16738
subst 16353 16358 16347 16483 16739
subst 16352 518 16347 16740 16738
+ 16341 16398
+ 16339 16742
+ 16338 16743
+ 64 16744
+ 17 16745
+ 17 5753
+ 16362 16747
+ 16360 16748
+ 16359 16749
+ 5954 16750
+ 122 16751
= 16752 1
+ 17 16744
+ 64 16754
+ 122 16750
+ 5954 16756
= 16757 16374
= 16756 1
+ 17 16743
+ 16338 16760
+ 122 16749
+ 16359 16762
= 16763 16381
= 16762 1
+ 17 16742
+ 16339 16766
+ 122 16748
+ 16360 16768
= 16769 16388
= 16768 1
+ 16341 16399
+ 122 16747
+ 16362 16773
= 16774 16395
refl 16772
law 16776
subst 16775 16399 16343 16404 16777
+ 122 16395
+ 16362 123
= 16779 16780
spec 6306 16341 6307
spec 16781 16398 16782
subst 16771 16772 16344 16778 16783
refl 16767
law 16785
subst 16770 16766 16344 16784 16786
+ 122 16388
+ 16360 123
= 16788 16789
spec 6306 16339 6307
spec 16790 16742 16791
subst 16765 16767 16345 16787 16792
refl 16761
law 16794
subst 16764 16760 16345 16793 16795
+ 122 16381
+ 16359 123
= 16797 16798
spec 6306 16338 6307
spec 16799 16743 16800
subst 16759 16761 16346 16796 16801
refl 16755
law 16803
subst 16758 16754 16346 16802 16804
+ 122 16374
+ 5954 123
= 16806 16807
spec 6306 64 6307
spec 16808 16744 16809
subst 16753 16755 16347 16805 16810
= 16336 123
= 16335 1
+ 1 1136
+ 51 16814
* 16815 16398
+ 5 8802
+ 51 16817
* 16818 16747
= 16819 1
+ 16338 16512
+ 64 16821
+ 16398 16822
+ 16359 16514
+ 5954 16824
+ 16747 16825
= 16826 1
+ 16341 1570
+ 16339 16828
+ 16338 16829
+ 64 16830
+ 5 16831
+ 16362 5753
+ 16360 16833
+ 16359 16834
+ 5954 16835
+ 17 16836
= 16837 1
+ 5 16830
+ 64 16839
+ 17 16835
+ 5954 16841
= 16842 16374
= 16841 1
+ 5 16829
+ 16338 16845
+ 17 16834
+ 16359 16847
= 16848 16381
= 16847 1
+ 5 16828
+ 16339 16851
+ 17 16833
+ 16360 16853
= 16854 16388
+ 17 16395
+ 16362 25
= 16856 16857
spec 15992 16341 15993
spec 16858 1570 16859
refl 16852
law 16861
subst 16855 16851 16742 16860 16862
+ 17 16388
+ 16360 25
= 16864 16865
spec 15992 16339 15993
spec 16866 16828 16867
subst 16850 16852 16743 16863 16868
refl 16846
law 16870
subst 16849 16845 16743 16869 16871
+ 17 16381
+ 16359 25
= 16873 16874
spec 15992 16338 15993
spec 16875 16829 16876
subst 16844 16846 16744 16872 16877
refl 16840
law 16879
subst 16843 16839 16744 16878 16880
+ 17 16374
+ 5954 25
= 16882 16883
spec 15992 64 15993
spec 16884 16830 16885
subst 16838 16840 16745 16881 16886
+ 1570 16822
+ 5 16888
+ 5753 16825
+ 17 16890
= 16891 25
= 16890 1
+ 1570 16821
+ 64 16894
+ 5753 16824
+ 5954 16896
= 16897 16374
= 16896 1
+ 1570 16512
+ 16338 16900
+ 5753 16514
+ 16359 16902
= 16903 16381
= 16902 1
+ 1570 16341
+ 16339 16906
+ 5753 16362
+ 16360 16908
= 16909 16388
spec 5804 16341 5805
refl 16907
law 16912
subst 16910 16906 16828 16911 16913
+ 5753 16388
+ 16360 5802
= 16915 16916
+ 5764 8
+ 5764 1
+ 5 16919
= 16918 16920
all 16921
spec 34 1570 1654
spec 16922 16339 16923
spec 16917 16341 16924
subst 16905 16907 16829 16914 16925
refl 16901
law 16927
subst 16904 16900 16829 16926 16928
+ 5753 16381
+ 16359 5802
= 16930 16931
spec 16922 16338 16923
spec 16932 16512 16933
subst 16899 16901 16830 16929 16934
refl 16895
law 16936
subst 16898 16894 16830 16935 16937
+ 5753 16374
+ 5954 5802
= 16939 16940
spec 16922 64 16923
spec 16941 16821 16942
subst 16893 16895 16831 16938 16943
refl 16889
law 16945
subst 16892 16888 16831 16944 16946
+ 16747 1
+ 17 5802
= 16948 16949
spec 2531 1570 2532
spec 16950 16822 16951
subst 16827 16889 16832 16947 16952
subst 16827 16832 16745 16887 16953
* 51 16398
* 16814 16398
+ 16955 16956
* 51 16747
* 16817 16747
+ 16958 16959
= 16960 1
+ 16398 16956
+ 16747 16959
= 16963 16948
= 16959 1
+ 16338 16341
+ 16701 16966
+ 16359 16362
+ 16703 16968
= 16969 1
+ 16339 16966
+ 64 16971
+ 16360 16968
+ 5954 16973
= 16974 16374
+ 16360 16381
+ 16359 16388
= 16976 16977
+ 16444 1
+ 5 16979
= 16447 16980
all 16981
spec 34 16339 1654
spec 16982 16338 16983
spec 16978 16341 16984
refl 16972
law 16986
subst 16975 16971 16821 16985 16987
spec 16706 16966 16707
subst 16970 16972 16822 16988 16989
* 1136 16398
+ 16711 16991
* 5 16747
* 8802 16747
+ 16993 16994
= 16995 1
+ 16701 16991
+ 16703 16994
= 16998 16704
= 16994 1
* 1136 5
* 1136 1570
+ 17001 17002
* 8802 17
* 8802 5753
+ 17004 17005
= 17006 1
+ 16338 17002
+ 16359 17005
= 17009 16381
= 17005 1
* 122 1570
* 1 17012
* 137 5753
* 5 17014
= 17015 59
= 17014 1
* 416 122
* 2839 137
= 17019 1671
refl 17018
law 17021
subst 17020 416 1570 6101 17022
= 1 17019
* 2839 1
* 137 321
= 17025 17026
spec 8816 17 8817
spec 17027 122 17028
subst 17024 17018 17012 17029 17022
subst 17017 17018 16562 17023 17030
subst 17017 16562 16340 16571 17031
refl 17013
law 17033
subst 17016 17012 16340 17032 17034
spec 8805 1570 8806
subst 17011 17013 16341 17035 17036
refl 17008
law 17038
subst 17010 17002 16341 17037 17039
+ 1 17005
= 17006 17041
= 17004 1
* 1 158
* 5 156
= 17045 59
spec 6099 5 6100
refl 17044
law 17048
subst 17046 158 5810 17047 17049
spec 8805 5 8806
subst 17043 17044 16338 17050 17051
refl 17003
law 17053
subst 17042 17001 16338 17052 17054
subst 17007 17008 16966 17040 17055
* 8802 25
+ 17004 8803
= 17057 17058
* 5713 8
* 5713 5
* 5713 1
+ 17061 17062
= 17060 17063
all 17064
spec 74 1136 1654
spec 17065 5 17066
spec 17059 1570 17067
subst 17000 17003 16966 17056 17068
refl 16997
law 17070
subst 16999 16991 16966 17069 17071
+ 1 16994
= 16995 17073
refl 16992
law 17075
subst 17074 16711 16701 16716 17076
subst 16996 16997 16967 17072 17077
* 16817 1
+ 59 8803
= 17079 17080
spec 79 1136 10383
spec 17081 16398 17082
subst 16965 16992 16967 17078 17083
subst 16965 16967 16822 16990 17084
refl 16962
law 17086
subst 16964 16956 16822 17085 17087
+ 1 16959
= 16960 17089
= 16958 1
* 51 1570
+ 228 17092
* 51 5753
+ 9464 17094
= 17095 1
+ 5 17092
+ 17 17094
= 17098 25
spec 56 1570 1654
refl 17097
law 17101
subst 17099 17092 1570 17100 17102
+ 1 17094
= 17095 17104
spec 56 5 1654
refl 17093
law 17107
subst 17105 228 5 17106 17108
subst 17096 17097 16398 17103 17109
* 51 25
+ 9464 55
= 17111 17112
spec 10431 5 10432
spec 17113 1570 17114
subst 17091 17093 16398 17110 17115
refl 16957
law 17117
subst 17090 16955 16398 17116 17118
subst 16961 16962 16823 17088 17119
* 16818 1
+ 55 17079
= 17121 17122
spec 4100 16814 4101
spec 17123 16398 17124
subst 16820 16957 16823 17120 17125
subst 16820 16823 16745 16954 17126
* 16815 512
* 16818 16334
= 17129 17121
refl 17128
law 17131
subst 17130 512 16398 16723 17132
* 1 16334
= 16335 17134
= 733 1
+ 16814 51
+ 16817 51
= 17138 1
+ 51 1136
+ 1 17140
spec 10232 1136 10234
+ 1 1666
+ 8802 51
+ 5 17144
= 17145 8
+ 8802 1
+ 1 8802
= 17147 17148
spec 15 1136 1654
spec 17149 51 17150
refl 17143
law 17152
subst 17146 1666 17140 17151 17153
+ 16817 1
+ 5 17147
= 17155 17156
spec 22 1136 10291
spec 17157 51 17158
subst 17139 17143 17141 17154 17159
subst 17139 17141 16815 17142 17160
s 16814
= 1 17138
+ 16814 0
s 17164
+ 16817 0
s 17166
= 17167 203
add0 16814
law 17169
refl 17165
law 17171
subst 17168 17164 16814 17170 17172
addS 16814 0
law 17174
subst 17139 17165 17162 17173 17175
refl 17137
law 17177
subst 17163 17137 17162 17176 17178
= 733 203
= 635 1
* 2246 1
* 8891 5
= 17183 1
+ 55 321
+ 228 968
= 17186 1
+ 1 321
+ 5 968
= 17189 8
refl 17188
law 17191
subst 17190 321 1136 6529 17192
+ 1 968
= 17186 17194
refl 17185
law 17196
subst 17195 55 1 7533 17197
subst 17187 17188 16814 17193 17198
* 8891 1
+ 55 970
= 17200 17201
spec 4100 122 4101
spec 17202 1 17203
subst 17184 17185 16814 17199 17204
= 635 64
refl 371
law 17207
subst 17206 366 2246 16694 17208
subst 17181 17182 16814 17205 17209
refl 511
law 17211
subst 17180 371 16814 17210 17212
subst 17136 17162 17137 17179 17213
subst 17136 17137 16815 17161 17214
refl 513
law 17216
subst 17135 511 16815 17215 17217
subst 16813 17128 16816 17133 17218
subst 16813 16816 16745 17127 17219
refl 514
law 17221
subst 16812 513 16745 17220 17222
subst 16337 16746 16347 16811 17223
subst 16337 16347 518 16741 17224
gen 17225
gen 17226
gen 17227
gen 17228
mp 523 16333 17229
intro 17230
imp 490 15143
all 17232
imp 17233 89
all 17234
imp 17235 89
imp 214 17236
all 17237
spec 17237 1 1654
spec 102 1 1654
mp 102 17239 17240
intro 17241
imp 370 15143
all 17243
imp 17244 89
all 17245
imp 17246 89
imp 446 17247
imp 17237 17248
all 17249
= 7 0
imp 17251 89
all 17252
imp 17253 89
imp 17254 501
all 17255
imp 17256 89
all 17257
imp 17258 89
imp 107 17259
ind 17237
* 6 122
s 17262
* 17263 1
* 248 0
s 17265
= 17264 17266
imp 17267 89
all 17268
imp 17269 89
imp 17254 17270
all 17271
spec 17257 0 1654
spec 191 1 1654
imp 107 196
imp 246 17275
= 732 17
imp 17277 89
all 17278
imp 17279 89
imp 118 9574
imp 17280 17281
all 17282
spec 135 203 1654
spec 17283 0 17284
spec 17276 1 17285
mp 17254 17286 1654
mp 107 17287 8350
mp 190 17274 17288
intro 17289
dne 17290
intro 17291
gen 17292
mp 17272 17273 17293
intro 17294
intro 17295
mp 17260 17261 17296
spec 14345 5 14346
mp 112 17298 14348
mp 446 17299 1654
mp 214 1654 17300
= 7 628
imp 17302 89
all 17303
imp 17304 89
* 13825 17
s 17306
= 15153 17307
imp 17308 89
all 17309
imp 17310 89
imp 17305 17311
all 17312
imp 17313 89
all 17314
imp 17315 89
* 451 5
= 17317 15363
imp 17318 89
all 17319
imp 17320 89
imp 17321 89
all 17322
= 123 122
imp 17324 89
all 17325
imp 17326 89
* 581 5
= 17328 15374
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
all 17333
imp 17334 89
imp 15134 17335
imp 15302 17336
imp 13823 17337
imp 13816 17338
imp 13391 13873
imp 312 17340
all 17341
* 752 5
s 15399
= 17343 17344
imp 17345 89
all 17346
imp 17347 89
imp 17348 89
all 17349
imp 17350 89
imp 446 17351
imp 13954 17352
imp 17342 17353
imp 13869 17354
all 17355
= 299 586
imp 17357 89
all 17358
imp 17359 89
= 59 757
imp 17361 89
all 17362
imp 17363 89
imp 431 17364
imp 312 17365
all 17366
* 785 5
* 13088 1
s 17369
= 17368 17370
imp 17371 89
all 17372
imp 17373 89
imp 17374 89
all 17375
imp 17376 89
imp 446 17377
imp 442 17378
imp 17367 17379
imp 17360 17380
all 17381
all 17382
spec 467 122 1654
spec 17383 17 17384
spec 17356 17 17385
spec 17339 5 17386
mp 427 17387 1654
mp 438 17388 1654
spec 102 17 1654
mp 17327 17389 17390
mp 807 17391 1654
= 7 630
imp 17393 89
all 17394
imp 17395 89
* 15504 17
s 17397
= 15536 17398
imp 17399 89
all 17400
imp 17401 89
imp 17396 17402
all 17403
imp 17404 89
all 17405
imp 17406 89
= 7 856
imp 17408 89
all 17409
imp 17410 89
* 14098 1
* 14129 17
s 17413
= 17412 17414
imp 17415 89
all 17416
imp 17417 89
imp 17411 17418
all 17419
imp 17420 89
all 17421
imp 17422 89
* 137 17398
+ 17424 17
* 15504 17425
s 17426
= 15536 17427
imp 17428 89
all 17429
imp 17430 89
imp 17396 17431
all 17432
* 17 15363
+ 17434 1
spec 17421 17435 1654
* 785 1
= 17437 5
imp 17438 89
all 17439
imp 17440 89
s 15613
* 15202 17442
* 122 17442
+ 17444 5
* 13825 17445
s 17446
= 1 17427
* 15504 1
s 17449
* 137 17450
+ 17451 1
* 15504 17452
s 17453
* 15506 17450
= 17454 17455
* 14129 1
s 17457
* 5 17458
+ 17459 1
* 14129 17460
s 17461
* 14129 5
s 17463
* 17464 17458
= 17462 17465
all 17466
spec 478 13825 1654
spec 17467 122 17468
spec 17456 5 17469
refl 17447
law 17471
subst 17448 17447 17443 17470 17472
imp 3533 89
* 15506 17398
= 15536 17475
imp 17476 89
all 17477
imp 17478 89
* 14129 262
s 17480
= 17437 17481
imp 17482 89
all 17483
imp 17484 89
* 17481 5
= 17437 17486
imp 17487 89
all 17488
imp 17489 89
imp 17485 17490
= 15456 17
imp 17492 89
all 17493
imp 17494 89
= 15456 69
imp 17496 89
all 17497
imp 17498 89
imp 17495 17499
all 17500
* 203 579
s 17502
spec 332 17503 1654
spec 17501 15202 17504
spec 17491 17442 17505
= 7 262
imp 17507 89
all 17508
imp 17509 89
= 17412 17481
imp 17511 89
all 17512
imp 17513 89
imp 15533 17514
spec 17515 1 1654
spec 219 137 15092
spec 335 1 1654
spec 334 137 17518
mp 17396 17519 1654
mp 13235 17517 17520
mp 17474 17521 1654
mp 17510 17516 17522
mp 15540 17506 17523
mp 17479 1654 17524
intro 17525
* 14129 122
s 17527
* 17481 17528
= 17412 17529
imp 17530 89
all 17531
imp 17532 89
subst 4896 1 137 1654 4913
* 856 757
s 17535
* 17536 1
= 17537 5
imp 17538 89
all 17539
imp 17540 89
* 17442 15202
= 1 17475
* 15506 1
* 1 15506
= 17544 17545
spec 66 15202 1654
spec 17546 17442 17547
refl 17443
law 17549
subst 17543 17443 17542 17548 17550
* 13058 1
= 17552 17398
imp 17553 89
all 17554
imp 17555 89
= 17537 17528
imp 17557 89
all 17558
imp 17559 89
* 17528 5
= 17537 17561
imp 17562 89
all 17563
imp 17564 89
imp 17560 17565
* 1787 790
s 17567
* 17568 1
= 17569 17
imp 17570 89
all 17571
imp 17572 89
= 17569 69
imp 17574 89
all 17575
imp 17576 89
imp 17573 17577
all 17578
spec 332 13029 1654
spec 17579 17442 17580
spec 17566 15202 17581
* 13029 17
= 17583 17442
spec 17554 17 1654
mp 17584 17585 1654
intro 17586
mp 17556 17582 17587
subst 17541 17542 17443 17551 17588
subst 17533 137 1 17534 17589
mp 17479 1654 17590
intro 17591
mp 17474 17526 17592
intro 17593
dne 17594
subst 17441 17443 17447 17473 17595
intro 17596
gen 17597
mp 17433 17436 17598
intro 17599
mp 17423 1654 17600
intro 17601
gen 17602
mp 17320 1654 17603
intro 17604
dne 17605
mp 17407 1654 17606
intro 17607
gen 17608
mp 17323 17392 17609
intro 17610
dne 17611
mp 17316 1654 17612
intro 17613
gen 17614
mp 17235 17301 17615
intro 17616
dne 17617
intro 17618
intro 17619
gen 17620
mp 17250 17297 17621
mp 17238 17242 17622
intro 17623
intro 17624
gen 17625
gen 17626
mp 510 17231 17627
intro 17628
s 158
* 17 17630
+ 17631 5
* 122 17632
s 17633
= 17634 1
* 1 10952
+ 1655 5954
+ 17636 17637
+ 51 17638
s 416
* 17640 17630
= 1 17641
= 17641 1
+ 51 5954
+ 51 1655
* 17644 17645
+ 51 1570
+ 51 5810
* 17647 17648
= 17649 1
+ 17636 5954
+ 17645 17651
* 5 16340
+ 17653 1570
+ 17648 17654
= 17655 1
+ 1655 17651
+ 51 17657
+ 5810 17654
+ 51 17659
= 17660 299
+ 17653 1
+ 5810 17662
+ 5810 1
+ 17653 17664
= 17663 17665
+ 1568 8
+ 1568 1
+ 5 17668
= 17667 17669
all 17670
spec 34 1655 1654
spec 17671 17636 17672
spec 17666 5954 17673
refl 17658
law 17675
subst 17661 17657 17638 17674 17676
+ 17648 1
+ 51 17664
= 17678 17679
spec 2218 1655 2219
spec 17680 17651 17681
subst 17656 17658 17639 17677 17682
* 51 17645
* 5954 17645
+ 17684 17685
* 51 17648
* 1570 17648
+ 17687 17688
= 17689 1
+ 17645 17685
+ 17648 17688
= 17692 17678
= 17688 1
+ 5954 17636
+ 1570 1
+ 1 1570
= 17696 17697
spec 15 5954 1654
spec 17698 17636 17699
* 5954 1655
+ 16629 17701
* 1570 51
* 1570 5810
+ 17703 17704
= 17705 1
+ 5954 17701
+ 1570 17704
= 17708 17696
= 17704 1
* 1 998
* 5 17711
* 5 1499
* 17 17713
= 17714 1
* 64 998
spec 11020 998 11021
* 59 998
* 69 1499
* 1 1499
= 17719 17720
refl 17718
law 17722
subst 17721 59 64 11028 17723
= 1 17719
spec 84 998 11033
subst 17725 17718 17712 17726 17723
subst 17715 17718 17716 17724 17727
subst 17715 17716 17636 17717 17728
* 17 1655
* 5 17730
* 122 5810
* 17 17732
= 17733 70
= 17732 1
* 1655 17
spec 5878 17 5879
* 70 17
* 158 122
= 17739 1136
refl 17738
law 17741
subst 17740 70 1655 5854 17742
= 1 17739
spec 5890 17 5896
subst 17744 17738 17730 17745 17742
subst 17735 17738 17736 17743 17746
subst 17735 17736 17711 17737 17747
refl 17731
law 17749
subst 17734 17730 17711 17748 17750
spec 5958 1655 5961
subst 17710 17731 17712 17751 17752
subst 17710 17712 17636 17729 17753
refl 17707
law 17755
subst 17709 17701 17636 17754 17756
+ 1 17704
= 17705 17758
spec 53 5954 1654
refl 17702
law 17761
subst 17759 16629 5954 17760 17762
subst 17706 17707 17695 17757 17763
* 1570 299
+ 17703 5956
= 17765 17766
* 5753 8
* 5753 5
+ 17769 16567
= 17768 17770
all 17771
spec 74 5954 1654
spec 17772 51 17773
spec 17767 1655 17774
subst 17694 17702 17695 17764 17775
subst 17694 17695 17651 17700 17776
refl 17691
law 17778
subst 17693 17685 17651 17777 17779
+ 1 17688
= 17689 17781
= 17687 1
* 51 1655
+ 10410 17784
* 51 5810
+ 10410 17786
= 17787 1
+ 51 17784
+ 51 17786
= 17790 299
spec 56 1655 1654
refl 17789
law 17793
subst 17791 17784 1655 17792 17794
+ 1 17786
= 17787 17796
refl 17785
law 17798
subst 17797 10410 51 10422 17799
subst 17788 17789 17645 17795 17800
spec 10427 1655 10433
subst 17783 17785 17645 17801 17802
refl 17686
law 17804
subst 17782 17684 17645 17803 17805
subst 17690 17691 17652 17780 17806
* 17647 1
+ 55 5956
= 17808 17809
spec 4100 5954 4101
spec 17810 17645 17811
subst 17650 17686 17652 17807 17812
subst 17650 17652 17639 17683 17813
* 17644 469
* 17647 17630
= 17816 17808
= 17630 1
+ 1 5810
= 17664 17819
spec 15 1655 1654
spec 17820 51 17821
s 1655
+ 5810 51
= 1 17824
= 17824 1
+ 1655 0
s 17827
+ 5810 0
s 17829
= 17830 203
add0 1655
law 17832
refl 17828
law 17834
subst 17831 17827 1655 17833 17835
addS 1655 0
law 17837
subst 17826 17828 17823 17836 17838
refl 1656
law 17840
subst 17825 1656 17823 17839 17841
= 17630 203
refl 469
law 17844
subst 17843 70 1655 5854 17845
subst 17818 17823 1656 17842 17846
subst 17818 1656 17645 17822 17847
refl 17815
law 17849
subst 17817 469 17645 17848 17850
* 1 17630
= 17641 17852
= 17640 1
+ 5954 51
spec 17698 51 17699
s 5954
+ 1570 51
= 1 17858
= 17858 1
+ 5954 0
s 17861
+ 1570 0
s 17863
= 17864 203
add0 5954
law 17866
refl 17862
law 17868
subst 17865 17861 5954 17867 17869
addS 5954 0
law 17871
subst 17860 17862 17857 17870 17872
refl 17855
law 17874
subst 17859 17855 17857 17873 17875
= 17640 203
refl 474
law 17878
subst 17877 69 5954 5966 17879
subst 17854 17857 17855 17876 17880
subst 17854 17855 17644 17856 17881
refl 475
law 17883
subst 17853 474 17644 17882 17884
subst 17643 17815 17646 17851 17885
subst 17643 17646 17639 17814 17886
subst 17642 475 17639 17887 17884
+ 17638 51
+ 5810 1570
+ 17653 17890
+ 17891 51
= 17892 1
+ 51 17637
+ 17636 17894
+ 17653 299
+ 51 17662
= 17896 17897
* 17 16361
+ 17899 8
+ 17899 1
+ 5 17901
= 17900 17902
all 17903
spec 34 17636 1654
spec 17904 51 17905
spec 17898 17637 17906
+ 17637 51
+ 17636 17908
+ 17890 51
+ 17653 17910
= 17911 17662
= 17910 1
+ 1655 17644
+ 5810 299
= 17915 17679
spec 17671 51 17672
spec 17916 5954 17917
+ 1655 17855
+ 5810 17858
= 17920 17664
refl 17919
law 17922
subst 17921 17855 17644 17856 17923
+ 17890 1
+ 5810 17696
= 17925 17926
+ 1568 5
+ 17928 1
= 17929 17667
all 17930
spec 23 1655 1654
spec 17931 5954 17932
spec 17927 51 17933
subst 17913 17919 17914 17924 17934
subst 17913 17914 17894 17918 17935
refl 17909
law 17937
subst 17912 17908 17894 17936 17938
+ 17891 1
+ 17653 17925
= 17940 17941
+ 17899 5
+ 17943 1
= 17944 17900
all 17945
spec 23 17636 1654
spec 17946 17637 17947
spec 17942 51 17948
subst 17893 17909 17895 17939 17949
subst 17893 17895 17639 17907 17950
s 17638
= 1 17892
+ 17638 0
s 17954
+ 17891 0
s 17956
= 17957 203
add0 17638
law 17959
refl 17955
law 17961
subst 17958 17954 17638 17960 17962
addS 17638 0
law 17964
subst 17893 17955 17952 17963 17965
refl 17889
law 17967
subst 17953 17889 17952 17966 17968
= 17634 203
= 17633 1
+ 11045 5
+ 1 17972
* 17 17973
* 5 1570
+ 17975 17
+ 5 17976
* 122 17977
= 17978 1
* 17 17972
+ 70 17980
* 122 17976
+ 158 17982
= 17983 1
+ 1655 17980
+ 5810 17982
= 17986 17664
= 17982 1
* 17 11045
+ 17989 69
* 122 17975
+ 17991 416
= 17992 1
+ 17636 69
+ 17653 416
= 17995 17662
refl 17994
law 17997
subst 17996 69 5954 5966 17998
+ 1 416
= 17992 18000
= 17991 1
* 1 11013
* 5 17012
= 18004 59
= 17012 1
* 5954 17
spec 5958 17 5961
= 17018 1136
refl 11024
law 18010
subst 18009 69 5954 5966 18011
= 1 17018
spec 5973 17 5974
subst 18013 11024 11013 18014 18011
subst 18006 11024 18007 18012 18015
subst 18006 18007 10952 18008 18016
refl 18003
law 18018
subst 18005 11013 10952 18017 18019
* 1655 5954
spec 5878 5954 5879
* 70 5954
* 158 1570
= 18024 16339
refl 18023
law 18026
subst 18025 70 1655 5854 18027
= 1 18024
spec 5890 5954 5896
subst 18029 18023 17989 18030 18027
subst 18002 18023 18021 18028 18031
subst 18002 18021 18003 18022 18032
subst 18002 18003 17636 18020 18033
refl 17990
law 18035
subst 18001 17989 17636 18034 18036
subst 17993 17994 17651 17999 18037
+ 17975 1
* 122 18039
+ 17991 321
= 18040 18041
spec 5911 11045 5912
spec 18042 5 18043
subst 17988 17990 17651 18038 18044
refl 17985
law 18046
subst 17987 17980 17651 18045 18047
+ 1 17982
= 17983 18049
refl 17981
law 18051
subst 18050 70 1655 5854 18052
subst 17984 17985 17657 18048 18053
spec 5911 1 5912
spec 2567 17972 18055
subst 17979 17981 17657 18054 18056
subst 17979 17657 17638 17674 18057
= 17633 321
= 17632 1
+ 17972 1
+ 17976 5
= 18062 1
+ 11045 13
+ 17975 8
+ 5 18039
= 18065 18066
* 17 5753
+ 18068 8
+ 18068 1
+ 5 18070
= 18069 18071
all 18072
spec 34 11045 1654
spec 18073 1 18074
spec 18067 5 18075
+ 11045 8
+ 17975 18
= 18078 18039
refl 18077
law 18080
subst 18079 8 13 6593 18081
+ 17976 1
+ 17975 25
= 18083 18084
+ 18068 5
+ 18086 1
= 18087 18069
all 18088
spec 23 11045 1654
spec 18089 5 18090
spec 18085 1 18091
subst 18063 18077 18064 18082 18092
subst 18063 18064 17973 18076 18093
= 17632 13
= 17631 1
* 5 17645
* 17 17648
= 18098 1
+ 5 11045
spec 6591 11045 6592
* 5 1655
+ 2544 18102
* 17 5810
+ 2546 18104
= 18105 1
+ 5 18102
+ 17 18104
= 18108 25
= 18104 1
* 64 17
spec 11020 17 11021
* 59 17
* 69 122
= 18114 1136
refl 18113
law 18116
subst 18115 59 64 11028 18117
= 1 18114
spec 84 17 11033
subst 18119 18113 18102 18120 18117
subst 18110 18113 18111 18118 18121
subst 18110 18111 11045 18112 18122
refl 18107
law 18124
subst 18109 18102 11045 18123 18125
+ 1 18104
= 18105 18127
refl 18103
law 18129
subst 18128 2544 5 2552 18130
subst 18106 18107 18100 18126 18131
spec 2564 1655 2570
subst 18099 18103 18100 18132 18133
subst 18099 18100 17972 18101 18134
= 17631 70
refl 470
law 18137
subst 18136 469 17645 17848 18138
subst 18096 18097 17972 18135 18139
refl 471
law 18141
subst 18095 470 17972 18140 18142
subst 18060 18061 17973 18094 18143
refl 472
law 18145
subst 18059 471 17973 18144 18146
subst 17971 17974 17638 18058 18147
refl 473
law 18149
subst 17970 472 17638 18148 18150
subst 17635 17952 17889 17969 18151
subst 17635 17889 17639 17951 18152
subst 17635 17639 475 17888 18153
gen 18154
gen 18155
gen 18156
mp 479 17629 18157
intro 18158
* 12403 5
* 13029 1
s 18161
= 18160 18162
imp 18163 89
all 18164
imp 18165 89
imp 18166 89
all 18167
imp 18168 89
= 58 262
imp 18170 89
all 18171
spec 13822 203 1654
spec 303 1 1654
mp 303 18173 18174
= 123 137
imp 18176 89
all 18177
imp 18178 89
imp 702 196
imp 13669 18180
spec 17283 17 17284
spec 18181 122 18182
+ 203 5
= 18184 17
spec 488 5 1654
+ 6 17
= 18187 1
+ 51 13
+ 178 5
= 1 18190
= 18190 1
+ 2204 5
= 18193 1
+ 51 18
= 18195 299
refl 2216
law 18197
subst 18196 8 13 6593 18198
+ 2204 1
+ 51 25
= 18200 18201
spec 2218 5 2219
spec 18202 1 18203
subst 18194 2216 18189 18199 18204
= 18190 13
= 178 1
spec 6591 51 6592
= 1 2249
= 2249 1
s 11423
= 2289 203
refl 18211
law 18213
subst 18212 11423 5 11425 18214
addS 5 0
law 18216
subst 18210 18211 6 18215 18217
refl 1434
law 18219
subst 18209 1434 6 18218 18220
subst 18207 1434 2214 18208 18221
refl 7
law 18223
subst 18206 6 2214 18222 18224
subst 18192 2215 18189 18205 18225
subst 18191 7 18189 18226 18224
+ 299 5
spec 2217 5 10239
= 18187 42
= 6 1
spec 15 1 1654
spec 14 51 18232
= 1 1434
= 1434 1
+ 1 0
s 18236
= 18211 203
add0 1
law 18239
refl 18237
law 18241
subst 18238 18236 1 18240 18242
addS 1 0
law 18244
subst 18235 18237 203 18243 18245
refl 4375
law 18247
subst 18234 4375 203 18246 18248
subst 18231 4375 299 18233 18249
refl 18184
law 18251
subst 18230 203 299 18250 18252
subst 18188 18228 18189 18229 18253
subst 18188 18189 7 18227 18254
subst 18188 7 17 1654 18255
mp 18185 18186 18256
intro 18257
mp 490 18183 18258
mp 18179 18259 1654
mp 15134 18175 18260
* 13976 5
s 17552
= 18262 18263
imp 18264 89
all 18265
imp 18266 89
imp 18267 89
all 18268
imp 18269 89
* 12403 1
* 12402 12402
* 12402 18272
s 18273
= 18271 18274
imp 18275 89
all 18276
= 299 12402
imp 18278 89
all 18279
imp 18280 89
spec 414 447 1654
= 299 635
imp 18283 89
all 18284
imp 18285 89
imp 312 18286
imp 15310 18287
spec 319 178 1654
spec 18288 262 18289
mp 15306 18290 15341
mp 13869 18291 1654
mp 18281 18282 18292
* 630 757
s 18294
* 18295 5
s 17537
= 18296 18297
imp 18298 89
all 18299
imp 18300 89
imp 18301 89
all 18302
imp 18303 89
* 628 17
* 628 13975
* 18305 18306
+ 18307 5
* 13976 18308
= 18309 18263
imp 18310 89
all 18311
imp 18312 89
* 366 12402
* 1956 18314
+ 18315 1
spec 18302 18316 1654
* 12403 18316
* 13029 18315
s 18319
= 18318 18320
spec 18311 18315 1654
= 18309 1
* 12403 18315
+ 18324 18271
* 13976 18307
+ 18326 18262
= 18327 1
+ 18324 18274
* 13975 13975
* 13975 18330
s 18331
+ 18326 18332
= 18333 1
* 580 18315
s 18335
+ 18324 18336
* 12967 18307
s 18338
+ 18326 18339
= 18340 1
+ 12403 580
* 18342 18315
s 18343
+ 13976 12967
* 18345 18307
s 18346
* 1 18307
s 18348
= 18347 18349
= 1 13058
= 13058 1
+ 366 178
* 18353 579
s 18354
+ 628 366
* 18356 586
s 18357
= 18358 1
+ 12402 580
s 18360
= 1 18345
+ 13976 1
+ 13975 1
s 18364
= 18363 18365
spec 11 12402 1654
spec 18366 580 18367
refl 18342
law 18369
subst 18362 18342 18361 18368 18370
= 18358 203
* 18356 1
+ 638 371
= 18373 18374
+ 630 5
* 18376 1
+ 14572 59
= 18377 18378
all 18379
spec 80 366 1654
spec 18380 178 18381
spec 18375 579 18382
refl 18355
law 18384
subst 18372 18354 18360 18383 18385
subst 18359 18361 18342 18371 18386
s 5075
= 13058 18388
+ 366 17
s 18390
= 1 18356
addS 366 17
law 18393
refl 18353
law 18395
subst 18392 18353 18391 18394 18396
= 630 203
+ 628 122
= 1 18399
refl 18390
law 18401
subst 18400 18390 137 1654 18402
refl 628
law 18404
subst 18398 137 18390 18403 18405
subst 15920 18391 18353 18397 18406
refl 13029
law 18408
subst 18389 628 18353 18407 18409
subst 18352 18355 18342 18387 18410
subst 18351 13029 18342 18411 18409
refl 18344
law 18413
subst 18350 18342 13029 18412 18414
+ 18324 18335
s 18416
+ 18326 18338
s 18418
= 18419 203
= 1 18346
* 18345 1
* 13976 1
* 12967 1
+ 18423 18424
= 18422 18425
+ 18295 5
* 18427 1
* 18295 1
+ 18429 59
= 18428 18430
all 18431
spec 80 12403 1654
spec 18432 580 18433
spec 18426 18315 18434
refl 18343
law 18436
subst 18421 18343 18416 18435 18437
refl 18417
law 18439
subst 18420 18416 18343 18438 18440
addS 18324 18335
law 18442
subst 18341 18417 18344 18441 18443
subst 18341 18344 18320 18415 18444
+ 18326 203
= 18333 18446
= 1 18338
= 18338 1
* 178 1956
* 579 18314
* 18450 18451
* 586 18306
* 1 18453
= 18454 18331
* 366 18305
= 1 18456
= 18456 1
* 178 5
* 366 18459
* 366 17
* 628 18461
= 18462 638
refl 18460
law 18464
subst 18463 18459 579 1654 18465
+ 17975 5810
+ 5954 18467
+ 5 18468
= 1 18462
= 18462 1
+ 5 5954
* 2246 18472
* 8891 16342
= 18474 1
+ 18472 18467
+ 16342 1
+ 17 17696
= 18477 18478
spec 2531 5954 2532
spec 18479 18467 18480
* 51 18472
* 122 18472
+ 18482 18483
* 51 16342
* 137 16342
+ 18485 18486
= 18487 1
+ 18472 18483
+ 16342 18486
= 18490 18477
= 18486 1
+ 5810 17975
+ 1 1568
= 17668 18494
spec 15 5810 1654
spec 18495 17975 18496
* 122 5954
+ 158 18498
* 137 1570
+ 156 18500
= 18501 1
+ 5810 18498
+ 1568 18500
= 18504 17668
= 18500 1
* 5 416
* 17 2839
= 18508 70
refl 18507
law 18510
subst 18509 416 1570 6101 18511
* 5810 17
* 1568 1
* 17 970
= 18514 18515
spec 5959 122 5960
spec 18516 17 18517
* 158 17
* 156 122
= 18520 1136
refl 18519
law 18522
subst 18521 158 5810 17047 18523
= 1 18520
* 156 1
* 137 70
= 18526 18527
spec 8816 5 8817
spec 18528 17 18529
subst 18525 18519 18498 18530 18523
subst 18506 18519 18513 18524 18531
subst 18506 18513 18507 18518 18532
subst 18506 18507 17975 18512 18533
refl 18503
law 18535
subst 18505 18498 17975 18534 18536
+ 1 18500
= 18501 18538
refl 18499
law 18540
subst 18539 158 5810 17047 18541
subst 18502 18503 18493 18537 18542
* 137 25
+ 156 970
= 18544 18545
* 262 8
+ 904 907
= 18547 18548
all 18549
spec 74 122 1654
spec 18550 5 18551
spec 18546 5954 18552
subst 18492 18499 18493 18543 18553
subst 18492 18493 18467 18497 18554
refl 18489
law 18556
subst 18491 18483 18467 18555 18557
+ 1 18486
= 18487 18559
= 18485 1
* 51 5954
+ 228 18562
+ 9464 17092
= 18564 1
+ 5 18562
+ 17 17092
= 18567 25
spec 56 5954 1654
refl 18566
law 18570
subst 18568 18562 5954 18569 18571
+ 1 17092
= 18564 18573
refl 18563
law 18575
subst 18574 228 5 17106 18576
subst 18565 18566 18472 18572 18577
spec 17113 5954 17114
subst 18561 18563 18472 18578 18579
refl 18484
law 18581
subst 18560 18482 18472 18580 18582
subst 18488 18489 18476 18558 18583
spec 17202 18472 17203
subst 18475 18484 18476 18584 18585
subst 18475 18476 18469 18481 18586
* 2246 18459
* 8891 18461
= 18589 17200
= 18461 1
* 2204 5
* 2246 17
= 18593 1
+ 228 69
+ 9464 416
= 18596 1
+ 5 69
+ 17 416
= 18599 25
refl 18598
law 18601
subst 18600 69 5954 5966 18602
= 18596 18000
refl 18595
law 18605
subst 18604 228 5 17106 18606
subst 18597 18598 18472 18603 18607
= 17182 17185
spec 4100 17 4101
spec 18609 5 18610
subst 18594 18595 18472 18608 18611
= 18461 1655
refl 18459
law 18614
subst 18613 178 2204 2304 18615
subst 18591 18592 18472 18612 18616
refl 18588
law 18618
subst 18590 18459 18472 18617 18619
* 1 18461
= 18462 18621
subst 18622 366 2246 16694 18465
subst 18471 18588 18473 18620 18623
subst 18471 18473 18469 18587 18624
subst 18470 18460 18469 18625 18465
+ 5 5810
* 2204 18627
+ 17 1568
* 2246 18629
= 18630 1
+ 5954 17975
+ 18627 18632
+ 1570 18068
+ 18629 18634
= 18635 1
+ 5810 18632
+ 5 18637
+ 1568 18634
+ 17 18639
= 18640 25
= 18639 1
+ 5954 18493
+ 1568 18068
+ 1570 18644
= 18645 17696
refl 18643
law 18647
subst 18646 18493 18467 18497 18648
+ 1568 17696
+ 1570 17668
= 18650 18651
+ 864 8
+ 5 6006
= 18653 18654
all 18655
spec 34 5810 1654
spec 18656 5954 18657
spec 18652 17975 18658
subst 18642 18643 18468 18649 18659
refl 18638
law 18661
subst 18641 18637 18468 18660 18662
+ 18629 1
+ 17 17668
= 18664 18665
spec 2531 5810 2532
spec 18666 18632 18667
subst 18636 18638 18469 18663 18668
* 51 18627
* 17 18627
+ 18670 18671
* 51 18629
* 122 18629
+ 18673 18674
= 18675 1
+ 18627 18671
+ 18629 18674
= 18678 18664
= 18674 1
+ 69 18104
* 122 1568
+ 416 18682
= 18683 1
+ 5954 18104
+ 1570 18682
= 18686 17696
= 18682 1
* 5954 122
spec 5958 122 5961
* 416 137
= 18691 1671
refl 18114
law 18693
subst 18692 69 5954 5966 18694
= 1 18691
spec 5973 122 5974
subst 18696 18114 18104 18697 18694
subst 18688 18114 18689 18695 18698
subst 18688 18689 17975 18690 18699
refl 18685
law 18701
subst 18687 18104 17975 18700 18702
+ 1 18682
= 18683 18704
refl 18681
law 18706
subst 18705 69 5954 5966 18707
subst 18684 18685 18632 18703 18708
* 122 25
+ 416 321
= 18710 18711
spec 5911 5 5912
spec 18712 5810 18713
subst 18680 18681 18632 18709 18714
refl 18677
law 18716
subst 18679 18671 18632 18715 18717
+ 1 18674
= 18675 18719
= 18673 1
+ 228 17786
* 51 1568
+ 9464 18723
= 18724 1
+ 5 17786
+ 17 18723
= 18727 25
spec 56 5810 1654
refl 18726
law 18730
subst 18728 17786 5810 18729 18731
+ 1 18723
= 18724 18733
refl 18722
law 18735
subst 18734 228 5 17106 18736
subst 18725 18726 18627 18732 18737
spec 17113 5810 17114
subst 18721 18722 18627 18738 18739
refl 18672
law 18741
subst 18720 18670 18627 18740 18742
subst 18676 18677 18633 18718 18743
spec 18609 18627 18610
subst 18631 18672 18633 18744 18745
subst 18631 18633 18469 18669 18746
* 2204 1956
* 2246 18305
= 18749 17182
= 18305 1
* 2246 5
* 8891 17
= 18753 1
+ 228 158
+ 9464 156
= 18756 1
+ 5 158
+ 17 156
= 18759 25
refl 18758
law 18761
subst 18760 158 5810 17047 18762
+ 1 156
= 18756 18764
refl 18755
law 18766
subst 18765 228 5 17106 18767
subst 18757 18758 18627 18763 18768
spec 17202 5 17203
subst 18754 18755 18627 18769 18770
= 18305 1655
refl 1956
law 18773
subst 18772 366 2246 16694 18774
subst 18751 18752 18627 18771 18775
refl 18748
law 18777
subst 18750 1956 18627 18776 18778
* 1 18305
= 18456 18780
refl 18450
law 18782
subst 18781 178 2204 2304 18783
subst 18458 18748 18628 18779 18784
subst 18458 18628 18469 18747 18785
subst 18458 18469 18460 18626 18786
subst 18458 18460 12402 18466 18787
subst 18457 18450 12402 18788 18783
* 13975 1
= 18790 18331
= 1 18453
= 18453 1
* 579 366
* 18794 12402
* 586 628
* 18796 13975
* 1 13975
= 18797 18798
= 1633 5075
spec 66 579 1654
spec 18800 366 18801
refl 18795
law 18803
subst 18799 18794 12402 18802 18804
= 1 18797
* 18796 1
* 586 638
= 18807 18808
* 5089 1
* 757 59
= 18810 18811
all 18812
spec 86 579 1654
spec 18813 366 18814
spec 18809 12402 18815
subst 18806 18795 18451 18816 18804
subst 18793 18795 18272 18805 18817
refl 18451
law 18819
subst 18792 18451 18272 18818 18820
refl 18273
law 18822
subst 18791 18272 18451 18821 18823
subst 18455 12402 18450 18789 18824
* 18305 1
* 12967 18826
* 18456 1633
= 18827 18828
* 13013 59
* 635 1694
= 18830 18831
all 18832
* 9378 59
* 1109 70
= 18834 18835
all 18836
all 18837
spec 422 178 1654
spec 18838 579 18839
spec 18833 1956 18840
spec 18829 18314 18841
subst 18449 18452 18273 18825 18842
refl 18335
law 18844
subst 18448 18335 18273 18843 18845
refl 18329
law 18847
subst 18447 18273 18335 18846 18848
subst 18334 18337 18320 18445 18849
+ 18326 1
= 18327 18851
refl 18325
law 18853
subst 18852 18271 18274 1654 18854
subst 18328 18329 18320 18850 18855
+ 18307 1
* 13976 18857
+ 18326 18423
= 18858 18859
* 18295 8
+ 18296 18429
= 18861 18862
all 18863
spec 74 12403 1654
spec 18864 18315 18865
spec 18860 1 18866
subst 18323 18325 18320 18856 18867
mp 18321 18322 18868
intro 18869
mp 18313 18317 18870
intro 18871
mp 18304 1654 18872
intro 18873
gen 18874
mp 18277 18293 18875
intro 18876
dne 18877
mp 18270 1654 18878
intro 18879
gen 18880
mp 18172 18261 18881
intro 18882
dne 18883
mp 18169 1654 18884
intro 18885
gen 18886
mp 445 1654 18887
intro 18888
dne 18889
intro 18890
intro 18891
intro 18892
intro 18893
gen 18894
gen 18895
gen 18896
gen 18897
mp 468 18159 18898
intro 18899
* 2839 69
= 18901 1
* 122 83
* 122 69
* 137 18904
= 18905 1
* 122 11019
* 156 158
= 1 18908
spec 18528 70 18529
refl 418
law 18911
subst 18909 418 18907 18910 18912
= 18905 970
= 18904 1
* 17 158
= 1 18916
= 18916 1
= 18916 70
refl 11019
law 18920
subst 18919 70 1655 5854 18921
subst 18918 18102 11045 18123 18922
subst 18917 11019 11045 18923 18921
* 17 64
= 18498 1
= 18507 59
refl 11104
law 18928
subst 18927 69 5954 5966 18929
* 1655 5
spec 5878 5 5879
* 70 5
= 18519 1655
refl 18933
law 18935
subst 18934 70 1655 5854 18936
= 1 18519
spec 5890 5 5896
subst 18938 18933 18925 18939 18936
subst 18926 18933 18931 18937 18940
subst 18926 18931 11104 18932 18941
subst 18926 11104 11045 18930 18942
= 18904 321
refl 83
law 18945
subst 18944 59 64 11028 18946
subst 18915 18925 11045 18943 18947
subst 18915 11045 11019 18924 18948
refl 18903
law 18950
subst 18914 83 11019 18949 18951
subst 18906 18907 418 18913 18952
spec 17027 59 17028
subst 18902 18903 418 18953 18954
gen 18955
gen 18956
gen 18957
gen 18958
mp 423 18900 18959
intro 18960
spec 405 1 1654
mp 312 18962 1654
* 178 1
s 10689
= 18964 18965
imp 18966 89
all 18967
imp 18968 89
s 59
* 6 18970
= 18971 409
spec 18967 18970 1654
s 64
* 203 18974
s 10187
= 18975 18976
subst 4924 5 203 1654 4944
* 6 5
s 18979
* 12647 18980
= 18981 1
+ 51 10215
* 203 203
* 203 18984
s 18985
* 6 6
* 6 18987
s 18988
= 1 18989
= 18989 1
+ 10215 51
+ 10223 51
= 18993 1
+ 10193 51
+ 51 18995
+ 10222 51
+ 51 18997
= 18998 299
= 18997 1
+ 51 10192
+ 1 19001
spec 10232 10192 10234
+ 10192 51
+ 1 19004
+ 10221 51
+ 5 19006
= 19007 8
= 19006 1
+ 51 10191
+ 1 19010
spec 10232 10191 10234
+ 10191 51
+ 1 19013
+ 10220 51
+ 5 19015
= 19016 8
= 19015 1
+ 51 10190
+ 1 19019
spec 10232 10190 10234
+ 10190 51
+ 1 19022
+ 10219 51
+ 5 19024
= 19025 8
= 19024 1
+ 51 10189
+ 1747 19028
spec 10622 10189 10623
+ 10189 51
+ 1747 19031
+ 10218 51
+ 407 19033
= 19034 10275
= 19033 1
+ 51 10188
+ 1747 19037
spec 10622 10188 10623
+ 10188 51
+ 1747 19040
+ 10217 51
+ 407 19042
= 19043 10275
= 19042 1
+ 51 10187
+ 1747 19046
spec 10622 10187 10623
+ 10187 51
+ 1747 19049
+ 408 51
+ 407 19051
= 19052 10275
spec 10680 51 10681
refl 19050
law 19055
subst 19053 19049 19046 19054 19056
spec 10741 51 10747
subst 19045 19050 19047 19057 19058
subst 19045 19047 19037 19048 19059
refl 19041
law 19061
subst 19044 19040 19037 19060 19062
+ 10218 1
+ 407 10740
= 19064 19065
spec 10745 10188 10746
spec 19066 51 19067
subst 19036 19041 19038 19063 19068
subst 19036 19038 19028 19039 19069
refl 19032
law 19071
subst 19035 19031 19028 19070 19072
+ 10219 1
+ 407 19064
= 19074 19075
spec 10745 10189 10746
spec 19076 51 19077
subst 19027 19032 19029 19073 19078
subst 19027 19029 19019 19030 19079
refl 19023
law 19081
subst 19026 19022 19019 19080 19082
+ 10220 1
+ 5 19074
= 19084 19085
spec 22 10190 10291
spec 19086 51 19087
subst 19018 19023 19020 19083 19088
subst 19018 19020 19010 19021 19089
refl 19014
law 19091
subst 19017 19013 19010 19090 19092
+ 10221 1
+ 5 19084
= 19094 19095
spec 22 10191 10291
spec 19096 51 19097
subst 19009 19014 19011 19093 19098
subst 19009 19011 19001 19012 19099
refl 19005
law 19101
subst 19008 19004 19001 19100 19102
+ 10222 1
+ 5 19094
= 19104 19105
spec 22 10192 10291
spec 19106 51 19107
subst 19000 19005 19002 19103 19108
subst 19000 19002 10215 19003 19109
refl 18996
law 19111
subst 18999 18995 10215 19110 19112
+ 10223 1
+ 51 19104
= 19114 19115
spec 2218 10193 2219
spec 19116 51 19117
subst 18994 18996 18983 19113 19118
s 10215
= 1 18993
+ 10215 0
s 19122
+ 10223 0
s 19124
= 19125 203
add0 10215
law 19127
refl 19123
law 19129
subst 19126 19122 10215 19128 19130
addS 10215 0
law 19132
subst 18994 19123 19120 19131 19133
refl 18992
law 19135
subst 19121 18992 19120 19134 19136
= 18989 203
= 18988 1
* 299 10206
* 2214 10211
= 19141 1
+ 10206 10264
+ 10211 10266
= 19144 1
+ 10205 10264
+ 51 19146
+ 10210 10266
+ 51 19148
= 19149 299
= 19148 1
+ 1 10265
+ 5 10267
= 19153 8
refl 19152
law 19155
subst 19154 10265 10192 10294 19156
spec 10505 10264 10506
subst 19151 19152 10193 19157 19158
refl 19147
law 19160
subst 19150 19146 10193 19159 19161
spec 10515 10264 10516
subst 19145 19147 10215 19162 19163
* 1 10206
+ 10825 19165
* 5 10211
+ 10827 19167
= 19168 1
+ 10206 19165
+ 10211 19167
= 19171 10513
= 19167 1
* 1 10205
+ 52 19174
* 5 10210
+ 2544 19176
= 19177 1
+ 1 19174
+ 5 19176
= 19180 8
= 19176 1
* 1 10204
+ 1747 19183
* 5 10209
+ 407 19185
= 19186 10275
* 5 8
+ 407 59
= 19188 19189
spec 73 1 10372
spec 19190 1747 19191
refl 19184
law 19193
subst 19187 19183 10188 19192 19194
spec 19190 10204 19191
subst 19182 19184 10189 19195 19196
refl 19179
law 19198
subst 19181 19174 10189 19197 19199
+ 1 19176
= 19177 19201
refl 19175
law 19203
subst 19202 52 1 10365 19204
subst 19178 19179 10264 19200 19205
spec 10371 10205 10373
subst 19173 19175 10264 19206 19207
refl 19170
law 19209
subst 19172 19165 10264 19208 19210
+ 1 19167
= 19168 19212
refl 19166
law 19214
subst 19213 10825 10206 10894 19215
subst 19169 19170 19143 19211 19216
spec 4099 10206 10538
subst 19142 19166 19143 19217 19218
subst 19142 19143 10215 19164 19219
* 299 18984
* 2214 18987
= 19222 4097
= 18987 1
* 299 203
* 2214 6
= 19226 4097
refl 19225
law 19228
subst 19227 203 299 18250 19229
* 1 6
= 18987 19231
refl 18984
law 19233
subst 19232 203 299 18250 19234
subst 19224 19225 10197 19230 19235
subst 19224 10197 10206 10541 19236
refl 19221
law 19238
subst 19223 18984 10206 19237 19239
* 1 18987
= 18988 19241
refl 18985
law 19243
subst 19242 203 299 18250 19244
subst 19139 19221 19140 19240 19245
subst 19139 19140 10215 19220 19246
refl 18986
law 19248
subst 19138 18985 10215 19247 19249
subst 18991 19120 18992 19137 19250
subst 18991 18992 18983 19119 19251
subst 18990 18986 18983 19252 19249
* 2212 10475
+ 51 2214
+ 51 10209
* 19255 19256
= 19257 1
+ 51 10568
+ 10475 19259
+ 51 10574
+ 19256 19261
= 19262 1
+ 10204 19259
+ 51 19264
+ 10209 19261
+ 51 19266
= 19267 299
= 19266 1
+ 1747 19259
+ 1 19270
+ 407 19261
+ 5 19272
= 19273 8
= 19272 1
+ 51 10599
+ 51 10601
= 19277 299
refl 19276
law 19279
subst 19278 10599 10192 10606 19280
spec 10622 10568 10623
subst 19275 19276 19001 19281 19282
refl 19271
law 19284
subst 19274 19270 19001 19283 19285
spec 10290 19259 10292
subst 19269 19271 19002 19286 19287
subst 19269 19002 10215 19003 19288
refl 19265
law 19290
subst 19268 19264 10215 19289 19291
+ 19256 1
+ 51 10289
= 19293 19294
spec 2218 10204 2219
spec 19295 19259 19296
subst 19263 19265 18983 19292 19297
* 51 10475
* 299 10475
+ 19299 19300
* 51 19256
* 2214 19256
+ 19302 19303
= 19304 1
+ 10475 19300
+ 19256 19303
= 19307 19293
= 19303 1
+ 1 10188
+ 10475 19310
+ 5 10217
+ 19256 19312
= 19313 1
+ 10204 19310
+ 51 19315
+ 10209 19312
+ 51 19317
= 19318 299
= 19317 1
+ 1747 19310
+ 1 19321
+ 407 19312
+ 5 19323
= 19324 8
spec 10277 10188 10284
refl 19322
law 19327
subst 19325 19321 10264 19326 19328
spec 10290 19310 10292
subst 19320 19322 10568 19329 19330
refl 19316
law 19332
subst 19319 19315 10568 19331 19333
spec 19295 19310 19296
subst 19314 19316 19259 19334 19335
* 1 10475
+ 19299 19337
* 5 19256
+ 19302 19339
= 19340 1
+ 10475 19337
+ 19256 19339
= 19343 19293
= 19339 1
+ 52 19183
+ 2544 19185
= 19347 1
+ 1 19183
+ 5 19185
= 19350 8
refl 19349
law 19352
subst 19351 19183 10188 19192 19353
+ 1 19185
= 19347 19355
refl 19346
law 19357
subst 19356 52 1 10365 19358
subst 19348 19349 19310 19354 19359
spec 10371 10204 10373
subst 19345 19346 19310 19360 19361
refl 19342
law 19363
subst 19344 19337 19310 19362 19364
+ 1 19339
= 19340 19366
= 19302 1
+ 10410 10843
+ 10410 10845
= 19370 1
+ 51 10843
+ 51 10845
= 19373 299
refl 19372
law 19375
subst 19374 10843 10204 10872 19376
= 19370 10876
refl 19369
law 19379
subst 19378 10410 51 10422 19380
subst 19371 19372 10475 19377 19381
spec 10427 10204 10433
subst 19368 19369 10475 19382 19383
refl 19338
law 19385
subst 19367 19299 10475 19384 19386
subst 19341 19342 19311 19365 19387
spec 4099 10475 10538
subst 19309 19338 19311 19388 19389
subst 19309 19311 19259 19336 19390
refl 19306
law 19392
subst 19308 19300 19259 19391 19393
+ 1 19303
= 19304 19395
refl 19301
law 19397
subst 19396 19299 10475 19384 19398
subst 19305 19306 19260 19394 19399
* 19255 1
+ 55 4097
= 19401 19402
spec 4100 299 4101
spec 19403 10475 19404
subst 19258 19301 19260 19400 19405
subst 19258 19260 18983 19298 19406
* 203 1
s 19408
* 2212 19409
* 19255 18980
= 19411 19401
= 18980 1
s 10204
= 1 10480
+ 10204 0
s 19416
+ 10209 0
s 19418
= 19419 203
add0 10204
law 19421
refl 19417
law 19423
subst 19420 19416 10204 19422 19424
addS 10204 0
law 19426
subst 10483 19417 19414 19425 19427
refl 10478
law 19429
subst 19415 10478 19414 19428 19430
= 18980 203
= 18979 1
* 299 1
* 2214 5
= 19435 1
+ 55 1747
+ 228 407
= 19438 10363
refl 19437
law 19440
subst 19439 55 1 7533 19441
spec 4099 1 10538
subst 19436 19437 10204 19442 19443
= 18979 64
refl 19408
law 19446
subst 19445 203 299 18250 19447
subst 19433 19434 10204 19444 19448
refl 19409
law 19450
subst 19432 19408 10204 19449 19451
subst 19413 19414 10478 19431 19452
subst 19413 10478 10475 10499 19453
refl 19410
law 19455
subst 19412 19409 10475 19454 19456
* 1 18980
= 18981 19458
s 203
= 12647 1
+ 299 51
+ 2214 51
= 19463 1
+ 51 4375
+ 51 1434
= 19466 299
refl 19465
law 19468
subst 19467 4375 299 18233 19469
spec 2217 51 10239
subst 19464 19465 2212 19470 19471
s 299
= 1 19463
+ 299 0
s 19475
+ 2214 0
s 19477
= 19478 203
add0 299
law 19480
refl 19476
law 19482
subst 19479 19475 299 19481 19483
addS 299 0
law 19485
subst 19464 19476 19473 19484 19486
refl 19462
law 19488
subst 19474 19462 19473 19487 19489
= 12647 203
refl 19460
law 19492
subst 19491 203 299 18250 19493
subst 19461 19473 19462 19490 19494
subst 19461 19462 2212 19472 19495
* 19460 19409
refl 19497
law 19498
subst 19459 19460 2212 19496 19499
subst 18982 19410 19254 19457 19500
subst 18982 19254 18983 19407 19501
subst 18982 18983 18986 19253 19502
subst 18977 203 5 18978 19503
mp 18972 18973 19504
intro 19505
mp 18969 1654 19506
intro 19507
gen 19508
mp 206 18963 19509
intro 19510
dne 19511
intro 19512
gen 19513
mp 415 18961 19514
intro 19515
spec 208 1 1654
imp 312 8473
spec 199 0 1654
spec 19518 1 19519
mp 312 19520 1654
mp 8472 19521 8405
intro 19522
mp 202 19517 19523
intro 19524
gen 19525
mp 406 19516 19526
intro 19527
imp 393 89
all 19529
= 14366 17
imp 19531 89
all 19532
imp 19533 89
imp 19534 89
imp 683 19535
imp 19536 89
imp 19537 89
all 19538
imp 19539 89
* 203 5
spec 383 19541 1654
spec 19540 17 19542
imp 691 89
all 19544
imp 19545 89
spec 19544 1 1654
imp 14373 691
* 448 1
+ 19549 5
= 19550 579
imp 19551 89
all 19552
imp 19553 89
imp 19554 89
imp 12121 19555
imp 19556 89
imp 19557 12130
all 19558
= 386 586
imp 19560 89
all 19561
imp 19562 89
imp 19563 89
imp 252 19564
imp 19565 89
= 586 254
imp 19567 89
all 19568
imp 19569 89
imp 19570 89
imp 252 19571
imp 19572 89
imp 19566 19573
all 19574
all 19575
spec 397 122 1654
spec 19576 17 19577
spec 19559 5 19578
spec 19548 1 19579
mp 393 19580 1654
mp 261 19547 19581
intro 19582
mp 19546 1654 19583
intro 19584
gen 19585
mp 19530 19543 19586
intro 19587
dne 19588
gen 19589
gen 19590
gen 19591
mp 404 19528 19592
intro 19593
mp 392 1654 14512
intro 19595
dne 19596
mp 252 1654 19597
mp 390 1654 1654
intro 19599
intro 19600
mp 392 1654 19601
intro 19602
dne 19603
spec 531 1 1654
= 1 14525
subst 19606 386 137 1654 14536
subst 1874 386 254 14537 19607
mp 255 19605 19608
intro 19609
mp 533 1654 19610
intro 19611
gen 19612
mp 389 19604 19613
intro 19614
dne 19615
mp 258 19598 19616
intro 19617
intro 19618
gen 19619
gen 19620
gen 19621
gen 19622
mp 398 19594 19623
intro 19624
= 372 178
imp 19626 89
all 19627
imp 19628 89
imp 19629 89
imp 370 19630
imp 19631 89
imp 19632 89
all 19633
imp 19634 89
imp 382 19635
all 19636
= 7 178
imp 19638 89
all 19639
imp 19640 89
+ 18964 5
= 19642 0
imp 19643 89
all 19644
imp 19645 89
imp 19646 89
imp 19641 19647
imp 19648 89
imp 19649 89
all 19650
imp 19651 89
ind 382
+ 58 0
= 19654 0
imp 19655 89
all 19656
imp 19657 89
imp 19658 89
imp 303 19659
imp 19660 89
spec 19650 0 1654
mp 303 1654 18174
* 203 0
+ 19664 0
= 19665 0
spec 19656 0 1654
* 6 0
+ 19668 0
= 19669 1
mul0 203
law 19671
add0 19664
law 19673
subst 19670 19664 0 19672 19674
mp 19666 19667 19675
intro 19676
mp 19658 19663 19677
intro 19678
mp 19661 19662 19679
intro 19680
mp 19652 19653 19681
+ 638 5
= 19683 366
imp 19684 89
all 19685
imp 19686 89
imp 19687 89
imp 17305 19688
imp 19689 89
imp 19690 89
all 19691
imp 19692 89
mp 376 1654 1654
intro 19694
intro 19695
mp 378 1654 19696
intro 19697
dne 19698
+ 14572 5
= 19700 628
imp 19701 89
all 19702
imp 19703 89
imp 19704 89
imp 17396 19705
imp 19706 89
imp 19707 89
all 19708
imp 19709 89
= 6 366
imp 19711 89
= 12342 628
imp 19713 89
all 19714
imp 19715 89
+ 638 178
= 19717 366
imp 19718 89
all 19719
imp 19720 89
imp 19721 89
imp 19716 19722
imp 19723 89
spec 19708 6 1654
imp 18207 89
= 12347 5
imp 19727 89
all 19728
imp 19729 89
imp 19726 19730
imp 9574 19731
spec 220 6 1654
spec 19732 366 19733
mp 13690 19734 1654
mp 19712 19735 1654
mp 19716 1654 19736
+ 371 6
= 19738 178
spec 19719 1 1654
+ 635 178
= 19741 1
s 372
s 14558
= 19744 203
refl 19743
law 19746
subst 19745 372 17 1654 19747
addS 371 5
law 19749
subst 19742 19743 178 19748 19750
mp 19739 19740 19751
intro 19752
mp 19721 19737 19753
intro 19754
mp 19724 19725 19755
intro 19756
mp 19710 1654 19757
intro 19758
+ 638 0
= 19760 366
imp 19761 89
all 19762
imp 19763 89
imp 19764 89
imp 15310 19765
imp 19766 89
spec 19708 0 1654
spec 303 122 1654
mp 15310 1654 19769
* 366 203
+ 19771 0
= 19772 178
spec 19762 203 1654
+ 14995 0
= 19775 1
+ 371 366
= 14836 1
+ 64 1
+ 64 178
= 19779 19780
= 1 628
= 1 178
refl 6
law 19784
subst 19783 6 366 1654 19785
refl 366
law 19787
subst 19782 366 6 19786 19788
+ 58 6
refl 19790
law 19791
subst 19781 6 366 19789 19792
subst 19778 19738 178 19751 19793
mulS 366 1
law 19795
add0 19771
law 19797
subst 19776 19771 19777 19796 19798
subst 19776 19777 178 19794 19799
mp 19773 19774 19800
intro 19801
mp 19764 19770 19802
intro 19803
mp 19767 19768 19804
intro 19805
mp 19710 1654 19806
intro 19807
mp 19712 19759 19808
intro 19809
dne 19810
mp 19710 1654 19811
intro 19812
gen 19813
mp 375 19699 19814
intro 19815
dne 19816
intro 19817
mp 378 1654 14726
intro 19819
dne 19820
mp 370 19818 19821
mp 19693 1654 19822
intro 19823
gen 19824
mp 381 1654 19825
intro 19826
dne 19827
intro 19828
gen 19829
mp 19637 19682 19830
gen 19831
mp 384 19625 19832
intro 19833
= 8 366
imp 19835 89
all 19836
imp 19837 89
imp 19838 351
imp 312 19839
all 19840
imp 19841 355
imp 19842 89
imp 19843 89
imp 312 19844
imp 19845 89
imp 19846 89
all 19847
imp 19848 89
imp 363 19849
all 19850
imp 1283 351
imp 312 19852
all 19853
imp 19854 210
imp 19855 89
imp 19856 89
imp 312 19857
imp 19858 89
imp 19859 89
all 19860
imp 19861 89
ind 363
= 59 178
imp 19864 89
all 19865
imp 19866 89
imp 1283 19867
imp 312 19868
all 19869
imp 112 89
imp 19870 19871
imp 19872 89
imp 19873 89
imp 303 19874
imp 19875 89
spec 19860 203 1654
= 299 0
imp 19878 89
all 19879
imp 19880 89
spec 191 0 1654
imp 118 312
imp 308 19883
all 19884
spec 135 51 1654
spec 19885 1 19886
spec 19884 0 19887
mp 312 19888 1654
mp 1283 19889 1654
mp 19881 19882 19890
intro 19891
dne 19892
intro 19893
intro 19894
gen 19895
mp 19870 1654 19896
mp 112 19897 14348
intro 19898
mp 19873 19663 19899
intro 19900
mp 19876 19877 19901
intro 19902
mp 19862 19863 19903
= 8 628
imp 19905 89
all 19906
imp 19907 89
imp 19908 351
imp 312 19909
all 19910
imp 702 89
imp 19911 19912
imp 19913 89
imp 19914 89
imp 312 19915
imp 19916 89
imp 19917 89
all 19918
imp 19919 89
* 5 178
= 299 19921
imp 19922 89
all 19923
imp 19924 89
* 17 366
= 59 19926
imp 19927 89
all 19928
imp 19929 89
imp 19838 19930
imp 312 19931
all 19932
= 123 19921
imp 19934 89
all 19935
imp 19936 89
imp 19937 89
imp 19933 19938
imp 19939 89
imp 19940 89
imp 19925 19941
imp 19942 89
spec 19918 19231 1654
= 299 178
imp 19945 89
all 19946
imp 19947 89
spec 318 6 9347
mp 312 19949 1654
spec 303 5 1654
mp 19948 19950 19951
mp 19925 1654 19952
imp 19783 89
= 70 122
imp 19955 89
all 19956
imp 19957 89
= 70 158
imp 19959 89
all 19960
imp 19961 89
imp 19958 19962
spec 332 1 1654
spec 331 5 19964
spec 19963 178 19965
imp 431 483
imp 312 19967
spec 19968 1 1654
mp 312 19969 1654
spec 334 17 17518
spec 219 178 15092
mp 19838 19972 1654
mp 19954 19973 1654
mp 370 19971 19974
mp 347 19970 19975
mp 351 19966 19976
mp 19930 1654 19977
intro 19978
= 64 19921
spec 19928 5 1654
= 1655 19926
subst 4896 1 178 1654 4913
* 1 366
= 371 19984
spec 66 178 1654
spec 19985 5 19986
subst 19982 178 1 19983 19987
mp 19980 19981 19988
intro 19989
mp 19930 1654 19990
intro 19991
mp 19954 19979 19992
intro 19993
dne 19994
intro 19995
intro 19996
gen 19997
mp 19933 1654 19998
= 8 19921
imp 20000 89
all 20001
imp 20002 89
spec 8461 1 8462
spec 15253 19231 20004
mp 131 20005 1654
spec 342 1 1654
spec 341 6 20007
mp 19948 20008 19951
mp 20003 20006 20009
mp 19937 19999 20010
intro 20011
mp 19940 19953 20012
intro 20013
mp 19943 19944 20014
intro 20015
intro 20016
mp 131 1654 1654
intro 20018
intro 20019
mp 356 1654 20020
intro 20021
dne 20022
mp 131 20017 20023
intro 20024
mp 354 1654 1654
intro 20026
intro 20027
mp 356 1654 20028
intro 20029
dne 20030
mp 354 20025 20031
intro 20032
mp 357 1654 1654
intro 20034
intro 20035
mp 359 1654 20036
intro 20037
dne 20038
mp 357 20033 20039
intro 20040
mp 359 1654 13647
intro 20042
dne 20043
mp 312 20041 20044
intro 20045
mp 360 20046 1654
mp 19920 1654 20047
intro 20048
gen 20049
mp 362 1654 20050
intro 20051
dne 20052
intro 20053
gen 20054
mp 19851 19904 20055
gen 20056
mp 365 19834 20057
intro 20058
+ 2546 1
= 20060 69
imp 20061 89
all 20062
imp 20063 89
= 25 2546
imp 20065 89
all 20066
imp 20067 89
= 123 16532
imp 20069 89
all 20070
imp 20071 89
+ 16532 1
= 20073 5
imp 20074 89
all 20075
imp 20076 89
imp 20077 131
imp 20072 20078
spec 15254 2544 15255
spec 20079 59 20080
= 5 2544
spec 15095 2544 15096
= 1 2546
refl 2544
law 20085
subst 20084 2544 5 2552 20086
mp 20082 20083 20087
mp 20068 20081 20088
= 20073 158
imp 20090 89
all 20091
imp 20092 89
imp 312 20093
imp 17327 20094
= 157 968
imp 20096 89
all 20097
imp 20098 89
imp 118 20099
imp 15302 20100
all 20101
= 5991 122
imp 20103 89
all 20104
imp 20105 89
= 8162 158
imp 20107 89
all 20108
imp 20109 89
imp 118 20110
imp 20106 20111
all 20112
all 20113
spec 167 5 1654
spec 20114 5 20115
spec 20102 51 20116
spec 20095 1 20117
mp 13682 20118 13684
mp 312 20119 1654
mp 20064 20089 20120
intro 20121
gen 20122
gen 20123
mp 343 20059 20124
intro 20125
+ 2249 1
= 20127 1434
imp 20128 89
all 20129
imp 20130 89
= 6321 18
imp 20132 89
all 20133
imp 20134 89
imp 20135 15251
all 20136
spec 176 5 1654
spec 20137 1 20138
spec 174 51 20139
= 179 1434
imp 20141 89
all 20142
imp 20143 89
= 20127 178
imp 20145 89
all 20146
imp 20147 89
+ 2251 1
= 20149 366
imp 20150 89
all 20151
imp 20152 89
= 20149 5
imp 20154 89
all 20155
imp 20156 89
imp 9574 20157
imp 20153 20158
+ 4423 1
= 20160 17
imp 20161 89
all 20162
imp 20163 89
= 20160 5
imp 20165 89
all 20166
imp 20167 89
imp 118 20168
imp 20164 20169
all 20170
spec 135 1434 1654
spec 20171 6 20172
spec 20159 4375 20173
= 1434 6
imp 18210 20157
spec 120 1434 1654
spec 20176 6 20177
subst 19783 6 2214 18222 19785
subst 18210 2214 6 20179 18208
mp 20175 20178 20180
mp 20148 20174 20181
= 7 1434
imp 20183 89
all 20184
imp 20185 89
= 732 178
imp 20187 89
all 20188
imp 20189 89
imp 196 9574
imp 20190 20191
spec 9587 203 9588
spec 20192 4375 20193
mp 183 20194 1654
= 203 4375
imp 18231 196
spec 120 203 1654
spec 20197 4375 20198
subst 18234 4375 299 18233 18248
subst 18231 299 4375 20200 18250
mp 20196 20199 20201
mp 20186 20195 20202
mp 20144 20182 20203
mp 20131 20140 20204
intro 20205
gen 20206
gen 20207
mp 336 20126 20208
intro 20209
= 970 416
imp 20211 89
all 20212
imp 20213 89
* 122 64
= 20215 69
spec 20212 64 1654
* 137 5954
= 20218 1
* 321 5
* 968 17
= 20221 1655
refl 20220
law 20223
subst 20222 321 17 1654 20224
= 1 20221
spec 5893 5 8818
subst 20226 20220 20215 20227 20224
subst 20219 20220 69 20225 20228
mp 20216 20217 20229
intro 20230
mp 20214 1654 20231
intro 20232
gen 20233
mp 324 1654 20234
intro 20235
dne 20236
intro 20237
gen 20238
gen 20239
gen 20240
mp 333 20210 20241
intro 20242
+ 10410 1
= 20244 69
imp 20245 89
all 20246
imp 20247 89
= 299 10410
imp 20249 89
all 20250
imp 20251 89
= 20244 5
imp 20253 89
all 20254
imp 20255 89
imp 20256 312
imp 20252 20257
spec 19885 10410 19886
spec 20258 59 20259
= 51 10410
imp 7380 312
spec 120 51 1654
spec 20262 10410 20263
= 1 10410
refl 10410
law 20266
subst 20265 10410 51 10422 20267
mp 20261 20264 20268
mp 20252 20260 20269
= 20244 158
imp 20271 89
all 20272
imp 20273 89
imp 312 20274
imp 560 20275
= 15321 968
imp 20277 89
all 20278
imp 20279 89
imp 118 20280
imp 427 20281
all 20282
spec 15336 5 15337
spec 20283 51 20284
spec 20276 1 20285
mp 308 20286 1654
mp 312 20287 1654
mp 20248 20270 20288
intro 20289
intro 20290
gen 20291
gen 20292
mp 320 20243 20293
intro 20294
imp 107 303
spec 185 0 1654
spec 20296 1 20297
mp 107 20298 8350
gen 20299
mp 304 20295 20300
intro 20301
= 51 235
imp 20303 89
all 20304
imp 20305 89
imp 20306 89
imp 233 20307
imp 20308 89
= 51 254
imp 20310 89
all 20311
imp 20312 89
imp 20313 89
imp 252 20314
imp 20315 89
s 8802
+ 20317 1
= 20318 268
imp 20319 89
all 20320
imp 20321 89
+ 273 8802
= 51 20323
imp 20324 89
all 20325
imp 20326 89
imp 20327 89
imp 20322 20328
imp 20329 89
imp 20316 20330
imp 246 20331
all 20332
all 20333
imp 20309 89
imp 20334 20335
imp 20336 89
imp 20337 89
imp 20309 20338
imp 20339 89
imp 20340 89
all 20341
imp 20342 89
spec 295 51 1654
s 10410
= 227 20345
imp 20346 89
all 20347
imp 20348 89
* 1 20345
+ 20350 51
= 51 20351
imp 20352 89
all 20353
imp 20354 89
imp 20355 89
imp 20349 20356
imp 20357 89
* 178 51
s 20359
= 7 20360
imp 20361 89
all 20362
imp 20363 89
* 1 20360
+ 20365 5
= 51 20366
imp 20367 89
all 20368
imp 20369 89
imp 20370 89
imp 20364 20371
imp 20372 89
s 5810
+ 20374 1
* 266 51
s 20376
= 20375 20377
imp 20378 89
all 20379
imp 20380 89
* 1 20377
+ 20382 5810
= 51 20383
imp 20384 89
all 20385
imp 20386 89
imp 20387 89
imp 20381 20388
imp 20389 89
imp 20373 20390
imp 246 20391
all 20392
all 20393
imp 20358 89
imp 20394 20395
imp 20396 89
imp 20397 89
imp 20358 20398
imp 20399 89
spec 20341 51 1654
+ 226 0
= 20402 20345
spec 20347 0 1654
= 20402 1
= 1 20345
= 20345 1
= 20345 203
refl 20345
law 20409
subst 20408 10410 51 10422 20410
subst 20407 226 2209 2239 20411
subst 20406 20345 2209 20412 20410
+ 2209 0
add0 2209
law 20415
= 20402 18236
refl 20402
law 20418
subst 20417 226 2209 2239 20419
subst 20405 20414 2209 20416 20420
subst 20405 2209 20345 20413 20421
mp 20403 20404 20422
intro 20423
mp 20349 1654 20424
* 0 20345
+ 20426 51
= 51 20427
spec 20353 0 1654
= 1 20427
= 20427 1
+ 0 51
spec 3 51 1654
= 20427 4375
= 20426 1
* 0 2209
spec 49 2209 1654
= 20426 48
refl 20426
law 20439
subst 20438 20345 2209 20412 20440
subst 20435 20436 0 20437 20441
refl 20427
law 20443
subst 20434 20426 0 20442 20444
subst 20431 20432 51 20433 20445
subst 20430 20427 51 20446 20444
mp 20428 20429 20447
intro 20448
mp 20355 20425 20449
intro 20450
mp 20358 1654 20451
mp 20394 1654 13746
mp 20358 20453 20451
intro 20454
mp 20397 20452 20455
intro 20456
mp 20400 20401 20457
intro 20458
mp 20343 20344 20459
intro 20460
gen 20461
mp 298 20302 20462
intro 20463
spec 9587 1 9588
spec 17282 5 20465
spec 12628 1 12629
mp 118 20467 1654
mp 197 20468 1654
mp 196 20466 20469
mp 214 20470 1654
mp 13727 13728 20471
intro 20472
dne 20473
intro 20474
intro 20475
gen 20476
gen 20477
mp 225 20464 20478
intro 20479
mp 202 19517 1654
= 629 122
imp 20482 89
all 20483
imp 20484 89
spec 20483 1 1654
+ 628 5
= 20487 1
= 1 143
refl 145
law 20490
subst 20489 145 17 1654 20491
subst 5212 17 145 20492 5214
= 20487 138
+ 51 2222
+ 122 203
+ 137 6
= 1 20497
= 20497 1
+ 137 2214
= 20500 1
+ 51 6320
= 20502 299
spec 5920 1 5921
refl 2261
law 20505
subst 20503 123 2222 20504 20506
+ 137 299
+ 51 138
= 20508 20509
spec 16142 51 16143
spec 20510 1 20511
subst 20501 2261 20495 20507 20512
= 20497 138
refl 20496
law 20515
subst 20514 203 299 18250 20516
subst 20499 8893 20495 20513 20517
subst 20498 20496 20495 20518 20516
+ 8891 5
= 20520 1
+ 8891 1
= 20522 20509
spec 2218 122 2219
spec 20523 1 20524
subst 20521 2261 20495 20507 20525
= 20487 13
refl 732
law 20528
subst 20527 366 2246 16694 20529
subst 20488 2260 20495 20526 20530
subst 20488 20495 20496 20519 20531
subst 20494 203 5 18978 20532
subst 20488 145 17 20493 20533
mp 17277 20486 20534
intro 20535
mp 20485 1654 20536
intro 20537
gen 20538
mp 206 20481 20539
intro 20540
dne 20541
mp 17280 1654 20542
intro 20543
= 122 123
subst 20545 0 1 8405 8671
subst 9870 25 5 1654 20546
mp 37 1654 20547
intro 20548
dne 20549
mp 17280 1654 20550
intro 20551
mp 202 20544 20552
intro 20553
dne 20554
mp 17280 1654 20555
intro 20556
gen 20557
mp 117 1654 20558
intro 20559
dne 20560
intro 20561
intro 20562
gen 20563
gen 20564
mp 221 20480 20565
intro 20566
imp 196 89
= 8 178
imp 20569 89
all 20570
imp 20571 89
imp 20568 20572
all 20573
imp 216 20574
all 20575
imp 107 89
imp 20577 1283
all 20578
ind 216
mp 107 1654 8350
intro 20581
dne 20582
intro 20583
gen 20584
mp 20579 20580 20585
= 25 366
imp 20587 89
all 20588
imp 20589 89
spec 185 1 1654
spec 184 17 20591
imp 19912 431
spec 20593 1 1654
= 629 6
imp 20595 89
all 20596
imp 20597 89
imp 702 20598
spec 185 17 1654
spec 20599 1 20600
mp 131 20601 1654
subst 9584 203 5 18978 20602
mp 17280 1654 20603
intro 20604
mp 355 20594 20605
mp 347 20592 20606
subst 19908 203 5 18978 20607
mp 20590 1654 20608
intro 20609
gen 20610
mp 206 20481 20611
intro 20612
dne 20613
mp 20572 1654 20614
intro 20615
spec 107 6 1654
subst 19838 0 1 8405 20617
mp 20572 1654 20618
intro 20619
mp 202 20616 20620
intro 20621
dne 20622
intro 20623
gen 20624
intro 20625
gen 20626
mp 20576 20586 20627
mp 217 20567 20628
intro 20629
= 203 0
imp 20631 89
= 6 203
imp 20633 89
all 20634
imp 20635 89
imp 20632 20636
imp 208 20637
all 20638
= 0 0
imp 20640 89
= 0 203
imp 20642 89
all 20643
imp 20644 89
imp 20641 20645
ind 208
mp 20640 1654 8480
intro 20648
dne 20649
intro 20650
mp 20646 20647 20651
= 203 203
spec 20634 1 1654
refl 203
law 20655
mp 20653 20654 20656
intro 20657
intro 20658
intro 20659
gen 20660
mp 20639 20652 20661
mp 209 20630 20662
intro 20663
mp 196 20466 1654
spec 120 1 1654
spec 119 5 20666
subst 4924 5 1 1654 4944
mp 4896 20667 20668
mp 214 20665 20669
mp 13727 13728 20670
intro 20671
intro 20672
gen 20673
gen 20674
mp 200 20664 20675
intro 20676
nz 1
law 20678
+ 5 203
= 20680 11423
+ 1 6
= 20682 18236
= 6 0
imp 20683 20684
+ 1 178
= 20686 13
= 178 5
imp 20687 20688
all 20689
spec 46 203 1654
spec 20690 0 20691
spec 20685 5 20692
+ 17 6
= 20694 1
= 1 2288
refl 11423
law 20697
subst 20696 11423 5 11425 20698
subst 18192 5 11423 20699 1654
+ 17 2214
= 20701 1
+ 17 299
= 20703 18201
spec 15992 51 15993
spec 20704 1 20705
subst 20702 2216 18189 18199 20706
= 20694 25
refl 20680
law 20709
subst 20708 203 299 18250 20710
subst 20695 10231 18189 20707 20711
subst 20695 18189 7 18227 20712
subst 20695 7 11423 20700 20713
mp 20681 20693 20714
mp 20631 20679 20715
mp 89 1654 20716
intro 20717
gen 20718
mp 189 1654 20719
intro 20720
dne 20721
intro 20722
gen 20723
mp 192 20677 20724
intro 20725
spec 20188 1 1654
+ 366 5
= 20728 203
= 1 145
refl 25
law 20731
subst 20730 25 5 1654 20732
subst 4924 5 25 20733 4944
= 20728 1
+ 51 42
s 25
s 145
= 1 20738
= 20738 1
+ 42 51
+ 11547 51
= 20742 1
+ 1 2204
spec 10232 17 10234
+ 1 2249
+ 5 2251
= 20747 8
refl 20746
law 20749
subst 20748 2249 2204 2256 20750
+ 11547 1
= 20752 15990
spec 22 17 10291
spec 20753 51 20754
subst 20743 20746 20744 20751 20755
subst 20743 20744 20736 20745 20756
s 42
= 1 20742
+ 42 0
s 20760
+ 11547 0
s 20762
= 20763 203
add0 42
law 20765
refl 20761
law 20767
subst 20764 20760 42 20766 20768
addS 42 0
law 20770
subst 20743 20761 20758 20769 20771
refl 20741
law 20773
subst 20759 20741 20758 20772 20774
= 20738 203
refl 20737
law 20777
subst 20776 25 42 11576 20778
subst 20740 20758 20741 20775 20779
subst 20740 20741 20736 20757 20780
subst 20739 20737 20736 20781 20778
+ 2246 5
= 20783 1
+ 51 145
= 20785 299
refl 18201
law 20787
subst 20786 25 42 11576 20788
spec 2262 1 2263
subst 20784 18201 20736 20789 20790
= 20728 13
refl 179
law 20793
subst 20792 178 2204 2304 20794
subst 20735 18200 20736 20791 20795
subst 20735 20736 20737 20782 20796
subst 20729 25 5 20734 20797
mp 180 20727 20798
intro 20799
mp 20190 1654 20800
intro 20801
gen 20802
mp 117 1654 20803
intro 20804
dne 20805
intro 20806
gen 20807
gen 20808
mp 186 20726 20809
intro 20810
spec 140 1 1654
+ 123 5
= 20813 18
= 6321 123
= 6320 122
imp 20815 20816
= 13183 8
= 13182 5
imp 20818 20819
all 20820
spec 40 123 1654
spec 20821 17 20822
spec 20817 5 20823
+ 6320 17
= 20825 1
+ 1 11547
+ 143 5
= 1 20828
= 20828 1
+ 6375 5
= 20831 1
+ 5 2222
spec 32 122 16008
+ 17 6320
= 20835 25
refl 15990
law 20837
subst 20836 123 2222 20504 20838
+ 6375 1
+ 17 138
= 20840 20841
spec 2531 122 2532
spec 20842 1 20843
subst 20832 15990 20833 20839 20844
subst 20832 20833 20827 20834 20845
= 20828 13
refl 169
law 20848
subst 20847 145 11547 11860 20849
subst 20830 20752 20827 20846 20850
subst 20829 169 20827 20851 20849
+ 2222 5
+ 5 137
+ 20854 17
= 20855 1
+ 1 145
+ 5 143
= 20858 8
refl 20857
law 20860
subst 20859 145 11547 11860 20861
+ 20854 1
= 20863 6304
spec 22 122 10291
spec 20864 5 20865
subst 20856 20857 20827 20862 20866
= 20825 42
refl 20813
law 20869
subst 20868 123 2222 20504 20870
subst 20826 20853 20827 20867 20871
subst 20826 20827 169 20852 20872
subst 20826 169 18 1654 20873
mp 20814 20824 20874
mp 124 20812 20875
intro 20876
mp 142 1654 20877
intro 20878
gen 20879
mp 172 1654 20880
intro 20881
dne 20882
intro 20883
gen 20884
gen 20885
gen 20886
mp 177 20811 20887
intro 20888
+ 1221 1
= 20890 156
imp 20891 89
all 20892
imp 20893 89
+ 1456 1
= 20895 1221
imp 20896 89
all 20897
imp 20898 89
+ 5810 970
+ 1221 20900
= 20901 156
spec 20897 20900 1654
+ 1568 64
+ 1456 20904
= 20905 1136
= 1 15582
refl 542
law 20908
subst 20907 542 137 1654 20909
subst 14527 137 542 20910 14529
* 15582 5
+ 1568 20912
+ 1456 20913
* 15582 1
= 20914 20915
= 1 6320
refl 123
law 20918
subst 20917 123 17 1654 20919
subst 5212 17 123 20920 5214
= 20914 1
+ 5810 864
+ 2922 20923
+ 64 20924
* 542 123
* 15582 6320
= 1 20927
= 20927 1
+ 5 262
* 20930 2222
+ 17 579
* 20932 20854
= 20933 1
+ 64 5810
+ 2922 864
+ 20935 20936
+ 5954 1568
+ 1015 5762
+ 20938 20939
= 20940 1
+ 5810 20936
+ 64 20942
+ 1568 20939
+ 5954 20944
= 20945 16374
+ 1568 5904
+ 1015 17668
= 20947 20948
spec 18656 2922 18657
spec 20949 864 20950
refl 20943
law 20952
subst 20946 20942 20924 20951 20953
+ 20938 1
+ 5954 17668
= 20955 20956
spec 16479 5810 16480
spec 20957 20936 20958
subst 20941 20943 20925 20954 20959
* 5 2222
* 262 2222
+ 20961 20962
* 17 20854
* 579 20854
+ 20964 20965
= 20966 1
+ 20935 20962
+ 20938 20965
= 20969 20955
= 20965 1
+ 907 1221
+ 1584 1456
= 20973 1
+ 2922 1221
+ 1015 1456
= 20976 5904
spec 5816 122 5817
refl 20975
law 20979
subst 20977 1221 864 20978 20980
+ 1 1456
= 20973 20982
refl 20972
law 20984
subst 20983 907 2922 5832 20985
subst 20974 20975 20936 20981 20986
spec 8299 1 8300
spec 7011 122 20988
subst 20971 20972 20936 20987 20989
refl 20968
law 20991
subst 20970 20962 20936 20990 20992
+ 1 20965
= 20966 20994
= 20964 1
+ 59 5810
+ 69 1568
= 20998 18494
refl 20997
law 21000
subst 20999 59 64 11028 21001
spec 2568 1 2569
spec 72 122 21003
subst 20996 20997 20935 21002 21004
refl 20963
law 21006
subst 20995 20961 20935 21005 21007
subst 20967 20968 20937 20993 21008
* 20932 1
+ 70 1586
= 21010 21011
spec 2588 262 2589
spec 21012 2222 21013
subst 20934 20963 20937 21009 21014
subst 20934 20937 20925 20960 21015
* 20930 123
* 20932 6320
= 21018 21010
refl 21017
law 21020
subst 21019 123 2222 20504 21021
* 1 6320
= 20927 21023
spec 11645 5 11646
refl 20926
law 21026
subst 21024 542 20930 21025 21027
subst 20929 21017 20931 21022 21028
subst 20929 20931 20925 21016 21029
subst 20928 20926 20925 21030 21027
+ 2922 5810
+ 64 21032
+ 864 21033
+ 1015 1568
+ 5954 21035
+ 5762 21036
= 21037 1
+ 864 21032
+ 64 21039
+ 5762 21035
+ 5954 21041
= 21042 16374
= 21041 1
+ 864 5810
+ 2922 21045
+ 5762 1568
+ 1015 21047
= 21048 5904
+ 5762 1
+ 1 5762
= 21050 21051
spec 15 864 1654
spec 21052 5810 21053
refl 21046
law 21055
subst 21049 21045 20923 21054 21056
+ 5762 5904
+ 1015 21050
= 21058 21059
+ 12091 8
+ 12091 1
+ 5 21062
= 21061 21063
all 21064
spec 34 864 1654
spec 21065 2922 21066
spec 21060 5810 21067
subst 21044 21046 20924 21057 21068
refl 21040
law 21070
subst 21043 21039 20924 21069 21071
+ 5762 16374
+ 5954 21050
= 21073 21074
spec 21065 64 21066
spec 21075 21032 21076
subst 21038 21040 20925 21072 21077
* 542 1
+ 5810 21079
+ 864 21080
+ 5762 20913
= 21082 21050
= 20913 1
+ 64 2922
+ 5810 21085
+ 5954 1015
+ 1568 21087
= 21088 1
+ 5810 2922
+ 64 21090
+ 1568 1015
+ 5954 21092
= 21093 16374
spec 18495 2922 18496
refl 21091
law 21096
subst 21094 21090 21032 21095 21097
+ 1568 16374
= 21099 20956
spec 18656 64 18657
spec 21100 2922 21101
subst 21089 21091 21033 21098 21102
= 20913 17668
= 20912 1
* 20930 1
* 20932 5
= 21107 1
+ 59 907
+ 69 1584
= 21110 1
+ 64 907
+ 5954 1584
= 21113 16374
refl 21112
law 21115
subst 21114 907 2922 5832 21116
= 21110 6335
refl 21109
law 21119
subst 21118 59 64 11028 21120
subst 21111 21112 21085 21117 21121
spec 21012 1 21013
subst 21108 21109 21085 21122 21123
= 20912 64
refl 21079
law 21126
subst 21125 542 20930 21025 21127
subst 21105 21106 21085 21124 21128
refl 21080
law 21130
subst 21104 21079 21085 21129 21131
subst 21084 21086 21033 21103 21132
refl 21081
law 21134
subst 21083 21080 21033 21133 21135
+ 1 20913
= 20914 21137
+ 1221 21080
refl 21139
law 21140
subst 21138 1221 864 20978 21141
subst 20922 21081 21034 21136 21142
subst 20922 21034 20925 21078 21143
subst 20922 20925 20926 21031 21144
subst 20916 123 17 20921 21145
subst 20906 542 137 20911 21146
mp 20902 20903 21147
intro 21148
mp 20899 1654 21149
intro 21150
gen 21151
mp 126 1654 21152
intro 21153
dne 21154
mp 20894 1654 21155
intro 21156
gen 21157
mp 141 1654 21158
intro 21159
dne 21160
intro 21161
intro 21162
gen 21163
gen 21164
gen 21165
gen 21166
mp 168 20889 21167
intro 21168
+ 6255 1
= 21170 143
imp 21171 89
all 21172
imp 21173 89
+ 1224 1
= 21175 6255
imp 21176 89
all 21177
imp 21178 89
+ 6255 8
= 21180 143
spec 21177 8 1654
+ 1224 18
= 21183 2222
+ 15582 1
= 21183 21185
= 21183 1
+ 5 6403
+ 1 21188
+ 542 123
+ 15582 6320
= 1 21191
= 21191 1
+ 20930 2222
+ 20932 20854
= 21195 1
+ 1 6403
+ 5 21197
spec 32 6403 16008
+ 262 2222
+ 5 21200
+ 579 20854
+ 17 21202
= 21203 25
= 21202 1
+ 1 6255
+ 5 1224
= 21207 8
spec 11645 122 11646
refl 21206
law 21210
subst 21208 6255 6403 21209 21211
+ 586 8
+ 5 8212
= 21213 21214
all 21215
spec 34 262 1654
spec 21216 1 21217
spec 8876 122 21218
subst 21205 21206 21197 21212 21219
refl 21201
law 21221
subst 21204 21200 21197 21220 21222
+ 20932 1
+ 17 8201
= 21224 21225
spec 2531 262 2532
spec 21226 2222 21227
subst 21196 21201 21198 21223 21228
subst 21196 21198 21189 21199 21229
+ 20930 123
+ 20932 6320
= 21232 21224
refl 21231
law 21234
subst 21233 123 2222 20504 21235
+ 1 6320
= 21191 21237
refl 21190
law 21239
subst 21238 542 20930 21025 21240
subst 21193 21231 21194 21236 21241
subst 21193 21194 21189 21230 21242
subst 21192 21190 21189 21243 21240
+ 6403 13
+ 137 579
+ 21246 6557
= 21247 1
+ 1 20930
+ 122 21249
+ 5 20932
+ 137 21251
= 21252 1
+ 122 20930
+ 1 21254
+ 137 20932
+ 5 21256
= 21257 8
+ 137 25
= 21259 20841
spec 16142 5 16143
spec 21260 262 21261
refl 21255
law 21263
subst 21258 21254 21188 21262 21264
spec 6305 20930 16150
subst 21253 21255 21189 21265 21266
+ 262 13
+ 122 21268
+ 579 6557
+ 137 21270
= 21271 138
= 21270 1
+ 1 542
+ 5 15582
= 21275 8
refl 21274
law 21277
subst 21276 542 20930 21025 21278
spec 8876 5 21218
subst 21273 21274 21249 21279 21280
refl 21269
law 21282
subst 21272 21268 21249 21281 21283
+ 21246 1
+ 137 8201
= 21285 21286
= 8014 16139
all 21288
spec 23 122 1654
spec 21289 262 21290
spec 21287 13 21291
subst 21248 21269 21250 21284 21292
subst 21248 21250 21189 21267 21293
+ 6403 8
+ 21246 18
= 21296 21285
refl 21295
law 21298
subst 21297 8 13 6593 21299
+ 1 18
= 21183 21301
refl 21180
law 21303
subst 21302 6255 6403 21209 21304
subst 21187 21295 21245 21300 21305
subst 21187 21245 21189 21294 21306
subst 21187 21189 21190 21244 21307
subst 21186 123 17 20921 21308
subst 21184 542 137 20911 21309
mp 21181 21182 21310
intro 21311
mp 21179 1654 21312
intro 21313
gen 21314
mp 126 1654 21315
intro 21316
dne 21317
mp 21174 1654 21318
intro 21319
gen 21320
mp 141 1654 21321
intro 21322
dne 21323
intro 21324
intro 21325
gen 21326
gen 21327
gen 21328
gen 21329
mp 155 21169 21330
intro 21331
= 6303 17
spec 20104 8 1654
+ 262 18
= 21335 1
= 21335 13
= 1 13182
subst 21338 6320 122 1654 13316
subst 3533 122 6320 21339 5226
+ 1 20854
+ 13182 5
= 1 21342
= 21342 1
+ 13495 5
= 21345 1
+ 5 5919
spec 32 137 16008
+ 17 542
= 21349 25
spec 5993 1 5994
refl 6304
law 21352
subst 21350 138 5919 21351 21353
+ 13495 1
+ 17 5991
= 21355 21356
spec 2531 137 2532
spec 21357 1 21358
subst 21346 6304 21347 21354 21359
subst 21346 21347 21341 21348 21360
= 21342 13
spec 5993 5 5994
refl 6321
law 21364
subst 21362 6320 20854 21363 21365
subst 21344 20863 21341 21361 21366
subst 21343 6321 21341 21367 21365
+ 137 13
+ 262 6557
= 21370 1
+ 5 13182
= 21372 8
refl 21237
law 21374
subst 21373 6320 20854 21363 21375
spec 8877 1 8878
spec 16141 5 21377
subst 21371 21237 21341 21376 21378
= 21335 5991
refl 6303
law 21381
subst 21380 8 13 6593 21382
subst 21336 21369 21341 21379 21383
subst 21336 21341 6321 21368 21384
subst 21337 6320 122 21340 21385
subst 21336 123 17 20921 21386
mp 21333 21334 21387
intro 21388
mp 20106 1654 21389
intro 21390
gen 21391
mp 126 1654 21392
intro 21393
dne 21394
mp 15251 1654 21395
intro 21396
gen 21397
mp 126 1654 21398
intro 21399
dne 21400
intro 21401
intro 21402
gen 21403
gen 21404
gen 21405
mp 136 21332 21406
intro 21407
= 11423 1
spec 116 0 1654
= 2288 1
subst 21411 5 1 1654 11425
mp 21409 21410 21412
intro 21413
intro 21414
gen 21415
gen 21416
mp 121 21408 21417
intro 21418
= 4375 203
spec 110 51 1654
= 1 6
subst 21422 203 299 18250 20656
subst 18235 299 203 21423 18233
mp 21420 21421 21424
intro 21425
gen 21426
mp 113 21419 21427
intro 21428
spec 105 1 1654
spec 3 1 1654
mp 3 21430 21431
intro 21432
gen 21433
mp 108 21429 21434
intro 21435
= 18236 1
spec 100 0 1654
mp 21437 21438 18240
intro 21439
gen 21440
mp 103 21436 21441
intro 21442
* 1 0
= 21444 0
spec 95 0 1654
mul0 1
law 21447
mp 21445 21446 21448
intro 21449
gen 21450
mp 98 21443 21451
intro 21452
spec 90 1 1654
mp 56 21454 7533
intro 21455
gen 21456
mp 93 21453 21457
intro 21458
* 69 203
* 5 203
* 17 21461
= 21460 21462
imp 84 21463
all 21464
* 59 0
* 5 21444
= 21466 21467
ind 84
* 69 0
= 21470 1
= 6233 70
= 1 6241
refl 21444
law 21474
subst 21473 21444 0 21448 21475
refl 6241
law 21477
subst 21472 0 21444 21476 21478
= 1 6233
mul0 5
law 21481
subst 21480 6241 0 21482 21478
subst 8472 6241 21467 21479 21483
mul0 59
law 21485
subst 21471 0 21467 21484 21486
mp 21468 21469 21487
* 416 6
= 21489 1
+ 82 69
* 416 5
+ 21492 416
= 21493 1
+ 83 69
+ 18904 416
= 21496 1
+ 59 5
* 17 21498
+ 69 17
* 122 21500
= 21501 321
* 17 6
= 1 21503
mulS 5 1
law 21505
refl 21461
law 21507
subst 21504 21461 21498 21506 21508
refl 21499
law 21510
subst 21502 21498 21461 21509 21511
= 1 21501
+ 69 1
* 122 21514
+ 18904 321
= 21515 21516
spec 5911 59 5912
spec 21517 5 21518
subst 21513 21499 21495 21519 21511
subst 21497 21499 21462 21512 21520
= 21493 18000
refl 21491
law 21523
subst 21522 82 83 1654 21524
subst 21494 21495 21462 21521 21525
mulS 69 1
law 21527
subst 21490 21491 21462 21526 21528
intro 21529
gen 21530
mp 21465 21488 21531
gen 21532
gen 21533
mp 87 21459 21534
intro 21535
* 906 5
= 21537 1
* 1 18
* 5 906
= 21540 1
+ 1655 64
+ 5810 5954
= 21543 1
+ 70 64
+ 158 5954
= 21546 8440
spec 66 1 1654
spec 65 5 21548
refl 21545
law 21550
subst 21547 64 59 21549 21551
+ 1 5954
= 21543 21553
spec 65 17 21548
refl 21542
law 21556
subst 21554 1655 70 21555 21557
subst 21544 21545 77 21552 21558
* 5 123
+ 5810 59
= 21560 21561
spec 73 17 10372
spec 21562 5 21563
subst 21541 21542 77 21559 21564
* 906 1
* 1 906
= 21566 21567
spec 66 18 1654
spec 21568 1 21569
subst 21538 21539 77 21565 21570
gen 21571
gen 21572
gen 21573
mp 81 21536 21574
intro 21575
* 17 20680
* 17 203
+ 69 21578
= 21577 21579
imp 72 21580
all 21581
* 5 18236
+ 59 6241
= 21583 21584
ind 72
* 17 11423
= 21587 1
= 69 1
+ 59 0
+ 69 0
= 21591 21514
refl 21590
law 21593
subst 21592 0 6241 21483 21594
= 1 21591
add0 59
law 21597
subst 21596 21590 59 21598 21594
subst 21589 21590 21584 21595 21599
= 21587 70
refl 21583
law 21602
subst 21601 18236 1 18240 21603
subst 21588 59 21584 21600 21604
mp 21585 21586 21605
* 122 20694
= 21607 1
* 17 9
s 18
* 122 21610
= 21611 1
+ 68 17
* 122 18
+ 21614 122
= 21615 1
+ 71 17
+ 416 158
+ 21618 122
= 21619 1
+ 70 17
+ 69 21621
+ 158 122
+ 416 21623
+ 416 1
= 21624 21625
* 122 6
= 1 21627
mulS 17 1
law 21629
refl 21578
law 21631
subst 21628 21578 21621 21630 21632
refl 21622
law 21634
subst 21626 21621 21578 21633 21635
+ 21618 1
+ 416 8440
= 21637 21638
+ 2839 5
+ 21640 1
+ 2839 8
= 21641 21642
all 21643
spec 23 69 1654
spec 21644 70 21645
spec 21639 17 21646
subst 21620 21622 21579 21636 21647
= 21615 2222
refl 21613
law 21650
subst 21649 68 71 1654 21651
subst 21616 21617 21579 21648 21652
mulS 17 8
law 21654
subst 21612 21613 21579 21653 21655
= 21607 321
addS 5 1
law 21658
refl 21577
law 21660
subst 21657 20680 9 21659 21661
subst 21608 21609 21579 21656 21662
intro 21663
gen 21664
mp 21582 21606 21665
gen 21666
gen 21667
mp 75 21576 21668
intro 21669
= 21461 19541
imp 65 21671
all 21672
= 21444 48
ind 65
= 6241 1
subst 8425 48 0 8423 8427
subst 21676 0 48 21677 21448
mp 21674 21675 21678
= 21503 1
= 21500 1
+ 64 5
* 6 17
= 1 21683
spec 62 1 1654
spec 61 5 21685
refl 19541
law 21687
subst 21684 19541 21682 21686 21688
= 21500 42
refl 21498
law 21691
subst 21690 59 64 1654 21692
subst 21681 21682 19541 21689 21693
subst 21680 21498 19541 21694 21506
intro 21695
gen 21696
mp 21673 21679 21697
gen 21698
mp 67 21670 21699
intro 21700
* 6 203
+ 21461 203
= 21702 21703
imp 61 21704
all 21705
+ 21444 0
= 19664 21707
ind 61
= 19668 1
+ 6241 0
= 1 21711
add0 21444
law 21713
refl 21707
law 21715
subst 21712 21707 21444 21714 21716
subst 8472 21444 21707 21717 21476
subst 21710 0 21707 21718 19672
mp 21708 21709 21719
* 178 6
= 21721 1
+ 18459 178
= 21723 1
+ 60 6
+ 69 5
+ 21726 178
= 21727 1
+ 60 5
s 21729
+ 21726 17
s 21731
= 21732 1
+ 21498 1
s 21734
+ 21500 5
s 21736
= 21737 1
+ 21498 203
+ 21500 6
= 21740 20682
refl 21739
law 21742
subst 21741 21498 21461 21509 21743
= 1 21740
addS 21498 1
law 21746
subst 21745 21739 21735 21747 21743
subst 21738 21739 21703 21744 21748
= 21732 203
+ 21726 1
+ 21514 5
= 21751 21752
+ 512 1
+ 21625 5
= 21754 21755
all 21756
spec 29 59 1654
spec 21757 1 21758
spec 21753 5 21759
refl 21730
law 21761
subst 21750 21729 21734 21760 21762
subst 21733 21735 21703 21749 21763
addS 60 5
law 21765
subst 21728 21730 21703 21764 21766
= 21723 20686
subst 21768 58 60 1654 19792
subst 21724 21725 21703 21767 21769
mulS 6 1
law 21771
subst 21722 19790 21703 21770 21772
intro 21773
gen 21774
mp 21706 21720 21775
gen 21776
mp 63 21701 21777
intro 21778
* 51 203
= 21780 203
imp 56 21781
all 21782
* 51 0
= 21784 0
ind 56
mul0 51
law 21787
mp 21785 21786 21788
* 51 6
= 21790 1
+ 55 51
+ 228 51
= 21793 1
+ 55 0
s 21795
+ 228 0
s 21797
= 21798 1
s 55
= 229 203
refl 21800
law 21802
subst 21801 55 1 1654 21803
= 21798 203
add0 55
law 21806
refl 21796
law 21808
subst 21805 21795 55 21807 21809
subst 21799 21800 203 21804 21810
addS 55 0
law 21812
subst 21794 21796 203 21811 21813
mulS 51 1
law 21815
subst 21791 21792 203 21814 21816
intro 21817
gen 21818
mp 21783 21789 21819
mp 57 21779 21820
intro 21821
= 2544 1
+ 21444 1
+ 6241 5
= 21825 1
= 21825 13
refl 21824
law 21828
subst 21827 21444 0 21448 21829
subst 21826 2 1 21431 21830
mulS 1 0
law 21832
subst 21823 21824 1 21831 21833
gen 21834
mp 54 21822 21835
intro 21836
* 0 203
= 21838 0
imp 49 21839
all 21840
* 0 0
= 21842 0
ind 49
mul0 0
law 21845
mp 21843 21844 21846
* 0 6
= 21848 1
+ 48 0
+ 8424 0
= 21851 1
add0 48
law 21853
subst 21852 48 0 1654 21854
mulS 0 1
law 21856
subst 21849 21850 0 21855 21857
intro 21858
gen 21859
mp 21841 21847 21860
mp 50 21837 21861
intro 21862
= 123 25
imp 21864 9246
= 138 8
= 137 5
imp 21866 21867
all 21868
spec 40 17 1654
spec 21869 5 21870
spec 21865 1 21871
= 145 1
= 11547 1
spec 14 5 18232
subst 21874 13 8 21875 1654
subst 21873 42 8 21876 11576
mp 36 21872 21877
intro 21878
gen 21879
gen 21880
gen 21881
mp 47 21863 21882
intro 21883
+ 17 203
= 21885 20680
imp 21886 37
imp 38 21887
all 21888
= 11423 18236
imp 21890 114
ind 38
subst 21411 18236 1 18240 1654
subst 8367 11423 1 21893 20699
intro 21894
mp 21891 21892 21895
= 20737 9
inj 25 8
law 21898
+ 122 6
= 21900 1
subst 21901 20680 9 21659 1654
= 1 21900
addS 17 1
law 21904
refl 21885
law 21906
subst 21903 21885 20737 21905 21907
subst 20740 21885 9 21902 21908
mp 21897 21899 21909
mp 36 1654 21910
intro 21911
intro 21912
gen 21913
mp 21889 21896 21914
gen 21915
gen 21916
mp 41 21884 21917
intro 21918
+ 122 18
= 21920 1
+ 906 5
= 21922 1
+ 6557 1
+ 6290 1
= 21925 16401
spec 2531 17 2532
spec 21926 1 21927
= 21922 13
spec 2254 5 2255
refl 19
law 21931
subst 21929 18 6557 21930 21932
subst 21923 21924 31 21928 21933
= 1 21922
+ 906 1
= 21936 16400
spec 6323 5 6324
spec 21937 1 21938
subst 21935 19 20 21939 21932
subst 21921 19 31 21934 21940
gen 21941
gen 21942
gen 21943
mp 35 21919 21944
intro 21945
+ 17 13
+ 145 17
= 1 21948
spec 6323 1 6324
spec 2530 5 21950
refl 26
law 21952
subst 21949 26 21947 21951 21953
= 21920 123
refl 20
law 21956
subst 21955 8 13 6593 21957
subst 21921 21947 26 21954 21958
subst 21923 20 26 21959 21939
gen 21960
gen 21961
gen 21962
mp 30 21946 21963
intro 21964
+ 18 203
+ 17 20680
= 21966 21967
imp 21 21968
all 21969
+ 8 0
+ 5 18236
= 21971 21972
ind 21
+ 18 0
= 21975 1
= 18 25
= 1 11423
refl 18236
law 21979
subst 21978 18236 1 18240 21980
refl 8
law 21982
subst 21977 1 18236 21981 21983
add0 8
law 21985
subst 21976 8 21972 21984 21986
mp 21973 21974 21987
+ 906 6
= 21989 1
s 19
s 21922
= 21992 1
s 20
s 21920
= 21995 1
+ 17 9
+ 122 21610
= 21998 123
= 1 20694
subst 22000 20680 9 21659 20710
refl 21997
law 22002
subst 21999 9 20680 22001 22003
= 1 21998
addS 17 8
law 22006
subst 22005 21997 21994 22007 22003
subst 21996 21997 21967 22004 22008
= 21992 203
refl 21991
law 22011
subst 22010 19 20 1654 22012
subst 21993 21994 21967 22009 22013
addS 18 1
law 22015
subst 21990 21991 21967 22014 22016
intro 22017
gen 22018
mp 21970 21988 22019
gen 22020
gen 22021
mp 24 21965 22022
intro 22023
= 20680 18184
imp 14 22025
all 22026
= 18236 2
ind 14
= 1 8004
refl 2
law 22031
subst 22030 2 1 21431 22032
subst 21409 1 2 22033 18240
mp 22028 22029 22034
= 21610 1
s 13
= 1 18187
spec 11 1 1654
spec 10 5 22039
subst 22038 18184 22037 22040 18252
= 21610 203
refl 9
law 22043
subst 22042 8 13 1654 22044
subst 22036 22037 18184 22041 22045
subst 20695 9 18184 22046 21659
intro 22047
gen 22048
mp 22027 22035 22049
gen 22050
mp 16 22024 22051
intro 22052
+ 6 203
s 20680
= 22054 22055
imp 10 22056
all 22057
+ 203 0
= 22059 18237
ind 10
+ 6 0
= 22062 1
subst 20633 1 18236 21981 20656
add0 203
law 22065
subst 22063 203 18237 22064 22066
mp 22060 22061 22067
+ 178 6
= 22069 1
s 7
s 18190
= 22072 1
s 9
s 21610
= 22075 203
refl 22074
law 22077
subst 22076 9 20680 22001 22078
= 22072 203
refl 22071
law 22081
subst 22080 7 9 1654 22082
subst 22073 22074 22055 22079 22083
addS 6 1
law 22085
subst 22070 22071 22055 22084 22086
intro 22087
gen 22088
mp 22058 22068 22089
gen 22090
mp 12 22053 22091
intro 22092
+ 0 203
= 22094 203
imp 3 22095
all 22096
+ 0 0
= 22098 0
ind 3
add0 0
law 22101
mp 22099 22100 22102
+ 0 6
= 22104 1
s 2
s 8004
= 22107 203
refl 22106
law 22109
subst 22108 2 1 1654 22110
addS 0 1
law 22112
subst 22105 22106 203 22111 22113
intro 22114
gen 22115
mp 22097 22103 22116
mp 4 22093 22117"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n2) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n2)))) → False)) → False) → (((n2 = (Nat.succ (Nat.succ 0))) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((n2 * n6) = (n4 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n1)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((n2 = ((n6 * n5) + (Nat.succ 0))) → False)) → False))))))))))))) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n1 * n5) = (n3 + (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((n1 = ((n5 * n4) + (Nat.succ 0))) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n2)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n2))))) → (((n2 = (Nat.succ (Nat.succ 0))) → False) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))))))) → ((∃ n6 : Nat, ((n2 * n6) = (n4 + (Nat.succ 0)))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n1))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n5)))))))) → (∃ n6 : Nat, (n2 = ((n6 * n5) + (Nat.succ 0))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((∃ n5 : Nat, ((n1 * n5) = (n3 + (Nat.succ 0)))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ (Nat.succ n0)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n6))) + n4)))))))) → (∃ n5 : Nat, (n1 = ((n5 * n4) + (Nat.succ 0)))))))))))))))) :=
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
