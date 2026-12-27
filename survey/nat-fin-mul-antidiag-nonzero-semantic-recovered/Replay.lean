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
* 83 6
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 14 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
v n5
s 101
+ 102 2
s 26
* 104 6
s 105
= 103 106
imp 107 10
all 108
imp 109 10
* 2 106
+ 111 101
= 14 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 110 117
imp 118 10
= 32 33
imp 120 10
all 121
imp 122 10
* 1 4
s 124
= 25 125
imp 126 10
all 127
imp 128 10
* 2 125
+ 130 14
= 101 131
imp 132 10
all 133
imp 134 10
imp 135 10
imp 129 136
imp 137 10
v n10
* 1 139
s 140
= 32 141
imp 142 10
all 143
imp 144 10
v n11
* 2 141
+ 147 6
= 146 148
imp 149 10
all 150
imp 151 10
imp 152 10
imp 145 153
imp 154 10
* 14 6
s 156
+ 157 2
s 1
* 159 4
s 160
= 158 161
imp 162 10
all 163
imp 164 10
* 2 161
+ 166 156
= 101 167
imp 168 10
all 169
imp 170 10
imp 171 10
imp 165 172
imp 173 10
imp 174 10
imp 155 175
imp 176 10
imp 177 10
imp 138 178
imp 179 10
imp 180 10
all 181
imp 182 10
imp 183 10
all 184
imp 185 10
imp 123 186
all 187
imp 188 10
imp 119 189
imp 190 10
imp 191 10
imp 100 192
imp 193 10
imp 194 10
all 195
imp 196 10
imp 197 10
all 198
imp 199 10
= 14 82
imp 201 10
= 25 4
imp 203 10
all 204
imp 205 10
* 24 101
s 207
= 32 208
imp 209 10
all 210
imp 211 10
* 2 208
+ 213 6
= 26 214
imp 215 10
all 216
imp 217 10
imp 218 10
imp 212 219
imp 220 10
= 2 82
imp 222 10
imp 221 223
imp 206 224
imp 202 225
imp 200 226
all 227
all 228
all 229
all 230
all 231
all 232
imp 233 10
imp 81 234
imp 235 10"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
= 48 5
imp 717 89
all 718
imp 719 89
imp 720 191
all 721
s 51
+ 723 1
* 51 5
s 725
= 724 726
imp 727 89
all 728
imp 729 89
* 1 726
+ 731 51
= 17 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 730 737
imp 738 89
s 561
* 740 5
s 741
= 665 742
imp 743 89
all 744
imp 745 89
* 1 742
+ 747 112
= 17 748
imp 749 89
all 750
imp 751 89
imp 752 89
imp 746 753
imp 754 89
= 7 563
imp 756 89
all 757
imp 758 89
* 283 690
s 760
= 7 761
imp 762 89
all 763
imp 764 89
v n9
* 1 761
+ 767 5
= 766 768
imp 769 89
all 770
imp 771 89
imp 772 89
imp 765 773
imp 774 89
+ 407 1
s 283
* 777 127
s 778
= 776 779
imp 780 89
all 781
imp 782 89
* 1 779
+ 784 69
= 364 785
imp 786 89
all 787
imp 788 89
imp 789 89
imp 783 790
imp 791 89
imp 792 89
imp 775 793
imp 794 89
imp 795 89
imp 469 796
imp 797 89
imp 798 89
all 799
imp 800 89
imp 801 89
all 802
imp 803 89
imp 759 804
all 805
imp 806 89
imp 755 807
imp 808 89
imp 809 89
imp 739 810
imp 811 89
imp 812 89
all 813
imp 814 89
imp 815 89
all 816
imp 817 89
s 512
* 819 5
s 820
= 562 821
imp 822 89
all 823
imp 824 89
* 1 821
+ 826 127
= 17 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 825 832
imp 833 89
= 7 519
imp 835 89
all 836
imp 837 89
v n10
* 283 839
s 840
= 7 841
imp 842 89
all 843
imp 844 89
v n11
* 1 841
+ 847 5
= 846 848
imp 849 89
all 850
imp 851 89
imp 852 89
imp 845 853
imp 854 89
imp 855 793
imp 856 89
imp 857 89
imp 469 858
imp 859 89
imp 860 89
all 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 838 866
all 867
imp 868 89
imp 834 869
imp 870 89
imp 871 89
imp 739 872
imp 873 89
imp 874 89
all 875
imp 876 89
imp 877 89
all 878
imp 879 89
* 561 364
s 881
= 7 882
imp 883 89
all 884
imp 885 89
* 1 882
+ 887 5
= 512 888
imp 889 89
all 890
imp 891 89
imp 892 89
imp 886 893
imp 894 89
= 17 59
imp 896 89
imp 895 897
imp 898 89
imp 899 89
imp 880 900
imp 901 89
imp 902 89
all 903
imp 904 89
imp 905 89
all 906
imp 907 89
imp 818 908
all 909
all 910
all 911
all 912
= 70 5
imp 914 89
all 915
imp 916 89
= 238 5
imp 918 89
all 919
imp 920 89
imp 917 921
imp 242 922
all 923
all 924
all 925
+ 563 1
= 927 821
imp 928 89
all 929
imp 930 89
+ 826 364
= 17 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 931 937
imp 938 89
imp 939 869
imp 940 89
imp 941 89
imp 739 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
= 169 127
imp 951 89
all 952
imp 953 89
= 7 381
imp 955 89
all 956
imp 957 89
* 1 381
+ 959 5
= 512 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 958 965
imp 966 89
imp 967 416
imp 954 968
imp 950 969
all 970
all 971
all 972
all 973
all 974
all 975
= 17 0
imp 977 89
imp 978 969
imp 950 979
all 980
all 981
all 982
all 983
all 984
all 985
imp 967 192
imp 954 987
imp 978 988
imp 950 989
all 990
all 991
all 992
all 993
all 994
all 995
hyp
mp 716 997 997
mp 996 998 997
intro 999
intro 1000
= 48 112
imp 1002 89
all 1003
imp 1004 89
spec 721 17 997
+ 819 1
s 519
* 1008 5
s 1009
= 1007 1010
imp 1011 89
all 1012
imp 1013 89
* 1 1010
+ 1015 512
= 17 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
imp 1014 1021
imp 1022 89
= 7 690
imp 1024 89
all 1025
imp 1026 89
* 283 846
s 1028
= 7 1029
imp 1030 89
all 1031
imp 1032 89
v n12
* 1 1029
+ 1035 5
= 1034 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1033 1041
imp 1042 89
imp 1043 793
imp 1044 89
imp 1045 89
imp 469 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1027 1054
all 1055
imp 1056 89
imp 1023 1057
imp 1058 89
imp 1059 89
imp 739 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
= 112 0
imp 1069 89
= 665 364
imp 1071 89
all 1072
imp 1073 89
* 283 512
s 1075
= 7 1076
imp 1077 89
all 1078
imp 1079 89
* 1 1076
+ 1081 5
= 519 1082
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1080 1087
imp 1088 89
imp 1089 497
imp 1074 1090
imp 1070 1091
imp 1068 1092
+ 1008 1
s 690
* 1095 5
s 1096
= 1094 1097
imp 1098 89
all 1099
imp 1100 89
* 1 1097
+ 1102 519
= 17 1103
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
imp 1101 1108
imp 1109 89
= 7 766
imp 1111 89
all 1112
imp 1113 89
* 283 1034
s 1115
= 7 1116
imp 1117 89
all 1118
imp 1119 89
v n13
* 1 1116
+ 1122 5
= 1121 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1120 1128
imp 1129 89
imp 1130 793
imp 1131 89
imp 1132 89
imp 469 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1114 1141
all 1142
imp 1143 89
imp 1110 1144
imp 1145 89
imp 1146 89
imp 739 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
= 127 0
imp 1156 89
imp 699 368
imp 683 1158
imp 1157 1159
imp 1155 1160
all 1161
s 766
* 1163 5
s 1164
= 927 1165
imp 1166 89
all 1167
imp 1168 89
* 1 1165
+ 1170 364
= 17 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1169 1176
imp 1177 89
= 7 839
imp 1179 89
all 1180
imp 1181 89
* 283 1121
s 1183
= 7 1184
imp 1185 89
all 1186
imp 1187 89
v n14
* 1 1184
+ 1190 5
= 1189 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1188 1196
imp 1197 89
imp 1198 793
imp 1199 89
imp 1200 89
imp 469 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1182 1209
all 1210
imp 1211 89
imp 1178 1212
imp 1213 89
imp 1214 89
imp 739 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
= 169 519
imp 1224 89
all 1225
imp 1226 89
* 168 690
s 1228
= 7 1229
imp 1230 89
all 1231
imp 1232 89
* 1 1229
+ 1234 5
= 766 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
imp 1233 1240
imp 1241 89
imp 1242 416
imp 1227 1243
imp 978 1244
imp 1223 1245
all 1246
all 1247
* 283 1189
s 1249
= 7 1250
imp 1251 89
all 1252
imp 1253 89
v n15
* 1 1250
+ 1256 5
= 1255 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1254 1262
imp 1263 89
imp 1264 793
imp 1265 89
imp 1266 89
imp 469 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 838 1275
all 1276
imp 1277 89
imp 939 1278
imp 1279 89
imp 1280 89
imp 739 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
* 168 766
s 1290
= 7 1291
imp 1292 89
all 1293
imp 1294 89
* 1 1291
+ 1296 5
= 839 1297
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
imp 1295 1302
imp 1303 89
imp 1304 416
imp 954 1305
imp 978 1306
imp 1289 1307
all 1308
all 1309
all 1310
v n16
= 1312 848
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 845 1317
imp 1318 89
imp 1319 793
imp 1320 89
imp 1321 89
imp 469 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 838 1330
all 1331
imp 1332 89
imp 939 1333
imp 1334 89
imp 1335 89
imp 739 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
= 846 960
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 958 1349
imp 1350 89
imp 1351 416
imp 954 1352
imp 978 1353
imp 1344 1354
all 1355
all 1356
all 1357
all 1358
spec 985 364 997
spec 1359 127 1360
spec 1311 112 1361
spec 1248 17 1362
spec 1162 5 1363
spec 1093 1 1364
mp 950 1365 997
mp 978 1366 997
mp 954 1367 997
mp 967 1368 997
subst 497 1 0 997 1369
mp 1005 1006 1370
mp 977 997 1371
intro 1372
intro 1373
intro 1374
intro 1375
intro 1376
gen 1377
gen 1378
gen 1379
gen 1380
gen 1381
gen 1382
mp 996 1001 1383
intro 1384
imp 1068 1091
imp 1155 1159
all 1387
imp 1223 1244
all 1389
all 1390
imp 1289 1306
all 1392
all 1393
all 1394
imp 1344 1353
all 1396
all 1397
all 1398
all 1399
spec 975 364 997
spec 1400 127 1401
spec 1395 112 1402
spec 1391 17 1403
spec 1388 5 1404
spec 1386 1 1405
mp 950 1406 997
mp 954 1407 997
mp 967 1408 997
intro 1409
intro 1410
intro 1411
intro 1412
gen 1413
gen 1414
gen 1415
gen 1416
gen 1417
gen 1418
mp 986 1385 1419
intro 1420
s 819
* 1422 5
s 1423
= 927 1424
imp 1425 89
all 1426
imp 1427 89
* 1 1424
+ 1429 364
= 17 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1428 1435
imp 1436 89
= 7 1008
imp 1438 89
all 1439
imp 1440 89
imp 1441 866
all 1442
imp 1443 89
imp 1437 1444
imp 1445 89
imp 1446 89
imp 739 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
= 169 561
imp 1456 89
all 1457
imp 1458 89
imp 1459 968
imp 1455 1460
all 1461
all 1462
all 1463
imp 973 1464
all 1465
= 927 726
imp 1467 89
all 1468
imp 1469 89
+ 731 364
= 17 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1470 1476
imp 1477 89
= 7 0
imp 1479 89
all 1480
imp 1481 89
* 283 766
s 1483
= 7 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 5
= 839 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
imp 1497 793
imp 1498 89
imp 1499 89
imp 469 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1482 1508
all 1509
imp 1510 89
imp 1478 1511
imp 1512 89
imp 1513 89
imp 739 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
= 169 0
imp 1523 89
all 1524
imp 1525 89
= 364 643
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 641 1531
imp 1532 89
imp 1533 416
imp 1526 1534
imp 1522 1535
all 1536
all 1537
all 1538
ind 973
= 169 17
imp 1541 89
all 1542
imp 1543 89
spec 181 5 997
= 2 17
imp 1546 89
all 1547
imp 1548 89
= 665 0
imp 1550 89
all 1551
imp 1552 89
= 665 5
imp 1554 89
all 1555
imp 1556 89
imp 97 1557
imp 1553 1558
= 562 17
imp 1560 89
all 1561
imp 1562 89
= 562 5
imp 1564 89
all 1565
imp 1566 89
imp 108 1567
imp 1563 1568
all 1569
spec 125 6 997
spec 1570 0 1571
spec 1559 5 1572
mp 1526 1573 997
spec 97 5 997
mp 1549 1574 1575
mp 1544 1545 1576
intro 1577
dne 1578
intro 1579
intro 1580
intro 1581
gen 1582
gen 1583
gen 1584
mp 1539 1540 1585
= 562 1097
imp 1587 89
all 1588
imp 1589 89
+ 1102 127
= 17 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1590 1596
imp 1597 89
imp 1598 1144
imp 1599 89
imp 1600 89
imp 739 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
* 819 519
s 1610
= 7 1611
imp 1612 89
all 1613
imp 1614 89
* 1 1611
+ 1616 5
= 690 1617
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
imp 1615 1622
imp 1623 89
= 127 59
imp 1625 89
imp 1624 1626
imp 1627 89
imp 1628 89
imp 1609 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
s 1008
* 1637 5
s 1638
= 665 1639
imp 1640 89
all 1641
imp 1642 89
* 1 1639
+ 1644 112
= 17 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1643 1650
imp 1651 89
= 7 1095
imp 1653 89
all 1654
imp 1655 89
imp 1656 1054
all 1657
imp 1658 89
imp 1652 1659
imp 1660 89
imp 1661 89
imp 739 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
= 562 1165
imp 1671 89
all 1672
imp 1673 89
+ 1170 127
= 17 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
imp 1674 1680
imp 1681 89
imp 1682 1212
imp 1683 89
imp 1684 89
imp 739 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
* 1008 690
s 1694
= 7 1695
imp 1696 89
all 1697
imp 1698 89
* 1 1695
+ 1700 5
= 766 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1699 1706
imp 1707 89
imp 1708 897
imp 1709 89
imp 1710 89
imp 1693 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1670 1719
imp 759 1141
all 1721
imp 1722 89
imp 755 1723
imp 1724 89
imp 1725 89
imp 739 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 834 1278
imp 1735 89
imp 1736 89
imp 739 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
* 561 766
s 1746
= 7 1747
imp 1748 89
all 1749
imp 1750 89
* 1 1747
+ 1752 5
= 839 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 1751 1758
imp 1759 89
imp 1760 897
imp 1761 89
imp 1762 89
imp 1745 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1734 1771
all 1772
= 1189 768
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 765 1778
imp 1779 89
imp 1780 793
imp 1781 89
imp 1782 89
imp 469 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 759 1791
all 1792
imp 1793 89
imp 755 1794
imp 1795 89
imp 1796 89
imp 739 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 834 1333
imp 1806 89
imp 1807 89
imp 739 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
= 846 888
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 886 1821
imp 1822 89
imp 1823 897
imp 1824 89
imp 1825 89
imp 1816 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1805 1834
all 1835
all 1836
spec 912 364 997
spec 1837 127 1838
spec 1773 112 1839
spec 1720 17 1840
mp 1455 1841 997
= 70 127
imp 1843 89
all 1844
imp 1845 89
= 238 364
imp 1847 89
all 1848
imp 1849 89
* 127 1
= 1851 5
imp 1852 89
all 1853
imp 1854 89
= 1 364
refl 127
law 1857
subst 1856 127 59 997 1858
= 112 364
imp 1860 89
= 70 69
imp 1862 89
all 1863
imp 1864 89
= 1851 112
imp 1866 89
all 1867
imp 1868 89
imp 921 1855
imp 1869 1870
* 364 1
= 1872 17
imp 1873 89
all 1874
imp 1875 89
= 1872 5
imp 1877 89
all 1878
imp 1879 89
imp 917 1880
imp 1876 1881
all 1882
spec 925 17 997
spec 1883 5 1884
spec 1871 59 1885
* 561 519
s 1887
= 665 1888
imp 1889 89
all 1890
imp 1891 89
* 1 1888
+ 1893 112
= 690 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1892 1899
imp 1900 89
= 562 512
imp 1902 89
all 1903
imp 1904 89
= 927 519
imp 1906 89
all 1907
imp 1908 89
* 563 690
s 1910
= 7 1911
imp 1912 89
all 1913
imp 1914 89
* 1 1911
+ 1916 5
= 766 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1915 1922
imp 1923 89
imp 1924 416
imp 1909 1925
imp 1223 1926
s 839
* 1928 5
s 1929
= 1007 1930
imp 1931 89
all 1932
imp 1933 89
* 1 1930
+ 1935 512
= 17 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
imp 1934 1941
imp 1942 89
= 7 846
imp 1944 89
all 1945
imp 1946 89
imp 1947 1275
all 1948
imp 1949 89
imp 1943 1950
imp 1951 89
imp 1952 89
imp 739 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
= 169 690
imp 1962 89
all 1963
imp 1964 89
imp 1304 497
imp 1965 1966
imp 1961 1967
all 1968
s 846
* 1970 5
s 1971
= 927 1972
imp 1973 89
all 1974
imp 1975 89
* 1 1972
+ 1977 364
= 17 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1976 1983
imp 1984 89
= 7 1034
imp 1986 89
all 1987
imp 1988 89
* 283 1255
s 1990
= 7 1991
imp 1992 89
all 1993
imp 1994 89
* 1 1991
+ 1996 5
= 1312 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1995 2002
imp 2003 89
imp 2004 793
imp 2005 89
imp 2006 89
imp 469 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 1989 2015
all 2016
imp 2017 89
imp 1985 2018
imp 2019 89
imp 2020 89
imp 739 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
= 169 766
imp 2030 89
all 2031
imp 2032 89
* 168 839
s 2034
= 7 2035
imp 2036 89
all 2037
imp 2038 89
* 1 2035
+ 2040 5
= 846 2041
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
imp 2039 2046
imp 2047 89
imp 2048 416
imp 2033 2049
imp 2029 2050
all 2051
all 2052
spec 2053 5 997
spec 1969 112 2054
spec 1927 17 2055
mp 1609 2056 997
= 128 512
imp 2058 89
all 2059
imp 2060 89
+ 364 1
= 2062 5
imp 2063 89
all 2064
imp 2065 89
= 127 1
imp 2067 89
= 927 5
imp 2069 89
all 2070
imp 2071 89
imp 2068 2072
imp 2066 2073
spec 210 112 997
spec 2074 364 2075
= 562 819
imp 2077 89
all 2078
imp 2079 89
= 927 6
imp 2081 89
all 2082
imp 2083 89
imp 2084 2066
spec 252 112 997
spec 2085 364 2086
mp 2080 2087 997
mp 2061 2076 2088
mp 1861 2089 997
mp 1905 2057 2090
mp 1901 2091 997
mp 242 1886 2092
= 59 59
spec 1863 1 997
refl 59
law 2096
mp 2094 2095 2097
intro 2098
mp 1865 2093 2099
mp 246 997 2100
intro 2101
= 59 348
imp 2103 89
all 2104
imp 2105 89
= 1 112
= 665 1611
imp 2108 89
all 2109
imp 2110 89
+ 1616 112
= 690 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2111 2117
imp 2118 89
= 562 1695
imp 2120 89
all 2121
imp 2122 89
+ 1700 127
= 766 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2123 2129
imp 2130 89
= 112 1
imp 1708 2132
imp 2131 2133
* 1095 766
s 2135
= 169 2136
imp 2137 89
all 2138
imp 2139 89
* 1 2136
+ 2141 17
= 839 2142
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2140 2147
imp 2148 89
= 7 2136
imp 2150 89
all 2151
imp 2152 89
+ 2141 5
= 839 2154
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 2153 2159
imp 2160 89
imp 2161 104
imp 2149 2162
all 2163
= 169 841
imp 2165 89
all 2166
imp 2167 89
+ 847 17
= 846 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2168 2174
imp 2175 89
imp 855 104
imp 2176 2177
all 2178
all 2179
= 1034 462
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 460 2185
imp 2186 89
= 1034 617
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 616 2192
imp 2193 89
imp 2194 104
imp 2187 2195
all 2196
all 2197
all 2198
spec 630 519 997
spec 2199 512 2200
spec 2180 364 2201
spec 2164 17 2202
spec 2134 1 2203
* 6 690
s 2205
= 562 2206
imp 2207 89
all 2208
imp 2209 89
* 1 2206
+ 2211 127
= 766 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2210 2217
imp 2218 89
subst 2219 112 364 997 997
mp 2119 2204 2220
mp 1624 2221 997
refl 17
law 2223
subst 2107 17 1 2222 2224
= 64 59
= 59 69
imp 2227 89
spec 2228 5 997
= 1 69
* 1 17
= 70 2231
spec 66 5 997
spec 2232 1 2233
subst 2230 59 64 2234 2097
mp 2226 2229 2235
intro 2236
subst 2106 1 17 2225 2237
mp 246 997 2238
intro 2239
mp 1861 2102 2240
intro 2241
dne 2242
subst 1855 59 127 1859 2243
intro 2244
mp 1625 997 997
intro 2246
intro 2247
mp 1627 997 2248
intro 2249
dne 2250
mp 1625 2245 2251
intro 2252
mp 1624 997 997
intro 2254
intro 2255
mp 1627 997 2256
intro 2257
dne 2258
mp 1624 2253 2259
intro 2260
mp 1628 997 997
intro 2262
intro 2263
mp 1630 997 2264
intro 2265
dne 2266
mp 1628 2261 2267
intro 2268
mp 1609 997 997
intro 2270
intro 2271
mp 1630 997 2272
intro 2273
dne 2274
mp 1609 2269 2275
intro 2276
mp 1631 2277 997
mp 1850 997 2278
intro 2279
gen 2280
mp 1633 997 2281
intro 2282
dne 2283
mp 1846 997 2284
intro 2285
gen 2286
mp 1636 1842 2287
intro 2288
dne 2289
intro 2290
intro 2291
intro 2292
gen 2293
gen 2294
gen 2295
intro 2296
gen 2297
mp 1466 1586 2298
gen 2299
gen 2300
mp 976 1421 2301
intro 2302
= 1851 17
imp 2304 89
all 2305
imp 2306 89
= 1872 112
imp 2308 89
all 2309
imp 2310 89
* 127 59
= 2312 17
spec 2309 59 997
* 364 69
= 2315 1
* 127 5
* 2317 1
* 364 17
* 2319 5
= 2320 1
= 2320 64
refl 2318
law 2323
subst 2322 2317 112 997 2324
subst 2321 238 17 997 2325
= 1 2320
* 2319 1
* 364 70
= 2328 2329
* 512 5
* 2331 1
* 512 59
= 2332 2333
all 2334
spec 86 127 997
spec 2335 5 2336
spec 2330 1 2337
subst 2327 2318 2312 2338 2324
subst 2316 2318 17 2326 2339
mp 2313 2314 2340
intro 2341
mp 2311 997 2342
intro 2343
gen 2344
mp 241 997 2345
intro 2346
dne 2347
mp 2307 997 2348
intro 2349
gen 2350
mp 241 997 2351
intro 2352
dne 2353
intro 2354
intro 2355
gen 2356
gen 2357
gen 2358
mp 926 2303 2359
intro 2360
= 562 1010
imp 2362 89
all 2363
imp 2364 89
+ 1015 127
= 17 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2365 2371
imp 2372 89
imp 2373 1057
imp 2374 89
imp 2375 89
imp 739 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
* 563 512
s 2385
= 7 2386
imp 2387 89
all 2388
imp 2389 89
* 1 2386
+ 2391 5
= 519 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 2390 2397
imp 2398 89
= 112 59
imp 2400 89
imp 2399 2401
imp 2402 89
imp 2403 89
imp 2384 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 1636 89
* 819 112
s 2414
= 169 2415
imp 2416 89
all 2417
imp 2418 89
* 1 2415
+ 2420 17
= 127 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2419 2426
imp 2427 89
* 1422 112
s 2429
= 776 2430
imp 2431 89
all 2432
imp 2433 89
* 1 2430
+ 2435 69
= 127 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2434 2441
imp 2442 89
imp 2443 89
imp 1624 2444
imp 2445 89
imp 2446 89
imp 2428 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
= 562 561
imp 2455 89
all 2456
imp 2457 89
spec 805 112 997
spec 92 283 997
mp 2458 2459 2460
= 364 59
imp 2462 89
imp 1708 2463
imp 2464 89
imp 2465 89
imp 1693 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
= 562 1930
imp 2475 89
all 2476
imp 2477 89
+ 1935 127
= 17 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 2478 2484
imp 2485 89
imp 2486 1950
imp 2487 89
imp 2488 89
imp 739 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
= 512 59
imp 2498 89
imp 2161 2499
imp 2500 89
imp 2501 89
imp 2497 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
= 364 70
imp 2511 89
imp 1708 2512
imp 2513 89
imp 2514 89
imp 1223 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
spec 2508 5 997
spec 2518 1 997
= 364 732
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 730 2527
imp 2528 89
= 665 1010
imp 2530 89
all 2531
imp 2532 89
+ 1015 112
= 364 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2533 2539
imp 2540 89
= 690 462
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 460 2546
imp 2547 89
= 690 785
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 783 2553
imp 2554 89
imp 2555 89
imp 1043 2556
imp 2557 89
imp 2558 89
imp 2548 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 1027 2567
all 2568
imp 2569 89
imp 2541 2570
imp 2571 89
imp 2572 89
imp 2529 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
spec 1607 112 997
* 51 112
s 2580
= 724 2581
imp 2582 89
all 2583
imp 2584 89
* 1 2581
+ 2586 51
= 127 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2585 2592
imp 2593 89
= 169 1076
imp 2595 89
all 2596
imp 2597 89
+ 1081 17
= 519 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2598 2604
imp 2605 89
* 777 512
s 2607
= 776 2608
imp 2609 89
all 2610
imp 2611 89
* 1 2608
+ 2613 69
= 519 2614
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 2612 2619
imp 2620 89
imp 2621 89
imp 855 2622
imp 2623 89
imp 2624 89
imp 2606 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 838 2633
all 2634
imp 2635 89
imp 2428 2636
imp 2637 89
imp 2638 89
imp 2594 2639
imp 2640 89
spec 2576 17 997
mp 2594 997 997
mp 2428 997 997
* 283 519
s 2645
= 169 2646
imp 2647 89
all 2648
imp 2649 89
* 1 2646
+ 2651 17
= 690 2652
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 2650 2657
imp 2658 89
* 777 519
s 2660
= 776 2661
imp 2662 89
all 2663
imp 2664 89
* 1 2661
+ 2666 69
= 690 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2665 2672
imp 2673 89
imp 2674 89
imp 1043 2675
imp 2676 89
imp 2677 89
imp 2659 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 1656 2686
spec 2687 1 997
+ 519 1
= 2689 1008
imp 2690 89
all 2691
imp 2692 89
+ 690 1
= 2694 5
imp 2695 89
all 2696
imp 2697 89
imp 2698 186
imp 1965 2699
= 665 17
imp 2701 89
all 2702
imp 2703 89
imp 108 1557
imp 2704 2705
all 2706
spec 125 193 997
spec 2707 512 2708
spec 2700 819 2709
mp 838 2710 997
spec 102 512 997
mp 2693 2711 2712
mp 1441 2688 2713
intro 2714
gen 2715
mp 2635 2644 2716
intro 2717
mp 2638 2643 2718
intro 2719
mp 2641 2642 2720
intro 2721
mp 2578 2579 2722
intro 2723
mp 1609 997 2724
= 927 2430
imp 2726 89
all 2727
imp 2728 89
+ 2435 364
= 127 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2729 2735
imp 2736 89
* 1637 127
s 2738
= 1007 2739
imp 2740 89
all 2741
imp 2742 89
* 1 2739
+ 2744 512
= 364 2745
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
imp 2743 2750
imp 2751 89
= 7 2739
imp 2753 89
all 2754
imp 2755 89
+ 2744 5
= 364 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2756 2762
imp 2763 89
= 364 1
imp 2764 2765
imp 2752 2766
s 1095
* 2768 364
s 2769
= 169 2770
imp 2771 89
all 2772
imp 2773 89
* 1 2770
+ 2775 17
= 512 2776
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 2774 2781
imp 2782 89
= 7 2770
imp 2784 89
all 2785
imp 2786 89
+ 2775 5
= 512 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2787 2793
imp 2794 89
imp 2795 104
imp 2783 2796
all 2797
imp 1089 104
imp 2606 2799
all 2800
all 2801
= 690 617
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 616 2807
imp 2808 89
imp 2809 104
imp 2548 2810
all 2811
all 2812
all 2813
spec 630 112 997
spec 2814 17 2815
spec 2802 563 2816
spec 2798 127 2817
spec 2767 59 2818
mp 2737 2819 997
mp 2443 2820 997
mp 1625 2254 2821
intro 2822
mp 1628 2725 2823
intro 2824
mp 1631 2522 2825
intro 2826
mp 2520 2521 2827
intro 2828
intro 2829
mp 2443 997 997
intro 2831
intro 2832
mp 2445 997 2833
intro 2834
dne 2835
mp 2443 2830 2836
intro 2837
mp 2445 997 2256
intro 2839
dne 2840
mp 1624 2838 2841
intro 2842
mp 2446 997 997
intro 2844
intro 2845
mp 2448 997 2846
intro 2847
dne 2848
mp 2446 2843 2849
intro 2850
intro 2644
intro 2852
mp 2448 997 2853
intro 2854
dne 2855
mp 2428 2851 2856
intro 2857
mp 2449 2858 997
mp 2510 997 2859
intro 2860
gen 2861
mp 2451 997 2862
intro 2863
dne 2864
mp 2474 997 2865
intro 2866
gen 2867
mp 2454 2461 2868
intro 2869
dne 2870
intro 2871
mp 806 997 997
intro 2873
intro 2874
mp 808 997 2875
intro 2876
dne 2877
mp 806 2872 2878
intro 2879
mp 755 997 997
intro 2881
intro 2882
mp 808 997 2883
intro 2884
dne 2885
mp 755 2880 2886
intro 2887
mp 809 997 997
intro 2889
intro 2890
mp 811 997 2891
intro 2892
dne 2893
mp 809 2888 2894
intro 2895
mp 739 997 997
intro 2897
intro 2898
mp 811 997 2899
intro 2900
dne 2901
mp 739 2896 2902
intro 2903
mp 812 2904 997
mp 2413 997 2905
intro 2906
gen 2907
mp 814 997 2908
intro 2909
dne 2910
mp 2412 997 2911
intro 2912
gen 2913
mp 817 997 2914
intro 2915
dne 2916
intro 2917
gen 2918
gen 2919
gen 2920
gen 2921
mp 913 2361 2922
intro 2923
= 5 0
= 17 1
spec 49 1 997
* 0 5
= 1 2928
refl 48
law 2930
subst 2929 48 5 997 2931
subst 2926 48 0 2927 2932
mp 2925 997 2933
intro 2934
gen 2935
mp 719 997 2936
intro 2937
dne 2938
intro 2939
gen 2940
mp 722 2924 2941
intro 2942
imp 363 268
imp 229 2944
all 2945
+ 364 17
+ 2947 1
= 2948 5
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 2946 2953
imp 2954 89
imp 2955 89
imp 229 2956
imp 2957 89
imp 2958 89
all 2959
+ 512 112
+ 2961 1
= 2962 5
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 271 2967
imp 2968 89
imp 2969 89
imp 229 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
spec 281 113 997
spec 2975 5 2976
* 563 5
s 2978
= 562 2979
imp 2980 89
all 2981
imp 2982 89
* 1 2979
+ 2984 127
= 17 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 2983 2990
imp 2991 89
imp 1242 325
imp 1227 2993
all 2994
all 2995
imp 2996 89
imp 2992 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 699 650
imp 683 3006
all 3007
all 3008
imp 3009 89
all 3010
= 8 364
imp 3012 89
all 3013
imp 3014 89
imp 3015 268
imp 229 3016
all 3017
+ 512 1
= 3019 5
imp 3020 89
all 3021
imp 3022 89
imp 1242 650
imp 1227 3024
all 3025
all 3026
imp 3027 89
all 3028
imp 3029 89
imp 3023 3030
imp 3018 3031
imp 229 3032
= 2689 5
imp 3034 89
all 3035
imp 3036 89
imp 1304 650
imp 511 3038
all 3039
all 3040
imp 3041 89
all 3042
imp 3043 89
imp 3037 3044
imp 271 3045
imp 229 3046
all 3047
= 846 521
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 518 3053
imp 3054 89
imp 3055 650
imp 511 3056
all 3057
all 3058
imp 3059 89
all 3060
imp 3061 89
imp 2698 3062
imp 271 3063
imp 229 3064
all 3065
all 3066
spec 663 127 997
spec 3067 112 3068
spec 3048 17 3069
spec 3033 1 3070
mp 229 3071 997
mp 2946 3072 997
= 2062 2947
imp 3074 89
all 3075
imp 3076 89
= 3019 2961
imp 3078 89
all 3079
imp 3080 89
imp 2966 3023
imp 3081 3082
= 2689 17
imp 3084 89
all 3085
imp 3086 89
imp 108 3037
imp 3087 3088
all 3089
+ 127 5
spec 125 127 997
spec 3090 3091 3092
spec 3083 1 3093
= 3091 3091
spec 3075 5 997
refl 3091
law 3097
mp 3095 3096 3098
intro 3099
mp 3077 3094 3100
mp 2952 3101 997
mp 2066 3073 3102
imp 1304 325
imp 1965 3104
all 3105
all 3106
imp 3107 89
imp 939 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
* 563 112
s 3117
= 562 3118
imp 3119 89
all 3120
imp 3121 89
* 1 3118
+ 3123 127
= 5 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 3122 3129
imp 3130 89
= 127 960
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
imp 958 3136
imp 3137 89
= 112 960
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 958 3143
imp 3144 89
imp 3138 3145
imp 1227 3146
all 3147
all 3148
imp 3149 89
imp 3131 3150
imp 3151 89
imp 3152 89
all 3153
imp 3015 416
imp 229 3155
all 3156
= 8 512
imp 3158 89
all 3159
imp 3160 89
imp 3161 497
imp 229 3162
all 3163
* 819 127
s 3165
= 169 3166
imp 3167 89
all 3168
imp 3169 89
* 1 3166
+ 3171 17
= 5 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3170 3177
imp 3178 89
= 364 521
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 518 3184
imp 3185 89
imp 3186 535
imp 1965 3187
all 3188
all 3189
imp 3190 89
imp 3179 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 264 3196
imp 3164 3197
imp 493 3198
imp 264 368
imp 229 3200
all 3201
= 169 384
imp 3203 89
all 3204
imp 3205 89
* 1 384
+ 3207 17
= 5 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 3206 3213
imp 3214 89
= 512 692
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 689 3220
imp 3221 89
= 112 692
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
imp 689 3227
imp 3228 89
imp 3222 3229
imp 511 3230
all 3231
all 3232
imp 3233 89
imp 3215 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 363 3239
imp 3202 3240
imp 359 3241
all 3242
spec 551 1 997
spec 550 5 3244
spec 3243 112 3245
spec 3199 17 3246
mp 225 3247 997
mp 3157 3248 997
= 2962 17
imp 3250 89
all 3251
imp 3252 89
= 113 2961
imp 3254 89
all 3255
imp 3256 89
+ 519 127
= 128 3258
imp 3259 89
all 3260
imp 3261 89
+ 3258 1
= 3263 5
imp 3264 89
all 3265
imp 3266 89
imp 3267 635
imp 3262 3268
= 2062 17
imp 3270 89
all 3271
imp 3272 89
imp 108 2066
imp 3273 3274
all 3275
spec 125 17 997
spec 3276 2947 3277
spec 3269 5 3278
+ 17 364
= 3280 2947
spec 3255 364 997
+ 1 112
= 113 3283
spec 15 17 997
spec 3284 364 3285
mp 3281 3282 3286
intro 3287
mp 3257 3279 3288
mp 3253 3289 997
mp 117 3249 3290
imp 2048 325
imp 2033 3292
all 3293
all 3294
imp 3295 89
imp 1023 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
spec 3302 1 997
imp 1242 3145
imp 1227 3306
all 3307
all 3308
imp 3309 89
imp 3131 3310
imp 3311 89
spec 3111 17 997
mp 3131 997 997
= 665 690
imp 3315 89
all 3316
imp 3317 89
= 364 1082
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 1080 3323
imp 3324 89
= 127 1082
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 1080 3330
imp 3331 89
imp 3325 3332
imp 3318 3333
= 364 692
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 689 3339
imp 3340 89
imp 3222 3341
imp 2033 3342
all 3343
spec 3344 5 997
spec 3334 1 3345
mp 1227 3346 997
imp 1497 3325
imp 3318 3348
imp 2048 3222
imp 2033 3350
all 3351
spec 3352 5 997
spec 3349 1 3353
mp 1227 3354 997
mp 1242 3355 997
mp 3138 3347 3356
intro 3357
intro 3358
gen 3359
gen 3360
mp 3309 3314 3361
intro 3362
mp 3312 3313 3363
intro 3364
mp 3113 3305 3365
intro 3366
intro 3367
mp 3149 997 997
intro 3369
intro 3370
mp 3151 997 3371
intro 3372
dne 3373
mp 3149 3368 3374
intro 3375
intro 3314
intro 3377
mp 3151 997 3378
intro 3379
dne 3380
mp 3131 3376 3381
intro 3382
mp 3152 3383 997
mp 3304 997 3384
intro 3385
gen 3386
mp 3154 3291 3387
intro 3388
dne 3389
mp 3116 997 3390
intro 3391
gen 3392
mp 3011 3103 3393
intro 3394
dne 3395
intro 3396
mp 2952 997 997
intro 3398
intro 3399
mp 2954 997 3400
intro 3401
dne 3402
mp 2952 3397 3403
intro 3404
mp 2946 997 997
intro 3406
intro 3407
mp 2954 997 3408
intro 3409
dne 3410
mp 2946 3405 3411
intro 3412
mp 2955 997 997
intro 3414
intro 3415
mp 2957 997 3416
intro 3417
dne 3418
mp 2955 3413 3419
intro 3420
mp 229 997 997
intro 3422
intro 3423
mp 2957 997 3424
intro 3425
dne 3426
mp 229 3421 3427
intro 3428
mp 2958 3429 997
mp 3005 997 3430
intro 3431
gen 3432
mp 2960 2977 3433
intro 3434
dne 3435
gen 3436
gen 3437
gen 3438
gen 3439
mp 716 2943 3440
intro 3441
imp 699 3145
imp 954 3443
all 3444
all 3445
imp 3446 89
all 3447
imp 3448 89
imp 264 3449
all 3450
= 25 17
imp 3452 89
all 3453
imp 3454 89
spec 3450 5 997
spec 92 5 997
mp 3455 3456 3457
intro 3458
imp 1459 3443
all 3460
all 3461
imp 3462 89
all 3463
imp 3464 89
imp 423 3465
imp 3450 3466
all 3467
imp 1526 651
all 3469
all 3470
imp 3471 89
all 3472
imp 3473 89
imp 1549 3474
ind 3450
= 0 318
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 307 3481
imp 3482 89
imp 967 3483
imp 1526 3484
all 3485
all 3486
spec 3472 0 997
gen 1581
gen 3489
mp 3487 3488 3490
intro 3491
intro 3492
mp 3475 3476 3493
mp 264 997 997
= 169 563
imp 3496 89
all 3497
imp 3498 89
imp 1242 535
imp 3499 3500
all 3501
all 3502
imp 3503 89
all 3504
imp 3505 89
imp 1089 89
all 3507
imp 699 89
all 3509
imp 3510 89
= 766 318
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 307 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
all 3521
spec 335 364 997
spec 3522 127 3523
spec 3511 5 3524
= 169 819
imp 3526 89
all 3527
imp 3528 89
imp 1304 3229
imp 3529 3530
all 3531
all 3532
imp 3533 89
all 3534
imp 3535 89
= 169 882
imp 3537 89
all 3538
imp 3539 89
+ 887 17
= 5 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3540 3546
imp 3547 89
imp 3341 3229
imp 683 3549
all 3550
all 3551
imp 3552 89
imp 3548 3553
imp 3554 89
imp 3555 89
all 3556
= 216 364
imp 3558 89
all 3559
imp 3560 89
= 59 512
imp 3562 89
all 3563
imp 3564 89
imp 3015 3565
imp 229 3566
all 3567
= 169 2386
imp 3569 89
all 3570
imp 3571 89
+ 2391 17
= 5 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 3572 3578
imp 3579 89
= 512 1235
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 1233 3585
imp 3586 89
= 112 1235
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 1233 3592
imp 3593 89
imp 3587 3594
imp 1227 3595
all 3596
all 3597
imp 3598 89
imp 3580 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3015 3604
imp 3568 3605
imp 3561 3606
= 216 512
imp 3608 89
all 3609
imp 3610 89
= 59 519
imp 3612 89
all 3613
imp 3614 89
imp 264 3615
imp 229 3616
all 3617
= 5 2652
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 2650 3623
imp 3624 89
= 519 1297
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
imp 1295 3630
imp 3631 89
= 112 1297
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 1295 3637
imp 3638 89
imp 3632 3639
imp 511 3640
all 3641
all 3642
imp 3643 89
imp 3625 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3161 3649
imp 3618 3650
imp 3611 3651
all 3652
= 690 521
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
imp 518 3658
imp 3659 89
imp 3660 535
imp 511 3661
all 3662
all 3663
imp 3664 89
imp 507 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 264 3670
imp 500 3671
imp 493 3672
all 3673
all 3674
spec 551 5 997
spec 3675 112 3676
spec 3653 17 3677
spec 3607 1 3678
mp 359 3679 997
= 8 519
imp 3681 89
all 3682
imp 3683 89
imp 3684 3565
imp 229 3685
spec 3686 1 997
mp 229 3687 997
= 25 364
imp 3689 89
all 3690
imp 3691 89
imp 2066 108
imp 3692 3693
spec 125 1 997
spec 124 112 3695
spec 3694 364 3696
mp 363 3697 997
mp 2061 3698 997
mp 3161 3688 3699
intro 3700
intro 3701
gen 3702
mp 371 3680 3703
= 2689 127
imp 3705 89
all 3706
imp 3707 89
= 25 690
imp 3709 89
all 3710
imp 3711 89
imp 2698 108
imp 3712 3713
spec 124 512 3695
spec 3714 112 3715
= 7 1888
imp 3717 89
all 3718
imp 3719 89
+ 1893 5
= 690 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3720 3726
imp 3727 89
= 8 690
imp 3729 89
all 3730
imp 3731 89
imp 3728 3732
= 8 766
imp 3734 89
all 3735
imp 3736 89
imp 1242 3737
all 3738
= 839 318
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 307 3744
imp 3745 89
= 8 839
imp 3747 89
all 3748
imp 3749 89
imp 3746 3750
all 3751
all 3752
spec 556 512 997
spec 3753 364 3754
spec 3739 17 3755
spec 3733 1 3756
mp 1089 3757 997
mp 3684 3716 3758
mp 3708 3759 997
mp 363 3704 3760
= 169 1008
imp 3762 89
all 3763
imp 3764 89
imp 2048 3594
imp 3765 3766
all 3767
all 3768
imp 3769 89
all 3770
imp 3771 89
spec 3770 1 997
= 5 364
imp 3774 89
= 665 519
imp 3776 89
all 3777
imp 3778 89
= 512 768
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
imp 765 3784
imp 3785 89
= 127 768
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
imp 765 3791
imp 3792 89
imp 3786 3793
imp 3779 3794
= 364 1297
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 1295 3800
imp 3801 89
imp 3632 3802
imp 1965 3803
all 3804
spec 3805 5 997
spec 3795 1 3806
mp 683 3807 997
imp 855 3786
imp 3779 3809
* 168 846
s 3811
= 7 3812
imp 3813 89
all 3814
imp 3815 89
* 1 3812
+ 3817 5
= 1034 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3816 3823
imp 3824 89
imp 3825 3632
imp 1965 3826
all 3827
spec 3828 5 997
spec 3810 1 3829
mp 683 3830 997
mp 1304 3831 997
mp 3341 3808 3832
intro 3833
= 25 512
imp 3835 89
all 3836
imp 3837 89
imp 2926 89
imp 3839 1557
imp 121 3840
spec 210 5 997
spec 3841 364 3842
= 665 6
imp 3844 89
all 3845
imp 3846 89
imp 3847 121
spec 252 5 997
spec 3848 364 3849
mp 3529 3850 997
mp 3838 3843 3851
mp 3775 3852 997
mp 683 3834 3853
mp 3229 997 3854
intro 3855
= 169 2206
imp 3857 89
all 3858
imp 3859 89
+ 2211 17
= 127 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3860 3866
imp 3867 89
= 1 17
refl 5
law 3870
subst 3869 5 364 997 3871
* 819 766
s 3873
= 7 3874
imp 3875 89
all 3876
imp 3877 89
* 1 3874
+ 3879 5
= 839 3880
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 3878 3885
imp 3886 89
= 127 1701
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 1699 3892
imp 3893 89
= 562 3874
imp 3895 89
all 3896
imp 3897 89
+ 3879 127
= 839 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 3898 3904
imp 3905 89
* 1008 839
s 3907
= 927 3908
imp 3909 89
all 3910
imp 3911 89
* 1 3908
+ 3913 364
= 846 3914
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 3912 3919
imp 3920 89
= 7 3908
imp 3922 89
all 3923
imp 3924 89
+ 3913 5
= 846 3926
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
imp 3925 3931
imp 3932 89
imp 3933 2067
imp 3921 3934
* 1095 846
s 3936
= 169 3937
imp 3938 89
all 3939
imp 3940 89
* 1 3937
+ 3942 17
= 1034 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3941 3948
imp 3949 89
= 7 3937
imp 3951 89
all 3952
imp 3953 89
+ 3942 5
= 1034 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 3954 3960
imp 3961 89
imp 3962 104
imp 3950 3963
all 3964
= 169 1116
imp 3966 89
all 3967
imp 3968 89
+ 1122 17
= 1121 3970
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 3969 3975
imp 3976 89
imp 1130 104
imp 3977 3978
all 3979
all 3980
= 1189 462
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 460 3986
imp 3987 89
= 1189 617
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 616 3993
imp 3994 89
imp 3995 104
imp 3988 3996
all 3997
all 3998
all 3999
spec 630 766 997
spec 4000 690 4001
spec 3981 364 4002
spec 3965 112 4003
spec 3935 1 4004
mp 3906 4005 997
mp 3887 4006 997
subst 3894 112 1 4007 997
intro 4008
* 6 839
s 4010
= 169 4011
imp 4012 89
all 4013
imp 4014 89
* 1 4011
+ 4016 17
= 846 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 4015 4022
imp 4023 89
= 1 512
refl 364
law 4026
subst 4025 364 5 3872 4027
subst 4024 5 364 4028 997
mp 3887 4009 4029
subst 3868 364 5 3872 4030
mp 3229 997 4031
intro 4032
mp 3775 3856 4033
intro 4034
dne 4035
intro 4036
intro 4037
gen 4038
gen 4039
mp 3533 3773 4040
intro 4041
intro 4042
mp 3552 997 997
intro 4044
intro 4045
mp 3554 997 4046
intro 4047
dne 4048
mp 3552 4043 4049
intro 4050
mp 3548 997 997
intro 4052
intro 4053
mp 3554 997 4054
intro 4055
dne 4056
mp 3548 4051 4057
intro 4058
mp 3555 4059 997
mp 3772 997 4060
intro 4061
gen 4062
mp 3557 3761 4063
intro 4064
dne 4065
mp 3536 997 4066
intro 4067
gen 4068
mp 3508 3525 4069
intro 4070
dne 4071
mp 3506 997 4072
intro 4073
gen 4074
mp 3448 3495 4075
intro 4076
dne 4077
intro 4078
= 25 168
imp 4080 89
all 4081
imp 4082 89
imp 186 108
imp 4083 4084
spec 124 193 3695
spec 4085 17 4086
spec 102 1 997
mp 102 4087 4088
mp 423 4089 997
mp 264 4079 4090
intro 4091
intro 4092
gen 4093
mp 3468 3494 4094
mp 3451 3459 4095
intro 4096
intro 4097
intro 4098
gen 4099
gen 4100
gen 4101
gen 4102
mp 664 3442 4103
intro 4104
+ 470 5
= 4106 364
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 616 4111
imp 4112 89
+ 470 17
= 4114 364
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 460 4119
imp 4120 89
= 665 882
imp 4122 89
all 4123
imp 4124 89
* 882 1
+ 4126 112
= 4127 512
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4125 4132
imp 4133 89
+ 4126 5
= 4135 512
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
imp 886 4140
imp 4141 89
imp 4142 2926
imp 4134 4143
* 2386 1
+ 4145 17
= 4146 519
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 3572 4151
imp 4152 89
+ 4145 5
= 4154 519
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 2390 4159
imp 4160 89
imp 4161 104
imp 4153 4162
all 4163
= 587 690
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 586 4169
imp 4170 89
= 289 690
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 287 4176
imp 4177 89
imp 4178 104
imp 4171 4179
all 4180
all 4181
spec 606 127 997
spec 4182 302 4183
spec 4164 5 4184
spec 4144 1 4185
imp 895 4142
* 514 1
+ 4188 5
= 4189 519
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
imp 518 4194
imp 4195 89
imp 528 4196
all 4197
= 690 318
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 307 4203
imp 4204 89
= 309 690
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 307 4210
imp 4211 89
imp 4205 4212
all 4213
all 4214
spec 611 127 997
spec 4215 112 4216
spec 4198 17 4217
spec 4187 5 4218
mp 469 4219 997
mp 4121 4186 4220
spec 4187 1 4218
mp 624 4222 997
mp 4113 4221 4223
intro 4224
intro 4225
gen 4226
gen 4227
gen 4228
gen 4229
gen 4230
mp 631 4105 4231
intro 4232
mp 307 997 997
intro 4234
intro 4235
mp 324 997 4236
intro 4237
dne 4238
mp 307 997 4239
mp 322 997 997
intro 4241
intro 4242
mp 324 997 4243
intro 4244
dne 4245
spec 4116 1 997
* 428 5
+ 4248 17
= 4249 1
subst 1856 127 318 997 1858
= 4249 42
= 470 461
spec 66 303 997
spec 4253 1 4254
refl 309
law 4256
subst 4252 308 317 4255 4257
subst 4250 318 127 4251 4258
mp 310 4247 4259
intro 4260
mp 4118 997 4261
intro 4262
gen 4263
mp 321 4246 4264
intro 4265
dne 4266
mp 313 4240 4267
intro 4268
intro 4269
gen 4270
gen 4271
gen 4272
gen 4273
mp 612 4233 4274
intro 4275
imp 573 89
all 4277
= 112 17
+ 568 17
= 569 4280
+ 1 127
= 4282 3283
= 127 112
imp 4283 4284
+ 1 364
= 4286 13
= 364 5
imp 4287 4288
all 4289
spec 46 112 997
spec 4290 17 4291
spec 4285 568 4292
* 563 17
+ 4294 127
= 4295 1
= 512 1
* 563 1
+ 4298 112
+ 4294 112
= 4299 4300
= 1 5
imp 264 2926
imp 121 4303
spec 214 5 997
spec 4304 1 4305
= 665 563
imp 4307 89
all 4308
imp 4309 89
+ 2978 112
= 4311 512
+ 4298 127
= 4313 512
imp 4314 204
imp 4312 4315
imp 2080 4316
= 927 1008
imp 4318 89
all 4319
imp 4320 89
+ 820 127
= 4322 519
* 819 1
+ 4324 364
= 4325 519
imp 4326 204
imp 4323 4327
imp 4321 4328
all 4329
= 1007 1095
imp 4331 89
all 4332
imp 4333 89
+ 1009 364
= 4335 690
* 1008 1
+ 4337 17
= 4338 690
imp 4339 204
imp 4336 4340
imp 4334 4341
all 4342
all 4343
= 562 1163
imp 4345 89
all 4346
imp 4347 89
+ 1096 112
= 4349 766
* 1095 1
+ 4351 17
= 4352 766
imp 4353 204
imp 4350 4354
imp 4348 4355
all 4356
all 4357
all 4358
= 569 839
= 572 839
imp 4361 204
imp 4360 4362
imp 567 4363
all 4364
all 4365
all 4366
all 4367
spec 581 364 997
spec 4368 127 4369
spec 4359 17 4370
spec 4344 112 4371
spec 4330 1 4372
spec 4317 5 4373
mp 4310 4374 997
mp 573 4375 997
mp 570 4376 997
mp 108 4306 4377
= 927 819
imp 4379 89
all 4380
imp 4381 89
= 4295 512
= 4299 512
imp 4384 264
imp 4383 4385
imp 4382 4386
= 1007 1008
imp 4388 89
all 4389
imp 4390 89
+ 820 364
= 4392 519
+ 4324 127
= 4394 519
imp 4395 204
imp 4393 4396
imp 4391 4397
all 4398
= 1094 1095
imp 4400 89
all 4401
imp 4402 89
+ 1009 512
= 4404 690
imp 4405 4340
imp 4403 4406
all 4407
all 4408
spec 4359 112 4370
spec 4409 17 4410
spec 4399 5 4411
spec 4387 1 4412
mp 567 4413 997
mp 570 4414 997
mp 573 4415 997
mp 204 4378 4416
subst 3869 5 1 4417 3871
refl 1
law 4419
subst 4302 1 5 4418 4420
refl 4280
law 4422
subst 4301 5 1 4421 4423
= 1 4311
refl 572
law 4426
subst 4425 572 364 997 4427
subst 4297 572 4280 4424 4428
subst 4296 364 4280 4429 997
mp 4281 4293 4430
mp 4279 997 4431
intro 4432
gen 4433
mp 4278 997 4434
intro 4435
dne 4436
mp 37 997 4437
intro 4438
gen 4439
mp 590 997 4440
intro 4441
dne 4442
intro 4443
mp 598 997 997
intro 4445
intro 4446
mp 600 997 4447
intro 4448
dne 4449
mp 598 4444 4450
intro 4451
mp 287 997 997
intro 4453
intro 4454
mp 600 997 4455
intro 4456
dne 4457
mp 287 4452 4458
intro 4459
mp 601 4460 997
intro 4461
mp 591 997 997
intro 4463
intro 4464
mp 593 997 4465
intro 4466
dne 4467
mp 591 4462 4468
intro 4469
mp 586 997 997
intro 4471
intro 4472
mp 593 997 4473
intro 4474
dne 4475
mp 586 4470 4476
intro 4477
mp 594 4478 997
intro 4479
intro 4480
gen 4481
gen 4482
gen 4483
gen 4484
mp 607 4276 4485
intro 4486
s 4295
+ 4488 1
= 4489 4295
imp 4490 89
all 4491
imp 4492 89
spec 181 569 997
+ 4311 1
= 4495 4295
imp 4496 89
all 4497
imp 4498 89
= 4489 4311
imp 4500 89
all 4501
imp 4502 89
+ 2414 364
s 4504
+ 4505 1
* 819 17
+ 4507 127
= 4506 4508
imp 4509 89
all 4510
imp 4511 89
+ 4508 1
= 4513 5
imp 4514 89
all 4515
imp 4516 89
= 4506 5
imp 4518 89
all 4519
imp 4520 89
imp 4517 4521
imp 4512 4522
* 1008 127
+ 4524 512
s 4525
+ 4526 1
= 4527 17
imp 4528 89
all 4529
imp 4530 89
= 4527 5
imp 4532 89
all 4533
imp 4534 89
imp 108 4535
imp 4531 4536
all 4537
s 569
spec 125 4539 997
spec 4538 572 4540
spec 4523 569 4541
+ 4294 563
+ 4543 1
= 4544 4311
imp 4545 89
all 4546
imp 4547 89
= 4489 4543
imp 4549 89
all 4550
imp 4551 89
+ 2414 819
= 4506 4553
imp 4554 89
all 4555
imp 4556 89
+ 4553 1
= 4558 5
imp 4559 89
all 4560
imp 4561 89
imp 4562 4521
imp 4557 4563
+ 568 561
spec 4538 4565 4540
spec 4564 572 4566
+ 4294 561
+ 4568 1
= 4569 4543
imp 4570 89
all 4571
imp 4572 89
= 4489 4568
imp 4574 89
all 4575
imp 4576 89
+ 2414 563
= 4506 4578
imp 4579 89
all 4580
imp 4581 89
+ 4578 1
= 4583 5
imp 4584 89
all 4585
imp 4586 89
imp 4587 4521
imp 4582 4588
+ 568 283
spec 4538 4590 4540
spec 4589 4565 4591
= 4539 4590
= 4488 1
imp 4594 4521
spec 110 4539 997
spec 4595 4590 4596
= 1 4568
addS 568 112
law 4599
refl 4590
law 4601
subst 4598 4590 4539 4600 4602
mp 4593 4597 4603
mp 4577 4592 4604
+ 4294 1
= 4606 4294
imp 4607 89
all 4608
imp 4609 89
+ 2414 1
= 4611 2414
imp 4612 89
all 4613
imp 4614 89
+ 2414 5
= 4583 4616
imp 4617 89
all 4618
imp 4619 89
imp 2072 4620
imp 4615 4621
+ 4524 1
= 4623 4524
imp 4624 89
all 4625
imp 4626 89
+ 4524 17
+ 4628 1
+ 4524 5
= 4629 4630
imp 4631 89
all 4632
imp 4633 89
imp 108 4634
imp 4627 4635
all 4636
* 1095 364
+ 4638 1
= 4639 112
imp 4640 89
all 4641
imp 4642 89
+ 4638 17
+ 4644 1
= 4645 135
imp 4646 89
all 4647
imp 4648 89
imp 108 4649
imp 4643 4650
all 4651
all 4652
spec 144 568 997
spec 4653 568 4654
spec 4637 283 4655
spec 4622 561 4656
spec 92 568 997
mp 4610 4657 4658
mp 567 4659 997
mp 4573 4605 4660
mp 4552 4567 4661
+ 2978 1
= 4663 4311
imp 4664 89
all 4665
imp 4666 89
= 4544 2978
imp 4668 89
all 4669
imp 4670 89
= 4558 4507
imp 4672 89
all 4673
imp 4674 89
+ 4507 1
= 4676 5
imp 4677 89
all 4678
imp 4679 89
imp 4680 4562
imp 4675 4681
+ 4524 1008
+ 4683 1
= 4684 17
imp 4685 89
all 4686
imp 4687 89
= 4684 5
imp 4689 89
all 4690
imp 4691 89
imp 108 4692
imp 4688 4693
all 4694
spec 125 4565 997
spec 4695 571 4696
spec 4682 572 4697
* 563 168
+ 4699 1
= 4700 2978
imp 4701 89
all 4702
imp 4703 89
= 4544 4699
imp 4705 89
all 4706
imp 4707 89
* 819 283
= 4558 4709
imp 4710 89
all 4711
imp 4712 89
+ 4709 1
= 4714 5
imp 4715 89
all 4716
imp 4717 89
imp 4718 4562
imp 4713 4719
* 561 6
spec 4695 4721 4696
spec 4720 571 4722
= 4565 4721
= 4543 1
imp 4725 4562
spec 110 4565 997
spec 4726 4721 4727
= 1 4699
mulS 561 5
law 4730
refl 4721
law 4732
subst 4729 4721 4565 4731 4733
mp 4724 4728 4734
mp 4708 4723 4735
= 927 563
imp 4737 89
all 4738
imp 4739 89
= 1007 819
imp 4741 89
all 4742
imp 4743 89
= 4714 820
imp 4745 89
all 4746
imp 4747 89
imp 1557 4748
imp 4744 4749
= 1094 1008
imp 4751 89
all 4752
imp 4753 89
* 1008 17
+ 4755 1
= 4756 1009
imp 4757 89
all 4758
imp 4759 89
imp 108 4760
imp 4754 4761
all 4762
+ 1095 1
= 4764 112
imp 4765 89
all 4766
imp 4767 89
* 1095 17
+ 4769 1
= 4770 148
imp 4771 89
all 4772
imp 4773 89
imp 108 4774
imp 4768 4775
all 4776
all 4777
spec 157 561 997
spec 4778 561 4779
spec 4763 6 4780
spec 4750 1 4781
spec 92 561 997
mp 4740 4782 4783
mp 186 4784 997
mp 4704 4736 4785
mp 4671 4698 4786
= 572 572
spec 4665 17 997
mp 4788 4789 4427
intro 4790
mp 4667 4787 4791
mp 4548 4662 4792
mp 4503 4542 4793
= 572 569
= 4311 1
imp 4796 4517
spec 110 572 997
spec 4797 569 4798
= 1 4295
refl 569
law 4801
subst 4800 569 364 997 4802
subst 4796 364 569 4803 997
mp 4795 4799 4804
mp 4499 4794 4805
mp 4493 4494 4806
intro 4807
imp 204 89
spec 559 1 997
spec 558 5 4810
mp 4809 4811 997
mp 186 4808 4812
intro 4813
dne 4814
intro 4815
intro 4816
intro 4817
gen 4818
gen 4819
gen 4820
gen 4821
gen 4822
gen 4823
mp 582 4487 4824
intro 4825
imp 4302 89
spec 210 1 997
spec 209 5 4828
imp 272 264
spec 206 5 997
spec 4830 1 4831
mp 200 4832 997
mp 204 4829 4833
imp 2926 121
spec 110 5 997
spec 4835 1 4836
subst 4302 1 5 997 4420
mp 104 4837 4838
mp 108 997 4839
intro 4840
mp 4827 4834 4841
intro 4842
gen 4843
gen 4844
mp 560 4826 4845
intro 4846
+ 5 317
= 4848 127
spec 3690 317 997
* 5 428
+ 17 4851
= 4852 1
= 25 42
spec 15 5 997
spec 4854 317 4855
subst 4853 318 127 4251 4856
mp 4849 4850 4857
intro 4858
mp 3692 997 4859
intro 4860
gen 4861
mp 321 4246 4862
intro 4863
dne 4864
intro 4865
gen 4866
gen 4867
gen 4868
gen 4869
mp 557 4847 4870
intro 4871
= 7 127
imp 4873 89
all 4874
imp 4875 89
* 6 364
s 4877
* 4878 1
* 882 17
s 4880
= 4879 4881
imp 4882 89
all 4883
imp 4884 89
imp 4876 4885
all 4886
imp 4887 89
all 4888
imp 204 368
imp 229 4890
all 4891
* 6 512
s 4893
* 4894 1
* 1076 17
s 4896
= 4895 4897
imp 4898 89
all 4899
imp 4900 89
imp 423 4901
all 4902
imp 4903 89
all 4904
imp 4905 89
imp 4892 4906
imp 359 4907
spec 442 17 997
spec 4908 5 4909
mp 493 4910 997
mp 500 4911 997
+ 887 112
= 5 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 4125 4918
imp 4919 89
imp 699 3229
imp 683 4921
all 4922
all 4923
imp 4924 89
imp 4920 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
s 4248
* 427 364
+ 4932 17
* 4931 4933
+ 364 4934
= 4935 462
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 460 4940
imp 4941 89
* 2386 112
s 4943
* 2385 519
+ 4945 127
* 4944 4946
+ 519 4947
= 4948 521
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 518 4953
imp 4954 89
imp 528 4955
imp 511 4956
all 4957
all 4958
imp 4959 89
imp 4942 4960
imp 4961 89
s 308
* 302 127
+ 4964 5
* 4963 4965
+ 127 4966
spec 4928 4967 997
= 25 427
imp 4969 89
all 4970
imp 4971 89
imp 121 3847
spec 175 5 997
spec 4973 302 4974
= 128 427
imp 4976 89
all 4977
imp 4978 89
= 25 127
imp 4980 89
all 4981
imp 4982 89
= 113 364
imp 4984 89
all 4985
imp 4986 89
imp 2066 121
imp 4987 4988
= 128 17
imp 4990 89
all 4991
imp 4992 89
imp 108 635
imp 4993 4994
all 4995
spec 125 5 997
spec 4996 112 4997
spec 4989 302 4998
mp 4983 4999 997
* 51 127
+ 5001 1
= 5002 427
imp 5003 89
all 5004
imp 5005 89
= 128 5001
imp 5007 89
all 5008
imp 5009 89
* 51 364
= 2062 5011
imp 5012 89
all 5013
imp 5014 89
+ 5011 1
= 5016 5
imp 5017 89
all 5018
imp 5019 89
imp 5020 2066
imp 5015 5021
= 3019 17
imp 5023 89
all 5024
imp 5025 89
imp 108 3023
imp 5026 5027
all 5028
spec 125 112 997
spec 5029 2580 5030
spec 5022 302 5031
= 112 2580
imp 2067 2066
spec 110 112 997
spec 5034 2580 5035
= 1 5001
spec 56 112 997
refl 2580
law 5039
subst 5037 2580 112 5038 5040
mp 5033 5036 5041
mp 5010 5032 5042
= 128 127
imp 5044 89
all 5045
imp 5046 89
= 216 283
imp 5048 89
all 5049
imp 5050 89
= 216 561
imp 5052 89
all 5053
imp 5054 89
= 5016 568
imp 5056 89
all 5057
imp 5058 89
imp 2066 5059
imp 5055 5060
= 216 563
imp 5062 89
all 5063
imp 5064 89
* 51 17
+ 5066 1
= 5067 2978
imp 5068 89
all 5069
imp 5070 89
imp 108 5071
imp 5065 5072
all 5073
= 5067 148
imp 5075 89
all 5076
imp 5077 89
imp 108 5078
imp 493 5079
all 5080
all 5081
spec 157 51 997
spec 5082 168 5083
spec 5074 112 5084
spec 5061 112 5085
spec 220 17 997
mp 5051 5086 5087
spec 92 112 997
mp 5047 5088 5089
mp 5006 5043 5090
mp 4979 5000 5091
mp 4972 4975 5092
mp 460 997 5093
* 1 4965
+ 5095 127
* 5096 303
+ 5097 5
= 4967 5098
spec 4937 5096 997
s 470
* 5101 4933
+ 364 5102
* 1 4933
+ 5104 364
* 5105 428
+ 5106 17
= 5103 5107
s 4126
* 881 512
+ 5110 5
* 5109 5111
+ 512 5112
* 1 5111
+ 5114 512
* 5115 882
+ 5116 5
= 5113 5117
all 5118
s 4145
* 2385 17
+ 5121 5
* 5120 5122
+ 17 5123
* 1 5122
+ 5125 17
* 5126 2386
+ 5127 5
= 5124 5128
all 5129
all 5130
spec 455 302 997
spec 5131 127 5132
spec 5119 5 5133
spec 5108 1 5134
mp 5099 5100 5135
intro 5136
mp 4939 5094 5137
intro 5138
mp 4942 997 5139
= 4188 4947
imp 5141 89
all 5142
imp 5143 89
* 2646 1
= 5145 5
imp 5146 89
all 5147
imp 5148 89
+ 690 5
= 5150 2652
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 2650 5155
imp 5156 89
imp 5149 5157
imp 2659 5158
+ 5110 112
* 4881 5160
* 561 690
s 5162
= 169 5163
imp 5164 89
all 5165
imp 5166 89
* 1 5163
+ 5168 17
= 766 5169
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 5167 5174
imp 5175 89
* 5163 1
= 5177 5
imp 5178 89
all 5179
imp 5180 89
+ 766 5
= 5182 5169
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5167 5187
imp 5188 89
imp 5181 5189
imp 5176 5190
all 5191
= 169 1484
imp 5193 89
all 5194
imp 5195 89
+ 1489 17
= 839 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
imp 5196 5202
imp 5203 89
* 1484 1
= 5205 5
imp 5206 89
all 5207
imp 5208 89
+ 839 5
= 5210 5197
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5196 5215
imp 5216 89
imp 5209 5217
imp 5204 5218
all 5219
all 5220
= 846 462
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 460 5226
imp 5227 89
+ 846 5
= 5229 462
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 460 5234
imp 5235 89
imp 474 5236
imp 5228 5237
all 5238
all 5239
all 5240
spec 488 512 997
spec 5241 364 5242
spec 5221 5 5243
spec 5192 1 5244
spec 5159 5161 5245
mp 528 5246 997
= 4188 4944
imp 5248 89
all 5249
imp 5250 89
* 1611 127
s 5252
= 5145 5253
imp 5254 89
all 5255
imp 5256 89
* 5253 5
= 5145 5258
imp 5259 89
all 5260
imp 5261 89
imp 5257 5262
= 5177 17
imp 5264 89
all 5265
imp 5266 89
= 5177 69
imp 5268 89
all 5269
imp 5270 89
imp 5267 5271
all 5272
spec 249 4878 997
spec 5273 4881 5274
spec 5263 5160 5275
= 7 512
imp 5277 89
all 5278
imp 5279 89
* 6 519
s 5281
* 5282 1
= 5283 5253
imp 5284 89
all 5285
imp 5286 89
imp 5280 5287
spec 5288 5 997
mp 511 5289 997
mp 5251 5276 5290
mp 5144 5247 5291
intro 5292
intro 5293
gen 5294
gen 5295
mp 4959 5140 5296
intro 5297
mp 4962 4968 5298
intro 5299
mp 4930 997 5300
intro 5301
gen 5302
mp 4889 4912 5303
intro 5304
dne 5305
intro 5306
intro 5307
intro 5308
gen 5309
gen 5310
gen 5311
gen 5312
mp 552 4872 5313
intro 5314
mp 460 997 997
intro 5316
intro 5317
mp 468 997 5318
intro 5319
dne 5320
mp 460 997 5321
mp 466 997 997
intro 5323
intro 5324
mp 468 997 5325
intro 5326
dne 5327
+ 512 17
= 5329 4913
imp 5330 89
all 5331
imp 5332 89
= 4126 17
imp 5334 89
all 5335
+ 519 112
+ 2391 127
= 5337 5338
imp 5339 89
all 5340
imp 5341 89
* 8 882
+ 5343 112
= 5329 5344
spec 5340 8 997
* 18 2386
+ 5347 127
= 3283 5348
* 5 882
+ 5350 112
= 1 519
refl 512
law 5353
subst 5352 512 5351 997 5354
* 17 2386
+ 5356 127
+ 5357 1
= 5358 5348
* 2386 5
= 1 5360
refl 4126
law 5362
subst 5361 4126 17 997 5363
subst 2107 17 4126 5364 2224
+ 5357 5360
= 5366 1
* 127 364
* 1 5368
* 1 364
* 5 5368
* 5 364
+ 5372 112
+ 5371 5373
+ 5 5374
+ 5370 5375
+ 5369 5376
+ 1 5377
= 1 5348
= 5348 1
+ 5371 5372
+ 5 5381
+ 5370 5382
+ 5369 5383
+ 1 5384
+ 5385 112
* 364 512
* 5 5387
* 5 512
* 17 5387
* 17 512
+ 5390 5391
+ 17 5392
+ 5389 5393
+ 5388 5394
+ 5 5395
+ 5396 127
= 5397 1
+ 5384 112
+ 1 5399
+ 5395 127
+ 5 5401
= 5402 8
= 5401 1
+ 5383 112
+ 5369 5405
+ 5394 127
+ 5388 5407
+ 5388 1
= 5408 5409
= 5407 1
+ 5382 112
+ 5370 5412
+ 5393 127
+ 5389 5414
+ 5389 1
= 5415 5416
= 5414 1
+ 5381 112
+ 5 5419
+ 5392 127
+ 17 5421
= 5422 25
+ 5392 1
+ 5391 1
+ 5390 5425
= 5424 5426
* 512 519
* 112 5428
+ 5429 5
+ 5430 1
+ 5429 8
= 5431 5432
all 5433
spec 23 5371 997
spec 5434 5372 5435
spec 5427 112 5436
refl 5420
law 5438
subst 5423 5419 5374 5437 5439
+ 5393 1
+ 17 5424
= 5441 5442
+ 112 8
= 159 5444
all 5445
spec 23 5 997
spec 5446 5381 5447
spec 5443 112 5448
subst 5418 5420 5375 5440 5449
refl 5413
law 5451
subst 5417 5412 5375 5450 5452
+ 5394 1
+ 5389 5441
= 5454 5455
* 17 519
+ 5457 5
+ 5458 1
+ 5457 8
= 5459 5460
all 5461
spec 23 5370 997
spec 5462 5382 5463
spec 5456 112 5464
subst 5411 5413 5376 5453 5465
refl 5406
law 5467
subst 5410 5405 5376 5466 5468
+ 5395 1
+ 5388 5454
= 5470 5471
* 17 5428
+ 5473 5
+ 5474 1
+ 5473 8
= 5475 5476
all 5477
spec 23 5369 997
spec 5478 5383 5479
spec 5472 112 5480
subst 5404 5406 5377 5469 5481
refl 5400
law 5483
subst 5403 5399 5377 5482 5484
+ 5396 1
+ 5 5470
= 5486 5487
spec 23 1 997
spec 22 5384 5489
spec 5488 112 5490
subst 5398 5400 5378 5485 5491
= 5348 4282
= 5347 1
+ 5368 364
+ 51 5495
* 13 5496
+ 5 17
+ 5387 512
+ 51 5499
* 5498 5500
= 5501 1
+ 5369 5370
+ 1 5503
+ 5504 5382
+ 5388 5389
+ 5 5506
+ 5507 5393
= 5508 1
+ 5503 5382
+ 1 5510
+ 5506 5393
+ 5 5512
= 5513 8
+ 5506 1
+ 5388 5416
= 5515 5516
spec 5478 5370 5479
spec 5517 5382 5518
refl 5511
law 5520
subst 5514 5510 5384 5519 5521
+ 5507 1
+ 5 5515
= 5523 5524
spec 22 5503 5489
spec 5525 5382 5526
subst 5509 5511 5385 5522 5527
* 1 5496
* 5 5496
+ 5529 5530
* 5 5500
* 17 5500
+ 5532 5533
= 5534 1
+ 5504 5530
+ 5507 5533
= 5537 5523
= 5533 1
* 5 51
* 5 5495
+ 5540 5541
* 17 51
* 17 5499
+ 5543 5544
= 5545 1
+ 5 5541
+ 17 5544
= 5548 25
+ 5387 1
* 17 5550
+ 5390 70
= 5551 5552
* 112 8
+ 148 238
= 5554 5555
all 5556
spec 74 5 997
spec 5557 5368 5558
spec 5553 364 5559
refl 5547
law 5561
subst 5549 5541 5381 5560 5562
+ 1 5544
= 5545 5564
spec 53 5 997
refl 5542
law 5567
subst 5565 5540 5 5566 5568
subst 5546 5547 5382 5563 5569
* 17 216
+ 5543 70
= 5571 5572
spec 5557 51 5558
spec 5573 5495 5574
subst 5539 5542 5382 5570 5575
refl 5536
law 5577
subst 5538 5530 5382 5576 5578
+ 1 5533
= 5534 5580
= 5532 1
* 1 5495
+ 52 5583
* 5 5499
+ 5540 5585
= 5586 1
+ 1 5583
+ 5 5585
= 5589 8
* 5 5550
+ 5388 59
= 5591 5592
spec 74 1 997
spec 73 5368 5594
spec 5593 364 5595
refl 5588
law 5597
subst 5590 5583 5503 5596 5598
+ 1 5585
= 5586 5600
spec 53 1 997
refl 5584
law 5603
subst 5601 52 1 5602 5604
subst 5587 5588 5504 5599 5605
* 5 216
+ 5540 59
= 5607 5608
spec 73 51 5594
spec 5609 5495 5610
subst 5582 5584 5504 5606 5611
refl 5531
law 5613
subst 5581 5529 5504 5612 5614
subst 5535 5536 5505 5579 5615
* 5498 1
+ 59 70
= 5617 5618
spec 80 1 997
spec 79 5 5620
spec 5619 5496 5621
subst 5502 5531 5505 5616 5622
subst 5502 5505 5385 5528 5623
* 13 882
* 5498 2386
= 5626 5617
= 2386 1
+ 5495 51
+ 5499 51
= 5630 1
+ 51 364
+ 5368 5632
+ 5387 216
+ 51 5550
= 5634 5635
+ 5428 8
+ 5428 1
+ 5 5638
= 5637 5639
all 5640
spec 34 5368 997
spec 5641 51 5642
spec 5636 364 5643
+ 364 51
+ 5368 5645
+ 512 51
+ 5387 5647
= 5648 5550
+ 1 512
= 3019 5650
spec 15 364 997
spec 5651 51 5652
refl 5646
law 5654
subst 5649 5645 5632 5653 5655
+ 5499 1
+ 5387 3019
= 5657 5658
+ 5428 5
+ 5660 1
= 5661 5637
all 5662
spec 23 5368 997
spec 5663 364 5664
spec 5659 51 5665
subst 5631 5646 5633 5656 5666
subst 5631 5633 5496 5644 5667
s 5495
= 1 5630
+ 5495 0
s 5671
+ 5499 0
s 5673
= 5674 193
add0 5495
law 5676
refl 5672
law 5678
subst 5675 5671 5495 5677 5679
addS 5495 0
law 5681
subst 5631 5672 5669 5680 5682
refl 5629
law 5684
subst 5670 5629 5669 5683 5685
= 2386 193
= 2385 1
+ 51 127
* 5689 364
* 5632 512
= 5691 1
+ 364 5368
spec 5651 5368 5652
+ 5011 5368
* 51 512
+ 5696 5387
+ 1 5387
= 5697 5698
spec 56 364 997
refl 5695
law 5701
subst 5699 5011 364 5700 5702
* 5632 1
+ 55 1872
= 5704 5705
+ 51 5
* 5707 1
+ 55 59
= 5708 5709
all 5710
spec 80 51 997
spec 5711 127 5712
spec 5706 364 5713
subst 5692 5695 5693 5703 5714
subst 5692 5693 5495 5694 5715
* 1 512
= 2385 5717
= 563 1
+ 127 51
= 2062 4286
spec 15 127 997
spec 5721 51 5722
= 1 5645
= 5645 1
+ 127 0
s 5726
+ 364 0
s 5728
= 5729 193
add0 127
law 5731
refl 5727
law 5733
subst 5730 5726 127 5732 5734
addS 127 0
law 5736
subst 5725 5727 561 5735 5737
refl 5720
law 5739
subst 5724 5720 561 5738 5740
subst 5719 5720 5689 5723 5741
refl 881
law 5743
subst 5718 561 5689 5742 5744
subst 5688 5690 5495 5716 5745
refl 882
law 5747
subst 5687 881 5495 5746 5748
subst 5628 5669 5629 5686 5749
subst 5628 5629 5496 5668 5750
refl 5625
law 5752
subst 5627 882 5496 5751 5753
= 5347 2391
spec 4854 1 4855
refl 5343
law 5757
subst 5755 8 13 5756 5758
subst 5494 5625 5497 5754 5759
subst 5494 5497 5385 5624 5760
refl 5344
law 5762
subst 5493 5343 5385 5761 5763
subst 5380 5386 5378 5492 5764
subst 5379 5344 5378 5765 5763
+ 5375 5504
+ 5391 127
+ 5390 5768
+ 17 5769
+ 5770 5507
= 5771 1
+ 5370 5374
+ 5369 5773
+ 1 5774
+ 5 5775
+ 5389 5769
+ 5388 5777
+ 5 5778
+ 17 5779
= 5780 1
+ 5 5774
+ 1 5782
+ 17 5778
+ 5 5784
= 5785 8
= 5784 1
+ 5 5773
+ 5369 5788
+ 17 5777
+ 5388 5790
= 5791 5409
+ 17 5416
+ 5389 25
= 5793 5794
+ 5 113
= 5444 5796
all 5797
spec 34 5 997
spec 5798 5370 5799
spec 5795 5374 5800
refl 5789
law 5802
subst 5792 5788 5376 5801 5803
+ 17 5409
+ 5388 25
= 5805 5806
spec 5798 5369 5799
spec 5807 5773 5808
subst 5787 5789 5377 5804 5809
refl 5783
law 5811
subst 5786 5782 5377 5810 5812
spec 5798 1 5799
spec 32 5774 5814
subst 5781 5783 5378 5813 5815
+ 5374 5504
+ 5 5817
+ 5769 5507
+ 17 5819
= 5820 25
= 5819 1
+ 5370 5373
+ 5369 5823
+ 1 5824
+ 5371 5825
+ 5389 5768
+ 5388 5827
+ 5 5828
+ 5390 5829
= 5830 1
+ 5371 5824
+ 1 5832
+ 5390 5828
+ 5 5834
= 5835 8
= 5834 1
+ 5371 5823
+ 5369 5838
+ 5390 5827
+ 5388 5840
= 5841 5409
+ 5390 5416
+ 5390 1
+ 5389 5844
= 5843 5845
+ 5429 1
+ 5 5847
= 5432 5848
all 5849
spec 34 5371 997
spec 5850 5370 5851
spec 5846 5373 5852
refl 5839
law 5854
subst 5842 5838 5773 5853 5855
+ 5390 5409
+ 5388 5844
= 5857 5858
spec 5850 5369 5851
spec 5859 5823 5860
subst 5837 5839 5774 5856 5861
refl 5833
law 5863
subst 5836 5832 5774 5862 5864
+ 5390 8
+ 5 5844
= 5866 5867
spec 5850 1 5851
spec 5868 5824 5869
subst 5831 5833 5775 5865 5870
+ 5373 5504
+ 5371 5872
+ 5768 5507
+ 5390 5874
= 5875 5844
= 5874 1
+ 5370 112
+ 5369 5878
+ 1 5879
+ 5372 5880
+ 5389 127
+ 5388 5882
+ 5 5883
+ 5391 5884
= 5885 1
+ 5372 5879
+ 1 5887
+ 5391 5883
+ 5 5889
= 5890 8
= 5889 1
+ 5372 5878
+ 5369 5893
+ 5391 5882
+ 5388 5895
= 5896 5409
+ 5391 5416
+ 5389 5425
= 5898 5899
* 112 519
+ 5901 8
+ 5901 1
+ 5 5903
= 5902 5904
all 5905
spec 34 5372 997
spec 5906 5370 5907
spec 5900 112 5908
refl 5894
law 5910
subst 5897 5893 5823 5909 5911
+ 5391 5409
+ 5388 5425
= 5913 5914
spec 5906 5369 5907
spec 5915 5878 5916
subst 5892 5894 5824 5912 5917
refl 5888
law 5919
subst 5891 5887 5824 5918 5920
+ 5391 8
+ 5 5425
= 5922 5923
spec 5906 1 5907
spec 5924 5879 5925
subst 5886 5888 5825 5921 5926
+ 112 5504
+ 5372 5928
+ 127 5507
+ 5391 5930
= 5931 5425
= 5930 1
+ 112 5503
+ 1 5934
+ 127 5506
+ 5 5936
= 5937 8
= 5936 1
+ 112 5370
+ 5369 5940
+ 127 5389
+ 5388 5942
= 5943 5409
= 128 4282
spec 15 112 997
spec 5945 5370 5946
refl 5941
law 5948
subst 5944 5940 5878 5947 5949
+ 127 5409
+ 5388 128
= 5951 5952
+ 364 8
+ 5 2062
= 5954 5955
all 5956
spec 34 112 997
spec 5957 5369 5958
spec 5953 5370 5959
subst 5939 5941 5879 5950 5960
refl 5935
law 5962
subst 5938 5934 5879 5961 5963
+ 127 8
+ 5 128
= 5965 5966
spec 5957 1 5958
spec 5967 5503 5968
subst 5933 5935 5880 5964 5969
refl 5929
law 5971
subst 5932 5928 5880 5970 5972
+ 5768 1
+ 5391 128
= 5974 5975
+ 5901 5
+ 5977 1
= 5978 5902
all 5979
spec 23 5372 997
spec 5980 112 5981
spec 5976 5504 5982
subst 5877 5929 5881 5973 5983
subst 5877 5881 5825 5927 5984
refl 5873
law 5986
subst 5876 5872 5825 5985 5987
+ 5769 1
+ 5390 5974
= 5989 5990
spec 5434 5373 5435
spec 5991 5504 5992
subst 5822 5873 5826 5988 5993
subst 5822 5826 5775 5871 5994
refl 5818
law 5996
subst 5821 5817 5775 5995 5997
+ 5770 1
+ 17 5989
= 5999 6000
spec 5446 5374 5447
spec 6001 5504 6002
subst 5772 5818 5776 5998 6003
subst 5772 5776 5378 5816 6004
+ 5375 4126
+ 5770 5360
= 6007 5999
= 5360 1
* 5496 1
* 5500 5
= 6011 1
* 5495 1
+ 55 6013
* 5499 5
+ 725 6015
= 6016 1
+ 1 6013
+ 5 6015
= 6019 8
= 6015 1
* 5368 1
+ 6022 1872
* 5387 5
+ 6024 2331
= 6025 1
+ 5369 1872
+ 5388 2331
= 6028 5409
* 512 1
= 6030 5717
spec 66 364 997
spec 6031 1 6032
refl 6027
law 6034
subst 6029 1872 5370 6033 6035
+ 1 2331
= 6025 6037
= 6024 1
* 127 5370
* 364 5389
= 6041 1
* 1 127
* 6043 364
* 5372 1
* 5 1872
= 6045 6046
spec 86 1 997
spec 85 127 6048
spec 6047 364 6049
* 1851 364
* 364 5
* 6052 512
= 6053 5717
= 1872 5370
spec 66 127 997
spec 6055 1 6056
refl 6051
law 6058
subst 6054 1851 6043 6057 6059
= 1 6053
* 6052 1
* 364 59
= 6062 6063
spec 2335 1 2336
spec 6064 364 6065
subst 6061 6051 6040 6066 6059
subst 6042 6051 6044 6060 6067
subst 6042 6044 5369 6050 6068
* 127 1872
* 364 2331
= 6071 1872
refl 6070
law 6073
subst 6072 1872 5370 6033 6074
* 5387 1
* 364 6030
= 6076 6077
spec 2335 364 2336
spec 6078 1 6079
subst 6039 6070 6040 6075 6080
subst 6039 6040 5369 6069 6081
refl 6023
law 6083
subst 6038 6022 5369 6082 6084
subst 6026 6027 5503 6036 6085
* 5499 1
+ 6076 6030
= 6087 6088
* 5660 1
* 5428 1
+ 6091 59
= 6090 6092
all 6093
spec 80 5368 997
spec 6094 364 6095
spec 6089 1 6096
subst 6021 6023 5503 6086 6097
refl 6018
law 6099
subst 6020 6013 5503 6098 6100
+ 1 6015
= 6016 6102
spec 56 1 997
refl 6014
law 6105
subst 6103 55 1 6104 6106
subst 6017 6018 5504 6101 6107
* 5500 1
+ 55 6087
= 6109 6110
spec 5711 5495 5712
spec 6111 1 6112
subst 6012 6014 5504 6108 6113
= 5360 64
subst 6115 882 5496 5751 5363
subst 6009 6010 5504 6114 6116
refl 6006
law 6118
subst 6008 4126 5504 6117 6119
+ 1 5360
= 5366 6121
= 5357 1
= 5357 4282
= 5356 1
= 5356 70
refl 5350
law 6127
subst 6126 882 5496 5751 6128
subst 6125 5530 5382 5576 6129
refl 5351
law 6131
subst 6124 5350 5382 6130 6132
subst 6123 5412 5375 5450 6133
+ 5351 4126
refl 6135
law 6136
subst 6122 5351 5375 6134 6137
subst 5367 6006 5767 6120 6138
subst 5367 5767 5378 6005 6139
subst 5367 5378 5344 5766 6140
subst 5359 4126 17 5365 6141
subst 5349 5351 512 5355 6142
mp 5345 5346 6143
intro 6144
mp 5342 997 6145
intro 6146
gen 6147
mp 5336 997 6148
intro 6149
dne 6150
mp 5333 997 6151
intro 6152
gen 6153
mp 465 5328 6154
intro 6155
dne 6156
mp 479 5322 6157
intro 6158
intro 6159
intro 6160
gen 6161
gen 6162
gen 6163
gen 6164
gen 6165
mp 489 5315 6166
intro 6167
* 127 112
+ 6169 17
* 666 6170
+ 112 6171
= 6172 1
* 5 112
* 1 6174
* 17 112
* 1 6176
* 112 112
* 17 6178
* 1 6179
+ 17 6176
+ 5 6181
+ 6180 6182
+ 6177 6183
+ 6175 6184
+ 64 6185
* 5 6170
+ 6187 112
* 6188 561
+ 6189 17
= 1 6190
= 6190 1
+ 6180 6181
+ 6177 6193
+ 6175 6194
+ 64 6195
+ 6196 5
* 5 17
* 17 127
* 5 6199
* 112 127
* 5 6201
* 127 127
* 112 6203
* 5 6204
+ 112 6201
+ 6205 6206
+ 6202 6207
+ 6200 6208
+ 6198 6209
+ 6210 17
= 6211 1
+ 6195 5
+ 64 6213
+ 6209 17
+ 6198 6215
+ 6198 1
= 6216 6217
= 6215 1
+ 6194 5
+ 6175 6220
+ 6208 17
+ 6200 6222
+ 6200 1
= 6223 6224
= 6222 1
+ 6193 5
+ 6177 6227
+ 6207 17
+ 6202 6229
+ 6202 1
= 6230 6231
= 6229 1
+ 6181 5
+ 6180 6234
+ 6206 17
+ 6205 6236
+ 6205 1
= 6237 6238
= 6236 1
+ 5 6176
+ 17 6241
+ 112 25
+ 17 113
= 6243 6244
all 5967
spec 34 17 997
spec 6246 5 6247
spec 6245 6176 6248
+ 6176 5
+ 17 6250
+ 6201 17
+ 112 6252
= 6253 113
+ 6201 1
+ 1 6201
= 6255 6256
spec 15 6176 997
spec 6257 5 6258
refl 6251
law 6260
subst 6254 6250 6241 6259 6261
+ 6206 1
+ 112 6255
= 6263 6264
+ 3091 1
= 6266 5965
all 6267
spec 23 17 997
spec 6268 6176 6269
spec 6265 5 6270
subst 6240 6251 6242 6262 6271
subst 6240 6242 6182 6249 6272
refl 6235
law 6274
subst 6239 6234 6182 6273 6275
+ 6207 1
+ 6205 6263
= 6277 6278
* 364 364
* 127 6280
* 17 6281
+ 6282 5
+ 6283 1
+ 6282 8
= 6284 6285
all 6286
spec 23 6180 997
spec 6287 6181 6288
spec 6279 5 6289
subst 6233 6235 6183 6276 6290
refl 6228
law 6292
subst 6232 6227 6183 6291 6293
+ 6208 1
+ 6202 6277
= 6295 6296
* 17 5368
+ 6298 5
+ 6299 1
+ 6298 8
= 6300 6301
all 6302
spec 23 6177 997
spec 6303 6193 6304
spec 6297 5 6305
subst 6226 6228 6184 6294 6306
refl 6221
law 6308
subst 6225 6220 6184 6307 6309
+ 6209 1
+ 6200 6295
= 6311 6312
* 112 364
* 17 6314
+ 6315 5
+ 6316 1
+ 6315 8
= 6317 6318
all 6319
spec 23 6175 997
spec 6320 6194 6321
spec 6313 5 6322
subst 6219 6221 6185 6310 6323
refl 6214
law 6325
subst 6218 6213 6185 6324 6326
+ 6210 1
+ 6198 6311
= 6328 6329
+ 6250 1
+ 6176 8
= 6331 6332
all 6333
spec 23 64 997
spec 6334 6195 6335
spec 6330 5 6336
subst 6212 6214 6186 6327 6337
= 6190 42
= 6189 1
+ 6177 17
+ 64 6341
+ 51 112
* 6342 6343
+ 6202 112
+ 6198 6345
* 6346 5689
= 6347 1
+ 64 6175
+ 6349 6194
+ 6198 6200
+ 6351 1
+ 6198 6224
= 6352 6353
spec 6334 6175 6335
spec 6354 6194 6355
* 64 6343
* 6341 6343
+ 6357 6358
* 6198 5689
* 6345 5689
+ 6360 6361
= 6362 1
+ 6349 6358
+ 6351 6361
= 6365 6352
= 6361 1
+ 6177 6180
+ 6368 6181
+ 6202 6205
+ 6370 1
+ 6202 6238
= 6371 6372
spec 6303 6180 6304
spec 6373 6181 6374
* 6177 6343
* 17 6343
+ 6376 6377
* 6202 5689
* 112 5689
+ 6379 6380
= 6381 1
+ 6368 6377
+ 6370 6380
= 6384 6371
= 6380 1
+ 5543 6176
* 112 51
+ 6388 6201
= 6389 6256
spec 53 17 997
refl 6387
law 6392
subst 6390 5543 17 6391 6393
* 112 216
+ 6388 238
= 6395 6396
* 127 8
+ 2317 1851
= 6398 6399
all 6400
spec 74 17 997
spec 6401 51 6402
spec 6397 112 6403
subst 6386 6387 6181 6394 6404
refl 6383
law 6406
subst 6385 6377 6181 6405 6407
+ 1 6380
= 6381 6409
= 6379 1
* 6177 51
* 6177 112
+ 6412 6413
* 6202 51
* 6202 127
+ 6415 6416
= 6417 1
+ 6177 6413
+ 6202 6416
= 6420 6231
= 6416 1
* 6176 112
* 1 6423
* 6201 127
* 5 6425
= 6426 59
* 6201 1
* 112 1851
= 6428 6429
= 2318 2312
all 6431
spec 86 17 997
spec 6432 112 6433
spec 6430 112 6434
refl 6424
law 6436
subst 6427 6423 6179 6435 6437
* 6202 1
* 5 6428
= 6439 6440
spec 85 6176 6048
spec 6441 112 6442
subst 6422 6424 6180 6438 6443
refl 6419
law 6445
subst 6421 6413 6180 6444 6446
+ 1 6416
= 6417 6448
spec 53 6177 997
refl 6414
law 6451
subst 6449 6412 6177 6450 6452
subst 6418 6419 6368 6447 6453
* 6202 216
+ 6415 6439
= 6455 6456
* 6298 8
* 6298 5
* 6298 1
+ 6459 6460
= 6458 6461
all 6462
spec 74 6177 997
spec 6463 51 6464
spec 6457 112 6465
subst 6411 6414 6368 6454 6466
refl 6378
law 6468
subst 6410 6376 6368 6467 6469
subst 6382 6383 6369 6408 6470
* 6345 1
+ 6439 238
= 6472 6473
* 6299 1
+ 6460 59
= 6475 6476
all 6477
spec 80 6177 997
spec 6478 17 6479
spec 6474 6343 6480
subst 6367 6378 6369 6471 6481
subst 6367 6369 6194 6375 6482
refl 6364
law 6484
subst 6366 6358 6194 6483 6485
+ 1 6361
= 6362 6487
= 6360 1
* 64 51
* 64 112
+ 6490 6491
* 6198 51
* 6198 127
+ 6493 6494
= 6495 1
+ 64 6491
+ 6198 6494
= 6498 6217
* 6198 1
* 5 70
= 6500 6501
spec 85 5 6048
spec 6502 112 6503
refl 6497
law 6505
subst 6499 6491 6175 6504 6506
+ 1 6494
= 6495 6508
spec 53 64 997
refl 6492
law 6511
subst 6509 6490 64 6510 6512
subst 6496 6497 6349 6507 6513
* 6198 216
+ 6493 6500
= 6515 6516
* 6176 8
* 6176 5
* 6176 1
+ 6519 6520
= 6518 6521
all 6522
spec 74 64 997
spec 6523 51 6524
spec 6517 112 6525
subst 6489 6492 6349 6514 6526
refl 6359
law 6528
subst 6488 6357 6349 6527 6529
subst 6363 6364 6350 6486 6530
* 6346 1
+ 6500 6472
= 6532 6533
* 6250 1
+ 6520 59
= 6535 6536
all 6537
spec 80 64 997
spec 6538 6341 6539
spec 6534 6343 6540
subst 6348 6359 6350 6531 6541
subst 6348 6350 6196 6356 6542
* 6342 283
* 6346 561
= 6545 6532
= 561 1
+ 112 51
spec 5945 51 5946
= 1 5720
= 5720 1
+ 112 0
s 6552
= 5727 193
add0 112
law 6555
refl 6553
law 6557
subst 6554 6552 112 6556 6558
addS 112 0
law 6560
subst 6551 6553 283 6559 6561
refl 6548
law 6563
subst 6550 6548 283 6562 6564
subst 6547 6548 6343 6549 6565
refl 6544
law 6567
subst 6546 283 6343 6566 6568
* 1 561
= 6189 6570
= 6188 1
+ 64 6177
+ 6573 17
+ 6198 6202
+ 6575 1
+ 6198 6231
= 6576 6577
spec 6334 6177 6335
spec 6578 17 6579
= 6188 3283
= 6187 1
* 1 6241
* 5 25
+ 6198 59
= 6584 6585
spec 73 5 5594
spec 6586 6176 6587
= 6187 59
= 6170 1
= 6170 42
= 1851 6043
spec 66 112 997
spec 6592 17 6593
refl 445
law 6595
subst 6591 348 6176 6594 6596
subst 6590 6250 6241 6259 6597
refl 448
law 6599
subst 6589 445 6241 6598 6600
subst 6582 6583 6573 6588 6601
refl 449
law 6603
subst 6581 448 6573 6602 6604
subst 6572 6574 6342 6580 6605
refl 450
law 6607
subst 6571 449 6342 6606 6608
subst 6340 6544 6344 6569 6609
subst 6340 6344 6196 6543 6610
refl 451
law 6612
subst 6339 450 6196 6611 6613
subst 6192 6197 6186 6338 6614
subst 6191 451 6186 6615 6613
+ 6180 6241
+ 6177 6617
+ 6175 6618
+ 64 6619
+ 17 6620
+ 17 6201
+ 6205 6622
+ 6202 6623
+ 6200 6624
+ 6198 6625
+ 112 6626
= 6627 1
+ 17 6619
+ 64 6629
+ 112 6625
+ 6198 6631
= 6632 6217
= 6631 1
+ 17 6618
+ 6175 6635
+ 112 6624
+ 6200 6637
= 6638 6224
= 6637 1
+ 17 6617
+ 6177 6641
+ 112 6623
+ 6202 6643
= 6644 6231
= 6643 1
+ 6180 6242
+ 112 6622
+ 6205 6648
= 6649 6238
refl 6647
law 6651
subst 6650 6242 6182 6249 6652
+ 112 6238
+ 6205 113
= 6654 6655
spec 6246 6180 6247
spec 6656 6241 6657
subst 6646 6647 6183 6653 6658
refl 6642
law 6660
subst 6645 6641 6183 6659 6661
+ 112 6231
+ 6202 113
= 6663 6664
spec 6246 6177 6247
spec 6665 6617 6666
subst 6640 6642 6184 6662 6667
refl 6636
law 6669
subst 6639 6635 6184 6668 6670
+ 112 6224
+ 6200 113
= 6672 6673
spec 6246 6175 6247
spec 6674 6618 6675
subst 6634 6636 6185 6671 6676
refl 6630
law 6678
subst 6633 6629 6185 6677 6679
+ 112 6217
+ 6198 113
= 6681 6682
spec 6246 64 6247
spec 6683 6619 6684
subst 6628 6630 6186 6680 6685
= 6172 113
= 6171 1
* 1 112
+ 1 6689
+ 51 6690
* 6691 6241
* 5 127
+ 5 6693
+ 51 6694
* 6695 6622
= 6696 1
+ 6175 6368
+ 64 6698
+ 6241 6699
+ 6200 6370
+ 6198 6701
+ 6622 6702
= 6703 1
+ 6180 6176
+ 6177 6705
+ 6175 6706
+ 64 6707
+ 5 6708
+ 6205 6201
+ 6202 6710
+ 6200 6711
+ 6198 6712
+ 17 6713
= 6714 1
+ 5 6707
+ 64 6716
+ 17 6712
+ 6198 6718
= 6719 6217
= 6718 1
+ 5 6706
+ 6175 6722
+ 17 6711
+ 6200 6724
= 6725 6224
= 6724 1
+ 5 6705
+ 6177 6728
+ 17 6710
+ 6202 6730
= 6731 6231
+ 17 6238
+ 6205 25
= 6733 6734
spec 5798 6180 5799
spec 6735 6176 6736
refl 6729
law 6738
subst 6732 6728 6617 6737 6739
+ 17 6231
+ 6202 25
= 6741 6742
spec 5798 6177 5799
spec 6743 6705 6744
subst 6727 6729 6618 6740 6745
refl 6723
law 6747
subst 6726 6722 6618 6746 6748
+ 17 6224
+ 6200 25
= 6750 6751
spec 5798 6175 5799
spec 6752 6706 6753
subst 6721 6723 6619 6749 6754
refl 6717
law 6756
subst 6720 6716 6619 6755 6757
+ 17 6217
+ 6198 25
= 6759 6760
spec 5798 64 5799
spec 6761 6707 6762
subst 6715 6717 6620 6758 6763
+ 6176 6699
+ 5 6765
+ 6201 6702
+ 17 6767
= 6768 25
= 6767 1
+ 6176 6698
+ 64 6771
+ 6201 6701
+ 6198 6773
= 6774 6217
= 6773 1
+ 6176 6368
+ 6175 6777
+ 6201 6370
+ 6200 6779
= 6780 6224
= 6779 1
+ 6176 6180
+ 6177 6783
+ 6201 6205
+ 6202 6785
= 6786 6231
spec 6257 6180 6258
refl 6784
law 6789
subst 6787 6783 6705 6788 6790
+ 6201 6231
+ 6202 6255
= 6792 6793
+ 5368 8
+ 5368 1
+ 5 6796
= 6795 6797
all 6798
spec 34 6176 997
spec 6799 6177 6800
spec 6794 6180 6801
subst 6782 6784 6706 6791 6802
refl 6778
law 6804
subst 6781 6777 6706 6803 6805
+ 6201 6224
+ 6200 6255
= 6807 6808
spec 6799 6175 6800
spec 6809 6368 6810
subst 6776 6778 6707 6806 6811
refl 6772
law 6813
subst 6775 6771 6707 6812 6814
+ 6201 6217
+ 6198 6255
= 6816 6817
spec 6799 64 6800
spec 6818 6698 6819
subst 6770 6772 6708 6815 6820
refl 6766
law 6822
subst 6769 6765 6708 6821 6823
+ 6622 1
+ 17 6255
= 6825 6826
spec 5446 6176 5447
spec 6827 6699 6828
subst 6704 6766 6709 6824 6829
subst 6704 6709 6620 6764 6830
* 51 6241
* 6690 6241
+ 6832 6833
* 51 6622
* 6694 6622
+ 6835 6836
= 6837 1
+ 6241 6833
+ 6622 6836
= 6840 6825
= 6836 1
+ 6175 6180
+ 6573 6843
+ 6200 6205
+ 6575 6845
= 6846 1
+ 6177 6843
+ 64 6848
+ 6202 6845
+ 6198 6850
= 6851 6217
+ 6202 6224
+ 6200 6231
= 6853 6854
+ 6298 1
+ 5 6856
= 6301 6857
all 6858
spec 34 6177 997
spec 6859 6175 6860
spec 6855 6180 6861
refl 6849
law 6863
subst 6852 6848 6698 6862 6864
spec 6578 6843 6579
subst 6847 6849 6699 6865 6866
* 6689 6241
+ 6583 6868
* 5 6622
* 6693 6622
+ 6870 6871
= 6872 1
+ 6573 6868
+ 6575 6871
= 6875 6576
= 6871 1
* 6689 5
* 6689 6176
+ 6878 6879
* 6693 17
* 6693 6201
+ 6881 6882
= 6883 1
+ 6175 6879
+ 6200 6882
= 6886 6224
= 6882 1
* 112 6176
* 1 6889
* 127 6201
* 5 6891
= 6892 59
= 6891 1
* 348 112
* 6169 127
= 6896 6043
refl 6895
law 6898
subst 6897 348 6176 6594 6899
= 1 6896
* 6169 1
* 127 238
= 6902 6903
all 6064
spec 86 112 997
spec 6905 17 6906
spec 6904 112 6907
subst 6901 6895 6889 6908 6899
subst 6894 6895 6423 6900 6909
subst 6894 6423 6179 6435 6910
refl 6890
law 6912
subst 6893 6889 6179 6911 6913
* 6693 1
* 5 1851
= 6915 6916
spec 85 112 6048
spec 6917 6176 6918
subst 6888 6890 6180 6914 6919
refl 6885
law 6921
subst 6887 6879 6180 6920 6922
+ 1 6882
= 6883 6924
= 6881 1
* 1 148
* 5 146
= 6928 59
spec 6592 5 6593
refl 6927
law 6931
subst 6929 148 6174 6930 6932
spec 6917 5 6918
subst 6926 6927 6175 6933 6934
refl 6880
law 6936
subst 6925 6878 6175 6935 6937
subst 6884 6885 6843 6923 6938
* 6693 25
+ 6881 6915
= 6940 6941
* 17 364
* 6943 8
* 6943 5
* 6943 1
+ 6945 6946
= 6944 6947
all 6948
spec 74 6689 997
spec 6949 5 6950
spec 6942 6176 6951
subst 6877 6880 6843 6939 6952
refl 6874
law 6954
subst 6876 6868 6843 6953 6955
+ 1 6871
= 6872 6957
refl 6869
law 6959
subst 6958 6583 6573 6588 6960
subst 6873 6874 6844 6956 6961
* 6694 1
+ 59 6915
= 6963 6964
spec 79 6689 5620
spec 6965 6241 6966
subst 6842 6869 6844 6962 6967
subst 6842 6844 6699 6867 6968
refl 6839
law 6970
subst 6841 6833 6699 6969 6971
+ 1 6836
= 6837 6973
= 6835 1
* 51 6176
+ 725 6976
* 51 6201
+ 5066 6978
= 6979 1
+ 5 6976
+ 17 6978
= 6982 25
spec 56 6176 997
refl 6981
law 6985
subst 6983 6976 6176 6984 6986
+ 1 6978
= 6979 6988
spec 56 5 997
refl 6977
law 6991
subst 6989 725 5 6990 6992
subst 6980 6981 6241 6987 6993
* 51 25
+ 5066 55
= 6995 6996
* 51 8
+ 725 55
= 6998 6999
all 7000
spec 74 51 997
spec 7001 5 7002
spec 6997 6176 7003
subst 6975 6977 6241 6994 7004
refl 6834
law 7006
subst 6974 6832 6241 7005 7007
subst 6838 6839 6700 6972 7008
* 6695 1
+ 55 6963
= 7010 7011
spec 5711 6690 5712
spec 7012 6241 7013
subst 6697 6834 6700 7009 7014
subst 6697 6700 6620 6831 7015
* 6691 445
* 6695 6170
= 7018 7010
refl 7017
law 7020
subst 7019 445 6241 6598 7021
* 1 6170
= 6171 7023
= 666 1
+ 6690 51
+ 6694 51
= 7027 1
+ 51 6689
+ 1 7029
+ 5 216
+ 51 8
= 7031 7032
spec 34 1 997
spec 33 51 7034
spec 7033 6689 7035
+ 6689 51
+ 1 7037
+ 6693 51
+ 5 7039
= 7040 8
+ 6693 1
+ 1 6693
= 7042 7043
spec 15 6689 997
spec 7044 51 7045
refl 7038
law 7047
subst 7041 7037 7029 7046 7048
+ 6694 1
+ 5 7042
= 7050 7051
spec 22 6689 5489
spec 7052 51 7053
subst 7028 7038 7030 7049 7054
subst 7028 7030 6691 7036 7055
s 6690
= 1 7027
+ 6690 0
s 7059
+ 6694 0
s 7061
= 7062 193
add0 6690
law 7064
refl 7060
law 7066
subst 7063 7059 6690 7065 7067
addS 6690 0
law 7069
subst 7028 7060 7057 7068 7070
refl 7026
law 7072
subst 7058 7026 7057 7071 7073
= 666 193
= 568 1
* 6343 1
* 5689 5
= 7078 1
+ 55 238
+ 725 2317
= 7081 1
+ 1 238
+ 5 2317
= 7084 8
spec 6592 1 6593
refl 7083
law 7087
subst 7085 238 6689 7086 7088
+ 1 2317
= 7081 7090
refl 7080
law 7092
subst 7091 55 1 6104 7093
subst 7082 7083 6690 7089 7094
* 5689 1
+ 55 1851
= 7096 7097
spec 5711 112 5712
spec 7098 1 7099
subst 7079 7080 6690 7095 7100
= 568 64
refl 288
law 7103
subst 7102 283 6343 6566 7104
subst 7076 7077 6690 7101 7105
refl 444
law 7107
subst 7075 288 6690 7106 7108
subst 7025 7057 7026 7074 7109
subst 7025 7026 6691 7056 7110
refl 446
law 7112
subst 7024 444 6691 7111 7113
subst 6688 7017 6692 7022 7114
subst 6688 6692 6620 7016 7115
refl 447
law 7117
subst 6687 446 6620 7116 7118
subst 6173 6621 6186 6686 7119
subst 6173 6186 451 6616 7120
gen 7121
gen 7122
gen 7123
gen 7124
mp 456 6168 7125
intro 7126
imp 423 4885
all 7128
imp 7129 89
all 7130
imp 7131 89
imp 204 7132
all 7133
spec 7133 1 997
spec 92 1 997
mp 92 7135 7136
intro 7137
imp 287 4885
all 7139
imp 7140 89
all 7141
imp 7142 89
imp 379 7143
imp 7133 7144
all 7145
imp 1482 434
all 7147
imp 7148 89
all 7149
imp 7150 89
imp 97 7151
ind 7133
* 6 112
s 7154
* 7155 1
* 303 0
s 7157
= 7156 7158
imp 7159 89
all 7160
imp 7161 89
imp 1482 7162
all 7163
spec 7149 0 997
spec 181 1 997
imp 97 186
imp 1526 7167
spec 2707 0 2708
spec 7168 1 7169
mp 1482 7170 997
spec 97 1 997
mp 97 7171 7172
mp 180 7166 7173
intro 7174
dne 7175
intro 7176
gen 7177
mp 7164 7165 7178
intro 7179
intro 7180
mp 7152 7153 7181
spec 4085 5 4086
mp 102 7183 4088
mp 379 7184 997
mp 204 997 7185
= 7 561
imp 7187 89
all 7188
imp 7189 89
* 2386 17
s 7191
= 4895 7192
imp 7193 89
all 7194
imp 7195 89
imp 7190 7196
all 7197
imp 7198 89
all 7199
imp 7200 89
* 384 5
= 7202 5109
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
= 169 112
imp 7209 89
all 7210
imp 7211 89
= 113 112
imp 7213 89
all 7214
imp 7215 89
* 514 5
= 7217 5120
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 4876 7224
imp 5047 7225
imp 3568 7226
imp 3561 7227
imp 3161 3615
imp 229 7229
all 7230
* 685 5
s 5145
= 7232 7233
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 379 7240
imp 3692 7241
imp 7231 7242
imp 3611 7243
all 7244
= 216 519
imp 7246 89
all 7247
imp 7248 89
= 59 690
imp 7250 89
all 7251
imp 7252 89
imp 363 7253
imp 229 7254
all 7255
* 1229 5
* 761 1
s 7258
= 7257 7259
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 379 7266
imp 375 7267
imp 7256 7268
imp 7249 7269
all 7270
all 7271
spec 400 112 997
spec 7272 17 7273
spec 7245 17 7274
spec 7228 5 7275
mp 359 7276 997
mp 371 7277 997
spec 92 17 997
mp 7216 7278 7279
mp 7212 7280 997
* 1611 17
s 7282
= 5283 7283
imp 7284 89
all 7285
imp 7286 89
imp 759 7287
all 7288
imp 7289 89
all 7290
imp 7291 89
= 7 819
imp 7293 89
all 7294
imp 7295 89
* 2206 1
* 1695 17
s 7298
= 7297 7299
imp 7300 89
all 7301
imp 7302 89
imp 7296 7303
all 7304
imp 7305 89
all 7306
imp 7307 89
* 127 7283
+ 7309 17
* 1611 7310
s 7311
= 5283 7312
imp 7313 89
all 7314
imp 7315 89
imp 759 7316
all 7317
* 17 5109
+ 7319 1
spec 7306 7320 997
* 1229 1
= 7322 5
imp 7323 89
all 7324
imp 7325 89
s 5360
* 4944 7327
* 112 7327
+ 7329 5
* 2386 7330
s 7331
= 1 7312
* 1611 1
s 7334
* 127 7335
+ 7336 1
* 1611 7337
s 7338
* 5253 7335
= 7339 7340
* 1695 1
s 7342
* 5 7343
+ 7344 1
* 1695 7345
s 7346
* 1695 5
s 7348
* 7349 7343
= 7347 7350
all 7351
spec 411 2386 997
spec 7352 112 7353
spec 7341 5 7354
refl 7332
law 7356
subst 7333 7332 7328 7355 7357
= 1 127
imp 7359 89
* 5253 7283
= 5283 7361
imp 7362 89
all 7363
imp 7364 89
* 1695 364
s 7366
= 7322 7367
imp 7368 89
all 7369
imp 7370 89
* 7367 5
= 7322 7372
imp 7373 89
all 7374
imp 7375 89
imp 7371 7376
= 5205 17
imp 7378 89
all 7379
imp 7380 89
= 5205 69
imp 7382 89
all 7383
imp 7384 89
imp 7381 7385
all 7386
* 193 512
s 7388
spec 249 7389 997
spec 7387 4944 7390
spec 7377 7327 7391
= 7 364
imp 7393 89
all 7394
imp 7395 89
= 7297 7367
imp 7397 89
all 7398
imp 7399 89
imp 5280 7400
spec 7401 1 997
spec 209 127 4828
spec 252 1 997
spec 251 127 7404
mp 759 7405 997
mp 3015 7403 7406
mp 7360 7407 997
mp 7396 7402 7408
mp 5287 7392 7409
mp 7365 997 7410
intro 7411
* 1695 112
s 7413
* 7367 7414
= 7297 7415
imp 7416 89
all 7417
imp 7418 89
subst 4302 1 127 997 4420
* 819 690
s 7421
* 7422 1
= 7423 5
imp 7424 89
all 7425
imp 7426 89
* 7327 4944
= 1 7361
* 5253 1
* 1 5253
= 7430 7431
spec 66 4944 997
spec 7432 7327 7433
refl 7328
law 7435
subst 7429 7328 7428 7434 7436
* 563 519
s 7438
* 7439 1
= 7440 7283
imp 7441 89
all 7442
imp 7443 89
= 7423 7414
imp 7445 89
all 7446
imp 7447 89
* 7414 5
= 7423 7449
imp 7450 89
all 7451
imp 7452 89
imp 7448 7453
* 1008 766
s 7455
* 7456 1
= 7457 17
imp 7458 89
all 7459
imp 7460 89
= 7457 69
imp 7462 89
all 7463
imp 7464 89
imp 7461 7465
all 7466
* 561 512
s 7468
spec 249 7469 997
spec 7467 7327 7470
spec 7454 4944 7471
* 7469 17
= 7473 7327
spec 7442 17 997
mp 7474 7475 997
intro 7476
mp 7444 7472 7477
subst 7427 7428 7328 7437 7478
subst 7419 127 1 7420 7479
mp 7365 997 7480
intro 7481
mp 7360 7412 7482
intro 7483
dne 7484
subst 7326 7328 7332 7358 7485
intro 7486
gen 7487
mp 7318 7321 7488
intro 7489
mp 7308 997 7490
intro 7491
gen 7492
mp 7205 997 7493
intro 7494
dne 7495
mp 7292 997 7496
intro 7497
gen 7498
mp 7208 7281 7499
intro 7500
dne 7501
mp 7201 997 7502
intro 7503
gen 7504
mp 7131 7186 7505
intro 7506
dne 7507
intro 7508
intro 7509
gen 7510
mp 7146 7182 7511
mp 7134 7138 7512
intro 7513
intro 7514
gen 7515
gen 7516
mp 443 7127 7517
intro 7518
s 148
* 17 7520
+ 7521 5
* 112 7522
s 7523
= 7524 1
* 17 17
* 5 7526
* 1 7527
+ 2231 6198
+ 7528 7529
+ 51 7530
s 348
* 7532 7520
= 1 7533
= 7533 1
+ 51 6198
+ 51 2231
* 7536 7537
+ 51 6176
+ 51 6174
* 7539 7540
= 7541 1
+ 7528 6198
+ 7537 7543
* 5 6179
+ 7545 6176
+ 7540 7546
= 7547 1
+ 2231 7543
+ 51 7549
+ 6174 7546
+ 51 7551
= 7552 216
+ 7545 1
+ 6174 7554
+ 6174 1
+ 7545 7556
= 7555 7557
+ 6199 8
+ 6199 1
+ 5 7560
= 7559 7561
all 7562
spec 34 2231 997
spec 7563 7528 7564
spec 7558 6198 7565
refl 7550
law 7567
subst 7553 7549 7530 7566 7568
+ 7540 1
+ 51 7556
= 7570 7571
+ 5707 1
= 7573 7032
all 7574
spec 23 51 997
spec 7575 2231 7576
spec 7572 7543 7577
subst 7548 7550 7531 7569 7578
* 51 7537
* 6198 7537
+ 7580 7581
* 51 7540
* 6176 7540
+ 7583 7584
= 7585 1
+ 7537 7581
+ 7540 7584
= 7588 7570
= 7584 1
+ 6198 7528
+ 6176 1
+ 1 6176
= 7592 7593
spec 15 6198 997
spec 7594 7528 7595
* 6198 2231
+ 6493 7597
* 6176 51
* 6176 6174
+ 7599 7600
= 7601 1
+ 6198 7597
+ 6176 7600
= 7604 7592
= 7600 1
* 1 7526
* 5 7607
* 5 6178
* 17 7609
= 7610 1
* 64 7526
spec 6502 7526 6503
* 59 7526
* 69 6178
* 1 6178
= 7615 7616
refl 7614
law 7618
subst 7617 59 64 2234 7619
= 1 7615
* 148 1
* 112 59
= 7622 7623
all 7624
spec 86 5 997
spec 7625 1 7626
spec 84 7526 7627
subst 7621 7614 7608 7628 7619
subst 7611 7614 7612 7620 7629
subst 7611 7612 7528 7613 7630
* 17 2231
* 5 7632
* 112 6174
* 17 7634
= 7635 70
= 7634 1
* 2231 17
* 6174 1
* 5 238
= 7639 7640
spec 85 17 6048
spec 7641 17 7642
* 70 17
* 148 112
= 7645 6689
= 238 6689
spec 66 17 997
spec 7647 1 7648
refl 7644
law 7650
subst 7646 70 2231 7649 7651
= 1 7645
spec 6432 1 6433
spec 7624 17 7654
subst 7653 7644 7632 7655 7651
subst 7637 7644 7638 7652 7656
subst 7637 7638 7607 7643 7657
refl 7633
law 7659
subst 7636 7632 7607 7658 7660
* 17 238
= 6520 7662
spec 7625 17 7626
spec 7663 2231 7664
subst 7606 7633 7608 7661 7665
subst 7606 7608 7528 7631 7666
refl 7603
law 7668
subst 7605 7597 7528 7667 7669
+ 1 7600
= 7601 7671
spec 53 6198 997
refl 7598
law 7674
subst 7672 6493 6198 7673 7675
subst 7602 7603 7591 7670 7676
* 6176 216
+ 7599 6520
= 7678 7679
* 6201 8
* 6201 5
+ 7682 6428
= 7681 7683
all 7684
spec 74 6198 997
spec 7685 51 7686
spec 7680 2231 7687
subst 7590 7598 7591 7677 7688
subst 7590 7591 7543 7596 7689
refl 7587
law 7691
subst 7589 7581 7543 7690 7692
+ 1 7584
= 7585 7694
= 7583 1
* 51 51
* 51 2231
+ 7697 7698
* 51 6174
+ 7697 7700
= 7701 1
+ 51 7698
+ 51 7700
= 7704 216
spec 56 2231 997
refl 7703
law 7707
subst 7705 7698 2231 7706 7708
+ 1 7700
= 7701 7710
spec 56 51 997
refl 7699
law 7713
subst 7711 7697 51 7712 7714
subst 7702 7703 7537 7709 7715
* 51 216
+ 7697 55
= 7717 7718
spec 7001 51 7002
spec 7719 2231 7720
subst 7696 7699 7537 7716 7721
refl 7582
law 7723
subst 7695 7580 7537 7722 7724
subst 7586 7587 7544 7693 7725
* 7539 1
+ 55 6520
= 7727 7728
spec 5711 6198 5712
spec 7729 7537 7730
subst 7542 7582 7544 7726 7731
subst 7542 7544 7531 7579 7732
* 7536 402
* 7539 7520
= 7735 7727
= 7520 1
+ 2231 51
+ 1 6174
= 7556 7739
spec 15 2231 997
spec 7740 51 7741
s 2231
+ 6174 51
= 1 7744
= 7744 1
+ 2231 0
s 7747
+ 6174 0
s 7749
= 7750 193
add0 2231
law 7752
refl 7748
law 7754
subst 7751 7747 2231 7753 7755
addS 2231 0
law 7757
subst 7746 7748 7743 7756 7758
refl 7738
law 7760
subst 7745 7738 7743 7759 7761
= 7520 193
refl 402
law 7764
subst 7763 70 2231 7649 7765
subst 7737 7743 7738 7762 7766
subst 7737 7738 7537 7742 7767
refl 7734
law 7769
subst 7736 402 7537 7768 7770
* 1 7520
= 7533 7772
= 7532 1
+ 6198 51
spec 7594 51 7595
s 6198
+ 6176 51
= 1 7778
= 7778 1
+ 6198 0
s 7781
+ 6176 0
s 7783
= 7784 193
add0 6198
law 7786
refl 7782
law 7788
subst 7785 7781 6198 7787 7789
addS 6198 0
law 7791
subst 7780 7782 7777 7790 7792
refl 7775
law 7794
subst 7779 7775 7777 7793 7795
= 7532 193
spec 7647 5 7648
refl 407
law 7799
subst 7797 69 6198 7798 7800
subst 7774 7777 7775 7796 7801
subst 7774 7775 7536 7776 7802
refl 408
law 7804
subst 7773 407 7536 7803 7805
subst 7535 7734 7538 7771 7806
subst 7535 7538 7531 7733 7807
subst 7534 408 7531 7808 7805
+ 7530 51
+ 6174 6176
+ 7545 7811
+ 7812 51
= 7813 1
+ 51 7529
+ 7528 7815
+ 7545 216
+ 51 7554
= 7817 7818
* 17 6204
+ 7820 8
+ 7820 1
+ 5 7822
= 7821 7823
all 7824
spec 34 7528 997
spec 7825 51 7826
spec 7819 7529 7827
+ 7529 51
+ 7528 7829
+ 7811 51
+ 7545 7831
= 7832 7554
= 7831 1
+ 2231 7536
+ 6174 216
= 7836 7571
spec 7563 51 7564
spec 7837 6198 7838
+ 2231 7775
+ 6174 7778
= 7841 7556
refl 7840
law 7843
subst 7842 7775 7536 7776 7844
+ 7811 1
+ 6174 7592
= 7846 7847
+ 6199 5
+ 7849 1
= 7850 7559
all 7851
spec 23 2231 997
spec 7852 6198 7853
spec 7848 51 7854
subst 7834 7840 7835 7845 7855
subst 7834 7835 7815 7839 7856
refl 7830
law 7858
subst 7833 7829 7815 7857 7859
+ 7812 1
+ 7545 7846
= 7861 7862
+ 7820 5
+ 7864 1
= 7865 7821
all 7866
spec 23 7528 997
spec 7867 7529 7868
spec 7863 51 7869
subst 7814 7830 7816 7860 7870
subst 7814 7816 7531 7828 7871
s 7530
= 1 7813
+ 7530 0
s 7875
+ 7812 0
s 7877
= 7878 193
add0 7530
law 7880
refl 7876
law 7882
subst 7879 7875 7530 7881 7883
addS 7530 0
law 7885
subst 7814 7876 7873 7884 7886
refl 7810
law 7888
subst 7874 7810 7873 7887 7889
= 7524 193
= 7523 1
* 1 6198
+ 7893 5
+ 1 7894
* 17 7895
* 5 6176
+ 7897 17
+ 5 7898
* 112 7899
= 7900 1
* 17 7894
+ 70 7902
* 112 7898
+ 148 7904
= 7905 1
+ 2231 7902
+ 6174 7904
= 7908 7556
= 7904 1
* 17 7893
+ 7911 69
* 112 7897
+ 7913 348
= 7914 1
+ 7528 69
+ 7545 348
= 7917 7554
refl 7916
law 7919
subst 7918 69 6198 7798 7920
+ 1 348
= 7914 7922
= 7913 1
* 17 6198
* 1 7925
* 5 6889
= 7927 59
= 6889 1
* 6198 17
spec 7663 17 7664
* 69 17
= 6895 6689
refl 7932
law 7934
subst 7933 69 6198 7798 7935
= 1 6895
* 348 1
* 112 70
= 7938 7939
spec 6432 5 6433
spec 7940 17 7941
subst 7937 7932 7925 7942 7935
subst 7929 7932 7930 7936 7943
subst 7929 7930 7527 7931 7944
refl 7926
law 7946
subst 7928 7925 7527 7945 7947
* 2231 6198
spec 7641 6198 7642
* 70 6198
* 148 6176
= 7952 6177
refl 7951
law 7954
subst 7953 70 2231 7649 7955
= 1 7952
spec 7624 6198 7654
subst 7957 7951 7911 7958 7955
subst 7924 7951 7949 7956 7959
subst 7924 7949 7926 7950 7960
subst 7924 7926 7528 7948 7961
refl 7912
law 7963
subst 7923 7911 7528 7962 7964
subst 7915 7916 7543 7921 7965
+ 7897 1
* 112 7967
+ 7913 238
= 7968 7969
spec 6401 7893 6402
spec 7970 5 7971
subst 7910 7912 7543 7966 7972
refl 7907
law 7974
subst 7909 7902 7543 7973 7975
+ 1 7904
= 7905 7977
refl 7903
law 7979
subst 7978 70 2231 7649 7980
subst 7906 7907 7549 7976 7981
spec 6401 1 6402
spec 5556 7894 7983
subst 7901 7903 7549 7982 7984
subst 7901 7549 7530 7566 7985
= 7523 238
= 7522 1
+ 7894 1
+ 7898 5
= 7990 1
+ 7893 13
+ 7897 8
+ 5 7967
= 7993 7994
* 17 6201
+ 7996 8
+ 7996 1
+ 5 7998
= 7997 7999
all 8000
spec 34 7893 997
spec 8001 1 8002
spec 7995 5 8003
+ 7893 8
+ 7897 18
= 8006 7967
refl 8005
law 8008
subst 8007 8 13 5756 8009
+ 7898 1
+ 7897 25
= 8011 8012
+ 7996 5
+ 8014 1
= 8015 7997
all 8016
spec 23 7893 997
spec 8017 5 8018
spec 8013 1 8019
subst 7991 8005 7992 8010 8020
subst 7991 7992 7895 8004 8021
= 7522 13
= 7521 1
* 5 7537
* 17 7540
= 8026 1
+ 5 7893
spec 4854 7893 4855
* 5 2231
+ 5540 8030
* 17 6174
+ 5543 8032
= 8033 1
+ 5 8030
+ 17 8032
= 8036 25
= 8032 1
* 64 17
spec 6502 17 6503
* 59 17
* 69 112
= 8042 6689
refl 8041
law 8044
subst 8043 59 64 2234 8045
= 1 8042
spec 84 17 7627
subst 8047 8041 8030 8048 8045
subst 8038 8041 8039 8046 8049
subst 8038 8039 7893 8040 8050
refl 8035
law 8052
subst 8037 8030 7893 8051 8053
+ 1 8032
= 8033 8055
refl 8031
law 8057
subst 8056 5540 5 5566 8058
subst 8034 8035 8028 8054 8059
spec 5573 2231 5574
subst 8027 8031 8028 8060 8061
subst 8027 8028 7894 8029 8062
= 7521 70
refl 403
law 8065
subst 8064 402 7537 7768 8066
subst 8024 8025 7894 8063 8067
refl 404
law 8069
subst 8023 403 7894 8068 8070
subst 7988 7989 7895 8022 8071
refl 405
law 8073
subst 7987 404 7895 8072 8074
subst 7892 7896 7530 7986 8075
refl 406
law 8077
subst 7891 405 7530 8076 8078
subst 7525 7873 7810 7890 8079
subst 7525 7810 7531 7872 8080
subst 7525 7531 408 7809 8081
gen 8082
gen 8083
gen 8084
mp 412 7519 8085
intro 8086
* 1076 5
* 7469 1
s 8089
= 8088 8090
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
= 58 364
imp 8098 89
all 8099
spec 3567 193 997
spec 220 1 997
mp 220 8101 8102
= 113 127
imp 8104 89
all 8105
imp 8106 89
imp 635 186
imp 954 8108
spec 2707 17 2708
spec 8109 112 8110
+ 193 5
= 8112 17
spec 421 5 997
+ 6 17
= 8115 1
+ 51 13
+ 168 5
= 1 8118
= 8118 1
+ 51 17
+ 8121 5
= 8122 1
+ 51 18
= 8124 216
refl 7032
law 8126
subst 8125 8 13 5756 8127
+ 8121 1
+ 51 25
= 8129 8130
spec 7575 5 7576
spec 8131 1 8132
subst 8123 7032 8117 8128 8133
= 8118 13
= 168 1
+ 5 51
spec 4854 51 4855
+ 17 51
= 1 8139
= 8139 1
+ 5 0
s 8142
+ 17 0
s 8144
= 8145 193
add0 5
law 8147
refl 8143
law 8149
subst 8146 8142 5 8148 8150
addS 5 0
law 8152
subst 8141 8143 6 8151 8153
refl 8137
law 8155
subst 8140 8137 6 8154 8156
subst 8136 8137 5707 8138 8157
refl 7
law 8159
subst 8135 6 5707 8158 8160
subst 8120 7573 8117 8134 8161
subst 8119 7 8117 8162 8160
+ 216 5
spec 7575 1 7576
spec 7574 5 8165
= 8115 42
= 6 1
+ 1 51
spec 15 1 997
spec 14 51 8170
= 1 8137
= 8137 1
+ 1 0
s 8174
= 8143 193
add0 1
law 8177
refl 8175
law 8179
subst 8176 8174 1 8178 8180
addS 1 0
law 8182
subst 8173 8175 193 8181 8183
refl 8169
law 8185
subst 8172 8169 193 8184 8186
subst 8168 8169 216 8171 8187
refl 8112
law 8189
subst 8167 193 216 8188 8190
subst 8116 8164 8117 8166 8191
subst 8116 8117 7 8163 8192
subst 8116 7 17 997 8193
mp 8113 8114 8194
intro 8195
mp 423 8111 8196
mp 8107 8197 997
mp 4876 8103 8198
* 1888 5
s 7440
= 8200 8201
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
* 1076 1
* 1075 1075
* 1075 8210
s 8211
= 8209 8212
imp 8213 89
all 8214
= 216 1075
imp 8216 89
all 8217
imp 8218 89
spec 346 380 997
= 216 568
imp 8221 89
all 8222
imp 8223 89
imp 229 8224
imp 5055 8225
spec 236 168 997
spec 8226 364 8227
mp 5051 8228 5087
mp 3611 8229 997
mp 8219 8220 8230
* 1911 5
s 7423
= 8232 8233
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
* 561 17
* 561 1887
* 8241 8242
+ 8243 5
* 1888 8244
= 8245 8201
imp 8246 89
all 8247
imp 8248 89
* 283 5
* 283 1075
* 8250 8251
+ 8252 1
spec 8238 8253 997
* 1076 8253
* 7469 8252
s 8256
= 8255 8257
spec 8247 8252 997
= 8245 1
* 1076 8252
+ 8261 8209
* 1888 8243
+ 8263 8200
= 8264 1
+ 8261 8212
* 1887 1887
* 1887 8267
s 8268
+ 8263 8269
= 8270 1
* 513 8252
s 8272
+ 8261 8273
* 2645 8243
s 8275
+ 8263 8276
= 8277 1
+ 1076 513
* 8279 8252
s 8280
+ 1888 2645
* 8282 8243
s 8283
* 1 8243
s 8285
= 8284 8286
= 1 7439
= 7439 1
+ 283 168
* 8290 512
s 8291
+ 561 283
* 8293 519
s 8294
= 8295 1
+ 1075 513
s 8297
= 1 8282
+ 1888 1
+ 1887 1
s 8301
= 8300 8302
spec 11 1075 997
spec 8303 513 8304
refl 8279
law 8306
subst 8299 8279 8298 8305 8307
= 8295 193
* 8293 1
+ 571 288
= 8310 8311
+ 563 5
* 8313 1
+ 4298 59
= 8314 8315
all 8316
spec 80 283 997
spec 8317 168 8318
spec 8312 512 8319
refl 8292
law 8321
subst 8309 8291 8297 8320 8322
subst 8296 8298 8279 8308 8323
* 1 519
s 8325
= 7439 8326
+ 283 17
s 8328
= 1 8293
addS 283 17
law 8331
refl 8290
law 8333
subst 8330 8290 8329 8332 8334
= 563 193
+ 561 112
= 1 8337
refl 8328
law 8339
subst 8338 8328 127 997 8340
refl 561
law 8342
subst 8336 127 8328 8341 8343
subst 5719 8329 8290 8335 8344
refl 7469
law 8346
subst 8327 561 8290 8345 8347
subst 8289 8292 8279 8324 8348
subst 8288 7469 8279 8349 8347
refl 8281
law 8351
subst 8287 8279 7469 8350 8352
+ 8261 8272
s 8354
+ 8263 8275
s 8356
= 8357 193
= 1 8283
* 8282 1
* 1888 1
* 2645 1
+ 8361 8362
= 8360 8363
+ 1911 5
* 8365 1
* 1911 1
+ 8367 59
= 8366 8368
all 8369
spec 80 1076 997
spec 8370 513 8371
spec 8364 8252 8372
refl 8280
law 8374
subst 8359 8280 8354 8373 8375
refl 8355
law 8377
subst 8358 8354 8280 8376 8378
addS 8261 8272
law 8380
subst 8278 8355 8281 8379 8381
subst 8278 8281 8257 8353 8382
+ 8263 193
= 8270 8384
= 1 8275
= 8275 1
* 168 8250
* 512 8251
* 8388 8389
* 519 8242
* 1 8391
= 8392 8268
* 283 8241
= 1 8394
= 8394 1
* 168 5
* 283 8397
* 283 17
* 561 8399
= 8400 571
refl 8398
law 8402
subst 8401 8397 512 997 8403
+ 7897 6174
+ 6198 8405
+ 5 8406
= 1 8400
= 8400 1
+ 5 6198
* 6343 8410
* 5689 6181
= 8412 1
+ 8410 8405
+ 6181 1
+ 17 7592
= 8415 8416
spec 5446 6198 5447
spec 8417 8405 8418
* 51 8410
* 112 8410
+ 8420 8421
* 51 6181
* 127 6181
+ 8423 8424
= 8425 1
+ 8410 8421
+ 6181 8424
= 8428 8415
= 8424 1
+ 6174 7897
+ 1 6199
= 7560 8432
spec 15 6174 997
spec 8433 7897 8434
* 112 6198
+ 148 8436
* 127 6176
+ 146 8438
= 8439 1
+ 6174 8436
+ 6199 8438
= 8442 7560
= 8438 1
* 5 348
* 17 6169
= 8446 70
refl 8445
law 8448
subst 8447 348 6176 6594 8449
* 6174 17
* 6199 1
* 17 1851
= 8452 8453
spec 7625 112 7626
spec 8454 17 8455
* 148 17
* 146 112
= 8458 6689
refl 8457
law 8460
subst 8459 148 6174 6930 8461
= 1 8458
* 146 1
* 127 70
= 8464 8465
spec 6905 5 6906
spec 8466 17 8467
subst 8463 8457 8436 8468 8461
subst 8444 8457 8451 8462 8469
subst 8444 8451 8445 8456 8470
subst 8444 8445 7897 8450 8471
refl 8441
law 8473
subst 8443 8436 7897 8472 8474
+ 1 8438
= 8439 8476
refl 8437
law 8478
subst 8477 148 6174 6930 8479
subst 8440 8441 8431 8475 8480
* 127 25
+ 146 1851
= 8482 8483
* 364 8
+ 6052 1872
= 8485 8486
all 8487
spec 74 112 997
spec 8488 5 8489
spec 8484 6198 8490
subst 8430 8437 8431 8481 8491
subst 8430 8431 8405 8435 8492
refl 8427
law 8494
subst 8429 8421 8405 8493 8495
+ 1 8424
= 8425 8497
= 8423 1
* 51 6198
+ 725 8500
+ 5066 6976
= 8502 1
+ 5 8500
+ 17 6976
= 8505 25
spec 56 6198 997
refl 8504
law 8508
subst 8506 8500 6198 8507 8509
+ 1 6976
= 8502 8511
refl 8501
law 8513
subst 8512 725 5 6990 8514
subst 8503 8504 8410 8510 8515
spec 6997 6198 7003
subst 8499 8501 8410 8516 8517
refl 8422
law 8519
subst 8498 8420 8410 8518 8520
subst 8426 8427 8414 8496 8521
spec 7098 8410 7099
subst 8413 8422 8414 8522 8523
subst 8413 8414 8407 8419 8524
* 6343 8397
* 5689 8399
= 8527 7096
= 8399 1
* 8121 5
* 6343 17
= 8531 1
+ 725 69
+ 5066 348
= 8534 1
+ 5 69
+ 17 348
= 8537 25
refl 8536
law 8539
subst 8538 69 6198 7798 8540
= 8534 7922
refl 8533
law 8543
subst 8542 725 5 6990 8544
subst 8535 8536 8410 8541 8545
= 7077 7080
spec 5711 17 5712
spec 8547 5 8548
subst 8532 8533 8410 8546 8549
= 8399 2231
= 283 1
spec 3284 51 3285
= 1 6548
= 6548 1
= 6553 193
add0 17
law 8557
refl 8145
law 8559
subst 8556 8144 17 8558 8560
addS 17 0
law 8562
subst 8555 8145 168 8561 8563
refl 8139
law 8565
subst 8554 8139 168 8564 8566
subst 8552 8139 8121 8553 8567
refl 8397
law 8569
subst 8551 168 8121 8568 8570
subst 8529 8530 8410 8550 8571
refl 8526
law 8573
subst 8528 8397 8410 8572 8574
* 1 8399
= 8400 8576
subst 8577 283 6343 6566 8403
subst 8409 8526 8411 8575 8578
subst 8409 8411 8407 8525 8579
subst 8408 8398 8407 8580 8403
+ 5 6174
* 8121 8582
+ 17 6199
* 6343 8584
= 8585 1
+ 6198 7897
+ 8582 8587
+ 6176 7996
+ 8584 8589
= 8590 1
+ 6174 8587
+ 5 8592
+ 6199 8589
+ 17 8594
= 8595 25
= 8594 1
+ 6198 8431
+ 6199 7996
+ 6176 8599
= 8600 7592
refl 8598
law 8602
subst 8601 8431 8405 8435 8603
+ 6199 7592
+ 6176 7560
= 8605 8606
+ 6314 8
+ 6314 1
+ 5 8609
= 8608 8610
all 8611
spec 34 6174 997
spec 8612 6198 8613
spec 8607 7897 8614
subst 8597 8598 8406 8604 8615
refl 8593
law 8617
subst 8596 8592 8406 8616 8618
+ 8584 1
+ 17 7560
= 8620 8621
spec 5446 6174 5447
spec 8622 8587 8623
subst 8591 8593 8407 8619 8624
* 51 8582
* 17 8582
+ 8626 8627
* 51 8584
* 112 8584
+ 8629 8630
= 8631 1
+ 8582 8627
+ 8584 8630
= 8634 8620
= 8630 1
+ 69 8032
* 112 6199
+ 348 8638
= 8639 1
+ 6198 8032
+ 6176 8638
= 8642 7592
= 8638 1
* 6198 112
spec 7663 112 7664
* 348 127
= 8647 6043
refl 8042
law 8649
subst 8648 69 6198 7798 8650
= 1 8647
spec 7940 112 7941
subst 8652 8042 8032 8653 8650
subst 8644 8042 8645 8651 8654
subst 8644 8645 7897 8646 8655
refl 8641
law 8657
subst 8643 8032 7897 8656 8658
+ 1 8638
= 8639 8660
refl 8637
law 8662
subst 8661 69 6198 7798 8663
subst 8640 8641 8587 8659 8664
* 112 25
+ 348 238
= 8666 8667
spec 6401 5 6402
spec 8668 6174 8669
subst 8636 8637 8587 8665 8670
refl 8633
law 8672
subst 8635 8627 8587 8671 8673
+ 1 8630
= 8631 8675
= 8629 1
+ 725 7700
* 51 6199
+ 5066 8679
= 8680 1
+ 5 7700
+ 17 8679
= 8683 25
spec 56 6174 997
refl 8682
law 8686
subst 8684 7700 6174 8685 8687
+ 1 8679
= 8680 8689
refl 8678
law 8691
subst 8690 725 5 6990 8692
subst 8681 8682 8582 8688 8693
spec 6997 6174 7003
subst 8677 8678 8582 8694 8695
refl 8628
law 8697
subst 8676 8626 8582 8696 8698
subst 8632 8633 8588 8674 8699
spec 8547 8582 8548
subst 8586 8628 8588 8700 8701
subst 8586 8588 8407 8625 8702
* 8121 8250
* 6343 8241
= 8705 7077
= 8241 1
* 6343 5
* 5689 17
= 8709 1
+ 725 148
+ 5066 146
= 8712 1
+ 5 148
+ 17 146
= 8715 25
refl 8714
law 8717
subst 8716 148 6174 6930 8718
+ 1 146
= 8712 8720
refl 8711
law 8722
subst 8721 725 5 6990 8723
subst 8713 8714 8582 8719 8724
spec 7098 5 7099
subst 8710 8711 8582 8725 8726
= 8241 2231
refl 8250
law 8729
subst 8728 283 6343 6566 8730
subst 8707 8708 8582 8727 8731
refl 8704
law 8733
subst 8706 8250 8582 8732 8734
* 1 8241
= 8394 8736
refl 8388
law 8738
subst 8737 168 8121 8568 8739
subst 8396 8704 8583 8735 8740
subst 8396 8583 8407 8703 8741
subst 8396 8407 8398 8581 8742
subst 8396 8398 1075 8404 8743
subst 8395 8388 1075 8744 8739
* 1887 1
= 8746 8268
= 1 8391
= 8391 1
* 512 283
* 8750 1075
* 519 561
* 8752 1887
* 1 1887
= 8753 8754
* 519 1
= 8756 8325
spec 66 512 997
spec 8757 283 8758
refl 8751
law 8760
subst 8755 8750 1075 8759 8761
= 1 8753
* 8752 1
* 519 571
= 8764 8765
* 690 5
* 8767 1
* 690 59
= 8768 8769
all 8770
spec 86 512 997
spec 8771 283 8772
spec 8766 1075 8773
subst 8763 8751 8389 8774 8761
subst 8749 8751 8210 8762 8775
refl 8389
law 8777
subst 8748 8389 8210 8776 8778
refl 8211
law 8780
subst 8747 8210 8389 8779 8781
subst 8393 1075 8388 8745 8782
* 8241 1
* 2645 8784
* 8394 8756
= 8785 8786
* 5162 59
* 690 1
* 568 8789
= 8788 8790
all 8791
* 4294 59
* 2978 70
= 8793 8794
all 8795
all 8796
spec 354 168 997
spec 8797 512 8798
spec 8792 8250 8799
spec 8787 8251 8800
subst 8387 8390 8211 8783 8801
refl 8272
law 8803
subst 8386 8272 8211 8802 8804
refl 8266
law 8806
subst 8385 8211 8272 8805 8807
subst 8271 8274 8257 8383 8808
+ 8263 1
= 8264 8810
refl 8262
law 8812
subst 8811 8209 8212 997 8813
subst 8265 8266 8257 8809 8814
+ 8243 1
* 1888 8816
+ 8263 8361
= 8817 8818
* 1911 8
+ 8232 8367
= 8820 8821
all 8822
spec 74 1076 997
spec 8823 8252 8824
spec 8819 1 8825
subst 8260 8262 8257 8815 8826
mp 8258 8259 8827
intro 8828
mp 8249 8254 8829
intro 8830
mp 8240 997 8831
intro 8832
gen 8833
mp 8215 8231 8834
intro 8835
dne 8836
mp 8208 997 8837
intro 8838
gen 8839
mp 8100 8199 8840
intro 8841
dne 8842
mp 8097 997 8843
intro 8844
gen 8845
mp 378 997 8846
intro 8847
dne 8848
intro 8849
intro 8850
intro 8851
intro 8852
gen 8853
gen 8854
gen 8855
gen 8856
mp 401 8087 8857
intro 8858
* 6169 69
= 8860 1
* 112 83
* 112 69
* 127 8863
= 8864 1
* 112 6501
* 146 148
= 1 8867
spec 8466 70 8467
refl 350
law 8870
subst 8868 350 8866 8869 8871
= 8864 1851
= 8863 1
* 17 148
= 1 8875
= 8875 1
= 8875 70
refl 6501
law 8879
subst 8878 70 2231 7649 8880
subst 8877 8030 7893 8051 8881
subst 8876 6501 7893 8882 8880
* 17 64
= 8436 1
* 1 69
= 8445 59
refl 8886
law 8888
subst 8887 69 6198 7798 8889
* 2231 5
spec 7641 5 7642
* 70 5
= 8457 2231
refl 8893
law 8895
subst 8894 70 2231 7649 8896
= 1 8457
spec 7624 5 7654
subst 8898 8893 8884 8899 8896
subst 8885 8893 8891 8897 8900
subst 8885 8891 8886 8892 8901
subst 8885 8886 7893 8890 8902
= 8863 238
refl 83
law 8905
subst 8904 59 64 2234 8906
subst 8874 8884 7893 8903 8907
subst 8874 7893 6501 8883 8908
refl 8862
law 8910
subst 8873 83 6501 8909 8911
subst 8865 8866 350 8872 8912
spec 6904 59 6907
subst 8861 8862 350 8913 8914
gen 8915
gen 8916
gen 8917
gen 8918
mp 355 8859 8919
intro 8920
spec 337 1 997
mp 229 8922 997
* 168 1
* 17 7526
s 8925
= 8924 8926
imp 8927 89
all 8928
imp 8929 89
s 59
* 6 8931
= 8932 341
spec 8928 8931 997
s 64
* 193 8935
* 1 1
* 1 8937
s 8938
= 8936 8939
subst 3869 5 193 997 3871
s 6
* 6 5
s 8943
* 8942 8944
= 8945 1
+ 8937 8938
+ 8937 8947
+ 8937 8948
+ 1 8949
+ 1 8950
+ 1 8951
+ 51 8952
+ 51 8953
* 193 193
* 193 8955
s 8956
* 6 6
* 6 8958
s 8959
= 1 8960
= 8960 1
+ 8953 51
+ 339 340
+ 339 8964
+ 339 8965
+ 5 8966
+ 5 8967
+ 5 8968
+ 51 8969
+ 8970 51
= 8971 1
+ 8952 51
+ 51 8973
+ 8969 51
+ 51 8975
= 8976 216
= 8975 1
+ 51 8951
+ 1 8979
spec 7033 8951 7035
+ 8951 51
+ 1 8982
+ 8968 51
+ 5 8984
= 8985 8
= 8984 1
+ 51 8950
+ 1 8988
spec 7033 8950 7035
+ 8950 51
+ 1 8991
+ 8967 51
+ 5 8993
= 8994 8
= 8993 1
+ 51 8949
+ 1 8997
spec 7033 8949 7035
+ 8949 51
+ 1 9000
+ 8966 51
+ 5 9002
= 9003 8
= 9002 1
+ 51 8948
+ 8937 9006
+ 339 216
+ 339 1
+ 51 9009
= 9008 9010
+ 7526 8
+ 7526 1
+ 5 9013
= 9012 9014
all 9015
spec 34 8937 997
spec 9016 51 9017
spec 9011 8948 9018
+ 8948 51
+ 8937 9020
+ 8965 51
+ 339 9022
= 9023 9009
= 9022 1
+ 51 8947
+ 8937 9026
spec 9011 8947 9018
+ 8947 51
+ 8937 9029
+ 8964 51
+ 339 9031
= 9032 9009
= 9031 1
+ 51 8938
+ 8937 9035
spec 9011 8938 9018
+ 8938 51
+ 8937 9038
+ 340 51
+ 339 9040
= 9041 9009
+ 340 1
+ 1 340
= 9043 9044
spec 15 8938 997
spec 9045 51 9046
refl 9039
law 9048
subst 9042 9038 9035 9047 9049
+ 8964 1
+ 339 9043
= 9051 9052
+ 7526 5
+ 9054 1
= 9055 9012
all 9056
spec 23 8937 997
spec 9057 8938 9058
spec 9053 51 9059
subst 9034 9039 9036 9050 9060
subst 9034 9036 9026 9037 9061
refl 9030
law 9063
subst 9033 9029 9026 9062 9064
+ 8965 1
+ 339 9051
= 9066 9067
spec 9057 8947 9058
spec 9068 51 9069
subst 9025 9030 9027 9065 9070
subst 9025 9027 9006 9028 9071
refl 9021
law 9073
subst 9024 9020 9006 9072 9074
+ 8966 1
+ 339 9066
= 9076 9077
spec 9057 8948 9058
spec 9078 51 9079
subst 9005 9021 9007 9075 9080
subst 9005 9007 8997 9019 9081
refl 9001
law 9083
subst 9004 9000 8997 9082 9084
+ 8967 1
+ 5 9076
= 9086 9087
spec 22 8949 5489
spec 9088 51 9089
subst 8996 9001 8998 9085 9090
subst 8996 8998 8988 8999 9091
refl 8992
law 9093
subst 8995 8991 8988 9092 9094
+ 8968 1
+ 5 9086
= 9096 9097
spec 22 8950 5489
spec 9098 51 9099
subst 8987 8992 8989 9095 9100
subst 8987 8989 8979 8990 9101
refl 8983
law 9103
subst 8986 8982 8979 9102 9104
+ 8969 1
+ 5 9096
= 9106 9107
spec 22 8951 5489
spec 9108 51 9109
subst 8978 8983 8980 9105 9110
subst 8978 8980 8953 8981 9111
refl 8974
law 9113
subst 8977 8973 8953 9112 9114
+ 8970 1
+ 51 9106
= 9116 9117
spec 7575 8952 7576
spec 9118 51 9119
subst 8972 8974 8954 9115 9120
s 8953
= 1 8971
+ 8953 0
s 9124
+ 8970 0
s 9126
= 9127 193
add0 8953
law 9129
refl 9125
law 9131
subst 9128 9124 8953 9130 9132
addS 8953 0
law 9134
subst 8972 9125 9122 9133 9135
refl 8963
law 9137
subst 9123 8963 9122 9136 9138
= 8960 193
= 8959 1
+ 1 8937
+ 1 9142
+ 51 9143
* 216 9144
+ 5 339
+ 5 9146
+ 51 9147
* 5707 9148
= 9149 1
+ 1 8948
+ 9144 9151
+ 5 8965
+ 9148 9153
= 9154 1
+ 9143 9151
+ 51 9156
+ 9147 9153
+ 51 9158
= 9159 216
= 9158 1
+ 9142 9151
+ 1 9162
+ 9146 9153
+ 5 9164
= 9165 8
= 9164 1
+ 8937 9151
+ 1 9168
+ 339 9153
+ 5 9170
= 9171 8
+ 339 8
+ 5 9009
= 9173 9174
spec 9016 1 9017
spec 9175 8948 9176
refl 9169
law 9178
subst 9172 9168 8950 9177 9179
+ 9146 1
= 9181 9174
spec 22 8937 5489
spec 9182 9151 9183
subst 9167 9169 8951 9180 9184
refl 9163
law 9186
subst 9166 9162 8951 9185 9187
+ 9147 1
+ 5 9181
= 9189 9190
spec 22 9142 5489
spec 9191 9151 9192
subst 9161 9163 8952 9188 9193
refl 9157
law 9195
subst 9160 9156 8952 9194 9196
+ 9148 1
+ 51 9189
= 9198 9199
spec 7575 9143 7576
spec 9200 9151 9201
subst 9155 9157 8953 9197 9202
* 51 9144
* 1 9144
+ 9204 9205
* 51 9148
* 5 9148
+ 9207 9208
= 9209 1
+ 9144 9205
+ 9148 9208
= 9212 9198
= 9208 1
* 1 9143
+ 52 9215
* 5 9147
+ 5540 9217
= 9218 1
+ 1 9215
+ 5 9217
= 9221 8
= 9217 1
* 1 9142
+ 8937 9224
* 5 9146
+ 339 9226
= 9227 9009
* 5 8
+ 339 59
= 9229 9230
spec 73 1 5594
spec 9231 8937 9232
refl 9225
law 9234
subst 9228 9224 8947 9233 9235
spec 9231 9142 9232
subst 9223 9225 8948 9236 9237
refl 9220
law 9239
subst 9222 9215 8948 9238 9240
+ 1 9217
= 9218 9242
refl 9216
law 9244
subst 9243 52 1 5602 9245
subst 9219 9220 9151 9241 9246
spec 5609 9143 5610
subst 9214 9216 9151 9247 9248
refl 9211
law 9250
subst 9213 9205 9151 9249 9251
+ 1 9208
= 9209 9253
= 9207 1
* 51 9143
+ 7697 9256
* 51 9147
+ 7697 9258
= 9259 1
+ 51 9256
+ 51 9258
= 9262 216
= 9258 1
* 51 9142
+ 55 9265
* 51 9146
+ 725 9267
= 9268 1
+ 1 9265
+ 5 9267
= 9271 8
= 9267 1
* 51 8937
+ 55 9274
* 51 339
+ 725 9276
= 9277 1
+ 1 9274
+ 5 9276
= 9280 8
spec 56 8937 997
refl 9279
law 9283
subst 9281 9274 8937 9282 9284
+ 1 9276
= 9277 9286
refl 9275
law 9288
subst 9287 55 1 6104 9289
subst 9278 9279 9142 9285 9290
spec 7001 1 7002
spec 7000 8937 9292
subst 9273 9275 9142 9291 9293
refl 9270
law 9295
subst 9272 9265 9142 9294 9296
+ 1 9267
= 9268 9298
refl 9266
law 9300
subst 9299 55 1 6104 9301
subst 9269 9270 9143 9297 9302
spec 7000 9142 9292
subst 9264 9266 9143 9303 9304
refl 9261
law 9306
subst 9263 9256 9143 9305 9307
+ 1 9258
= 9259 9309
refl 9257
law 9311
subst 9310 7697 51 7712 9312
subst 9260 9261 9144 9308 9313
spec 7719 9143 7720
subst 9255 9257 9144 9314 9315
refl 9206
law 9317
subst 9254 9204 9144 9316 9318
subst 9210 9211 9152 9252 9319
spec 5711 1 5712
spec 5710 9144 9321
subst 9150 9206 9152 9320 9322
subst 9150 9152 8953 9203 9323
* 216 8955
* 5707 8958
= 9326 5708
= 8958 1
* 216 216
* 5707 5707
= 9330 1
+ 216 9142
spec 7574 9142 8165
* 1 216
+ 7717 9334
* 51 5707
* 5 5707
+ 9336 9337
= 9338 1
+ 216 9334
+ 5707 9337
= 9341 7573
= 9337 1
+ 52 8937
+ 5540 339
+ 1 339
= 9345 9346
refl 9344
law 9348
subst 9347 52 1 5602 9349
spec 5609 1 5610
subst 9343 9344 9142 9350 9351
refl 9340
law 9353
subst 9342 9334 9142 9352 9354
+ 1 9337
= 9338 9356
= 9336 1
+ 7697 725
= 9359 1
+ 51 55
+ 51 725
= 9362 216
refl 9361
law 9364
subst 9363 55 1 6104 9365
+ 1 725
= 9359 9367
refl 7718
law 9369
subst 9368 7697 51 7712 9370
subst 9360 9361 216 9366 9371
spec 7719 1 7720
subst 9358 7718 216 9372 9373
refl 9335
law 9375
subst 9357 7717 216 9374 9376
subst 9339 9340 9332 9355 9377
spec 5710 216 9321
subst 9331 9335 9332 9378 9379
subst 9331 9332 9144 9333 9380
* 216 193
* 5707 6
= 9383 5708
refl 9382
law 9385
subst 9384 193 216 8188 9386
* 1 6
= 8958 9388
refl 8955
law 9390
subst 9389 193 216 8188 9391
subst 9328 9382 9329 9387 9392
subst 9328 9329 9144 9381 9393
refl 9325
law 9395
subst 9327 8955 9144 9394 9396
* 1 8958
= 8959 9398
refl 8956
law 9400
subst 9399 193 216 8188 9401
subst 9141 9325 9145 9397 9402
subst 9141 9145 8953 9324 9403
refl 8957
law 9405
subst 9140 8956 8953 9404 9406
subst 8962 9122 8963 9139 9407
subst 8962 8963 8954 9121 9408
subst 8961 8957 8954 9409 9406
+ 51 216
+ 51 9142
* 9411 9412
+ 51 5707
+ 51 9146
* 9414 9415
= 9416 1
+ 1 9151
+ 51 9418
+ 9412 9419
+ 5 9153
+ 51 9421
+ 9415 9422
= 9423 1
+ 9142 9419
+ 51 9425
+ 9146 9422
+ 51 9427
= 9428 216
= 9427 1
+ 8937 9419
+ 1 9431
+ 339 9422
+ 5 9433
= 9434 8
= 9433 1
+ 8937 9418
+ 51 9437
+ 339 9421
+ 51 9439
= 9440 216
= 9439 1
spec 9175 9151 9176
subst 9442 9169 8951 9180 9443
refl 9438
law 9445
subst 9441 9437 8951 9444 9446
spec 9011 9418 9018
subst 9436 9438 8979 9447 9448
refl 9432
law 9450
subst 9435 9431 8979 9449 9451
spec 9182 9419 9183
subst 9430 9432 8980 9452 9453
subst 9430 8980 8953 8981 9454
refl 9426
law 9456
subst 9429 9425 8953 9455 9457
+ 9415 1
+ 51 9181
= 9459 9460
spec 7575 9142 7576
spec 9461 9419 9462
subst 9424 9426 8954 9458 9463
* 51 9412
* 216 9412
+ 9465 9466
* 51 9415
* 5707 9415
+ 9468 9469
= 9470 1
+ 9412 9466
+ 9415 9469
= 9473 9459
= 9469 1
+ 1 8947
+ 9412 9476
+ 5 8964
+ 9415 9478
= 9479 1
+ 9142 9476
+ 51 9481
+ 9146 9478
+ 51 9483
= 9484 216
= 9483 1
+ 8937 9476
+ 1 9487
+ 339 9478
+ 5 9489
= 9490 8
spec 9175 8947 9176
refl 9488
law 9493
subst 9491 9487 9151 9492 9494
spec 9182 9476 9183
subst 9486 9488 9418 9495 9496
refl 9482
law 9498
subst 9485 9481 9418 9497 9499
spec 9461 9476 9462
subst 9480 9482 9419 9500 9501
* 1 9412
+ 9465 9503
* 5 9415
+ 9468 9505
= 9506 1
+ 9412 9503
+ 9415 9505
= 9509 9459
= 9505 1
+ 52 9224
+ 5540 9226
= 9513 1
+ 1 9224
+ 5 9226
= 9516 8
refl 9515
law 9518
subst 9517 9224 8947 9233 9519
+ 1 9226
= 9513 9521
refl 9512
law 9523
subst 9522 52 1 5602 9524
subst 9514 9515 9476 9520 9525
spec 5609 9142 5610
subst 9511 9512 9476 9526 9527
refl 9508
law 9529
subst 9510 9503 9476 9528 9530
+ 1 9505
= 9506 9532
= 9468 1
+ 7697 9265
+ 7697 9267
= 9536 1
+ 51 9265
+ 51 9267
= 9539 216
refl 9538
law 9541
subst 9540 9265 9142 9294 9542
= 9536 9298
refl 9535
law 9545
subst 9544 7697 51 7712 9546
subst 9537 9538 9412 9543 9547
spec 7719 9142 7720
subst 9534 9535 9412 9548 9549
refl 9504
law 9551
subst 9533 9465 9412 9550 9552
subst 9507 9508 9477 9531 9553
spec 5710 9412 9321
subst 9475 9504 9477 9554 9555
subst 9475 9477 9419 9502 9556
refl 9472
law 9558
subst 9474 9466 9419 9557 9559
+ 1 9469
= 9470 9561
refl 9467
law 9563
subst 9562 9465 9412 9550 9564
subst 9471 9472 9420 9560 9565
* 9414 1
+ 55 5708
= 9567 9568
spec 5711 216 5712
spec 9569 9412 9570
subst 9417 9467 9420 9566 9571
subst 9417 9420 8954 9464 9572
* 193 1
s 9574
* 9411 9575
* 9414 8944
= 9577 9567
= 8944 1
+ 9142 51
+ 9146 51
= 9581 1
+ 51 8937
+ 1 9583
spec 7033 8937 7035
+ 8937 51
+ 1 9586
+ 339 51
+ 5 9588
= 9589 8
= 9009 9346
spec 15 8937 997
spec 9591 51 9592
refl 9587
law 9594
subst 9590 9586 9583 9593 9595
spec 9182 51 9183
subst 9582 9587 9584 9596 9597
subst 9582 9584 9412 9585 9598
s 9142
= 1 9581
+ 9142 0
s 9602
+ 9146 0
s 9604
= 9605 193
add0 9142
law 9607
refl 9603
law 9609
subst 9606 9602 9142 9608 9610
addS 9142 0
law 9612
subst 9582 9603 9600 9611 9613
refl 9580
law 9615
subst 9601 9580 9600 9614 9616
= 8944 193
= 8943 1
* 216 1
* 5707 5
= 9621 1
+ 55 8937
+ 725 339
= 9624 9346
refl 9623
law 9626
subst 9625 55 1 6104 9627
spec 5710 1 9321
subst 9622 9623 9142 9628 9629
= 8943 64
refl 9574
law 9632
subst 9631 193 216 8188 9633
subst 9619 9620 9142 9630 9634
refl 9575
law 9636
subst 9618 9574 9142 9635 9637
subst 9579 9600 9580 9617 9638
subst 9579 9580 9412 9599 9639
refl 9576
law 9641
subst 9578 9575 9412 9640 9642
* 1 8944
= 8945 9644
s 193
= 8942 1
+ 216 51
+ 5707 51
= 9649 1
+ 51 8169
+ 51 8137
= 9652 216
refl 9651
law 9654
subst 9653 8169 216 8171 9655
spec 7574 51 8165
subst 9650 9651 9411 9656 9657
s 216
= 1 9649
+ 216 0
s 9661
+ 5707 0
s 9663
= 9664 193
add0 216
law 9666
refl 9662
law 9668
subst 9665 9661 216 9667 9669
addS 216 0
law 9671
subst 9650 9662 9659 9670 9672
refl 9648
law 9674
subst 9660 9648 9659 9673 9675
= 8942 193
refl 9646
law 9678
subst 9677 193 216 8188 9679
subst 9647 9659 9648 9676 9680
subst 9647 9648 9411 9658 9681
* 9646 9575
refl 9683
law 9684
subst 9645 9646 9411 9682 9685
subst 8946 9576 9413 9643 9686
subst 8946 9413 8954 9573 9687
subst 8946 8954 8957 9410 9688
subst 8940 193 5 8941 9689
mp 8933 8934 9690
intro 9691
mp 8930 997 9692
intro 9693
gen 9694
mp 196 8923 9695
intro 9696
dne 9697
intro 9698
gen 9699
mp 347 8921 9700
intro 9701
spec 198 1 997
= 0 1
imp 9704 89
imp 229 9705
spec 189 0 997
spec 9706 1 9707
mp 229 9708 997
subst 4302 1 0 997 4420
mp 9704 9709 9710
intro 9711
mp 192 9703 9712
intro 9713
gen 9714
mp 338 9702 9715
intro 9716
imp 316 89
all 9718
= 4106 17
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
imp 616 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
* 193 5
spec 300 9730 997
spec 9729 17 9731
imp 624 89
all 9733
imp 9734 89
spec 9733 1 997
imp 4113 624
* 381 1
+ 9738 5
= 9739 512
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
imp 958 9744
imp 9745 89
imp 9746 967
all 9747
= 309 519
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
imp 307 9753
imp 9754 89
= 519 318
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 307 9760
imp 9761 89
imp 9755 9762
all 9763
all 9764
spec 329 112 997
spec 9765 17 9766
spec 9748 5 9767
spec 9737 1 9768
mp 316 9769 997
mp 325 9736 9770
intro 9771
mp 9735 997 9772
intro 9773
gen 9774
mp 9719 9732 9775
intro 9776
dne 9777
gen 9778
gen 9779
gen 9780
mp 336 9717 9781
intro 9782
mp 315 997 4236
intro 9784
dne 9785
mp 307 997 9786
mp 313 997 997
intro 9788
intro 9789
mp 315 997 9790
intro 9791
dne 9792
spec 464 1 997
= 1 4249
subst 9795 309 127 997 4257
subst 2765 309 318 4258 9796
mp 319 9794 9797
intro 9798
mp 466 997 9799
intro 9800
gen 9801
mp 312 9793 9802
intro 9803
dne 9804
mp 322 9787 9805
intro 9806
intro 9807
gen 9808
gen 9809
gen 9810
gen 9811
mp 330 9783 9812
intro 9813
= 289 168
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
imp 287 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
imp 299 9824
all 9825
= 7 168
imp 9827 89
all 9828
imp 9829 89
+ 8924 5
= 9831 0
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
imp 9830 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
ind 299
+ 58 0
= 9843 0
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
imp 220 9848
imp 9849 89
spec 9839 0 997
mp 220 997 8102
* 193 0
+ 9853 0
= 9854 0
spec 9845 0 997
* 6 0
+ 9857 0
= 9858 1
mul0 193
law 9860
add0 9853
law 9862
subst 9859 9853 0 9861 9863
mp 9855 9856 9864
intro 9865
mp 9847 9852 9866
intro 9867
mp 9850 9851 9868
intro 9869
mp 9841 9842 9870
+ 571 5
= 9872 283
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
imp 7190 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
mp 293 997 997
intro 9883
intro 9884
mp 295 997 9885
intro 9886
dne 9887
+ 4298 5
= 9889 561
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
imp 759 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
= 6 283
imp 9900 89
s 168
+ 9902 1
= 9903 561
imp 9904 89
all 9905
imp 9906 89
+ 571 168
= 9908 283
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
imp 9907 9913
imp 9914 89
spec 9897 6 997
imp 8136 89
+ 777 1
= 9918 5
imp 9919 89
all 9920
imp 9921 89
imp 9917 9922
imp 1557 9923
spec 210 6 997
spec 9924 283 9925
mp 1459 9926 997
mp 9901 9927 997
mp 9907 997 9928
+ 288 6
= 9930 168
spec 9910 1 997
+ 568 168
= 9933 1
s 289
s 4280
= 9936 193
refl 9935
law 9938
subst 9937 289 17 997 9939
addS 288 5
law 9941
subst 9934 9935 168 9940 9942
mp 9931 9932 9943
intro 9944
mp 9912 9929 9945
intro 9946
mp 9915 9916 9947
intro 9948
mp 9899 997 9949
intro 9950
+ 571 0
= 9952 283
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
imp 5055 9957
imp 9958 89
spec 9897 0 997
spec 220 112 997
mp 5055 997 9961
* 283 193
+ 9963 0
= 9964 168
spec 9954 193 997
+ 4721 0
= 9967 1
+ 288 283
= 4565 1
+ 64 1
+ 64 168
= 9971 9972
= 1 561
= 1 168
refl 6
law 9976
subst 9975 6 283 997 9977
refl 283
law 9979
subst 9974 283 6 9978 9980
+ 58 6
refl 9982
law 9983
subst 9973 6 283 9981 9984
subst 9970 9930 168 9943 9985
mulS 283 1
law 9987
add0 9963
law 9989
subst 9968 9963 9969 9988 9990
subst 9968 9969 168 9986 9991
mp 9965 9966 9992
intro 9993
mp 9956 9962 9994
intro 9995
mp 9959 9960 9996
intro 9997
mp 9899 997 9998
intro 9999
mp 9901 9951 10000
intro 10001
dne 10002
mp 9899 997 10003
intro 10004
gen 10005
mp 292 9888 10006
intro 10007
dne 10008
intro 10009
mp 295 997 4455
intro 10011
dne 10012
mp 287 10010 10013
mp 9882 997 10014
intro 10015
gen 10016
mp 298 997 10017
intro 10018
dne 10019
intro 10020
gen 10021
mp 9826 9871 10022
gen 10023
mp 301 9814 10024
intro 10025
= 8 283
imp 10027 89
all 10028
imp 10029 89
imp 10030 268
imp 229 10031
all 10032
imp 10033 272
imp 10034 89
imp 10035 89
imp 229 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
imp 280 10041
all 10042
= 8 0
imp 10044 89
all 10045
imp 10046 89
imp 10047 268
imp 229 10048
all 10049
imp 10050 200
imp 10051 89
imp 10052 89
imp 229 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
ind 280
= 59 168
imp 10060 89
all 10061
imp 10062 89
imp 10047 10063
imp 229 10064
all 10065
imp 102 89
imp 10066 10067
imp 10068 89
imp 10069 89
imp 220 10070
imp 10071 89
spec 10056 193 997
= 216 0
imp 10074 89
all 10075
imp 10076 89
spec 181 0 997
imp 108 229
imp 225 10079
all 10080
spec 125 51 997
spec 10081 1 10082
spec 10080 0 10083
mp 229 10084 997
mp 10047 10085 997
mp 10077 10078 10086
intro 10087
dne 10088
intro 10089
intro 10090
gen 10091
mp 10066 997 10092
mp 102 10093 4088
intro 10094
mp 10069 9852 10095
intro 10096
mp 10072 10073 10097
intro 10098
mp 10058 10059 10099
= 8 561
imp 10101 89
all 10102
imp 10103 89
imp 10104 268
imp 229 10105
all 10106
imp 635 89
imp 10107 10108
imp 10109 89
imp 10110 89
imp 229 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
* 5 168
= 216 10117
imp 10118 89
all 10119
imp 10120 89
* 17 283
= 59 10122
imp 10123 89
all 10124
imp 10125 89
imp 10030 10126
imp 229 10127
all 10128
= 113 10117
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
imp 10129 10134
imp 10135 89
imp 10136 89
imp 10121 10137
imp 10138 89
spec 10114 9388 997
= 216 168
imp 10141 89
all 10142
imp 10143 89
spec 236 1 997
spec 235 6 10145
mp 229 10146 997
spec 220 5 997
mp 10144 10147 10148
mp 10121 997 10149
imp 9975 89
= 70 112
imp 10152 89
all 10153
imp 10154 89
= 70 148
imp 10156 89
all 10157
imp 10158 89
imp 10155 10159
spec 249 1 997
spec 248 5 10161
spec 10160 168 10162
imp 363 416
imp 229 10164
spec 10165 1 997
mp 229 10166 997
spec 251 17 7404
spec 209 168 4828
mp 10030 10169 997
mp 10151 10170 997
mp 287 10168 10171
mp 264 10167 10172
mp 268 10163 10173
mp 10126 997 10174
intro 10175
= 64 10117
spec 10124 5 997
= 2231 10122
subst 4302 1 168 997 4420
* 1 283
= 288 10181
spec 66 168 997
spec 10182 5 10183
subst 10179 168 1 10180 10184
mp 10177 10178 10185
intro 10186
mp 10126 997 10187
intro 10188
mp 10151 10176 10189
intro 10190
dne 10191
intro 10192
intro 10193
gen 10194
mp 10129 997 10195
= 8 10117
imp 10197 89
all 10198
imp 10199 89
spec 3276 1 3277
spec 4995 9388 10201
mp 121 10202 997
spec 259 1 997
spec 258 6 10204
mp 10144 10205 10148
mp 10200 10203 10206
mp 10133 10196 10207
intro 10208
mp 10136 10150 10209
intro 10210
mp 10139 10140 10211
intro 10212
intro 10213
mp 121 997 997
intro 10215
intro 10216
mp 273 997 10217
intro 10218
dne 10219
mp 121 10214 10220
intro 10221
mp 271 997 997
intro 10223
intro 10224
mp 273 997 10225
intro 10226
dne 10227
mp 271 10222 10228
intro 10229
mp 274 997 997
intro 10231
intro 10232
mp 276 997 10233
intro 10234
dne 10235
mp 274 10230 10236
intro 10237
mp 276 997 3424
intro 10239
dne 10240
mp 229 10238 10241
intro 10242
mp 277 10243 997
mp 10116 997 10244
intro 10245
gen 10246
mp 279 997 10247
intro 10248
dne 10249
intro 10250
gen 10251
mp 10043 10100 10252
gen 10253
mp 282 10026 10254
intro 10255
+ 5543 1
= 10257 69
imp 10258 89
all 10259
imp 10260 89
= 25 5543
imp 10262 89
all 10263
imp 10264 89
= 113 6388
imp 10266 89
all 10267
imp 10268 89
+ 6388 1
= 10270 5
imp 10271 89
all 10272
imp 10273 89
imp 10274 121
imp 10269 10275
spec 4996 5540 4997
spec 10276 59 10277
= 5 5540
spec 4835 5540 4836
= 1 5543
refl 5540
law 10282
subst 10281 5540 5 5566 10283
mp 10279 10280 10284
mp 10265 10278 10285
= 10270 148
imp 10287 89
all 10288
imp 10289 89
imp 229 10290
imp 7216 10291
= 147 2317
imp 10293 89
all 10294
imp 10295 89
imp 108 10296
imp 5047 10297
all 10298
= 2062 112
imp 10300 89
all 10301
imp 10302 89
+ 2319 1
= 10304 148
imp 10305 89
all 10306
imp 10307 89
imp 108 10308
imp 10303 10309
all 10310
all 10311
spec 157 5 997
spec 10312 5 10313
spec 10299 51 10314
spec 10292 1 10315
mp 3455 10316 3457
mp 229 10317 997
mp 10261 10286 10318
intro 10319
gen 10320
gen 10321
mp 260 10256 10322
intro 10323
+ 8139 1
= 10325 8137
imp 10326 89
all 10327
imp 10328 89
= 6266 18
imp 10330 89
all 10331
imp 10332 89
imp 10333 4993
all 10334
spec 166 5 997
spec 10335 1 10336
spec 164 51 10337
= 169 8137
imp 10339 89
all 10340
imp 10341 89
= 10325 168
imp 10343 89
all 10344
imp 10345 89
+ 6548 1
= 10347 283
imp 10348 89
all 10349
imp 10350 89
= 10347 5
imp 10352 89
all 10353
imp 10354 89
imp 1557 10355
imp 10351 10356
+ 5720 1
= 10358 17
imp 10359 89
all 10360
imp 10361 89
= 10358 5
imp 10363 89
all 10364
imp 10365 89
imp 108 10366
imp 10362 10367
all 10368
spec 125 8137 997
spec 10369 6 10370
spec 10357 8169 10371
= 8137 6
imp 8141 10355
spec 110 8137 997
spec 10374 6 10375
subst 9975 6 5707 8158 9977
subst 8141 5707 6 10377 8138
mp 10373 10376 10378
mp 10346 10372 10379
= 7 8137
imp 10381 89
all 10382
imp 10383 89
= 665 168
imp 10385 89
all 10386
imp 10387 89
imp 186 1557
imp 10388 10389
spec 1570 193 1571
spec 10390 8169 10391
mp 173 10392 997
= 193 8169
imp 8168 186
spec 110 193 997
spec 10395 8169 10396
subst 8172 8169 216 8171 8186
subst 8168 216 8169 10398 8188
mp 10394 10397 10399
mp 10384 10393 10400
mp 10342 10380 10401
mp 10329 10338 10402
intro 10403
gen 10404
gen 10405
mp 253 10324 10406
intro 10407
= 1851 348
imp 10409 89
all 10410
imp 10411 89
* 112 64
= 10413 69
spec 10410 64 997
* 127 6198
= 10416 1
* 238 5
* 2317 17
= 10419 2231
refl 10418
law 10421
subst 10420 238 17 997 10422
= 1 10419
spec 6905 1 6906
spec 6431 5 10425
subst 10424 10418 10413 10426 10422
subst 10417 10418 69 10423 10427
mp 10414 10415 10428
intro 10429
mp 10412 997 10430
intro 10431
gen 10432
mp 241 997 10433
intro 10434
dne 10435
intro 10436
gen 10437
gen 10438
gen 10439
mp 250 10408 10440
intro 10441
+ 7697 1
= 10443 69
imp 10444 89
all 10445
imp 10446 89
= 216 7697
imp 10448 89
all 10449
imp 10450 89
= 10443 5
imp 10452 89
all 10453
imp 10454 89
imp 10455 229
imp 10451 10456
spec 10081 7697 10082
spec 10457 59 10458
= 51 7697
= 51 1
imp 10461 229
spec 110 51 997
spec 10462 7697 10463
= 1 7697
refl 7697
law 10466
subst 10465 7697 51 7712 10467
mp 10460 10464 10468
mp 10451 10459 10469
= 10443 148
imp 10471 89
all 10472
imp 10473 89
imp 229 10474
imp 493 10475
= 5067 2317
imp 10477 89
all 10478
imp 10479 89
imp 108 10480
imp 359 10481
all 10482
spec 5082 5 5083
spec 10483 51 10484
spec 10476 1 10485
mp 225 10486 997
mp 229 10487 997
mp 10447 10470 10488
intro 10489
intro 10490
gen 10491
gen 10492
mp 237 10442 10493
intro 10494
imp 97 220
spec 175 0 997
spec 10496 1 10497
mp 97 10498 7172
gen 10499
mp 221 10495 10500
intro 10501
spec 1570 1 1571
spec 2706 5 10503
spec 3841 1 3842
mp 108 10505 997
mp 187 10506 997
mp 186 10504 10507
mp 204 10508 997
mp 1544 1545 10509
intro 10510
dne 10511
intro 10512
intro 10513
gen 10514
gen 10515
mp 215 10502 10516
intro 10517
mp 192 9703 997
= 562 112
imp 10520 89
all 10521
imp 10522 89
spec 10521 1 997
+ 561 5
= 10525 1
= 1 133
refl 135
law 10528
subst 10527 135 17 997 10529
subst 2107 17 135 10530 2224
= 10525 128
+ 51 3283
+ 112 193
+ 127 6
= 1 10535
= 10535 1
+ 112 216
+ 127 5707
= 10539 1
+ 51 113
+ 51 3091
= 10542 216
spec 5945 1 5946
refl 10541
law 10545
subst 10543 113 3283 10544 10546
+ 127 216
+ 51 128
= 10548 10549
spec 5957 51 5958
spec 10550 1 10551
subst 10540 10541 10533 10547 10552
= 10535 128
refl 10534
law 10555
subst 10554 193 216 8188 10556
subst 10537 10538 10533 10553 10557
subst 10536 10534 10533 10558 10556
+ 6343 1
+ 5689 5
= 10561 1
+ 5689 1
= 10563 10549
spec 7575 112 7576
spec 10564 1 10565
subst 10562 10541 10533 10547 10566
= 10525 13
refl 665
law 10569
subst 10568 283 6343 6566 10570
subst 10526 10560 10533 10567 10571
subst 10526 10533 10534 10559 10572
subst 10532 193 5 8941 10573
subst 10526 135 17 10531 10574
mp 2701 10524 10575
intro 10576
mp 10523 997 10577
intro 10578
gen 10579
mp 196 10519 10580
intro 10581
dne 10582
mp 2704 997 10583
intro 10584
= 112 113
= 1 6552
refl 8144
law 10588
subst 10587 8144 17 8558 10589
subst 10586 0 1 9710 10590
subst 2132 25 5 997 10591
mp 37 997 10592
intro 10593
dne 10594
mp 2704 997 10595
intro 10596
mp 192 10585 10597
intro 10598
dne 10599
mp 2704 997 10600
intro 10601
gen 10602
mp 107 997 10603
intro 10604
dne 10605
intro 10606
intro 10607
gen 10608
gen 10609
mp 211 10518 10610
intro 10611
imp 186 89
= 8 168
imp 10614 89
all 10615
imp 10616 89
imp 10613 10617
all 10618
imp 206 10619
all 10620
imp 97 89
imp 10622 10047
all 10623
ind 206
mp 97 997 7172
intro 10626
dne 10627
intro 10628
gen 10629
mp 10624 10625 10630
= 25 283
imp 10632 89
all 10633
imp 10634 89
spec 175 1 997
spec 174 17 10636
imp 10108 363
spec 10638 1 997
= 562 6
imp 10640 89
all 10641
imp 10642 89
imp 635 10643
spec 175 17 997
spec 10644 1 10645
mp 121 10646 997
subst 1567 193 5 8941 10647
mp 2704 997 10648
intro 10649
mp 272 10639 10650
mp 264 10637 10651
subst 10104 193 5 8941 10652
mp 10635 997 10653
intro 10654
gen 10655
mp 196 10519 10656
intro 10657
dne 10658
mp 10617 997 10659
intro 10660
spec 97 6 997
subst 10030 0 1 9710 10662
mp 10617 997 10663
intro 10664
mp 192 10661 10665
intro 10666
dne 10667
intro 10668
gen 10669
intro 10670
gen 10671
mp 10621 10631 10672
mp 207 10612 10673
intro 10674
= 193 0
imp 10676 89
= 6 193
imp 10678 89
all 10679
imp 10680 89
imp 10677 10681
imp 198 10682
all 10683
= 0 0
imp 10685 89
= 0 193
imp 10687 89
all 10688
imp 10689 89
imp 10686 10690
ind 198
refl 0
law 10693
mp 10685 997 10694
intro 10695
dne 10696
intro 10697
mp 10691 10692 10698
= 193 193
spec 10679 1 997
refl 193
law 10702
mp 10700 10701 10703
intro 10704
intro 10705
intro 10706
gen 10707
mp 10684 10699 10708
mp 199 10675 10709
intro 10710
mp 186 10504 997
spec 110 1 997
spec 109 5 10713
subst 3869 5 1 997 3871
mp 4302 10714 10715
mp 204 10712 10716
mp 1544 1545 10717
intro 10718
intro 10719
gen 10720
gen 10721
mp 190 10711 10722
intro 10723
nz 1
law 10725
+ 5 193
= 10727 8142
+ 1 6
= 10729 8174
= 6 0
imp 10730 10731
+ 1 168
= 10733 13
= 168 5
imp 10734 10735
all 10736
spec 46 193 997
spec 10737 0 10738
spec 10732 5 10739
+ 17 6
= 10741 1
= 1 8144
refl 8142
law 10744
subst 10743 8142 5 8148 10745
subst 8120 5 8142 10746 997
+ 17 5707
= 10748 1
+ 17 216
= 10750 8130
spec 5798 51 5799
spec 10751 1 10752
subst 10749 7032 8117 8128 10753
= 10741 25
refl 10727
law 10756
subst 10755 193 216 8188 10757
subst 10742 7031 8117 10754 10758
subst 10742 8117 7 8163 10759
subst 10742 7 8142 10747 10760
mp 10728 10740 10761
mp 10676 10726 10762
mp 89 997 10763
intro 10764
gen 10765
mp 179 997 10766
intro 10767
dne 10768
intro 10769
gen 10770
mp 182 10724 10771
intro 10772
spec 10386 1 997
+ 283 5
= 10775 193
= 1 135
refl 25
law 10778
subst 10777 25 5 997 10779
subst 3869 5 25 10780 3871
= 10775 1
+ 51 42
s 25
s 135
= 1 10785
= 10785 1
+ 42 51
+ 5 112
+ 10789 51
= 10790 1
+ 1 8121
spec 7033 17 7035
+ 1 8139
+ 5 6548
= 10795 8
refl 10794
law 10797
subst 10796 8139 8121 8553 10798
+ 10789 1
= 10800 5796
spec 22 17 5489
spec 10801 51 10802
subst 10791 10794 10792 10799 10803
subst 10791 10792 10783 10793 10804
s 42
= 1 10790
+ 42 0
s 10808
+ 10789 0
s 10810
= 10811 193
add0 42
law 10813
refl 10809
law 10815
subst 10812 10808 42 10814 10816
addS 42 0
law 10818
subst 10791 10809 10806 10817 10819
refl 10788
law 10821
subst 10807 10788 10806 10820 10822
= 10785 193
spec 3284 1 3285
refl 10784
law 10826
subst 10824 25 42 10825 10827
subst 10787 10806 10788 10823 10828
subst 10787 10788 10783 10805 10829
subst 10786 10784 10783 10830 10827
+ 6343 5
= 10832 1
+ 51 135
= 10834 216
refl 8130
law 10836
subst 10835 25 42 10825 10837
= 10560 10541
spec 7575 17 7576
spec 10839 1 10840
subst 10833 8130 10783 10838 10841
= 10775 13
refl 169
law 10844
subst 10843 168 8121 8568 10845
subst 10782 8129 10783 10842 10846
subst 10782 10783 10784 10831 10847
subst 10776 25 5 10781 10848
mp 170 10774 10849
intro 10850
mp 10388 997 10851
intro 10852
gen 10853
mp 107 997 10854
intro 10855
dne 10856
intro 10857
gen 10858
gen 10859
mp 176 10773 10860
intro 10861
spec 130 1 997
+ 113 5
= 10864 18
= 6266 113
= 3091 112
imp 10866 10867
= 2948 8
= 2947 5
imp 10869 10870
all 10871
spec 40 113 997
spec 10872 17 10873
spec 10868 5 10874
+ 3091 17
= 10876 1
+ 1 10789
+ 133 5
= 1 10879
= 10879 1
+ 17 127
+ 10882 5
= 10883 1
+ 5 3283
spec 32 112 5814
+ 17 3091
= 10887 25
refl 5796
law 10889
subst 10888 113 3283 10544 10890
+ 10882 1
+ 17 128
= 10892 10893
spec 5446 112 5447
spec 10894 1 10895
subst 10884 5796 10885 10891 10896
subst 10884 10885 10878 10886 10897
= 10879 13
spec 5945 5 5946
refl 159
law 10901
subst 10899 135 10789 10900 10902
subst 10881 10800 10878 10898 10903
subst 10880 159 10878 10904 10902
+ 3283 5
+ 5 127
+ 10907 17
= 10908 1
+ 1 135
+ 5 133
= 10911 8
refl 10910
law 10913
subst 10912 135 10789 10900 10914
+ 10907 1
= 10916 5966
spec 22 112 5489
spec 10917 5 10918
subst 10909 10910 10878 10915 10919
= 10876 42
refl 10864
law 10922
subst 10921 113 3283 10544 10923
subst 10877 10906 10878 10920 10924
subst 10877 10878 159 10905 10925
subst 10877 159 18 997 10926
mp 10865 10875 10927
mp 114 10863 10928
intro 10929
mp 132 997 10930
intro 10931
gen 10932
mp 162 997 10933
intro 10934
dne 10935
intro 10936
gen 10937
gen 10938
gen 10939
mp 167 10862 10940
intro 10941
* 364 112
+ 10943 1
= 10944 146
imp 10945 89
all 10946
imp 10947 89
* 512 127
+ 10949 1
= 10950 10943
imp 10951 89
all 10952
imp 10953 89
+ 6174 1851
+ 10943 10955
= 10956 146
spec 10952 10955 997
+ 6199 64
+ 10949 10959
= 10960 6689
= 1 5329
refl 475
law 10963
subst 10962 475 127 997 10964
subst 1856 127 475 10965 1858
* 5329 5
+ 6199 10967
+ 10949 10968
* 5329 1
= 10969 10970
= 1 3091
refl 113
law 10973
subst 10972 113 17 997 10974
subst 2107 17 113 10975 2224
= 10969 1
+ 6174 6314
+ 5370 10978
+ 64 10979
* 475 113
* 5329 3091
= 1 10982
= 10982 1
+ 5 364
* 10985 3283
+ 17 512
* 10987 10907
= 10988 1
+ 64 6174
+ 5370 6314
+ 10990 10991
+ 6198 6199
* 127 512
+ 5389 10994
+ 10993 10995
= 10996 1
+ 6174 10991
+ 64 10998
+ 6199 10995
+ 6198 11000
= 11001 6217
+ 6199 5416
+ 5389 7560
= 11003 11004
spec 8612 5370 8613
spec 11005 6314 11006
refl 10999
law 11008
subst 11002 10998 10979 11007 11009
+ 10993 1
+ 6198 7560
= 11011 11012
spec 6334 6174 6335
spec 11013 10991 11014
subst 10997 10999 10980 11010 11015
* 5 3283
* 364 3283
+ 11017 11018
* 17 10907
* 512 10907
+ 11020 11021
= 11022 1
+ 10990 11018
+ 10993 11021
= 11025 11011
= 11021 1
+ 1872 10943
+ 2331 10949
= 11029 1
+ 5370 10943
+ 5389 10949
= 11032 5416
spec 6031 112 6032
refl 11031
law 11035
subst 11033 10943 6314 11034 11036
+ 1 10949
= 11029 11038
refl 11028
law 11040
subst 11039 1872 5370 6033 11041
subst 11030 11031 10991 11037 11042
* 512 8
+ 2331 6030
= 11044 11045
* 519 8
* 519 5
+ 11048 8756
= 11047 11049
all 11050
spec 74 364 997
spec 11051 1 11052
spec 11046 112 11053
subst 11027 11028 10991 11043 11054
refl 11024
law 11056
subst 11026 11018 10991 11055 11057
+ 1 11021
= 11022 11059
= 11020 1
+ 59 6174
+ 69 6199
= 11063 8432
refl 11062
law 11065
subst 11064 59 64 2234 11066
spec 5557 1 5558
spec 72 112 11068
subst 11061 11062 10990 11067 11069
refl 11019
law 11071
subst 11060 11017 10990 11070 11072
subst 11023 11024 10992 11058 11073
* 10987 1
+ 70 6030
= 11075 11076
* 135 1
+ 238 59
= 11078 11079
all 11080
spec 80 5 997
spec 11081 364 11082
spec 11077 3283 11083
subst 10989 11019 10992 11074 11084
subst 10989 10992 10980 11016 11085
* 10985 113
* 10987 3091
= 11088 11075
refl 11087
law 11090
subst 11089 113 3283 10544 11091
* 1 3091
= 10982 11093
spec 5651 5 5652
refl 10981
law 11096
subst 11094 475 10985 11095 11097
subst 10984 11087 10986 11092 11098
subst 10984 10986 10980 11086 11099
subst 10983 10981 10980 11100 11097
+ 5370 6174
+ 64 11102
+ 6314 11103
+ 5389 6199
+ 6198 11105
+ 10994 11106
= 11107 1
+ 6314 11102
+ 64 11109
+ 10994 11105
+ 6198 11111
= 11112 6217
= 11111 1
+ 6314 6174
+ 5370 11115
+ 10994 6199
+ 5389 11117
= 11118 5416
+ 10994 1
+ 1 10994
= 11120 11121
spec 15 6314 997
spec 11122 6174 11123
refl 11116
law 11125
subst 11119 11115 10978 11124 11126
+ 10994 5416
+ 5389 11120
= 11128 11129
* 364 519
+ 11131 8
+ 11131 1
+ 5 11133
= 11132 11134
all 11135
spec 34 6314 997
spec 11136 5370 11137
spec 11130 6174 11138
subst 11114 11116 10979 11127 11139
refl 11110
law 11141
subst 11113 11109 10979 11140 11142
+ 10994 6217
+ 6198 11120
= 11144 11145
spec 11136 64 11137
spec 11146 11102 11147
subst 11108 11110 10980 11143 11148
* 475 1
+ 6174 11150
+ 6314 11151
+ 10994 10968
= 11153 11120
= 10968 1
+ 64 5370
+ 6174 11156
+ 6198 5389
+ 6199 11158
= 11159 1
+ 6174 5370
+ 64 11161
+ 6199 5389
+ 6198 11163
= 11164 6217
spec 8433 5370 8434
refl 11162
law 11167
subst 11165 11161 11102 11166 11168
+ 6199 6217
= 11170 11012
spec 8612 64 8613
spec 11171 5370 11172
subst 11160 11162 11103 11169 11173
= 10968 7560
= 10967 1
* 10985 1
* 10987 5
= 11178 1
+ 59 1872
+ 69 2331
= 11181 1
+ 64 1872
+ 6198 2331
= 11184 6217
refl 11183
law 11186
subst 11185 1872 5370 6033 11187
= 11181 6037
refl 11180
law 11190
subst 11189 59 64 2234 11191
subst 11182 11183 11156 11188 11192
spec 11077 1 11083
subst 11179 11180 11156 11193 11194
= 10967 64
refl 11150
law 11197
subst 11196 475 10985 11095 11198
subst 11176 11177 11156 11195 11199
refl 11151
law 11201
subst 11175 11150 11156 11200 11202
subst 11155 11157 11103 11174 11203
refl 11152
law 11205
subst 11154 11151 11103 11204 11206
+ 1 10968
= 10969 11208
+ 10943 11151
refl 11210
law 11211
subst 11209 10943 6314 11034 11212
subst 10977 11152 11104 11207 11213
subst 10977 11104 10980 11149 11214
subst 10977 10980 10981 11101 11215
subst 10971 113 17 10976 11216
subst 10961 475 127 10966 11217
mp 10957 10958 11218
intro 11219
mp 10954 997 11220
intro 11221
gen 11222
mp 116 997 11223
intro 11224
dne 11225
mp 10948 997 11226
intro 11227
gen 11228
mp 131 997 11229
intro 11230
dne 11231
intro 11232
intro 11233
gen 11234
gen 11235
gen 11236
gen 11237
mp 158 10942 11238
intro 11239
+ 364 112
+ 11241 1
= 11242 133
imp 11243 89
all 11244
imp 11245 89
+ 512 127
+ 11247 1
= 11248 11241
imp 11249 89
all 11250
imp 11251 89
+ 11241 8
= 11253 133
spec 11250 8 997
+ 11247 18
= 11256 3283
+ 5329 1
= 11256 11258
= 11256 1
+ 112 364
+ 5 11261
+ 1 11262
+ 475 113
+ 5329 3091
= 1 11265
= 11265 1
+ 10985 3283
+ 10987 10907
= 11269 1
+ 1 11261
+ 5 11271
spec 32 11261 5814
+ 364 3283
+ 5 11274
+ 512 10907
+ 17 11276
= 11277 25
= 11276 1
+ 1 11241
+ 5 11247
= 11281 8
spec 5651 112 5652
refl 11280
law 11284
subst 11282 11241 11261 11283 11285
+ 512 8
+ 5 3019
= 11287 11288
+ 519 8
+ 5 2689
= 11290 11291
all 11292
spec 34 364 997
spec 11293 1 11294
spec 11289 112 11295
subst 11279 11280 11271 11286 11296
refl 11275
law 11298
subst 11278 11274 11271 11297 11299
+ 10987 1
+ 17 3019
= 11301 11302
spec 5446 364 5447
spec 11303 3283 11304
subst 11270 11275 11272 11300 11305
subst 11270 11272 11263 11273 11306
+ 10985 113
+ 10987 3091
= 11309 11301
refl 11308
law 11311
subst 11310 113 3283 10544 11312
+ 1 3091
= 11265 11314
refl 11264
law 11316
subst 11315 475 10985 11095 11317
subst 11267 11308 11268 11313 11318
subst 11267 11268 11263 11307 11319
subst 11266 11264 11263 11320 11317
+ 11261 13
+ 127 512
+ 11323 5498
= 11324 1
+ 1 10985
+ 112 11326
+ 5 10987
+ 127 11328
= 11329 1
+ 112 10985
+ 1 11331
+ 127 10987
+ 5 11333
= 11334 8
+ 127 25
= 11336 10893
spec 5957 5 5958
spec 11337 364 11338
refl 11332
law 11340
subst 11335 11331 11262 11339 11341
spec 5967 10985 5968
subst 11330 11332 11263 11342 11343
+ 364 13
+ 112 11345
+ 512 5498
+ 127 11347
= 11348 128
= 11347 1
+ 1 475
+ 5 5329
= 11352 8
refl 11351
law 11354
subst 11353 475 10985 11095 11355
spec 11289 5 11295
subst 11350 11351 11326 11356 11357
refl 11346
law 11359
subst 11349 11345 11326 11358 11360
+ 11323 1
+ 127 3019
= 11362 11363
+ 475 1
= 11365 5954
all 11366
spec 23 112 997
spec 11367 364 11368
spec 11364 13 11369
subst 11325 11346 11327 11361 11370
subst 11325 11327 11263 11344 11371
+ 11261 8
+ 11323 18
= 11374 11362
refl 11373
law 11376
subst 11375 8 13 5756 11377
+ 1 18
= 11256 11379
refl 11253
law 11381
subst 11380 11241 11261 11283 11382
subst 11260 11373 11322 11378 11383
subst 11260 11322 11263 11372 11384
subst 11260 11263 11264 11321 11385
subst 11259 113 17 10976 11386
subst 11257 475 127 10966 11387
mp 11254 11255 11388
intro 11389
mp 11252 997 11390
intro 11391
gen 11392
mp 116 997 11393
intro 11394
dne 11395
mp 11246 997 11396
intro 11397
gen 11398
mp 131 997 11399
intro 11400
dne 11401
intro 11402
intro 11403
gen 11404
gen 11405
gen 11406
gen 11407
mp 145 11240 11408
intro 11409
= 5965 17
spec 10301 8 997
+ 364 18
= 11413 1
= 11413 13
= 1 2947
subst 11416 3091 112 997 3098
refl 112
law 11418
subst 7359 112 3091 11417 11419
+ 1 10907
+ 2947 5
= 1 11422
= 11422 1
+ 3280 5
= 11425 1
+ 5 4282
spec 32 127 5814
+ 17 475
= 11429 25
spec 5721 1 5722
refl 5966
law 11432
subst 11430 128 4282 11431 11433
+ 3280 1
+ 17 2062
= 11435 11436
spec 5446 127 5447
spec 11437 1 11438
subst 11426 5966 11427 11434 11439
subst 11426 11427 11421 11428 11440
= 11422 13
spec 5721 5 5722
refl 6266
law 11444
subst 11442 3091 10907 11443 11445
subst 11424 10916 11421 11441 11446
subst 11423 6266 11421 11447 11445
+ 127 13
+ 364 5498
= 11450 1
+ 5 2947
= 11452 8
refl 11314
law 11454
subst 11453 3091 10907 11443 11455
all 11289
spec 34 127 997
spec 11457 1 11458
spec 5956 5 11459
subst 11451 11314 11421 11456 11460
= 11413 2062
refl 5965
law 11463
subst 11462 8 13 5756 11464
subst 11414 11449 11421 11461 11465
subst 11414 11421 6266 11448 11466
subst 11415 3091 112 11420 11467
subst 11414 113 17 10976 11468
mp 11411 11412 11469
intro 11470
mp 10303 997 11471
intro 11472
gen 11473
mp 116 997 11474
intro 11475
dne 11476
mp 4993 997 11477
intro 11478
gen 11479
mp 116 997 11480
intro 11481
dne 11482
intro 11483
intro 11484
gen 11485
gen 11486
gen 11487
mp 126 11410 11488
intro 11489
= 8142 1
spec 106 0 997
= 8144 1
subst 11493 5 1 997 8148
mp 11491 11492 11494
intro 11495
intro 11496
gen 11497
gen 11498
mp 111 11490 11499
intro 11500
= 8169 193
spec 100 51 997
= 1 6
subst 11504 193 216 8188 10703
subst 8173 216 193 11505 8171
mp 11502 11503 11506
intro 11507
gen 11508
mp 103 11501 11509
intro 11510
spec 95 1 997
spec 3 1 997
mp 3 11512 11513
intro 11514
gen 11515
mp 98 11511 11516
intro 11517
= 8174 1
spec 90 0 997
mp 11519 11520 8178
intro 11521
gen 11522
mp 93 11518 11523
intro 11524
* 69 193
* 5 193
* 17 11527
= 11526 11528
imp 84 11529
all 11530
* 59 0
* 1 0
* 5 11533
= 11532 11534
ind 84
* 69 0
= 11537 1
* 5 0
* 17 0
= 11540 70
= 1 11539
mul0 1
law 11543
refl 11533
law 11545
subst 11542 11533 0 11544 11546
refl 11539
law 11548
subst 11541 0 11533 11547 11549
= 1 11540
mul0 5
law 11552
subst 11551 11539 0 11553 11549
subst 9704 11539 11534 11550 11554
mul0 59
law 11556
subst 11538 0 11534 11555 11557
mp 11535 11536 11558
* 348 6
= 11560 1
+ 82 69
* 348 5
+ 11563 348
= 11564 1
+ 83 69
+ 8863 348
= 11567 1
+ 59 5
* 17 11569
+ 69 17
* 112 11571
= 11572 238
* 17 6
= 1 11574
mulS 5 1
law 11576
refl 11527
law 11578
subst 11575 11527 11569 11577 11579
refl 11570
law 11581
subst 11573 11569 11527 11580 11582
= 1 11572
+ 69 1
* 112 11585
+ 8863 238
= 11586 11587
spec 6401 59 6402
spec 11588 5 11589
subst 11584 11570 11566 11590 11582
subst 11568 11570 11528 11583 11591
= 11564 7922
refl 11562
law 11594
subst 11593 82 83 997 11595
subst 11565 11566 11528 11592 11596
mulS 69 1
law 11598
subst 11561 11562 11528 11597 11599
intro 11600
gen 11601
mp 11531 11559 11602
gen 11603
gen 11604
mp 87 11525 11605
intro 11606
+ 112 17
* 11608 5
= 11609 1
* 1 18
* 5 11608
= 11612 1
+ 2231 64
+ 6174 6198
= 11615 1
+ 70 64
+ 148 6198
+ 148 1
= 11618 11619
spec 66 1 997
spec 65 5 11621
refl 11617
law 11623
subst 11620 64 59 11622 11624
+ 1 6198
= 11615 11626
spec 65 17 11621
refl 11614
law 11629
subst 11627 2231 70 11628 11630
subst 11616 11617 77 11625 11631
* 5 113
+ 6174 59
= 11633 11634
spec 73 17 5594
spec 11635 5 11636
subst 11613 11614 77 11632 11637
* 11608 1
* 1 11608
= 11639 11640
spec 66 18 997
spec 11641 1 11642
subst 11610 11611 77 11638 11643
gen 11644
gen 11645
gen 11646
mp 81 11607 11647
intro 11648
* 17 10727
* 17 193
+ 69 11651
= 11650 11652
imp 72 11653
all 11654
* 5 8174
+ 59 11539
= 11656 11657
ind 72
* 17 8142
= 11660 1
= 69 1
+ 59 0
+ 69 0
= 11664 11585
refl 11663
law 11666
subst 11665 0 11539 11554 11667
= 1 11664
add0 59
law 11670
subst 11669 11663 59 11671 11667
subst 11662 11663 11657 11668 11672
= 11660 70
refl 11656
law 11675
subst 11674 8174 1 8178 11676
subst 11661 59 11657 11673 11677
mp 11658 11659 11678
* 112 10741
= 11680 1
* 17 9
s 18
* 112 11683
= 11684 1
+ 68 17
* 112 18
+ 11687 112
= 11688 1
+ 71 17
+ 348 148
+ 11691 112
= 11692 1
+ 70 17
+ 69 11694
+ 148 112
+ 348 11696
+ 348 1
= 11697 11698
* 112 6
= 1 11700
mulS 17 1
law 11702
refl 11651
law 11704
subst 11701 11651 11694 11703 11705
refl 11695
law 11707
subst 11699 11694 11651 11706 11708
+ 11691 1
+ 348 11619
= 11710 11711
+ 6169 5
+ 11713 1
+ 6169 8
= 11714 11715
all 11716
spec 23 69 997
spec 11717 70 11718
spec 11712 17 11719
subst 11693 11695 11652 11709 11720
= 11688 3283
refl 11686
law 11723
subst 11722 68 71 997 11724
subst 11689 11690 11652 11721 11725
mulS 17 8
law 11727
subst 11685 11686 11652 11726 11728
= 11680 238
addS 5 1
law 11731
refl 11650
law 11733
subst 11730 10727 9 11732 11734
subst 11681 11682 11652 11729 11735
intro 11736
gen 11737
mp 11655 11679 11738
gen 11739
gen 11740
mp 75 11649 11741
intro 11742
= 11527 9730
imp 65 11744
all 11745
= 11533 48
ind 65
= 11539 1
subst 2929 48 0 2927 2931
subst 11749 0 48 11750 11544
mp 11747 11748 11751
= 11574 1
= 11571 1
+ 64 5
* 6 17
= 1 11756
spec 62 1 997
spec 61 5 11758
refl 9730
law 11760
subst 11757 9730 11755 11759 11761
= 11571 42
refl 11569
law 11764
subst 11763 59 64 997 11765
subst 11754 11755 9730 11762 11766
subst 11753 11569 9730 11767 11577
intro 11768
gen 11769
mp 11746 11752 11770
gen 11771
mp 67 11743 11772
intro 11773
* 6 193
+ 11527 193
= 11775 11776
imp 61 11777
all 11778
+ 11533 0
= 9853 11780
ind 61
= 9857 1
+ 11539 0
= 1 11784
add0 11533
law 11786
refl 11780
law 11788
subst 11785 11780 11533 11787 11789
subst 9704 11533 11780 11790 11547
subst 11783 0 11780 11791 9861
mp 11781 11782 11792
* 168 6
= 11794 1
+ 8397 168
= 11796 1
+ 60 6
+ 69 5
+ 11799 168
= 11800 1
+ 60 5
s 11802
+ 11799 17
s 11804
= 11805 1
+ 11569 1
s 11807
+ 11571 5
s 11809
= 11810 1
+ 11569 193
+ 11571 6
= 11813 10729
refl 11812
law 11815
subst 11814 11569 11527 11580 11816
= 1 11813
addS 11569 1
law 11819
subst 11818 11812 11808 11820 11816
subst 11811 11812 11776 11817 11821
= 11805 193
+ 11799 1
+ 11585 5
= 11824 11825
+ 445 1
+ 11698 5
= 11827 11828
all 11829
spec 29 59 997
spec 11830 1 11831
spec 11826 5 11832
refl 11803
law 11834
subst 11823 11802 11807 11833 11835
subst 11806 11808 11776 11822 11836
addS 60 5
law 11838
subst 11801 11803 11776 11837 11839
= 11796 10733
subst 11841 58 60 997 9984
subst 11797 11798 11776 11840 11842
mulS 6 1
law 11844
subst 11795 9982 11776 11843 11845
intro 11846
gen 11847
mp 11779 11793 11848
gen 11849
mp 63 11774 11850
intro 11851
* 51 193
= 11853 193
imp 56 11854
all 11855
* 51 0
= 11857 0
ind 56
mul0 51
law 11860
mp 11858 11859 11861
* 51 6
= 11863 1
+ 55 51
+ 725 51
= 11866 1
+ 55 0
s 11868
+ 725 0
s 11870
= 11871 1
s 55
= 726 193
refl 11873
law 11875
subst 11874 55 1 997 11876
= 11871 193
add0 55
law 11879
refl 11869
law 11881
subst 11878 11868 55 11880 11882
subst 11872 11873 193 11877 11883
addS 55 0
law 11885
subst 11867 11869 193 11884 11886
mulS 51 1
law 11888
subst 11864 11865 193 11887 11889
intro 11890
gen 11891
mp 11856 11862 11892
mp 57 11852 11893
intro 11894
= 5540 1
+ 11533 1
+ 11539 5
= 11898 1
= 11898 13
refl 11897
law 11901
subst 11900 11533 0 11544 11902
subst 11899 2 1 11513 11903
mulS 1 0
law 11905
subst 11896 11897 1 11904 11906
gen 11907
mp 54 11895 11908
intro 11909
* 0 193
= 11911 0
imp 49 11912
all 11913
* 0 0
= 11915 0
ind 49
mul0 0
law 11918
mp 11916 11917 11919
* 0 6
= 11921 1
+ 48 0
+ 2928 0
= 11924 1
add0 48
law 11926
subst 11925 48 0 997 11927
mulS 0 1
law 11929
subst 11922 11923 0 11928 11930
intro 11931
gen 11932
mp 11914 11920 11933
mp 50 11910 11934
intro 11935
= 113 25
imp 11937 4279
= 128 8
= 127 5
imp 11939 11940
all 11941
spec 40 17 997
spec 11942 5 11943
spec 11938 1 11944
= 135 1
= 10789 1
spec 14 5 8170
subst 11947 13 8 11948 997
subst 11946 42 8 11949 10825
mp 36 11945 11950
intro 11951
gen 11952
gen 11953
gen 11954
mp 47 11936 11955
intro 11956
+ 17 193
= 11958 10727
imp 11959 37
imp 38 11960
all 11961
= 8142 8174
imp 11963 104
ind 38
subst 11493 8174 1 8178 997
subst 2926 8142 1 11966 10746
intro 11967
mp 11964 11965 11968
= 10784 9
inj 25 8
law 11971
+ 112 6
= 11973 1
subst 11974 10727 9 11732 997
= 1 11973
addS 17 1
law 11977
refl 11958
law 11979
subst 11976 11958 10784 11978 11980
subst 10787 11958 9 11975 11981
mp 11970 11972 11982
mp 36 997 11983
intro 11984
intro 11985
gen 11986
mp 11962 11969 11987
gen 11988
gen 11989
mp 41 11957 11990
intro 11991
+ 112 18
= 11993 1
+ 11608 5
= 11995 1
+ 5498 1
+ 17 112
+ 11998 1
= 11999 6244
spec 5446 17 5447
spec 12000 1 12001
= 11995 13
spec 3284 5 3285
refl 19
law 12005
subst 12003 18 5498 12004 12006
subst 11996 11997 31 12002 12007
= 1 11995
+ 11608 1
= 12010 6243
spec 6268 5 6269
spec 12011 1 12012
subst 12009 19 20 12013 12006
subst 11994 19 31 12008 12014
gen 12015
gen 12016
gen 12017
mp 35 11992 12018
intro 12019
+ 17 13
+ 135 17
= 1 12022
spec 6268 1 6269
spec 5445 5 12024
refl 26
law 12026
subst 12023 26 12021 12025 12027
= 11993 113
refl 20
law 12030
subst 12029 8 13 5756 12031
subst 11994 12021 26 12028 12032
subst 11996 20 26 12033 12013
gen 12034
gen 12035
gen 12036
mp 30 12020 12037
intro 12038
+ 18 193
+ 17 10727
= 12040 12041
imp 21 12042
all 12043
+ 8 0
+ 5 8174
= 12045 12046
ind 21
+ 18 0
= 12049 1
= 18 25
= 1 8142
refl 8174
law 12053
subst 12052 8174 1 8178 12054
refl 8
law 12056
subst 12051 1 8174 12055 12057
add0 8
law 12059
subst 12050 8 12046 12058 12060
mp 12047 12048 12061
+ 11608 6
= 12063 1
s 19
s 11995
= 12066 1
s 20
s 11993
= 12069 1
+ 17 9
+ 112 11683
= 12072 113
= 1 10741
subst 12074 10727 9 11732 10757
refl 12071
law 12076
subst 12073 9 10727 12075 12077
= 1 12072
addS 17 8
law 12080
subst 12079 12071 12068 12081 12077
subst 12070 12071 12041 12078 12082
= 12066 193
refl 12065
law 12085
subst 12084 19 20 997 12086
subst 12067 12068 12041 12083 12087
addS 18 1
law 12089
subst 12064 12065 12041 12088 12090
intro 12091
gen 12092
mp 12044 12062 12093
gen 12094
gen 12095
mp 24 12039 12096
intro 12097
= 10727 8112
imp 14 12099
all 12100
= 8174 2
ind 14
+ 0 5
= 1 12104
refl 2
law 12106
subst 12105 2 1 11513 12107
subst 11491 1 2 12108 8178
mp 12102 12103 12109
= 11683 1
s 13
= 1 8115
spec 11 1 997
spec 10 5 12114
subst 12113 8112 12112 12115 8190
= 11683 193
refl 9
law 12118
subst 12117 8 13 997 12119
subst 12111 12112 8112 12116 12120
subst 10742 9 8112 12121 11732
intro 12122
gen 12123
mp 12101 12110 12124
gen 12125
mp 16 12098 12126
intro 12127
+ 6 193
s 10727
= 12129 12130
imp 10 12131
all 12132
+ 193 0
= 12134 8175
ind 10
+ 6 0
= 12137 1
subst 10678 1 8174 12055 10703
add0 193
law 12140
subst 12138 193 8175 12139 12141
mp 12135 12136 12142
+ 168 6
= 12144 1
s 7
s 8118
= 12147 1
s 9
s 11683
= 12150 193
refl 12149
law 12152
subst 12151 9 10727 12075 12153
= 12147 193
refl 12146
law 12156
subst 12155 7 9 997 12157
subst 12148 12149 12130 12154 12158
addS 6 1
law 12160
subst 12145 12146 12130 12159 12161
intro 12162
gen 12163
mp 12133 12143 12164
gen 12165
mp 12 12128 12166
intro 12167
+ 0 193
= 12169 193
imp 3 12170
all 12171
+ 0 0
= 12173 0
ind 3
add0 0
law 12176
mp 12174 12175 12177
+ 0 6
= 12179 1
s 2
s 12104
= 12182 193
refl 12181
law 12184
subst 12183 2 1 997 12185
addS 0 1
law 12187
subst 12180 12181 193 12186 12188
intro 12189
gen 12190
mp 12172 12178 12191
mp 4 12168 12192"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 = 0) → False) → (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((n5 = 0) → False))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n10)))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))))))))))))))) → (((n3 = 0) → False) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((n5 = 0) → False)))))))))))) :=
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
