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
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
v n2
v n1
+ 8 9
= 10 2
imp 11 4
all 12
imp 13 4
= 8 2
imp 15 4
all 16
imp 17 4
= 9 2
imp 19 4
all 20
imp 21 4
imp 18 22
imp 22 18
imp 24 4
imp 23 25
imp 26 4
imp 14 27
imp 27 14
imp 29 4
imp 28 30
imp 31 4
all 32
all 33
s 0
s 35
* 36 1
= 9 37
imp 38 4
+ 37 35
= 9 40
imp 39 41
imp 42 4
all 43
imp 44 4
all 45
* 36 9
+ 47 35
= 48 2
imp 49 4
all 50
imp 51 4
imp 52 4
all 53
imp 54 4
imp 46 55
imp 56 4
imp 57 4
imp 34 58
imp 59 4
imp 60 4
imp 7 61
imp 62 4"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
+ 1 1
= 0 215
imp 216 83
all 217
imp 218 83
= 5 215
imp 220 83
all 221
imp 222 83
s 51
* 224 1
= 225 5
imp 226 83
all 227
imp 228 83
imp 223 229
imp 229 223
imp 231 83
imp 230 232
imp 233 83
all 234
= 8 0
imp 236 83
all 237
imp 238 83
imp 239 190
all 240
* 111 1
= 242 17
imp 243 83
all 244
imp 245 83
= 242 18
imp 247 83
all 248
imp 249 83
= 242 5
imp 251 83
all 252
imp 253 83
imp 250 254
imp 246 255
all 256
all 257
all 258
imp 250 246
imp 254 260
all 261
all 262
all 263
+ 17 147
+ 0 242
= 265 266
imp 267 83
all 268
imp 269 83
imp 270 83
all 271
imp 272 83
= 70 5
imp 274 83
all 275
imp 276 83
imp 273 277
all 278
all 279
v n5
* 281 5
+ 126 282
* 281 1
+ 111 284
= 283 285
imp 286 83
all 287
imp 288 83
imp 289 83
all 290
imp 291 83
+ 111 282
+ 17 284
= 293 294
imp 295 83
all 296
imp 297 83
imp 298 83
all 299
imp 300 83
= 283 294
imp 302 83
all 303
imp 304 83
imp 305 83
all 306
imp 307 83
imp 301 308
imp 292 309
all 310
all 311
all 312
all 313
* 126 5
+ 111 315
* 126 1
+ 17 317
= 316 318
imp 319 83
all 320
imp 321 83
imp 322 83
all 323
imp 324 83
+ 17 315
+ 111 317
= 326 327
imp 328 83
all 329
imp 330 83
imp 331 83
all 332
imp 333 83
imp 325 334
all 335
all 336
all 337
imp 277 273
all 339
all 340
+ 51 1
= 342 5
imp 343 83
all 344
imp 345 83
imp 346 196
all 347
= 342 6
imp 349 83
all 350
imp 351 83
all 352
s 111
= 7 354
imp 355 83
all 356
imp 357 83
* 354 1
+ 359 5
= 360 17
imp 361 83
all 362
imp 363 83
imp 364 83
imp 358 365
imp 366 83
imp 367 83
all 368
imp 369 83
all 370
all 371
= 7 111
imp 373 83
all 374
imp 375 83
+ 69 1
= 377 111
imp 378 83
imp 376 379
imp 380 83
imp 381 83
all 382
imp 383 83
imp 384 83
all 385
imp 386 83
imp 346 387
all 388
all 389
= 17 0
= 1 111
imp 391 392
= 342 111
imp 394 83
all 395
imp 396 83
+ 242 5
= 398 126
imp 399 83
all 400
imp 401 83
imp 402 83
imp 376 403
imp 404 83
imp 397 405
imp 406 83
imp 393 407
imp 408 83
imp 381 409
all 410
all 411
all 412
all 413
= 5 0
= 1 17
imp 415 416
= 342 17
imp 418 83
all 419
imp 420 83
= 7 17
imp 422 83
all 423
imp 424 83
+ 70 5
= 426 111
imp 427 83
all 428
imp 429 83
imp 430 83
imp 425 431
imp 432 83
imp 421 433
imp 434 83
imp 417 435
imp 436 83
imp 437 83
all 438
imp 439 83
all 440
all 441
imp 172 107
all 443
all 444
= 224 0
= 1 5
imp 446 447
= 342 224
imp 449 83
all 450
imp 451 83
= 7 224
imp 453 83
all 454
imp 455 83
+ 225 5
= 457 17
imp 458 83
all 459
imp 460 83
imp 461 83
imp 456 462
imp 463 83
imp 452 464
imp 465 83
imp 448 466
imp 467 83
= 1 51
imp 191 469
imp 468 470
all 471
all 472
imp 391 415
= 7 126
imp 475 83
all 476
imp 477 83
* 111 17
+ 479 1
= 480 126
imp 481 83
imp 478 482
imp 483 83
imp 484 83
all 485
imp 486 83
imp 397 487
imp 488 83
imp 474 489
imp 490 83
imp 381 491
all 492
all 493
all 494
all 495
imp 415 190
imp 421 384
imp 498 83
imp 497 499
imp 500 83
imp 501 83
all 502
imp 503 83
all 504
all 505
imp 199 425
all 507
all 508
s 126
+ 510 1
s 281
= 511 512
imp 513 83
all 514
imp 515 83
* 510 5
+ 517 111
= 518 281
* 510 1
+ 520 17
= 521 281
imp 522 203
imp 519 523
imp 516 524
all 525
all 526
all 527
all 528
all 529
all 530
+ 354 1
= 532 281
imp 533 83
all 534
imp 535 83
* 126 111
+ 537 17
= 538 281
imp 539 83
imp 536 540
imp 541 83
= 7 281
imp 543 83
all 544
imp 545 83
+ 315 1
= 547 281
imp 548 83
imp 546 549
imp 550 83
= 111 5
= 17 1
imp 553 83
imp 552 554
imp 555 83
imp 551 556
imp 542 557
all 558
all 559
all 560
all 561
all 562
all 563
imp 409 381
imp 491 565
imp 397 566
all 567
all 568
all 569
all 570
imp 409 378
imp 491 572
all 573
all 574
all 575
all 576
+ 126 242
= 265 578
imp 579 83
all 580
imp 581 83
imp 582 83
all 583
imp 584 83
imp 437 585
all 586
all 587
all 588
= 25 69
imp 590 83
all 591
imp 592 83
imp 346 593
all 594
all 595
imp 191 107
imp 277 597
all 598
all 599
+ 17 126
+ 601 282
+ 17 111
+ 603 284
= 602 604
imp 605 83
all 606
imp 607 83
imp 608 83
all 609
imp 610 83
imp 611 292
all 612
all 613
all 614
all 615
imp 292 611
all 617
all 618
all 619
all 620
+ 111 17
+ 622 317
= 316 623
imp 624 83
all 625
imp 626 83
imp 627 83
all 628
imp 629 83
imp 630 254
imp 254 630
imp 632 83
imp 631 633
imp 634 83
all 635
all 636
all 637
+ 603 1
= 639 5
imp 640 83
all 641
imp 642 83
imp 185 643
imp 325 644
all 645
all 646
all 647
+ 5 111
= 168 649
imp 650 83
all 651
imp 652 83
imp 653 107
imp 325 654
all 655
all 656
all 657
= 168 111
imp 659 83
all 660
imp 661 83
imp 376 103
imp 662 663
imp 325 664
all 665
all 666
all 667
+ 17 242
= 265 669
imp 670 83
all 671
imp 672 83
imp 673 83
all 674
imp 675 83
all 676
all 677
* 0 5
+ 111 679
+ 17 48
= 680 681
imp 682 83
all 683
imp 684 83
imp 685 83
all 686
imp 687 83
imp 688 103
imp 103 688
imp 690 83
imp 689 691
imp 692 83
all 693
all 694
= 126 0
= 5 111
imp 696 697
= 342 281
imp 699 83
all 700
imp 701 83
= 168 281
imp 703 83
all 704
imp 705 83
+ 284 17
= 707 126
imp 708 83
all 709
imp 710 83
imp 711 83
imp 706 712
imp 713 83
imp 702 714
imp 715 83
imp 698 716
imp 717 83
imp 696 416
+ 284 5
= 720 111
imp 721 83
all 722
imp 723 83
imp 724 83
imp 546 725
imp 726 83
imp 702 727
imp 728 83
imp 719 729
imp 730 83
v n6
* 732 5
+ 281 733
* 732 1
+ 126 735
= 734 736
imp 737 83
all 738
imp 739 83
imp 740 83
all 741
imp 742 83
imp 743 103
imp 103 743
imp 745 83
imp 744 746
imp 747 83
imp 731 748
imp 718 749
all 750
all 751
all 752
all 753
all 754
imp 391 697
+ 242 17
= 757 126
imp 758 83
all 759
imp 760 83
imp 761 83
imp 662 762
imp 763 83
imp 397 764
imp 765 83
imp 756 766
imp 767 83
imp 409 103
imp 768 769
all 770
all 771
all 772
all 773
= 426 0
imp 775 83
all 776
imp 777 83
imp 778 83
imp 425 779
imp 780 83
imp 421 781
imp 782 83
imp 497 783
imp 784 83
imp 785 190
all 786
all 787
= 70 111
imp 789 83
all 790
imp 791 83
imp 190 792
imp 792 190
imp 794 83
imp 793 795
imp 796 83
imp 437 797
all 798
all 799
all 800
+ 126 69
+ 111 70
= 802 803
imp 804 83
all 805
imp 806 83
imp 807 83
all 808
imp 809 83
imp 415 392
= 426 126
imp 812 83
all 813
imp 814 83
imp 815 83
imp 425 816
imp 817 83
imp 421 818
imp 819 83
imp 811 820
imp 821 83
imp 822 416
all 823
imp 185 824
imp 810 825
all 826
all 827
all 828
imp 468 190
all 830
imp 223 831
imp 831 223
imp 833 83
imp 832 834
imp 835 83
all 836
imp 223 83
imp 468 469
all 839
imp 838 840
imp 840 838
imp 842 83
imp 841 843
imp 844 83
all 845
* 224 5
+ 111 847
+ 17 225
= 848 849
imp 850 83
all 851
imp 852 83
imp 853 83
all 854
imp 855 83
= 17 215
imp 857 83
all 858
imp 859 83
imp 860 223
imp 223 860
imp 862 83
imp 861 863
imp 864 83
imp 856 865
imp 865 856
imp 867 83
imp 866 868
imp 869 83
all 870
all 871
+ 132 282
+ 622 284
= 873 874
imp 875 83
all 876
imp 877 83
imp 878 83
all 879
imp 880 83
imp 881 292
all 882
all 883
all 884
all 885
imp 292 881
all 887
all 888
all 889
all 890
= 18 215
imp 892 83
all 893
imp 894 83
imp 895 865
imp 865 895
imp 897 83
imp 896 898
imp 899 83
all 900
all 901
= 5 225
imp 903 83
+ 225 51
= 5 905
imp 904 906
imp 907 83
all 908
imp 909 83
all 910
+ 847 51
= 225 912
imp 913 83
all 914
all 915
imp 915 83
imp 917 83
all 918
= 912 215
imp 920 83
all 921
imp 922 83
imp 923 83
all 924
imp 925 83
imp 911 926
imp 927 83
imp 928 83
imp 902 929
imp 930 83
hyp
mp 219 932 932
mp 902 932 932
mp 911 932 932
mp 925 935 932
intro 936
mp 928 934 937
intro 938
mp 931 933 939
intro 940
intro 941
spec 918 1 932
imp 923 917
imp 917 923
imp 945 83
imp 944 946
spec 234 905 932
mp 944 932 932
intro 949
intro 950
mp 947 948 951
intro 952
dne 953
mp 923 954 932
mp 917 943 955
intro 956
gen 957
mp 925 942 958
intro 959
* 224 17
+ 961 51
= 225 962
imp 963 83
spec 915 5 932
spec 964 1 965
mp 913 966 932
mp 83 932 967
intro 968
gen 969
mp 915 932 970
intro 971
dne 972
intro 973
gen 974
mp 919 960 975
intro 976
imp 203 83
s 962
+ 979 1
= 980 962
imp 981 83
all 982
imp 983 83
spec 180 912 932
+ 962 1
= 986 962
imp 987 83
all 988
imp 989 83
* 224 111
+ 991 51
s 992
+ 993 1
= 994 992
imp 995 83
all 996
imp 997 83
+ 992 1
= 999 5
imp 1000 83
all 1001
imp 1002 83
= 994 5
imp 1004 83
all 1005
imp 1006 83
imp 1003 1007
imp 998 1008
* 224 126
+ 1010 51
s 1011
+ 1012 1
= 1013 17
imp 1014 83
all 1015
imp 1016 83
= 1013 5
imp 1018 83
all 1019
imp 1020 83
imp 107 1021
imp 1017 1022
all 1023
s 912
spec 124 1025 932
spec 1024 912 1026
spec 1009 912 1027
* 224 167
+ 1029 1
= 1030 962
imp 1031 83
all 1032
imp 1033 83
= 980 1029
imp 1035 83
all 1036
imp 1037 83
* 224 354
= 994 1039
imp 1040 83
all 1041
imp 1042 83
+ 1039 1
= 1044 5
imp 1045 83
all 1046
imp 1047 83
imp 1048 1007
imp 1043 1049
* 224 6
spec 1024 1051 1026
spec 1050 912 1052
= 1025 1051
= 979 1
imp 1055 1007
spec 109 1025 932
spec 1056 1051 1057
+ 5 5
+ 51 1059
+ 51 1060
= 1 1029
= 1029 1
+ 51 51
+ 51 5
* 1064 1065
+ 51 17
* 1064 1067
= 1068 1
+ 1065 1065
+ 1067 1067
= 1071 1
+ 5 1065
+ 51 1073
+ 17 1067
+ 51 1075
= 1076 342
+ 17 342
+ 51 25
= 1078 1079
+ 111 8
+ 5 112
= 1081 1082
all 1083
spec 34 5 932
spec 1084 51 1085
spec 1080 5 1086
refl 1074
law 1088
subst 1077 1073 1060 1087 1089
+ 1067 1
= 1091 1079
+ 1065 1
+ 51 8
= 1093 1094
all 1095
spec 23 51 932
spec 1096 5 1097
spec 1092 1065 1098
subst 1072 1074 1061 1090 1099
* 51 1065
+ 1101 1101
* 51 1067
+ 1103 1103
= 1104 1
+ 1065 1101
+ 1067 1103
= 1107 1091
= 1103 1
* 51 51
* 51 5
+ 1110 1111
* 51 17
+ 1110 1113
= 1114 1
+ 51 1111
+ 51 1113
= 1117 342
spec 56 5 932
refl 1116
law 1120
subst 1118 1111 5 1119 1121
+ 1 1113
= 1114 1123
spec 56 51 932
refl 1112
law 1126
subst 1124 1110 51 1125 1127
subst 1115 1116 1065 1122 1128
* 51 342
+ 1110 55
= 1130 1131
* 51 8
+ 1111 55
= 1133 1134
all 1135
spec 74 51 932
spec 1136 51 1137
spec 1132 5 1138
subst 1109 1112 1065 1129 1139
refl 1106
law 1141
subst 1108 1101 1065 1140 1142
+ 1 1103
= 1104 1144
refl 1102
law 1146
subst 1145 1101 1065 1140 1147
subst 1105 1106 1070 1143 1148
* 1064 1
+ 55 55
= 1150 1151
* 1065 1
+ 55 59
= 1153 1154
all 1155
spec 80 51 932
spec 1156 51 1157
spec 1152 1065 1158
subst 1069 1102 1070 1149 1159
subst 1069 1070 1061 1100 1160
* 1064 6
* 1064 167
= 1163 1150
= 167 1
+ 5 51
= 25 42
spec 15 5 932
spec 1167 51 1168
+ 17 51
= 1 1170
= 1170 1
+ 5 0
s 1173
+ 17 0
s 1175
= 1176 192
add0 5
law 1178
refl 1174
law 1180
subst 1177 1173 5 1179 1181
addS 5 0
law 1183
subst 1172 1174 6 1182 1184
refl 1166
law 1186
subst 1171 1166 6 1185 1187
subst 1165 1166 1065 1169 1188
refl 1162
law 1190
subst 1164 6 1065 1189 1191
* 1 167
= 1029 1193
= 1 1064
= 1064 1
+ 51 0
s 1197
= 1198 192
add0 51
law 1200
refl 1198
law 1202
subst 1199 1197 51 1201 1203
addS 51 0
law 1205
subst 1196 1198 224 1204 1206
refl 1064
law 1208
subst 1195 1064 224 1207 1209
refl 1051
law 1211
subst 1194 224 1064 1210 1212
subst 1063 1162 1066 1192 1213
subst 1063 1066 1061 1161 1214
subst 1062 1051 1061 1215 1212
+ 1060 51
+ 17 17
+ 51 1218
+ 1219 51
= 1220 1
+ 1059 51
+ 51 1222
+ 1218 51
+ 51 1224
= 1225 342
= 1224 1
+ 5 1166
+ 17 1170
= 1229 25
refl 1228
law 1231
subst 1230 1166 1065 1169 1232
+ 1218 1
+ 17 25
= 1234 1235
= 158 1081
all 1237
spec 23 5 932
spec 1238 5 1239
spec 1236 51 1240
subst 1227 1228 1073 1233 1241
subst 1227 1073 1060 1087 1242
refl 1223
law 1244
subst 1226 1222 1060 1243 1245
+ 1219 1
+ 51 1234
= 1247 1248
spec 1096 1059 1097
spec 1249 51 1250
subst 1221 1223 1061 1246 1251
s 1060
= 1 1220
+ 1060 0
s 1255
+ 1219 0
s 1257
= 1258 192
add0 1060
law 1260
refl 1256
law 1262
subst 1259 1255 1060 1261 1263
addS 1060 0
law 1265
subst 1221 1256 1253 1264 1266
refl 1217
law 1268
subst 1254 1217 1253 1267 1269
= 979 192
= 962 1
+ 1 51
= 962 1273
= 961 1
* 1064 5
* 1064 17
= 1277 1
+ 1111 1111
+ 1113 1113
= 1280 1
+ 5 1111
+ 17 1113
= 1283 25
refl 1282
law 1285
subst 1284 1111 5 1119 1286
= 1280 1123
refl 1279
law 1289
subst 1288 1111 5 1119 1290
subst 1281 1282 1059 1287 1291
spec 1152 5 1158
subst 1278 1279 1059 1292 1293
* 1 17
= 961 1295
refl 847
law 1297
subst 1296 224 1064 1210 1298
subst 1275 1276 1059 1294 1299
refl 912
law 1301
subst 1274 847 1059 1300 1302
subst 1272 1222 1060 1243 1303
refl 1025
law 1305
subst 1271 912 1060 1304 1306
subst 1055 1253 1217 1270 1307
subst 1055 1217 1061 1252 1308
subst 1055 1061 1051 1216 1309
mp 1054 1058 1310
mp 1038 1053 1311
+ 847 1
= 1313 962
imp 1314 83
all 1315
imp 1316 83
= 1030 847
imp 1318 83
all 1319
imp 1320 83
= 1044 961
imp 1322 83
all 1323
imp 1324 83
+ 961 1
= 1326 5
imp 1327 83
all 1328
imp 1329 83
imp 1330 1048
imp 1325 1331
* 224 510
+ 1333 1
= 1334 17
imp 1335 83
all 1336
imp 1337 83
= 1334 5
imp 1339 83
all 1340
imp 1341 83
imp 107 1342
imp 1338 1343
all 1344
spec 124 1051 932
spec 1345 225 1346
spec 1332 912 1347
+ 224 1
= 1349 224
imp 1350 83
all 1351
imp 1352 83
= 532 5
imp 1354 83
all 1355
imp 1356 83
= 1044 847
imp 1358 83
all 1359
imp 1360 83
imp 1357 1361
imp 1353 1362
= 1326 847
imp 1364 83
all 1365
imp 1366 83
imp 107 1367
imp 1353 1368
all 1369
= 1349 111
imp 1371 83
all 1372
imp 1373 83
= 1326 147
imp 1375 83
all 1376
imp 1377 83
imp 107 1378
imp 1374 1379
all 1380
all 1381
spec 156 224 932
spec 1382 224 1383
spec 1370 6 1384
spec 1363 1 1385
spec 91 224 932
mp 1353 1386 1387
spec 508 1 932
spec 507 5 1389
mp 978 1390 932
mp 185 1388 1391
mp 1321 1348 1392
= 847 1
imp 1394 1330
spec 109 225 932
spec 1395 912 1396
mp 913 1397 932
mp 1317 1393 1398
mp 1034 1312 1399
mp 984 1028 1400
spec 91 912 932
mp 990 1401 1402
mp 984 985 1403
mp 83 932 1404
intro 1405
s 961
+ 1407 1
= 1408 961
imp 1409 83
all 1410
imp 1411 83
spec 180 847 932
= 1326 961
imp 1414 83
all 1415
imp 1416 83
s 991
+ 1418 1
= 1419 991
imp 1420 83
all 1421
imp 1422 83
+ 991 1
= 1424 5
imp 1425 83
all 1426
imp 1427 83
= 1419 5
imp 1429 83
all 1430
imp 1431 83
imp 1428 1432
imp 1423 1433
s 1010
+ 1435 1
= 1436 17
imp 1437 83
all 1438
imp 1439 83
= 1436 5
imp 1441 83
all 1442
imp 1443 83
imp 107 1444
imp 1440 1445
all 1446
s 847
spec 124 1448 932
spec 1447 847 1449
spec 1434 847 1450
= 1313 961
imp 1452 83
all 1453
imp 1454 83
= 1408 847
imp 1456 83
all 1457
imp 1458 83
= 1419 961
imp 1460 83
all 1461
imp 1462 83
imp 1330 1432
imp 1463 1464
spec 1447 225 1449
spec 1465 847 1466
= 1448 225
= 1407 1
imp 1469 1432
spec 109 1448 932
spec 1470 225 1471
= 1 847
refl 225
law 1474
subst 1473 225 912 932 1475
= 1 962
subst 1477 912 1060 1304 1302
s 1059
= 1 1224
+ 1059 0
s 1481
+ 1218 0
s 1483
= 1484 192
add0 1059
law 1486
refl 1482
law 1488
subst 1485 1481 1059 1487 1489
addS 1059 0
law 1491
subst 1227 1482 1479 1490 1492
refl 1222
law 1494
subst 1480 1222 1479 1493 1495
= 1407 192
refl 1448
law 1498
subst 1497 847 1059 1300 1499
subst 1469 1479 1222 1496 1500
subst 1469 1222 1060 1243 1501
subst 1469 1060 912 1478 1502
subst 1469 912 225 1476 1503
mp 1468 1472 1504
mp 1459 1467 1505
spec 1370 1 1384
spec 1369 5 1507
mp 1353 1508 1387
mp 203 1509 932
mp 1455 1506 1510
mp 1412 1451 1511
spec 91 847 932
mp 1417 1512 1513
mp 1412 1413 1514
mp 83 932 1515
intro 1516
mp 978 1406 1517
intro 1518
dne 1519
intro 1520
gen 1521
gen 1522
mp 916 977 1523
intro 1524
imp 446 190
= 1313 17
imp 1527 83
imp 456 1528
imp 1529 83
imp 1530 83
all 1531
imp 1532 83
imp 452 1533
imp 1534 83
imp 1526 1535
imp 1536 83
imp 1537 83
all 1538
spec 505 1 932
spec 504 224 1540
= 17 225
imp 1542 83
= 17 905
imp 1543 1544
imp 1545 83
all 1546
imp 1547 83
imp 446 416
= 457 111
imp 1550 83
all 1551
imp 1552 83
imp 1553 83
imp 456 1554
imp 1555 83
imp 452 1556
imp 1557 83
imp 1549 1558
imp 1559 83
imp 1560 83
all 1561
imp 822 83
all 1563
imp 1564 83
spec 441 5 932
spec 1565 224 1566
= 111 225
imp 1568 83
= 111 905
imp 1569 1570
imp 1571 83
all 1572
imp 1573 83
= 17 847
imp 1575 83
= 17 912
imp 1576 1577
spec 1572 5 932
= 111 1
= 1326 962
refl 1
law 1582
subst 447 1 51 932 1583
subst 1581 51 1 1584 1302
+ 961 5
= 1 1586
imp 446 415
= 1326 111
imp 1589 83
imp 456 1590
imp 1591 83
imp 1592 83
all 1593
imp 1594 83
imp 452 1595
imp 1596 83
imp 1588 1597
imp 1598 83
imp 446 391
= 1424 126
imp 1601 83
imp 456 1602
imp 1603 83
imp 1604 83
all 1605
imp 1606 83
imp 452 1607
imp 1608 83
imp 1600 1609
imp 1610 83
imp 446 392
= 457 126
imp 1613 83
all 1614
imp 1615 83
imp 1616 83
imp 456 1617
imp 1618 83
imp 452 1619
imp 1620 83
imp 1612 1621
imp 1622 83
imp 1623 1589
imp 1611 1624
= 1326 281
imp 1626 83
imp 456 1627
imp 1628 83
imp 1629 83
all 1630
imp 1631 83
imp 452 1632
imp 1633 83
imp 1588 1634
imp 1635 83
= 1 126
imp 446 1637
= 457 281
imp 1639 83
all 1640
imp 1641 83
imp 1642 83
imp 456 1643
imp 1644 83
imp 452 1645
imp 1646 83
imp 1638 1647
imp 1648 83
= 1313 126
imp 1649 1650
imp 1636 1651
all 1652
= 480 732
imp 1654 83
imp 478 1655
imp 1656 83
imp 1657 83
all 1658
imp 1659 83
imp 397 1660
imp 1661 83
imp 474 1662
imp 1663 83
= 1 281
imp 391 1665
= 398 732
imp 1667 83
all 1668
imp 1669 83
imp 1670 83
imp 376 1671
imp 1672 83
imp 397 1673
imp 1674 83
imp 1666 1675
imp 1676 83
= 377 281
imp 1677 1678
imp 1664 1679
all 1680
all 1681
spec 576 17 932
spec 1682 224 1683
spec 1653 5 1684
spec 1625 1 1685
mp 1599 1686 932
mp 1560 1687 932
refl 1313
law 1689
subst 1587 1313 17 1688 1690
subst 1580 1313 912 1585 1691
intro 1692
imp 1623 470
spec 472 17 932
spec 1694 1 1695
mp 1560 1696 932
subst 447 1 0 932 1583
+ 961 0
= 1699 1
= 1 961
subst 1701 847 1059 1300 1298
+ 1 0
= 1699 1703
+ 847 0
refl 1705
law 1706
subst 1704 847 1059 1300 1707
subst 1700 1481 1059 1487 1708
subst 1700 1059 847 1702 1709
subst 1414 0 1 1698 1710
subst 1580 1313 847 1711 1691
mp 1575 932 1712
intro 1713
mp 191 1697 1714
mp 469 1693 1715
intro 1716
mp 1578 1579 1717
intro 1718
mp 1574 932 1719
intro 1720
gen 1721
mp 1562 1567 1722
intro 1723
dne 1724
mp 1548 932 1725
intro 1726
gen 1727
mp 1539 1541 1728
intro 1729
dne 1730
gen 1731
mp 911 1525 1732
intro 1733
+ 126 847
= 1735 849
imp 1736 83
all 1737
imp 1738 83
imp 1739 83
all 1740
imp 1741 83
= 111 215
imp 1743 83
all 1744
imp 1745 83
imp 1746 223
imp 223 1746
imp 1748 83
imp 1747 1749
imp 1750 83
imp 1742 1751
imp 1751 1742
imp 1753 83
imp 1752 1754
imp 1755 83
spec 871 5 932
spec 1756 1 1757
mp 866 932 932
intro 1759
intro 1760
mp 869 1758 1761
intro 1762
dne 1763
+ 622 847
+ 1218 225
= 1765 1766
imp 1767 83
all 1768
imp 1769 83
imp 1770 83
all 1771
imp 1772 83
+ 132 847
+ 622 225
= 1774 1775
imp 1776 83
all 1777
imp 1778 83
imp 1779 83
all 1780
imp 1781 83
+ 111 225
= 1735 1783
imp 1784 83
all 1785
imp 1786 83
imp 1787 83
all 1788
imp 1789 83
imp 1782 1790
+ 281 17
+ 1792 847
= 1793 1775
imp 1794 83
all 1795
imp 1796 83
imp 1797 83
all 1798
imp 1799 83
+ 281 847
= 1801 1783
imp 1802 83
all 1803
imp 1804 83
imp 1805 83
all 1806
imp 1807 83
imp 1800 1808
all 1809
all 1791
all 1811
spec 885 224 932
spec 1812 5 1813
spec 1810 1 1814
spec 1791 1 1815
+ 0 847
= 1817 1766
imp 1818 83
all 1819
imp 1820 83
imp 1821 83
all 1822
imp 1823 83
+ 0 225
= 1765 1825
imp 1826 83
all 1827
imp 1828 83
imp 1829 83
all 1830
imp 1831 83
+ 126 111
+ 1833 847
= 1834 1825
imp 1835 83
all 1836
imp 1837 83
imp 1838 83
all 1839
imp 1840 83
= 1817 849
imp 1842 83
all 1843
imp 1844 83
imp 1845 83
all 1846
imp 1847 83
= 1834 849
imp 1849 83
all 1850
imp 1851 83
imp 1852 83
all 1853
imp 1854 83
imp 1848 1855
imp 1841 1856
+ 281 126
+ 1858 847
= 1859 1783
imp 1860 83
all 1861
imp 1862 83
imp 1863 83
all 1864
imp 1865 83
= 1859 849
imp 1867 83
all 1868
imp 1869 83
imp 1870 83
all 1871
imp 1872 83
imp 856 1873
imp 1866 1874
all 1875
imp 856 1742
imp 1790 1877
all 1878
all 1879
spec 313 224 932
spec 1880 8 1881
spec 1876 0 1882
spec 1857 215 1883
= 225 18
imp 1885 83
all 1886
imp 1887 83
+ 17 847
= 1889 1825
imp 1890 83
all 1891
imp 1892 83
imp 1893 83
all 1894
imp 1895 83
imp 229 1896
spec 340 224 932
spec 1897 8 1898
imp 895 1888
imp 1888 895
imp 1901 83
imp 1900 1902
spec 234 8 932
mp 1900 932 932
intro 1905
intro 1906
mp 1903 1904 1907
intro 1908
dne 1909
mp 895 1910 932
mp 1888 1899 1911
mp 1832 1884 1912
+ 1218 847
= 1914 1825
imp 1915 83
all 1916
imp 1917 83
imp 1918 83
all 1919
imp 1920 83
+ 111 111
+ 1922 847
= 1923 849
imp 1924 83
all 1925
imp 1926 83
imp 1927 83
all 1928
imp 1929 83
+ 1922 225
= 1889 1931
imp 1932 83
all 1933
imp 1934 83
imp 1935 83
all 1936
imp 1937 83
imp 1930 1938
= 1889 1783
imp 1940 83
all 1941
imp 1942 83
imp 1943 83
all 1944
imp 1945 83
imp 856 1946
all 1947
spec 337 224 932
spec 1948 215 1949
spec 1939 0 1950
= 225 1059
imp 1952 83
all 1953
imp 1954 83
spec 1897 215 1898
= 1059 215
imp 1957 83
all 1958
imp 1959 83
imp 1960 1955
imp 1955 1960
imp 1962 83
imp 1961 1963
spec 234 215 932
mp 1961 932 932
intro 1966
intro 1967
mp 1964 1965 1968
intro 1969
dne 1970
= 215 215
spec 1958 1 932
refl 215
law 1974
mp 1972 1973 1975
intro 1976
mp 1960 1971 1977
mp 1955 1956 1978
mp 1921 1951 1979
mp 1824 1913 1980
mp 1773 1816 1981
mp 856 1764 1982
intro 1983
mp 896 932 1984
mp 1901 932 932
intro 1986
intro 1987
mp 1903 1904 1988
intro 1989
dne 1990
imp 1896 229
spec 279 224 932
spec 1992 8 1993
= 1834 1931
imp 1995 83
all 1996
imp 1997 83
imp 1998 83
all 1999
imp 2000 83
imp 1930 1855
imp 2001 2002
spec 1876 215 1882
spec 2003 0 2004
imp 1790 1782
imp 1808 1800
all 2007
all 2006
all 2009
spec 890 224 932
spec 2010 5 2011
spec 2008 1 2012
spec 2006 1 2013
mp 867 932 932
intro 2015
intro 2016
mp 869 1758 2017
intro 2018
dne 2019
mp 865 2020 932
mp 856 2014 2021
mp 1773 2005 2022
mp 1921 2023 1979
mp 1832 1994 2024
mp 1888 1991 2025
intro 2026
mp 897 1985 2027
intro 2028
gen 2029
gen 2030
mp 902 1734 2031
intro 2032
+ 281 111
+ 2034 733
+ 1833 735
= 2035 2036
imp 2037 83
all 2038
imp 2039 83
imp 2040 83
all 2041
imp 2042 83
+ 732 126
v n7
* 2045 5
+ 2044 2046
* 2045 1
+ 1858 2048
= 2047 2049
imp 2050 83
all 2051
imp 2052 83
imp 2053 83
all 2054
imp 2055 83
* 732 17
+ 2034 2057
= 2058 2036
imp 2059 83
all 2060
imp 2061 83
spec 2054 5 932
spec 2060 1 932
= 2058 1
+ 283 17
+ 281 2057
+ 2067 111
= 2068 1
+ 285 17
+ 126 733
+ 2071 111
= 2072 1
* 1 281
+ 2074 603
+ 1833 733
= 1 2076
= 2076 1
+ 603 2074
+ 111 126
* 5 732
+ 2080 2081
= 2082 1
+ 2074 111
+ 17 2084
+ 2081 1
+ 111 2086
+ 2081 112
= 2087 2088
+ 126 8
+ 5 127
= 2090 2091
all 2092
spec 34 17 932
spec 2093 2074 2094
spec 2089 111 2095
+ 111 2074
+ 17 2097
+ 126 2081
+ 111 2099
= 2100 112
+ 1 126
= 127 2102
spec 15 111 932
spec 2103 2074 2104
refl 2098
law 2106
subst 2101 2097 2084 2105 2107
+ 2080 1
+ 111 127
= 2109 2110
+ 126 5
+ 2112 1
= 2113 2090
all 2114
spec 23 17 932
spec 2115 111 2116
spec 2111 2074 2117
subst 2083 2098 2085 2108 2118
subst 2083 2085 2075 2096 2119
+ 2080 733
= 2121 2109
* 1 732
= 735 2123
spec 66 281 932
spec 2124 1 2125
refl 604
law 2127
subst 2122 284 2074 2126 2128
+ 1 733
= 2076 2130
spec 2103 17 2104
refl 874
law 2133
subst 2131 622 603 2132 2134
subst 2078 604 2079 2129 2135
subst 2078 2079 2075 2120 2136
subst 2077 874 2075 2137 2134
+ 2084 17
+ 2081 126
+ 2140 111
= 2141 1
+ 2074 622
+ 2081 1833
= 2144 2086
refl 2143
law 2146
subst 2145 622 603 2132 2147
+ 2140 1
+ 2081 127
= 2149 2150
* 17 2045
+ 2152 5
+ 2153 1
+ 2152 8
= 2154 2155
all 2156
spec 23 2074 932
spec 2157 111 2158
spec 2151 17 2159
subst 2142 2143 2075 2148 2160
+ 1 111
= 2072 2162
= 2071 1
= 2071 127
refl 285
law 2166
subst 2165 284 2074 2126 2167
subst 2164 2097 2084 2105 2168
refl 2070
law 2170
subst 2163 285 2084 2169 2171
subst 2073 2139 2075 2161 2172
subst 2073 2075 874 2138 2173
= 2068 2162
refl 2066
law 2176
subst 2175 283 285 932 2177
subst 2069 2070 874 2174 2178
* 5 281
+ 2180 601
= 1 2068
+ 2180 126
+ 2183 17
* 17 732
+ 2185 281
+ 2186 111
= 2187 1
+ 2180 132
+ 2185 2034
+ 2185 1
= 2190 2191
+ 281 1
+ 1 281
= 2193 2194
spec 15 126 932
spec 2195 17 2196
refl 2189
law 2198
subst 2192 132 601 2197 2199
+ 2186 1
+ 2185 2193
= 2201 2202
* 111 2045
+ 2204 5
+ 2205 1
+ 2204 8
= 2206 2207
all 2208
spec 23 2180 932
spec 2209 126 2210
spec 2203 17 2211
subst 2188 2189 2181 2200 2212
= 2067 1
+ 126 2180
spec 2195 2180 2196
= 2067 2193
spec 2124 5 2125
refl 283
law 2219
subst 2217 282 2180 2218 2220
subst 2214 2215 2183 2216 2221
subst 2175 283 2183 2222 2177
subst 2069 2184 2181 2213 2223
subst 2182 2066 2181 2224 2177
+ 601 2180
+ 111 281
+ 2227 2185
= 2228 1
+ 17 2183
+ 111 2191
+ 2185 112
= 2231 2232
spec 2093 2180 2094
spec 2233 126 2234
+ 17 2215
+ 281 2185
+ 111 2237
= 2238 112
refl 2236
law 2240
subst 2239 2215 2183 2216 2241
+ 2227 1
+ 111 2193
= 2243 2244
spec 2115 126 2116
spec 2245 2180 2246
subst 2229 2236 2230 2242 2247
subst 2229 2230 2181 2235 2248
+ 2227 2057
= 2250 2243
refl 602
law 2252
subst 2251 282 2180 2218 2253
+ 1 2057
= 2058 2255
refl 873
law 2257
subst 2256 132 601 2197 2258
subst 2065 602 2226 2254 2259
subst 2065 2226 2181 2249 2260
subst 2065 2181 2066 2225 2261
subst 2065 2066 874 2179 2262
mp 875 2064 2263
intro 2264
mp 2062 2063 2265
intro 2266
mp 2056 932 2267
intro 2268
gen 2269
mp 288 932 2270
intro 2271
dne 2272
mp 2043 932 2273
intro 2274
gen 2275
mp 291 932 2276
intro 2277
dne 2278
intro 2279
gen 2280
gen 2281
gen 2282
gen 2283
mp 891 2033 2284
intro 2285
+ 732 2046
+ 281 2048
= 2287 2288
imp 2289 83
all 2290
imp 2291 83
imp 2292 83
all 2293
imp 2294 83
= 2067 736
imp 2296 83
all 2297
imp 2298 83
spec 2293 5 932
spec 2297 1 932
+ 17 283
+ 17 285
= 2302 2303
+ 1 2067
+ 1 2071
= 2305 2306
= 2067 2071
imp 2307 2308
* 2045 111
+ 732 2310
+ 1 2311
= 2312 13
= 2311 5
imp 2313 2314
all 2315
spec 46 283 932
spec 2316 285 2317
spec 2309 17 2318
+ 111 2067
= 2320 1
+ 111 2071
= 1 2322
= 2322 1
= 2322 112
refl 2303
law 2326
subst 2325 285 2084 2169 2327
subst 2324 2085 2075 2096 2328
subst 2323 2303 2075 2329 2327
subst 2078 2075 2303 2330 2137
subst 2065 874 2303 2331 932
= 1 2058
subst 2333 873 2181 2261 2258
= 2320 112
refl 2302
law 2336
subst 2335 283 2183 2222 2337
subst 2321 2230 2181 2235 2338
subst 2321 2181 873 2334 2339
subst 2321 873 2303 2332 2340
mp 2304 2319 2341
mp 286 2301 2342
intro 2343
mp 2299 2300 2344
intro 2345
mp 2295 932 2346
intro 2347
gen 2348
mp 877 932 2349
intro 2350
dne 2351
mp 743 932 2352
intro 2353
gen 2354
mp 880 932 2355
intro 2356
dne 2357
intro 2358
gen 2359
gen 2360
gen 2361
gen 2362
mp 886 2286 2363
intro 2364
spec 234 1 932
mp 231 932 932
intro 2367
intro 2368
mp 233 2366 2369
intro 2370
dne 2371
spec 1992 1 1993
= 848 1825
imp 2374 83
all 2375
imp 2376 83
imp 2377 83
all 2378
imp 2379 83
+ 126 225
= 848 2381
imp 2382 83
all 2383
imp 2384 83
imp 2385 83
all 2386
imp 2387 83
imp 1742 856
imp 2388 2389
spec 1880 1 1881
spec 1879 5 2391
spec 2390 0 2392
= 1889 2381
imp 2394 83
all 2395
imp 2396 83
imp 2397 83
all 2398
imp 2399 83
imp 1742 2400
spec 1948 5 1949
spec 2401 1 2402
mp 856 2403 932
mp 1946 2393 2404
= 225 17
imp 2406 83
all 2407
imp 2408 83
spec 1897 5 1898
imp 860 2409
imp 2409 860
imp 2412 83
imp 2411 2413
spec 234 5 932
mp 2411 932 932
intro 2416
intro 2417
mp 2414 2415 2418
intro 2419
dne 2420
mp 860 2421 932
mp 2409 2410 2422
mp 2380 2405 2423
mp 1896 2373 2424
mp 229 2372 2425
intro 2426
mp 861 932 2427
mp 2412 932 932
intro 2429
intro 2430
mp 2414 2415 2431
intro 2432
dne 2433
spec 1992 5 1993
= 1801 849
imp 2436 83
all 2437
imp 2438 83
imp 2439 83
all 2440
imp 2441 83
imp 856 2442
imp 1808 2443
all 2444
spec 1880 5 1881
spec 2445 1 2446
spec 1878 0 2447
spec 1948 1 1949
spec 1947 5 2449
mp 1946 2450 2404
mp 856 2448 2451
spec 1897 1 1898
mp 230 932 932
intro 2454
intro 2455
mp 233 2366 2456
intro 2457
dne 2458
mp 223 2459 932
mp 229 2453 2460
mp 1896 2452 2461
mp 2380 2435 2462
mp 2409 2434 2463
intro 2464
mp 862 2428 2465
intro 2466
intro 2467
mp 866 932 2468
imp 860 83
+ 51 847
= 2471 849
imp 2472 83
all 2473
imp 2474 83
imp 2475 83
all 2476
imp 2477 83
+ 51 225
= 848 2479
imp 2480 83
all 2481
imp 2482 83
imp 2483 83
all 2484
imp 2485 83
= 1735 2479
imp 2487 83
all 2488
imp 2489 83
imp 2490 83
all 2491
imp 2492 83
imp 2478 1742
imp 2493 2494
spec 2445 51 2446
spec 2495 1 2496
imp 1623 469
imp 1746 83
all 2498
imp 2499 2500
imp 2500 2499
imp 2502 83
imp 2501 2503
spec 845 17 932
mp 2501 932 932
intro 2506
intro 2507
mp 2504 2505 2508
intro 2509
dne 2510
mp 2499 2511 932
spec 2498 1 2512
mp 1560 2513 932
spec 1947 17 2449
+ 281 225
= 1889 2516
imp 2517 83
all 2518
imp 2519 83
imp 2520 83
all 2521
imp 2522 83
imp 1623 2523
imp 415 1637
= 426 281
imp 2526 83
all 2527
imp 2528 83
imp 2529 83
imp 425 2530
imp 2531 83
imp 421 2532
imp 2533 83
imp 2525 2534
imp 2535 83
+ 732 242
= 265 2537
imp 2538 83
all 2539
imp 2540 83
imp 2541 83
all 2542
imp 2543 83
imp 2536 2544
all 2545
spec 588 17 932
spec 2546 224 2547
spec 2524 1 2548
mp 1560 2549 932
mp 2400 2515 2550
subst 2442 1 51 2514 2551
mp 2493 932 2552
intro 2553
gen 2554
mp 1562 1567 2555
intro 2556
dne 2557
mp 2486 2497 2558
= 1889 2479
imp 2560 83
all 2561
imp 2562 83
imp 2563 83
all 2564
imp 2565 83
spec 1947 51 2449
imp 468 83
all 2568
spec 441 1 932
spec 440 224 2570
imp 1560 469
all 2572
imp 2470 2573
imp 2573 2470
imp 2575 83
imp 2574 2576
spec 845 5 932
mp 2574 932 932
intro 2579
intro 2580
mp 2577 2578 2581
intro 2582
dne 2583
imp 1746 860
imp 860 1746
imp 2586 83
imp 2585 2587
mp 2586 932 932
intro 2589
intro 2590
mp 2588 932 2591
intro 2592
dne 2593
mp 860 2594 932
mp 1746 932 2595
intro 2596
mp 2470 2584 2597
spec 2572 1 2598
mp 468 2599 932
imp 1560 2400
+ 281 242
= 265 2602
imp 2603 83
all 2604
imp 2605 83
imp 2606 83
all 2607
imp 2608 83
imp 822 2609
all 2610
spec 588 5 932
spec 2611 224 2612
spec 2601 1 2613
mp 468 2614 932
mp 1946 2450 2615
subst 1742 1 51 2600 2616
mp 2486 932 2617
intro 2618
gen 2619
mp 2569 2571 2620
intro 2621
dne 2622
mp 2566 2567 2623
mp 2478 2559 2624
mp 856 932 2625
intro 2626
= 1735 1825
imp 2628 83
all 2629
imp 2630 83
imp 2631 83
all 2632
imp 2633 83
imp 1848 1742
imp 2634 2635
spec 2445 0 2446
spec 2636 1 2637
mp 2380 2638 2423
spec 1947 0 2449
mp 861 932 932
intro 2641
intro 2642
mp 864 932 2643
intro 2644
dne 2645
mp 860 2646 932
mp 223 2459 2647
mp 229 2453 2648
mp 1896 2640 2649
mp 1848 2639 2650
mp 856 932 2651
intro 2652
mp 2470 2627 2653
intro 2654
dne 2655
intro 2656
mp 867 2469 2657
intro 2658
gen 2659
gen 2660
mp 872 2365 2661
intro 2662
imp 1560 470
spec 472 5 932
spec 2664 1 2665
mp 468 2666 932
imp 190 2409
imp 2409 190
imp 2669 83
imp 2668 2670
= 225 111
imp 2672 83
all 2673
imp 2674 83
imp 190 2675
imp 2675 190
imp 2677 83
imp 2676 2678
imp 2679 83
imp 1560 2680
= 70 126
imp 2682 83
all 2683
imp 2684 83
imp 190 2685
imp 2685 190
imp 2687 83
imp 2686 2688
imp 2689 83
imp 822 2690
all 2691
spec 800 5 932
spec 2692 224 2693
spec 2681 1 2694
mp 468 2695 932
mp 2668 932 932
intro 2697
intro 2698
mp 2671 2696 2699
intro 2700
dne 2701
mp 190 2702 932
mp 2409 2434 2703
mp 860 932 2704
intro 2705
mp 191 2667 2706
intro 2707
gen 2708
intro 2709
mp 841 932 2710
= 0 51
= 342 51
imp 2713 83
all 2714
imp 2715 83
= 0 1
imp 2717 83
imp 346 2718
spec 188 0 932
spec 2719 51 2720
spec 352 0 932
mp 2716 2721 2722
spec 2572 1 932
mp 468 2724 932
imp 1560 190
all 2726
imp 860 2727
imp 2727 860
imp 2729 83
imp 2728 2730
spec 836 5 932
mp 2728 932 932
intro 2733
intro 2734
mp 2731 2732 2735
intro 2736
dne 2737
mp 860 2738 932
spec 2726 1 2739
mp 468 2740 932
subst 447 1 0 2741 1583
subst 2717 1 51 2725 2742
mp 2712 2723 2743
mp 83 932 2744
intro 2745
gen 2746
mp 2569 2571 2747
intro 2748
dne 2749
intro 2750
intro 2751
mp 842 2711 2752
intro 2753
gen 2754
mp 846 2663 2755
intro 2756
+ 111 69
+ 0 70
= 2758 2759
imp 2760 83
all 2761
imp 2762 83
imp 2763 83
all 2764
imp 2765 83
imp 437 190
all 2767
imp 346 2768
imp 2766 2769
spec 828 1 932
spec 827 0 2771
spec 2770 224 2772
mp 1896 2773 2461
= 1064 224
spec 450 51 932
= 1 224
refl 224
law 2778
subst 2777 224 1064 1210 2779
mp 2775 2776 2780
intro 2781
mp 452 2774 2782
intro 2783
mp 832 932 2784
spec 2726 1 932
mp 468 2786 932
subst 1742 1 0 2787 2616
mp 2380 932 2788
intro 2789
gen 2790
mp 2569 2571 2791
intro 2792
dne 2793
mp 1896 2373 2794
mp 229 2372 2795
intro 2796
mp 833 2785 2797
intro 2798
gen 2799
mp 837 2757 2800
intro 2801
= 532 17
imp 2803 83
all 2804
imp 2805 83
= 168 126
imp 2807 83
all 2808
imp 2809 83
imp 478 103
imp 2810 2811
imp 301 2812
all 2813
spec 667 5 932
spec 2814 1 2815
spec 665 17 2816
+ 281 147
= 2818 578
imp 2819 83
all 2820
imp 2821 83
imp 2822 83
all 2823
imp 2824 83
+ 732 317
= 316 2826
imp 2827 83
all 2828
imp 2829 83
imp 2830 83
all 2831
imp 2832 83
+ 732 315
= 2834 318
imp 2835 83
all 2836
imp 2837 83
imp 2838 83
all 2839
imp 2840 83
imp 2841 325
imp 2833 2842
+ 111 735
= 2071 2844
imp 2845 83
all 2846
imp 2847 83
imp 2848 83
all 2849
imp 2850 83
+ 111 733
+ 17 735
= 2852 2853
imp 2854 83
all 2855
imp 2856 83
imp 2857 83
all 2858
imp 2859 83
= 2071 2853
imp 2861 83
all 2862
imp 2863 83
imp 2864 83
all 2865
imp 2866 83
imp 2860 2867
imp 2851 2868
all 2869
all 2870
spec 313 5 932
spec 2871 1 2872
spec 311 111 2873
spec 2843 17 2874
imp 391 1637
= 398 281
imp 2877 83
all 2878
imp 2879 83
imp 2880 83
imp 376 2881
imp 2882 83
imp 397 2883
imp 2884 83
imp 2876 2885
imp 2886 83
= 326 2826
imp 2888 83
all 2889
imp 2890 83
imp 2891 83
all 2892
imp 2893 83
imp 2887 2894
imp 415 1665
= 426 732
imp 2897 83
all 2898
imp 2899 83
imp 2900 83
imp 425 2901
imp 2902 83
imp 421 2903
imp 2904 83
imp 2896 2905
imp 2906 83
+ 2045 242
= 265 2908
imp 2909 83
all 2910
imp 2911 83
imp 2912 83
all 2913
imp 2914 83
imp 2907 2915
all 2916
spec 588 111 932
spec 2917 5 2918
spec 2895 1 2919
mp 822 2920 932
mp 2609 2875 2921
mp 2825 2922 932
mp 585 2817 2923
mp 819 932 932
intro 2925
intro 2926
mp 821 932 2927
intro 2928
dne 2929
= 342 354
imp 2931 83
all 2932
imp 2933 83
= 342 510
imp 2935 83
all 2936
imp 2937 83
= 511 5
imp 2939 83
all 2940
imp 2941 83
imp 2942 346
imp 2938 2943
imp 107 346
imp 421 2945
all 2946
spec 124 51 932
spec 2947 167 2948
spec 2944 5 2949
= 2 111
imp 2951 83
all 2952
imp 2953 83
imp 96 352
spec 174 0 932
spec 2955 17 2956
spec 96 17 932
mp 2954 2957 2958
mp 2934 2950 2959
mp 2806 2960 932
mp 421 2930 2961
mp 425 932 932
intro 2963
intro 2964
mp 817 2962 2965
intro 2966
dne 2967
mp 425 2924 2968
mp 2806 2969 932
intro 2970
gen 2971
intro 2972
intro 2973
gen 2974
gen 2975
gen 2976
mp 829 2802 2977
intro 2978
+ 126 147
= 2980 266
imp 2981 83
all 2982
imp 2983 83
imp 2984 83
all 2985
imp 2986 83
+ 0 317
= 326 2988
imp 2989 83
all 2990
imp 2991 83
imp 2992 83
all 2993
imp 2994 83
imp 2995 254
spec 279 5 932
spec 2996 17 2997
+ 281 315
= 2999 318
imp 3000 83
all 3001
imp 3002 83
imp 3003 83
all 3004
imp 3005 83
+ 17 282
= 3007 285
imp 3008 83
all 3009
imp 3010 83
imp 3011 83
all 3012
imp 3013 83
imp 301 3014
all 3015
spec 337 5 932
spec 3016 1 3017
spec 335 17 3018
+ 281 317
= 326 3020
imp 3021 83
all 3022
imp 3023 83
imp 3024 83
all 3025
imp 3026 83
imp 409 3027
spec 2546 5 2547
spec 3028 1 3029
mp 437 3030 932
mp 585 3019 3031
subst 3006 1 0 932 3032
mp 2987 2998 3033
intro 3034
mp 793 932 3035
imp 391 190
= 398 0
imp 3038 83
all 3039
imp 3040 83
imp 3041 83
imp 376 3042
imp 3043 83
imp 397 3044
imp 3045 83
imp 3037 3046
imp 3047 83
imp 3048 83
all 3049
imp 785 83
all 3051
imp 3052 83
spec 441 0 932
spec 3053 5 3054
= 111 0
imp 3056 190
= 342 126
imp 3058 83
all 3059
imp 3060 83
+ 317 5
= 3062 0
imp 3063 83
all 3064
imp 3065 83
imp 3066 83
imp 478 3067
imp 3068 83
imp 3061 3069
imp 3070 83
imp 3057 3071
imp 3072 83
imp 3073 190
spec 787 17 932
spec 3074 1 3075
mp 3048 3076 932
= 2999 2988
imp 3078 83
all 3079
imp 3080 83
imp 3081 83
all 3082
imp 3083 83
imp 3084 103
imp 103 3084
imp 3086 83
imp 3085 3087
= 17 126
imp 3056 3089
= 532 126
imp 3091 83
all 3092
imp 3093 83
+ 317 111
= 3095 281
imp 3096 83
all 3097
imp 3098 83
imp 3099 83
imp 3094 3100
imp 3101 83
imp 3061 3102
imp 3103 83
imp 3090 3104
imp 3105 83
+ 732 282
+ 0 284
= 3107 3108
imp 3109 83
all 3110
imp 3111 83
imp 3112 83
all 3113
imp 3114 83
imp 3115 553
imp 553 3115
imp 3117 83
imp 3116 3118
imp 3119 83
imp 3073 3120
imp 3106 3121
= 5 281
imp 696 3123
= 707 732
imp 3125 83
all 3126
imp 3127 83
imp 3128 83
imp 706 3129
imp 3130 83
imp 702 3131
imp 3132 83
imp 3124 3133
imp 3134 83
imp 696 190
= 720 0
imp 3137 83
all 3138
imp 3139 83
imp 3140 83
imp 546 3141
imp 3142 83
imp 702 3143
imp 3144 83
imp 3136 3145
imp 3146 83
+ 2045 733
+ 0 735
= 3148 3149
imp 3150 83
all 3151
imp 3152 83
imp 3153 83
all 3154
imp 3155 83
imp 3156 103
imp 103 3156
imp 3158 83
imp 3157 3159
imp 3160 83
imp 3147 3161
imp 3135 3162
all 3163
= 281 0
= 5 732
imp 3165 3166
= 342 732
imp 3168 83
all 3169
imp 3170 83
= 168 732
imp 3172 83
all 3173
imp 3174 83
+ 735 17
= 3176 2045
imp 3177 83
all 3178
imp 3179 83
imp 3180 83
imp 3175 3181
imp 3182 83
imp 3171 3183
imp 3184 83
imp 3167 3185
imp 3186 83
imp 3165 416
= 7 732
imp 3189 83
all 3190
imp 3191 83
+ 735 5
= 3193 111
imp 3194 83
all 3195
imp 3196 83
imp 3197 83
imp 3192 3198
imp 3199 83
imp 3171 3200
imp 3201 83
imp 3188 3202
imp 3203 83
v n8
+ 3205 2046
+ 126 2048
= 3206 3207
imp 3208 83
all 3209
imp 3210 83
imp 3211 83
all 3212
imp 3213 83
imp 3214 103
imp 103 3214
imp 3216 83
imp 3215 3217
imp 3218 83
imp 3204 3219
imp 3187 3220
all 3221
all 3222
= 732 0
imp 3224 697
= 342 2045
imp 3226 83
all 3227
imp 3228 83
= 168 2045
imp 3230 83
all 3231
imp 3232 83
+ 2048 17
= 3234 126
imp 3235 83
all 3236
imp 3237 83
imp 3238 83
imp 3233 3239
imp 3240 83
imp 3229 3241
imp 3242 83
imp 3225 3243
imp 3244 83
imp 3224 416
= 7 2045
imp 3247 83
all 3248
imp 3249 83
+ 2048 5
= 3251 111
imp 3252 83
all 3253
imp 3254 83
imp 3255 83
imp 3250 3256
imp 3257 83
imp 3229 3258
imp 3259 83
imp 3246 3260
imp 3261 83
* 3205 5
+ 281 3263
* 3205 1
+ 126 3265
= 3264 3266
imp 3267 83
all 3268
imp 3269 83
imp 3270 83
all 3271
imp 3272 83
imp 3273 103
imp 103 3273
imp 3275 83
imp 3274 3276
imp 3277 83
imp 3262 3278
imp 3245 3279
all 3280
all 3281
all 3282
spec 754 17 932
spec 3283 111 3284
spec 3223 0 3285
spec 3164 5 3286
spec 3122 1 3287
mp 768 3288 932
mp 3048 3289 932
mp 3085 932 932
intro 3291
intro 3292
mp 3088 3290 3293
intro 3294
dne 3295
= 242 126
imp 3297 83
all 3298
imp 3299 83
= 317 5
imp 3301 83
all 3302
imp 3303 83
= 3007 3108
imp 3305 83
all 3306
imp 3307 83
imp 3308 83
all 3309
imp 3310 83
imp 3304 3311
spec 340 17 932
spec 3312 111 3313
mp 3300 3314 932
mp 3084 3296 3315
subst 553 1 0 3077 3316
mp 415 932 3317
intro 3318
gen 3319
mp 3050 3055 3320
intro 3321
dne 3322
intro 3323
mp 794 3036 3324
intro 3325
intro 3326
gen 3327
gen 3328
gen 3329
mp 801 2979 3330
intro 3331
= 0 0
imp 415 3333
+ 70 0
= 3335 0
imp 3336 83
all 3337
imp 3338 83
imp 3339 83
imp 421 3340
imp 3341 83
imp 421 3342
imp 3343 83
imp 3334 3344
imp 3345 83
= 757 0
imp 3347 83
all 3348
imp 3349 83
imp 3350 83
imp 662 3351
imp 3352 83
imp 397 3353
imp 3354 83
imp 474 3355
imp 3356 83
imp 3048 103
imp 3357 3358
imp 3056 415
+ 317 17
= 3361 0
imp 3362 83
all 3363
imp 3364 83
imp 3365 83
imp 2810 3366
imp 3367 83
imp 3061 3368
imp 3369 83
imp 3360 3370
imp 3371 83
imp 3073 103
imp 3372 3373
all 3374
all 3359
all 3376
spec 773 0 932
spec 3377 5 3378
spec 3375 1 3379
spec 3359 0 3380
mp 785 3381 932
refl 0
law 3383
intro 3384
mp 3334 932 3385
mp 421 932 932
* 5 0
+ 3388 0
= 3389 0
spec 3337 0 932
* 17 0
+ 3392 0
= 3393 1
+ 0 0
add0 0
law 3396
= 3393 1703
mul0 5
law 3399
refl 3389
law 3401
subst 3398 3388 0 3400 3402
subst 3394 3395 0 3397 3403
mp 3390 3391 3404
intro 3405
mp 3339 3387 3406
intro 3407
intro 3408
mp 3343 3386 3409
intro 3410
mp 3346 3382 3411
intro 3412
gen 3413
gen 3414
mp 788 3332 3415
intro 3416
imp 391 83
imp 3094 759
imp 3419 83
= 3361 281
imp 3421 83
all 3422
imp 3423 83
imp 3424 83
imp 2810 3425
imp 3426 83
= 111 17
imp 536 3422
imp 3429 83
imp 3428 83
imp 103 3431
= 511 281
imp 3433 83
all 3434
imp 3435 83
+ 315 111
= 3437 281
imp 3438 83
imp 3436 3439
imp 3440 83
+ 512 1
= 3442 732
imp 3443 83
all 3444
imp 3445 83
* 281 17
+ 3447 126
= 3448 732
imp 3449 83
imp 3446 3450
imp 3451 83
+ 282 1
= 3453 732
imp 3454 83
imp 3192 3455
imp 3456 83
= 126 1
imp 3458 83
imp 37 3459
imp 3460 83
imp 3457 3461
imp 3452 3462
s 732
+ 3464 1
= 3465 2045
imp 3466 83
all 3467
imp 3468 83
* 732 111
+ 3470 281
= 3471 2045
imp 3472 83
imp 3469 3473
imp 3474 83
+ 733 1
= 3476 2045
imp 3477 83
imp 3250 3478
imp 3479 83
= 281 1
imp 3481 83
imp 552 3482
imp 3483 83
imp 3480 3484
imp 3475 3485
all 3486
= 532 3205
imp 3488 83
all 3489
imp 3490 83
* 2045 126
+ 3492 17
= 3493 3205
imp 3494 83
imp 3491 3495
imp 3496 83
= 7 3205
imp 3498 83
all 3499
imp 3500 83
+ 2046 1
= 3502 3205
imp 3503 83
imp 3501 3504
imp 3505 83
= 126 5
imp 3507 554
imp 3508 83
imp 3506 3509
imp 3497 3510
all 3511
all 3512
v n9
= 532 3514
imp 3515 83
all 3516
imp 3517 83
* 3205 111
+ 3519 17
= 3520 3514
imp 3521 83
imp 3518 3522
imp 3523 83
= 7 3514
imp 3525 83
all 3526
imp 3527 83
+ 3263 1
= 3529 3514
imp 3530 83
imp 3528 3531
imp 3532 83
imp 3533 556
imp 3524 3534
all 3535
all 3536
all 3537
v n10
= 538 3539
imp 3540 83
imp 536 3541
imp 3542 83
= 547 3539
imp 3544 83
imp 546 3545
imp 3546 83
imp 3547 556
imp 3543 3548
all 3549
all 3550
all 3551
all 3552
spec 563 281 932
spec 3553 126 3554
spec 3538 5 3555
spec 3513 111 3556
spec 3487 1 3557
spec 3463 17 3558
mp 3441 3559 932
mp 3430 3560 932
mp 3428 932 932
intro 3562
intro 3563
mp 3432 3561 3564
intro 3565
dne 3566
intro 3567
mp 536 932 932
mp 3421 3569 932
intro 3570
mp 3430 3568 3571
mp 3428 932 3572
intro 3573
gen 3574
mp 3423 932 3575
intro 3576
dne 3577
intro 3578
mp 3424 932 932
intro 3580
intro 3581
mp 3426 932 3582
intro 3583
dne 3584
mp 3424 3579 3585
intro 3586
mp 2810 932 932
intro 3588
intro 3589
mp 3426 932 3590
intro 3591
dne 3592
mp 2810 3587 3593
intro 3594
= 5 126
imp 3056 3596
imp 3061 3427
imp 3598 83
imp 3597 3599
mp 3598 932 932
intro 3601
intro 3602
mp 3600 932 3603
intro 3604
dne 3605
= 0 111
imp 3607 83
= 2 126
imp 3609 83
all 3610
imp 3611 83
imp 2718 346
imp 96 3613
spec 209 0 932
spec 3614 111 3615
spec 96 111 932
mp 3612 3616 3617
subst 190 0 111 932 3384
mp 3056 932 3619
intro 3620
mp 3608 3618 3621
mp 3061 3606 3622
mp 3427 3595 3623
intro 3624
mp 3094 932 932
mp 758 3626 932
intro 3627
mp 3420 3625 3628
mp 37 932 3629
intro 3630
gen 3631
mp 760 932 3632
intro 3633
dne 3634
intro 3635
mp 761 932 932
intro 3637
intro 3638
mp 763 932 3639
intro 3640
dne 3641
mp 761 3636 3642
intro 3643
mp 662 932 932
intro 3645
intro 3646
mp 763 932 3647
intro 3648
dne 3649
mp 662 3644 3650
intro 3651
mp 765 932 932
intro 3653
intro 3654
mp 767 932 3655
intro 3656
dne 3657
= 0 17
imp 3659 83
spec 3614 17 3615
mp 2954 3661 2958
subst 190 0 17 932 3384
mp 391 932 3663
intro 3664
mp 3660 3662 3665
mp 397 3658 3666
mp 764 3652 3667
mp 103 932 3668
intro 3669
mp 393 932 932
intro 3671
intro 3672
mp 408 932 3673
intro 3674
dne 3675
mp 391 3676 932
subst 447 1 111 3677 1583
mp 756 932 932
intro 3679
intro 3680
mp 767 932 3681
intro 3682
dne 3683
mp 391 3684 932
subst 553 111 1 3678 3685
mp 103 932 3686
intro 3687
mp 3418 3670 3688
intro 3689
dne 3690
intro 3691
intro 3692
gen 3693
gen 3694
gen 3695
gen 3696
mp 774 3417 3697
intro 3698
imp 696 83
+ 126 2046
+ 17 2048
= 3701 3702
imp 3703 83
all 3704
imp 3705 83
imp 3706 83
all 3707
imp 3708 83
= 532 732
imp 3710 83
all 3711
imp 3712 83
imp 3192 553
imp 3713 3714
imp 3709 3715
+ 111 3263
+ 17 3265
= 3717 3718
imp 3719 83
all 3720
imp 3721 83
imp 3722 83
all 3723
imp 3724 83
imp 3250 103
imp 3233 3726
imp 3725 3727
all 3728
spec 667 126 932
spec 3729 5 3730
spec 3716 1 3731
= 734 2853
imp 3733 83
all 3734
imp 3735 83
imp 3736 83
all 3737
imp 3738 83
+ 281 735
= 2852 3740
imp 3741 83
all 3742
imp 3743 83
imp 3744 83
all 3745
imp 3746 83
+ 732 2048
= 3701 3748
imp 3749 83
all 3750
imp 3751 83
imp 3752 83
all 3753
imp 3754 83
= 2287 3702
imp 3756 83
all 3757
imp 3758 83
imp 3759 83
all 3760
imp 3761 83
imp 3762 3709
imp 3755 3763
+ 111 3265
= 3264 3765
imp 3766 83
all 3767
imp 3768 83
imp 3769 83
all 3770
imp 3771 83
= 3264 3718
imp 3773 83
all 3774
imp 3775 83
imp 3776 83
all 3777
imp 3778 83
imp 3725 3779
imp 3772 3780
all 3781
* 3514 5
+ 126 3783
* 3514 1
+ 111 3785
= 3784 3786
imp 3787 83
all 3788
imp 3789 83
imp 3790 83
all 3791
imp 3792 83
+ 111 3783
+ 17 3785
= 3794 3795
imp 3796 83
all 3797
imp 3798 83
imp 3799 83
all 3800
imp 3801 83
= 3784 3795
imp 3803 83
all 3804
imp 3805 83
imp 3806 83
all 3807
imp 3808 83
imp 3802 3809
imp 3793 3810
all 3811
all 3812
spec 313 126 932
spec 3813 5 3814
spec 3782 111 3815
spec 3764 1 3816
imp 3165 1637
= 3193 281
imp 3819 83
all 3820
imp 3821 83
imp 3822 83
imp 3192 3823
imp 3824 83
imp 3171 3825
imp 3826 83
imp 3818 3827
imp 3828 83
+ 17 2046
= 3830 3748
imp 3831 83
all 3832
imp 3833 83
imp 3834 83
all 3835
imp 3836 83
imp 3829 3837
spec 2917 126 2918
spec 3838 5 3839
mp 718 3840 932
mp 3747 3817 3841
+ 281 2046
= 3843 3702
imp 3844 83
all 3845
imp 3846 83
imp 3847 83
all 3848
imp 3849 83
imp 3850 3762
imp 2295 3851
+ 2045 3263
= 3853 3765
imp 3854 83
all 3855
imp 3856 83
imp 3857 83
all 3858
imp 3859 83
= 3853 3718
imp 3861 83
all 3862
imp 3863 83
imp 3864 83
all 3865
imp 3866 83
imp 3725 3867
imp 3860 3868
all 3869
spec 3813 111 3814
spec 3870 17 3871
spec 3852 1 3872
mp 743 3873 932
+ 17 733
= 3875 736
imp 3876 83
all 3877
imp 3878 83
imp 3879 83
all 3880
imp 3881 83
+ 111 2046
= 3883 3702
imp 3884 83
all 3885
imp 3886 83
imp 3887 83
all 3888
imp 3889 83
+ 111 2048
= 3830 3891
imp 3892 83
all 3893
imp 3894 83
imp 3895 83
all 3896
imp 3897 83
imp 3890 3898
+ 17 3263
= 3900 3765
imp 3901 83
all 3902
imp 3903 83
imp 3904 83
all 3905
imp 3906 83
imp 3725 3907
all 3908
spec 337 126 932
spec 3909 1 3910
spec 3899 17 3911
imp 3165 392
= 3193 126
imp 3914 83
all 3915
imp 3916 83
imp 3917 83
imp 3192 3918
imp 3919 83
imp 3171 3920
imp 3921 83
imp 3913 3922
imp 3923 83
= 3830 2288
imp 3925 83
all 3926
imp 3927 83
imp 3928 83
all 3929
imp 3930 83
imp 3924 3931
spec 2546 126 2547
spec 3932 1 3933
mp 731 3934 932
mp 3882 3912 3935
mp 2867 3874 3936
mp 3739 3842 3937
mp 2860 3732 3938
mp 715 932 932
intro 3940
intro 3941
mp 717 932 3942
intro 3943
dne 3944
= 0 126
imp 3946 83
= 2 281
imp 3948 83
all 3949
imp 3950 83
spec 3614 126 3615
spec 96 126 932
mp 3951 3952 3953
subst 190 0 126 932 3384
mp 696 932 3955
intro 3956
mp 3947 3954 3957
mp 702 3945 3958
mp 706 932 932
intro 3960
intro 3961
mp 713 3959 3962
intro 3963
dne 3964
mp 706 3939 3965
mp 728 932 932
intro 3967
intro 3968
mp 730 932 3969
intro 3970
dne 3971
mp 702 3972 3958
mp 546 932 932
intro 3974
intro 3975
mp 726 3973 3976
intro 3977
dne 3978
mp 546 3966 3979
mp 103 932 3980
intro 3981
mp 719 932 932
intro 3983
intro 3984
mp 730 932 3985
intro 3986
dne 3987
mp 696 3988 932
subst 447 1 17 3989 1583
+ 281 679
+ 126 48
= 3991 3992
imp 3993 83
all 3994
imp 3995 83
imp 3996 83
all 3997
imp 3998 83
imp 3999 3428
imp 3428 3999
imp 4001 83
imp 4000 4002
+ 732 679
= 4004 681
imp 4005 83
all 4006
imp 4007 83
imp 4008 83
all 4009
imp 4010 83
imp 4011 3458
imp 3458 4011
imp 4013 83
imp 4012 4014
imp 4015 83
spec 694 111 932
spec 4016 17 4017
mp 4000 932 932
intro 4019
intro 4020
mp 4003 4018 4021
intro 4022
dne 4023
+ 732 69
+ 281 70
= 4025 4026
imp 4027 83
all 4028
imp 4029 83
imp 4030 83
all 4031
imp 4032 83
subst 4033 126 0 932 932
mp 3999 4024 4034
subst 3458 17 1 3990 4035
mp 698 932 932
intro 4037
intro 4038
mp 717 932 4039
intro 4040
dne 4041
mp 696 4042 932
subst 553 111 1 4036 4043
mp 103 932 4044
intro 4045
mp 3700 3982 4046
intro 4047
dne 4048
intro 4049
mp 744 932 4050
= 2852 736
imp 4052 83
all 4053
imp 4054 83
imp 4055 83
all 4056
imp 4057 83
= 734 2844
imp 4059 83
all 4060
imp 4061 83
imp 4062 83
all 4063
imp 4064 83
= 2287 3207
imp 4066 83
all 4067
imp 4068 83
imp 4069 83
all 4070
imp 4071 83
imp 3709 3762
imp 4072 4073
spec 3870 5 3871
spec 4074 17 4075
= 3830 3207
imp 4077 83
all 4078
imp 4079 83
imp 4080 83
all 4081
imp 4082 83
imp 3709 4083
spec 3909 5 3910
spec 4084 111 4085
mp 3747 4086 3841
mp 4065 4076 4087
refl 5
law 4089
subst 416 5 1 932 4090
subst 3931 1 5 4091 3935
mp 4058 4088 4092
intro 4093
mp 745 4051 4094
intro 4095
intro 4096
intro 4097
gen 4098
gen 4099
gen 4100
gen 4101
gen 4102
mp 755 3699 4103
intro 4104
* 0 17
+ 126 4106
= 4107 1
= 680 1
add0 17
law 4110
= 680 112
spec 49 1 932
refl 681
law 4114
subst 4112 48 0 4113 4115
subst 4109 1175 17 4111 4116
subst 4108 681 17 4117 932
= 1 4107
+ 111 0
add0 111
law 4121
= 4107 127
spec 49 5 932
refl 680
law 4125
subst 4123 679 0 4124 4126
subst 4108 4120 111 4122 4127
subst 4119 680 111 4128 4126
subst 3458 680 17 4118 4129
mp 3428 932 4130
intro 4131
gen 4132
mp 684 932 4133
intro 4134
dne 4135
mp 37 932 4136
intro 4137
gen 4138
mp 687 932 4139
intro 4140
dne 4141
intro 4142
mp 689 932 4143
+ 126 679
= 4145 681
imp 4146 83
all 4147
imp 4148 83
imp 4149 83
all 4150
imp 4151 83
+ 17 679
= 4153 681
imp 4154 83
all 4155
imp 4156 83
imp 4157 83
all 4158
imp 4159 83
spec 677 0 932
spec 4160 5 4161
subst 4152 5 1 932 4162
intro 4163
mp 690 4144 4164
intro 4165
gen 4166
gen 4167
mp 695 4105 4168
intro 4169
+ 5 3392
+ 5 70
= 4171 4172
imp 4173 83
all 4174
imp 4175 83
spec 674 0 932
+ 1 3388
= 4178 4178
spec 4174 0 932
refl 4178
law 4181
mp 4179 4180 4182
intro 4183
mp 4176 4177 4184
intro 4185
gen 4186
gen 4187
mp 678 4170 4188
intro 4189
= 8 111
imp 4191 83
all 4192
imp 4193 83
imp 4194 553
imp 120 4195
spec 213 5 932
spec 4196 1 4197
+ 5 126
= 532 4199
imp 4200 83
all 4201
imp 4202 83
imp 4203 120
imp 308 4204
+ 5 281
= 168 4206
imp 4207 83
all 4208
imp 4209 83
imp 4210 107
imp 2860 4211
all 4212
spec 657 17 932
spec 4213 5 4214
spec 4205 1 4215
mp 325 4216 932
= 112 649
imp 4218 83
all 4219
imp 4220 83
= 127 5
imp 4222 83
all 4223
imp 4224 83
imp 4225 1357
imp 3094 4226
= 511 17
imp 4228 83
all 4229
imp 4230 83
imp 107 2942
imp 4231 4232
all 4233
spec 124 6 932
spec 4234 17 4235
spec 4227 42 4236
mp 662 4237 932
spec 4219 1 932
= 112 2162
spec 15 17 932
spec 4240 1 4241
mp 1167 4239 4242
intro 4243
mp 4221 4238 4244
mp 653 4217 4245
mp 107 4198 4246
= 7 603
imp 4248 83
all 4249
imp 4250 83
= 168 4199
imp 4252 83
all 4253
imp 4254 83
imp 4255 107
imp 301 4256
spec 4213 1 4214
spec 4257 5 4258
+ 126 284
= 3007 4260
imp 4261 83
all 4262
imp 4263 83
imp 4264 83
all 4265
imp 4266 83
imp 308 4267
= 3875 2844
imp 4269 83
all 4270
imp 4271 83
imp 4272 83
all 4273
imp 4274 83
imp 2860 4275
all 4276
spec 337 17 932
spec 4277 5 4278
spec 4268 1 4279
mp 325 4280 932
mp 334 4259 4281
= 112 603
imp 4283 83
all 4284
imp 4285 83
imp 4225 185
imp 2810 4287
+ 5 17
imp 107 1357
imp 2806 4290
all 4291
spec 124 192 932
spec 4292 17 4293
spec 4288 4289 4294
mp 376 4295 932
= 18 4289
spec 4284 5 932
spec 4240 5 4241
mp 4297 4298 4299
intro 4300
mp 4286 4296 4301
mp 4251 4282 4302
mp 203 4247 4303
intro 4304
intro 4305
intro 4306
gen 4307
gen 4308
gen 4309
mp 668 4190 4310
intro 4311
= 168 17
imp 4313 83
all 4314
imp 4315 83
spec 180 5 932
+ 649 1
= 4318 17
imp 4319 83
all 4320
imp 4321 83
= 532 601
imp 4323 83
all 4324
imp 4325 83
+ 601 1
= 4327 5
imp 4328 83
all 4329
imp 4330 83
imp 4331 1357
imp 4326 4332
spec 4234 42 4235
spec 4333 5 4334
mp 653 4335 932
imp 185 4331
imp 301 4337
+ 17 281
+ 4339 1
= 4340 5
imp 4341 83
all 4342
imp 4343 83
imp 185 4344
imp 2860 4345
all 4346
spec 647 17 932
spec 4347 1 4348
spec 4338 5 4349
mp 334 4350 4281
imp 120 83
imp 4352 376
spec 508 5 932
spec 4353 1 4354
mp 199 4355 932
mp 425 4351 4356
mp 4322 4336 4357
mp 4316 4317 4358
intro 4359
dne 4360
intro 4361
intro 4362
gen 4363
gen 4364
gen 4365
mp 658 4312 4366
intro 4367
= 25 167
imp 4369 83
all 4370
imp 4371 83
= 112 354
imp 4373 83
all 4374
imp 4375 83
imp 1357 120
imp 4376 4377
= 127 17
imp 4379 83
all 4380
imp 4381 83
imp 107 4225
imp 4382 4383
all 4384
spec 124 5 932
spec 4385 6 4386
spec 4378 1 4387
spec 101 5 932
mp 4372 4388 4389
mp 185 4390 932
= 2109 17
imp 4392 83
all 4393
imp 4394 83
= 158 17
imp 4396 83
all 4397
imp 4398 83
= 2109 134
imp 4400 83
all 4401
imp 4402 83
+ 126 281
+ 4404 1
= 4405 132
imp 4406 83
all 4407
imp 4408 83
= 133 5
imp 4410 83
all 4411
imp 4412 83
= 4405 5
imp 4414 83
all 4415
imp 4416 83
imp 4413 4417
imp 4409 4418
+ 281 732
+ 4420 1
= 4421 17
imp 4422 83
all 4423
imp 4424 83
= 4421 5
imp 4426 83
all 4427
imp 4428 83
imp 107 4429
imp 4425 4430
all 4431
spec 124 603 932
spec 4432 25 4433
spec 4419 5 4434
= 112 111
imp 4436 83
all 4437
imp 4438 83
= 127 126
imp 4440 83
all 4441
imp 4442 83
= 2193 5
imp 4444 83
all 4445
imp 4446 83
= 4405 2112
imp 4448 83
all 4449
imp 4450 83
imp 4447 4451
imp 4443 4452
= 2193 281
imp 4454 83
all 4455
imp 4456 83
+ 1792 1
+ 281 5
= 4458 4459
imp 4460 83
all 4461
imp 4462 83
imp 107 4463
imp 4457 4464
all 4465
+ 732 1
= 4467 111
imp 4468 83
all 4469
imp 4470 83
+ 732 17
+ 4472 1
= 4473 134
imp 4474 83
all 4475
imp 4476 83
imp 107 4477
imp 4471 4478
all 4479
all 4480
spec 143 17 932
spec 4481 17 4482
spec 4466 111 4483
spec 4453 1 4484
spec 91 17 932
mp 4439 4485 4486
= 284 5
imp 4488 83
all 4489
imp 4490 83
imp 191 4447
imp 4491 4492
spec 599 111 932
spec 4493 1 4494
+ 132 284
= 283 4496
imp 4497 83
all 4498
imp 4499 83
imp 4500 83
all 4501
imp 4502 83
imp 4503 3304
imp 3304 4503
imp 4505 83
imp 4504 4506
+ 1792 735
= 734 4508
imp 4509 83
all 4510
imp 4511 83
imp 4512 83
all 4513
imp 4514 83
imp 4515 4491
imp 4491 4515
imp 4517 83
imp 4516 4518
imp 4519 83
+ 622 2048
= 3883 4521
imp 4522 83
all 4523
imp 4524 83
imp 4525 83
all 4526
imp 4527 83
= 735 5
imp 4529 83
all 4530
imp 4531 83
imp 4528 4532
imp 4532 4528
imp 4534 83
imp 4533 4535
imp 4536 83
all 4537
spec 637 111 932
spec 4538 17 4539
spec 4520 1 4540
mp 4504 932 932
intro 4542
intro 4543
mp 4507 4541 4544
intro 4545
dne 4546
= 1 134
refl 25
law 4549
subst 4548 25 5 932 4550
subst 3739 5 25 4551 932
mp 4503 4547 4552
mp 3304 4495 4553
mp 191 4554 932
mp 4225 4487 4555
mp 4403 4435 4556
= 134 1
imp 4558 4413
spec 109 25 932
spec 4559 5 4560
mp 104 4561 932
mp 4399 4557 4562
intro 4563
imp 1580 83
imp 2942 4565
spec 188 17 932
spec 4566 5 4567
mp 2806 4568 932
= 4120 1
= 4120 112
refl 1175
law 4572
subst 4571 0 1 1698 4573
subst 4570 25 5 932 4574
= 1 4120
subst 4576 1175 17 4111 4573
subst 1580 1175 5 4575 4577
mp 37 4569 4578
intro 4579
mp 191 4564 4580
mp 4395 932 4581
intro 4582
gen 4583
mp 106 4391 4584
intro 4585
dne 4586
intro 4587
intro 4588
gen 4589
gen 4590
gen 4591
mp 648 4368 4592
intro 4593
imp 3311 3304
spec 279 17 932
spec 4595 1 4596
+ 622 315
+ 4120 317
= 4598 4599
imp 4600 83
all 4601
imp 4602 83
imp 4603 83
all 4604
imp 4605 83
+ 603 282
+ 1175 284
= 4607 4608
imp 4609 83
all 4610
imp 4611 83
imp 4612 83
all 4613
imp 4614 83
= 293 3108
imp 4616 83
all 4617
imp 4618 83
imp 4619 83
all 4620
imp 4621 83
imp 4615 4622
+ 601 733
+ 603 735
= 4624 4625
imp 4626 83
all 4627
imp 4628 83
imp 4629 83
all 4630
imp 4631 83
imp 4632 2851
all 4633
+ 601 2046
+ 603 2048
= 4635 4636
imp 4637 83
all 4638
imp 4639 83
imp 4640 83
all 4641
imp 4642 83
= 3701 3891
imp 4644 83
all 4645
imp 4646 83
imp 4647 83
all 4648
imp 4649 83
imp 4643 4650
all 4651
all 4652
spec 615 17 932
spec 4653 1 4654
spec 4634 0 4655
spec 4623 5 4656
+ 1833 282
= 4658 294
imp 4659 83
all 4660
imp 4661 83
imp 4662 83
all 4663
imp 4664 83
= 1 1175
refl 1173
law 4667
subst 4666 1173 5 1179 4668
refl 8
law 4670
spec 4268 8 4279
mp 630 4672 932
subst 4267 8 8 4671 4673
subst 4665 5 1173 4669 4674
mp 4606 4657 4675
mp 2995 4597 4676
intro 4677
mp 631 932 4678
= 4598 327
imp 4680 83
all 4681
imp 4682 83
imp 4683 83
all 4684
imp 4685 83
+ 1833 284
= 3007 4687
imp 4688 83
all 4689
imp 4690 83
imp 4691 83
all 4692
imp 4693 83
imp 4665 4694
spec 4277 8 4278
spec 4695 5 4696
+ 126 0
+ 4698 284
= 3007 4699
imp 4700 83
all 4701
imp 4702 83
imp 4703 83
all 4704
imp 4705 83
imp 4622 4615
imp 2851 4632
all 4708
imp 4650 4643
all 4710
all 4711
spec 620 17 932
spec 4712 1 4713
spec 4709 0 4714
spec 4707 5 4715
spec 3312 1 3313
mp 254 4717 932
mp 2995 4716 4718
subst 4706 8 8 4671 4719
subst 4665 1173 5 1179 4720
mp 4686 4697 4721
intro 4722
mp 632 4679 4723
intro 4724
gen 4725
gen 4726
gen 4727
mp 638 4594 4728
intro 4729
+ 2227 733
+ 2080 735
= 4731 4732
imp 4733 83
all 4734
imp 4735 83
imp 4736 83
all 4737
imp 4738 83
+ 126 732
+ 4740 2046
+ 4404 2048
= 4741 4742
imp 4743 83
all 4744
imp 4745 83
imp 4746 83
all 4747
imp 4748 83
= 2250 4732
imp 4750 83
all 4751
imp 4752 83
spec 4747 5 932
spec 4751 1 932
= 2250 1
= 1 2121
= 2121 1
subst 4758 2079 2075 2120 2129
subst 4757 604 2075 4759 2128
subst 2324 2075 604 4760 2329
subst 2335 283 285 932 2337
subst 2321 2303 604 4761 4762
= 1 2320
subst 4764 2302 2181 2339 2337
subst 4756 2226 2181 2249 2254
subst 4756 2181 2302 4765 4766
subst 4756 2302 604 4763 4767
mp 605 4755 4768
intro 4769
mp 4753 4754 4770
intro 4771
mp 4749 932 4772
intro 4773
gen 4774
mp 288 932 4775
intro 4776
dne 4777
mp 4739 932 4778
intro 4779
gen 4780
mp 291 932 4781
intro 4782
dne 4783
intro 4784
gen 4785
gen 4786
gen 4787
gen 4788
mp 621 4730 4789
intro 4790
subst 4758 2075 2303 2330 4759
subst 4756 604 2303 4792 932
= 1 2250
subst 4794 602 2181 4766 2253
subst 2321 2181 602 4795 2339
subst 2321 602 2303 4793 4796
mp 2304 2319 4797
mp 286 2301 4798
intro 4799
mp 2299 2300 4800
intro 4801
mp 2295 932 4802
intro 4803
gen 4804
mp 607 932 4805
intro 4806
dne 4807
mp 743 932 4808
intro 4809
gen 4810
mp 610 932 4811
intro 4812
dne 4813
intro 4814
gen 4815
gen 4816
gen 4817
gen 4818
mp 616 4791 4819
intro 4820
+ 147 1
= 4822 17
imp 4823 83
all 4824
imp 4825 83
= 112 147
imp 4827 83
all 4828
imp 4829 83
= 127 145
imp 4831 83
all 4832
imp 4833 83
= 146 5
imp 4835 83
all 4836
imp 4837 83
imp 4838 4225
imp 4834 4839
= 2193 17
imp 4841 83
all 4842
imp 4843 83
imp 107 4447
imp 4844 4845
all 4846
spec 124 17 932
spec 4847 70 4848
spec 4840 5 4849
= 127 315
imp 4851 83
all 4852
imp 4853 83
imp 346 4854
spec 595 17 932
spec 4855 1 4856
spec 3614 1 3615
spec 96 1 932
mp 96 4858 4859
subst 190 0 1 932 3384
mp 190 932 4861
intro 4862
mp 2718 4860 4863
mp 346 4857 4864
mp 4830 4850 4865
= 147 1
imp 4867 4838
spec 109 70 932
spec 4868 5 4869
mp 274 4870 932
mp 4826 4866 4871
intro 4872
mul0 17
law 4874
= 147 242
refl 70
law 4877
subst 4876 1 0 932 4878
subst 4867 3392 0 4875 4879
= 1 147
subst 4881 70 5 932 4878
subst 553 70 0 4880 4882
mp 415 932 4883
intro 4884
mp 191 4873 4885
mp 116 932 4886
intro 4887
gen 4888
mp 276 932 4889
intro 4890
dne 4891
intro 4892
intro 4893
gen 4894
gen 4895
mp 600 4821 4896
intro 4897
* 17 51
+ 4899 1
= 4900 69
imp 4901 83
all 4902
imp 4903 83
= 25 4899
imp 4905 83
all 4906
imp 4907 83
* 111 51
= 112 4909
imp 4910 83
all 4911
imp 4912 83
+ 4909 1
= 4914 5
imp 4915 83
all 4916
imp 4917 83
imp 4918 120
imp 4913 4919
* 5 51
spec 4385 4921 4386
spec 4920 59 4922
= 5 4921
imp 553 120
spec 109 5 932
spec 4925 4921 4926
= 1 4899
spec 53 5 932
refl 4921
law 4930
subst 4928 4921 5 4929 4931
mp 4924 4927 4932
mp 4908 4923 4933
= 25 17
imp 4935 83
all 4936
imp 4937 83
= 4914 147
imp 4939 83
all 4940
imp 4941 83
imp 346 4942
imp 4439 4943
= 146 315
imp 4945 83
all 4946
imp 4947 83
imp 107 4948
imp 4443 4949
all 4950
= 2193 111
imp 4952 83
all 4953
imp 4954 83
+ 3447 1
= 4956 147
imp 4957 83
all 4958
imp 4959 83
imp 107 4960
imp 4955 4961
all 4962
all 4963
spec 156 5 932
spec 4964 5 4965
spec 4951 51 4966
spec 4944 1 4967
spec 91 5 932
mp 4938 4968 4969
mp 346 4970 932
mp 4904 4934 4971
intro 4972
gen 4973
gen 4974
mp 596 4898 4975
intro 4976
= 4822 126
imp 4978 83
imp 478 4979
imp 4980 83
imp 4981 83
all 4982
imp 4983 83
imp 397 4984
imp 4985 83
imp 3037 4986
imp 4987 83
imp 4988 83
all 4989
imp 1678 83
imp 376 4991
imp 4992 83
imp 4993 83
all 4994
imp 4995 83
imp 421 4996
imp 4997 83
imp 497 4998
imp 4999 83
imp 5000 83
all 5001
imp 5002 83
spec 505 17 932
spec 5003 5 5004
= 316 3020
imp 5006 83
all 5007
imp 5008 83
imp 5009 83
all 5010
imp 5011 83
spec 5010 1 932
+ 111 3392
= 4172 5014
spec 580 0 932
= 265 1
+ 147 17
= 5018 1
* 111 0
+ 126 5020
= 1 5021
= 5021 1
= 5021 127
refl 5014
law 5025
subst 5024 3392 0 4875 5026
subst 5023 4120 111 4122 5027
subst 5022 5014 111 5028 5026
= 146 281
imp 5030 83
imp 546 5031
imp 5032 83
imp 5033 83
all 5034
imp 5035 83
imp 3061 5036
imp 5037 83
imp 3360 5038
imp 5039 83
imp 3056 1637
= 3062 281
imp 5042 83
all 5043
imp 5044 83
imp 5045 83
imp 478 5046
imp 5047 83
imp 3061 5048
imp 5049 83
imp 5041 5050
imp 5051 83
imp 5052 4978
imp 5040 5053
imp 696 415
= 4956 732
imp 5056 83
imp 3192 5057
imp 5058 83
imp 5059 83
all 5060
imp 5061 83
imp 702 5062
imp 5063 83
imp 5055 5064
imp 5065 83
imp 696 1665
= 720 732
imp 5068 83
all 5069
imp 5070 83
imp 5071 83
imp 546 5072
imp 5073 83
imp 702 5074
imp 5075 83
imp 5067 5076
imp 5077 83
imp 5078 548
imp 5066 5079
all 5080
= 480 2045
imp 5082 83
imp 478 5083
imp 5084 83
imp 5085 83
all 5086
imp 5087 83
imp 397 5088
imp 5089 83
imp 474 5090
imp 5091 83
= 1 732
imp 391 5093
= 398 2045
imp 5095 83
all 5096
imp 5097 83
imp 5098 83
imp 376 5099
imp 5100 83
imp 397 5101
imp 5102 83
imp 5094 5103
imp 5104 83
= 377 732
imp 5105 5106
imp 5092 5107
all 5108
all 5109
spec 576 111 932
spec 5110 17 5111
spec 5081 1 5112
spec 5054 5 5113
mp 4988 5114 932
mp 768 5115 932
subst 5019 111 5014 5029 5116
+ 1295 5
= 1 5018
= 5018 42
* 1 111
= 242 5121
spec 66 17 932
spec 5122 1 5123
refl 426
law 5125
subst 5120 70 1295 5124 5126
subst 5119 426 5118 5127 5126
+ 5 1295
spec 1167 1295 1168
= 265 25
refl 4172
law 5132
subst 5131 70 1295 5124 5133
subst 5017 5129 5118 5130 5134
subst 5017 5118 426 5128 5135
subst 5017 426 5014 5117 5136
mp 5015 5016 5137
intro 5138
mp 582 5013 5139
intro 5140
mp 5012 932 5141
intro 5142
gen 5143
mp 4990 5005 5144
intro 5145
dne 5146
intro 5147
gen 5148
gen 5149
gen 5150
mp 589 4977 5151
intro 5152
imp 3056 391
+ 537 1
= 5155 281
imp 5156 83
imp 546 5157
imp 5158 83
imp 5159 83
all 5160
imp 5161 83
imp 3061 5162
imp 5163 83
imp 5154 5164
imp 5165 83
imp 5052 484
imp 5166 5167
imp 3061 5168
imp 5078 551
imp 5066 5170
imp 702 5171
all 5172
imp 5106 83
imp 376 5174
imp 5175 83
imp 5105 5176
imp 5092 5177
imp 397 5178
all 5179
all 5180
spec 570 111 932
spec 5181 17 5182
spec 5173 5 5183
spec 5169 1 5184
mp 397 5185 3666
mp 491 5186 932
mp 409 5187 932
mp 378 932 932
intro 5189
intro 5190
mp 380 5188 5191
intro 5192
dne 5193
mp 378 932 5194
intro 5195
+ 479 5
= 5197 1
spec 3 1 932
= 5197 13
= 479 1
= 479 1295
refl 69
law 5203
subst 5202 17 0 932 5204
subst 5201 679 0 4124 5205
refl 377
law 5207
subst 5200 69 0 5206 5208
subst 5198 2 1 5199 5209
subst 5198 1 111 3677 5210
mp 378 932 5211
intro 5212
mp 3418 5196 5213
intro 5214
dne 5215
intro 5216
intro 5217
gen 5218
gen 5219
gen 5220
gen 5221
mp 577 5153 5222
intro 5223
mp 488 932 932
intro 5225
intro 5226
mp 490 932 5227
intro 5228
dne 5229
mp 397 5230 932
= 5197 126
imp 5232 83
imp 2810 5233
imp 5234 83
* 281 126
+ 5236 1
= 5237 732
imp 5238 83
imp 3192 5239
imp 5240 83
= 5 17
imp 5242 83
imp 1580 5243
+ 537 5
= 5245 281
imp 5246 83
imp 706 5247
imp 5248 83
+ 5236 17
= 5250 732
imp 5251 83
imp 3713 5252
imp 5253 83
imp 3457 3509
imp 5254 5255
= 511 2045
imp 5257 83
all 5258
imp 5259 83
* 732 281
+ 5261 111
= 5262 2045
imp 5263 83
imp 5260 5264
imp 5265 83
= 281 5
imp 5267 4565
imp 5268 83
imp 3480 5269
imp 5266 5270
all 5271
* 2045 732
+ 5273 17
= 5274 3205
imp 5275 83
imp 3491 5276
imp 5277 83
= 732 5
imp 5279 554
imp 5280 83
imp 3506 5281
imp 5278 5282
all 5283
all 5284
spec 3538 111 3555
spec 5285 5 5286
spec 5272 1 5287
spec 5256 17 5288
mp 5249 5289 932
mp 3430 5290 932
mp 5242 932 932
intro 5292
intro 5293
mp 5244 5291 5294
intro 5295
dne 5296
subst 5241 5 17 5297 932
intro 5298
mp 3430 5299 3571
mp 542 932 5300
intro 5301
gen 5302
mp 3423 932 5303
intro 5304
dne 5305
intro 5306
mp 3424 5307 3585
intro 5308
mp 2810 5309 3593
intro 5310
mp 3061 3606 932
mp 3427 5311 5312
intro 5313
mp 481 932 932
intro 5315
intro 5316
mp 483 932 5317
intro 5318
dne 5319
mp 481 5314 5320
intro 5321
mp 478 932 932
intro 5323
intro 5324
mp 483 932 5325
intro 5326
dne 5327
mp 478 5322 5328
intro 5329
mp 484 5330 932
mp 5235 932 5331
intro 5332
gen 5333
mp 486 5231 5334
intro 5335
dne 5336
intro 5337
intro 5338
intro 5339
gen 5340
gen 5341
gen 5342
gen 5343
mp 571 5224 5344
intro 5345
= 281 192
imp 5347 83
all 5348
spec 347 126 932
spec 2944 126 2949
mp 2934 5351 2959
intro 3569
intro 5353
mp 541 932 5354
intro 5355
dne 5356
mp 536 5352 5357
mp 702 5350 5358
= 126 17
imp 552 83
imp 5360 5361
imp 5362 83
= 511 6
imp 5364 83
all 5365
imp 5366 83
* 192 126
+ 5368 111
= 5369 732
imp 5370 83
imp 5367 5371
imp 5372 83
* 192 17
+ 5374 5
= 5375 732
imp 5376 83
imp 172 5377
imp 5378 83
= 112 281
imp 5380 83
all 5381
imp 5382 83
= 4467 5
imp 5384 83
all 5385
imp 5386 83
= 8 732
imp 5388 83
all 5389
imp 5390 83
imp 5391 3481
imp 5387 5392
spec 213 126 932
spec 5393 17 5394
= 532 167
imp 5396 83
all 5397
imp 5398 83
* 6 111
+ 5400 17
= 5401 2045
+ 58 126
= 5403 2045
= 8 126
imp 5405 83
all 5406
imp 5407 83
imp 5404 5408
imp 5402 5409
imp 5399 5410
= 511 354
imp 5412 83
all 5413
imp 5414 83
* 167 5
+ 5416 111
= 5417 3205
* 167 1
+ 5419 281
= 5420 3205
imp 5421 203
imp 5418 5422
imp 5415 5423
all 5424
= 3442 510
imp 5426 83
all 5427
imp 5428 83
* 354 5
+ 5430 126
= 5431 3514
+ 359 17
= 5433 3514
imp 5434 203
imp 5432 5435
imp 5429 5436
all 5437
all 5438
= 518 3539
= 521 3539
imp 5441 203
imp 5440 5442
imp 516 5443
all 5444
all 5445
all 5446
v n11
= 518 5448
= 521 5448
imp 5450 203
imp 5449 5451
imp 516 5452
all 5453
all 5454
all 5455
all 5456
spec 530 732 932
spec 5457 1 5458
spec 5447 5 5459
spec 5439 111 5460
spec 5425 17 5461
spec 5411 126 5462
mp 172 5463 932
mp 5376 5464 932
mp 5370 5465 932
mp 4955 5395 5466
= 3442 167
imp 5468 83
all 5469
imp 5470 83
* 6 281
+ 5472 126
= 5473 2045
+ 58 17
= 5475 2045
imp 5476 5391
imp 5474 5477
imp 5471 5478
= 3465 354
imp 5480 83
all 5481
imp 5482 83
+ 5416 281
= 5484 3205
+ 5419 111
= 5486 3205
imp 5487 203
imp 5485 5488
imp 5483 5489
all 5490
s 2045
+ 5492 1
= 5493 510
imp 5494 83
all 5495
imp 5496 83
+ 5430 732
= 5498 3514
imp 5499 5435
imp 5497 5500
all 5501
all 5502
spec 5447 111 5459
spec 5503 5 5504
spec 5491 126 5505
spec 5479 17 5506
mp 5367 5507 932
mp 5370 5508 932
mp 5376 5509 932
mp 5383 5467 5510
mp 5360 932 5511
+ 5368 5
= 5369 5513
= 2102 42
imp 5515 5360
= 2194 13
imp 5517 5267
all 5518
spec 46 111 932
spec 5519 5 5520
spec 5516 5368 5521
= 5473 1
= 2045 1
= 5401 5475
refl 126
law 5526
subst 1665 126 17 5511 5527
refl 5375
law 5529
subst 5525 17 126 5528 5530
= 1 5401
subst 5532 5375 732 932 5530
subst 5524 5375 5513 5531 5533
subst 5523 732 5513 5534 932
mp 5514 5522 5535
mp 552 5512 5536
intro 5537
intro 5538
mp 5376 932 932
intro 5540
intro 5541
mp 5378 932 5542
intro 5543
dne 5544
mp 5376 5539 5545
intro 5546
mp 172 932 932
intro 5548
intro 5549
mp 5378 932 5550
intro 5551
dne 5552
mp 172 5547 5553
intro 5554
+ 5121 17
= 5556 2045
imp 5557 83
imp 1357 5558
imp 5559 83
subst 5560 281 192 932 932
mp 5379 5555 5561
intro 5562
mp 5370 932 932
intro 5564
intro 5565
mp 5372 932 5566
intro 5567
dne 5568
mp 5370 5563 5569
intro 5570
mp 5367 932 932
intro 5572
intro 5573
mp 5372 932 5574
intro 5575
dne 5576
mp 5367 5571 5577
intro 5578
= 3442 5
imp 5580 83
all 5581
imp 5582 83
+ 2074 126
= 5584 2045
imp 5585 83
imp 5583 5586
imp 5587 83
subst 5588 281 192 932 932
mp 5373 5579 5589
mp 5363 932 5590
intro 5591
gen 5592
mp 5349 5359 5593
intro 5594
dne 5595
intro 5596
intro 5597
gen 5598
gen 5599
gen 5600
gen 5601
gen 5602
gen 5603
mp 564 5346 5604
intro 5605
* 512 17
+ 5607 126
s 5608
+ 5609 1
= 5610 5608
imp 5611 83
all 5612
imp 5613 83
spec 180 518 932
* 512 5
+ 5616 111
+ 5617 1
= 5618 5608
imp 5619 83
all 5620
imp 5621 83
= 5610 5617
imp 5623 83
all 5624
imp 5625 83
* 3464 111
+ 5627 281
s 5628
+ 5629 1
* 3464 17
+ 5631 126
= 5630 5632
imp 5633 83
all 5634
imp 5635 83
+ 5632 1
= 5637 5
imp 5638 83
all 5639
imp 5640 83
= 5630 5
imp 5642 83
all 5643
imp 5644 83
imp 5641 5645
imp 5636 5646
* 5492 126
+ 5648 732
s 5649
+ 5650 1
= 5651 17
imp 5652 83
all 5653
imp 5654 83
= 5651 5
imp 5656 83
all 5657
imp 5658 83
imp 107 5659
imp 5655 5660
all 5661
s 518
spec 124 5663 932
spec 5662 521 5664
spec 5647 518 5665
+ 5607 512
+ 5667 1
= 5668 5617
imp 5669 83
all 5670
imp 5671 83
= 5610 5667
imp 5673 83
all 5674
imp 5675 83
+ 5627 3464
= 5630 5677
imp 5678 83
all 5679
imp 5680 83
+ 5677 1
= 5682 5
imp 5683 83
all 5684
imp 5685 83
imp 5686 5645
imp 5681 5687
+ 517 510
spec 5662 5689 5664
spec 5688 521 5690
+ 5607 510
+ 5692 1
= 5693 5667
imp 5694 83
all 5695
imp 5696 83
= 5610 5692
imp 5698 83
all 5699
imp 5700 83
+ 5627 512
= 5630 5702
imp 5703 83
all 5704
imp 5705 83
+ 5702 1
= 5707 5
imp 5708 83
all 5709
imp 5710 83
imp 5711 5645
imp 5706 5712
+ 517 354
spec 5662 5714 5664
spec 5713 5689 5715
= 5663 5714
= 5609 1
imp 5718 5645
spec 109 5663 932
spec 5719 5714 5720
= 1 5692
addS 517 111
law 5723
refl 5714
law 5725
subst 5722 5714 5663 5724 5726
mp 5717 5721 5727
mp 5701 5716 5728
+ 5607 1
= 5730 5607
imp 5731 83
all 5732
imp 5733 83
+ 5627 1
= 5735 5627
imp 5736 83
all 5737
imp 5738 83
+ 5627 5
= 5707 5740
imp 5741 83
all 5742
imp 5743 83
imp 5583 5744
imp 5739 5745
+ 5648 1
= 5747 5648
imp 5748 83
all 5749
imp 5750 83
+ 5648 17
+ 5752 1
+ 5648 5
= 5753 5754
imp 5755 83
all 5756
imp 5757 83
imp 107 5758
imp 5751 5759
all 5760
s 3205
* 5762 281
+ 5763 1
= 5764 111
imp 5765 83
all 5766
imp 5767 83
+ 5763 17
+ 5769 1
= 5770 134
imp 5771 83
all 5772
imp 5773 83
imp 107 5774
imp 5768 5775
all 5776
all 5777
spec 143 517 932
spec 5778 517 5779
spec 5761 354 5780
spec 5746 510 5781
spec 91 517 932
mp 5734 5782 5783
mp 516 5784 932
mp 5697 5729 5785
mp 5676 5691 5786
+ 5616 1
= 5788 5617
imp 5789 83
all 5790
imp 5791 83
= 5668 5616
imp 5793 83
all 5794
imp 5795 83
= 5682 5631
imp 5797 83
all 5798
imp 5799 83
+ 5631 1
= 5801 5
imp 5802 83
all 5803
imp 5804 83
imp 5805 5686
imp 5800 5806
+ 5648 5492
+ 5808 1
= 5809 17
imp 5810 83
all 5811
imp 5812 83
= 5809 5
imp 5814 83
all 5815
imp 5816 83
imp 107 5817
imp 5813 5818
all 5819
spec 124 5689 932
spec 5820 520 5821
spec 5807 521 5822
* 512 167
+ 5824 1
= 5825 5616
imp 5826 83
all 5827
imp 5828 83
= 5668 5824
imp 5830 83
all 5831
imp 5832 83
* 3464 354
= 5682 5834
imp 5835 83
all 5836
imp 5837 83
+ 5834 1
= 5839 5
imp 5840 83
all 5841
imp 5842 83
imp 5843 5686
imp 5838 5844
* 510 6
spec 5820 5846 5821
spec 5845 520 5847
= 5689 5846
= 5667 1
imp 5850 5686
spec 109 5689 932
spec 5851 5846 5852
= 1 5824
mulS 510 5
law 5855
refl 5846
law 5857
subst 5854 5846 5689 5856 5858
mp 5849 5853 5859
mp 5833 5848 5860
= 3442 512
imp 5862 83
all 5863
imp 5864 83
= 3465 3464
imp 5866 83
all 5867
imp 5868 83
* 3464 5
= 5839 5870
imp 5871 83
all 5872
imp 5873 83
imp 1357 5874
imp 5869 5875
= 5493 5492
imp 5877 83
all 5878
imp 5879 83
* 5492 17
+ 5881 1
* 5492 5
= 5882 5883
imp 5884 83
all 5885
imp 5886 83
imp 107 5887
imp 5880 5888
all 5889
+ 5762 1
= 5891 111
imp 5892 83
all 5893
imp 5894 83
* 5762 17
+ 5896 1
= 5897 147
imp 5898 83
all 5899
imp 5900 83
imp 107 5901
imp 5895 5902
all 5903
all 5904
spec 156 510 932
spec 5905 510 5906
spec 5890 6 5907
spec 5876 1 5908
spec 91 510 932
mp 5865 5909 5910
mp 185 5911 932
mp 5829 5861 5912
mp 5796 5823 5913
= 521 521
spec 5790 17 932
refl 521
law 5917
mp 5915 5916 5918
intro 5919
mp 5792 5914 5920
mp 5672 5787 5921
mp 5626 5666 5922
= 521 518
= 5617 1
imp 5925 5641
spec 109 521 932
spec 5926 518 5927
= 1 5608
refl 518
law 5930
subst 5929 518 281 932 5931
subst 5925 281 518 5932 932
mp 5924 5928 5933
mp 5622 5923 5934
mp 5614 5615 5935
intro 5936
mp 185 5937 1391
intro 5938
dne 5939
intro 5940
intro 5941
intro 5942
gen 5943
gen 5944
gen 5945
gen 5946
gen 5947
gen 5948
mp 531 5606 5949
intro 5950
imp 447 83
spec 209 1 932
spec 208 5 5953
imp 4352 4194
spec 205 5 932
spec 5955 1 5956
mp 199 5957 932
mp 203 5954 5958
spec 4925 1 4926
subst 447 1 5 932 1583
mp 103 5960 5961
mp 107 932 5962
intro 5963
mp 5952 5959 5964
intro 5965
gen 5966
gen 5967
mp 509 5951 5968
intro 5969
= 377 126
imp 5971 83
imp 376 5972
imp 5973 83
imp 5974 83
all 5975
imp 5976 83
imp 5977 83
all 5978
imp 5979 83
imp 346 5980
spec 389 5 932
spec 5981 1 5982
mp 346 5983 4864
imp 4990 83
imp 551 83
all 5986
imp 5987 83
imp 3061 5988
imp 5989 83
imp 3057 5990
imp 5991 83
imp 5992 83
all 5993
imp 5994 83
spec 5993 5 932
imp 484 5166
imp 551 5066
all 5998
imp 5176 5092
all 6000
all 6001
spec 495 111 932
spec 6002 17 6003
spec 5999 5 6004
spec 5997 1 6005
mp 381 6006 932
mp 491 5996 6007
intro 6008
mp 5995 932 6009
intro 6010
gen 6011
mp 383 932 6012
intro 6013
dne 6014
mp 5985 932 6015
intro 6016
gen 6017
mp 386 5984 6018
intro 6019
dne 6020
mp 504 932 6021
intro 6022
imp 190 3333
+ 3388 1
= 6025 17
imp 6026 83
imp 425 6027
imp 6028 83
imp 6029 83
all 6030
imp 6031 83
imp 346 6032
imp 6033 83
imp 6024 6034
imp 6035 83
spec 502 0 932
mp 6024 932 3385
spec 2719 1 2720
mp 346 6039 932
mp 2717 6040 1698
intro 6041
dne 6042
intro 6043
mp 6033 6038 6044
intro 6045
mp 6036 6037 6046
intro 6047
mp 504 932 6048
intro 6049
mp 191 6023 6050
intro 6051
dne 6052
gen 6053
gen 6054
mp 506 5970 6055
intro 6056
spec 2719 17 2720
= 342 167
imp 6059 83
all 6060
imp 6061 83
imp 185 346
imp 6062 6063
spec 2947 192 2948
spec 6064 17 6065
spec 2955 1 2956
mp 96 6067 4859
mp 352 6066 6068
mp 376 932 932
intro 6070
intro 6071
mp 380 932 6072
intro 6073
dne 6074
mp 376 6069 6075
mp 397 6058 6076
refl 17
law 6078
subst 392 17 0 932 6079
mp 3659 6077 6080
intro 6081
dne 6082
intro 6083
mp 474 932 6084
spec 485 1 932
mp 381 6086 932
intro 6087
intro 6088
mp 488 6085 6089
intro 6090
intro 6091
gen 6092
gen 6093
gen 6094
gen 6095
mp 496 6057 6096
intro 6097
= 8 51
imp 6099 83
all 6100
imp 6101 83
spec 213 1 932
spec 212 51 6103
spec 444 1 932
spec 443 51 6105
mp 465 932 932
intro 6107
intro 6108
mp 467 932 6109
intro 6110
dne 6111
spec 352 51 932
mp 452 6112 6113
mp 456 932 932
intro 6115
intro 6116
mp 463 6114 6117
intro 6118
dne 6119
mp 456 6106 6120
mp 6102 6104 6121
mp 346 6122 4864
intro 6123
intro 6124
gen 6125
gen 6126
mp 473 6098 6127
intro 6128
+ 1170 1
= 6130 1166
imp 6131 83
all 6132
imp 6133 83
= 2113 18
imp 6135 83
all 6136
imp 6137 83
imp 6138 4382
all 6139
spec 165 5 932
spec 6140 1 6141
spec 163 51 6142
= 168 1166
imp 6144 83
all 6145
imp 6146 83
= 6130 167
imp 6148 83
all 6149
imp 6150 83
+ 111 51
+ 6152 1
= 6153 354
imp 6154 83
all 6155
imp 6156 83
= 6153 5
imp 6158 83
all 6159
imp 6160 83
imp 1357 6161
imp 6157 6162
+ 126 51
+ 6164 1
= 6165 17
imp 6166 83
all 6167
imp 6168 83
= 6165 5
imp 6170 83
all 6171
imp 6172 83
imp 107 6173
imp 6169 6174
all 6175
spec 124 1166 932
spec 6176 6 6177
spec 6163 1273 6178
= 1166 6
imp 1172 6161
spec 109 1166 932
spec 6181 6 6182
= 1 167
refl 6
law 6185
subst 6184 6 1065 1189 6186
subst 1172 1065 6 6187 1169
mp 6180 6183 6188
mp 6151 6179 6189
= 7 1166
imp 6191 83
all 6192
imp 6193 83
imp 185 1357
imp 5399 6195
spec 4234 192 4235
spec 6196 1273 6197
mp 172 6198 932
= 192 1273
= 6 1
imp 6201 185
spec 109 192 932
spec 6202 1273 6203
= 1 1166
spec 15 1 932
spec 14 51 6206
refl 1273
law 6208
subst 6205 1273 342 6207 6209
= 1166 1
s 1703
= 1174 192
add0 1
law 6214
refl 6212
law 6216
subst 6213 1703 1 6215 6217
addS 1 0
law 6219
subst 6211 6212 192 6218 6220
subst 6205 1273 192 6221 6209
subst 6201 1273 342 6207 6222
subst 6201 342 1273 6210 6223
mp 6200 6204 6224
mp 6194 6199 6225
mp 6147 6190 6226
mp 6134 6143 6227
intro 6228
gen 6229
gen 6230
mp 445 6129 6231
intro 6232
imp 409 83
all 6234
imp 6235 83
imp 5052 83
all 6237
imp 6238 83
spec 6237 1 932
imp 484 5052
imp 551 5078
all 6242
imp 5176 5105
all 6244
all 6245
spec 413 111 932
spec 6246 17 6247
spec 6243 5 6248
spec 6241 1 6249
mp 381 6250 932
mp 409 6240 6251
intro 6252
mp 6239 932 6253
intro 6254
gen 6255
mp 383 932 6256
intro 6257
dne 6258
mp 6236 932 6259
intro 6260
gen 6261
mp 386 5984 6262
intro 6263
dne 6264
mp 440 932 6265
intro 6266
= 5 5
imp 190 6268
+ 59 17
= 6270 17
imp 6271 83
all 6272
imp 6273 83
imp 6274 83
imp 185 6275
imp 6276 83
imp 346 6277
imp 6278 83
imp 6269 6279
imp 6280 83
spec 438 5 932
intro 4090
mp 6269 932 6283
mp 6278 6284 6044
intro 6285
mp 6281 6282 6286
intro 6287
mp 440 932 6288
intro 6289
mp 191 6267 6290
intro 6291
dne 6292
gen 6293
gen 6294
mp 442 6233 6295
intro 6296
mp 393 932 6084
mp 376 932 6075
spec 400 5 932
mp 380 932 5191
intro 6301
dne 6302
mp 378 6300 6303
intro 6304
mp 402 6299 6305
intro 6306
intro 6307
mp 406 6298 6308
intro 6309
intro 6310
gen 6311
gen 6312
gen 6313
gen 6314
mp 414 6297 6315
intro 6316
spec 347 1 932
mp 346 6318 932
imp 4984 83
all 6320
imp 6321 83
imp 4996 83
all 6323
imp 6324 83
subst 416 5 192 932 4090
= 7 167
imp 6327 83
all 6328
imp 6329 83
+ 5419 5
= 6331 126
imp 6332 83
all 6333
imp 6334 83
imp 6335 83
imp 6330 6336
imp 6337 83
imp 6338 83
all 6339
spec 371 1 932
spec 370 17 6341
= 7 510
imp 6343 83
all 6344
imp 6345 83
+ 5430 1
= 6347 281
imp 6348 83
imp 6346 6349
imp 6350 83
imp 6351 83
all 6352
imp 6353 83
imp 6354 83
all 6355
imp 6356 83
= 7 512
imp 6358 83
all 6359
imp 6360 83
+ 517 1
= 6362 732
imp 6363 83
imp 6361 6364
imp 6365 83
imp 6366 83
all 6367
imp 6368 83
imp 6369 83
all 6370
imp 6371 83
spec 6370 1 932
= 168 354
imp 6374 83
all 6375
imp 6376 83
imp 6377 6333
imp 6378 83
spec 6352 5 932
mp 6377 932 932
mp 6332 6381 932
intro 6382
mp 6379 6380 6383
intro 6384
mp 6354 6373 6385
intro 6386
mp 6372 932 6387
intro 6388
gen 6389
mp 6334 932 6390
intro 6391
dne 6392
intro 6393
mp 6335 932 932
intro 6395
intro 6396
mp 6337 932 6397
intro 6398
dne 6399
mp 6335 6394 6400
intro 6401
mp 6330 932 932
intro 6403
intro 6404
mp 6337 932 6405
intro 6406
dne 6407
mp 6330 6402 6408
intro 6409
mp 6338 6410 932
mp 6357 932 6411
intro 6412
gen 6413
mp 6340 6342 6414
intro 6415
dne 6416
subst 6325 192 5 6326 6417
mp 6322 932 6418
intro 6419
gen 6420
mp 195 6319 6421
intro 6422
dne 6423
intro 6424
gen 6425
gen 6426
mp 390 6317 6427
intro 6428
= 360 167
imp 6430 83
all 6431
imp 6432 83
imp 6433 83
imp 358 6434
imp 6435 83
imp 6436 83
all 6437
imp 6438 83
imp 370 6439
all 6440
= 6331 0
imp 6442 83
all 6443
imp 6444 83
imp 6445 83
imp 6330 6446
imp 6447 83
imp 6448 83
all 6449
imp 6450 83
ind 370
+ 58 0
= 6453 0
imp 6454 83
all 6455
imp 6456 83
imp 6457 83
imp 352 6458
imp 6459 83
spec 6449 0 932
spec 352 1 932
mp 352 932 6462
* 192 0
+ 6464 0
= 6465 0
spec 6455 0 932
* 6 0
+ 6468 0
= 6469 1
mul0 192
law 6471
add0 6464
law 6473
subst 6470 6464 0 6472 6474
mp 6466 6467 6475
intro 6476
mp 6457 6463 6477
intro 6478
mp 6460 6461 6479
intro 6480
mp 6451 6452 6481
+ 520 5
= 6483 354
imp 6484 83
all 6485
imp 6486 83
imp 6487 83
imp 6346 6488
imp 6489 83
imp 6490 83
all 6491
imp 6492 83
mp 364 932 932
intro 6494
intro 6495
mp 366 932 6496
intro 6497
dne 6498
* 512 1
+ 6500 5
= 6501 510
imp 6502 83
all 6503
imp 6504 83
imp 6505 83
imp 6361 6506
imp 6507 83
imp 6508 83
all 6509
imp 6510 83
= 6 354
imp 6512 83
s 167
+ 6514 1
= 6515 510
imp 6516 83
all 6517
imp 6518 83
+ 520 167
= 6520 354
imp 6521 83
all 6522
imp 6523 83
imp 6524 83
imp 6519 6525
imp 6526 83
spec 6509 6 932
= 168 510
imp 6529 83
all 6530
imp 6531 83
imp 1165 83
s 354
+ 6534 1
= 6535 5
imp 6536 83
all 6537
imp 6538 83
imp 6533 6539
imp 1357 6540
spec 209 6 932
spec 6541 354 6542
mp 6532 6543 932
mp 6513 6544 932
mp 6519 932 6545
+ 359 6
= 6547 167
spec 6522 1 932
+ 517 167
= 6550 1
s 360
+ 517 17
s 6553
= 6554 192
refl 6552
law 6556
subst 6555 360 17 932 6557
addS 359 5
law 6559
subst 6551 6552 167 6558 6560
mp 6548 6549 6561
intro 6562
mp 6524 6546 6563
intro 6564
mp 6527 6528 6565
intro 6566
mp 6511 932 6567
intro 6568
+ 520 0
= 6570 354
imp 6571 83
all 6572
imp 6573 83
imp 6574 83
imp 2938 6575
imp 6576 83
spec 6509 0 932
spec 352 111 932
mp 2938 932 6579
* 354 192
+ 6581 0
= 6582 167
spec 6572 192 932
+ 5846 0
= 6585 1
+ 359 354
= 5689 1
+ 64 1
+ 64 167
= 6589 6590
= 1 510
subst 6184 6 354 932 6186
refl 354
law 6594
subst 6592 354 6 6593 6595
+ 58 6
refl 6597
law 6598
subst 6591 6 354 6596 6599
subst 6588 6547 167 6561 6600
mulS 354 1
law 6602
add0 6581
law 6604
subst 6586 6581 6587 6603 6605
subst 6586 6587 167 6601 6606
mp 6583 6584 6607
intro 6608
mp 6574 6580 6609
intro 6610
mp 6577 6578 6611
intro 6612
mp 6511 932 6613
intro 6614
mp 6513 6569 6615
intro 6616
dne 6617
mp 6511 932 6618
intro 6619
gen 6620
mp 363 6499 6621
intro 6622
dne 6623
intro 6624
mp 358 932 932
intro 6626
intro 6627
mp 366 932 6628
intro 6629
dne 6630
mp 358 6625 6631
mp 6493 932 6632
intro 6633
gen 6634
mp 369 932 6635
intro 6636
dne 6637
intro 6638
gen 6639
mp 6441 6482 6640
gen 6641
mp 372 6429 6642
intro 6643
gen 6068
mp 353 6644 6645
intro 6646
spec 197 1 932
mp 191 6648 6042
intro 6649
gen 6650
mp 348 6647 6651
intro 6652
= 316 2988
imp 6654 83
all 6655
imp 6656 83
imp 6657 83
all 6658
imp 6659 83
+ 17 5020
= 6661 266
imp 6662 83
all 6663
imp 6664 83
spec 6658 0 932
= 4171 2759
spec 6663 1 932
= 6661 1
+ 0 147
= 1 6670
= 6670 1
+ 0 1295
spec 3 1295 932
= 6670 2
refl 2759
law 6676
subst 6675 70 1295 5124 6677
subst 6672 6673 1295 6674 6678
subst 6671 2759 1295 6679 6677
subst 4867 1295 2759 6680 5124
subst 553 70 2759 6681 4882
= 6661 25
refl 4171
law 6684
subst 6683 3392 0 4875 6685
subst 6669 1173 5 1179 6686
subst 6669 5 2759 6682 6687
mp 6667 6668 6688
intro 6689
mp 6665 6666 6690
intro 6691
mp 6660 932 6692
intro 6693
gen 6694
mp 276 932 6695
intro 6696
dne 6697
intro 6698
gen 6699
gen 6700
mp 341 6653 6701
intro 6702
= 293 4260
imp 6704 83
all 6705
imp 6706 83
imp 6707 83
all 6708
imp 6709 83
= 2071 3740
imp 6711 83
all 6712
imp 6713 83
imp 6714 83
all 6715
imp 6716 83
spec 6715 1 932
= 318 316
spec 6705 5 932
+ 126 3447
= 1 6721
refl 316
law 6723
subst 6722 316 318 932 6724
mp 6719 6720 6725
intro 6726
mp 6707 6718 6727
intro 6728
mp 6717 932 6729
intro 6730
gen 6731
mp 321 932 6732
intro 6733
dne 6734
mp 6710 932 6735
intro 6736
gen 6737
mp 324 932 6738
intro 6739
dne 6740
intro 6741
gen 6742
gen 6743
gen 6744
mp 338 6703 6745
intro 6746
= 3843 3207
imp 6748 83
all 6749
imp 6750 83
imp 6751 83
all 6752
+ 281 3265
= 3853 6754
imp 6755 83
all 6756
imp 6757 83
imp 6758 83
all 6759
imp 6760 83
+ 3205 3783
+ 732 3785
= 6762 6763
imp 6764 83
all 6765
imp 6766 83
imp 6767 83
all 6768
imp 6769 83
* 3205 132
+ 2045 6771
= 6772 6754
imp 6773 83
all 6774
imp 6775 83
spec 6768 134 932
* 2045 134
+ 732 6778
* 2045 25
+ 126 6780
= 6779 6781
spec 6774 25 932
= 6772 1
+ 2311 2046
* 3205 126
+ 2045 6786
* 3205 17
+ 6787 6788
= 6789 1
* 2045 17
+ 281 6791
+ 6792 2046
+ 732 3519
+ 6794 6788
= 6795 1
+ 3843 6791
+ 732 6788
+ 6798 3519
= 6799 1
+ 3207 6791
+ 3264 3519
= 6802 1
* 1 2045
+ 2152 126
+ 6804 6805
* 3205 134
+ 281 6807
= 1 6808
= 6808 1
+ 6804 2152
+ 126 6811
* 5 3205
* 111 3205
+ 6813 6814
+ 281 6815
= 6816 1
+ 126 2152
+ 6804 6818
+ 281 6814
+ 6813 6820
+ 6813 1
= 6821 6822
spec 2195 2152 2196
refl 6819
law 6825
subst 6823 6818 6805 6824 6826
+ 281 6822
+ 6813 2193
= 6828 6829
+ 732 8
+ 5 4467
= 6831 6832
all 6833
spec 34 126 932
spec 6834 6804 6835
spec 6830 2152 6836
subst 6817 6819 6806 6827 6837
= 6808 2193
= 6807 1
* 2045 42
* 3205 649
= 6842 1
+ 2048 6791
+ 3263 3519
= 6845 1
+ 6804 6791
+ 6813 3519
= 6848 6822
* 1 3205
= 3265 6850
spec 66 2045 932
spec 6851 17 6852
refl 6847
law 6854
subst 6849 6791 2152 6853 6855
+ 1 3519
= 6845 6857
spec 6851 1 6852
refl 6844
law 6860
subst 6858 2048 6804 6859 6861
subst 6846 6847 6811 6856 6862
* 3205 8
+ 3263 3265
= 6864 6865
* 3514 8
+ 3783 3785
= 6867 6868
all 6869
spec 74 2045 932
spec 6870 1 6871
spec 6866 17 6872
subst 6843 6844 6811 6863 6873
= 6807 3265
refl 6780
law 6876
subst 6875 25 42 4242 6877
subst 6840 6841 6811 6874 6878
refl 6781
law 6880
subst 6839 6780 6811 6879 6881
subst 6810 6812 6806 6838 6882
subst 6809 6781 6806 6883 6881
+ 6804 126
+ 6885 2152
+ 6813 281
+ 6887 6814
= 6888 1
+ 6887 1
= 6890 6829
* 17 3514
+ 6892 5
+ 6893 1
+ 6892 8
= 6894 6895
all 6896
spec 23 6804 932
spec 6897 126 6898
spec 6891 2152 6899
subst 6889 6819 6806 6827 6900
+ 6885 6791
+ 6887 3519
= 6903 6890
refl 6902
law 6905
subst 6904 6791 2152 6853 6906
= 6802 6857
= 3264 1
+ 126 6804
spec 2195 6804 2196
= 3264 2193
refl 3207
law 6913
subst 6912 2048 6804 6859 6914
subst 6909 6910 6885 6911 6915
refl 6801
law 6917
subst 6908 3207 6885 6916 6918
subst 6803 6902 6886 6907 6919
subst 6803 6886 6806 6901 6920
subst 6803 6806 6781 6884 6921
= 6799 6857
refl 6797
law 6924
subst 6923 3843 3207 932 6925
subst 6800 6801 6781 6922 6926
* 5 2045
+ 2152 281
+ 6928 6929
= 1 6799
+ 6928 281
+ 6932 2152
* 17 3205
+ 6934 732
+ 6935 6814
= 6936 1
+ 281 2152
+ 6928 6938
+ 732 6814
+ 6934 6940
+ 6934 1
= 6941 6942
+ 1 732
= 4467 6944
spec 15 281 932
spec 6945 2152 6946
refl 6939
law 6948
subst 6943 6938 6929 6947 6949
+ 6935 1
+ 6934 4467
= 6951 6952
* 111 3514
+ 6954 5
+ 6955 1
+ 6954 8
= 6956 6957
all 6958
spec 23 6928 932
spec 6959 281 6960
spec 6953 2152 6961
subst 6937 6939 6930 6950 6962
+ 6932 6791
+ 6935 3519
= 6965 6951
refl 6964
law 6967
subst 6966 6791 2152 6853 6968
= 6798 1
+ 281 6928
spec 6945 6928 6946
= 6798 4467
spec 6851 5 6852
refl 3843
law 6975
subst 6973 2046 6928 6974 6976
subst 6970 6971 6932 6972 6977
subst 6923 3843 6932 6978 6925
subst 6800 6964 6933 6969 6979
subst 6800 6933 6930 6963 6980
subst 6931 6797 6930 6981 6925
+ 6929 6928
+ 6814 732
+ 6984 6934
= 6985 1
+ 2152 6932
+ 6814 6942
+ 6814 1
+ 6934 6989
= 6988 6990
* 126 3514
+ 6992 8
+ 6992 1
+ 5 6994
= 6993 6995
all 6996
spec 34 2152 932
spec 6997 6928 6998
spec 6991 281 6999
+ 2152 6971
+ 732 6934
+ 6814 7002
= 7003 6989
refl 7001
law 7005
subst 7004 6971 6932 6972 7006
+ 6984 1
+ 6814 4467
= 7008 7009
+ 6992 5
+ 7011 1
= 7012 6993
all 7013
spec 23 2152 932
spec 7014 281 7015
spec 7010 6928 7016
subst 6986 7001 6987 7007 7017
subst 6986 6987 6930 7000 7018
+ 6929 2046
+ 6984 6788
= 7021 7008
refl 7020
law 7023
subst 7022 2046 6928 6974 7024
+ 1 6788
= 6795 7026
= 6794 1
= 6794 4467
refl 6792
law 7030
subst 7029 6791 2152 6853 7031
subst 7028 6938 6929 6947 7032
refl 6793
law 7034
subst 7027 6792 6929 7033 7035
subst 6796 7020 6983 7025 7036
subst 6796 6983 6930 7019 7037
subst 6796 6930 6797 6982 7038
subst 6796 6797 6781 6927 7039
= 6789 7026
refl 6785
law 7042
subst 7041 2311 6792 932 7043
subst 6790 6793 6781 7040 7044
+ 2204 732
+ 6928 7046
= 1 6789
+ 7046 6928
* 126 3205
+ 7050 2045
+ 7051 6934
= 7052 1
+ 6928 732
+ 2204 7054
+ 7050 6942
+ 7050 1
+ 6934 7057
= 7056 7058
* 281 3514
+ 7060 8
+ 7060 1
+ 5 7062
= 7061 7063
all 7064
spec 34 2204 932
spec 7065 6928 7066
spec 7059 732 7067
+ 732 6928
+ 2204 7069
+ 2045 6934
+ 7050 7071
= 7072 7057
+ 2045 1
+ 1 2045
= 7074 7075
spec 15 732 932
spec 7076 6928 7077
refl 7070
law 7079
subst 7073 7069 7054 7078 7080
+ 7051 1
+ 7050 7074
= 7082 7083
+ 7060 5
+ 7085 1
= 7086 7061
all 7087
spec 23 2204 932
spec 7088 732 7089
spec 7084 6928 7090
subst 7053 7070 7055 7081 7091
subst 7053 7055 7047 7068 7092
+ 7046 2046
+ 7051 6788
= 7095 7082
refl 7094
law 7097
subst 7096 2046 6928 6974 7098
= 6787 1
+ 732 2204
spec 7076 2204 7077
= 6787 7074
spec 6851 111 6852
refl 2311
law 7105
subst 7103 2310 2204 7104 7106
subst 7100 7101 7046 7102 7107
subst 7041 2311 7046 7108 7043
subst 6790 7094 7049 7099 7109
subst 6790 7049 7047 7093 7110
subst 7048 6785 7047 7111 7043
+ 6928 2204
+ 732 7113
+ 6934 7050
+ 2045 7115
= 7116 1
+ 6928 7101
+ 2045 7050
+ 6934 7119
= 7120 6942
refl 7118
law 7122
subst 7121 7101 7046 7102 7123
+ 2045 6942
+ 6934 7074
= 7125 7126
+ 3205 8
+ 3205 1
+ 5 7129
= 7128 7130
all 7131
spec 34 732 932
spec 7132 6928 7133
spec 7127 2204 7134
subst 7117 7118 7047 7124 7135
= 6772 7074
= 6771 1
* 2045 649
* 3205 601
= 7140 1
+ 2046 2310
+ 6788 6786
= 7143 1
+ 6928 2310
+ 6934 6786
= 7146 6942
refl 7145
law 7148
subst 7147 2310 2204 7104 7149
+ 1 6786
= 7143 7151
refl 7142
law 7153
subst 7152 2046 6928 6974 7154
subst 7144 7145 7113 7150 7155
* 3205 25
+ 6788 3265
= 7157 7158
spec 6870 5 6871
spec 7159 111 7160
subst 7141 7142 7113 7156 7161
= 6771 3265
spec 2103 5 2104
refl 6778
law 7165
subst 7163 134 649 7164 7166
subst 7138 7139 7113 7162 7167
refl 6779
law 7169
subst 7137 6778 7113 7168 7170
subst 6784 7114 7047 7136 7171
subst 6784 7047 6785 7112 7172
subst 6784 6785 6781 7045 7173
mp 6782 6783 7174
intro 7175
mp 6776 6777 7176
intro 7177
mp 6770 932 7178
intro 7179
gen 7180
mp 6750 932 7181
intro 7182
dne 7183
mp 6761 932 7184
intro 7185
gen 7186
mp 6753 932 7187
intro 7188
dne 7189
mp 4072 932 7190
intro 7191
gen 7192
mp 288 932 7193
intro 7194
dne 7195
mp 4065 932 7196
intro 7197
gen 7198
mp 291 932 7199
intro 7200
dne 7201
intro 7202
intro 7203
gen 7204
gen 7205
gen 7206
gen 7207
mp 314 6747 7208
intro 7209
= 317 111
imp 7211 83
all 7212
imp 7213 83
+ 111 145
= 317 7215
imp 7216 83
all 7217
imp 7218 83
= 317 145
imp 7220 83
all 7221
imp 7222 83
= 284 2112
imp 7224 83
all 7225
imp 7226 83
= 284 126
imp 7228 83
all 7229
imp 7230 83
imp 7227 7231
imp 4491 7232
= 735 18
imp 7234 83
all 7235
imp 7236 83
= 735 17
imp 7238 83
all 7239
imp 7240 83
imp 7237 7241
imp 4532 7242
all 7243
spec 263 111 932
spec 7244 17 7245
spec 7233 147 7246
= 147 147
spec 7221 5 932
refl 147
law 7250
mp 7248 7249 7251
intro 7252
mp 7223 7247 7253
= 242 265
spec 7217 1 932
= 315 1
= 1 7215
refl 265
law 7259
subst 7258 265 266 932 7260
+ 0 315
= 1 7262
= 7262 1
+ 0 5121
spec 3 5121 932
= 7262 2
* 1 126
= 317 7268
spec 66 111 932
spec 7269 1 7270
refl 266
law 7272
subst 7267 242 5121 7271 7273
subst 7264 7265 5121 7266 7274
subst 7263 266 5121 7275 7273
subst 7257 5121 266 7276 7271
subst 7257 266 265 7261 7277
mp 7255 7256 7278
intro 7279
mp 7219 7254 7280
mp 7214 932 7281
intro 7282
gen 7283
mp 269 932 7284
intro 7285
dne 7286
mp 246 932 7287
intro 7288
gen 7289
mp 272 932 7290
intro 7291
dne 7292
intro 7293
gen 7294
gen 7295
mp 280 7210 7296
intro 7297
= 242 4289
imp 7299 83
all 7300
imp 7301 83
= 317 17
imp 7303 83
all 7304
imp 7305 83
= 317 18
imp 7307 83
all 7308
imp 7309 83
imp 7310 3304
imp 7306 7311
= 284 17
imp 7313 83
all 7314
imp 7315 83
= 284 18
imp 7317 83
all 7318
imp 7319 83
imp 7320 4491
imp 7316 7321
all 7322
spec 258 17 932
spec 7323 1 7324
spec 7312 5 7325
mp 254 7326 932
spec 1167 1 1168
subst 3304 8 13 7328 932
mp 7302 7327 7329
intro 7330
intro 7331
gen 7332
gen 7333
gen 7334
mp 264 7298 7335
intro 7336
= 317 622
imp 7338 83
all 7339
= 284 111
imp 7341 83
all 7342
imp 7343 83
+ 1833 1
= 7345 126
imp 7346 83
all 7347
imp 7348 83
spec 86 126 932
subst 4532 0 17 6080 7350
intro 7351
= 112 0
imp 7353 83
all 7354
imp 7355 83
spec 240 17 932
+ 0 126
= 2109 7358
imp 7359 83
all 7360
imp 7361 83
+ 0 5
= 2113 7363
imp 7364 83
all 7365
imp 7366 83
= 127 0
imp 7368 83
all 7369
imp 7370 83
imp 7367 7371
+ 4459 1
= 7373 18
imp 7374 83
all 7375
imp 7376 83
imp 7377 4844
all 7378
spec 165 17 932
spec 7379 0 7380
spec 7372 111 7381
= 7345 7358
imp 7383 83
all 7384
imp 7385 83
= 2109 1833
imp 7387 83
all 7388
imp 7389 83
= 4405 1858
imp 7391 83
all 7392
imp 7393 83
+ 1858 1
= 7395 5
imp 7396 83
all 7397
imp 7398 83
imp 7399 4417
imp 7394 7400
+ 0 111
spec 4432 622 4433
spec 7401 7402 7403
= 603 622
= 2080 1
imp 7406 4417
spec 109 603 932
spec 7407 622 7408
= 1 1833
refl 622
law 7411
subst 7410 622 603 2132 7412
mp 7405 7409 7413
mp 7390 7404 7414
= 127 7358
imp 7416 83
all 7417
imp 7418 83
= 7395 281
imp 7420 83
all 7421
imp 7422 83
imp 4447 7399
imp 7423 7424
+ 732 281
+ 7426 1
= 7427 17
imp 7428 83
all 7429
imp 7430 83
= 7427 5
imp 7432 83
all 7433
imp 7434 83
imp 107 7435
imp 7431 7436
all 7437
spec 124 622 932
spec 7438 111 7439
spec 7425 7402 7440
mp 7349 7441 932
= 111 7402
imp 3458 4447
spec 109 111 932
spec 7444 7402 7445
= 1 7358
spec 3 111 932
refl 7402
law 7449
subst 7447 7402 111 7448 7450
mp 7443 7446 7451
mp 7419 7442 7452
mp 7386 7415 7453
mp 7362 7382 7454
mp 7356 7357 7455
mp 391 7352 7456
intro 7457
= 3453 126
imp 7459 83
all 7460
imp 7461 83
= 7345 282
imp 7463 83
all 7464
imp 7465 83
= 7395 2057
imp 7467 83
all 7468
imp 7469 83
+ 2057 1
= 7471 5
imp 7472 83
all 7473
imp 7474 83
imp 7475 7399
imp 7470 7476
spec 7438 317 7439
spec 7477 111 7478
= 622 317
= 1833 1
imp 7481 7399
spec 109 622 932
spec 7482 317 7483
= 1 282
refl 317
law 7486
subst 7485 317 622 932 7487
mp 7480 7484 7488
mp 7466 7479 7489
= 4956 126
imp 7491 83
all 7492
imp 7493 83
= 3453 3447
imp 7495 83
all 7496
imp 7497 83
= 7471 3470
imp 7499 83
all 7500
imp 7501 83
+ 3470 1
= 7503 5
imp 7504 83
all 7505
imp 7506 83
imp 7507 7475
imp 7502 7508
+ 2310 1
= 7510 17
imp 7511 83
all 7512
imp 7513 83
= 7510 5
imp 7515 83
all 7516
imp 7517 83
imp 107 7518
imp 7514 7519
all 7520
spec 124 317 932
spec 7521 315 7522
spec 7509 111 7523
= 4467 732
imp 7525 83
all 7526
imp 7527 83
= 7471 733
imp 7529 83
all 7530
imp 7531 83
imp 107 7532
imp 7528 7533
= 7074 2045
imp 7535 83
all 7536
imp 7537 83
+ 6791 1
= 7539 2046
imp 7540 83
all 7541
imp 7542 83
imp 107 7543
imp 7538 7544
all 7545
= 7129 111
imp 7547 83
all 7548
imp 7549 83
+ 6788 1
= 7551 147
imp 7552 83
all 7553
imp 7554 83
imp 107 7555
imp 7550 7556
all 7557
all 7558
spec 156 126 932
spec 7559 126 7560
spec 7546 1 7561
spec 7534 5 7562
spec 91 126 932
mp 4457 7563 7564
mp 203 7565 5958
mp 7498 7524 7566
= 315 111
= 3447 1
imp 7569 7507
spec 109 315 932
spec 7570 111 7571
mp 7568 7572 932
mp 7494 7567 7573
mp 7462 7490 7574
mp 7349 7458 7575
mp 7344 932 7576
intro 7577
= 735 126
imp 7579 83
all 7580
imp 7581 83
spec 7580 1 932
= 4260 1833
= 2130 2102
= 733 126
imp 7585 7586
+ 1 6791
= 7588 13
= 6791 5
imp 7589 7590
all 7591
spec 46 284 932
spec 7592 111 7593
spec 7587 126 7594
= 734 1
+ 3447 284
+ 3470 733
= 7598 1
* 281 25
* 732 134
= 7601 1
= 7601 735
refl 7600
law 7604
subst 7603 25 5 932 7605
subst 7602 282 1833 932 7606
= 1 7601
* 732 112
+ 3470 735
= 7609 7610
* 2045 8
+ 2046 2048
= 7612 7613
all 7614
spec 74 281 932
spec 7615 17 7616
spec 7611 1 7617
subst 7608 7600 7597 7618 7605
subst 7599 7600 1833 7607 7619
= 734 2130
= 1 3470
refl 3447
law 7623
subst 7622 3447 126 932 7624
refl 4260
law 7626
subst 7621 126 3447 7625 7627
subst 7596 7597 1833 7620 7628
mp 7584 7595 7629
mp 7341 7583 7630
intro 7631
mp 7582 932 7632
intro 7633
gen 7634
mp 106 932 7635
intro 7636
dne 7637
mp 7344 932 7638
intro 7639
mp 199 7578 7640
intro 7641
dne 7642
mp 7344 932 7643
intro 7644
gen 7645
mp 7340 932 7646
intro 7647
dne 7648
mp 7306 932 7649
intro 7650
gen 7651
mp 245 932 7652
intro 7653
dne 7654
intro 7655
intro 7656
gen 7657
gen 7658
gen 7659
mp 259 7337 7660
intro 7661
spec 212 0 6103
mp 239 7663 932
mp 96 7664 4859
intro 7665
gen 7666
mp 241 7662 7667
intro 7668
spec 2407 1 932
subst 416 5 215 932 4090
= 1276 1
= 1279 1
+ 1 55
= 1282 8
spec 56 1 932
refl 7674
law 7677
subst 7675 55 1 7676 7678
+ 1 1111
= 1279 7680
refl 1151
law 7682
subst 7681 55 1 7676 7683
subst 7673 7674 215 7679 7684
spec 1152 1 1158
subst 7672 1151 215 7685 7686
= 847 64
subst 7688 224 1064 1210 1475
subst 1394 1150 215 7687 7689
subst 1394 215 5 7671 7690
mp 226 7670 7691
intro 7692
mp 2409 932 7693
intro 7694
gen 7695
mp 222 932 7696
intro 7697
dne 7698
intro 7699
mp 230 932 7700
spec 858 1 932
subst 1473 225 5 932 1475
subst 553 225 215 7690 7703
mp 220 7702 7704
intro 7705
mp 860 932 7706
intro 7707
gen 7708
mp 228 932 7709
intro 7710
dne 7711
intro 7712
mp 231 7701 7713
intro 7714
gen 7715
mp 235 7669 7716
intro 7717
= 0 3395
spec 217 0 932
= 1 3395
refl 3395
law 7722
subst 7721 3395 0 3397 7723
mp 7719 7720 7724
intro 7725
mp 219 7718 7726
intro 7727
spec 4234 1 4235
spec 4291 5 7729
imp 554 1357
imp 120 7731
spec 209 5 932
spec 7732 1 7733
mp 107 7734 932
mp 186 7735 932
mp 185 7730 7736
mp 203 7737 932
mp 4316 4317 7738
intro 7739
dne 7740
intro 7741
intro 7742
gen 7743
gen 7744
mp 214 7728 7745
intro 7746
mp 191 6648 932
= 511 111
imp 7749 83
all 7750
imp 7751 83
spec 7750 1 932
+ 510 5
= 7754 1
= 1 132
refl 134
law 7757
subst 7756 134 17 932 7758
subst 392 17 134 7759 6079
= 7754 127
+ 51 2162
+ 111 192
+ 126 6
= 1 7764
= 7764 1
+ 111 342
+ 126 1065
= 7768 1
+ 51 112
+ 51 2112
= 7771 342
spec 2103 1 2104
refl 7770
law 7774
subst 7772 112 2162 7773 7775
+ 126 342
+ 51 127
= 7777 7778
+ 281 8
+ 5 2193
= 7780 7781
all 7782
spec 34 111 932
spec 7783 51 7784
spec 7779 1 7785
subst 7769 7770 7762 7776 7786
= 7764 127
refl 7763
law 7789
subst 7788 192 342 6223 7790
subst 7766 7767 7762 7787 7791
subst 7765 7763 7762 7792 7790
+ 51 111
+ 7794 1
+ 51 126
+ 7796 5
= 7797 1
+ 7796 1
= 7799 7778
spec 1096 111 1097
spec 7800 1 7801
subst 7798 7770 7762 7776 7802
= 7754 13
= 510 1
spec 2103 51 2104
= 1 6164
= 6164 1
s 4120
s 4698
= 7810 192
refl 7809
law 7812
subst 7811 4120 111 4122 7813
addS 111 0
law 7815
subst 7808 7809 354 7814 7816
refl 6152
law 7818
subst 7807 6152 354 7817 7819
subst 7805 6152 7794 7806 7820
refl 532
law 7822
subst 7804 354 7794 7821 7823
subst 7755 7795 7762 7803 7824
subst 7755 7762 7763 7793 7825
subst 7761 192 5 6326 7826
subst 7755 134 17 7760 7827
mp 2803 7753 7828
intro 7829
mp 7752 932 7830
intro 7831
gen 7832
mp 195 7748 7833
intro 7834
dne 7835
mp 2806 932 7836
intro 7837
= 111 112
subst 7839 0 1 1698 4577
subst 1580 25 5 932 7840
mp 37 932 7841
intro 7842
dne 7843
mp 2806 932 7844
intro 7845
mp 191 7838 7846
intro 7847
dne 7848
mp 2806 932 7849
intro 7850
gen 7851
mp 106 932 7852
intro 7853
dne 7854
intro 7855
intro 7856
gen 7857
gen 7858
mp 210 7747 7859
intro 7860
imp 185 83
= 8 167
imp 7863 83
all 7864
imp 7865 83
imp 7862 7866
all 7867
imp 205 7868
all 7869
imp 96 83
imp 7871 239
all 7872
ind 205
mp 96 932 4859
intro 7875
dne 7876
intro 7877
gen 7878
mp 7873 7874 7879
= 25 354
imp 7881 83
all 7882
imp 7883 83
= 8 510
imp 7885 83
all 7886
imp 7887 83
spec 174 1 932
spec 173 17 7889
imp 4225 83
imp 7891 5408
spec 7892 1 932
imp 4225 5367
spec 174 17 932
spec 7894 1 7895
mp 120 7896 932
subst 2942 192 5 6326 7897
mp 2806 932 7898
intro 7899
mp 4352 7893 7900
mp 4194 7890 7901
subst 7888 192 5 6326 7902
mp 7884 932 7903
intro 7904
gen 7905
mp 195 7748 7906
intro 7907
dne 7908
mp 7866 932 7909
intro 7910
= 8 354
imp 7912 83
all 7913
imp 7914 83
spec 96 6 932
subst 7915 0 1 1698 7916
mp 7866 932 7917
intro 7918
mp 191 7911 7919
intro 7920
dne 7921
intro 7922
gen 7923
intro 7924
gen 7925
mp 7870 7880 7926
mp 206 7861 7927
intro 7928
= 192 0
imp 7930 83
= 6 192
imp 7932 83
all 7933
imp 7934 83
imp 7931 7935
imp 197 7936
all 7937
imp 3333 83
= 0 192
imp 7940 83
all 7941
imp 7942 83
imp 7939 7943
ind 197
mp 3333 932 3384
intro 7946
dne 7947
intro 7948
mp 7944 7945 7949
= 192 192
spec 7933 1 932
refl 192
law 7953
mp 7951 7952 7954
intro 7955
intro 7956
intro 7957
gen 7958
mp 7938 7950 7959
mp 198 7929 7960
intro 7961
mp 185 7730 932
spec 109 1 932
spec 108 5 7964
mp 447 7965 4091
mp 203 7963 7966
mp 4316 4317 7967
intro 7968
intro 7969
gen 7970
gen 7971
mp 189 7962 7972
intro 7973
nz 1
law 7975
+ 5 192
= 7977 1173
+ 1 6
= 7979 1703
= 6 0
imp 7980 7981
+ 1 167
= 7983 13
= 167 5
imp 7984 7985
all 7986
spec 46 192 932
spec 7987 0 7988
spec 7982 5 7989
+ 17 6
= 7991 1
+ 167 5
= 7993 1
subst 7994 5 1173 4669 932
+ 51 13
= 1 7993
+ 1067 5
= 7998 1
+ 51 18
= 8000 342
refl 1094
law 8002
subst 8001 8 13 7328 8003
spec 1092 1 1098
subst 7999 1094 7996 8004 8005
= 7993 13
refl 7
law 8008
subst 8007 6 1065 1189 8009
subst 7994 1093 7996 8006 8010
subst 7997 7 7996 8011 8009
+ 5 342
+ 17 1065
= 8014 1
spec 1080 1 1086
subst 8015 1094 7996 8004 8016
= 7991 25
refl 7977
law 8019
subst 8018 192 342 6223 8020
subst 7992 8013 7996 8017 8021
subst 7992 7996 7 8012 8022
subst 7992 7 1173 7995 8023
mp 7978 7990 8024
mp 7930 7976 8025
mp 83 932 8026
intro 8027
gen 8028
mp 178 932 8029
intro 8030
dne 8031
intro 8032
gen 8033
mp 181 7974 8034
intro 8035
spec 5397 1 932
+ 354 5
= 8038 192
subst 416 5 25 4551 4090
= 8038 1
+ 51 42
s 25
s 134
= 1 8044
= 8044 1
+ 42 51
+ 649 51
= 8048 1
+ 1 1067
= 8013 1094
spec 34 1 932
spec 33 51 8052
spec 8051 17 8053
+ 1 1170
+ 5 6152
= 8056 8
spec 4240 51 4241
refl 8055
law 8059
subst 8057 1170 1067 8058 8060
= 4318 1082
spec 23 1 932
spec 22 17 8063
spec 8062 51 8064
subst 8049 8055 8050 8061 8065
subst 8049 8050 8042 8054 8066
s 42
= 1 8048
+ 42 0
s 8070
+ 649 0
s 8072
= 8073 192
add0 42
law 8075
refl 8071
law 8077
subst 8074 8070 42 8076 8078
addS 42 0
law 8080
subst 8049 8071 8068 8079 8081
refl 8047
law 8083
subst 8069 8047 8068 8082 8084
= 8044 192
refl 8043
law 8087
subst 8086 25 42 4242 8088
subst 8046 8068 8047 8085 8089
subst 8046 8047 8042 8067 8090
subst 8045 8043 8042 8091 8088
+ 7794 5
= 8093 1
+ 51 134
= 8095 342
refl 1079
law 8097
subst 8096 25 42 4242 8098
= 7795 7770
spec 1096 17 1097
spec 8100 1 8101
subst 8094 1079 8042 8099 8102
= 8038 13
= 354 1
= 1 6152
= 6152 1
= 7809 192
refl 1176
law 8109
subst 8108 1175 17 4111 8110
addS 17 0
law 8112
subst 8107 1176 167 8111 8113
refl 1170
law 8115
subst 8106 1170 167 8114 8116
subst 8105 1170 1067 8058 8117
refl 168
law 8119
subst 8104 167 1067 8118 8120
subst 8041 1091 8042 8103 8121
subst 8041 8042 8043 8092 8122
subst 8039 25 5 8040 8123
mp 169 8037 8124
intro 8125
mp 5399 932 8126
intro 8127
gen 8128
mp 106 932 8129
intro 8130
dne 8131
intro 8132
gen 8133
gen 8134
mp 175 8036 8135
intro 8136
spec 129 1 932
+ 112 5
= 8139 18
= 2113 112
= 2112 111
imp 8141 8142
= 4458 8
= 1792 5
imp 8144 8145
all 8146
spec 40 112 932
spec 8147 17 8148
spec 8143 5 8149
+ 2112 17
= 8151 1
+ 1 649
+ 132 5
= 1 8154
= 8154 1
+ 601 5
= 8157 1
+ 5 2162
spec 1084 1 1085
spec 32 111 8160
+ 17 2112
= 8162 25
refl 1082
law 8164
subst 8163 112 2162 7773 8165
+ 17 127
= 4327 8167
spec 1238 111 1239
spec 8168 1 8169
subst 8158 1082 8159 8166 8170
subst 8158 8159 8153 8161 8171
= 8154 13
refl 158
law 8174
subst 8173 134 649 7164 8175
subst 8156 4318 8153 8172 8176
subst 8155 158 8153 8177 8175
+ 2162 5
+ 4199 17
= 8180 1
+ 1 134
+ 5 132
= 8183 8
refl 8182
law 8185
subst 8184 134 649 7164 8186
+ 4199 1
= 8188 2091
spec 22 111 8063
spec 8189 5 8190
subst 8181 8182 8153 8187 8191
= 8151 42
refl 8139
law 8194
subst 8193 112 2162 7773 8195
subst 8152 8179 8153 8192 8196
subst 8152 8153 158 8178 8197
subst 8152 158 18 932 8198
mp 8140 8150 8199
mp 113 8138 8200
intro 8201
mp 131 932 8202
intro 8203
gen 8204
mp 161 932 8205
intro 8206
dne 8207
intro 8208
gen 8209
gen 8210
gen 8211
mp 166 8137 8212
intro 8213
* 281 111
+ 8215 1
= 8216 145
imp 8217 83
all 8218
imp 8219 83
* 732 126
+ 8221 1
= 8222 8215
imp 8223 83
all 8224
imp 8225 83
* 5 111
+ 8227 317
+ 8215 8228
= 8229 145
spec 8224 8228 932
* 17 126
+ 8232 64
+ 8221 8233
= 8234 5121
= 1 4472
refl 4459
law 8237
subst 8236 4459 126 932 8238
subst 1665 126 4459 8239 5527
* 4472 5
+ 8232 8241
+ 8221 8242
* 4472 1
= 8243 8244
= 1 2112
refl 112
law 8247
subst 8246 112 17 932 8248
subst 392 17 112 8249 6079
= 8243 1
* 111 281
+ 8227 8252
+ 2074 8253
+ 64 8254
* 4459 112
* 4472 2112
= 1 8257
= 8257 1
* 4206 2162
+ 17 732
* 8261 4199
= 8262 1
+ 64 8227
+ 2074 8252
+ 8264 8265
* 5 17
+ 8267 8232
* 126 732
+ 2081 8269
+ 8268 8270
= 8271 1
+ 8227 8265
+ 64 8273
+ 8232 8270
+ 8267 8275
+ 8267 1
= 8276 8277
+ 8232 2086
+ 8232 1
+ 2081 8280
= 8279 8281
+ 8252 8
+ 8252 1
+ 5 8284
= 8283 8285
all 8286
spec 34 8227 932
spec 8287 2074 8288
spec 8282 8252 8289
refl 8274
law 8291
subst 8278 8273 8254 8290 8292
+ 8268 1
+ 8267 8280
= 8294 8295
* 17 111
+ 8297 5
+ 8298 1
+ 8297 8
= 8299 8300
all 8301
spec 23 64 932
spec 8302 8227 8303
spec 8296 8265 8304
subst 8272 8274 8255 8293 8305
* 5 2162
* 281 2162
+ 8307 8308
* 17 4199
* 732 4199
+ 8310 8311
= 8312 1
+ 8264 8308
+ 8268 8311
= 8315 8294
= 8311 1
+ 284 8215
+ 733 8221
= 8319 1
+ 2074 8215
+ 2081 8221
= 8322 2086
spec 2124 111 2125
refl 8321
law 8325
subst 8323 8215 8252 8324 8326
+ 1 8221
= 8319 8328
refl 8318
law 8330
subst 8329 284 2074 2126 8331
subst 8320 8321 8265 8327 8332
* 732 8
+ 733 735
= 8334 8335
spec 7615 1 7616
spec 8336 111 8337
subst 8317 8318 8265 8333 8338
refl 8314
law 8340
subst 8316 8308 8265 8339 8341
+ 1 8311
= 8312 8343
= 8310 1
+ 59 8227
+ 69 8232
+ 1 8232
= 8347 8348
= 70 1295
spec 66 5 932
spec 8350 1 8351
refl 8346
law 8353
subst 8349 59 64 8352 8354
* 111 8
+ 147 242
= 8356 8357
all 8358
spec 74 5 932
spec 8359 1 8360
spec 72 111 8361
subst 8345 8346 8264 8355 8362
refl 8309
law 8364
subst 8344 8307 8264 8363 8365
subst 8313 8314 8266 8342 8366
* 8261 1
+ 70 735
= 8368 8369
* 134 1
+ 242 59
= 8371 8372
all 8373
spec 80 5 932
spec 8374 281 8375
spec 8370 2162 8376
subst 8263 8309 8266 8367 8377
subst 8263 8266 8255 8306 8378
* 4206 112
* 8261 2112
= 8381 8368
refl 8380
law 8383
subst 8382 112 2162 7773 8384
* 1 2112
= 8257 8386
spec 6945 5 6946
refl 8256
law 8389
subst 8387 4459 4206 8388 8390
subst 8259 8380 8260 8385 8391
subst 8259 8260 8255 8379 8392
subst 8258 8256 8255 8393 8390
+ 2074 8227
+ 64 8395
+ 8252 8396
+ 2081 8232
+ 8267 8398
+ 8269 8399
= 8400 1
+ 8252 8395
+ 64 8402
+ 8269 8398
+ 8267 8404
= 8405 8277
= 8404 1
+ 8252 8227
+ 2074 8408
+ 8269 8232
+ 2081 8410
= 8411 2086
+ 8269 1
+ 1 8269
= 8413 8414
spec 15 8252 932
spec 8415 8227 8416
refl 8409
law 8418
subst 8412 8408 8253 8417 8419
+ 8269 2086
+ 2081 8413
= 8421 8422
* 281 2045
+ 8424 8
+ 8424 1
+ 5 8426
= 8425 8427
all 8428
spec 34 8252 932
spec 8429 2074 8430
spec 8423 8227 8431
subst 8407 8409 8254 8420 8432
refl 8403
law 8434
subst 8406 8402 8254 8433 8435
+ 8269 8277
+ 8267 8413
= 8437 8438
spec 8429 64 8430
spec 8439 8395 8440
subst 8401 8403 8255 8436 8441
* 4459 1
+ 8227 8443
+ 8252 8444
+ 8269 8242
= 8446 8413
= 8242 1
+ 64 2074
+ 8227 8449
+ 8267 2081
+ 8232 8451
= 8452 1
+ 8227 2074
+ 64 8454
+ 8232 2081
+ 8267 8456
= 8457 8277
= 8280 8348
spec 15 8227 932
spec 8459 2074 8460
refl 8455
law 8462
subst 8458 8454 8395 8461 8463
+ 8232 8277
= 8465 8295
spec 8287 64 8288
spec 8466 2074 8467
subst 8453 8455 8396 8464 8468
= 8242 8280
= 8241 1
* 4206 1
* 8261 5
= 8473 1
+ 59 284
+ 69 733
= 8476 1
+ 64 284
+ 8267 733
= 8479 8277
refl 8478
law 8481
subst 8480 284 2074 2126 8482
= 8476 2130
refl 8475
law 8485
subst 8484 59 64 8352 8486
subst 8477 8478 8449 8483 8487
spec 8370 1 8376
subst 8474 8475 8449 8488 8489
= 8241 64
refl 8443
law 8492
subst 8491 4459 4206 8388 8493
subst 8471 8472 8449 8490 8494
refl 8444
law 8496
subst 8470 8443 8449 8495 8497
subst 8448 8450 8396 8469 8498
refl 8445
law 8500
subst 8447 8444 8396 8499 8501
+ 1 8242
= 8243 8503
+ 8215 8444
refl 8505
law 8506
subst 8504 8215 8252 8324 8507
subst 8251 8445 8397 8502 8508
subst 8251 8397 8255 8442 8509
subst 8251 8255 8256 8394 8510
subst 8245 112 17 8250 8511
subst 8235 4459 126 8240 8512
mp 8230 8231 8513
intro 8514
mp 8226 932 8515
intro 8516
gen 8517
mp 115 932 8518
intro 8519
dne 8520
mp 8220 932 8521
intro 8522
gen 8523
mp 130 932 8524
intro 8525
dne 8526
intro 8527
intro 8528
gen 8529
gen 8530
gen 8531
gen 8532
mp 157 8214 8533
intro 8534
+ 2034 1
= 8536 132
imp 8537 83
all 8538
imp 8539 83
+ 2044 1
= 8541 2034
imp 8542 83
all 8543
imp 8544 83
+ 2034 8
= 8546 132
spec 8543 8 932
+ 2044 18
= 8549 2162
= 8549 4473
= 8549 1
+ 5 2227
+ 1 8553
+ 4459 112
+ 4472 2112
= 1 8556
= 8556 1
+ 4206 2162
+ 8261 4199
= 8560 1
+ 1 2227
+ 5 8562
spec 32 2227 8160
+ 281 2162
+ 5 8565
+ 732 4199
+ 17 8567
= 8568 25
= 8567 1
+ 1 2034
+ 5 2044
= 8572 8
spec 6945 111 6946
refl 8571
law 8575
subst 8573 2034 2227 8574 8576
+ 2045 8
+ 5 7074
= 8578 8579
all 8580
spec 34 281 932
spec 8581 1 8582
spec 6833 111 8583
subst 8570 8571 8562 8577 8584
refl 8566
law 8586
subst 8569 8565 8562 8585 8587
+ 8261 1
+ 17 4467
= 8589 8590
spec 1238 281 1239
spec 8591 2162 8592
subst 8561 8566 8563 8588 8593
subst 8561 8563 8554 8564 8594
+ 4206 112
+ 8261 2112
= 8597 8589
refl 8596
law 8599
subst 8598 112 2162 7773 8600
+ 1 2112
= 8556 8602
refl 8555
law 8604
subst 8603 4459 4206 8388 8605
subst 8558 8596 8559 8601 8606
subst 8558 8559 8554 8595 8607
subst 8557 8555 8554 8608 8605
+ 2227 13
+ 4740 4289
= 8611 1
+ 1 4206
+ 111 8613
+ 5 8261
+ 126 8615
= 8616 1
+ 111 4206
+ 1 8618
+ 126 8261
+ 5 8620
= 8621 8
+ 126 25
= 8623 8167
spec 7783 5 7784
spec 8624 281 8625
refl 8619
law 8627
subst 8622 8618 8553 8626 8628
spec 7783 1 7784
spec 2092 4206 8630
subst 8617 8619 8554 8629 8631
+ 281 13
+ 111 8633
+ 732 4289
+ 126 8635
= 8636 127
= 8635 1
+ 1 4459
+ 5 4472
= 8640 8
refl 8639
law 8642
subst 8641 4459 4206 8388 8643
spec 6833 5 8583
subst 8638 8639 8613 8644 8645
refl 8634
law 8647
subst 8637 8633 8613 8646 8648
+ 4740 1
+ 126 4467
= 8650 8651
= 7373 7780
all 8653
spec 23 111 932
spec 8654 281 8655
spec 8652 13 8656
subst 8612 8634 8614 8649 8657
subst 8612 8614 8554 8632 8658
+ 2227 8
+ 4740 18
= 8661 8650
refl 8660
law 8663
subst 8662 8 13 7328 8664
+ 1 18
= 8549 8666
refl 8546
law 8668
subst 8667 2034 2227 8574 8669
subst 8552 8660 8610 8665 8670
subst 8552 8610 8554 8659 8671
subst 8552 8554 8555 8609 8672
subst 8551 112 17 8250 8673
subst 8550 4459 126 8240 8674
mp 8547 8548 8675
intro 8676
mp 8545 932 8677
intro 8678
gen 8679
mp 115 932 8680
intro 8681
dne 8682
mp 8540 932 8683
intro 8684
gen 8685
mp 130 932 8686
intro 8687
dne 8688
intro 8689
intro 8690
gen 8691
gen 8692
gen 8693
gen 8694
mp 144 8535 8695
intro 8696
= 2090 17
spec 4953 8 932
+ 281 18
= 8700 1
= 8700 13
= 1 1792
refl 2112
law 8704
subst 8703 2112 111 932 8705
refl 111
law 8707
subst 1637 111 2112 8706 8708
+ 1 4199
+ 1792 5
= 1 8711
= 8711 1
+ 4339 5
= 8714 1
+ 5 2102
spec 32 126 8160
+ 17 4459
= 8718 25
spec 2195 1 2196
refl 2091
law 8721
subst 8719 127 2102 8720 8722
+ 17 2193
= 4340 8724
spec 1238 126 1239
spec 8725 1 8726
subst 8715 2091 8716 8723 8727
subst 8715 8716 8710 8717 8728
= 8711 13
spec 2195 5 2196
refl 2113
law 8732
subst 8730 2112 4199 8731 8733
subst 8713 8188 8710 8729 8734
subst 8712 2113 8710 8735 8733
+ 126 13
+ 281 4289
= 8738 1
+ 5 1792
= 8740 8
refl 8602
law 8742
subst 8741 2112 4199 8731 8743
spec 6834 1 6835
spec 7782 5 8745
subst 8739 8602 8710 8744 8746
= 8700 2193
refl 2090
law 8749
subst 8748 8 13 7328 8750
subst 8701 8737 8710 8747 8751
subst 8701 8710 2113 8736 8752
subst 8702 2112 111 8709 8753
subst 8701 112 17 8250 8754
mp 8698 8699 8755
intro 8756
mp 4955 932 8757
intro 8758
gen 8759
mp 115 932 8760
intro 8761
dne 8762
mp 4382 932 8763
intro 8764
gen 8765
mp 115 932 8766
intro 8767
dne 8768
intro 8769
intro 8770
gen 8771
gen 8772
gen 8773
mp 125 8697 8774
intro 8775
= 1173 1
spec 105 0 932
= 1175 1
subst 8779 5 1 932 1179
mp 8777 8778 8780
intro 8781
intro 8782
gen 8783
gen 8784
mp 110 8776 8785
intro 8786
= 1273 192
spec 99 51 932
= 1 6
subst 8790 192 342 6223 7954
subst 6211 342 192 8791 6207
mp 8788 8789 8792
intro 8793
gen 8794
mp 102 8787 8795
intro 8796
spec 94 1 932
mp 3 8798 5199
intro 8799
gen 8800
mp 97 8797 8801
intro 8802
= 1703 1
spec 89 0 932
mp 8804 8805 6215
intro 8806
gen 8807
mp 92 8803 8808
intro 8809
* 1 0
= 8811 0
spec 84 0 932
mul0 1
law 8814
mp 8812 8813 8815
intro 8816
gen 8817
mp 87 8810 8818
intro 8819
* 622 5
= 8821 1
* 1 18
* 5 622
= 8824 1
+ 1295 64
+ 8227 8267
= 8827 1
+ 70 64
+ 147 8267
= 8830 4822
spec 66 1 932
spec 65 5 8832
refl 8829
law 8834
subst 8831 64 59 8833 8835
+ 1 8267
= 8827 8837
spec 65 17 8832
refl 8826
law 8840
subst 8838 1295 70 8839 8841
subst 8828 8829 77 8836 8842
* 5 112
+ 8227 59
= 8844 8845
spec 74 1 932
spec 73 17 8847
spec 8846 5 8848
subst 8825 8826 77 8843 8849
* 622 1
* 1 622
= 8851 8852
spec 66 18 932
spec 8853 1 8854
subst 8822 8823 77 8850 8855
gen 8856
gen 8857
gen 8858
mp 81 8820 8859
intro 8860
* 17 7977
* 17 192
+ 69 8863
= 8862 8864
imp 72 8865
all 8866
* 5 1703
+ 59 3388
= 8868 8869
ind 72
* 17 1173
= 8872 1
= 69 1
+ 59 0
+ 69 0
= 8876 377
= 1 3392
refl 3388
law 8879
subst 8878 3388 0 3400 8880
refl 8875
law 8882
subst 8877 0 3388 8881 8883
= 1 8876
add0 59
law 8886
subst 8885 8875 59 8887 8883
subst 8874 8875 8869 8884 8888
= 8872 70
refl 8868
law 8891
subst 8890 1703 1 6215 8892
subst 8873 59 8869 8889 8893
mp 8870 8871 8894
* 111 7991
= 8896 1
* 17 9
s 18
* 111 8899
= 8900 1
+ 68 17
* 111 18
+ 8903 111
= 8904 1
+ 71 17
+ 479 147
+ 8907 111
= 8908 1
+ 70 17
+ 69 8910
+ 147 111
+ 479 8912
= 8913 480
* 111 6
= 1 8915
mulS 17 1
law 8917
refl 8863
law 8919
subst 8916 8863 8910 8918 8920
refl 8911
law 8922
subst 8914 8910 8863 8921 8923
+ 8907 1
+ 479 4822
= 8925 8926
+ 5245 1
+ 537 8
= 8928 8929
all 8930
spec 23 69 932
spec 8931 70 8932
spec 8927 17 8933
subst 8909 8911 8864 8924 8934
= 8904 2162
refl 8902
law 8937
subst 8936 68 71 932 8938
subst 8905 8906 8864 8935 8939
mulS 17 8
law 8941
subst 8901 8902 8864 8940 8942
= 8896 242
addS 5 1
law 8945
refl 8862
law 8947
subst 8944 7977 9 8946 8948
subst 8897 8898 8864 8943 8949
intro 8950
gen 8951
mp 8867 8895 8952
gen 8953
gen 8954
mp 75 8861 8955
intro 8956
* 5 192
* 192 5
= 8958 8959
imp 65 8960
all 8961
= 8811 48
ind 65
= 3388 1
= 1 679
refl 48
law 8967
subst 8966 48 0 4113 8968
subst 8965 0 48 8969 8815
mp 8963 8964 8970
* 17 6
= 8972 1
+ 59 5
+ 69 17
= 8975 1
+ 64 5
* 6 17
= 1 8978
spec 62 1 932
spec 61 5 8980
refl 8959
law 8982
subst 8979 8959 8977 8981 8983
= 8975 42
refl 8974
law 8986
subst 8985 59 64 932 8987
subst 8976 8977 8959 8984 8988
mulS 5 1
law 8990
subst 8973 8974 8959 8989 8991
intro 8992
gen 8993
mp 8962 8971 8994
gen 8995
mp 67 8957 8996
intro 8997
* 6 192
+ 8958 192
= 8999 9000
imp 61 9001
all 9002
+ 8811 0
= 6464 9004
ind 61
= 6468 1
= 1 3389
add0 8811
law 9009
refl 9004
law 9011
subst 9008 9004 8811 9010 9012
= 1 3388
refl 8811
law 9015
subst 9014 8811 0 8815 9016
subst 2717 8811 9004 9013 9017
subst 9007 0 9004 9018 6472
mp 9005 9006 9019
* 167 6
= 9021 1
+ 5416 167
= 9023 1
+ 60 6
+ 69 5
+ 9026 167
= 9027 1
+ 60 5
s 9029
+ 9026 17
s 9031
= 9032 1
+ 8974 1
s 9034
+ 8975 5
s 9036
= 9037 1
+ 8974 192
+ 8975 6
= 9040 7979
= 1 8972
refl 8958
law 9043
subst 9042 8958 8974 8991 9044
refl 9039
law 9046
subst 9041 8974 8958 9045 9047
= 1 9040
addS 8974 1
law 9050
subst 9049 9039 9035 9051 9047
subst 9038 9039 9000 9048 9052
= 9032 192
+ 9026 1
+ 377 5
= 9055 9056
+ 5197 1
+ 480 5
= 9058 9059
all 9060
spec 29 59 932
spec 9061 1 9062
spec 9057 5 9063
refl 9030
law 9065
subst 9054 9029 9034 9064 9066
subst 9033 9035 9000 9053 9067
addS 60 5
law 9069
subst 9028 9030 9000 9068 9070
= 9023 7983
subst 9072 58 60 932 6599
subst 9024 9025 9000 9071 9073
mulS 6 1
law 9075
subst 9022 6597 9000 9074 9076
intro 9077
gen 9078
mp 9003 9020 9079
gen 9080
mp 63 8998 9081
intro 9082
* 51 192
= 9084 192
imp 56 9085
all 9086
* 51 0
= 9088 0
ind 56
mul0 51
law 9091
mp 9089 9090 9092
* 51 6
= 9094 1
+ 55 51
+ 1111 51
= 9097 1
+ 55 0
s 9099
+ 1111 0
s 9101
= 9102 1
s 55
s 1111
= 9105 192
refl 9104
law 9107
subst 9106 55 1 932 9108
= 9102 192
add0 55
law 9111
refl 9100
law 9113
subst 9110 9099 55 9112 9114
subst 9103 9104 192 9109 9115
addS 55 0
law 9117
subst 9098 9100 192 9116 9118
mulS 51 1
law 9120
subst 9095 9096 192 9119 9121
intro 9122
gen 9123
mp 9087 9093 9124
mp 57 9083 9125
intro 9126
= 4921 1
+ 8811 1
+ 3388 5
= 9130 1
= 9130 13
refl 9129
law 9133
subst 9132 8811 0 8815 9134
subst 9131 2 1 5199 9135
mulS 1 0
law 9137
subst 9128 9129 1 9136 9138
gen 9139
mp 54 9127 9140
intro 9141
* 0 192
= 9143 0
imp 49 9144
all 9145
* 0 0
= 9147 0
ind 49
mul0 0
law 9150
mp 9148 9149 9151
* 0 6
= 9153 1
+ 48 0
+ 679 0
= 9156 1
add0 48
law 9158
subst 9157 48 0 932 9159
mulS 0 1
law 9161
subst 9154 9155 0 9160 9162
intro 9163
gen 9164
mp 9146 9152 9165
mp 50 9142 9166
intro 9167
= 112 25
imp 9169 3428
= 127 8
imp 9171 3507
all 9172
spec 40 17 932
spec 9173 5 9174
spec 9170 1 9175
= 649 1
spec 14 5 6206
subst 9177 13 8 9178 932
subst 4558 42 8 9179 4242
mp 36 9176 9180
intro 9181
gen 9182
gen 9183
gen 9184
mp 47 9168 9185
intro 9186
+ 17 192
= 9188 7977
imp 9189 37
imp 38 9190
all 9191
= 1173 1703
imp 9193 103
ind 38
subst 8779 1703 1 6215 932
subst 553 1173 1 9196 4669
intro 9197
mp 9194 9195 9198
= 8043 9
inj 25 8
law 9201
+ 111 6
= 9203 1
subst 9204 7977 9 8946 932
= 1 9203
addS 17 1
law 9207
refl 9188
law 9209
subst 9206 9188 8043 9208 9210
subst 8046 9188 9 9205 9211
mp 9200 9202 9212
mp 36 932 9213
intro 9214
intro 9215
gen 9216
mp 9192 9199 9217
gen 9218
gen 9219
mp 41 9187 9220
intro 9221
+ 111 18
= 9223 1
+ 622 5
= 9225 1
+ 4289 1
+ 17 112
= 639 9228
spec 1238 17 1239
spec 9229 1 9230
= 9225 13
refl 19
law 9233
subst 9232 18 4289 4299 9234
subst 9226 9227 31 9231 9235
= 1 9225
+ 622 1
+ 111 25
= 9238 9239
spec 2115 5 2116
spec 9240 1 9241
subst 9237 19 20 9242 9234
subst 9224 19 31 9236 9243
gen 9244
gen 9245
gen 9246
mp 35 9222 9247
intro 9248
+ 17 13
+ 134 17
= 1 9251
spec 2115 1 2116
spec 1237 5 9253
refl 26
law 9255
subst 9252 26 9250 9254 9256
= 9223 112
refl 20
law 9259
subst 9258 8 13 7328 9260
subst 9224 9250 26 9257 9261
subst 9226 20 26 9262 9242
gen 9263
gen 9264
gen 9265
mp 30 9249 9266
intro 9267
+ 18 192
+ 17 7977
= 9269 9270
imp 21 9271
all 9272
+ 8 0
+ 5 1703
= 9274 9275
ind 21
+ 18 0
= 9278 1
= 18 25
= 1 1173
refl 1703
law 9282
subst 9281 1703 1 6215 9283
subst 9280 1 1703 9284 4671
add0 8
law 9286
subst 9279 8 9275 9285 9287
mp 9276 9277 9288
+ 622 6
= 9290 1
s 19
s 9225
= 9293 1
s 20
s 9223
= 9296 1
+ 17 9
+ 111 8899
= 9299 112
= 1 7991
subst 9301 7977 9 8946 8020
refl 9298
law 9303
subst 9300 9 7977 9302 9304
= 1 9299
addS 17 8
law 9307
subst 9306 9298 9295 9308 9304
subst 9297 9298 9270 9305 9309
= 9293 192
refl 9292
law 9312
subst 9311 19 20 932 9313
subst 9294 9295 9270 9310 9314
addS 18 1
law 9316
subst 9291 9292 9270 9315 9317
intro 9318
gen 9319
mp 9273 9289 9320
gen 9321
gen 9322
mp 24 9268 9323
intro 9324
+ 192 5
= 7977 9326
imp 14 9327
all 9328
= 1703 2
ind 14
= 1 7363
refl 2
law 9333
subst 9332 2 1 5199 9334
subst 8777 1 2 9335 6215
mp 9330 9331 9336
= 8899 1
s 13
+ 6 17
= 1 9340
spec 11 1 932
spec 10 5 9342
refl 9326
law 9344
subst 9341 9326 9339 9343 9345
= 8899 192
refl 9
law 9348
subst 9347 8 13 932 9349
subst 9338 9339 9326 9346 9350
subst 7992 9 9326 9351 8946
intro 9352
gen 9353
mp 9329 9337 9354
gen 9355
mp 16 9325 9356
intro 9357
+ 6 192
s 7977
= 9359 9360
imp 10 9361
all 9362
+ 192 0
= 9364 6212
ind 10
+ 6 0
= 9367 1
subst 7932 1 1703 9284 7954
add0 192
law 9370
subst 9368 192 6212 9369 9371
mp 9365 9366 9372
+ 167 6
= 9374 1
s 7
s 7993
= 9377 1
s 9
s 8899
= 9380 192
refl 9379
law 9382
subst 9381 9 7977 9302 9383
= 9377 192
refl 9376
law 9386
subst 9385 7 9 932 9387
subst 9378 9379 9360 9384 9388
addS 6 1
law 9390
subst 9375 9376 9360 9389 9391
intro 9392
gen 9393
mp 9363 9373 9394
gen 9395
mp 12 9358 9396
intro 9397
+ 0 192
= 9399 192
imp 3 9400
all 9401
= 3395 0
ind 3
mp 9403 9404 3397
+ 0 6
= 9406 1
s 2
s 7363
= 9409 192
refl 9408
law 9411
subst 9410 2 1 932 9412
addS 0 1
law 9414
subst 9407 9408 192 9413 9415
intro 9416
gen 9417
mp 9402 9405 9418
mp 4 9398 9419"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, ((0 = (n0 + n0)) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 + n1) = (n2 + n2)) → False)) → False) → (((((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False)) → False)) → False)) → (((((((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, (((n0 + n1) = (n2 + n2)) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, ((((n0 = ((Nat.succ (Nat.succ 0)) * n1)) → False) → (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → False)) → False)) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) = (n1 + n1)) → False)) → False) → False)) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∃ n0 : Nat, (0 = (n0 + n0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 + n1) = (n2 + n2))) → (((∃ n2 : Nat, (n0 = (n2 + n2))) → (∃ n2 : Nat, (n1 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∃ n2 : Nat, (n0 = (n2 + n2)))))) ∧ ((((∃ n2 : Nat, (n0 = (n2 + n2))) → (∃ n2 : Nat, (n1 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∃ n2 : Nat, (n0 = (n2 + n2))))) → (∃ n2 : Nat, ((n0 + n1) = (n2 + n2))))))) ∧ (((∀ n0 : Nat, (∃ n1 : Nat, (((n0 = ((Nat.succ (Nat.succ 0)) * n1)) → False) → (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → (∃ n0 : Nat, (∃ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) = (n1 + n1))))) → False))) :=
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
