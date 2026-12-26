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
* 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
= 2 9
imp 10 5
all 11
imp 12 5
v n1
* 14 1
v n5
= 15 16
imp 17 5
all 18
imp 19 5
= 15 3
imp 21 5
all 22
imp 23 5
= 15 9
imp 25 5
all 26
imp 27 5
imp 24 28
imp 20 29
all 30
imp 31 5
imp 13 32
imp 33 5
imp 34 5
imp 8 35
imp 36 5
+ 9 3
= 15 38
imp 39 5
all 40
imp 41 5
+ 3 16
= 15 43
imp 44 5
all 45
imp 46 5
= 15 0
imp 48 5
all 49
imp 50 5
imp 47 51
imp 20 52
all 53
imp 54 5
imp 42 55
imp 56 5
imp 57 5
imp 24 58
imp 59 5
= 1 14
imp 60 61
imp 37 62
all 63
all 64
all 65
all 66
z
= 9 68
+ 0 9
= 14 70
imp 69 71
s 68
+ 73 1
= 74 3
imp 75 5
all 76
imp 77 5
s 0
+ 79 1
= 80 3
imp 81 5
all 82
imp 83 5
* 3 1
+ 85 0
= 86 38
imp 87 5
all 88
imp 89 5
imp 90 5
imp 84 91
imp 92 5
imp 78 93
imp 94 5
imp 72 95
imp 96 5
= 1 0
imp 69 98
s 14
+ 100 1
= 101 3
imp 102 5
all 103
imp 104 5
+ 85 14
= 106 9
imp 107 5
all 108
imp 109 5
imp 110 5
imp 105 111
imp 112 5
imp 78 113
imp 114 5
imp 99 115
imp 116 5
= 14 1
imp 117 118
imp 97 119
all 120
all 121
all 122
all 123
= 0 68
= 14 68
imp 125 126
= 74 9
imp 128 5
all 129
imp 130 5
* 9 0
+ 132 1
= 133 3
imp 134 5
imp 105 135
imp 136 5
imp 137 5
all 138
imp 139 5
imp 131 140
imp 141 5
imp 127 142
imp 143 5
= 1 9
imp 125 145
= 101 9
imp 147 5
all 148
imp 149 5
* 9 1
+ 151 14
= 152 3
imp 153 5
all 154
imp 155 5
imp 156 5
imp 150 157
imp 158 5
imp 131 159
imp 160 5
imp 146 161
imp 162 5
* 0 14
+ 164 1
= 165 9
imp 163 166
imp 144 167
all 168
all 169
all 170
all 171
s 1
* 0 173
+ 14 174
+ 14 2
+ 176 0
= 175 177
all 178
all 179
all 180
* 14 68
+ 1 182
= 183 1
all 184
all 185
imp 186 5
imp 181 187
imp 188 5
imp 189 5
imp 172 190
imp 191 5
imp 192 5
imp 124 193
imp 194 5
imp 195 5
imp 67 196
imp 197 5"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 56 0
bot
imp 85 86
all 87
imp 88 86
all 89
= 8 5
imp 91 86
all 92
imp 93 86
all 94
= 2 5
imp 96 86
all 97
imp 98 86
all 99
= 8 6
imp 101 86
all 102
imp 103 86
all 104
= 5 1
= 25 5
imp 107 86
all 108
imp 109 86
imp 106 110
all 111
all 112
v n3
+ 114 1
= 115 17
imp 116 86
all 117
imp 118 86
= 115 5
imp 120 86
all 121
imp 122 86
imp 110 123
imp 119 124
all 125
all 126
all 127
v n4
+ 129 1
= 130 114
imp 131 86
all 132
imp 133 86
+ 129 17
+ 135 1
+ 114 5
= 136 137
imp 138 86
all 139
imp 140 86
imp 110 141
imp 134 142
all 143
all 144
all 145
all 146
* 129 17
+ 148 1
* 114 5
= 149 150
imp 151 86
all 152
imp 153 86
imp 110 154
imp 134 155
all 156
all 157
all 158
all 159
+ 137 1
= 161 18
imp 162 86
all 163
imp 164 86
imp 165 119
all 166
all 167
all 168
s 17
+ 170 1
= 171 6
imp 172 86
all 173
imp 174 86
imp 110 175
all 176
all 177
= 7 5
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
= 171 5
imp 185 86
all 186
imp 187 86
imp 106 86
imp 188 189
all 190
all 191
= 1 0
imp 193 86
s 1
= 5 195
imp 196 86
all 197
imp 198 86
imp 194 199
all 200
imp 110 86
= 8 17
imp 203 86
all 204
imp 205 86
imp 202 206
all 207
all 208
imp 189 188
imp 110 210
all 211
all 212
imp 206 106
imp 110 214
all 215
all 216
+ 51 1
= 218 5
imp 219 86
all 220
imp 221 86
= 25 66
imp 223 86
all 224
imp 225 86
imp 222 226
all 227
all 228
= 67 5
imp 230 86
all 231
imp 232 86
imp 194 110
imp 233 234
all 235
all 236
= 48 5
imp 238 86
all 239
imp 240 86
imp 241 193
all 242
= 56 17
imp 244 86
all 245
imp 246 86
imp 247 106
imp 233 248
all 249
all 250
= 67 129
imp 252 86
all 253
imp 254 86
= 67 114
imp 256 86
all 257
imp 258 86
v n5
= 56 260
imp 261 86
all 262
imp 263 86
= 56 129
imp 265 86
all 266
imp 267 86
= 56 114
imp 269 86
all 270
imp 271 86
imp 268 272
imp 264 273
all 274
imp 275 86
imp 259 276
imp 277 86
imp 278 86
imp 255 279
imp 280 86
imp 268 247
imp 264 282
all 283
imp 284 86
imp 272 285
imp 286 86
imp 287 86
imp 268 288
imp 289 86
imp 290 106
imp 281 291
all 292
all 293
all 294
all 295
imp 272 247
imp 268 297
all 298
imp 299 86
imp 247 300
imp 301 86
imp 302 86
imp 272 303
imp 304 86
imp 272 282
all 306
imp 307 86
imp 272 308
imp 309 86
imp 310 86
imp 247 311
imp 312 86
imp 305 313
all 314
all 315
all 316
= 8 0
imp 318 86
all 319
imp 320 86
imp 321 193
all 322
* 114 1
= 324 17
imp 325 86
all 326
imp 327 86
= 324 18
imp 329 86
all 330
imp 331 86
= 324 5
imp 333 86
all 334
imp 335 86
imp 332 336
imp 328 337
all 338
all 339
all 340
imp 332 328
imp 336 342
all 343
all 344
all 345
+ 17 150
+ 0 324
= 347 348
imp 349 86
all 350
imp 351 86
imp 352 86
all 353
imp 354 86
imp 355 233
all 356
all 357
* 260 5
+ 129 359
* 260 1
+ 114 361
= 360 362
imp 363 86
all 364
imp 365 86
imp 366 86
all 367
imp 368 86
+ 114 359
+ 17 361
= 370 371
imp 372 86
all 373
imp 374 86
imp 375 86
all 376
imp 377 86
= 360 371
imp 379 86
all 380
imp 381 86
imp 382 86
all 383
imp 384 86
imp 378 385
imp 369 386
all 387
all 388
all 389
all 390
* 129 5
+ 114 392
* 129 1
+ 17 394
= 393 395
imp 396 86
all 397
imp 398 86
imp 399 86
all 400
imp 401 86
+ 17 392
+ 114 394
= 403 404
imp 405 86
all 406
imp 407 86
imp 408 86
all 409
imp 410 86
imp 402 411
all 412
all 413
all 414
= 394 114
imp 416 86
all 417
imp 418 86
imp 402 378
imp 419 420
all 421
all 422
all 423
all 424
imp 233 355
all 426
all 427
imp 264 247
imp 268 429
all 430
imp 431 86
imp 268 432
imp 433 86
imp 434 86
imp 272 435
imp 436 86
imp 272 429
all 438
imp 439 86
imp 268 440
imp 441 86
imp 442 86
imp 247 443
imp 444 86
imp 437 445
imp 369 446
all 447
all 448
all 449
all 450
+ 114 129
= 56 452
imp 453 86
all 454
imp 455 86
+ 129 260
= 56 457
imp 458 86
all 459
imp 460 86
imp 461 247
imp 264 462
all 463
imp 464 86
imp 456 465
imp 466 86
imp 467 86
imp 268 468
imp 469 86
= 1 5
imp 470 471
imp 281 472
all 473
all 474
all 475
all 476
+ 17 129
+ 478 359
+ 17 114
+ 480 361
= 479 481
imp 482 86
all 483
imp 484 86
imp 485 86
all 486
imp 487 86
imp 488 369
all 489
all 490
all 491
all 492
imp 369 488
all 494
all 495
all 496
all 497
+ 114 17
+ 499 394
= 393 500
imp 501 86
all 502
imp 503 86
imp 504 86
all 505
imp 506 86
imp 507 336
imp 336 507
imp 509 86
imp 508 510
imp 511 86
all 512
all 513
all 514
+ 480 1
= 516 5
imp 517 86
all 518
imp 519 86
imp 188 520
imp 402 521
all 522
all 523
all 524
= 7 17
imp 526 86
all 527
imp 528 86
imp 202 529
all 530
all 531
+ 5 114
= 171 533
imp 534 86
all 535
imp 536 86
imp 537 110
imp 402 538
all 539
all 540
all 541
= 171 114
imp 543 86
all 544
imp 545 86
= 7 114
imp 547 86
all 548
imp 549 86
imp 550 106
imp 546 551
imp 402 552
all 553
all 554
all 555
imp 222 199
all 557
= 218 6
imp 559 86
all 560
imp 561 86
all 562
s 114
= 7 564
imp 565 86
all 566
imp 567 86
* 564 1
+ 569 5
= 570 17
imp 571 86
all 572
imp 573 86
imp 574 86
imp 568 575
imp 576 86
imp 577 86
all 578
imp 579 86
all 580
all 581
+ 66 1
= 583 114
imp 584 86
imp 550 585
imp 586 86
imp 587 86
all 588
imp 589 86
imp 590 86
all 591
imp 592 86
imp 222 593
all 594
all 595
= 17 0
= 5 0
imp 597 598
= 218 114
imp 600 86
all 601
imp 602 86
= 7 129
imp 604 86
all 605
imp 606 86
* 114 17
+ 608 1
= 609 129
imp 610 86
imp 607 611
imp 612 86
imp 613 86
all 614
imp 615 86
imp 603 616
imp 617 86
imp 599 618
imp 619 86
imp 587 620
all 621
all 622
all 623
all 624
imp 598 193
= 218 17
imp 627 86
all 628
imp 629 86
imp 630 590
imp 631 86
imp 626 632
imp 633 86
imp 634 86
all 635
imp 636 86
all 637
all 638
s 129
+ 640 1
s 260
= 641 642
imp 643 86
all 644
imp 645 86
* 640 5
+ 647 114
= 648 260
* 640 1
+ 650 17
= 651 260
imp 652 206
imp 649 653
imp 646 654
all 655
all 656
all 657
all 658
all 659
all 660
+ 564 1
= 662 260
imp 663 86
all 664
imp 665 86
* 129 114
+ 667 17
= 668 260
imp 669 86
imp 666 670
imp 671 86
= 7 260
imp 673 86
all 674
imp 675 86
+ 392 1
= 677 260
imp 678 86
imp 676 679
imp 680 86
= 114 5
= 17 1
imp 683 86
imp 682 684
imp 685 86
imp 681 686
imp 672 687
all 688
all 689
all 690
all 691
all 692
all 693
= 1 114
imp 597 695
+ 324 5
= 697 129
imp 698 86
all 699
imp 700 86
imp 701 86
imp 550 702
imp 703 86
imp 603 704
imp 705 86
imp 696 706
imp 707 86
imp 708 587
imp 620 709
imp 603 710
all 711
all 712
all 713
all 714
imp 708 584
imp 620 716
all 717
all 718
all 719
all 720
= 1 17
imp 598 722
+ 67 5
= 724 114
imp 725 86
all 726
imp 727 86
imp 728 86
imp 529 729
imp 730 86
imp 630 731
imp 732 86
imp 723 733
imp 734 86
+ 129 324
= 347 736
imp 737 86
all 738
imp 739 86
imp 740 86
all 741
imp 742 86
imp 735 743
all 744
all 745
all 746
+ 17 324
= 347 748
imp 749 86
all 750
imp 751 86
imp 752 86
all 753
imp 754 86
all 755
all 756
* 0 5
+ 114 758
+ 17 48
= 759 760
imp 761 86
all 762
imp 763 86
imp 764 86
all 765
imp 766 86
imp 767 106
imp 106 767
imp 769 86
imp 768 770
imp 771 86
all 772
all 773
= 129 0
= 5 114
imp 775 776
= 218 260
imp 778 86
all 779
imp 780 86
= 171 260
imp 782 86
all 783
imp 784 86
+ 361 17
= 786 129
imp 787 86
all 788
imp 789 86
imp 790 86
imp 785 791
imp 792 86
imp 781 793
imp 794 86
imp 777 795
imp 796 86
imp 775 722
+ 361 5
= 799 114
imp 800 86
all 801
imp 802 86
imp 803 86
imp 676 804
imp 805 86
imp 781 806
imp 807 86
imp 798 808
imp 809 86
v n6
* 811 5
+ 260 812
* 811 1
+ 129 814
= 813 815
imp 816 86
all 817
imp 818 86
imp 819 86
all 820
imp 821 86
imp 822 106
imp 106 822
imp 824 86
imp 823 825
imp 826 86
imp 810 827
imp 797 828
all 829
all 830
all 831
all 832
all 833
= 114 0
= 5 480
imp 835 836
= 218 129
imp 838 86
all 839
imp 840 86
= 171 129
imp 842 86
all 843
imp 844 86
+ 394 17
= 846 452
imp 847 86
all 848
imp 849 86
imp 850 86
imp 845 851
imp 852 86
imp 841 853
imp 854 86
imp 837 855
imp 856 86
imp 835 722
+ 394 5
= 859 114
imp 860 86
all 861
imp 862 86
imp 863 86
imp 607 864
imp 865 86
imp 841 866
imp 867 86
imp 858 868
imp 869 86
imp 870 106
imp 857 871
all 872
all 873
all 874
all 875
* 17 195
+ 5 877
+ 5 67
+ 879 17
= 878 880
all 881
all 882
all 883
* 5 0
+ 1 885
= 886 1
all 887
all 888
imp 889 86
imp 884 890
imp 891 86
imp 892 86
imp 721 893
imp 894 86
imp 895 86
imp 876 896
imp 897 86
hyp
mp 477 899 899
mp 876 899 899
mp 721 899 899
mp 884 899 899
mp 889 903 899
intro 904
mp 892 902 905
intro 906
mp 895 901 907
intro 908
mp 898 900 909
intro 910
intro 911
* 17 0
+ 5 913
= 914 1
+ 1 0
add0 1
law 917
= 914 8
mul0 5
law 920
refl 886
law 922
subst 919 885 0 921 923
subst 915 916 1 918 924
gen 925
gen 926
mp 889 912 927
intro 928
* 114 6
+ 17 930
= 931 1
* 1 17
+ 5 17
+ 933 934
+ 347 114
= 1 936
= 936 1
+ 933 5
+ 939 17
* 5 114
+ 941 17
+ 942 1
+ 941 25
= 943 944
* 17 129
+ 946 5
+ 947 1
+ 946 8
= 948 949
all 950
spec 23 933 899
spec 951 5 952
spec 945 17 953
+ 1 114
= 936 955
= 347 1
+ 5 933
= 25 42
spec 15 5 899
spec 959 933 960
= 347 25
* 1 114
= 324 963
spec 63 17 899
spec 964 1 965
refl 879
law 967
subst 962 67 933 966 968
subst 957 958 939 961 969
refl 880
law 971
subst 956 879 939 970 972
subst 938 940 935 954 973
subst 937 880 935 974 972
+ 933 17
+ 5 976
+ 941 1
+ 17 978
= 979 944
+ 114 8
+ 5 115
= 981 982
all 983
spec 34 5 899
spec 984 933 985
spec 980 17 986
= 931 25
= 930 1
* 17 218
+ 51 5
* 114 991
= 992 1
+ 17 933
= 115 955
spec 15 17 899
spec 995 933 996
* 17 51
+ 998 67
* 114 51
+ 1000 150
= 1001 1
+ 17 67
+ 114 150
= 1004 115
refl 1003
law 1006
subst 1005 67 933 966 1007
+ 1 150
= 1001 1009
spec 53 17 899
refl 999
law 1012
subst 1010 998 17 1011 1013
subst 1002 1003 994 1008 1014
* 114 218
+ 1000 324
= 1016 1017
* 129 8
+ 392 394
= 1019 1020
all 1021
spec 71 17 899
spec 1022 51 1023
spec 1018 1 1024
subst 993 999 994 1015 1025
subst 993 994 976 997 1026
= 930 324
= 6 1
+ 1 51
spec 15 1 899
spec 14 51 1031
+ 5 51
= 1 1033
= 1033 1
s 916
+ 5 0
s 1037
= 1038 195
refl 1036
law 1040
subst 1039 916 1 918 1041
addS 1 0
law 1043
subst 1035 1036 195 1042 1044
refl 1030
law 1046
subst 1034 1030 195 1045 1047
subst 1029 1030 218 1032 1048
refl 877
law 1050
subst 1028 195 218 1049 1051
subst 989 990 976 1027 1052
refl 878
law 1054
subst 988 877 976 1053 1055
subst 932 977 935 987 1056
subst 932 935 880 975 1057
gen 1058
gen 1059
gen 1060
mp 884 929 1061
intro 1062
+ 457 359
+ 129 361
= 1064 1065
imp 1066 86
all 1067
imp 1068 86
imp 1069 86
all 1070
imp 1071 86
imp 1072 106
imp 106 1072
imp 1074 86
imp 1073 1075
= 17 452
imp 775 1077
+ 361 114
= 1079 457
imp 1080 86
all 1081
imp 1082 86
imp 1083 86
imp 666 1084
imp 1085 86
imp 781 1086
imp 1087 86
imp 1078 1088
imp 1089 86
imp 775 695
= 799 129
imp 1092 86
all 1093
imp 1094 86
imp 1095 86
imp 676 1096
imp 1097 86
imp 781 1098
imp 1099 86
imp 1091 1100
imp 1101 86
+ 260 811
+ 1103 812
+ 260 814
= 1104 1105
imp 1106 86
all 1107
imp 1108 86
imp 1109 86
all 1110
imp 1111 86
imp 1112 683
imp 683 1112
imp 1114 86
imp 1113 1115
imp 1116 86
imp 1102 1117
imp 1090 1118
= 260 0
= 5 457
imp 1120 1121
= 218 811
imp 1123 86
all 1124
imp 1125 86
= 171 811
imp 1127 86
all 1128
imp 1129 86
+ 814 17
= 1131 1103
imp 1132 86
all 1133
imp 1134 86
imp 1135 86
imp 1130 1136
imp 1137 86
imp 1126 1138
imp 1139 86
imp 1122 1140
imp 1141 86
= 1 129
imp 1120 1143
= 7 811
imp 1145 86
all 1146
imp 1147 86
+ 814 5
= 1149 260
imp 1150 86
all 1151
imp 1152 86
imp 1153 86
imp 1148 1154
imp 1155 86
imp 1126 1156
imp 1157 86
imp 1144 1158
imp 1159 86
v n7
+ 811 1161
* 1161 5
+ 1162 1163
* 1161 1
+ 811 1165
= 1164 1166
imp 1167 86
all 1168
imp 1169 86
imp 1170 86
all 1171
imp 1172 86
imp 1173 106
imp 106 1173
imp 1175 86
imp 1174 1176
imp 1177 86
imp 1160 1178
imp 1142 1179
all 1180
= 811 0
= 5 1103
imp 1182 1183
= 218 1161
imp 1185 86
all 1186
imp 1187 86
= 171 1161
imp 1189 86
all 1190
imp 1191 86
+ 1165 17
= 1193 1162
imp 1194 86
all 1195
imp 1196 86
imp 1197 86
imp 1192 1198
imp 1199 86
imp 1188 1200
imp 1201 86
imp 1184 1202
imp 1203 86
imp 1182 722
= 7 1161
imp 1206 86
all 1207
imp 1208 86
+ 1165 5
= 1210 114
imp 1211 86
all 1212
imp 1213 86
imp 1214 86
imp 1209 1215
imp 1216 86
imp 1188 1217
imp 1218 86
imp 1205 1219
imp 1220 86
v n8
+ 1161 1222
* 1222 5
+ 1223 1224
* 1222 1
+ 129 1226
= 1225 1227
imp 1228 86
all 1229
imp 1230 86
imp 1231 86
all 1232
imp 1233 86
imp 1234 106
imp 106 1234
imp 1236 86
imp 1235 1237
imp 1238 86
imp 1221 1239
imp 1204 1240
all 1241
all 1242
= 1161 0
imp 1244 776
= 218 1222
imp 1246 86
all 1247
imp 1248 86
= 171 1222
imp 1250 86
all 1251
imp 1252 86
+ 1226 17
= 1254 129
imp 1255 86
all 1256
imp 1257 86
imp 1258 86
imp 1253 1259
imp 1260 86
imp 1249 1261
imp 1262 86
imp 1245 1263
imp 1264 86
imp 1244 722
= 7 1222
imp 1267 86
all 1268
imp 1269 86
+ 1226 5
= 1271 114
imp 1272 86
all 1273
imp 1274 86
imp 1275 86
imp 1270 1276
imp 1277 86
imp 1249 1278
imp 1279 86
imp 1266 1280
imp 1281 86
v n9
* 1283 5
+ 260 1284
* 1283 1
+ 129 1286
= 1285 1287
imp 1288 86
all 1289
imp 1290 86
imp 1291 86
all 1292
imp 1293 86
imp 1294 106
imp 106 1294
imp 1296 86
imp 1295 1297
imp 1298 86
imp 1282 1299
imp 1265 1300
all 1301
all 1302
all 1303
spec 833 114 899
spec 1304 480 1305
spec 1243 17 1306
spec 1181 5 1307
spec 1119 1 1308
mp 857 1309 899
mp 870 1310 899
mp 1073 899 899
intro 1312
intro 1313
mp 1076 1311 1314
intro 1315
dne 1316
* 129 0
+ 452 1318
= 1319 404
imp 1320 86
all 1321
imp 1322 86
spec 1070 0 899
* 114 0
+ 480 1325
+ 17 1000
= 1326 1327
spec 1321 51 899
= 1319 1
* 129 51
+ 114 1331
= 1 1332
= 1332 115
spec 53 114 899
refl 1327
law 1336
subst 1334 1000 114 1335 1337
subst 1333 1327 480 1338 1337
+ 480 0
add0 480
law 1341
+ 452 1
= 1319 1343
mul0 114
law 1345
refl 1326
law 1347
subst 1344 1325 0 1346 1348
subst 1330 1340 480 1342 1349
subst 1330 480 1327 1339 1350
mp 1328 1329 1351
intro 1352
mp 1323 1324 1353
intro 1354
mp 1072 1317 1355
intro 1356
intro 1357
gen 1358
gen 1359
gen 1360
gen 1361
mp 876 1063 1362
intro 1363
imp 775 86
+ 114 812
+ 17 814
= 1366 1367
imp 1368 86
all 1369
imp 1370 86
imp 1371 86
all 1372
imp 1373 86
+ 129 1163
+ 17 1165
= 1375 1376
imp 1377 86
all 1378
imp 1379 86
imp 1380 86
all 1381
imp 1382 86
= 662 811
imp 1384 86
all 1385
imp 1386 86
imp 1148 683
imp 1387 1388
imp 1383 1389
+ 114 1224
+ 17 1226
= 1391 1392
imp 1393 86
all 1394
imp 1395 86
imp 1396 86
all 1397
imp 1398 86
imp 1209 106
imp 1192 1400
imp 1399 1401
all 1402
spec 555 129 899
spec 1403 5 1404
spec 1390 1 1405
= 813 1367
imp 1407 86
all 1408
imp 1409 86
imp 1410 86
all 1411
imp 1412 86
= 1366 1105
imp 1414 86
all 1415
imp 1416 86
imp 1417 86
all 1418
imp 1419 86
= 1375 1166
imp 1421 86
all 1422
imp 1423 86
imp 1424 86
all 1425
imp 1426 86
+ 811 1163
= 1428 1376
imp 1429 86
all 1430
imp 1431 86
imp 1432 86
all 1433
imp 1434 86
imp 1435 1383
imp 1427 1436
+ 260 1224
+ 114 1226
= 1438 1439
imp 1440 86
all 1441
imp 1442 86
imp 1443 86
all 1444
imp 1445 86
= 1438 1392
imp 1447 86
all 1448
imp 1449 86
imp 1450 86
all 1451
imp 1452 86
imp 1399 1453
imp 1446 1454
all 1455
+ 129 1284
+ 114 1286
= 1457 1458
imp 1459 86
all 1460
imp 1461 86
imp 1462 86
all 1463
imp 1464 86
+ 114 1284
+ 17 1286
= 1466 1467
imp 1468 86
all 1469
imp 1470 86
imp 1471 86
all 1472
imp 1473 86
= 1457 1467
imp 1475 86
all 1476
imp 1477 86
imp 1478 86
all 1479
imp 1480 86
imp 1474 1481
imp 1465 1482
all 1483
all 1484
spec 390 129 899
spec 1485 5 1486
spec 1456 114 1487
spec 1437 1 1488
+ 17 1163
= 1490 1166
imp 1491 86
all 1492
imp 1493 86
imp 1494 86
all 1495
imp 1496 86
imp 1160 1497
= 1 260
imp 598 1499
= 724 811
imp 1501 86
all 1502
imp 1503 86
imp 1504 86
imp 529 1505
imp 1506 86
imp 630 1507
imp 1508 86
imp 1500 1509
imp 1510 86
+ 1161 324
= 347 1512
imp 1513 86
all 1514
imp 1515 86
imp 1516 86
all 1517
imp 1518 86
imp 1511 1519
all 1520
spec 746 114 899
spec 1521 129 1522
spec 1498 5 1523
mp 797 1524 899
mp 1420 1489 1525
+ 129 812
= 1527 1367
imp 1528 86
all 1529
imp 1530 86
imp 1531 86
all 1532
imp 1533 86
+ 260 1165
= 1428 1535
imp 1536 86
all 1537
imp 1538 86
imp 1539 86
all 1540
imp 1541 86
+ 260 1163
= 1543 1376
imp 1544 86
all 1545
imp 1546 86
imp 1547 86
all 1548
imp 1549 86
imp 1550 1435
imp 1542 1551
+ 1161 1224
= 1553 1439
imp 1554 86
all 1555
imp 1556 86
imp 1557 86
all 1558
imp 1559 86
= 1553 1392
imp 1561 86
all 1562
imp 1563 86
imp 1564 86
all 1565
imp 1566 86
imp 1399 1567
imp 1560 1568
all 1569
spec 1485 114 1486
spec 1570 17 1571
spec 1552 1 1572
mp 822 1573 899
+ 17 812
= 1575 815
imp 1576 86
all 1577
imp 1578 86
imp 1579 86
all 1580
imp 1581 86
+ 114 1163
= 1583 1376
imp 1584 86
all 1585
imp 1586 86
imp 1587 86
all 1588
imp 1589 86
+ 114 1165
= 1490 1591
imp 1592 86
all 1593
imp 1594 86
imp 1595 86
all 1596
imp 1597 86
imp 1590 1598
+ 17 1224
= 1600 1439
imp 1601 86
all 1602
imp 1603 86
imp 1604 86
all 1605
imp 1606 86
imp 1399 1607
all 1608
spec 414 129 899
spec 1609 1 1610
spec 1599 17 1611
imp 1120 695
= 1149 129
imp 1614 86
all 1615
imp 1616 86
imp 1617 86
imp 1148 1618
imp 1619 86
imp 1126 1620
imp 1621 86
imp 1613 1622
imp 1623 86
= 1490 1535
imp 1625 86
all 1626
imp 1627 86
imp 1628 86
all 1629
imp 1630 86
imp 1624 1631
imp 598 1143
= 724 260
imp 1634 86
all 1635
imp 1636 86
imp 1637 86
imp 529 1638
imp 1639 86
imp 630 1640
imp 1641 86
imp 1633 1642
imp 1643 86
+ 811 324
= 347 1645
imp 1646 86
all 1647
imp 1648 86
imp 1649 86
all 1650
imp 1651 86
imp 1644 1652
all 1653
spec 746 17 899
spec 1654 129 1655
spec 1632 1 1656
mp 810 1657 899
mp 1582 1612 1658
mp 1534 1574 1659
mp 1413 1526 1660
mp 1374 1406 1661
mp 794 899 899
intro 1663
intro 1664
mp 796 899 1665
intro 1666
dne 1667
= 0 129
imp 1669 86
= 2 260
imp 1671 86
all 1672
imp 1673 86
= 0 1
imp 1675 86
imp 1676 222
imp 99 1677
spec 212 0 899
spec 1678 129 1679
spec 99 129 899
mp 1674 1680 1681
refl 0
law 1683
subst 193 0 129 899 1684
mp 775 899 1685
intro 1686
mp 1670 1682 1687
mp 781 1668 1688
mp 785 899 899
intro 1690
intro 1691
mp 792 1689 1692
intro 1693
dne 1694
mp 785 1662 1695
mp 807 899 899
intro 1697
intro 1698
mp 809 899 1699
intro 1700
dne 1701
mp 781 1702 1688
mp 676 899 899
intro 1704
intro 1705
mp 805 1703 1706
intro 1707
dne 1708
mp 676 1696 1709
mp 106 899 1710
intro 1711
= 129 1
mp 798 899 899
intro 1714
intro 1715
mp 809 899 1716
intro 1717
dne 1718
mp 775 1719 899
refl 1
law 1721
subst 471 1 17 1720 1722
+ 260 758
+ 129 48
= 1724 1725
imp 1726 86
all 1727
imp 1728 86
imp 1729 86
all 1730
imp 1731 86
= 114 17
imp 1732 1733
imp 1733 1732
imp 1735 86
imp 1734 1736
+ 811 758
= 1738 760
imp 1739 86
all 1740
imp 1741 86
imp 1742 86
all 1743
imp 1744 86
imp 1745 1713
imp 1713 1745
imp 1747 86
imp 1746 1748
imp 1749 86
spec 773 114 899
spec 1750 17 1751
mp 1734 899 899
intro 1753
intro 1754
mp 1737 1752 1755
intro 1756
dne 1757
+ 811 66
+ 260 67
= 1759 1760
imp 1761 86
all 1762
imp 1763 86
imp 1764 86
all 1765
imp 1766 86
subst 1767 129 0 899 899
mp 1732 1758 1768
subst 1713 17 1 1723 1769
mp 777 899 899
intro 1771
intro 1772
mp 796 899 1773
intro 1774
dne 1775
mp 775 1776 899
subst 683 114 1 1770 1777
mp 106 899 1778
intro 1779
mp 1365 1712 1780
intro 1781
dne 1782
intro 1783
mp 823 899 1784
= 1366 815
imp 1786 86
all 1787
imp 1788 86
imp 1789 86
all 1790
imp 1791 86
+ 114 814
= 813 1793
imp 1794 86
all 1795
imp 1796 86
imp 1797 86
all 1798
imp 1799 86
+ 129 1165
= 1428 1801
imp 1802 86
all 1803
imp 1804 86
imp 1805 86
all 1806
imp 1807 86
imp 1383 1435
imp 1808 1809
spec 1570 5 1571
spec 1810 17 1811
= 1490 1801
imp 1813 86
all 1814
imp 1815 86
imp 1816 86
all 1817
imp 1818 86
imp 1383 1819
spec 1609 5 1610
spec 1820 114 1821
mp 1420 1822 1525
mp 1800 1812 1823
refl 5
law 1825
subst 722 5 1 899 1826
subst 1631 1 5 1827 1658
mp 1792 1824 1828
intro 1829
mp 824 1785 1830
intro 1831
intro 1832
intro 1833
gen 1834
gen 1835
gen 1836
gen 1837
gen 1838
mp 834 1364 1839
intro 1840
* 0 17
+ 129 1842
= 1843 1
= 759 1
+ 17 0
add0 17
law 1847
= 759 115
spec 49 1 899
refl 760
law 1851
subst 1849 48 0 1850 1852
subst 1845 1846 17 1848 1853
subst 1844 760 17 1854 899
= 1 1843
+ 114 0
add0 114
law 1858
= 1843 130
spec 49 5 899
refl 759
law 1862
subst 1860 758 0 1861 1863
subst 1844 1857 114 1859 1864
subst 1856 759 114 1865 1863
subst 1713 759 17 1855 1866
mp 1733 899 1867
intro 1868
gen 1869
mp 763 899 1870
intro 1871
dne 1872
mp 37 899 1873
intro 1874
gen 1875
mp 766 899 1876
intro 1877
dne 1878
intro 1879
mp 768 899 1880
+ 129 758
= 1882 760
imp 1883 86
all 1884
imp 1885 86
imp 1886 86
all 1887
imp 1888 86
+ 17 758
= 1890 760
imp 1891 86
all 1892
imp 1893 86
imp 1894 86
all 1895
imp 1896 86
spec 756 0 899
spec 1897 5 1898
subst 1889 5 1 899 1899
intro 1900
mp 769 1881 1901
intro 1902
gen 1903
gen 1904
mp 774 1841 1905
intro 1906
= 914 879
imp 1908 86
all 1909
imp 1910 86
spec 753 0 899
= 886 886
spec 1909 0 899
mp 1913 1914 923
intro 1915
mp 1911 1912 1916
intro 1917
gen 1918
gen 1919
mp 757 1907 1920
intro 1921
imp 597 193
+ 150 1
= 1924 129
imp 1925 86
imp 607 1926
imp 1927 86
imp 1928 86
all 1929
imp 1930 86
imp 603 1931
imp 1932 86
imp 1923 1933
imp 1934 86
imp 1935 86
all 1936
= 583 260
imp 1938 86
imp 550 1939
imp 1940 86
imp 1941 86
all 1942
imp 1943 86
imp 630 1944
imp 1945 86
imp 626 1946
imp 1947 86
imp 1948 86
all 1949
imp 1950 86
spec 638 17 899
spec 1951 5 1952
+ 260 394
= 393 1954
imp 1955 86
all 1956
imp 1957 86
imp 1958 86
all 1959
imp 1960 86
spec 1959 1 899
+ 114 913
= 879 1963
spec 738 0 899
+ 150 17
= 1966 1
+ 129 1325
= 1 1968
= 1968 1
= 1968 130
mul0 17
law 1972
refl 1963
law 1974
subst 1971 913 0 1973 1975
subst 1970 1857 114 1859 1976
subst 1969 1963 114 1977 1975
imp 597 776
+ 324 17
= 1980 129
imp 1981 86
all 1982
imp 1983 86
imp 1984 86
imp 546 1985
imp 1986 86
imp 603 1987
imp 1988 86
imp 1979 1989
imp 1990 86
imp 835 598
= 149 260
imp 1993 86
imp 676 1994
imp 1995 86
imp 1996 86
all 1997
imp 1998 86
imp 841 1999
imp 2000 86
imp 1992 2001
imp 2002 86
imp 835 1143
= 859 260
imp 2005 86
all 2006
imp 2007 86
imp 2008 86
imp 607 2009
imp 2010 86
imp 841 2011
imp 2012 86
imp 2004 2013
imp 2014 86
imp 2015 1925
imp 2003 2016
imp 775 598
* 260 17
+ 2019 1
= 2020 811
imp 2021 86
imp 1148 2022
imp 2023 86
imp 2024 86
all 2025
imp 2026 86
imp 781 2027
imp 2028 86
imp 2018 2029
imp 2030 86
imp 775 1499
= 799 811
imp 2033 86
all 2034
imp 2035 86
imp 2036 86
imp 676 2037
imp 2038 86
imp 781 2039
imp 2040 86
imp 2032 2041
imp 2042 86
imp 2043 678
imp 2031 2044
all 2045
= 609 1161
imp 2047 86
imp 607 2048
imp 2049 86
imp 2050 86
all 2051
imp 2052 86
imp 603 2053
imp 2054 86
imp 599 2055
imp 2056 86
= 1 811
imp 597 2058
= 697 1161
imp 2060 86
all 2061
imp 2062 86
imp 2063 86
imp 550 2064
imp 2065 86
imp 603 2066
imp 2067 86
imp 2059 2068
imp 2069 86
= 583 811
imp 2070 2071
imp 2057 2072
all 2073
all 2074
spec 720 114 899
spec 2075 17 2076
spec 2046 1 2077
spec 2017 5 2078
mp 1935 2079 899
mp 1991 2080 899
subst 1967 114 1963 1978 2081
= 1 1966
= 1966 42
refl 724
law 2085
subst 2084 67 933 966 2086
subst 2083 724 939 2087 2086
subst 957 939 724 2088 970
subst 957 724 1963 2082 2089
mp 1964 1965 2090
intro 2091
mp 740 1962 2092
intro 2093
mp 1961 899 2094
intro 2095
gen 2096
mp 1937 1953 2097
intro 2098
dne 2099
intro 2100
gen 2101
gen 2102
gen 2103
mp 747 1922 2104
intro 2105
imp 597 86
imp 835 597
+ 667 1
= 2109 260
imp 2110 86
imp 676 2111
imp 2112 86
imp 2113 86
all 2114
imp 2115 86
imp 841 2116
imp 2117 86
imp 2108 2118
imp 2119 86
imp 2015 613
imp 2120 2121
imp 841 2122
imp 2043 681
imp 2031 2124
imp 781 2125
all 2126
imp 2071 86
imp 550 2128
imp 2129 86
imp 2070 2130
imp 2057 2131
imp 603 2132
all 2133
all 2134
spec 714 114 899
spec 2135 17 2136
spec 2127 5 2137
spec 2123 1 2138
= 0 17
imp 2140 86
= 2 114
imp 2142 86
all 2143
imp 2144 86
spec 1678 17 1679
spec 99 17 899
mp 2145 2146 2147
subst 193 0 17 899 1684
mp 597 899 2149
intro 2150
mp 2141 2148 2151
mp 603 2139 2152
mp 620 2153 899
mp 708 2154 899
mp 584 899 899
intro 2156
intro 2157
mp 586 2155 2158
intro 2159
dne 2160
mp 584 899 2161
intro 2162
+ 608 5
= 2164 1
mp 696 899 899
intro 2166
intro 2167
mp 707 899 2168
intro 2169
dne 2170
mp 597 2171 899
spec 3 1 899
= 2164 13
= 608 1
= 608 933
refl 66
law 2177
subst 2176 17 0 899 2178
subst 2175 758 0 1861 2179
refl 583
law 2181
subst 2174 66 0 2180 2182
subst 2165 2 1 2173 2183
subst 2165 1 114 2172 2184
mp 584 899 2185
intro 2186
mp 2107 2163 2187
intro 2188
dne 2189
intro 2190
intro 2191
gen 2192
gen 2193
gen 2194
gen 2195
mp 721 2106 2196
intro 2197
mp 617 899 899
intro 2199
intro 2200
mp 619 899 2201
intro 2202
dne 2203
mp 603 2204 899
= 2164 129
imp 2206 86
imp 845 2207
imp 2208 86
= 846 260
imp 2210 86
all 2211
imp 2212 86
imp 2213 86
imp 845 2214
imp 2215 86
imp 666 2211
imp 2217 86
* 260 129
+ 2219 1
= 2220 811
imp 2221 86
imp 1148 2222
imp 2223 86
= 114 1
= 5 17
imp 2226 86
imp 2225 2227
+ 667 5
= 2229 260
imp 2230 86
imp 785 2231
imp 2232 86
+ 2219 17
= 2234 811
imp 2235 86
imp 1387 2236
imp 2237 86
+ 359 1
= 2239 811
imp 2240 86
imp 1148 2241
imp 2242 86
= 129 5
imp 2244 684
imp 2245 86
imp 2243 2246
imp 2238 2247
= 641 1161
imp 2249 86
all 2250
imp 2251 86
* 811 260
+ 2253 114
= 2254 1161
imp 2255 86
imp 2252 2256
imp 2257 86
+ 812 1
= 2259 1161
imp 2260 86
imp 1209 2261
imp 2262 86
= 260 5
imp 2225 86
imp 2264 2265
imp 2266 86
imp 2263 2267
imp 2258 2268
all 2269
= 662 1222
imp 2271 86
all 2272
imp 2273 86
* 1161 811
+ 2275 17
= 2276 1222
imp 2277 86
imp 2274 2278
imp 2279 86
+ 1163 1
= 2281 1222
imp 2282 86
imp 1270 2283
imp 2284 86
= 811 5
imp 2286 684
imp 2287 86
imp 2285 2288
imp 2280 2289
all 2290
all 2291
= 662 1283
imp 2293 86
all 2294
imp 2295 86
* 1222 114
+ 2297 17
= 2298 1283
imp 2299 86
imp 2296 2300
imp 2301 86
= 7 1283
imp 2303 86
all 2304
imp 2305 86
+ 1224 1
= 2307 1283
imp 2308 86
imp 2306 2309
imp 2310 86
imp 2311 686
imp 2302 2312
all 2313
all 2314
all 2315
v n10
= 668 2317
imp 2318 86
imp 666 2319
imp 2320 86
= 677 2317
imp 2322 86
imp 676 2323
imp 2324 86
imp 2325 686
imp 2321 2326
all 2327
all 2328
all 2329
all 2330
spec 693 260 899
spec 2331 129 2332
spec 2316 114 2333
spec 2292 5 2334
spec 2270 1 2335
spec 2248 17 2336
mp 2233 2337 899
mp 2218 2338 899
mp 2226 899 899
intro 2340
intro 2341
mp 2228 2339 2342
intro 2343
dne 2344
subst 2224 5 17 2345 899
intro 2346
mp 666 899 899
mp 2210 2348 899
intro 2349
mp 2218 2347 2350
mp 672 899 2351
intro 2352
gen 2353
mp 2212 899 2354
intro 2355
dne 2356
intro 2357
mp 2213 899 899
intro 2359
intro 2360
mp 2215 899 2361
intro 2362
dne 2363
mp 2213 2358 2364
intro 2365
mp 845 899 899
intro 2367
intro 2368
mp 2215 899 2369
intro 2370
dne 2371
mp 845 2366 2372
intro 2373
= 5 129
imp 835 2375
imp 841 2216
imp 2377 86
imp 2376 2378
mp 2377 899 899
intro 2380
intro 2381
mp 2379 899 2382
intro 2383
dne 2384
mp 841 2385 899
mp 2216 2374 2386
intro 2387
mp 610 899 899
intro 2389
intro 2390
mp 612 899 2391
intro 2392
dne 2393
mp 610 2388 2394
intro 2395
mp 607 899 899
intro 2397
intro 2398
mp 612 899 2399
intro 2400
dne 2401
mp 607 2396 2402
intro 2403
mp 613 2404 899
mp 2209 899 2405
intro 2406
gen 2407
mp 615 2205 2408
intro 2409
dne 2410
intro 2411
intro 2412
intro 2413
gen 2414
gen 2415
gen 2416
gen 2417
mp 715 2198 2418
intro 2419
= 260 195
imp 2421 86
all 2422
spec 557 129 899
= 218 564
imp 2425 86
all 2426
imp 2427 86
= 218 640
imp 2429 86
all 2430
imp 2431 86
= 641 5
imp 2433 86
all 2434
imp 2435 86
imp 2436 222
imp 2432 2437
imp 110 222
imp 630 2439
all 2440
spec 127 51 899
spec 2441 170 2442
spec 2438 129 2443
imp 99 562
spec 177 0 899
spec 2445 17 2446
mp 2145 2447 2147
mp 2428 2444 2448
intro 2348
intro 2450
mp 671 899 2451
intro 2452
dne 2453
mp 666 2449 2454
mp 781 2424 2455
= 129 17
imp 682 86
imp 2457 2458
imp 2459 86
= 641 6
imp 2461 86
all 2462
imp 2463 86
* 195 129
+ 2465 114
= 2466 811
imp 2467 86
imp 2464 2468
imp 2469 86
* 195 17
+ 2471 5
= 2472 811
imp 2473 86
imp 175 2474
imp 2475 86
= 115 260
imp 2477 86
all 2478
imp 2479 86
+ 260 1
= 2481 114
imp 2482 86
all 2483
imp 2484 86
+ 811 1
= 2486 5
imp 2487 86
all 2488
imp 2489 86
= 8 811
imp 2491 86
all 2492
imp 2493 86
= 260 1
imp 2494 2495
imp 2490 2496
spec 216 129 899
spec 2497 17 2498
= 662 170
imp 2500 86
all 2501
imp 2502 86
* 6 114
+ 2504 17
= 2505 1161
+ 55 129
= 2507 1161
= 8 129
imp 2509 86
all 2510
imp 2511 86
imp 2508 2512
imp 2506 2513
imp 2503 2514
= 641 564
imp 2516 86
all 2517
imp 2518 86
* 170 5
+ 2520 114
= 2521 1222
* 170 1
+ 2523 260
= 2524 1222
imp 2525 206
imp 2522 2526
imp 2519 2527
all 2528
+ 642 1
= 2530 640
imp 2531 86
all 2532
imp 2533 86
* 564 5
+ 2535 129
= 2536 1283
+ 569 17
= 2538 1283
imp 2539 206
imp 2537 2540
imp 2534 2541
all 2542
all 2543
= 648 2317
= 651 2317
imp 2546 206
imp 2545 2547
imp 646 2548
all 2549
all 2550
all 2551
v n11
= 648 2553
= 651 2553
imp 2555 206
imp 2554 2556
imp 646 2557
all 2558
all 2559
all 2560
all 2561
spec 660 811 899
spec 2562 1 2563
spec 2552 5 2564
spec 2544 114 2565
spec 2529 17 2566
spec 2515 129 2567
mp 175 2568 899
mp 2473 2569 899
mp 2467 2570 899
mp 2485 2499 2571
= 2530 170
imp 2573 86
all 2574
imp 2575 86
* 6 260
+ 2577 129
= 2578 1161
+ 55 17
= 2580 1161
imp 2581 2494
imp 2579 2582
imp 2576 2583
s 811
+ 2585 1
= 2586 564
imp 2587 86
all 2588
imp 2589 86
+ 2520 260
= 2591 1222
+ 2523 114
= 2593 1222
imp 2594 206
imp 2592 2595
imp 2590 2596
all 2597
s 1161
+ 2599 1
= 2600 640
imp 2601 86
all 2602
imp 2603 86
+ 2535 811
= 2605 1283
imp 2606 2540
imp 2604 2607
all 2608
all 2609
spec 2552 114 2564
spec 2610 5 2611
spec 2598 129 2612
spec 2584 17 2613
mp 2464 2614 899
mp 2467 2615 899
mp 2473 2616 899
mp 2480 2572 2617
mp 2457 899 2618
+ 2465 5
= 2466 2620
+ 1 129
= 2622 42
imp 2623 2457
+ 1 260
= 2625 13
imp 2626 2264
all 2627
spec 46 114 899
spec 2628 5 2629
spec 2624 2465 2630
= 2578 1
= 1161 1
= 2505 2580
refl 129
law 2635
subst 1499 129 17 2618 2636
refl 2472
law 2638
subst 2634 17 129 2637 2639
= 1 2505
subst 2641 2472 811 899 2639
subst 2633 2472 2620 2640 2642
subst 2632 811 2620 2643 899
mp 2621 2631 2644
mp 682 2619 2645
intro 2646
intro 2647
mp 2473 899 899
intro 2649
intro 2650
mp 2475 899 2651
intro 2652
dne 2653
mp 2473 2648 2654
intro 2655
mp 175 899 899
intro 2657
intro 2658
mp 2475 899 2659
intro 2660
dne 2661
mp 175 2656 2662
intro 2663
= 662 5
imp 2665 86
all 2666
imp 2667 86
+ 963 17
= 2669 1161
imp 2670 86
imp 2668 2671
imp 2672 86
subst 2673 260 195 899 899
mp 2476 2664 2674
intro 2675
mp 2467 899 899
intro 2677
intro 2678
mp 2469 899 2679
intro 2680
dne 2681
mp 2467 2676 2682
intro 2683
mp 2464 899 899
intro 2685
intro 2686
mp 2469 899 2687
intro 2688
dne 2689
mp 2464 2684 2690
intro 2691
= 2530 5
imp 2693 86
all 2694
imp 2695 86
* 1 260
+ 2697 129
= 2698 1161
imp 2699 86
imp 2696 2700
imp 2701 86
subst 2702 260 195 899 899
mp 2470 2692 2703
mp 2460 899 2704
intro 2705
gen 2706
mp 2423 2456 2707
intro 2708
dne 2709
intro 2710
intro 2711
gen 2712
gen 2713
gen 2714
gen 2715
gen 2716
gen 2717
mp 694 2420 2718
intro 2719
* 642 17
+ 2721 129
s 2722
+ 2723 1
= 2724 2722
imp 2725 86
all 2726
imp 2727 86
spec 183 648 899
* 642 5
+ 2730 114
+ 2731 1
= 2732 2722
imp 2733 86
all 2734
imp 2735 86
= 2724 2731
imp 2737 86
all 2738
imp 2739 86
* 2585 114
+ 2741 260
s 2742
+ 2743 1
* 2585 17
+ 2745 129
= 2744 2746
imp 2747 86
all 2748
imp 2749 86
+ 2746 1
= 2751 5
imp 2752 86
all 2753
imp 2754 86
= 2744 5
imp 2756 86
all 2757
imp 2758 86
imp 2755 2759
imp 2750 2760
* 2599 129
+ 2762 811
s 2763
+ 2764 1
= 2765 17
imp 2766 86
all 2767
imp 2768 86
= 2765 5
imp 2770 86
all 2771
imp 2772 86
imp 110 2773
imp 2769 2774
all 2775
s 648
spec 127 2777 899
spec 2776 651 2778
spec 2761 648 2779
+ 2721 642
+ 2781 1
= 2782 2731
imp 2783 86
all 2784
imp 2785 86
= 2724 2781
imp 2787 86
all 2788
imp 2789 86
+ 2741 2585
= 2744 2791
imp 2792 86
all 2793
imp 2794 86
+ 2791 1
= 2796 5
imp 2797 86
all 2798
imp 2799 86
imp 2800 2759
imp 2795 2801
+ 647 640
spec 2776 2803 2778
spec 2802 651 2804
+ 2721 640
+ 2806 1
= 2807 2781
imp 2808 86
all 2809
imp 2810 86
= 2724 2806
imp 2812 86
all 2813
imp 2814 86
+ 2741 642
= 2744 2816
imp 2817 86
all 2818
imp 2819 86
+ 2816 1
= 2821 5
imp 2822 86
all 2823
imp 2824 86
imp 2825 2759
imp 2820 2826
+ 647 564
spec 2776 2828 2778
spec 2827 2803 2829
= 2777 2828
= 2723 1
imp 2832 2759
spec 112 2777 899
spec 2833 2828 2834
= 1 2806
addS 647 114
law 2837
refl 2828
law 2839
subst 2836 2828 2777 2838 2840
mp 2831 2835 2841
mp 2815 2830 2842
+ 2721 1
= 2844 2721
imp 2845 86
all 2846
imp 2847 86
+ 2741 1
= 2849 2741
imp 2850 86
all 2851
imp 2852 86
+ 2741 5
= 2821 2854
imp 2855 86
all 2856
imp 2857 86
imp 2696 2858
imp 2853 2859
+ 2762 1
= 2861 2762
imp 2862 86
all 2863
imp 2864 86
+ 2762 17
+ 2866 1
+ 2762 5
= 2867 2868
imp 2869 86
all 2870
imp 2871 86
imp 110 2872
imp 2865 2873
all 2874
s 1222
* 2876 260
+ 2877 1
= 2878 114
imp 2879 86
all 2880
imp 2881 86
+ 2877 17
+ 2883 1
= 2884 137
imp 2885 86
all 2886
imp 2887 86
imp 110 2888
imp 2882 2889
all 2890
all 2891
spec 146 647 899
spec 2892 647 2893
spec 2875 564 2894
spec 2860 640 2895
spec 94 647 899
mp 2848 2896 2897
mp 646 2898 899
mp 2811 2843 2899
mp 2790 2805 2900
+ 2730 1
= 2902 2731
imp 2903 86
all 2904
imp 2905 86
= 2782 2730
imp 2907 86
all 2908
imp 2909 86
= 2796 2745
imp 2911 86
all 2912
imp 2913 86
+ 2745 1
= 2915 5
imp 2916 86
all 2917
imp 2918 86
imp 2919 2800
imp 2914 2920
+ 2762 2599
+ 2922 1
= 2923 17
imp 2924 86
all 2925
imp 2926 86
= 2923 5
imp 2928 86
all 2929
imp 2930 86
imp 110 2931
imp 2927 2932
all 2933
spec 127 2803 899
spec 2934 650 2935
spec 2921 651 2936
* 642 170
+ 2938 1
= 2939 2730
imp 2940 86
all 2941
imp 2942 86
= 2782 2938
imp 2944 86
all 2945
imp 2946 86
* 2585 564
= 2796 2948
imp 2949 86
all 2950
imp 2951 86
+ 2948 1
= 2953 5
imp 2954 86
all 2955
imp 2956 86
imp 2957 2800
imp 2952 2958
* 640 6
spec 2934 2960 2935
spec 2959 650 2961
= 2803 2960
= 2781 1
imp 2964 2800
spec 112 2803 899
spec 2965 2960 2966
= 1 2938
mulS 640 5
law 2969
refl 2960
law 2971
subst 2968 2960 2803 2970 2972
mp 2963 2967 2973
mp 2947 2962 2974
= 2530 642
imp 2976 86
all 2977
imp 2978 86
= 2586 2585
imp 2980 86
all 2981
imp 2982 86
* 2585 5
= 2953 2984
imp 2985 86
all 2986
imp 2987 86
imp 2668 2988
imp 2983 2989
= 2600 2599
imp 2991 86
all 2992
imp 2993 86
* 2599 17
+ 2995 1
* 2599 5
= 2996 2997
imp 2998 86
all 2999
imp 3000 86
imp 110 3001
imp 2994 3002
all 3003
+ 2876 1
= 3005 114
imp 3006 86
all 3007
imp 3008 86
* 2876 17
+ 3010 1
= 3011 150
imp 3012 86
all 3013
imp 3014 86
imp 110 3015
imp 3009 3016
all 3017
all 3018
spec 159 640 899
spec 3019 640 3020
spec 3004 6 3021
spec 2990 1 3022
spec 94 640 899
mp 2979 3023 3024
mp 188 3025 899
mp 2943 2975 3026
mp 2910 2937 3027
= 651 651
spec 2904 17 899
refl 651
law 3031
mp 3029 3030 3032
intro 3033
mp 2906 3028 3034
mp 2786 2901 3035
mp 2740 2780 3036
= 651 648
= 2731 1
imp 3039 2755
spec 112 651 899
spec 3040 648 3041
= 1 2722
refl 648
law 3044
subst 3043 648 260 899 3045
subst 3039 260 648 3046 899
mp 3038 3042 3047
mp 2736 3037 3048
mp 2728 2729 3049
intro 3050
imp 206 86
spec 531 1 899
spec 530 5 3053
mp 3052 3054 899
mp 188 3051 3055
intro 3056
dne 3057
intro 3058
intro 3059
intro 3060
gen 3061
gen 3062
gen 3063
gen 3064
gen 3065
gen 3066
mp 661 2720 3067
intro 3068
= 583 129
imp 3070 86
imp 550 3071
imp 3072 86
imp 3073 86
all 3074
imp 3075 86
imp 3076 86
all 3077
imp 3078 86
imp 222 3079
spec 595 5 899
spec 3080 1 3081
spec 1678 1 1679
spec 99 1 899
mp 99 3083 3084
subst 193 0 1 899 1684
mp 193 899 3086
intro 3087
mp 1676 3085 3088
mp 222 3082 3089
imp 1937 86
imp 835 193
imp 681 86
all 3093
imp 3094 86
imp 841 3095
imp 3096 86
imp 3092 3097
imp 3098 86
imp 3099 86
all 3100
imp 3101 86
spec 3100 5 899
imp 613 2120
imp 681 2031
all 3105
imp 2130 2057
all 3107
all 3108
spec 624 114 899
spec 3109 17 3110
spec 3106 5 3111
spec 3104 1 3112
mp 587 3113 899
mp 620 3103 3114
intro 3115
mp 3102 899 3116
intro 3117
gen 3118
mp 589 899 3119
intro 3120
dne 3121
mp 3091 899 3122
intro 3123
gen 3124
mp 592 3090 3125
intro 3126
dne 3127
mp 637 899 3128
intro 3129
= 0 0
imp 193 3131
+ 885 1
= 3133 17
imp 3134 86
imp 529 3135
imp 3136 86
imp 3137 86
all 3138
imp 3139 86
imp 222 3140
imp 3141 86
imp 3132 3142
imp 3143 86
spec 635 0 899
intro 1684
mp 3132 899 3146
imp 222 1676
spec 191 0 899
spec 3148 1 3149
mp 222 3150 899
subst 471 1 0 899 1722
mp 1675 3151 3152
intro 3153
dne 3154
intro 3155
mp 3141 3147 3156
intro 3157
mp 3144 3145 3158
intro 3159
mp 637 899 3160
intro 3161
mp 194 3130 3162
intro 3163
dne 3164
gen 3165
gen 3166
mp 639 3069 3167
intro 3168
spec 3148 17 3149
= 218 170
imp 3171 86
all 3172
imp 3173 86
imp 188 222
imp 3174 3175
spec 2441 195 2442
spec 3176 17 3177
spec 2445 1 2446
mp 99 3179 3084
mp 562 3178 3180
mp 550 899 899
intro 3182
intro 3183
mp 586 899 3184
intro 3185
dne 3186
mp 550 3181 3187
mp 603 3170 3188
refl 17
law 3190
subst 695 17 0 899 3191
mp 2140 3189 3192
intro 3193
dne 3194
intro 3195
mp 599 899 3196
spec 614 1 899
mp 587 3198 899
intro 3199
intro 3200
mp 617 3197 3201
intro 3202
intro 3203
gen 3204
gen 3205
gen 3206
gen 3207
mp 625 3169 3208
intro 3209
spec 557 1 899
mp 222 3211 899
imp 1931 86
all 3213
imp 3214 86
imp 1944 86
all 3216
imp 3217 86
subst 722 5 195 899 1826
= 7 170
imp 3220 86
all 3221
imp 3222 86
+ 2523 5
= 3224 129
imp 3225 86
all 3226
imp 3227 86
imp 3228 86
imp 3223 3229
imp 3230 86
imp 3231 86
all 3232
spec 581 1 899
spec 580 17 3234
= 7 640
imp 3236 86
all 3237
imp 3238 86
+ 2535 1
= 3240 260
imp 3241 86
imp 3239 3242
imp 3243 86
imp 3244 86
all 3245
imp 3246 86
imp 3247 86
all 3248
imp 3249 86
= 7 642
imp 3251 86
all 3252
imp 3253 86
+ 647 1
= 3255 811
imp 3256 86
imp 3254 3257
imp 3258 86
imp 3259 86
all 3260
imp 3261 86
imp 3262 86
all 3263
imp 3264 86
spec 3263 1 899
= 171 564
imp 3267 86
all 3268
imp 3269 86
imp 3270 3226
imp 3271 86
spec 3245 5 899
mp 3270 899 899
mp 3225 3274 899
intro 3275
mp 3272 3273 3276
intro 3277
mp 3247 3266 3278
intro 3279
mp 3265 899 3280
intro 3281
gen 3282
mp 3227 899 3283
intro 3284
dne 3285
intro 3286
mp 3228 899 899
intro 3288
intro 3289
mp 3230 899 3290
intro 3291
dne 3292
mp 3228 3287 3293
intro 3294
mp 3223 899 899
intro 3296
intro 3297
mp 3230 899 3298
intro 3299
dne 3300
mp 3223 3295 3301
intro 3302
mp 3231 3303 899
mp 3250 899 3304
intro 3305
gen 3306
mp 3233 3235 3307
intro 3308
dne 3309
subst 3218 195 5 3219 3310
mp 3215 899 3311
intro 3312
gen 3313
mp 198 3212 3314
intro 3315
dne 3316
intro 3317
gen 3318
gen 3319
mp 596 3210 3320
intro 3321
= 570 170
imp 3323 86
all 3324
imp 3325 86
imp 3326 86
imp 568 3327
imp 3328 86
imp 3329 86
all 3330
imp 3331 86
imp 580 3332
all 3333
= 3224 0
imp 3335 86
all 3336
imp 3337 86
imp 3338 86
imp 3223 3339
imp 3340 86
imp 3341 86
all 3342
imp 3343 86
ind 580
+ 55 0
= 3346 0
imp 3347 86
all 3348
imp 3349 86
imp 3350 86
imp 562 3351
imp 3352 86
spec 3342 0 899
spec 562 1 899
mp 562 899 3355
* 195 0
+ 3357 0
= 3358 0
spec 3348 0 899
* 6 0
+ 3361 0
= 3362 1
mul0 195
law 3364
add0 3357
law 3366
subst 3363 3357 0 3365 3367
mp 3359 3360 3368
intro 3369
mp 3350 3356 3370
intro 3371
mp 3353 3354 3372
intro 3373
mp 3344 3345 3374
+ 650 5
= 3376 564
imp 3377 86
all 3378
imp 3379 86
imp 3380 86
imp 3239 3381
imp 3382 86
imp 3383 86
all 3384
imp 3385 86
mp 574 899 899
intro 3387
intro 3388
mp 576 899 3389
intro 3390
dne 3391
* 642 1
+ 3393 5
= 3394 640
imp 3395 86
all 3396
imp 3397 86
imp 3398 86
imp 3254 3399
imp 3400 86
imp 3401 86
all 3402
imp 3403 86
= 6 564
imp 3405 86
s 170
+ 3407 1
= 3408 640
imp 3409 86
all 3410
imp 3411 86
+ 650 170
= 3413 564
imp 3414 86
all 3415
imp 3416 86
imp 3417 86
imp 3412 3418
imp 3419 86
spec 3402 6 899
= 171 640
imp 3422 86
all 3423
imp 3424 86
= 170 1
imp 3426 86
s 564
+ 3428 1
= 3429 5
imp 3430 86
all 3431
imp 3432 86
imp 3427 3433
imp 2668 3434
spec 212 6 899
spec 3435 564 3436
mp 3425 3437 899
mp 3406 3438 899
mp 3412 899 3439
+ 569 6
= 3441 170
spec 3415 1 899
+ 647 170
= 3444 1
s 570
+ 647 17
s 3447
= 3448 195
refl 3446
law 3450
subst 3449 570 17 899 3451
addS 569 5
law 3453
subst 3445 3446 170 3452 3454
mp 3442 3443 3455
intro 3456
mp 3417 3440 3457
intro 3458
mp 3420 3421 3459
intro 3460
mp 3404 899 3461
intro 3462
+ 650 0
= 3464 564
imp 3465 86
all 3466
imp 3467 86
imp 3468 86
imp 2432 3469
imp 3470 86
spec 3402 0 899
spec 562 114 899
mp 2432 899 3473
* 564 195
+ 3475 0
= 3476 170
spec 3466 195 899
+ 2960 0
= 3479 1
+ 569 564
= 2803 1
+ 61 1
+ 61 170
= 3483 3484
= 1 640
= 1 170
refl 6
law 3488
subst 3487 6 564 899 3489
refl 564
law 3491
subst 3486 564 6 3490 3492
+ 55 6
refl 3494
law 3495
subst 3485 6 564 3493 3496
subst 3482 3441 170 3455 3497
mulS 564 1
law 3499
add0 3475
law 3501
subst 3480 3475 3481 3500 3502
subst 3480 3481 170 3498 3503
mp 3477 3478 3504
intro 3505
mp 3468 3474 3506
intro 3507
mp 3471 3472 3508
intro 3509
mp 3404 899 3510
intro 3511
mp 3406 3463 3512
intro 3513
dne 3514
mp 3404 899 3515
intro 3516
gen 3517
mp 573 3392 3518
intro 3519
dne 3520
intro 3521
mp 568 899 899
intro 3523
intro 3524
mp 576 899 3525
intro 3526
dne 3527
mp 568 3522 3528
mp 3386 899 3529
intro 3530
gen 3531
mp 579 899 3532
intro 3533
dne 3534
intro 3535
gen 3536
mp 3334 3375 3537
gen 3538
mp 582 3322 3539
intro 3540
gen 3180
mp 563 3541 3542
intro 3543
spec 200 1 899
mp 194 3545 3154
intro 3546
gen 3547
mp 558 3544 3548
intro 3549
= 8 114
imp 3551 86
all 3552
imp 3553 86
imp 3554 683
imp 123 3555
spec 216 5 899
spec 3556 1 3557
+ 5 129
= 662 3559
imp 3560 86
all 3561
imp 3562 86
imp 3563 123
imp 385 3564
+ 5 260
= 171 3566
imp 3567 86
all 3568
imp 3569 86
imp 3570 110
imp 1374 3571
all 3572
spec 541 17 899
spec 3573 5 3574
spec 3565 1 3575
mp 402 3576 899
= 115 533
imp 3578 86
all 3579
imp 3580 86
= 662 129
imp 3582 86
all 3583
imp 3584 86
= 130 5
imp 3586 86
all 3587
imp 3588 86
imp 3589 2668
imp 3585 3590
= 641 17
imp 3592 86
all 3593
imp 3594 86
imp 110 2436
imp 3595 3596
all 3597
spec 127 6 899
spec 3598 17 3599
spec 3591 42 3600
mp 546 3601 899
spec 3579 1 899
spec 995 1 996
mp 959 3603 3604
intro 3605
mp 3581 3602 3606
mp 537 3577 3607
mp 110 3558 3608
= 7 480
imp 3610 86
all 3611
imp 3612 86
= 171 3559
imp 3614 86
all 3615
imp 3616 86
imp 3617 110
imp 378 3618
spec 3573 1 3574
spec 3619 5 3620
+ 17 359
= 3622 1065
imp 3623 86
all 3624
imp 3625 86
imp 3626 86
all 3627
imp 3628 86
imp 385 3629
= 1575 1793
imp 3631 86
all 3632
imp 3633 86
imp 3634 86
all 3635
imp 3636 86
imp 1374 3637
all 3638
spec 414 17 899
spec 3639 5 3640
spec 3630 1 3641
mp 402 3642 899
mp 411 3621 3643
= 115 480
imp 3645 86
all 3646
imp 3647 86
imp 3589 188
imp 845 3649
= 662 17
imp 3651 86
all 3652
imp 3653 86
imp 110 2668
imp 3654 3655
all 3656
spec 127 195 899
spec 3657 17 3658
spec 3650 934 3659
mp 550 3660 899
= 18 934
spec 3646 5 899
spec 995 5 996
mp 3662 3663 3664
intro 3665
mp 3648 3661 3666
mp 3613 3644 3667
mp 206 3609 3668
intro 3669
intro 3670
intro 3671
gen 3672
gen 3673
gen 3674
mp 556 3550 3675
intro 3676
= 171 17
imp 3678 86
all 3679
imp 3680 86
spec 183 5 899
+ 533 1
= 3683 17
imp 3684 86
all 3685
imp 3686 86
= 662 478
imp 3688 86
all 3689
imp 3690 86
+ 478 1
= 3692 5
imp 3693 86
all 3694
imp 3695 86
imp 3696 2668
imp 3691 3697
spec 3598 42 3599
spec 3698 5 3699
mp 537 3700 899
imp 188 3696
imp 378 3702
+ 17 260
+ 3704 1
= 3705 5
imp 3706 86
all 3707
imp 3708 86
imp 188 3709
imp 1374 3710
all 3711
spec 524 17 899
spec 3712 1 3713
spec 3703 5 3714
mp 411 3715 3643
imp 123 86
imp 3717 550
spec 531 5 899
spec 3718 1 3719
mp 202 3720 899
mp 529 3716 3721
mp 3687 3701 3722
mp 3681 3682 3723
intro 3724
dne 3725
intro 3726
intro 3727
gen 3728
gen 3729
gen 3730
mp 542 3677 3731
intro 3732
imp 471 86
spec 212 1 899
spec 211 5 3735
imp 3717 3554
spec 208 5 899
spec 3737 1 3738
mp 202 3739 899
mp 206 3736 3740
imp 683 123
spec 112 5 899
spec 3742 1 3743
subst 471 1 5 899 1722
mp 106 3744 3745
mp 110 899 3746
intro 3747
mp 3734 3741 3748
intro 3749
gen 3750
gen 3751
mp 532 3733 3752
intro 3753
= 25 170
imp 3755 86
all 3756
imp 3757 86
= 115 564
imp 3759 86
all 3760
imp 3761 86
imp 2668 123
imp 3762 3763
= 130 17
imp 3765 86
all 3766
imp 3767 86
imp 110 3589
imp 3768 3769
all 3770
spec 127 5 899
spec 3771 6 3772
spec 3764 1 3773
spec 104 5 899
mp 3758 3774 3775
mp 188 3776 899
= 1343 17
imp 3778 86
all 3779
imp 3780 86
= 161 17
imp 3782 86
all 3783
imp 3784 86
= 1343 137
imp 3786 86
all 3787
imp 3788 86
+ 457 1
= 3790 135
imp 3791 86
all 3792
imp 3793 86
= 136 5
imp 3795 86
all 3796
imp 3797 86
= 3790 5
imp 3799 86
all 3800
imp 3801 86
imp 3798 3802
imp 3794 3803
+ 1103 1
= 3805 17
imp 3806 86
all 3807
imp 3808 86
= 3805 5
imp 3810 86
all 3811
imp 3812 86
imp 110 3813
imp 3809 3814
all 3815
spec 127 480 899
spec 3816 25 3817
spec 3804 5 3818
= 115 114
imp 3820 86
all 3821
imp 3822 86
= 130 129
imp 3824 86
all 3825
imp 3826 86
= 2481 5
imp 3828 86
all 3829
imp 3830 86
+ 129 5
= 3790 3832
imp 3833 86
all 3834
imp 3835 86
imp 3831 3836
imp 3827 3837
= 2481 260
imp 3839 86
all 3840
imp 3841 86
+ 260 17
+ 3843 1
+ 260 5
= 3844 3845
imp 3846 86
all 3847
imp 3848 86
imp 110 3849
imp 3842 3850
all 3851
= 2486 114
imp 3853 86
all 3854
imp 3855 86
+ 811 17
+ 3857 1
= 3858 137
imp 3859 86
all 3860
imp 3861 86
imp 110 3862
imp 3856 3863
all 3864
all 3865
spec 146 17 899
spec 3866 17 3867
spec 3852 114 3868
spec 3838 1 3869
spec 94 17 899
mp 3823 3870 3871
= 394 5
imp 3873 86
all 3874
imp 3875 86
= 361 5
imp 3877 86
all 3878
imp 3879 86
imp 194 3831
imp 3880 3881
spec 236 114 899
spec 3882 1 3883
+ 135 361
= 360 3885
imp 3886 86
all 3887
imp 3888 86
imp 3889 86
all 3890
imp 3891 86
imp 3892 3876
imp 3876 3892
imp 3894 86
imp 3893 3895
+ 3843 814
= 813 3897
imp 3898 86
all 3899
imp 3900 86
imp 3901 86
all 3902
imp 3903 86
imp 3904 3880
imp 3880 3904
imp 3906 86
imp 3905 3907
imp 3908 86
+ 499 1165
= 1583 3910
imp 3911 86
all 3912
imp 3913 86
imp 3914 86
all 3915
imp 3916 86
= 814 5
imp 3918 86
all 3919
imp 3920 86
imp 3917 3921
imp 3921 3917
imp 3923 86
imp 3922 3924
imp 3925 86
all 3926
spec 514 114 899
spec 3927 17 3928
spec 3909 1 3929
mp 3893 899 899
intro 3931
intro 3932
mp 3896 3930 3933
intro 3934
dne 3935
= 1 137
refl 25
law 3938
subst 3937 25 5 899 3939
subst 1413 5 25 3940 899
mp 3892 3936 3941
mp 3876 3884 3942
mp 194 3943 899
mp 3589 3872 3944
mp 3789 3819 3945
= 137 1
imp 3947 3798
spec 112 25 899
spec 3948 5 3949
mp 107 3950 899
mp 3785 3946 3951
intro 3952
imp 2436 2265
spec 191 17 899
spec 3954 5 3955
mp 3654 3956 899
= 1857 1
= 1857 115
refl 1846
law 3960
subst 3959 0 1 3152 3961
subst 3958 25 5 899 3962
= 1 1857
subst 3964 1846 17 1848 3961
subst 2225 1846 5 3963 3965
mp 37 3957 3966
intro 3967
mp 194 3953 3968
mp 3781 899 3969
intro 3970
gen 3971
mp 109 3777 3972
intro 3973
dne 3974
intro 3975
intro 3976
gen 3977
gen 3978
gen 3979
mp 525 3754 3980
intro 3981
+ 0 394
= 403 3983
imp 3984 86
all 3985
imp 3986 86
imp 3987 86
all 3988
imp 3989 86
+ 0 361
= 3622 3991
imp 3992 86
all 3993
imp 3994 86
imp 3995 86
all 3996
imp 3997 86
imp 3998 3876
spec 357 17 899
spec 3999 1 4000
+ 499 392
+ 1857 394
= 4002 4003
imp 4004 86
all 4005
imp 4006 86
imp 4007 86
all 4008
imp 4009 86
+ 480 359
+ 1846 361
= 4011 4012
imp 4013 86
all 4014
imp 4015 86
imp 4016 86
all 4017
imp 4018 86
= 370 3991
imp 4020 86
all 4021
imp 4022 86
imp 4023 86
all 4024
imp 4025 86
imp 4019 4026
+ 478 812
+ 480 814
= 4028 4029
imp 4030 86
all 4031
imp 4032 86
imp 4033 86
all 4034
imp 4035 86
= 1527 1793
imp 4037 86
all 4038
imp 4039 86
imp 4040 86
all 4041
imp 4042 86
imp 4036 4043
all 4044
+ 478 1163
+ 480 1165
= 4046 4047
imp 4048 86
all 4049
imp 4050 86
imp 4051 86
all 4052
imp 4053 86
= 1375 1591
imp 4055 86
all 4056
imp 4057 86
imp 4058 86
all 4059
imp 4060 86
imp 4054 4061
all 4062
all 4063
spec 492 17 899
spec 4064 1 4065
spec 4045 0 4066
spec 4027 5 4067
+ 129 114
+ 4069 359
= 4070 371
imp 4071 86
all 4072
imp 4073 86
imp 4074 86
all 4075
imp 4076 86
= 1 1846
add0 5
law 4079
refl 1037
law 4081
subst 4078 1037 5 4080 4082
refl 8
law 4084
spec 3630 8 3641
mp 507 4086 899
subst 3629 8 8 4085 4087
subst 4077 5 1037 4083 4088
mp 4010 4068 4089
mp 3990 4001 4090
intro 4091
mp 508 899 4092
= 4002 404
imp 4094 86
all 4095
imp 4096 86
imp 4097 86
all 4098
imp 4099 86
+ 4069 361
= 3622 4101
imp 4102 86
all 4103
imp 4104 86
imp 4105 86
all 4106
imp 4107 86
imp 4077 4108
spec 3639 8 3640
spec 4109 5 4110
+ 129 0
+ 4112 361
= 3622 4113
imp 4114 86
all 4115
imp 4116 86
imp 4117 86
all 4118
imp 4119 86
imp 4026 4019
imp 4043 4036
all 4122
imp 4061 4054
all 4124
all 4125
spec 497 17 899
spec 4126 1 4127
spec 4123 0 4128
spec 4121 5 4129
imp 3876 3998
spec 427 17 899
spec 4131 1 4132
mp 336 4133 899
mp 3990 4130 4134
subst 4120 8 8 4085 4135
subst 4077 1037 5 4080 4136
mp 4100 4111 4137
intro 4138
mp 509 4093 4139
intro 4140
gen 4141
gen 4142
gen 4143
mp 515 3982 4144
intro 4145
+ 114 260
+ 4147 812
+ 452 814
= 4148 4149
imp 4150 86
all 4151
imp 4152 86
imp 4153 86
all 4154
imp 4155 86
+ 129 811
+ 4157 1163
+ 457 1165
= 4158 4159
imp 4160 86
all 4161
imp 4162 86
imp 4163 86
all 4164
imp 4165 86
* 811 17
+ 4147 4167
= 4168 4149
imp 4169 86
all 4170
imp 4171 86
spec 4164 5 899
spec 4170 1 899
= 4168 1
+ 17 360
+ 260 4167
+ 114 4177
= 4178 1
+ 17 362
+ 114 1527
= 4181 1
+ 2697 480
+ 452 812
= 1 4184
= 4184 1
+ 480 2697
* 5 811
+ 452 4188
= 4189 1
+ 2697 114
+ 17 4191
+ 4188 1
+ 114 4193
+ 4188 115
= 4194 4195
+ 129 8
+ 5 130
= 4197 4198
all 4199
spec 34 17 899
spec 4200 2697 4201
spec 4196 114 4202
+ 114 2697
+ 17 4204
+ 129 4188
+ 114 4206
= 4207 115
= 130 2622
spec 15 114 899
spec 4209 2697 4210
refl 4205
law 4212
subst 4208 4204 4191 4211 4213
+ 114 130
= 1343 4215
+ 3832 1
= 4217 4197
all 4218
spec 23 17 899
spec 4219 114 4220
spec 4216 2697 4221
subst 4190 4205 4192 4214 4222
subst 4190 4192 4183 4203 4223
= 4184 1343
* 1 811
= 814 4226
spec 63 260 899
spec 4227 1 4228
refl 481
law 4230
subst 4225 361 2697 4229 4231
subst 4186 4187 4183 4224 4232
subst 4185 481 4183 4233 4231
= 4181 115
= 1527 1
= 1527 130
refl 362
law 4238
subst 4237 361 2697 4229 4239
subst 4236 4204 4191 4211 4240
refl 4180
law 4242
subst 4235 362 4191 4241 4243
subst 4182 4192 4183 4203 4244
subst 4182 4183 481 4234 4245
= 4178 115
refl 4176
law 4248
subst 4247 360 362 899 4249
subst 4179 4180 481 4246 4250
* 5 260
+ 4252 478
= 1 4178
+ 4252 129
+ 17 4255
* 17 811
+ 4257 1
+ 114 4258
+ 4257 115
= 4259 4260
spec 4200 4252 4201
spec 4261 129 4262
= 4177 1
+ 129 4252
= 2481 2625
spec 15 129 899
spec 4266 4252 4267
= 4177 2481
spec 4227 5 4228
refl 360
law 4271
subst 4269 359 4252 4270 4272
subst 4264 4265 4255 4268 4273
subst 4247 360 4255 4274 4249
subst 4179 4256 4253 4263 4275
subst 4254 4176 4253 4276 4249
+ 478 4252
+ 4147 4257
= 4279 1
+ 17 4265
+ 260 4257
+ 114 4282
= 4283 115
refl 4281
law 4285
subst 4284 4265 4255 4268 4286
+ 4147 1
+ 114 2481
= 4288 4289
spec 4219 129 4220
spec 4290 4252 4291
subst 4280 4281 4256 4287 4292
subst 4280 4256 4253 4263 4293
= 4168 4288
refl 479
law 4296
subst 4295 359 4252 4270 4297
subst 4175 4278 4253 4294 4298
subst 4175 4253 4176 4277 4299
subst 4175 4176 481 4251 4300
mp 482 4174 4301
intro 4302
mp 4172 4173 4303
intro 4304
mp 4166 899 4305
intro 4306
gen 4307
mp 365 899 4308
intro 4309
dne 4310
mp 4156 899 4311
intro 4312
gen 4313
mp 368 899 4314
intro 4315
dne 4316
intro 4317
gen 4318
gen 4319
gen 4320
gen 4321
mp 498 4146 4322
intro 4323
= 4177 815
imp 4325 86
all 4326
imp 4327 86
spec 1540 5 899
spec 4326 1 899
= 4176 4180
+ 1 4177
+ 1 1527
= 4332 4333
= 4177 1527
imp 4334 4335
* 1161 114
+ 811 4337
+ 1 4338
= 4339 13
= 4338 5
imp 4340 4341
all 4342
spec 46 360 899
spec 4343 362 4344
spec 4336 17 4345
= 1 4181
subst 4347 4180 4183 4245 4243
subst 4186 4183 4180 4348 4233
subst 4175 481 4180 4349 899
= 1 4168
subst 4351 479 4253 4299 4297
subst 4179 4253 479 4352 4276
subst 4179 479 4180 4350 4353
mp 4331 4346 4354
mp 363 4330 4355
intro 4356
mp 4328 4329 4357
intro 4358
mp 1542 899 4359
intro 4360
gen 4361
mp 484 899 4362
intro 4363
dne 4364
mp 822 899 4365
intro 4366
gen 4367
mp 487 899 4368
intro 4369
dne 4370
intro 4371
gen 4372
gen 4373
gen 4374
gen 4375
mp 493 4324 4376
intro 4377
= 67 452
imp 4379 86
all 4380
imp 4381 86
imp 461 272
imp 264 4383
all 4384
imp 4385 86
imp 4382 4386
imp 4387 86
imp 4388 86
imp 255 4389
imp 4390 86
= 67 260
imp 4392 86
all 4393
imp 4394 86
= 67 457
imp 4396 86
all 4397
imp 4398 86
= 56 811
imp 4400 86
all 4401
imp 4402 86
= 56 1103
imp 4404 86
all 4405
imp 4406 86
imp 4407 272
imp 4403 4408
all 4409
imp 4410 86
imp 4399 4411
imp 4412 86
imp 4413 86
imp 4395 4414
imp 4415 86
imp 4407 247
imp 4403 4417
all 4418
imp 4419 86
imp 461 4420
imp 4421 86
imp 4422 86
imp 264 4423
imp 4424 86
imp 4425 106
imp 4416 4426
= 67 811
imp 4428 86
all 4429
imp 4430 86
= 67 1103
imp 4432 86
all 4433
imp 4434 86
= 56 1161
imp 4436 86
all 4437
imp 4438 86
= 56 1162
imp 4440 86
all 4441
imp 4442 86
imp 4443 272
imp 4439 4444
all 4445
imp 4446 86
imp 4435 4447
imp 4448 86
imp 4449 86
imp 4431 4450
imp 4451 86
imp 4443 247
imp 4439 4453
all 4454
imp 4455 86
imp 4407 4456
imp 4457 86
imp 4458 86
imp 4403 4459
imp 4460 86
imp 4461 106
imp 4452 4462
all 4463
= 67 1161
imp 4465 86
all 4466
imp 4467 86
= 56 1222
imp 4469 86
all 4470
imp 4471 86
imp 4472 273
all 4473
imp 4474 86
imp 259 4475
imp 4476 86
imp 4477 86
imp 4468 4478
imp 4479 86
imp 4472 282
all 4481
imp 4482 86
imp 272 4483
imp 4484 86
imp 4485 86
imp 4439 4486
imp 4487 86
imp 4488 106
imp 4480 4489
all 4490
all 4491
spec 295 114 899
spec 4492 480 4493
spec 4464 1 4494
spec 4427 5 4495
mp 470 4496 899
imp 264 272
imp 461 4498
all 4499
imp 4500 86
imp 255 4501
imp 4502 86
imp 4503 86
imp 4382 4504
imp 4505 86
imp 4403 247
imp 4407 4507
all 4508
imp 4509 86
imp 264 4510
imp 4511 86
imp 4512 86
imp 461 4513
imp 4514 86
imp 4515 4425
imp 4443 297
all 4517
imp 4518 86
imp 247 4519
imp 4520 86
imp 4521 86
imp 4407 4522
imp 4523 86
imp 272 4453
all 4525
imp 4526 86
imp 4407 4527
imp 4528 86
imp 4529 86
imp 247 4530
imp 4531 86
imp 4524 4532
all 4533
spec 316 480 899
spec 4534 114 4535
spec 4516 5 4536
imp 268 4498
all 4538
imp 4539 86
imp 255 4540
imp 4541 86
imp 4542 86
imp 259 4543
imp 4544 86
+ 457 361
= 360 4546
imp 4547 86
all 4548
imp 4549 86
imp 4550 86
all 4551
imp 4552 86
+ 1103 814
= 813 4554
imp 4555 86
all 4556
imp 4557 86
imp 4558 86
all 4559
imp 4560 86
imp 264 4507
all 4562
imp 4563 86
imp 264 4564
imp 4565 86
imp 4566 86
imp 268 4567
imp 4568 86
imp 4569 4515
imp 4561 4570
= 1428 1591
imp 4572 86
all 4573
imp 4574 86
imp 4575 86
all 4576
imp 4577 86
imp 4439 247
imp 4403 4579
all 4580
imp 4581 86
imp 4403 4582
imp 4583 86
imp 4584 86
imp 264 4585
imp 4586 86
imp 272 4579
all 4588
imp 4589 86
imp 4403 4590
imp 4591 86
imp 4592 86
imp 247 4593
imp 4594 86
imp 4587 4595
imp 4578 4596
all 4597
+ 129 1224
= 4599 1439
imp 4600 86
all 4601
imp 4602 86
imp 4603 86
all 4604
imp 4605 86
imp 4472 247
imp 268 4607
all 4608
imp 4609 86
imp 4439 4610
imp 4611 86
imp 4612 86
imp 272 4613
imp 4614 86
imp 272 4607
all 4616
imp 4617 86
imp 4439 4618
imp 4619 86
imp 4620 86
imp 247 4621
imp 4622 86
imp 4615 4623
imp 4606 4624
all 4625
all 4626
spec 450 114 899
spec 4627 17 4628
spec 4598 480 4629
spec 4571 5 4630
+ 452 394
= 1332 4632
imp 4633 86
all 4634
imp 4635 86
spec 4551 51 899
= 1327 1326
spec 4634 0 899
= 1332 1
= 1 1319
subst 4641 1326 480 1350 1348
subst 4640 480 1326 4642 1338
mp 4638 4639 4643
intro 4644
mp 4636 4637 4645
intro 4646
mp 4553 4631 4647
imp 4403 429
all 4649
imp 4650 86
imp 268 4651
imp 4652 86
imp 4653 86
imp 264 4654
imp 4655 86
imp 4656 4569
imp 4439 297
all 4658
imp 4659 86
imp 247 4660
imp 4661 86
imp 4662 86
imp 4403 4663
imp 4664 86
imp 4665 4595
all 4666
spec 316 114 899
spec 4667 17 4668
spec 4657 5 4669
mp 281 4670 899
mp 4545 4648 4671
mp 4506 4537 4672
mp 4391 4497 4673
intro 4674
intro 4675
gen 4676
gen 4677
gen 4678
gen 4679
mp 477 4378 4680
intro 4681
+ 114 66
+ 0 67
= 4683 4684
imp 4685 86
all 4686
imp 4687 86
imp 4688 86
all 4689
imp 4690 86
spec 357 1 899
spec 356 5 4692
+ 129 66
= 4694 4684
imp 4695 86
all 4696
imp 4697 86
imp 4698 86
all 4699
imp 4700 86
+ 129 67
= 4683 4702
imp 4703 86
all 4704
imp 4705 86
imp 4706 86
all 4707
imp 4708 86
+ 129 150
+ 260 324
= 4710 4711
imp 4712 86
all 4713
imp 4714 86
imp 4715 86
all 4716
imp 4717 86
+ 260 150
= 4719 748
imp 4720 86
all 4721
imp 4722 86
imp 4723 86
all 4724
imp 4725 86
= 4710 748
imp 4727 86
all 4728
imp 4729 86
imp 4730 86
all 4731
imp 4732 86
imp 4726 4733
imp 4718 4734
+ 260 392
= 4736 404
imp 4737 86
all 4738
imp 4739 86
imp 4740 86
all 4741
imp 4742 86
= 4736 395
imp 4744 86
all 4745
imp 4746 86
imp 4747 86
all 4748
imp 4749 86
imp 402 4750
imp 4743 4751
all 4752
spec 390 1 899
spec 389 5 4754
spec 4753 17 4755
spec 4735 0 4756
+ 114 67
= 4694 4758
imp 4759 86
all 4760
imp 4761 86
imp 4762 86
all 4763
imp 4764 86
= 347 4711
imp 4766 86
all 4767
imp 4768 86
imp 4769 86
all 4770
imp 4771 86
imp 4726 4772
spec 414 1 899
spec 413 17 4774
spec 4773 5 4775
imp 1413 4726
imp 4395 4777
= 324 811
imp 4779 86
all 4780
imp 4781 86
imp 1590 402
imp 4782 4783
all 4784
spec 424 1 899
spec 423 114 4786
spec 4785 17 4787
spec 4778 5 4788
mp 434 899 899
intro 4790
intro 4791
mp 436 899 4792
intro 4793
dne 4794
mp 268 899 899
intro 4796
intro 4797
mp 433 4795 4798
intro 4799
dne 4800
mp 268 4789 4801
mp 369 4802 899
mp 4765 4776 4803
mp 4709 4757 4804
spec 427 1 899
spec 426 17 4806
mp 272 899 899
intro 4808
intro 4809
mp 436 899 4810
intro 4811
dne 4812
mp 272 4807 4813
mp 4701 4805 4814
mp 4691 4693 4815
mp 247 899 4816
mp 268 899 4801
imp 4403 272
imp 264 4819
all 4820
imp 4821 86
imp 4395 4822
imp 4823 86
imp 4824 86
imp 255 4825
mp 4824 899 899
intro 4827
intro 4828
mp 4826 899 4829
intro 4830
dne 4831
mp 4821 899 899
intro 4833
intro 4834
mp 4823 4832 4835
intro 4836
dne 4837
spec 4820 1 4838
+ 260 66
= 4840 4684
imp 4841 86
all 4842
imp 4843 86
imp 4844 86
all 4845
imp 4846 86
spec 356 114 4692
= 4840 4702
imp 4849 86
all 4850
imp 4851 86
imp 4852 86
all 4853
imp 4854 86
+ 811 150
= 4856 4711
imp 4857 86
all 4858
imp 4859 86
imp 4860 86
all 4861
imp 4862 86
= 4856 748
imp 4864 86
all 4865
imp 4866 86
imp 4867 86
all 4868
imp 4869 86
imp 4726 4870
imp 4863 4871
+ 1161 392
= 4873 404
imp 4874 86
all 4875
imp 4876 86
imp 4877 86
all 4878
imp 4879 86
= 4873 395
imp 4881 86
all 4882
imp 4883 86
imp 4884 86
all 4885
imp 4886 86
imp 402 4887
imp 4880 4888
all 4889
spec 389 114 4754
spec 4890 17 4891
spec 4872 0 4892
= 4694 1760
imp 4894 86
all 4895
imp 4896 86
imp 4897 86
all 4898
imp 4899 86
spec 4773 114 4775
= 1527 1105
imp 4902 86
all 4903
imp 4904 86
imp 4905 86
all 4906
imp 4907 86
imp 1550 4726
imp 4431 4909
= 324 1161
imp 4911 86
all 4912
imp 4913 86
imp 1399 402
imp 4914 4915
all 4916
spec 423 129 4786
spec 4917 17 4918
spec 4910 114 4919
mp 264 4920 899
imp 1435 1497
spec 1609 114 1610
spec 4922 17 4923
mp 822 4924 899
mp 4908 4921 4925
mp 4900 4901 4926
mp 4855 4893 4927
mp 272 4807 899
mp 4701 4928 4929
mp 4847 4848 4930
mp 268 4839 4931
mp 264 4932 899
intro 4933
intro 4934
gen 4935
mp 439 4818 4936
intro 4937
mp 442 4817 4938
intro 4939
intro 4940
intro 4941
gen 4942
gen 4943
gen 4944
gen 4945
mp 451 4682 4946
intro 4947
= 393 3983
imp 4949 86
all 4950
imp 4951 86
imp 4952 86
all 4953
imp 4954 86
+ 17 1325
= 4956 348
imp 4957 86
all 4958
imp 4959 86
spec 4953 0 899
= 914 4684
spec 4958 1 899
= 4956 1
= 150 1
+ 0 150
= 1 4966
= 4966 1
+ 0 933
spec 3 933 899
= 4966 2
refl 4684
law 4972
subst 4971 67 933 966 4973
subst 4968 4969 933 4970 4974
subst 4967 4684 933 4975 4973
subst 4965 933 4684 4976 966
= 1 150
refl 67
law 4979
subst 4978 67 5 899 4980
subst 683 67 4684 4977 4981
= 4956 25
refl 914
law 4984
subst 4983 913 0 1973 4985
subst 4964 1037 5 4080 4986
subst 4964 5 4684 4982 4987
mp 4962 4963 4988
intro 4989
mp 4960 4961 4990
intro 4991
mp 4955 899 4992
intro 4993
gen 4994
mp 232 899 4995
intro 4996
dne 4997
intro 4998
gen 4999
gen 5000
mp 428 4948 5001
intro 5002
= 1543 1801
imp 5004 86
all 5005
imp 5006 86
imp 5007 86
all 5008
imp 5009 86
+ 811 1224
+ 260 1226
= 5011 5012
imp 5013 86
all 5014
imp 5015 86
imp 5016 86
all 5017
imp 5018 86
* 1161 608
+ 260 5020
= 5021 1801
imp 5022 86
all 5023
imp 5024 86
spec 5017 66 899
* 811 66
+ 129 5027
* 811 67
+ 114 5029
= 5028 5030
spec 5023 67 899
= 5021 1
* 4167 5
+ 129 5034
* 4337 17
+ 260 5036
= 5037 1
* 4167 1
+ 114 5039
* 4337 5
+ 129 5041
= 5042 1
* 1 4257
+ 5044 114
* 1161 150
+ 129 5046
= 1 5047
= 5047 1
+ 114 5044
spec 4209 5044 4210
= 5047 130
= 5046 1
* 811 933
* 1161 941
= 5055 1
* 1 4167
* 5 4337
= 5058 56
* 1 1161
= 1165 5060
spec 63 811 899
spec 5061 17 5062
refl 5057
law 5064
subst 5059 4167 4257 5063 5065
* 4226 17
* 5 1161
* 5068 1
* 5 1165
= 5069 5070
spec 83 1 899
spec 82 811 5072
spec 5071 17 5073
* 814 17
* 1163 114
= 5076 963
spec 5061 1 5062
refl 5075
law 5079
subst 5077 814 4226 5078 5080
= 1 5076
* 1163 1
* 1161 56
= 5083 5084
* 1224 1
* 1222 56
= 5086 5087
all 5088
spec 83 811 899
spec 5089 1 5090
spec 5085 17 5091
subst 5082 5075 5054 5092 5080
subst 5056 5075 5067 5081 5093
subst 5056 5067 5057 5074 5094
subst 5056 5057 5044 5066 5095
= 5046 1165
refl 5029
law 5098
subst 5097 67 933 966 5099
subst 5053 5054 5044 5096 5100
refl 5030
law 5102
subst 5052 5029 5044 5101 5103
subst 5049 5050 5045 5051 5104
subst 5048 5030 5045 5105 5103
= 5042 130
= 5041 1
* 4257 1
* 114 1161
* 5110 5
= 5111 1
* 17 4226
* 114 5068
= 5114 1
* 933 811
* 941 1
* 5 324
= 5117 5118
spec 82 17 5072
spec 5119 811 5120
* 67 811
* 150 1161
= 5123 5060
refl 5122
law 5125
subst 5124 67 933 966 5126
= 1 5123
* 150 1
* 114 56
= 5129 5130
* 392 1
* 129 56
= 5132 5133
all 5134
spec 83 17 899
spec 5135 1 5136
spec 5131 811 5137
subst 5128 5122 5113 5138 5126
subst 5115 5122 5116 5127 5139
subst 5115 5116 5044 5121 5140
* 17 814
* 114 1163
= 5143 324
refl 5142
law 5145
subst 5144 814 4226 5078 5146
* 5110 1
* 114 1165
= 5148 5149
spec 5135 811 5136
spec 5150 1 5151
subst 5112 5142 5113 5147 5152
subst 5112 5113 5044 5141 5153
= 5041 61
refl 5039
law 5156
subst 5155 4167 4257 5063 5157
subst 5108 5109 5044 5154 5158
refl 5040
law 5160
subst 5107 5039 5044 5159 5161
subst 5043 5050 5045 5051 5162
subst 5043 5045 5030 5106 5163
+ 129 61
= 1527 5165
= 1 4337
refl 4167
law 5168
subst 5167 4167 260 899 5169
subst 5166 260 4167 5170 4239
subst 4236 5040 5030 5164 5171
subst 4264 362 5030 5172 899
+ 260 933
= 5037 5174
refl 5035
law 5176
subst 5175 4167 260 899 5177
subst 5038 360 5030 5173 5178
* 5 4257
+ 5180 129
= 1 5037
+ 129 5180
spec 4266 5180 4267
= 5037 2481
= 5036 1
* 4257 5
* 5110 17
= 5188 1
* 17 4188
* 17 1161
* 114 5191
= 5192 1
* 5 17
* 5194 811
* 17 114
* 5196 1
* 17 324
= 5197 5198
all 5131
spec 83 5 899
spec 5200 17 5201
spec 5199 811 5202
* 66 811
* 608 1161
= 5205 5060
spec 964 5 965
refl 5204
law 5208
subst 5206 66 5194 5207 5209
= 1 5205
* 608 1
* 114 67
= 5212 5213
spec 5135 5 5136
spec 5214 811 5215
subst 5211 5204 5190 5216 5209
subst 5193 5204 5195 5210 5217
subst 5193 5195 5180 5203 5218
* 17 812
* 1161 17
* 114 5221
= 5222 324
spec 5061 5 5062
refl 5220
law 5225
subst 5223 812 4188 5224 5226
spec 5150 5 5151
subst 5189 5220 5190 5227 5228
subst 5189 5190 5180 5219 5229
= 5036 933
refl 5034
law 5232
subst 5231 4167 4257 5063 5233
subst 5186 5187 5180 5230 5234
subst 5185 5034 5180 5235 5177
subst 5038 5183 5181 5184 5236
subst 5182 5035 5181 5237 5177
= 5021 2481
= 5020 1
* 811 5194
* 1161 5196
= 5242 1
* 5 4167
* 17 4337
= 5245 67
refl 5244
law 5247
subst 5246 4167 4257 5063 5248
* 4188 17
* 5191 1
* 17 1165
= 5251 5252
spec 5200 811 5201
spec 5253 17 5254
* 812 17
* 5221 114
= 5257 963
refl 5256
law 5259
subst 5258 812 4188 5224 5260
= 1 5257
* 5221 1
* 1161 67
= 5263 5264
spec 5089 5 5090
spec 5265 17 5266
subst 5262 5256 5241 5267 5260
subst 5243 5256 5250 5261 5268
subst 5243 5250 5244 5255 5269
subst 5243 5244 5180 5249 5270
= 5020 1165
refl 5027
law 5273
subst 5272 66 5194 5207 5274
subst 5240 5241 5180 5271 5275
refl 5028
law 5277
subst 5239 5027 5180 5276 5278
subst 5033 5183 5181 5184 5279
subst 5033 5181 5035 5238 5280
subst 5033 5035 5030 5179 5281
mp 5031 5032 5282
intro 5283
mp 5025 5026 5284
intro 5285
mp 5019 899 5286
intro 5287
gen 5288
mp 365 899 5289
intro 5290
dne 5291
mp 5010 899 5292
intro 5293
gen 5294
mp 368 899 5295
intro 5296
dne 5297
mp 4043 899 5298
intro 5299
gen 5300
mp 418 899 5301
intro 5302
dne 5303
intro 5304
intro 5305
gen 5306
gen 5307
gen 5308
gen 5309
mp 425 5003 5310
intro 5311
= 370 1065
imp 5313 86
all 5314
imp 5315 86
imp 5316 86
all 5317
imp 5318 86
spec 4906 1 899
= 395 393
spec 5314 5 899
+ 129 2019
= 1 5323
refl 393
law 5325
subst 5324 393 395 899 5326
mp 5321 5322 5327
intro 5328
mp 5316 5320 5329
intro 5330
mp 4908 899 5331
intro 5332
gen 5333
mp 398 899 5334
intro 5335
dne 5336
mp 5319 899 5337
intro 5338
gen 5339
mp 401 899 5340
intro 5341
dne 5342
intro 5343
gen 5344
gen 5345
gen 5346
mp 415 5312 5347
intro 5348
= 1553 5012
imp 5350 86
all 5351
imp 5352 86
imp 5353 86
all 5354
imp 5355 86
+ 1222 1284
+ 811 1286
= 5357 5358
imp 5359 86
all 5360
imp 5361 86
imp 5362 86
all 5363
imp 5364 86
* 1222 135
+ 1161 5366
= 5367 5012
imp 5368 86
all 5369
imp 5370 86
spec 5363 137 899
* 1161 137
+ 811 5373
* 1161 25
+ 129 5375
= 5374 5376
spec 5369 25 899
= 5367 1
+ 4338 1163
* 1222 129
+ 1161 5381
* 1222 17
+ 5382 5383
= 5384 1
+ 260 5221
+ 5386 1163
+ 811 2297
+ 5388 5383
= 5389 1
+ 1543 5221
+ 811 5383
+ 5392 2297
= 5393 1
+ 1801 5221
+ 1438 2297
= 5396 1
+ 5191 129
+ 5060 5398
* 1222 137
+ 260 5400
= 1 5401
= 5401 1
+ 5060 5191
+ 129 5404
* 5 1222
* 114 1222
+ 5406 5407
+ 260 5408
= 5409 1
+ 129 5191
+ 5060 5411
+ 260 5407
+ 5406 5413
+ 5406 1
= 5414 5415
spec 4266 5191 4267
refl 5412
law 5418
subst 5416 5411 5398 5417 5419
+ 260 5415
+ 5406 2481
= 5421 5422
+ 811 8
+ 5 2486
= 5424 5425
all 5426
spec 34 129 899
spec 5427 5060 5428
spec 5423 5191 5429
subst 5410 5412 5399 5420 5430
= 5401 2481
= 5400 1
* 1161 42
* 1222 533
= 5435 1
+ 1165 5221
+ 1224 2297
= 5438 1
+ 5060 5221
+ 5406 2297
= 5441 5415
* 1 1222
= 1226 5443
spec 63 1161 899
spec 5444 17 5445
refl 5440
law 5447
subst 5442 5221 5191 5446 5448
+ 1 2297
= 5438 5450
spec 5444 1 5445
refl 5437
law 5453
subst 5451 1165 5060 5452 5454
subst 5439 5440 5404 5449 5455
* 1222 8
+ 1224 1226
= 5457 5458
* 1283 8
+ 1284 1286
= 5460 5461
all 5462
spec 71 1161 899
spec 5463 1 5464
spec 5459 17 5465
subst 5436 5437 5404 5456 5466
= 5400 1226
refl 5375
law 5469
subst 5468 25 42 3604 5470
subst 5433 5434 5404 5467 5471
refl 5376
law 5473
subst 5432 5375 5404 5472 5474
subst 5403 5405 5399 5431 5475
subst 5402 5376 5399 5476 5474
+ 5060 129
+ 5478 5191
+ 5406 260
+ 5480 5407
= 5481 1
+ 5480 1
= 5483 5422
* 17 1283
+ 5485 5
+ 5486 1
+ 5485 8
= 5487 5488
all 5489
spec 23 5060 899
spec 5490 129 5491
spec 5484 5191 5492
subst 5482 5412 5399 5420 5493
+ 5478 5221
+ 5480 2297
= 5496 5483
refl 5495
law 5498
subst 5497 5221 5191 5446 5499
= 5396 5450
= 1438 1
+ 129 5060
spec 4266 5060 4267
= 1438 2481
refl 1801
law 5506
subst 5505 1165 5060 5452 5507
subst 5502 5503 5478 5504 5508
refl 5395
law 5510
subst 5501 1801 5478 5509 5511
subst 5397 5495 5479 5500 5512
subst 5397 5479 5399 5494 5513
subst 5397 5399 5376 5477 5514
= 5393 5450
refl 5391
law 5517
subst 5516 1543 1801 899 5518
subst 5394 5395 5376 5515 5519
+ 5191 260
+ 5068 5521
= 1 5393
+ 5068 260
+ 5524 5191
* 17 1222
+ 5526 811
+ 5527 5407
= 5528 1
+ 260 5191
+ 5068 5530
+ 811 5407
+ 5526 5532
+ 5526 1
= 5533 5534
+ 1 811
= 2486 5536
spec 15 260 899
spec 5537 5191 5538
refl 5531
law 5540
subst 5535 5530 5521 5539 5541
+ 5527 1
+ 5526 2486
= 5543 5544
* 114 1283
+ 5546 5
+ 5547 1
+ 5546 8
= 5548 5549
all 5550
spec 23 5068 899
spec 5551 260 5552
spec 5545 5191 5553
subst 5529 5531 5522 5542 5554
+ 5524 5221
+ 5527 2297
= 5557 5543
refl 5556
law 5559
subst 5558 5221 5191 5446 5560
= 5392 1
+ 260 5068
spec 5537 5068 5538
= 5392 2486
spec 5444 5 5445
refl 1543
law 5567
subst 5565 1163 5068 5566 5568
subst 5562 5563 5524 5564 5569
subst 5516 1543 5524 5570 5518
subst 5394 5556 5525 5561 5571
subst 5394 5525 5522 5555 5572
subst 5523 5391 5522 5573 5518
+ 5521 5068
+ 5407 811
+ 5576 5526
= 5577 1
+ 5191 5524
+ 5407 5534
+ 5407 1
+ 5526 5581
= 5580 5582
* 129 1283
+ 5584 8
+ 5584 1
+ 5 5586
= 5585 5587
all 5588
spec 34 5191 899
spec 5589 5068 5590
spec 5583 260 5591
+ 5191 5563
+ 811 5526
+ 5407 5594
= 5595 5581
refl 5593
law 5597
subst 5596 5563 5524 5564 5598
+ 5576 1
+ 5407 2486
= 5600 5601
+ 5584 5
+ 5603 1
= 5604 5585
all 5605
spec 23 5191 899
spec 5606 260 5607
spec 5602 5068 5608
subst 5578 5593 5579 5599 5609
subst 5578 5579 5522 5592 5610
+ 5521 1163
+ 5576 5383
= 5613 5600
refl 5612
law 5615
subst 5614 1163 5068 5566 5616
+ 1 5383
= 5389 5618
= 5388 1
= 5388 2486
refl 5386
law 5622
subst 5621 5221 5191 5446 5623
subst 5620 5530 5521 5539 5624
refl 5387
law 5626
subst 5619 5386 5521 5625 5627
subst 5390 5612 5575 5617 5628
subst 5390 5575 5522 5611 5629
subst 5390 5522 5391 5574 5630
subst 5390 5391 5376 5520 5631
= 5384 5618
refl 5380
law 5634
subst 5633 4338 5386 899 5635
subst 5385 5387 5376 5632 5636
+ 5110 811
+ 5068 5638
= 1 5384
+ 5638 5068
* 129 1222
+ 5642 1161
+ 5643 5526
= 5644 1
+ 5068 811
+ 5110 5646
+ 5642 5534
+ 5642 1
+ 5526 5649
= 5648 5650
* 260 1283
+ 5652 8
+ 5652 1
+ 5 5654
= 5653 5655
all 5656
spec 34 5110 899
spec 5657 5068 5658
spec 5651 811 5659
+ 811 5068
+ 5110 5661
+ 1161 5526
+ 5642 5663
= 5664 5649
+ 1161 1
+ 1 1161
= 5666 5667
spec 15 811 899
spec 5668 5068 5669
refl 5662
law 5671
subst 5665 5661 5646 5670 5672
+ 5643 1
+ 5642 5666
= 5674 5675
+ 5652 5
+ 5677 1
= 5678 5653
all 5679
spec 23 5110 899
spec 5680 811 5681
spec 5676 5068 5682
subst 5645 5662 5647 5673 5683
subst 5645 5647 5639 5660 5684
+ 5638 1163
+ 5643 5383
= 5687 5674
refl 5686
law 5689
subst 5688 1163 5068 5566 5690
= 5382 1
+ 811 5110
spec 5668 5110 5669
= 5382 5666
spec 5444 114 5445
refl 4338
law 5697
subst 5695 4337 5110 5696 5698
subst 5692 5693 5638 5694 5699
subst 5633 4338 5638 5700 5635
subst 5385 5686 5641 5691 5701
subst 5385 5641 5639 5685 5702
subst 5640 5380 5639 5703 5635
+ 5068 5110
+ 811 5705
+ 5526 5642
+ 1161 5707
= 5708 1
+ 5068 5693
+ 1161 5642
+ 5526 5711
= 5712 5534
refl 5710
law 5714
subst 5713 5693 5638 5694 5715
+ 1161 5534
+ 5526 5666
= 5717 5718
+ 1222 8
+ 1222 1
+ 5 5721
= 5720 5722
all 5723
spec 34 811 899
spec 5724 5068 5725
spec 5719 5110 5726
subst 5709 5710 5639 5716 5727
= 5367 5666
= 5366 1
* 1161 533
* 1222 478
= 5732 1
+ 1163 4337
+ 5383 5381
= 5735 1
+ 5068 4337
+ 5526 5381
= 5738 5534
refl 5737
law 5740
subst 5739 4337 5110 5696 5741
+ 1 5381
= 5735 5743
refl 5734
law 5745
subst 5744 1163 5068 5566 5746
subst 5736 5737 5705 5742 5747
* 1222 25
+ 5383 1226
= 5749 5750
spec 5463 5 5464
spec 5751 114 5752
subst 5733 5734 5705 5748 5753
= 5366 1226
spec 4209 5 4210
refl 5373
law 5757
subst 5755 137 533 5756 5758
subst 5730 5731 5705 5754 5759
refl 5374
law 5761
subst 5729 5373 5705 5760 5762
subst 5379 5706 5639 5728 5763
subst 5379 5639 5380 5704 5764
subst 5379 5380 5376 5637 5765
mp 5377 5378 5766
intro 5767
mp 5371 5372 5768
intro 5769
mp 5365 899 5770
intro 5771
gen 5772
mp 5006 899 5773
intro 5774
dne 5775
mp 5356 899 5776
intro 5777
gen 5778
mp 5009 899 5779
intro 5780
dne 5781
mp 1808 899 5782
intro 5783
gen 5784
mp 365 899 5785
intro 5786
dne 5787
mp 1800 899 5788
intro 5789
gen 5790
mp 368 899 5791
intro 5792
dne 5793
intro 5794
intro 5795
gen 5796
gen 5797
gen 5798
gen 5799
mp 391 5349 5800
intro 5801
+ 114 148
= 394 5803
imp 5804 86
all 5805
imp 5806 86
= 394 148
imp 5808 86
all 5809
imp 5810 86
= 361 3832
imp 5812 86
all 5813
imp 5814 86
= 361 129
imp 5816 86
all 5817
imp 5818 86
imp 5815 5819
imp 3880 5820
= 814 18
imp 5822 86
all 5823
imp 5824 86
= 814 17
imp 5826 86
all 5827
imp 5828 86
imp 5825 5829
imp 3921 5830
all 5831
spec 345 114 899
spec 5832 17 5833
spec 5821 150 5834
= 150 150
spec 5809 5 899
refl 150
law 5838
mp 5836 5837 5839
intro 5840
mp 5811 5835 5841
= 324 347
spec 5805 1 899
= 392 1
= 1 5803
refl 347
law 5847
subst 5846 347 348 899 5848
+ 0 392
= 1 5850
= 5850 1
+ 0 963
spec 3 963 899
= 5850 2
* 1 129
= 394 5856
spec 63 114 899
spec 5857 1 5858
refl 348
law 5860
subst 5855 324 963 5859 5861
subst 5852 5853 963 5854 5862
subst 5851 348 963 5863 5861
subst 5845 963 348 5864 5859
subst 5845 348 347 5849 5865
mp 5843 5844 5866
intro 5867
mp 5807 5842 5868
mp 419 899 5869
intro 5870
gen 5871
mp 351 899 5872
intro 5873
dne 5874
mp 328 899 5875
intro 5876
gen 5877
mp 354 899 5878
intro 5879
dne 5880
intro 5881
gen 5882
gen 5883
mp 358 5802 5884
intro 5885
= 324 934
imp 5887 86
all 5888
imp 5889 86
= 394 17
imp 5891 86
all 5892
imp 5893 86
= 394 18
imp 5895 86
all 5896
imp 5897 86
imp 5898 3876
imp 5894 5899
= 361 17
imp 5901 86
all 5902
imp 5903 86
= 361 18
imp 5905 86
all 5906
imp 5907 86
imp 5908 3880
imp 5904 5909
all 5910
spec 340 17 899
spec 5911 1 5912
spec 5900 5 5913
mp 336 5914 899
spec 959 1 960
subst 3876 8 13 5916 899
mp 5890 5915 5917
intro 5918
intro 5919
gen 5920
gen 5921
gen 5922
mp 346 5886 5923
intro 5924
= 394 499
imp 5926 86
all 5927
= 361 114
imp 5929 86
all 5930
imp 5931 86
+ 4069 1
= 5933 129
imp 5934 86
all 5935
imp 5936 86
spec 89 129 899
subst 3921 0 17 3192 5938
intro 5939
= 115 0
imp 5941 86
all 5942
imp 5943 86
spec 322 17 899
+ 0 129
= 1343 5946
imp 5947 86
all 5948
imp 5949 86
+ 0 5
= 4217 5951
imp 5952 86
all 5953
imp 5954 86
= 130 0
imp 5956 86
all 5957
imp 5958 86
imp 5955 5959
+ 3845 1
= 5961 18
imp 5962 86
all 5963
imp 5964 86
= 2481 17
imp 5966 86
all 5967
imp 5968 86
imp 5965 5969
all 5970
spec 168 17 899
spec 5971 0 5972
spec 5960 114 5973
= 5933 5946
imp 5975 86
all 5976
imp 5977 86
= 1343 4069
imp 5979 86
all 5980
imp 5981 86
+ 260 129
= 3790 5983
imp 5984 86
all 5985
imp 5986 86
+ 5983 1
= 5988 5
imp 5989 86
all 5990
imp 5991 86
imp 5992 3802
imp 5987 5993
+ 0 114
spec 3816 499 3817
spec 5994 5995 5996
= 480 499
= 452 1
imp 5999 3802
spec 112 480 899
spec 6000 499 6001
= 1 4069
spec 4209 17 4210
refl 499
law 6005
subst 6003 499 480 6004 6006
mp 5998 6002 6007
mp 5982 5997 6008
= 130 5946
imp 6010 86
all 6011
imp 6012 86
= 5988 260
imp 6014 86
all 6015
imp 6016 86
imp 3831 5992
imp 6017 6018
+ 811 260
+ 6020 1
= 6021 17
imp 6022 86
all 6023
imp 6024 86
= 6021 5
imp 6026 86
all 6027
imp 6028 86
imp 110 6029
imp 6025 6030
all 6031
spec 127 499 899
spec 6032 114 6033
spec 6019 5995 6034
mp 5937 6035 899
= 114 5995
imp 1713 3831
spec 112 114 899
spec 6038 5995 6039
= 1 5946
spec 3 114 899
refl 5995
law 6043
subst 6041 5995 114 6042 6044
mp 6037 6040 6045
mp 6013 6036 6046
mp 5978 6009 6047
mp 5950 5974 6048
mp 5944 5945 6049
mp 597 5940 6050
intro 6051
= 2239 129
imp 6053 86
all 6054
imp 6055 86
= 5933 359
imp 6057 86
all 6058
imp 6059 86
= 5988 4167
imp 6061 86
all 6062
imp 6063 86
+ 4167 1
= 6065 5
imp 6066 86
all 6067
imp 6068 86
imp 6069 5992
imp 6064 6070
spec 6032 394 6033
spec 6071 114 6072
= 499 394
= 4069 1
imp 6075 5992
spec 112 499 899
spec 6076 394 6077
= 1 359
refl 394
law 6080
subst 6079 394 499 899 6081
mp 6074 6078 6082
mp 6060 6073 6083
= 2020 129
imp 6085 86
all 6086
imp 6087 86
= 2239 2019
imp 6089 86
all 6090
imp 6091 86
* 811 114
= 6065 6093
imp 6094 86
all 6095
imp 6096 86
+ 6093 1
= 6098 5
imp 6099 86
all 6100
imp 6101 86
imp 6102 6069
imp 6097 6103
+ 4337 1
= 6105 17
imp 6106 86
all 6107
imp 6108 86
= 6105 5
imp 6110 86
all 6111
imp 6112 86
imp 110 6113
imp 6109 6114
all 6115
spec 127 394 899
spec 6116 392 6117
spec 6104 114 6118
= 2486 811
imp 6120 86
all 6121
imp 6122 86
= 6065 812
imp 6124 86
all 6125
imp 6126 86
imp 110 6127
imp 6123 6128
= 5666 1161
imp 6130 86
all 6131
imp 6132 86
+ 5221 1
= 6134 1163
imp 6135 86
all 6136
imp 6137 86
imp 110 6138
imp 6133 6139
all 6140
= 5721 114
imp 6142 86
all 6143
imp 6144 86
+ 5383 1
= 6146 150
imp 6147 86
all 6148
imp 6149 86
imp 110 6150
imp 6145 6151
all 6152
all 6153
spec 159 129 899
spec 6154 129 6155
spec 6141 1 6156
spec 6129 5 6157
spec 94 129 899
mp 3842 6158 6159
mp 206 6160 3740
mp 6092 6119 6161
= 392 114
= 2019 1
imp 6164 6102
spec 112 392 899
spec 6165 114 6166
mp 6163 6167 899
mp 6088 6162 6168
mp 6056 6084 6169
mp 5937 6052 6170
mp 5932 899 6171
intro 6172
= 814 129
imp 6174 86
all 6175
imp 6176 86
spec 6175 1 899
= 1065 4069
+ 1 812
= 6180 2622
= 812 129
imp 6181 6182
+ 1 5221
= 6184 13
= 5221 5
imp 6185 6186
all 6187
spec 46 361 899
spec 6188 114 6189
spec 6183 129 6190
= 813 1
+ 2019 361
+ 6093 812
= 6194 1
* 260 25
* 811 137
= 6197 1
= 6197 814
refl 6196
law 6200
subst 6199 25 5 899 6201
subst 6198 359 4069 899 6202
= 1 6197
* 811 115
+ 6093 814
= 6205 6206
* 1161 8
+ 1163 1165
= 6208 6209
all 6210
spec 71 260 899
spec 6211 17 6212
spec 6207 1 6213
subst 6204 6196 6193 6214 6201
subst 6195 6196 4069 6203 6215
= 813 6180
= 1 6093
refl 2019
law 6219
subst 6218 2019 129 899 6220
refl 1065
law 6222
subst 6217 129 2019 6221 6223
subst 6192 6193 4069 6216 6224
mp 6179 6191 6225
mp 5929 6178 6226
intro 6227
mp 6177 899 6228
intro 6229
gen 6230
mp 109 899 6231
intro 6232
dne 6233
mp 5932 899 6234
intro 6235
mp 202 6173 6236
intro 6237
dne 6238
mp 5932 899 6239
intro 6240
gen 6241
mp 5928 899 6242
intro 6243
dne 6244
mp 5894 899 6245
intro 6246
gen 6247
mp 327 899 6248
intro 6249
dne 6250
intro 6251
intro 6252
gen 6253
gen 6254
gen 6255
mp 341 5925 6256
intro 6257
spec 216 1 899
spec 215 0 6259
mp 321 6260 899
mp 99 6261 3084
intro 6262
gen 6263
mp 323 6258 6264
intro 6265
mp 302 899 899
intro 6267
intro 6268
mp 304 899 6269
intro 6270
dne 6271
mp 247 899 899
intro 6273
intro 6274
mp 301 6272 6275
intro 6276
dne 6277
mp 247 899 6278
mp 304 899 4810
intro 6280
dne 6281
mp 272 899 6282
mp 278 899 899
intro 6284
intro 6285
mp 280 899 6286
intro 6287
dne 6288
mp 275 899 899
intro 6290
intro 6291
mp 277 6289 6292
intro 6293
dne 6294
spec 274 1 6295
mp 268 6296 899
mp 272 6297 899
intro 6298
intro 6299
gen 6300
mp 307 6283 6301
intro 6302
mp 310 6279 6303
intro 6304
intro 6305
gen 6306
gen 6307
gen 6308
mp 317 6266 6309
intro 6310
imp 272 683
imp 336 6312
spec 250 5 899
spec 6313 1 6314
mp 287 899 899
intro 6316
intro 6317
mp 289 899 6318
intro 6319
dne 6320
mp 284 899 899
intro 6322
intro 6323
mp 286 6321 6324
intro 6325
dne 6326
spec 283 5 6327
mp 255 899 899
intro 6329
intro 6330
mp 280 899 6331
intro 6332
dne 6333
mp 255 6328 6334
mp 259 899 899
intro 6336
intro 6337
mp 277 6289 6338
intro 6339
dne 6340
mp 259 6335 6341
mp 233 6315 6342
mp 289 899 4798
intro 6344
dne 6345
mp 268 6296 6346
mp 286 6321 4810
intro 6348
dne 6349
mp 272 6347 6350
mp 247 6343 6351
intro 6352
intro 6353
gen 6354
gen 6355
gen 6356
gen 6357
mp 296 6311 6358
intro 6359
imp 598 86
imp 194 123
imp 336 6362
spec 236 5 899
spec 6363 1 6364
mp 233 6365 899
mp 194 6366 899
mp 110 3558 6367
spec 236 1 899
spec 235 5 6369
mp 247 6370 899
mp 6361 6371 899
mp 206 6368 6372
mp 106 899 6373
intro 6374
subst 722 5 0 899 1826
subst 106 0 5 6376 899
intro 6377
= 48 17
imp 6379 86
all 6380
imp 6381 86
spec 242 5 899
subst 272 1 0 899 899
mp 6382 6383 6384
mp 598 6378 6385
subst 471 1 5 6386 1722
mp 106 899 6387
intro 6388
mp 194 6375 6389
intro 6390
dne 6391
mp 106 899 6392
intro 6393
subst 683 0 1 3152 899
intro 6395
spec 242 1 899
subst 247 5 0 899 899
mp 241 6397 6398
mp 193 6396 6399
mp 106 899 6400
intro 6401
mp 6361 6394 6402
intro 6403
dne 6404
intro 6405
intro 6406
gen 6407
gen 6408
mp 251 6360 6409
intro 6410
= 1 758
refl 48
law 6413
subst 6412 48 5 899 6414
subst 683 48 0 1850 6415
mp 598 899 6416
intro 6417
gen 6418
mp 240 899 6419
intro 6420
dne 6421
intro 6422
gen 6423
mp 243 6411 6424
intro 6425
= 1924 17
imp 6427 86
all 6428
imp 6429 86
= 115 150
imp 6431 86
all 6432
imp 6433 86
= 130 148
imp 6435 86
all 6436
imp 6437 86
= 149 5
imp 6439 86
all 6440
imp 6441 86
imp 6442 3589
imp 6438 6443
imp 110 3831
imp 5969 6445
all 6446
spec 127 17 899
spec 6447 67 6448
spec 6444 5 6449
= 130 392
imp 6451 86
all 6452
imp 6453 86
imp 222 6454
spec 228 17 899
spec 6455 1 6456
mp 222 6457 3089
mp 6434 6450 6458
imp 4965 6442
spec 112 67 899
spec 6460 5 6461
mp 230 6462 899
mp 6430 6459 6463
intro 6464
= 150 324
subst 6466 1 0 899 4980
subst 4965 913 0 1973 6467
subst 683 67 0 6468 4981
mp 598 899 6469
intro 6470
mp 194 6465 6471
mp 119 899 6472
intro 6473
gen 6474
mp 232 899 6475
intro 6476
dne 6477
intro 6478
intro 6479
gen 6480
gen 6481
mp 237 6426 6482
intro 6483
+ 998 1
= 6485 66
imp 6486 86
all 6487
imp 6488 86
= 25 998
imp 6490 86
all 6491
imp 6492 86
= 115 1000
imp 6494 86
all 6495
imp 6496 86
+ 1000 1
= 6498 5
imp 6499 86
all 6500
imp 6501 86
imp 6502 123
imp 6497 6503
* 5 51
spec 3771 6505 3772
spec 6504 56 6506
= 5 6505
spec 3742 6505 3743
= 1 998
spec 53 5 899
refl 6505
law 6512
subst 6510 6505 5 6511 6513
mp 6508 6509 6514
mp 6493 6507 6515
= 25 17
imp 6517 86
all 6518
imp 6519 86
= 6498 150
imp 6521 86
all 6522
imp 6523 86
imp 222 6524
imp 3823 6525
= 149 392
imp 6527 86
all 6528
imp 6529 86
imp 110 6530
imp 3827 6531
all 6532
= 2020 150
imp 6534 86
all 6535
imp 6536 86
imp 110 6537
imp 2485 6538
all 6539
all 6540
spec 159 5 899
spec 6541 5 6542
spec 6533 51 6543
spec 6526 1 6544
spec 94 5 899
mp 6520 6545 6546
mp 222 6547 899
mp 6489 6516 6548
intro 6549
gen 6550
gen 6551
mp 229 6484 6552
intro 6553
spec 3598 1 3599
spec 3656 5 6555
imp 684 2668
imp 123 6557
spec 212 5 899
spec 6558 1 6559
mp 110 6560 899
mp 189 6561 899
mp 188 6556 6562
mp 206 6563 899
mp 3681 3682 6564
intro 6565
dne 6566
intro 6567
intro 6568
gen 6569
gen 6570
mp 217 6554 6571
intro 6572
mp 194 3545 899
= 641 114
imp 6575 86
all 6576
imp 6577 86
spec 6576 1 899
+ 640 5
= 6580 1
= 1 135
refl 137
law 6583
subst 6582 137 17 899 6584
subst 695 17 137 6585 3191
= 6580 130
+ 51 955
+ 114 195
+ 129 6
= 1 6590
= 6590 1
+ 114 218
+ 129 991
= 6594 1
+ 51 115
+ 51 3832
= 6597 218
spec 4209 1 4210
refl 6596
law 6600
subst 6598 115 955 6599 6601
+ 129 218
+ 51 130
= 6603 6604
+ 260 8
+ 5 2481
= 6606 6607
all 6608
spec 34 114 899
spec 6609 51 6610
spec 6605 1 6611
subst 6595 6596 6588 6602 6612
= 6590 130
refl 6589
law 6615
subst 6614 195 218 1049 6616
subst 6592 6593 6588 6613 6617
subst 6591 6589 6588 6618 6616
+ 51 114
+ 6620 1
+ 51 129
+ 6622 5
= 6623 1
+ 6622 1
= 6625 6604
+ 991 1
+ 51 8
= 6627 6628
all 6629
spec 23 51 899
spec 6630 114 6631
spec 6626 1 6632
subst 6624 6596 6588 6602 6633
= 6580 13
= 640 1
+ 114 51
spec 4209 51 4210
+ 129 51
= 1 6639
= 6639 1
s 1857
s 4112
= 6643 195
refl 6642
law 6645
subst 6644 1857 114 1859 6646
addS 114 0
law 6648
subst 6641 6642 564 6647 6649
refl 6637
law 6651
subst 6640 6637 564 6650 6652
subst 6636 6637 6620 6638 6653
refl 662
law 6655
subst 6635 564 6620 6654 6656
subst 6581 6621 6588 6634 6657
subst 6581 6588 6589 6619 6658
subst 6587 195 5 3219 6659
subst 6581 137 17 6586 6660
mp 3651 6579 6661
intro 6662
mp 6578 899 6663
intro 6664
gen 6665
mp 198 6574 6666
intro 6667
dne 6668
mp 3654 899 6669
intro 6670
= 114 115
subst 6672 0 1 3152 3965
subst 2225 25 5 899 6673
mp 37 899 6674
intro 6675
dne 6676
mp 3654 899 6677
intro 6678
mp 194 6671 6679
intro 6680
dne 6681
mp 3654 899 6682
intro 6683
gen 6684
mp 109 899 6685
intro 6686
dne 6687
intro 6688
intro 6689
gen 6690
gen 6691
mp 213 6573 6692
intro 6693
imp 188 86
= 8 170
imp 6696 86
all 6697
imp 6698 86
imp 6695 6699
all 6700
imp 208 6701
all 6702
imp 99 86
imp 6704 321
all 6705
ind 208
mp 99 899 3084
intro 6708
dne 6709
intro 6710
gen 6711
mp 6706 6707 6712
= 25 564
imp 6714 86
all 6715
imp 6716 86
= 8 640
imp 6718 86
all 6719
imp 6720 86
spec 177 1 899
spec 176 17 6722
imp 3589 86
imp 6724 2512
spec 6725 1 899
imp 3589 2464
spec 177 17 899
spec 6727 1 6728
mp 123 6729 899
subst 2436 195 5 3219 6730
mp 3654 899 6731
intro 6732
mp 3717 6726 6733
mp 3554 6723 6734
subst 6721 195 5 3219 6735
mp 6717 899 6736
intro 6737
gen 6738
mp 198 6574 6739
intro 6740
dne 6741
mp 6699 899 6742
intro 6743
= 8 564
imp 6745 86
all 6746
imp 6747 86
spec 99 6 899
subst 6748 0 1 3152 6749
mp 6699 899 6750
intro 6751
mp 194 6744 6752
intro 6753
dne 6754
intro 6755
gen 6756
intro 6757
gen 6758
mp 6703 6713 6759
mp 209 6694 6760
intro 6761
= 195 0
imp 6763 86
= 6 195
imp 6765 86
all 6766
imp 6767 86
imp 6764 6768
imp 200 6769
all 6770
imp 3131 86
= 0 195
imp 6773 86
all 6774
imp 6775 86
imp 6772 6776
ind 200
mp 3131 899 1684
intro 6779
dne 6780
intro 6781
mp 6777 6778 6782
= 195 195
spec 6766 1 899
refl 195
law 6786
mp 6784 6785 6787
intro 6788
intro 6789
intro 6790
gen 6791
mp 6771 6783 6792
mp 201 6762 6793
intro 6794
mp 188 6556 899
spec 112 1 899
spec 111 5 6797
mp 471 6798 1827
mp 206 6796 6799
mp 3681 3682 6800
intro 6801
intro 6802
gen 6803
gen 6804
mp 192 6795 6805
intro 6806
nz 1
law 6808
+ 5 195
= 6810 1037
+ 1 6
= 6812 916
= 6 0
imp 6813 6814
+ 1 170
= 6816 13
= 170 5
imp 6817 6818
all 6819
spec 46 195 899
spec 6820 0 6821
spec 6815 5 6822
+ 17 6
= 6824 1
+ 170 5
= 6826 1
subst 6827 5 1037 4083 899
+ 51 13
= 1 6826
+ 51 17
+ 6831 5
= 6832 1
+ 51 18
= 6834 218
refl 6628
law 6836
subst 6835 8 13 5916 6837
+ 6831 1
+ 51 25
= 6839 6840
spec 6630 5 6631
spec 6841 1 6842
subst 6833 6628 6829 6838 6843
= 6826 13
spec 959 51 960
+ 17 51
= 1 6847
= 6847 1
s 1846
= 6850 195
refl 1038
law 6852
subst 6851 1037 5 4080 6853
addS 5 0
law 6855
subst 6849 1038 6 6854 6856
refl 1033
law 6858
subst 6848 1033 6 6857 6859
subst 3426 1033 991 6846 6860
refl 7
law 6862
subst 6845 6 991 6861 6863
subst 6827 6627 6829 6844 6864
subst 6830 7 6829 6865 6863
+ 5 218
+ 17 991
= 6868 1
+ 17 218
= 6870 6840
spec 984 51 985
spec 6871 1 6872
subst 6869 6628 6829 6838 6873
= 6824 25
refl 6810
law 6876
subst 6875 195 218 1049 6877
subst 6825 6867 6829 6874 6878
subst 6825 6829 7 6866 6879
subst 6825 7 1037 6828 6880
mp 6811 6823 6881
mp 6763 6809 6882
mp 86 899 6883
intro 6884
gen 6885
mp 181 899 6886
intro 6887
dne 6888
intro 6889
gen 6890
mp 184 6807 6891
intro 6892
spec 2501 1 899
+ 564 5
= 6895 195
subst 722 5 25 3940 1826
= 6895 1
+ 51 42
s 25
s 137
= 1 6901
= 6901 1
+ 42 51
+ 533 51
= 6905 1
+ 1 6831
= 6867 6628
spec 34 1 899
spec 33 51 6909
spec 6908 17 6910
+ 1 6847
+ 5 6637
= 6913 8
spec 995 51 996
refl 6912
law 6916
subst 6914 6847 6831 6915 6917
= 3683 982
spec 23 1 899
spec 22 17 6920
spec 6919 51 6921
subst 6906 6912 6907 6918 6922
subst 6906 6907 6899 6911 6923
s 42
= 1 6905
+ 42 0
s 6927
+ 533 0
s 6929
= 6930 195
add0 42
law 6932
refl 6928
law 6934
subst 6931 6927 42 6933 6935
addS 42 0
law 6937
subst 6906 6928 6925 6936 6938
refl 6904
law 6940
subst 6926 6904 6925 6939 6941
= 6901 195
refl 6900
law 6944
subst 6943 25 42 3604 6945
subst 6903 6925 6904 6942 6946
subst 6903 6904 6899 6924 6947
subst 6902 6900 6899 6948 6945
+ 6620 5
= 6950 1
+ 51 137
= 6952 218
refl 6840
law 6954
subst 6953 25 42 3604 6955
= 6621 6596
spec 6630 17 6631
spec 6957 1 6958
subst 6951 6840 6899 6956 6959
= 6895 13
= 564 1
= 1 6637
= 6637 1
= 6642 195
refl 6850
law 6966
subst 6965 1846 17 1848 6967
addS 17 0
law 6969
subst 6964 6850 170 6968 6970
refl 6847
law 6972
subst 6963 6847 170 6971 6973
subst 6962 6847 6831 6915 6974
refl 171
law 6976
subst 6961 170 6831 6975 6977
subst 6898 6839 6899 6960 6978
subst 6898 6899 6900 6949 6979
subst 6896 25 5 6897 6980
mp 172 6894 6981
intro 6982
mp 2503 899 6983
intro 6984
gen 6985
mp 109 899 6986
intro 6987
dne 6988
intro 6989
gen 6990
gen 6991
mp 178 6893 6992
intro 6993
spec 132 1 899
+ 115 5
= 6996 18
= 4217 115
= 3832 114
imp 6998 6999
= 3844 8
= 3843 5
imp 7001 7002
all 7003
spec 40 115 899
spec 7004 17 7005
spec 7000 5 7006
+ 3832 17
= 7008 1
+ 1 533
+ 135 5
= 1 7011
= 7011 1
+ 478 5
= 7014 1
+ 5 955
spec 984 1 985
spec 32 114 7017
+ 17 3832
= 7019 25
refl 982
law 7021
subst 7020 115 955 6599 7022
+ 17 130
= 3692 7024
= 161 981
all 7026
spec 23 5 899
spec 7027 114 7028
spec 7025 1 7029
subst 7015 982 7016 7023 7030
subst 7015 7016 7010 7018 7031
= 7011 13
refl 161
law 7034
subst 7033 137 533 5756 7035
subst 7013 3683 7010 7032 7036
subst 7012 161 7010 7037 7035
+ 955 5
+ 3559 17
= 7040 1
+ 1 137
+ 5 135
= 7043 8
refl 7042
law 7045
subst 7044 137 533 5756 7046
+ 3559 1
= 7048 4198
spec 22 114 6920
spec 7049 5 7050
subst 7041 7042 7010 7047 7051
= 7008 42
refl 6996
law 7054
subst 7053 115 955 6599 7055
subst 7009 7039 7010 7052 7056
subst 7009 7010 161 7038 7057
subst 7009 161 18 899 7058
mp 6997 7007 7059
mp 116 6995 7060
intro 7061
mp 134 899 7062
intro 7063
gen 7064
mp 164 899 7065
intro 7066
dne 7067
intro 7068
gen 7069
gen 7070
gen 7071
mp 169 6994 7072
intro 7073
* 260 114
+ 7075 1
= 7076 148
imp 7077 86
all 7078
imp 7079 86
* 811 129
+ 7081 1
= 7082 7075
imp 7083 86
all 7084
imp 7085 86
+ 941 394
+ 7075 7087
= 7088 148
spec 7084 7087 899
+ 946 61
+ 7081 7091
= 7092 963
= 1 3857
refl 3845
law 7095
subst 7094 3845 129 899 7096
subst 1499 129 3845 7097 2636
* 3857 5
+ 946 7099
+ 7081 7100
* 3857 1
= 7101 7102
= 1 3832
refl 115
law 7105
subst 7104 115 17 899 7106
subst 695 17 115 7107 3191
= 7101 1
* 114 260
+ 941 7110
+ 2697 7111
+ 61 7112
* 3845 115
* 3857 3832
= 1 7115
= 7115 1
* 3566 955
+ 17 811
* 7119 3559
= 7120 1
+ 61 941
+ 2697 7110
+ 7122 7123
+ 5194 946
* 129 811
+ 4188 7126
+ 7125 7127
= 7128 1
+ 941 7123
+ 61 7130
+ 946 7127
+ 5194 7132
+ 5194 1
= 7133 7134
+ 946 4193
+ 946 1
+ 4188 7137
= 7136 7138
+ 7110 8
+ 7110 1
+ 5 7141
= 7140 7142
all 7143
spec 34 941 899
spec 7144 2697 7145
spec 7139 7110 7146
refl 7131
law 7148
subst 7135 7130 7112 7147 7149
+ 7125 1
+ 5194 7137
= 7151 7152
+ 5196 5
+ 7154 1
+ 5196 8
= 7155 7156
all 7157
spec 23 61 899
spec 7158 941 7159
spec 7153 7123 7160
subst 7129 7131 7113 7150 7161
* 5 955
* 260 955
+ 7163 7164
* 17 3559
* 811 3559
+ 7166 7167
= 7168 1
+ 7122 7164
+ 7125 7167
= 7171 7151
= 7167 1
+ 361 7075
+ 812 7081
= 7175 1
+ 2697 7075
+ 4188 7081
= 7178 4193
spec 4227 114 4228
refl 7177
law 7181
subst 7179 7075 7110 7180 7182
+ 1 7081
= 7175 7184
refl 7174
law 7186
subst 7185 361 2697 4229 7187
subst 7176 7177 7123 7183 7188
* 811 8
+ 812 814
= 7190 7191
spec 6211 1 6212
spec 7192 114 7193
subst 7173 7174 7123 7189 7194
refl 7170
law 7196
subst 7172 7164 7123 7195 7197
+ 1 7167
= 7168 7199
= 7166 1
+ 56 941
+ 66 946
+ 1 946
= 7203 7204
= 67 933
spec 63 5 899
spec 7206 1 7207
refl 7202
law 7209
subst 7205 56 61 7208 7210
* 114 8
+ 150 324
= 7212 7213
all 7214
spec 71 5 899
spec 7215 1 7216
spec 69 114 7217
subst 7201 7202 7122 7211 7218
refl 7165
law 7220
subst 7200 7163 7122 7219 7221
subst 7169 7170 7124 7198 7222
* 7119 1
+ 67 814
= 7224 7225
* 137 1
+ 324 56
= 7227 7228
all 7229
spec 77 5 899
spec 7230 260 7231
spec 7226 955 7232
subst 7121 7165 7124 7223 7233
subst 7121 7124 7113 7162 7234
* 3566 115
* 7119 3832
= 7237 7224
refl 7236
law 7239
subst 7238 115 955 6599 7240
* 1 3832
= 7115 7242
spec 5537 5 5538
refl 7114
law 7245
subst 7243 3845 3566 7244 7246
subst 7117 7236 7118 7241 7247
subst 7117 7118 7113 7235 7248
subst 7116 7114 7113 7249 7246
+ 2697 941
+ 61 7251
+ 7110 7252
+ 4188 946
+ 5194 7254
+ 7126 7255
= 7256 1
+ 7110 7251
+ 61 7258
+ 7126 7254
+ 5194 7260
= 7261 7134
= 7260 1
+ 7110 941
+ 2697 7264
+ 7126 946
+ 4188 7266
= 7267 4193
+ 7126 1
+ 1 7126
= 7269 7270
spec 15 7110 899
spec 7271 941 7272
refl 7265
law 7274
subst 7268 7264 7111 7273 7275
+ 7126 4193
+ 4188 7269
= 7277 7278
* 260 1161
+ 7280 8
+ 7280 1
+ 5 7282
= 7281 7283
all 7284
spec 34 7110 899
spec 7285 2697 7286
spec 7279 941 7287
subst 7263 7265 7112 7276 7288
refl 7259
law 7290
subst 7262 7258 7112 7289 7291
+ 7126 7134
+ 5194 7269
= 7293 7294
spec 7285 61 7286
spec 7295 7251 7296
subst 7257 7259 7113 7292 7297
* 3845 1
+ 941 7299
+ 7110 7300
+ 7126 7100
= 7302 7269
= 7100 1
+ 61 2697
+ 941 7305
+ 5194 4188
+ 946 7307
= 7308 1
+ 941 2697
+ 61 7310
+ 946 4188
+ 5194 7312
= 7313 7134
= 7137 7204
spec 15 941 899
spec 7315 2697 7316
refl 7311
law 7318
subst 7314 7310 7251 7317 7319
+ 946 7134
= 7321 7152
spec 7144 61 7145
spec 7322 2697 7323
subst 7309 7311 7252 7320 7324
= 7100 7137
= 7099 1
* 3566 1
* 7119 5
= 7329 1
+ 56 361
+ 66 812
= 7332 1
+ 61 361
+ 5194 812
= 7335 7134
refl 7334
law 7337
subst 7336 361 2697 4229 7338
= 7332 6180
refl 7331
law 7341
subst 7340 56 61 7208 7342
subst 7333 7334 7305 7339 7343
spec 7226 1 7232
subst 7330 7331 7305 7344 7345
= 7099 61
refl 7299
law 7348
subst 7347 3845 3566 7244 7349
subst 7327 7328 7305 7346 7350
refl 7300
law 7352
subst 7326 7299 7305 7351 7353
subst 7304 7306 7252 7325 7354
refl 7301
law 7356
subst 7303 7300 7252 7355 7357
+ 1 7100
= 7101 7359
+ 7075 7300
refl 7361
law 7362
subst 7360 7075 7110 7180 7363
subst 7109 7301 7253 7358 7364
subst 7109 7253 7113 7298 7365
subst 7109 7113 7114 7250 7366
subst 7103 115 17 7108 7367
subst 7093 3845 129 7098 7368
mp 7089 7090 7369
intro 7370
mp 7086 899 7371
intro 7372
gen 7373
mp 118 899 7374
intro 7375
dne 7376
mp 7080 899 7377
intro 7378
gen 7379
mp 133 899 7380
intro 7381
dne 7382
intro 7383
intro 7384
gen 7385
gen 7386
gen 7387
gen 7388
mp 160 7074 7389
intro 7390
+ 260 114
+ 7392 1
= 7393 135
imp 7394 86
all 7395
imp 7396 86
+ 811 129
+ 7398 1
= 7399 7392
imp 7400 86
all 7401
imp 7402 86
+ 7392 8
= 7404 135
spec 7401 8 899
+ 7398 18
= 7407 955
= 7407 3858
= 7407 1
+ 5 4147
+ 1 7411
+ 3845 115
+ 3857 3832
= 1 7414
= 7414 1
+ 3566 955
+ 7119 3559
= 7418 1
+ 1 4147
+ 5 7420
spec 32 4147 7017
+ 260 955
+ 5 7423
+ 811 3559
+ 17 7425
= 7426 25
= 7425 1
+ 1 7392
+ 5 7398
= 7430 8
spec 5537 114 5538
refl 7429
law 7433
subst 7431 7392 4147 7432 7434
+ 1161 8
+ 5 5666
= 7436 7437
all 7438
spec 34 260 899
spec 7439 1 7440
spec 5426 114 7441
subst 7428 7429 7420 7435 7442
refl 7424
law 7444
subst 7427 7423 7420 7443 7445
+ 7119 1
+ 17 2486
= 7447 7448
spec 7027 260 7028
spec 7449 955 7450
subst 7419 7424 7421 7446 7451
subst 7419 7421 7412 7422 7452
+ 3566 115
+ 7119 3832
= 7455 7447
refl 7454
law 7457
subst 7456 115 955 6599 7458
+ 1 3832
= 7414 7460
refl 7413
law 7462
subst 7461 3845 3566 7244 7463
subst 7416 7454 7417 7459 7464
subst 7416 7417 7412 7453 7465
subst 7415 7413 7412 7466 7463
+ 4147 13
+ 4157 934
= 7469 1
+ 1 3566
+ 114 7471
+ 5 7119
+ 129 7473
= 7474 1
+ 114 3566
+ 1 7476
+ 129 7119
+ 5 7478
= 7479 8
+ 129 25
= 7481 7024
spec 6609 5 6610
spec 7482 260 7483
refl 7477
law 7485
subst 7480 7476 7411 7484 7486
spec 6609 1 6610
spec 4199 3566 7488
subst 7475 7477 7412 7487 7489
+ 260 13
+ 114 7491
+ 811 934
+ 129 7493
= 7494 130
= 7493 1
+ 1 3845
+ 5 3857
= 7498 8
refl 7497
law 7500
subst 7499 3845 3566 7244 7501
spec 5426 5 7441
subst 7496 7497 7471 7502 7503
refl 7492
law 7505
subst 7495 7491 7471 7504 7506
+ 4157 1
+ 129 2486
= 7508 7509
= 5961 6606
all 7511
spec 23 114 899
spec 7512 260 7513
spec 7510 13 7514
subst 7470 7492 7472 7507 7515
subst 7470 7472 7412 7490 7516
+ 4147 8
+ 4157 18
= 7519 7508
refl 7518
law 7521
subst 7520 8 13 5916 7522
+ 1 18
= 7407 7524
refl 7404
law 7526
subst 7525 7392 4147 7432 7527
subst 7410 7518 7468 7523 7528
subst 7410 7468 7412 7517 7529
subst 7410 7412 7413 7467 7530
subst 7409 115 17 7108 7531
subst 7408 3845 129 7098 7532
mp 7405 7406 7533
intro 7534
mp 7403 899 7535
intro 7536
gen 7537
mp 118 899 7538
intro 7539
dne 7540
mp 7397 899 7541
intro 7542
gen 7543
mp 133 899 7544
intro 7545
dne 7546
intro 7547
intro 7548
gen 7549
gen 7550
gen 7551
gen 7552
mp 147 7391 7553
intro 7554
= 4197 17
spec 2483 8 899
+ 260 18
= 7558 1
= 7558 13
= 1 3843
refl 3832
law 7562
subst 7561 3832 114 899 7563
refl 114
law 7565
subst 1143 114 3832 7564 7566
+ 1 3559
+ 3843 5
= 1 7569
= 7569 1
+ 3704 5
= 7572 1
+ 5 2622
spec 32 129 7017
+ 17 3845
= 7576 25
spec 4266 1 4267
refl 4198
law 7579
subst 7577 130 2622 7578 7580
+ 17 2481
= 3705 7582
spec 7027 129 7028
spec 7583 1 7584
subst 7573 4198 7574 7581 7585
subst 7573 7574 7568 7575 7586
= 7569 13
spec 4266 5 4267
refl 4217
law 7590
subst 7588 3832 3559 7589 7591
subst 7571 7048 7568 7587 7592
subst 7570 4217 7568 7593 7591
+ 129 13
+ 260 934
= 7596 1
+ 5 3843
= 7598 8
refl 7460
law 7600
subst 7599 3832 3559 7589 7601
spec 5427 1 5428
spec 6608 5 7603
subst 7597 7460 7568 7602 7604
= 7558 2481
refl 4197
law 7607
subst 7606 8 13 5916 7608
subst 7559 7595 7568 7605 7609
subst 7559 7568 4217 7594 7610
subst 7560 3832 114 7567 7611
subst 7559 115 17 7108 7612
mp 7556 7557 7613
intro 7614
mp 2485 899 7615
intro 7616
gen 7617
mp 118 899 7618
intro 7619
dne 7620
mp 3768 899 7621
intro 7622
gen 7623
mp 118 899 7624
intro 7625
dne 7626
intro 7627
intro 7628
gen 7629
gen 7630
gen 7631
mp 128 7555 7632
intro 7633
= 1037 1
spec 108 0 899
= 1846 1
subst 7637 5 1 899 4080
mp 7635 7636 7638
intro 7639
intro 7640
gen 7641
gen 7642
mp 113 7634 7643
intro 7644
= 1030 195
spec 102 51 899
= 1 6
subst 7648 195 218 1049 6787
subst 1035 218 195 7649 1032
mp 7646 7647 7650
intro 7651
gen 7652
mp 105 7645 7653
intro 7654
spec 97 1 899
mp 3 7656 2173
intro 7657
gen 7658
mp 100 7655 7659
intro 7660
= 916 1
spec 92 0 899
mp 7662 7663 918
intro 7664
gen 7665
mp 95 7661 7666
intro 7667
* 1 0
= 7669 0
spec 87 0 899
mul0 1
law 7672
mp 7670 7671 7673
intro 7674
gen 7675
mp 90 7668 7676
intro 7677
* 66 195
* 5 195
* 17 7680
= 7679 7681
imp 81 7682
all 7683
* 56 0
* 5 7669
= 7685 7686
ind 81
* 66 0
= 7689 1
= 913 67
= 1 885
refl 7669
law 7693
subst 7692 7669 0 7673 7694
refl 885
law 7696
subst 7691 0 7669 7695 7697
= 1 913
subst 7699 885 0 921 7697
subst 1675 885 7686 7698 7700
mul0 56
law 7702
subst 7690 0 7686 7701 7703
mp 7687 7688 7704
* 608 6
= 7706 1
+ 79 66
* 608 5
+ 7709 608
= 7710 1
+ 80 66
* 114 66
+ 7713 608
= 7714 1
+ 56 5
* 17 7716
+ 66 17
* 114 7718
= 7719 324
* 17 6
= 1 7721
mulS 5 1
law 7723
refl 7680
law 7725
subst 7722 7680 7716 7724 7726
refl 7717
law 7728
subst 7720 7716 7680 7727 7729
= 1 7719
* 114 583
+ 7713 324
= 7732 7733
spec 1022 56 1023
spec 7734 5 7735
subst 7731 7717 7712 7736 7729
subst 7715 7717 7681 7730 7737
+ 1 608
= 7710 7739
refl 7708
law 7741
subst 7740 79 80 899 7742
subst 7711 7712 7681 7738 7743
mulS 66 1
law 7745
subst 7707 7708 7681 7744 7746
intro 7747
gen 7748
mp 7684 7705 7749
gen 7750
gen 7751
mp 84 7678 7752
intro 7753
* 499 5
= 7755 1
* 1 18
* 5 499
= 7758 1
+ 933 61
+ 941 5194
= 7761 1
+ 67 61
+ 150 5194
= 7764 1924
spec 63 1 899
spec 62 5 7766
refl 7763
law 7768
subst 7765 61 56 7767 7769
+ 1 5194
= 7761 7771
spec 62 17 7766
refl 7760
law 7774
subst 7772 933 67 7773 7775
subst 7762 7763 74 7770 7776
* 5 115
+ 941 56
= 7778 7779
spec 71 1 899
spec 70 17 7781
spec 7780 5 7782
subst 7759 7760 74 7777 7783
* 499 1
* 1 499
= 7785 7786
spec 63 18 899
spec 7787 1 7788
subst 7756 7757 74 7784 7789
gen 7790
gen 7791
gen 7792
mp 78 7754 7793
intro 7794
* 17 6810
+ 66 877
= 7796 7797
imp 69 7798
all 7799
* 5 916
+ 56 885
= 7801 7802
ind 69
* 17 1037
= 7805 1
= 66 1
+ 56 0
+ 66 0
= 7809 583
refl 7808
law 7811
subst 7810 0 885 7700 7812
= 1 7809
add0 56
law 7815
subst 7814 7808 56 7816 7812
subst 7807 7808 7802 7813 7817
= 7805 67
refl 7801
law 7820
subst 7819 916 1 918 7821
subst 7806 56 7802 7818 7822
mp 7803 7804 7823
* 114 6824
= 7825 1
* 17 9
s 18
* 114 7828
= 7829 1
+ 65 17
* 114 18
+ 7832 114
= 7833 1
+ 68 17
+ 608 150
+ 7836 114
= 7837 1
+ 67 17
+ 66 7839
+ 150 114
+ 608 7841
= 7842 609
= 1 930
mulS 17 1
law 7845
subst 7844 877 7839 7846 1051
refl 7840
law 7848
subst 7843 7839 877 7847 7849
+ 7836 1
+ 608 1924
= 7851 7852
+ 2229 1
+ 667 8
= 7854 7855
all 7856
spec 23 66 899
spec 7857 67 7858
spec 7853 17 7859
subst 7838 7840 7797 7850 7860
= 7833 955
refl 7831
law 7863
subst 7862 65 68 899 7864
subst 7834 7835 7797 7861 7865
mulS 17 8
law 7867
subst 7830 7831 7797 7866 7868
= 7825 324
addS 5 1
law 7871
refl 7796
law 7873
subst 7870 6810 9 7872 7874
subst 7826 7827 7797 7869 7875
intro 7876
gen 7877
mp 7800 7824 7878
gen 7879
gen 7880
mp 72 7795 7881
intro 7882
* 195 5
= 7680 7884
imp 62 7885
all 7886
= 7669 48
ind 62
= 885 1
subst 6412 48 0 1850 6414
subst 7890 0 48 7891 7673
mp 7888 7889 7892
= 7721 1
= 7718 1
+ 61 5
* 6 17
= 1 7897
spec 59 1 899
spec 58 5 7899
refl 7884
law 7901
subst 7898 7884 7896 7900 7902
= 7718 42
refl 7716
law 7905
subst 7904 56 61 899 7906
subst 7895 7896 7884 7903 7907
subst 7894 7716 7884 7908 7724
intro 7909
gen 7910
mp 7887 7893 7911
gen 7912
mp 64 7883 7913
intro 7914
* 6 195
+ 7680 195
= 7916 7917
imp 58 7918
all 7919
+ 7669 0
= 3357 7921
ind 58
= 3361 1
+ 885 0
= 1 7925
add0 7669
law 7927
refl 7921
law 7929
subst 7926 7921 7669 7928 7930
subst 1675 7669 7921 7931 7695
subst 7924 0 7921 7932 3365
mp 7922 7923 7933
* 170 6
= 7935 1
+ 2520 170
= 7937 1
+ 57 6
+ 66 5
+ 7940 170
= 7941 1
+ 57 5
s 7943
+ 7940 17
s 7945
= 7946 1
+ 7716 1
s 7948
+ 7718 5
s 7950
= 7951 1
+ 7716 195
+ 7718 6
= 7954 6812
refl 7953
law 7956
subst 7955 7716 7680 7727 7957
= 1 7954
addS 7716 1
law 7960
subst 7959 7953 7949 7961 7957
subst 7952 7953 7917 7958 7962
= 7946 195
+ 7940 1
+ 583 5
= 7965 7966
+ 2164 1
+ 609 5
= 7968 7969
all 7970
spec 29 56 899
spec 7971 1 7972
spec 7967 5 7973
refl 7944
law 7975
subst 7964 7943 7948 7974 7976
subst 7947 7949 7917 7963 7977
addS 57 5
law 7979
subst 7942 7944 7917 7978 7980
= 7937 6816
subst 7982 55 57 899 3496
subst 7938 7939 7917 7981 7983
mulS 6 1
law 7985
subst 7936 3494 7917 7984 7986
intro 7987
gen 7988
mp 7920 7934 7989
gen 7990
mp 60 7915 7991
intro 7992
= 6505 1
+ 7669 1
+ 885 5
= 7996 1
= 7996 13
refl 7995
law 7999
subst 7998 7669 0 7673 8000
subst 7997 2 1 2173 8001
mulS 1 0
law 8003
subst 7994 7995 1 8002 8004
gen 8005
mp 54 7993 8006
intro 8007
* 0 195
= 8009 0
imp 49 8010
all 8011
* 0 0
= 8013 0
ind 49
mul0 0
law 8016
mp 8014 8015 8017
* 0 6
= 8019 1
+ 48 0
+ 758 0
= 8022 1
add0 48
law 8024
subst 8023 48 0 899 8025
mulS 0 1
law 8027
subst 8020 8021 0 8026 8028
intro 8029
gen 8030
mp 8012 8018 8031
mp 50 8008 8032
intro 8033
= 115 25
imp 8035 1733
= 130 8
imp 8037 2244
all 8038
spec 40 17 899
spec 8039 5 8040
spec 8036 1 8041
= 533 1
spec 14 5 1031
subst 8043 13 8 8044 899
subst 3947 42 8 8045 3604
mp 36 8042 8046
intro 8047
gen 8048
gen 8049
gen 8050
mp 47 8034 8051
intro 8052
+ 17 195
= 8054 6810
imp 8055 37
imp 38 8056
all 8057
= 1037 916
imp 8059 106
ind 38
subst 7637 916 1 918 899
subst 683 1037 1 8062 4083
intro 8063
mp 8060 8061 8064
= 6900 9
inj 25 8
law 8067
+ 114 6
= 8069 1
subst 8070 6810 9 7872 899
= 1 8069
addS 17 1
law 8073
refl 8054
law 8075
subst 8072 8054 6900 8074 8076
subst 6903 8054 9 8071 8077
mp 8066 8068 8078
mp 36 899 8079
intro 8080
intro 8081
gen 8082
mp 8058 8065 8083
gen 8084
gen 8085
mp 41 8053 8086
intro 8087
+ 114 18
= 8089 1
+ 499 5
= 8091 1
+ 934 1
+ 17 115
= 516 8094
spec 7027 17 7028
spec 8095 1 8096
= 8091 13
refl 19
law 8099
subst 8098 18 934 3664 8100
subst 8092 8093 31 8097 8101
= 1 8091
+ 499 1
+ 114 25
= 8104 8105
spec 4219 5 4220
spec 8106 1 8107
subst 8103 19 20 8108 8100
subst 8090 19 31 8102 8109
gen 8110
gen 8111
gen 8112
mp 35 8088 8113
intro 8114
+ 17 13
+ 137 17
= 1 8117
spec 4219 1 4220
spec 7026 5 8119
refl 26
law 8121
subst 8118 26 8116 8120 8122
= 8089 115
refl 20
law 8125
subst 8124 8 13 5916 8126
subst 8090 8116 26 8123 8127
subst 8092 20 26 8128 8108
gen 8129
gen 8130
gen 8131
mp 30 8115 8132
intro 8133
+ 18 195
+ 17 6810
= 8135 8136
imp 21 8137
all 8138
+ 8 0
+ 5 916
= 8140 8141
ind 21
+ 18 0
= 8144 1
= 18 25
= 1 1037
refl 916
law 8148
subst 8147 916 1 918 8149
subst 8146 1 916 8150 4085
add0 8
law 8152
subst 8145 8 8141 8151 8153
mp 8142 8143 8154
+ 499 6
= 8156 1
s 19
s 8091
= 8159 1
s 20
s 8089
= 8162 1
+ 17 9
+ 114 7828
= 8165 115
= 1 6824
subst 8167 6810 9 7872 6877
refl 8164
law 8169
subst 8166 9 6810 8168 8170
= 1 8165
addS 17 8
law 8173
subst 8172 8164 8161 8174 8170
subst 8163 8164 8136 8171 8175
= 8159 195
refl 8158
law 8178
subst 8177 19 20 899 8179
subst 8160 8161 8136 8176 8180
addS 18 1
law 8182
subst 8157 8158 8136 8181 8183
intro 8184
gen 8185
mp 8139 8155 8186
gen 8187
gen 8188
mp 24 8134 8189
intro 8190
+ 195 5
= 6810 8192
imp 14 8193
all 8194
= 916 2
ind 14
= 1 5951
refl 2
law 8199
subst 8198 2 1 2173 8200
subst 7635 1 2 8201 918
mp 8196 8197 8202
= 7828 1
s 13
+ 6 17
= 1 8206
spec 11 1 899
spec 10 5 8208
refl 8192
law 8210
subst 8207 8192 8205 8209 8211
= 7828 195
refl 9
law 8214
subst 8213 8 13 899 8215
subst 8204 8205 8192 8212 8216
subst 6825 9 8192 8217 7872
intro 8218
gen 8219
mp 8195 8203 8220
gen 8221
mp 16 8191 8222
intro 8223
+ 6 195
s 6810
= 8225 8226
imp 10 8227
all 8228
+ 195 0
= 8230 1036
ind 10
+ 6 0
= 8233 1
subst 6765 1 916 8150 6787
add0 195
law 8236
subst 8234 195 1036 8235 8237
mp 8231 8232 8238
+ 170 6
= 8240 1
s 7
s 6826
= 8243 1
s 9
s 7828
= 8246 195
refl 8245
law 8248
subst 8247 9 6810 8168 8249
= 8243 195
refl 8242
law 8252
subst 8251 7 9 899 8253
subst 8244 8245 8226 8250 8254
addS 6 1
law 8256
subst 8241 8242 8226 8255 8257
intro 8258
gen 8259
mp 8229 8239 8260
gen 8261
mp 12 8224 8262
intro 8263
+ 0 195
= 8265 195
imp 3 8266
all 8267
+ 0 0
= 8269 0
ind 3
add0 0
law 8272
mp 8270 8271 8273
+ 0 6
= 8275 1
s 2
s 5951
= 8278 195
refl 8277
law 8280
subst 8279 2 1 899 8281
addS 0 1
law 8283
subst 8276 8277 195 8282 8284
intro 8285
gen 8286
mp 8268 8274 8287
mp 4 8264 8288"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = (n1 + n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = (n1 + n0)) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (n3 = n2))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 = 0) → (n2 = (n1 + n0))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n2) = (n1 + n0)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n3 = n1)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n3 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((n1 * n2) + n3) = n0))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n1 + (n0 * (Nat.succ n2))) = ((n1 + (n0 * n2)) + n0))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((n1 + (n0 * 0)) = n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n2))))))) → (((∃ n4 : Nat, ((n3 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n3 * n4) = (n1 + n0))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = (n1 + n0))) → (∃ n5 : Nat, ((n4 * n5) = n3))))))) → (n3 = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 = 0) → (n2 = (n1 + n0))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n2) = (n1 + n0)))))) → ((((n0 = 0) → (n3 = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n3) = n1))))) → (n2 = n3))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n2) + n4) = n0))))) → ((((n1 = 0) → (n3 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n3) = n0))))) → (((n1 * n2) + n3) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n1 + (n0 * (Nat.succ n2))) = ((n1 + (n0 * n2)) + n0))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((n1 + (n0 * 0)) = n1))))))) :=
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
