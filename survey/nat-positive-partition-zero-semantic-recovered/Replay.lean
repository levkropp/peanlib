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
+ 83 2
* 83 4
s 85
= 84 86
imp 87 10
all 88
imp 89 10
v n5
* 2 86
+ 92 82
= 91 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 90 98
imp 99 10
* 31 4
s 101
= 84 102
imp 103 10
all 104
imp 105 10
* 2 102
+ 107 82
= 91 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
= 3 4
imp 116 10
all 117
imp 118 10
* 1 33
s 120
= 25 121
imp 122 10
all 123
imp 124 10
* 2 121
+ 126 14
= 40 127
imp 128 10
all 129
imp 130 10
imp 131 10
imp 125 132
imp 133 10
* 1 91
s 135
= 32 136
imp 137 10
all 138
imp 139 10
* 2 136
+ 141 6
= 26 142
imp 143 10
all 144
imp 145 10
imp 146 10
imp 140 147
imp 148 10
+ 14 6
s 150
+ 151 2
s 1
* 153 33
s 154
= 152 155
imp 156 10
all 157
imp 158 10
* 2 155
+ 160 150
= 40 161
imp 162 10
all 163
imp 164 10
imp 165 10
imp 159 166
imp 167 10
imp 149 168
imp 134 169
imp 119 170
all 171
all 172
all 173
= 25 0
imp 175 10
all 176
imp 177 10
* 24 4
s 179
= 32 180
imp 181 10
all 182
imp 183 10
* 2 180
+ 185 6
= 91 186
imp 187 10
all 188
imp 189 10
imp 190 10
imp 184 191
imp 192 10
= 84 6
imp 194 10
all 195
imp 196 10
imp 193 197
imp 178 198
all 199
all 200
= 2 82
imp 201 202
imp 174 203
imp 115 204
imp 100 205
all 206
all 207
all 208
all 209
all 210
imp 211 10
imp 81 212
imp 213 10"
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
* 51 364
s 717
= 216 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 0
= 512 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
= 7 381
imp 732 89
all 733
imp 734 89
* 1 381
+ 736 5
= 512 737
imp 738 89
all 739
imp 740 89
imp 741 89
imp 735 742
imp 743 89
= 665 364
imp 745 89
all 746
imp 747 89
* 283 690
s 749
= 169 750
imp 751 89
all 752
imp 753 89
v n9
* 1 750
+ 756 17
= 755 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 754 762
imp 763 89
* 283 512
s 765
= 7 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 5
= 519 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
s 18
+ 780 1
s 283
* 782 690
s 783
= 781 784
imp 785 89
all 786
imp 787 89
* 1 784
+ 789 18
= 755 790
imp 791 89
all 792
imp 793 89
imp 794 89
imp 788 795
imp 796 89
imp 779 797
imp 764 798
imp 748 799
all 800
all 801
all 802
= 169 127
imp 804 89
all 805
imp 806 89
imp 744 229
imp 807 808
all 809
all 810
imp 811 108
imp 803 812
imp 744 813
imp 731 814
all 815
all 816
all 817
all 818
all 819
all 820
* 51 127
s 822
= 216 823
imp 824 89
all 825
imp 826 89
* 1 823
+ 828 0
= 364 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 827 834
imp 835 89
= 216 425
imp 837 89
all 838
imp 839 89
* 1 425
+ 841 0
= 364 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 840 847
imp 848 89
= 665 127
imp 850 89
all 851
imp 852 89
* 283 519
s 854
= 169 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 17
= 690 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
= 7 384
imp 869 89
all 870
imp 871 89
* 1 384
+ 873 5
= 512 874
imp 875 89
all 876
imp 877 89
imp 878 89
imp 872 879
imp 880 89
* 782 519
s 882
= 781 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 18
= 690 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
imp 881 896
imp 868 897
imp 853 898
all 899
all 900
all 901
= 169 112
imp 903 89
all 904
imp 905 89
= 364 643
imp 907 89
all 908
imp 909 89
imp 910 89
imp 641 911
imp 912 89
imp 913 229
imp 906 914
all 915
all 916
imp 917 191
imp 902 918
imp 849 919
imp 836 920
all 921
all 922
all 923
all 924
all 925
hyp
mp 716 927 927
mp 926 928 927
intro 929
intro 930
= 8 0
imp 932 89
all 933
imp 934 89
spec 214 1 927
spec 213 0 936
* 51 512
s 938
= 216 939
imp 940 89
all 941
imp 942 89
* 1 939
+ 944 0
= 519 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 943 950
imp 951 89
* 283 755
s 953
= 169 954
imp 955 89
all 956
imp 957 89
v n10
* 1 954
+ 960 17
= 959 961
imp 962 89
all 963
imp 964 89
imp 965 89
imp 958 966
imp 967 89
= 7 855
imp 969 89
all 970
imp 971 89
+ 860 5
= 690 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
* 782 755
s 981
= 781 982
imp 983 89
all 984
imp 985 89
* 1 982
+ 987 18
= 959 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 986 993
imp 994 89
imp 980 995
imp 968 996
imp 748 997
all 998
all 999
all 1000
imp 528 229
imp 807 1002
all 1003
all 1004
imp 1005 108
imp 1001 1006
imp 528 1007
imp 952 1008
all 1009
* 51 519
s 1011
= 216 1012
imp 1013 89
all 1014
imp 1015 89
* 1 1012
+ 1017 0
= 690 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1016 1023
imp 1024 89
* 283 959
s 1026
= 169 1027
imp 1028 89
all 1029
imp 1030 89
v n11
* 1 1027
+ 1033 17
= 1032 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1031 1039
imp 1040 89
= 755 772
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 770 1046
imp 1047 89
* 782 959
s 1049
= 781 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 18
= 1032 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1048 1063
imp 1041 1064
imp 748 1065
all 1066
all 1067
all 1068
= 690 737
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 735 1074
imp 1075 89
imp 1076 229
imp 807 1077
all 1078
all 1079
imp 1080 108
imp 1069 1081
imp 699 1082
imp 1025 1083
all 1084
all 1085
* 51 690
s 1087
= 216 1088
imp 1089 89
all 1090
imp 1091 89
* 1 1088
+ 1093 0
= 755 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1092 1099
imp 1100 89
* 168 690
s 1102
= 7 1103
imp 1104 89
all 1105
imp 1106 89
* 1 1103
+ 1108 5
= 755 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 1107 1114
imp 1115 89
* 283 1032
s 1117
= 169 1118
imp 1119 89
all 1120
imp 1121 89
v n12
* 1 1118
+ 1124 17
= 1123 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1122 1130
imp 1131 89
* 782 1032
s 1133
= 781 1134
imp 1135 89
all 1136
imp 1137 89
* 1 1134
+ 1139 18
= 1123 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1138 1145
imp 1146 89
imp 779 1147
imp 1132 1148
imp 748 1149
all 1150
all 1151
all 1152
imp 1153 812
imp 1116 1154
imp 1101 1155
all 1156
all 1157
all 1158
= 959 724
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
imp 722 1164
imp 1165 89
= 959 737
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 735 1171
imp 1172 89
v n13
= 1174 757
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
imp 754 1179
imp 1180 89
= 1174 790
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 788 1186
imp 1187 89
imp 779 1188
imp 1181 1189
imp 748 1190
all 1191
all 1192
all 1193
imp 1194 812
imp 1173 1195
imp 1166 1196
all 1197
all 1198
all 1199
all 1200
spec 820 127 927
spec 1201 112 1202
spec 1159 17 1203
spec 1086 5 1204
spec 1010 1 1205
spec 815 0 1206
mp 836 1207 927
mp 849 1208 927
mp 902 1209 927
mp 917 1210 927
mp 935 937 1211
spec 97 1 927
mp 97 1212 1213
intro 1214
intro 1215
intro 1216
intro 1217
gen 1218
gen 1219
gen 1220
gen 1221
gen 1222
mp 926 931 1223
intro 1224
imp 699 108
all 1226
imp 264 1227
all 1228
imp 779 121
= 25 17
imp 1231 89
all 1232
imp 1233 89
spec 1228 5 927
spec 92 5 927
mp 1234 1235 1236
spec 1230 1 1237
mp 744 1238 927
intro 1239
s 168
* 1241 519
s 1242
= 7 1243
imp 1244 89
all 1245
imp 1246 89
* 1 1243
+ 1248 5
= 690 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1247 1254
imp 1255 89
imp 1256 186
all 1257
imp 423 1258
imp 1228 1259
all 1260
= 2 17
imp 1262 89
all 1263
imp 1264 89
= 7 939
imp 1266 89
all 1267
imp 1268 89
+ 944 5
= 519 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
imp 1269 1275
imp 1276 89
imp 1277 97
all 1278
imp 1265 1279
ind 1228
intro 1213
gen 1282
intro 1283
mp 1280 1281 1284
= 7 750
imp 1286 89
all 1287
imp 1288 89
+ 756 5
= 755 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1289 1295
imp 1296 89
imp 1297 89
all 1298
* 168 755
s 1300
= 7 1301
imp 1302 89
all 1303
imp 1304 89
* 1 1301
+ 1306 5
= 959 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1305 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
= 1032 318
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 307 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
all 1327
spec 335 519 927
spec 1328 512 1329
spec 1317 5 1330
= 665 17
imp 1332 89
all 1333
imp 1334 89
* 561 519
s 1336
= 7 1337
imp 1338 89
all 1339
imp 1340 89
* 1 1337
+ 1342 5
= 690 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1341 1348
imp 1349 89
imp 1350 89
all 1351
imp 1116 89
all 1353
imp 1354 89
= 959 318
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 307 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
all 1365
spec 335 512 927
spec 1366 364 1367
spec 1355 17 1368
= 562 112
imp 1370 89
all 1371
imp 1372 89
+ 563 1
= 1374 5
imp 1375 89
all 1376
imp 1377 89
s 561
* 1379 755
s 1380
= 665 1381
imp 1382 89
all 1383
imp 1384 89
* 1 1381
+ 1386 112
= 959 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1385 1392
imp 1393 89
= 781 1381
imp 1395 89
all 1396
imp 1397 89
+ 1386 18
= 959 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1398 1404
imp 1405 89
+ 112 17
s 1407
+ 1408 1
s 563
* 1410 959
s 1411
= 1409 1412
imp 1413 89
all 1414
imp 1415 89
* 1 1412
+ 1417 1407
= 1032 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1416 1423
imp 1424 89
= 7 1412
imp 1426 89
all 1427
imp 1428 89
+ 1417 5
= 1032 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1429 1435
imp 1436 89
= 18 1
imp 1437 1438
imp 1425 1439
s 512
s 1441
* 1442 1032
s 1443
= 169 1444
imp 1445 89
all 1446
imp 1447 89
* 1 1444
+ 1449 17
= 1123 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1448 1455
imp 1456 89
= 7 1444
imp 1458 89
all 1459
imp 1460 89
+ 1449 5
= 1123 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 1461 1467
imp 1468 89
imp 1469 104
imp 1457 1470
all 1471
* 283 1123
s 1473
= 169 1474
imp 1475 89
all 1476
imp 1477 89
* 1 1474
+ 1479 17
= 1174 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
imp 1478 1485
imp 1486 89
= 7 1474
imp 1488 89
all 1489
imp 1490 89
+ 1479 5
= 1174 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 1499 104
imp 1487 1500
all 1501
all 1502
v n14
= 1504 462
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 460 1509
imp 1510 89
= 1504 617
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
imp 616 1516
imp 1517 89
imp 1518 104
imp 1511 1519
all 1520
all 1521
all 1522
spec 630 755 927
spec 1523 690 1524
spec 1503 283 1525
spec 1472 8 1526
spec 1440 17 1527
* 561 755
s 1529
= 169 1530
imp 1531 89
all 1532
imp 1533 89
* 1 1530
+ 1535 17
= 959 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 1534 1541
imp 1542 89
= 562 512
imp 1544 89
all 1545
imp 1546 89
= 1374 519
imp 1548 89
all 1549
imp 1550 89
* 563 959
s 1552
= 665 1553
imp 1554 89
all 1555
imp 1556 89
* 1 1553
+ 1558 112
= 1032 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1557 1564
imp 1565 89
* 563 690
s 1567
= 7 1568
imp 1569 89
all 1570
imp 1571 89
* 1 1568
+ 1573 5
= 755 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1572 1579
imp 1580 89
s 135
+ 1582 1
= 1583 1412
imp 1584 89
all 1585
imp 1586 89
+ 1417 135
= 1032 1588
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
imp 1587 1593
imp 1594 89
imp 1581 1595
imp 1566 1596
imp 1551 1597
+ 1441 1
= 1599 690
imp 1600 89
all 1601
imp 1602 89
* 1441 1032
s 1604
= 169 1605
imp 1606 89
all 1607
imp 1608 89
* 1 1605
+ 1610 17
= 1123 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1609 1616
imp 1617 89
* 1441 755
s 1619
= 7 1620
imp 1621 89
all 1622
imp 1623 89
* 1 1620
+ 1625 5
= 959 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1624 1631
imp 1632 89
= 781 1444
imp 1634 89
all 1635
imp 1636 89
+ 1449 18
= 1123 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1637 1643
imp 1644 89
imp 1633 1645
imp 1618 1646
imp 1603 1647
all 1648
= 665 755
imp 1650 89
all 1651
imp 1652 89
= 7 1027
imp 1654 89
all 1655
imp 1656 89
+ 1033 5
= 1032 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1657 1663
imp 1664 89
* 782 1123
s 1666
= 781 1667
imp 1668 89
all 1669
imp 1670 89
* 1 1667
+ 1672 18
= 1174 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
imp 1671 1678
imp 1679 89
imp 1665 1680
imp 1487 1681
imp 1653 1682
all 1683
all 1684
spec 1685 112 927
spec 1649 5 1686
spec 1598 1 1687
mp 1547 1688 927
mp 1543 1689 927
mp 1350 1690 927
mp 1406 1528 1691
mp 1394 1692 927
+ 127 51
+ 1694 1
= 1695 18
imp 1696 89
all 1697
imp 1698 89
= 562 1694
imp 1700 89
all 1701
imp 1702 89
+ 364 51
= 1374 1704
imp 1705 89
all 1706
imp 1707 89
+ 1704 1
= 1709 5
imp 1710 89
all 1711
imp 1712 89
imp 1713 1378
imp 1708 1714
= 1599 17
imp 1716 89
all 1717
imp 1718 89
= 1599 5
imp 1720 89
all 1721
imp 1722 89
imp 108 1723
imp 1719 1724
all 1725
+ 112 51
spec 125 283 927
spec 1726 1727 1728
spec 1715 8 1729
= 283 1727
= 561 1
imp 1732 1378
spec 110 283 927
spec 1733 1727 1734
+ 51 112
= 1 1694
+ 1 127
= 128 1738
spec 15 112 927
spec 1739 51 1740
refl 1727
law 1742
subst 1737 1727 1736 1741 1743
= 1694 1
+ 112 0
s 1746
+ 127 0
s 1748
= 1749 193
add0 112
law 1751
refl 1747
law 1753
subst 1750 1746 112 1752 1754
addS 112 0
law 1756
subst 1745 1747 283 1755 1757
subst 1737 1727 283 1758 1743
subst 1732 1727 1736 1741 1759
subst 1732 1736 1727 1744 1760
mp 1731 1735 1761
mp 1703 1730 1762
= 19 18
imp 1764 89
all 1765
imp 1766 89
= 1709 1407
imp 1768 89
all 1769
imp 1770 89
+ 1407 1
= 1772 5
imp 1773 89
all 1774
imp 1775 89
imp 1776 1713
imp 1771 1777
+ 512 51
+ 1779 1
= 1780 17
imp 1781 89
all 1782
imp 1783 89
= 1780 5
imp 1785 89
all 1786
imp 1787 89
imp 108 1788
imp 1784 1789
all 1790
spec 125 1727 927
spec 1791 8 1792
spec 1778 8 1793
= 128 17
imp 1795 89
all 1796
imp 1797 89
+ 364 1
= 1799 112
imp 1800 89
all 1801
imp 1802 89
= 1709 135
imp 1804 89
all 1805
imp 1806 89
imp 229 1807
imp 1803 1808
+ 512 1
= 1810 127
imp 1811 89
all 1812
imp 1813 89
+ 512 17
+ 1815 1
+ 127 5
= 1816 1817
imp 1818 89
all 1819
imp 1820 89
imp 108 1821
imp 1814 1822
all 1823
+ 519 1
= 1825 112
imp 1826 89
all 1827
imp 1828 89
+ 519 17
+ 1830 1
= 1831 135
imp 1832 89
all 1833
imp 1834 89
imp 108 1835
imp 1829 1836
all 1837
all 1838
spec 144 112 927
spec 1839 5 1840
spec 1824 51 1841
spec 1809 1 1842
= 7 1553
imp 1844 89
all 1845
imp 1846 89
+ 1558 5
= 1032 1848
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
imp 1847 1853
imp 1854 89
= 1799 5
imp 1856 89
all 1857
imp 1858 89
imp 1855 1859
= 128 512
imp 1861 89
all 1862
imp 1863 89
= 128 561
imp 1865 89
all 1866
imp 1867 89
= 1799 563
imp 1869 89
all 1870
imp 1871 89
imp 1378 1859
imp 1872 1873
= 1810 17
imp 1875 89
all 1876
imp 1877 89
= 1810 5
imp 1879 89
all 1880
imp 1881 89
imp 108 1882
imp 1878 1883
all 1884
spec 125 112 927
spec 1885 283 1886
spec 1874 364 1887
spec 102 112 927
mp 1868 1888 1889
mp 1547 1890 927
mp 1864 927 1891
spec 1860 5 1892
mp 1543 1893 927
mp 1798 1843 1894
imp 1581 229
imp 1551 1896
= 169 690
imp 1898 89
all 1899
imp 1900 89
imp 1314 229
imp 1901 1902
all 1903
spec 1904 112 927
spec 1897 1 1905
mp 1547 1906 927
mp 1350 1907 927
mp 229 1895 1908
mp 1699 1794 1909
= 8 8
imp 1438 1776
spec 110 8 927
spec 1912 8 1913
refl 8
law 1915
mp 1911 1914 1916
mp 1767 1910 1917
mp 1699 1763 1918
subst 1378 8 17 1693 1919
mp 1373 927 1920
intro 1921
gen 1922
mp 1352 1369 1923
intro 1924
dne 1925
mp 1335 927 1926
intro 1927
gen 1928
mp 1299 1331 1929
intro 1930
dne 1931
intro 1932
gen 1933
intro 1934
intro 1935
gen 1936
mp 1261 1285 1937
mp 1229 1240 1938
intro 1939
intro 1940
intro 1941
intro 1942
gen 1943
gen 1944
gen 1945
gen 1946
gen 1947
gen 1948
mp 821 1225 1949
intro 1950
imp 363 268
imp 229 1952
all 1953
+ 364 17
+ 1955 1
= 1956 5
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
imp 1954 1961
imp 1962 89
imp 1963 89
imp 229 1964
imp 1965 89
imp 1966 89
all 1967
+ 512 112
+ 1969 1
= 1970 5
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 271 1975
imp 1976 89
imp 1977 89
imp 229 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
spec 281 113 927
spec 1983 5 1984
* 563 5
s 1986
= 562 1987
imp 1988 89
all 1989
imp 1990 89
* 1 1987
+ 1992 127
= 17 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1991 1998
imp 1999 89
= 169 519
imp 2001 89
all 2002
imp 2003 89
imp 1116 325
imp 2004 2005
all 2006
all 2007
imp 2008 89
imp 2000 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 699 650
imp 683 2018
all 2019
all 2020
imp 2021 89
all 2022
= 8 364
imp 2024 89
all 2025
imp 2026 89
imp 2027 268
imp 229 2028
all 2029
imp 1116 650
imp 2004 2031
all 2032
all 2033
imp 2034 89
all 2035
imp 2036 89
imp 1882 2037
imp 2030 2038
imp 229 2039
= 1825 5
imp 2041 89
all 2042
imp 2043 89
imp 1314 650
imp 511 2045
all 2046
all 2047
imp 2048 89
all 2049
imp 2050 89
imp 2044 2051
imp 271 2052
imp 229 2053
all 2054
+ 690 1
= 2056 5
imp 2057 89
all 2058
imp 2059 89
= 1032 521
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 518 2065
imp 2066 89
imp 2067 650
imp 511 2068
all 2069
all 2070
imp 2071 89
all 2072
imp 2073 89
imp 2060 2074
imp 271 2075
imp 229 2076
all 2077
all 2078
spec 663 127 927
spec 2079 112 2080
spec 2055 17 2081
spec 2040 1 2082
mp 229 2083 927
mp 1954 2084 927
= 1799 1955
imp 2086 89
all 2087
imp 2088 89
= 1810 1969
imp 2090 89
all 2091
imp 2092 89
imp 1974 1882
imp 2093 2094
= 1825 17
imp 2096 89
all 2097
imp 2098 89
imp 108 2044
imp 2099 2100
all 2101
spec 125 127 927
spec 2102 1817 2103
spec 2095 1 2104
= 1817 1817
spec 2087 5 927
refl 1817
law 2108
mp 2106 2107 2109
intro 2110
mp 2089 2105 2111
mp 1960 2112 927
mp 1859 2085 2113
* 1441 5
s 2115
= 1374 2116
imp 2117 89
all 2118
imp 2119 89
* 1 2116
+ 2121 364
= 17 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 2120 2127
imp 2128 89
imp 1314 325
imp 1901 2130
all 2131
all 2132
imp 2133 89
imp 2129 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
* 563 112
s 2143
= 562 2144
imp 2145 89
all 2146
imp 2147 89
* 1 2144
+ 2149 127
= 5 2150
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
imp 2148 2155
imp 2156 89
= 127 737
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 735 2162
imp 2163 89
= 112 737
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 735 2169
imp 2170 89
imp 2164 2171
imp 2004 2172
all 2173
all 2174
imp 2175 89
imp 2157 2176
imp 2177 89
imp 2178 89
all 2179
imp 2027 416
imp 229 2181
all 2182
= 8 512
imp 2184 89
all 2185
imp 2186 89
imp 2187 497
imp 229 2188
all 2189
* 1441 127
s 2191
= 169 2192
imp 2193 89
all 2194
imp 2195 89
* 1 2192
+ 2197 17
= 5 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2196 2203
imp 2204 89
= 364 521
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 518 2210
imp 2211 89
imp 2212 535
imp 1901 2213
all 2214
all 2215
imp 2216 89
imp 2205 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 264 2222
imp 2190 2223
imp 493 2224
imp 264 368
imp 229 2226
all 2227
= 169 384
imp 2229 89
all 2230
imp 2231 89
+ 873 17
= 5 2233
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
imp 2232 2238
imp 2239 89
= 512 692
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 689 2245
imp 2246 89
= 112 692
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 689 2252
imp 2253 89
imp 2247 2254
imp 511 2255
all 2256
all 2257
imp 2258 89
imp 2240 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 363 2264
imp 2228 2265
imp 359 2266
all 2267
spec 551 1 927
spec 550 5 2269
spec 2268 112 2270
spec 2225 17 2271
mp 225 2272 927
mp 2183 2273 927
= 1970 17
imp 2275 89
all 2276
imp 2277 89
= 113 1969
imp 2279 89
all 2280
imp 2281 89
+ 519 127
= 128 2283
imp 2284 89
all 2285
imp 2286 89
+ 2283 1
= 2288 5
imp 2289 89
all 2290
imp 2291 89
imp 2292 635
imp 2287 2293
= 1799 17
imp 2295 89
all 2296
imp 2297 89
imp 108 1859
imp 2298 2299
all 2300
spec 125 17 927
spec 2301 1955 2302
spec 2294 5 2303
+ 17 364
= 2305 1955
spec 2280 364 927
+ 1 112
= 113 2308
spec 15 17 927
spec 2309 364 2310
mp 2306 2307 2311
intro 2312
mp 2282 2304 2313
mp 2278 2314 927
mp 117 2274 2315
s 519
* 2317 5
s 2318
= 1599 2319
imp 2320 89
all 2321
imp 2322 89
* 1 2319
+ 2324 512
= 17 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2323 2330
imp 2331 89
= 169 755
imp 2333 89
all 2334
imp 2335 89
* 168 959
s 2337
= 7 2338
imp 2339 89
all 2340
imp 2341 89
* 1 2338
+ 2343 5
= 1032 2344
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
imp 2342 2349
imp 2350 89
imp 2351 325
imp 2336 2352
all 2353
all 2354
imp 2355 89
imp 2332 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
spec 2362 1 927
imp 1116 2171
imp 2004 2366
all 2367
all 2368
imp 2369 89
imp 2157 2370
imp 2371 89
spec 2137 17 927
mp 2157 927 927
= 665 690
imp 2375 89
all 2376
imp 2377 89
= 364 772
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 770 2383
imp 2384 89
= 127 772
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 770 2390
imp 2391 89
imp 2385 2392
imp 2378 2393
= 364 692
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 689 2399
imp 2400 89
imp 2247 2401
imp 2336 2402
all 2403
spec 2404 5 927
spec 2394 1 2405
mp 2004 2406 927
= 7 954
imp 2408 89
all 2409
imp 2410 89
+ 960 5
= 959 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 2411 2417
imp 2418 89
imp 2419 2385
imp 2378 2420
imp 2351 2247
imp 2336 2422
all 2423
spec 2424 5 927
spec 2421 1 2425
mp 2004 2426 927
mp 1116 2427 927
mp 2164 2407 2428
intro 2429
intro 2430
gen 2431
gen 2432
mp 2369 2374 2433
intro 2434
mp 2372 2373 2435
intro 2436
mp 2139 2365 2437
intro 2438
intro 2439
mp 2175 927 927
intro 2441
intro 2442
mp 2177 927 2443
intro 2444
dne 2445
mp 2175 2440 2446
intro 2447
intro 2374
intro 2449
mp 2177 927 2450
intro 2451
dne 2452
mp 2157 2448 2453
intro 2454
mp 2178 2455 927
mp 2364 927 2456
intro 2457
gen 2458
mp 2180 2316 2459
intro 2460
dne 2461
mp 2142 927 2462
intro 2463
gen 2464
mp 2023 2114 2465
intro 2466
dne 2467
intro 2468
mp 1960 927 927
intro 2470
intro 2471
mp 1962 927 2472
intro 2473
dne 2474
mp 1960 2469 2475
intro 2476
mp 1954 927 927
intro 2478
intro 2479
mp 1962 927 2480
intro 2481
dne 2482
mp 1954 2477 2483
intro 2484
mp 1963 927 927
intro 2486
intro 2487
mp 1965 927 2488
intro 2489
dne 2490
mp 1963 2485 2491
intro 2492
mp 229 927 927
intro 2494
intro 2495
mp 1965 927 2496
intro 2497
dne 2498
mp 229 2493 2499
intro 2500
mp 1966 2501 927
mp 2017 927 2502
intro 2503
gen 2504
mp 1968 1985 2505
intro 2506
dne 2507
gen 2508
gen 2509
gen 2510
gen 2511
mp 716 1951 2512
intro 2513
imp 699 2171
imp 807 2515
all 2516
all 2517
imp 2518 89
all 2519
imp 2520 89
imp 264 2521
all 2522
spec 2522 5 927
mp 1234 2524 1236
intro 2525
= 169 561
imp 2527 89
all 2528
imp 2529 89
imp 2530 2515
all 2531
all 2532
imp 2533 89
all 2534
imp 2535 89
imp 423 2536
imp 2522 2537
all 2538
= 169 0
imp 2540 89
all 2541
imp 2542 89
imp 2543 651
all 2544
all 2545
imp 2546 89
all 2547
imp 2548 89
imp 1265 2549
ind 2522
= 0 318
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 307 2556
imp 2557 89
imp 744 2558
imp 2543 2559
all 2560
all 2561
spec 2547 0 927
= 169 17
imp 2564 89
all 2565
imp 2566 89
spec 181 5 927
= 665 0
imp 2569 89
all 2570
imp 2571 89
= 665 5
imp 2573 89
all 2574
imp 2575 89
imp 97 2576
imp 2572 2577
= 562 17
imp 2579 89
all 2580
imp 2581 89
= 562 5
imp 2583 89
all 2584
imp 2585 89
imp 108 2586
imp 2582 2587
all 2588
spec 125 6 927
spec 2589 0 2590
spec 2578 5 2591
mp 2543 2592 927
spec 97 5 927
mp 1265 2593 2594
mp 2567 2568 2595
intro 2596
dne 2597
intro 2598
intro 2599
gen 2600
gen 2601
mp 2562 2563 2602
intro 2603
intro 2604
mp 2550 2551 2605
mp 264 927 927
= 169 563
imp 2608 89
all 2609
imp 2610 89
imp 1116 535
imp 2611 2612
all 2613
all 2614
imp 2615 89
all 2616
imp 2617 89
imp 779 89
all 2619
imp 699 89
all 2621
imp 2622 89
= 755 318
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 307 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
all 2633
spec 335 364 927
spec 2634 127 2635
spec 2623 5 2636
= 169 1441
imp 2638 89
all 2639
imp 2640 89
imp 1314 2254
imp 2641 2642
all 2643
all 2644
imp 2645 89
all 2646
imp 2647 89
* 561 364
s 2649
= 169 2650
imp 2651 89
all 2652
imp 2653 89
* 1 2650
+ 2655 17
= 5 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 2654 2661
imp 2662 89
imp 2401 2254
imp 683 2664
all 2665
all 2666
imp 2667 89
imp 2663 2668
imp 2669 89
imp 2670 89
all 2671
= 216 364
imp 2673 89
all 2674
imp 2675 89
= 59 512
imp 2677 89
all 2678
imp 2679 89
imp 2027 2680
imp 229 2681
all 2682
* 563 512
s 2684
= 169 2685
imp 2686 89
all 2687
imp 2688 89
* 1 2685
+ 2690 17
= 5 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2689 2696
imp 2697 89
= 512 1109
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 1107 2703
imp 2704 89
= 112 1109
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 1107 2710
imp 2711 89
imp 2705 2712
imp 2004 2713
all 2714
all 2715
imp 2716 89
imp 2698 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2027 2722
imp 2683 2723
imp 2676 2724
= 216 512
imp 2726 89
all 2727
imp 2728 89
= 59 519
imp 2730 89
all 2731
imp 2732 89
imp 264 2733
imp 229 2734
all 2735
= 5 861
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 859 2741
imp 2742 89
= 519 1307
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 1305 2748
imp 2749 89
= 112 1307
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 1305 2755
imp 2756 89
imp 2750 2757
imp 511 2758
all 2759
all 2760
imp 2761 89
imp 2743 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2187 2767
imp 2736 2768
imp 2729 2769
all 2770
= 690 521
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 518 2776
imp 2777 89
imp 2778 535
imp 511 2779
all 2780
all 2781
imp 2782 89
imp 507 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 264 2788
imp 500 2789
imp 493 2790
all 2791
all 2792
spec 551 5 927
spec 2793 112 2794
spec 2771 17 2795
spec 2725 1 2796
mp 359 2797 927
= 8 519
imp 2799 89
all 2800
imp 2801 89
imp 2802 2680
imp 229 2803
spec 2804 1 927
mp 229 2805 927
= 25 364
imp 2807 89
all 2808
imp 2809 89
imp 1859 108
imp 2810 2811
spec 125 1 927
spec 124 112 2813
spec 2812 364 2814
mp 363 2815 927
mp 1864 2816 927
mp 2187 2806 2817
intro 2818
intro 2819
gen 2820
mp 371 2798 2821
= 1825 127
imp 2823 89
all 2824
imp 2825 89
= 25 690
imp 2827 89
all 2828
imp 2829 89
imp 2060 108
imp 2830 2831
spec 124 512 2813
spec 2832 112 2833
= 8 690
imp 2835 89
all 2836
imp 2837 89
imp 1350 2838
= 8 755
imp 2840 89
all 2841
imp 2842 89
imp 1116 2843
all 2844
= 8 959
imp 2846 89
all 2847
imp 2848 89
imp 1362 2849
all 2850
all 2851
spec 556 512 927
spec 2852 364 2853
spec 2845 17 2854
spec 2839 1 2855
mp 779 2856 927
mp 2802 2834 2857
mp 2826 2858 927
mp 363 2822 2859
= 169 2317
imp 2861 89
all 2862
imp 2863 89
imp 2351 2712
imp 2864 2865
all 2866
all 2867
imp 2868 89
all 2869
imp 2870 89
spec 2869 1 927
= 5 364
imp 2873 89
= 665 519
imp 2875 89
all 2876
imp 2877 89
= 512 1290
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 1289 2883
imp 2884 89
= 127 1290
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 1289 2890
imp 2891 89
imp 2885 2892
imp 2878 2893
= 364 1307
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 1305 2899
imp 2900 89
imp 2750 2901
imp 1901 2902
all 2903
spec 2904 5 927
spec 2894 1 2905
mp 683 2906 927
imp 1665 2885
imp 2878 2908
* 168 1032
s 2910
= 7 2911
imp 2912 89
all 2913
imp 2914 89
* 1 2911
+ 2916 5
= 1123 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 2915 2922
imp 2923 89
imp 2924 2750
imp 1901 2925
all 2926
spec 2927 5 927
spec 2909 1 2928
mp 683 2929 927
mp 1314 2930 927
mp 2401 2907 2931
intro 2932
= 25 512
imp 2934 89
all 2935
imp 2936 89
= 17 1
imp 2938 89
imp 2939 2576
imp 121 2940
spec 210 5 927
spec 2941 364 2942
= 665 6
imp 2944 89
all 2945
imp 2946 89
imp 2947 121
spec 252 5 927
spec 2948 364 2949
mp 2641 2950 927
mp 2937 2943 2951
mp 2874 2952 927
mp 683 2933 2953
mp 2254 927 2954
intro 2955
* 6 690
s 2957
= 169 2958
imp 2959 89
all 2960
imp 2961 89
* 1 2958
+ 2963 17
= 127 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 2962 2969
imp 2970 89
= 1 17
refl 5
law 2973
subst 2972 5 364 927 2974
* 2317 690
s 2976
= 7 2977
imp 2978 89
all 2979
imp 2980 89
* 1 2977
+ 2982 5
= 127 2983
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
imp 2981 2988
imp 2989 89
= 562 1620
imp 2991 89
all 2992
imp 2993 89
+ 1625 127
= 959 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
imp 2994 3000
imp 3001 89
* 2317 959
s 3003
= 1374 3004
imp 3005 89
all 3006
imp 3007 89
* 1 3004
+ 3009 364
= 1032 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3008 3015
imp 3016 89
= 7 3004
imp 3018 89
all 3019
imp 3020 89
+ 3009 5
= 1032 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 3021 3027
imp 3028 89
= 127 1
imp 3029 3030
imp 3017 3031
s 690
* 3033 1032
s 3034
= 169 3035
imp 3036 89
all 3037
imp 3038 89
* 1 3035
+ 3040 17
= 1123 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 3039 3046
imp 3047 89
= 7 3035
imp 3049 89
all 3050
imp 3051 89
+ 3040 5
= 1123 3053
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 3052 3058
imp 3059 89
imp 3060 104
imp 3048 3061
all 3062
spec 1503 364 1525
spec 3063 112 3064
spec 3032 1 3065
mp 3002 3066 927
mp 1633 3067 927
subst 2990 112 1 3068 927
intro 3069
* 6 959
s 3071
= 169 3072
imp 3073 89
all 3074
imp 3075 89
* 1 3072
+ 3077 17
= 1032 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3076 3083
imp 3084 89
= 1 512
refl 364
law 3087
subst 3086 364 5 2975 3088
subst 3085 5 364 3089 927
mp 1633 3070 3090
subst 2971 364 5 2975 3091
mp 2254 927 3092
intro 3093
mp 2874 2956 3094
intro 3095
dne 3096
intro 3097
intro 3098
gen 3099
gen 3100
mp 2645 2872 3101
intro 3102
intro 3103
mp 2667 927 927
intro 3105
intro 3106
mp 2669 927 3107
intro 3108
dne 3109
mp 2667 3104 3110
intro 3111
mp 2663 927 927
intro 3113
intro 3114
mp 2669 927 3115
intro 3116
dne 3117
mp 2663 3112 3118
intro 3119
mp 2670 3120 927
mp 2871 927 3121
intro 3122
gen 3123
mp 2672 2860 3124
intro 3125
dne 3126
mp 2648 927 3127
intro 3128
gen 3129
mp 2620 2637 3130
intro 3131
dne 3132
mp 2618 927 3133
intro 3134
gen 3135
mp 2520 2607 3136
intro 3137
dne 3138
intro 3139
= 25 168
imp 3141 89
all 3142
imp 3143 89
imp 186 108
imp 3144 3145
spec 124 193 2813
spec 3146 17 3147
spec 102 1 927
mp 102 3148 3149
mp 423 3150 927
mp 264 3140 3151
intro 3152
intro 3153
gen 3154
mp 2539 2606 3155
mp 2523 2526 3156
intro 3157
intro 3158
intro 3159
gen 3160
gen 3161
gen 3162
gen 3163
mp 664 2514 3164
intro 3165
+ 470 5
= 3167 364
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 616 3172
imp 3173 89
+ 470 17
= 3175 364
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 460 3180
imp 3181 89
= 665 2650
imp 3183 89
all 3184
imp 3185 89
* 2650 1
+ 3187 112
= 3188 512
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3186 3193
imp 3194 89
= 7 2650
imp 3196 89
all 3197
imp 3198 89
+ 3187 5
= 3200 512
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 3199 3205
imp 3206 89
imp 3207 2938
imp 3195 3208
* 2685 1
+ 3210 17
= 3211 519
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 2689 3216
imp 3217 89
= 7 2685
imp 3219 89
all 3220
imp 3221 89
+ 3210 5
= 3223 519
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 3222 3228
imp 3229 89
imp 3230 104
imp 3218 3231
all 3232
= 587 690
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 586 3238
imp 3239 89
= 289 690
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 287 3245
imp 3246 89
imp 3247 104
imp 3240 3248
all 3249
all 3250
spec 606 127 927
spec 3251 302 3252
spec 3233 5 3253
spec 3209 1 3254
+ 2655 5
= 512 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3199 3261
imp 3262 89
imp 3263 3207
* 514 1
+ 3265 5
= 3266 519
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 518 3271
imp 3272 89
imp 528 3273
all 3274
= 690 318
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 307 3280
imp 3281 89
= 309 690
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 307 3287
imp 3288 89
imp 3282 3289
all 3290
all 3291
spec 611 127 927
spec 3292 112 3293
spec 3275 17 3294
spec 3264 5 3295
mp 469 3296 927
mp 3182 3255 3297
spec 3264 1 3295
mp 624 3299 927
mp 3174 3298 3300
intro 3301
intro 3302
gen 3303
gen 3304
gen 3305
gen 3306
gen 3307
mp 631 3166 3308
intro 3309
mp 307 927 927
intro 3311
intro 3312
mp 324 927 3313
intro 3314
dne 3315
mp 307 927 3316
mp 322 927 927
intro 3318
intro 3319
mp 324 927 3320
intro 3321
dne 3322
spec 3177 1 927
* 428 5
+ 3325 17
= 3326 1
= 1 364
refl 127
law 3329
subst 3328 127 318 927 3330
= 3326 42
= 470 461
spec 66 303 927
spec 3333 1 3334
refl 309
law 3336
subst 3332 308 317 3335 3337
subst 3327 318 127 3331 3338
mp 310 3324 3339
intro 3340
mp 3179 927 3341
intro 3342
gen 3343
mp 321 3323 3344
intro 3345
dne 3346
mp 313 3317 3347
intro 3348
intro 3349
gen 3350
gen 3351
gen 3352
gen 3353
mp 612 3310 3354
intro 3355
imp 573 89
all 3357
= 112 17
+ 568 17
= 569 3360
= 1738 2308
= 127 112
imp 3362 3363
+ 1 364
= 3365 13
= 364 5
imp 3366 3367
all 3368
spec 46 112 927
spec 3369 17 3370
spec 3364 568 3371
* 563 17
+ 3373 127
= 3374 1
= 512 1
* 563 1
+ 3377 112
+ 3373 112
= 3378 3379
= 1 5
imp 264 2938
imp 121 3382
spec 214 5 927
spec 3383 1 3384
= 665 563
imp 3386 89
all 3387
imp 3388 89
= 562 1441
imp 3390 89
all 3391
imp 3392 89
+ 1986 112
= 3394 512
+ 3377 127
= 3396 512
imp 3397 204
imp 3395 3398
imp 3393 3399
= 1374 2317
imp 3401 89
all 3402
imp 3403 89
+ 2115 127
= 3405 519
* 1441 1
+ 3407 364
= 3408 519
imp 3409 204
imp 3406 3410
imp 3404 3411
all 3412
= 1599 3033
imp 3414 89
all 3415
imp 3416 89
+ 2318 364
= 3418 690
* 2317 1
+ 3420 17
= 3421 690
imp 3422 204
imp 3419 3423
imp 3417 3424
all 3425
all 3426
s 755
= 562 3428
imp 3429 89
all 3430
imp 3431 89
* 3033 5
+ 3433 112
= 3434 755
* 3033 1
+ 3436 17
= 3437 755
imp 3438 204
imp 3435 3439
imp 3432 3440
all 3441
all 3442
all 3443
= 569 959
= 572 959
imp 3446 204
imp 3445 3447
imp 567 3448
all 3449
all 3450
all 3451
all 3452
spec 581 364 927
spec 3453 127 3454
spec 3444 17 3455
spec 3427 112 3456
spec 3413 1 3457
spec 3400 5 3458
mp 3389 3459 927
mp 573 3460 927
mp 570 3461 927
mp 108 3385 3462
= 1374 1441
imp 3464 89
all 3465
imp 3466 89
= 3374 512
= 3378 512
imp 3469 264
imp 3468 3470
imp 3467 3471
= 1599 2317
imp 3473 89
all 3474
imp 3475 89
+ 2115 364
= 3477 519
+ 3407 127
= 3479 519
imp 3480 204
imp 3478 3481
imp 3476 3482
all 3483
+ 2317 1
= 3485 3033
imp 3486 89
all 3487
imp 3488 89
+ 2318 512
= 3490 690
imp 3491 3423
imp 3489 3492
all 3493
all 3494
spec 3444 112 3455
spec 3495 17 3496
spec 3484 5 3497
spec 3472 1 3498
mp 567 3499 927
mp 570 3500 927
mp 573 3501 927
mp 204 3463 3502
subst 2972 5 1 3503 2974
refl 1
law 3505
subst 3381 1 5 3504 3506
refl 3360
law 3508
subst 3380 5 1 3507 3509
= 1 3394
refl 572
law 3512
subst 3511 572 364 927 3513
subst 3376 572 3360 3510 3514
subst 3375 364 3360 3515 927
mp 3361 3372 3516
mp 3359 927 3517
intro 3518
gen 3519
mp 3358 927 3520
intro 3521
dne 3522
mp 37 927 3523
intro 3524
gen 3525
mp 590 927 3526
intro 3527
dne 3528
intro 3529
mp 598 927 927
intro 3531
intro 3532
mp 600 927 3533
intro 3534
dne 3535
mp 598 3530 3536
intro 3537
mp 287 927 927
intro 3539
intro 3540
mp 600 927 3541
intro 3542
dne 3543
mp 287 3538 3544
intro 3545
mp 601 3546 927
intro 3547
mp 591 927 927
intro 3549
intro 3550
mp 593 927 3551
intro 3552
dne 3553
mp 591 3548 3554
intro 3555
mp 586 927 927
intro 3557
intro 3558
mp 593 927 3559
intro 3560
dne 3561
mp 586 3556 3562
intro 3563
mp 594 3564 927
intro 3565
intro 3566
gen 3567
gen 3568
gen 3569
gen 3570
mp 607 3356 3571
intro 3572
s 3374
+ 3574 1
= 3575 3374
imp 3576 89
all 3577
imp 3578 89
spec 181 569 927
+ 3394 1
= 3581 3374
imp 3582 89
all 3583
imp 3584 89
= 3575 3394
imp 3586 89
all 3587
imp 3588 89
* 1441 112
+ 3590 364
s 3591
+ 3592 1
* 1441 17
+ 3594 127
= 3593 3595
imp 3596 89
all 3597
imp 3598 89
+ 3595 1
= 3600 5
imp 3601 89
all 3602
imp 3603 89
= 3593 5
imp 3605 89
all 3606
imp 3607 89
imp 3604 3608
imp 3599 3609
* 2317 127
+ 3611 512
s 3612
+ 3613 1
= 3614 17
imp 3615 89
all 3616
imp 3617 89
= 3614 5
imp 3619 89
all 3620
imp 3621 89
imp 108 3622
imp 3618 3623
all 3624
s 569
spec 125 3626 927
spec 3625 572 3627
spec 3610 569 3628
+ 3373 563
+ 3630 1
= 3631 3394
imp 3632 89
all 3633
imp 3634 89
= 3575 3630
imp 3636 89
all 3637
imp 3638 89
+ 3590 1441
= 3593 3640
imp 3641 89
all 3642
imp 3643 89
+ 3640 1
= 3645 5
imp 3646 89
all 3647
imp 3648 89
imp 3649 3608
imp 3644 3650
+ 568 561
spec 3625 3652 3627
spec 3651 572 3653
+ 3373 561
+ 3655 1
= 3656 3630
imp 3657 89
all 3658
imp 3659 89
= 3575 3655
imp 3661 89
all 3662
imp 3663 89
+ 3590 563
= 3593 3665
imp 3666 89
all 3667
imp 3668 89
+ 3665 1
= 3670 5
imp 3671 89
all 3672
imp 3673 89
imp 3674 3608
imp 3669 3675
+ 568 283
spec 3625 3677 3627
spec 3676 3652 3678
= 3626 3677
= 3574 1
imp 3681 3608
spec 110 3626 927
spec 3682 3677 3683
= 1 3655
addS 568 112
law 3686
refl 3677
law 3688
subst 3685 3677 3626 3687 3689
mp 3680 3684 3690
mp 3664 3679 3691
+ 3373 1
= 3693 3373
imp 3694 89
all 3695
imp 3696 89
+ 3590 1
= 3698 3590
imp 3699 89
all 3700
imp 3701 89
+ 3590 5
= 3670 3703
imp 3704 89
all 3705
imp 3706 89
imp 1378 3707
imp 3702 3708
+ 3611 1
= 3710 3611
imp 3711 89
all 3712
imp 3713 89
+ 3611 17
+ 3715 1
+ 3611 5
= 3716 3717
imp 3718 89
all 3719
imp 3720 89
imp 108 3721
imp 3714 3722
all 3723
* 3033 364
+ 3725 1
= 3726 112
imp 3727 89
all 3728
imp 3729 89
+ 3725 17
+ 3731 1
= 3732 135
imp 3733 89
all 3734
imp 3735 89
imp 108 3736
imp 3730 3737
all 3738
all 3739
spec 144 568 927
spec 3740 568 3741
spec 3724 283 3742
spec 3709 561 3743
spec 92 568 927
mp 3697 3744 3745
mp 567 3746 927
mp 3660 3692 3747
mp 3639 3654 3748
+ 1986 1
= 3750 3394
imp 3751 89
all 3752
imp 3753 89
= 3631 1986
imp 3755 89
all 3756
imp 3757 89
= 3645 3594
imp 3759 89
all 3760
imp 3761 89
+ 3594 1
= 3763 5
imp 3764 89
all 3765
imp 3766 89
imp 3767 3649
imp 3762 3768
+ 3611 2317
+ 3770 1
= 3771 17
imp 3772 89
all 3773
imp 3774 89
= 3771 5
imp 3776 89
all 3777
imp 3778 89
imp 108 3779
imp 3775 3780
all 3781
spec 125 3652 927
spec 3782 571 3783
spec 3769 572 3784
* 563 168
+ 3786 1
= 3787 1986
imp 3788 89
all 3789
imp 3790 89
= 3631 3786
imp 3792 89
all 3793
imp 3794 89
* 1441 283
= 3645 3796
imp 3797 89
all 3798
imp 3799 89
+ 3796 1
= 3801 5
imp 3802 89
all 3803
imp 3804 89
imp 3805 3649
imp 3800 3806
* 561 6
spec 3782 3808 3783
spec 3807 571 3809
= 3652 3808
= 3630 1
imp 3812 3649
spec 110 3652 927
spec 3813 3808 3814
= 1 3786
mulS 561 5
law 3817
refl 3808
law 3819
subst 3816 3808 3652 3818 3820
mp 3811 3815 3821
mp 3795 3810 3822
= 1374 563
imp 3824 89
all 3825
imp 3826 89
= 1599 1441
imp 3828 89
all 3829
imp 3830 89
= 3801 2115
imp 3832 89
all 3833
imp 3834 89
imp 2576 3835
imp 3831 3836
= 3485 2317
imp 3838 89
all 3839
imp 3840 89
* 2317 17
+ 3842 1
= 3843 2318
imp 3844 89
all 3845
imp 3846 89
imp 108 3847
imp 3841 3848
all 3849
+ 3033 1
= 3851 112
imp 3852 89
all 3853
imp 3854 89
* 3033 17
+ 3856 1
= 3857 148
imp 3858 89
all 3859
imp 3860 89
imp 108 3861
imp 3855 3862
all 3863
all 3864
spec 157 561 927
spec 3865 561 3866
spec 3850 6 3867
spec 3837 1 3868
spec 92 561 927
mp 3827 3869 3870
mp 186 3871 927
mp 3791 3823 3872
mp 3758 3785 3873
= 572 572
spec 3752 17 927
mp 3875 3876 3513
intro 3877
mp 3754 3874 3878
mp 3635 3749 3879
mp 3589 3629 3880
= 572 569
= 3394 1
imp 3883 3604
spec 110 572 927
spec 3884 569 3885
= 1 3374
refl 569
law 3888
subst 3887 569 364 927 3889
subst 3883 364 569 3890 927
mp 3882 3886 3891
mp 3585 3881 3892
mp 3579 3580 3893
intro 3894
imp 204 89
spec 559 1 927
spec 558 5 3897
mp 3896 3898 927
mp 186 3895 3899
intro 3900
dne 3901
intro 3902
intro 3903
intro 3904
gen 3905
gen 3906
gen 3907
gen 3908
gen 3909
gen 3910
mp 582 3573 3911
intro 3912
imp 3381 89
spec 210 1 927
spec 209 5 3915
imp 272 264
spec 206 5 927
spec 3917 1 3918
mp 200 3919 927
mp 204 3916 3920
imp 2938 121
spec 110 5 927
spec 3922 1 3923
subst 3381 1 5 927 3506
mp 104 3924 3925
mp 108 927 3926
intro 3927
mp 3914 3921 3928
intro 3929
gen 3930
gen 3931
mp 560 3913 3932
intro 3933
+ 5 317
= 3935 127
spec 2808 317 927
* 5 428
+ 17 3938
= 3939 1
= 25 42
spec 15 5 927
spec 3941 317 3942
subst 3940 318 127 3331 3943
mp 3936 3937 3944
intro 3945
mp 2810 927 3946
intro 3947
gen 3948
mp 321 3323 3949
intro 3950
dne 3951
intro 3952
gen 3953
gen 3954
gen 3955
gen 3956
mp 557 3934 3957
intro 3958
= 7 127
imp 3960 89
all 3961
imp 3962 89
* 6 364
s 3964
* 3965 1
* 2650 17
s 3967
= 3966 3968
imp 3969 89
all 3970
imp 3971 89
imp 3963 3972
all 3973
imp 3974 89
all 3975
imp 204 368
imp 229 3977
all 3978
* 6 512
s 3980
* 3981 1
* 766 17
s 3983
= 3982 3984
imp 3985 89
all 3986
imp 3987 89
imp 423 3988
all 3989
imp 3990 89
all 3991
imp 3992 89
imp 3979 3993
imp 359 3994
spec 442 17 927
spec 3995 5 3996
mp 493 3997 927
mp 500 3998 927
+ 2655 112
= 5 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3186 4005
imp 4006 89
imp 699 2254
imp 683 4008
all 4009
all 4010
imp 4011 89
imp 4007 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
s 3325
* 427 364
+ 4019 17
* 4018 4020
+ 364 4021
= 4022 462
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
imp 460 4027
imp 4028 89
* 2685 112
s 4030
* 2684 519
+ 4032 127
* 4031 4033
+ 519 4034
= 4035 521
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 518 4040
imp 4041 89
imp 528 4042
imp 511 4043
all 4044
all 4045
imp 4046 89
imp 4029 4047
imp 4048 89
s 308
* 302 127
+ 4051 5
* 4050 4052
+ 127 4053
spec 4015 4054 927
= 25 427
imp 4056 89
all 4057
imp 4058 89
imp 121 2947
spec 175 5 927
spec 4060 302 4061
= 128 427
imp 4063 89
all 4064
imp 4065 89
= 25 127
imp 4067 89
all 4068
imp 4069 89
= 113 364
imp 4071 89
all 4072
imp 4073 89
imp 1859 121
imp 4074 4075
imp 108 635
imp 1798 4077
all 4078
spec 125 5 927
spec 4079 112 4080
spec 4076 302 4081
mp 4070 4082 927
+ 822 1
= 4084 427
imp 4085 89
all 4086
imp 4087 89
= 128 822
imp 4089 89
all 4090
imp 4091 89
= 1799 717
imp 4093 89
all 4094
imp 4095 89
+ 717 1
= 4097 5
imp 4098 89
all 4099
imp 4100 89
imp 4101 1859
imp 4096 4102
* 51 112
spec 1885 4104 1886
spec 4103 302 4105
= 112 4104
imp 3030 1859
spec 110 112 927
spec 4108 4104 4109
= 1 822
spec 56 112 927
refl 4104
law 4113
subst 4111 4104 112 4112 4114
mp 4107 4110 4115
mp 4092 4106 4116
= 128 127
imp 4118 89
all 4119
imp 4120 89
= 216 283
imp 4122 89
all 4123
imp 4124 89
= 216 561
imp 4126 89
all 4127
imp 4128 89
= 4097 568
imp 4130 89
all 4131
imp 4132 89
imp 1859 4133
imp 4129 4134
= 216 563
imp 4136 89
all 4137
imp 4138 89
* 51 17
+ 4140 1
= 4141 1986
imp 4142 89
all 4143
imp 4144 89
imp 108 4145
imp 4139 4146
all 4147
= 4141 148
imp 4149 89
all 4150
imp 4151 89
imp 108 4152
imp 493 4153
all 4154
all 4155
spec 157 51 927
spec 4156 168 4157
spec 4148 112 4158
spec 4135 112 4159
spec 220 17 927
mp 4125 4160 4161
spec 92 112 927
mp 4121 4162 4163
mp 4088 4117 4164
mp 4066 4083 4165
mp 4059 4062 4166
mp 460 927 4167
* 1 4052
+ 4169 127
* 4170 303
+ 4171 5
= 4054 4172
spec 4024 4170 927
s 470
* 4175 4020
+ 364 4176
* 1 4020
+ 4178 364
* 4179 428
+ 4180 17
= 4177 4181
s 3187
* 2649 512
+ 4184 5
* 4183 4185
+ 512 4186
* 1 4185
+ 4188 512
* 4189 2650
+ 4190 5
= 4187 4191
all 4192
s 3210
* 2684 17
+ 4195 5
* 4194 4196
+ 17 4197
* 1 4196
+ 4199 17
* 4200 2685
+ 4201 5
= 4198 4202
all 4203
all 4204
spec 455 302 927
spec 4205 127 4206
spec 4193 5 4207
spec 4182 1 4208
mp 4173 4174 4209
intro 4210
mp 4026 4168 4211
intro 4212
mp 4029 927 4213
= 3265 4034
imp 4215 89
all 4216
imp 4217 89
* 855 1
= 4219 5
imp 4220 89
all 4221
imp 4222 89
+ 690 5
= 4224 861
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 859 4229
imp 4230 89
imp 4223 4231
imp 868 4232
+ 4184 112
* 3968 4234
* 561 690
s 4236
= 169 4237
imp 4238 89
all 4239
imp 4240 89
* 1 4237
+ 4242 17
= 755 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 4241 4248
imp 4249 89
* 4237 1
= 4251 5
imp 4252 89
all 4253
imp 4254 89
+ 755 5
= 4256 4243
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4241 4261
imp 4262 89
imp 4255 4263
imp 4250 4264
all 4265
* 954 1
= 4267 5
imp 4268 89
all 4269
imp 4270 89
+ 959 5
= 4272 961
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 958 4277
imp 4278 89
imp 4271 4279
imp 968 4280
all 4281
all 4282
= 1032 462
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 460 4288
imp 4289 89
+ 1032 5
= 4291 462
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 460 4296
imp 4297 89
imp 474 4298
imp 4290 4299
all 4300
all 4301
all 4302
spec 488 512 927
spec 4303 364 4304
spec 4283 5 4305
spec 4266 1 4306
spec 4233 4235 4307
mp 528 4308 927
= 3265 4031
imp 4310 89
all 4311
imp 4312 89
* 1441 519
s 4314
* 4315 127
s 4316
= 4219 4317
imp 4318 89
all 4319
imp 4320 89
* 4317 5
= 4219 4322
imp 4323 89
all 4324
imp 4325 89
imp 4321 4326
= 4251 17
imp 4328 89
all 4329
imp 4330 89
= 4251 69
imp 4332 89
all 4333
imp 4334 89
imp 4331 4335
all 4336
spec 249 3965 927
spec 4337 3968 4338
spec 4327 4234 4339
= 7 512
imp 4341 89
all 4342
imp 4343 89
* 6 519
s 4345
* 4346 1
= 4347 4317
imp 4348 89
all 4349
imp 4350 89
imp 4344 4351
spec 4352 5 927
mp 511 4353 927
mp 4313 4340 4354
mp 4218 4309 4355
intro 4356
intro 4357
gen 4358
gen 4359
mp 4046 4214 4360
intro 4361
mp 4049 4055 4362
intro 4363
mp 4017 927 4364
intro 4365
gen 4366
mp 3976 3999 4367
intro 4368
dne 4369
intro 4370
intro 4371
intro 4372
gen 4373
gen 4374
gen 4375
gen 4376
mp 552 3959 4377
intro 4378
mp 460 927 927
intro 4380
intro 4381
mp 468 927 4382
intro 4383
dne 4384
mp 460 927 4385
mp 466 927 927
intro 4387
intro 4388
mp 468 927 4389
intro 4390
dne 4391
= 1815 4000
imp 4393 89
all 4394
imp 4395 89
= 3187 17
imp 4397 89
all 4398
+ 519 112
+ 2690 127
= 4400 4401
imp 4402 89
all 4403
imp 4404 89
* 8 2650
+ 4406 112
= 1815 4407
spec 4403 8 927
* 18 2685
+ 4410 127
= 2308 4411
* 5 2650
+ 4413 112
= 1 519
refl 512
law 4416
subst 4415 512 4414 927 4417
* 17 2685
+ 4419 127
+ 4420 1
= 4421 4411
= 1 112
* 2685 5
= 1 4424
refl 3187
law 4426
subst 4425 3187 17 927 4427
refl 17
law 4429
subst 4423 17 3187 4428 4430
+ 4420 4424
= 4432 1
* 127 364
* 1 4434
* 1 364
* 5 4434
* 5 364
+ 4438 112
+ 4437 4439
+ 5 4440
+ 4436 4441
+ 4435 4442
+ 1 4443
= 1 4411
= 4411 1
+ 4437 4438
+ 5 4447
+ 4436 4448
+ 4435 4449
+ 1 4450
+ 4451 112
* 364 512
* 5 4453
* 5 512
* 17 4453
* 17 512
+ 4456 4457
+ 17 4458
+ 4455 4459
+ 4454 4460
+ 5 4461
+ 4462 127
= 4463 1
+ 4450 112
+ 1 4465
+ 4461 127
+ 5 4467
= 4468 8
= 4467 1
+ 4449 112
+ 4435 4471
+ 4460 127
+ 4454 4473
+ 4454 1
= 4474 4475
= 4473 1
+ 4448 112
+ 4436 4478
+ 4459 127
+ 4455 4480
+ 4455 1
= 4481 4482
= 4480 1
+ 4447 112
+ 5 4485
+ 4458 127
+ 17 4487
= 4488 25
+ 4458 1
+ 4457 1
+ 4456 4491
= 4490 4492
* 512 519
* 112 4494
+ 4495 5
+ 4496 1
+ 4495 8
= 4497 4498
all 4499
spec 23 4437 927
spec 4500 4438 4501
spec 4493 112 4502
refl 4486
law 4504
subst 4489 4485 4440 4503 4505
+ 4459 1
+ 17 4490
= 4507 4508
+ 112 8
= 159 4510
all 4511
spec 23 5 927
spec 4512 4447 4513
spec 4509 112 4514
subst 4484 4486 4441 4506 4515
refl 4479
law 4517
subst 4483 4478 4441 4516 4518
+ 4460 1
+ 4455 4507
= 4520 4521
* 17 519
+ 4523 5
+ 4524 1
+ 4523 8
= 4525 4526
all 4527
spec 23 4436 927
spec 4528 4448 4529
spec 4522 112 4530
subst 4477 4479 4442 4519 4531
refl 4472
law 4533
subst 4476 4471 4442 4532 4534
+ 4461 1
+ 4454 4520
= 4536 4537
* 17 4494
+ 4539 5
+ 4540 1
+ 4539 8
= 4541 4542
all 4543
spec 23 4435 927
spec 4544 4449 4545
spec 4538 112 4546
subst 4470 4472 4443 4535 4547
refl 4466
law 4549
subst 4469 4465 4443 4548 4550
+ 4462 1
+ 5 4536
= 4552 4553
spec 23 1 927
spec 22 4450 4555
spec 4554 112 4556
subst 4464 4466 4444 4551 4557
= 4411 1738
= 4410 1
+ 4434 364
+ 51 4561
* 13 4562
+ 5 17
+ 4453 512
+ 51 4565
* 4564 4566
= 4567 1
+ 4435 4436
+ 1 4569
+ 4570 4448
+ 4454 4455
+ 5 4572
+ 4573 4459
= 4574 1
+ 4569 4448
+ 1 4576
+ 4572 4459
+ 5 4578
= 4579 8
+ 4572 1
+ 4454 4482
= 4581 4582
spec 4544 4436 4545
spec 4583 4448 4584
refl 4577
law 4586
subst 4580 4576 4450 4585 4587
+ 4573 1
+ 5 4581
= 4589 4590
spec 22 4569 4555
spec 4591 4448 4592
subst 4575 4577 4451 4588 4593
* 1 4562
* 5 4562
+ 4595 4596
* 5 4566
* 17 4566
+ 4598 4599
= 4600 1
+ 4570 4596
+ 4573 4599
= 4603 4589
= 4599 1
* 5 51
* 5 4561
+ 4606 4607
* 17 51
* 17 4565
+ 4609 4610
= 4611 1
+ 5 4607
+ 17 4610
= 4614 25
+ 4453 1
* 17 4616
+ 4456 70
= 4617 4618
* 112 8
+ 148 238
= 4620 4621
all 4622
spec 74 5 927
spec 4623 4434 4624
spec 4619 364 4625
refl 4613
law 4627
subst 4615 4607 4447 4626 4628
+ 1 4610
= 4611 4630
spec 53 5 927
refl 4608
law 4633
subst 4631 4606 5 4632 4634
subst 4612 4613 4448 4629 4635
* 17 216
+ 4609 70
= 4637 4638
spec 4623 51 4624
spec 4639 4561 4640
subst 4605 4608 4448 4636 4641
refl 4602
law 4643
subst 4604 4596 4448 4642 4644
+ 1 4599
= 4600 4646
= 4598 1
* 1 4561
+ 52 4649
* 5 4565
+ 4606 4651
= 4652 1
+ 1 4649
+ 5 4651
= 4655 8
* 5 4616
+ 4454 59
= 4657 4658
spec 74 1 927
spec 73 4434 4660
spec 4659 364 4661
refl 4654
law 4663
subst 4656 4649 4569 4662 4664
+ 1 4651
= 4652 4666
spec 53 1 927
refl 4650
law 4669
subst 4667 52 1 4668 4670
subst 4653 4654 4570 4665 4671
* 5 216
+ 4606 59
= 4673 4674
spec 73 51 4660
spec 4675 4561 4676
subst 4648 4650 4570 4672 4677
refl 4597
law 4679
subst 4647 4595 4570 4678 4680
subst 4601 4602 4571 4645 4681
* 4564 1
+ 59 70
= 4683 4684
spec 80 1 927
spec 79 5 4686
spec 4685 4562 4687
subst 4568 4597 4571 4682 4688
subst 4568 4571 4451 4594 4689
* 13 2650
* 4564 2685
= 4692 4683
= 2685 1
+ 4561 51
+ 4565 51
= 4696 1
+ 51 364
+ 4434 4698
+ 4453 216
+ 51 4616
= 4700 4701
+ 4494 8
+ 4494 1
+ 5 4704
= 4703 4705
all 4706
spec 34 4434 927
spec 4707 51 4708
spec 4702 364 4709
+ 4434 1704
+ 4453 1779
= 4712 4616
+ 1 512
= 1810 4714
spec 15 364 927
spec 4715 51 4716
refl 4711
law 4718
subst 4713 1704 4698 4717 4719
+ 4565 1
+ 4453 1810
= 4721 4722
+ 4494 5
+ 4724 1
= 4725 4703
all 4726
spec 23 4434 927
spec 4727 364 4728
spec 4723 51 4729
subst 4697 4711 4699 4720 4730
subst 4697 4699 4562 4710 4731
s 4561
= 1 4696
+ 4561 0
s 4735
+ 4565 0
s 4737
= 4738 193
add0 4561
law 4740
refl 4736
law 4742
subst 4739 4735 4561 4741 4743
addS 4561 0
law 4745
subst 4697 4736 4733 4744 4746
refl 4695
law 4748
subst 4734 4695 4733 4747 4749
= 2685 193
= 2684 1
+ 51 127
* 4753 364
* 4698 512
= 4755 1
+ 364 4434
spec 4715 4434 4716
+ 717 4434
+ 938 4453
+ 1 4453
= 4760 4761
spec 56 364 927
refl 4759
law 4764
subst 4762 717 364 4763 4765
* 4698 1
* 364 1
+ 55 4768
= 4767 4769
+ 51 5
* 4771 1
+ 55 59
= 4772 4773
all 4774
spec 80 51 927
spec 4775 127 4776
spec 4770 364 4777
subst 4756 4759 4757 4766 4778
subst 4756 4757 4561 4758 4779
* 1 512
= 2684 4781
= 563 1
= 1799 3365
spec 15 127 927
spec 4784 51 4785
= 1 1704
= 1704 1
+ 364 0
s 4789
= 4790 193
add0 127
law 4792
refl 1749
law 4794
subst 4791 1748 127 4793 4795
addS 127 0
law 4797
subst 4788 1749 561 4796 4798
refl 1694
law 4800
subst 4787 1694 561 4799 4801
subst 4783 1694 4753 4786 4802
refl 2649
law 4804
subst 4782 561 4753 4803 4805
subst 4752 4754 4561 4780 4806
refl 2650
law 4808
subst 4751 2649 4561 4807 4809
subst 4694 4733 4695 4750 4810
subst 4694 4695 4562 4732 4811
refl 4691
law 4813
subst 4693 2650 4562 4812 4814
= 4410 2690
spec 3941 1 3942
refl 4406
law 4818
subst 4816 8 13 4817 4819
subst 4560 4691 4563 4815 4820
subst 4560 4563 4451 4690 4821
refl 4407
law 4823
subst 4559 4406 4451 4822 4824
subst 4446 4452 4444 4558 4825
subst 4445 4407 4444 4826 4824
+ 4441 4570
+ 4457 127
+ 4456 4829
+ 17 4830
+ 4831 4573
= 4832 1
+ 4436 4440
+ 4435 4834
+ 1 4835
+ 5 4836
+ 4455 4830
+ 4454 4838
+ 5 4839
+ 17 4840
= 4841 1
+ 5 4835
+ 1 4843
+ 17 4839
+ 5 4845
= 4846 8
= 4845 1
+ 5 4834
+ 4435 4849
+ 17 4838
+ 4454 4851
= 4852 4475
+ 17 4482
+ 4455 25
= 4854 4855
+ 5 113
= 4510 4857
all 4858
spec 34 5 927
spec 4859 4436 4860
spec 4856 4440 4861
refl 4850
law 4863
subst 4853 4849 4442 4862 4864
+ 17 4475
+ 4454 25
= 4866 4867
spec 4859 4435 4860
spec 4868 4834 4869
subst 4848 4850 4443 4865 4870
refl 4844
law 4872
subst 4847 4843 4443 4871 4873
spec 4859 1 4860
spec 32 4835 4875
subst 4842 4844 4444 4874 4876
+ 4440 4570
+ 5 4878
+ 4830 4573
+ 17 4880
= 4881 25
= 4880 1
+ 4436 4439
+ 4435 4884
+ 1 4885
+ 4437 4886
+ 4455 4829
+ 4454 4888
+ 5 4889
+ 4456 4890
= 4891 1
+ 4437 4885
+ 1 4893
+ 4456 4889
+ 5 4895
= 4896 8
= 4895 1
+ 4437 4884
+ 4435 4899
+ 4456 4888
+ 4454 4901
= 4902 4475
+ 4456 4482
+ 4456 1
+ 4455 4905
= 4904 4906
+ 4495 1
+ 5 4908
= 4498 4909
all 4910
spec 34 4437 927
spec 4911 4436 4912
spec 4907 4439 4913
refl 4900
law 4915
subst 4903 4899 4834 4914 4916
+ 4456 4475
+ 4454 4905
= 4918 4919
spec 4911 4435 4912
spec 4920 4884 4921
subst 4898 4900 4835 4917 4922
refl 4894
law 4924
subst 4897 4893 4835 4923 4925
+ 4456 8
+ 5 4905
= 4927 4928
spec 4911 1 4912
spec 4929 4885 4930
subst 4892 4894 4836 4926 4931
+ 4439 4570
+ 4437 4933
+ 4829 4573
+ 4456 4935
= 4936 4905
= 4935 1
+ 4436 112
+ 4435 4939
+ 1 4940
+ 4438 4941
+ 4455 127
+ 4454 4943
+ 5 4944
+ 4457 4945
= 4946 1
+ 4438 4940
+ 1 4948
+ 4457 4944
+ 5 4950
= 4951 8
= 4950 1
+ 4438 4939
+ 4435 4954
+ 4457 4943
+ 4454 4956
= 4957 4475
+ 4457 4482
+ 4455 4491
= 4959 4960
* 112 519
+ 4962 8
+ 4962 1
+ 5 4964
= 4963 4965
all 4966
spec 34 4438 927
spec 4967 4436 4968
spec 4961 112 4969
refl 4955
law 4971
subst 4958 4954 4884 4970 4972
+ 4457 4475
+ 4454 4491
= 4974 4975
spec 4967 4435 4968
spec 4976 4939 4977
subst 4953 4955 4885 4973 4978
refl 4949
law 4980
subst 4952 4948 4885 4979 4981
+ 4457 8
+ 5 4491
= 4983 4984
spec 4967 1 4968
spec 4985 4940 4986
subst 4947 4949 4886 4982 4987
+ 112 4570
+ 4438 4989
+ 127 4573
+ 4457 4991
= 4992 4491
= 4991 1
+ 112 4569
+ 1 4995
+ 127 4572
+ 5 4997
= 4998 8
= 4997 1
+ 112 4436
+ 4435 5001
+ 127 4455
+ 4454 5003
= 5004 4475
spec 1739 4436 1740
refl 5002
law 5007
subst 5005 5001 4939 5006 5008
+ 127 4475
+ 4454 128
= 5010 5011
+ 364 8
+ 5 1799
= 5013 5014
all 5015
spec 34 112 927
spec 5016 4435 5017
spec 5012 4436 5018
subst 5000 5002 4940 5009 5019
refl 4996
law 5021
subst 4999 4995 4940 5020 5022
+ 127 8
+ 5 128
= 5024 5025
spec 5016 1 5017
spec 5026 4569 5027
subst 4994 4996 4941 5023 5028
refl 4990
law 5030
subst 4993 4989 4941 5029 5031
+ 4829 1
+ 4457 128
= 5033 5034
+ 4962 5
+ 5036 1
= 5037 4963
all 5038
spec 23 4438 927
spec 5039 112 5040
spec 5035 4570 5041
subst 4938 4990 4942 5032 5042
subst 4938 4942 4886 4988 5043
refl 4934
law 5045
subst 4937 4933 4886 5044 5046
+ 4830 1
+ 4456 5033
= 5048 5049
spec 4500 4439 4501
spec 5050 4570 5051
subst 4883 4934 4887 5047 5052
subst 4883 4887 4836 4932 5053
refl 4879
law 5055
subst 4882 4878 4836 5054 5056
+ 4831 1
+ 17 5048
= 5058 5059
spec 4512 4440 4513
spec 5060 4570 5061
subst 4833 4879 4837 5057 5062
subst 4833 4837 4444 4877 5063
+ 4441 3187
+ 4831 4424
= 5066 5058
= 4424 1
* 4562 1
* 4566 5
= 5070 1
* 4561 1
+ 55 5072
* 51 5
* 4565 5
+ 5074 5075
= 5076 1
+ 1 5072
+ 5 5075
= 5079 8
= 5075 1
* 4434 1
+ 5082 4768
* 4453 5
* 512 5
+ 5084 5085
= 5086 1
+ 4435 4768
+ 4454 5085
= 5089 4475
* 512 1
= 5091 4781
spec 66 364 927
spec 5092 1 5093
refl 5088
law 5095
subst 5090 4768 4436 5094 5096
+ 1 5085
= 5086 5098
= 5084 1
* 127 4436
* 364 4455
= 5102 1
* 1 127
* 5104 364
* 4438 1
* 5 4768
= 5106 5107
spec 86 1 927
spec 85 127 5109
spec 5108 364 5110
* 127 1
* 5112 364
* 364 5
* 5114 512
= 5115 4781
= 4768 4436
spec 66 127 927
spec 5117 1 5118
refl 5113
law 5120
subst 5116 5112 5104 5119 5121
= 1 5115
* 5114 1
* 364 59
= 5124 5125
* 5085 1
* 512 59
= 5127 5128
all 5129
spec 86 127 927
spec 5130 1 5131
spec 5126 364 5132
subst 5123 5113 5101 5133 5121
subst 5103 5113 5105 5122 5134
subst 5103 5105 4435 5111 5135
* 127 4768
* 364 5085
= 5138 4768
refl 5137
law 5140
subst 5139 4768 4436 5094 5141
* 4453 1
* 364 5091
= 5143 5144
spec 5130 364 5131
spec 5145 1 5146
subst 5100 5137 5101 5142 5147
subst 5100 5101 4435 5136 5148
refl 5083
law 5150
subst 5099 5082 4435 5149 5151
subst 5087 5088 4569 5097 5152
* 4565 1
+ 5143 5091
= 5154 5155
* 4724 1
* 4494 1
+ 5158 59
= 5157 5159
all 5160
spec 80 4434 927
spec 5161 364 5162
spec 5156 1 5163
subst 5081 5083 4569 5153 5164
refl 5078
law 5166
subst 5080 5072 4569 5165 5167
+ 1 5075
= 5076 5169
spec 56 1 927
refl 5073
law 5172
subst 5170 55 1 5171 5173
subst 5077 5078 4570 5168 5174
* 4566 1
+ 55 5154
= 5176 5177
spec 4775 4561 4776
spec 5178 1 5179
subst 5071 5073 4570 5175 5180
= 4424 64
subst 5182 2650 4562 4812 4427
subst 5068 5069 4570 5181 5183
refl 5065
law 5185
subst 5067 3187 4570 5184 5186
+ 1 4424
= 4432 5188
= 4420 1
= 4420 1738
= 4419 1
= 4419 70
refl 4413
law 5194
subst 5193 2650 4562 4812 5195
subst 5192 4596 4448 4642 5196
refl 4414
law 5198
subst 5191 4413 4448 5197 5199
subst 5190 4478 4441 4516 5200
+ 4414 3187
refl 5202
law 5203
subst 5189 4414 4441 5201 5204
subst 4433 5065 4828 5187 5205
subst 4433 4828 4444 5064 5206
subst 4433 4444 4407 4827 5207
subst 4422 3187 17 4431 5208
subst 4412 4414 512 4418 5209
mp 4408 4409 5210
intro 5211
mp 4405 927 5212
intro 5213
gen 5214
mp 4399 927 5215
intro 5216
dne 5217
mp 4396 927 5218
intro 5219
gen 5220
mp 465 4392 5221
intro 5222
dne 5223
mp 479 4386 5224
intro 5225
intro 5226
intro 5227
gen 5228
gen 5229
gen 5230
gen 5231
gen 5232
mp 489 4379 5233
intro 5234
* 127 112
+ 5236 17
* 666 5237
+ 112 5238
= 5239 1
* 5 112
* 1 5241
* 17 112
* 1 5243
* 112 112
* 17 5245
* 1 5246
+ 17 5243
+ 5 5248
+ 5247 5249
+ 5244 5250
+ 5242 5251
+ 64 5252
* 5 5237
+ 5254 112
* 5255 561
+ 5256 17
= 1 5257
= 5257 1
+ 5247 5248
+ 5244 5260
+ 5242 5261
+ 64 5262
+ 5263 5
* 5 17
* 17 127
* 5 5266
* 112 127
* 5 5268
* 127 127
* 112 5270
* 5 5271
+ 112 5268
+ 5272 5273
+ 5269 5274
+ 5267 5275
+ 5265 5276
+ 5277 17
= 5278 1
+ 5262 5
+ 64 5280
+ 5276 17
+ 5265 5282
+ 5265 1
= 5283 5284
= 5282 1
+ 5261 5
+ 5242 5287
+ 5275 17
+ 5267 5289
+ 5267 1
= 5290 5291
= 5289 1
+ 5260 5
+ 5244 5294
+ 5274 17
+ 5269 5296
+ 5269 1
= 5297 5298
= 5296 1
+ 5248 5
+ 5247 5301
+ 5273 17
+ 5272 5303
+ 5272 1
= 5304 5305
= 5303 1
+ 5 5243
+ 17 5308
+ 112 25
+ 17 113
= 5310 5311
all 5026
spec 34 17 927
spec 5313 5 5314
spec 5312 5243 5315
+ 5243 5
+ 17 5317
+ 5268 17
+ 112 5319
= 5320 113
+ 5268 1
+ 1 5268
= 5322 5323
spec 15 5243 927
spec 5324 5 5325
refl 5318
law 5327
subst 5321 5317 5308 5326 5328
+ 5273 1
+ 112 5322
= 5330 5331
+ 1817 1
= 5333 5024
all 5334
spec 23 17 927
spec 5335 5243 5336
spec 5332 5 5337
subst 5307 5318 5309 5329 5338
subst 5307 5309 5249 5316 5339
refl 5302
law 5341
subst 5306 5301 5249 5340 5342
+ 5274 1
+ 5272 5330
= 5344 5345
* 364 364
* 127 5347
* 17 5348
+ 5349 5
+ 5350 1
+ 5349 8
= 5351 5352
all 5353
spec 23 5247 927
spec 5354 5248 5355
spec 5346 5 5356
subst 5300 5302 5250 5343 5357
refl 5295
law 5359
subst 5299 5294 5250 5358 5360
+ 5275 1
+ 5269 5344
= 5362 5363
* 17 4434
+ 5365 5
+ 5366 1
+ 5365 8
= 5367 5368
all 5369
spec 23 5244 927
spec 5370 5260 5371
spec 5364 5 5372
subst 5293 5295 5251 5361 5373
refl 5288
law 5375
subst 5292 5287 5251 5374 5376
+ 5276 1
+ 5267 5362
= 5378 5379
* 112 364
* 17 5381
+ 5382 5
+ 5383 1
+ 5382 8
= 5384 5385
all 5386
spec 23 5242 927
spec 5387 5261 5388
spec 5380 5 5389
subst 5286 5288 5252 5377 5390
refl 5281
law 5392
subst 5285 5280 5252 5391 5393
+ 5277 1
+ 5265 5378
= 5395 5396
+ 5317 1
+ 5243 8
= 5398 5399
all 5400
spec 23 64 927
spec 5401 5262 5402
spec 5397 5 5403
subst 5279 5281 5253 5394 5404
= 5257 42
= 5256 1
+ 5244 17
+ 64 5408
* 5409 1736
+ 5269 112
+ 5265 5411
* 5412 4753
= 5413 1
+ 64 5242
+ 5415 5261
+ 5265 5267
+ 5417 1
+ 5265 5291
= 5418 5419
spec 5401 5242 5402
spec 5420 5261 5421
* 64 1736
* 5408 1736
+ 5423 5424
* 5265 4753
* 5411 4753
+ 5426 5427
= 5428 1
+ 5415 5424
+ 5417 5427
= 5431 5418
= 5427 1
+ 5244 5247
+ 5434 5248
+ 5269 5272
+ 5436 1
+ 5269 5305
= 5437 5438
spec 5370 5247 5371
spec 5439 5248 5440
* 5244 1736
* 17 1736
+ 5442 5443
* 5269 4753
* 112 4753
+ 5445 5446
= 5447 1
+ 5434 5443
+ 5436 5446
= 5450 5437
= 5446 1
+ 4609 5243
* 112 51
+ 5454 5268
= 5455 5323
spec 53 17 927
refl 5453
law 5458
subst 5456 4609 17 5457 5459
* 112 216
+ 5454 238
= 5461 5462
* 127 8
* 127 5
+ 5465 5112
= 5464 5466
all 5467
spec 74 17 927
spec 5468 51 5469
spec 5463 112 5470
subst 5452 5453 5248 5460 5471
refl 5449
law 5473
subst 5451 5443 5248 5472 5474
+ 1 5446
= 5447 5476
= 5445 1
* 5244 51
* 5244 112
+ 5479 5480
* 5269 51
* 5269 127
+ 5482 5483
= 5484 1
+ 5244 5480
+ 5269 5483
= 5487 5298
= 5483 1
* 5243 112
* 1 5490
* 5268 127
* 5 5492
= 5493 59
* 5268 1
* 112 5112
= 5495 5496
* 5465 1
* 127 59
= 5498 5499
all 5500
spec 86 17 927
spec 5501 112 5502
spec 5497 112 5503
refl 5491
law 5505
subst 5494 5490 5246 5504 5506
* 5269 1
* 5 5495
= 5508 5509
spec 85 5243 5109
spec 5510 112 5511
subst 5489 5491 5247 5507 5512
refl 5486
law 5514
subst 5488 5480 5247 5513 5515
+ 1 5483
= 5484 5517
spec 53 5244 927
refl 5481
law 5520
subst 5518 5479 5244 5519 5521
subst 5485 5486 5434 5516 5522
* 5269 216
+ 5482 5508
= 5524 5525
* 5365 8
* 5365 5
* 5365 1
+ 5528 5529
= 5527 5530
all 5531
spec 74 5244 927
spec 5532 51 5533
spec 5526 112 5534
subst 5478 5481 5434 5523 5535
refl 5444
law 5537
subst 5477 5442 5434 5536 5538
subst 5448 5449 5435 5475 5539
* 5411 1
+ 5508 238
= 5541 5542
* 5366 1
+ 5529 59
= 5544 5545
all 5546
spec 80 5244 927
spec 5547 17 5548
spec 5543 1736 5549
subst 5433 5444 5435 5540 5550
subst 5433 5435 5261 5441 5551
refl 5430
law 5553
subst 5432 5424 5261 5552 5554
+ 1 5427
= 5428 5556
= 5426 1
* 64 51
* 64 112
+ 5559 5560
* 5265 51
* 5265 127
+ 5562 5563
= 5564 1
+ 64 5560
+ 5265 5563
= 5567 5284
* 5265 1
* 5 70
= 5569 5570
spec 85 5 5109
spec 5571 112 5572
refl 5566
law 5574
subst 5568 5560 5242 5573 5575
+ 1 5563
= 5564 5577
spec 53 64 927
refl 5561
law 5580
subst 5578 5559 64 5579 5581
subst 5565 5566 5415 5576 5582
* 5265 216
+ 5562 5569
= 5584 5585
* 5243 8
* 5243 5
* 5243 1
+ 5588 5589
= 5587 5590
all 5591
spec 74 64 927
spec 5592 51 5593
spec 5586 112 5594
subst 5558 5561 5415 5583 5595
refl 5425
law 5597
subst 5557 5423 5415 5596 5598
subst 5429 5430 5416 5555 5599
* 5412 1
+ 5569 5541
= 5601 5602
* 5317 1
+ 5589 59
= 5604 5605
all 5606
spec 80 64 927
spec 5607 5408 5608
spec 5603 1736 5609
subst 5414 5425 5416 5600 5610
subst 5414 5416 5263 5422 5611
* 5409 283
* 5412 561
= 5614 5601
refl 5613
law 5616
subst 5615 283 1736 1760 5617
* 1 561
= 5256 5619
= 5255 1
+ 64 5244
+ 5622 17
+ 5265 5269
+ 5624 1
+ 5265 5298
= 5625 5626
spec 5401 5244 5402
spec 5627 17 5628
= 5255 2308
= 5254 1
* 1 5308
* 5 25
+ 5265 59
= 5633 5634
spec 73 5 4660
spec 5635 5243 5636
= 5254 59
= 5237 1
= 5237 42
= 5112 5104
spec 66 112 927
spec 5641 17 5642
refl 445
law 5644
subst 5640 348 5243 5643 5645
subst 5639 5317 5308 5326 5646
refl 448
law 5648
subst 5638 445 5308 5647 5649
subst 5631 5632 5622 5637 5650
refl 449
law 5652
subst 5630 448 5622 5651 5653
subst 5621 5623 5409 5629 5654
refl 450
law 5656
subst 5620 449 5409 5655 5657
subst 5407 5613 5410 5618 5658
subst 5407 5410 5263 5612 5659
refl 451
law 5661
subst 5406 450 5263 5660 5662
subst 5259 5264 5253 5405 5663
subst 5258 451 5253 5664 5662
+ 5247 5308
+ 5244 5666
+ 5242 5667
+ 64 5668
+ 17 5669
+ 17 5268
+ 5272 5671
+ 5269 5672
+ 5267 5673
+ 5265 5674
+ 112 5675
= 5676 1
+ 17 5668
+ 64 5678
+ 112 5674
+ 5265 5680
= 5681 5284
= 5680 1
+ 17 5667
+ 5242 5684
+ 112 5673
+ 5267 5686
= 5687 5291
= 5686 1
+ 17 5666
+ 5244 5690
+ 112 5672
+ 5269 5692
= 5693 5298
= 5692 1
+ 5247 5309
+ 112 5671
+ 5272 5697
= 5698 5305
refl 5696
law 5700
subst 5699 5309 5249 5316 5701
+ 112 5305
+ 5272 113
= 5703 5704
spec 5313 5247 5314
spec 5705 5308 5706
subst 5695 5696 5250 5702 5707
refl 5691
law 5709
subst 5694 5690 5250 5708 5710
+ 112 5298
+ 5269 113
= 5712 5713
spec 5313 5244 5314
spec 5714 5666 5715
subst 5689 5691 5251 5711 5716
refl 5685
law 5718
subst 5688 5684 5251 5717 5719
+ 112 5291
+ 5267 113
= 5721 5722
spec 5313 5242 5314
spec 5723 5667 5724
subst 5683 5685 5252 5720 5725
refl 5679
law 5727
subst 5682 5678 5252 5726 5728
+ 112 5284
+ 5265 113
= 5730 5731
spec 5313 64 5314
spec 5732 5668 5733
subst 5677 5679 5253 5729 5734
= 5239 113
= 5238 1
* 1 112
+ 1 5738
+ 51 5739
* 5740 5308
* 5 127
+ 5 5742
+ 51 5743
* 5744 5671
= 5745 1
+ 5242 5434
+ 64 5747
+ 5308 5748
+ 5267 5436
+ 5265 5750
+ 5671 5751
= 5752 1
+ 5247 5243
+ 5244 5754
+ 5242 5755
+ 64 5756
+ 5 5757
+ 5272 5268
+ 5269 5759
+ 5267 5760
+ 5265 5761
+ 17 5762
= 5763 1
+ 5 5756
+ 64 5765
+ 17 5761
+ 5265 5767
= 5768 5284
= 5767 1
+ 5 5755
+ 5242 5771
+ 17 5760
+ 5267 5773
= 5774 5291
= 5773 1
+ 5 5754
+ 5244 5777
+ 17 5759
+ 5269 5779
= 5780 5298
+ 17 5305
+ 5272 25
= 5782 5783
spec 4859 5247 4860
spec 5784 5243 5785
refl 5778
law 5787
subst 5781 5777 5666 5786 5788
+ 17 5298
+ 5269 25
= 5790 5791
spec 4859 5244 4860
spec 5792 5754 5793
subst 5776 5778 5667 5789 5794
refl 5772
law 5796
subst 5775 5771 5667 5795 5797
+ 17 5291
+ 5267 25
= 5799 5800
spec 4859 5242 4860
spec 5801 5755 5802
subst 5770 5772 5668 5798 5803
refl 5766
law 5805
subst 5769 5765 5668 5804 5806
+ 17 5284
+ 5265 25
= 5808 5809
spec 4859 64 4860
spec 5810 5756 5811
subst 5764 5766 5669 5807 5812
+ 5243 5748
+ 5 5814
+ 5268 5751
+ 17 5816
= 5817 25
= 5816 1
+ 5243 5747
+ 64 5820
+ 5268 5750
+ 5265 5822
= 5823 5284
= 5822 1
+ 5243 5434
+ 5242 5826
+ 5268 5436
+ 5267 5828
= 5829 5291
= 5828 1
+ 5243 5247
+ 5244 5832
+ 5268 5272
+ 5269 5834
= 5835 5298
spec 5324 5247 5325
refl 5833
law 5838
subst 5836 5832 5754 5837 5839
+ 5268 5298
+ 5269 5322
= 5841 5842
+ 4434 8
+ 4434 1
+ 5 5845
= 5844 5846
all 5847
spec 34 5243 927
spec 5848 5244 5849
spec 5843 5247 5850
subst 5831 5833 5755 5840 5851
refl 5827
law 5853
subst 5830 5826 5755 5852 5854
+ 5268 5291
+ 5267 5322
= 5856 5857
spec 5848 5242 5849
spec 5858 5434 5859
subst 5825 5827 5756 5855 5860
refl 5821
law 5862
subst 5824 5820 5756 5861 5863
+ 5268 5284
+ 5265 5322
= 5865 5866
spec 5848 64 5849
spec 5867 5747 5868
subst 5819 5821 5757 5864 5869
refl 5815
law 5871
subst 5818 5814 5757 5870 5872
+ 5671 1
+ 17 5322
= 5874 5875
spec 4512 5243 4513
spec 5876 5748 5877
subst 5753 5815 5758 5873 5878
subst 5753 5758 5669 5813 5879
* 51 5308
* 5739 5308
+ 5881 5882
* 51 5671
* 5743 5671
+ 5884 5885
= 5886 1
+ 5308 5882
+ 5671 5885
= 5889 5874
= 5885 1
+ 5242 5247
+ 5622 5892
+ 5267 5272
+ 5624 5894
= 5895 1
+ 5244 5892
+ 64 5897
+ 5269 5894
+ 5265 5899
= 5900 5284
+ 5269 5291
+ 5267 5298
= 5902 5903
+ 5365 1
+ 5 5905
= 5368 5906
all 5907
spec 34 5244 927
spec 5908 5242 5909
spec 5904 5247 5910
refl 5898
law 5912
subst 5901 5897 5747 5911 5913
spec 5627 5892 5628
subst 5896 5898 5748 5914 5915
* 5738 5308
+ 5632 5917
* 5 5671
* 5742 5671
+ 5919 5920
= 5921 1
+ 5622 5917
+ 5624 5920
= 5924 5625
= 5920 1
* 5738 5
* 5738 5243
+ 5927 5928
* 5742 17
* 5742 5268
+ 5930 5931
= 5932 1
+ 5242 5928
+ 5267 5931
= 5935 5291
= 5931 1
* 112 5243
* 1 5938
* 127 5268
* 5 5940
= 5941 59
= 5940 1
* 348 112
* 5236 127
= 5945 5104
refl 5944
law 5947
subst 5946 348 5243 5643 5948
= 1 5945
* 5236 1
* 127 238
= 5951 5952
all 5126
spec 86 112 927
spec 5954 17 5955
spec 5953 112 5956
subst 5950 5944 5938 5957 5948
subst 5943 5944 5490 5949 5958
subst 5943 5490 5246 5504 5959
refl 5939
law 5961
subst 5942 5938 5246 5960 5962
* 5742 1
* 5 5112
= 5964 5965
spec 85 112 5109
spec 5966 5243 5967
subst 5937 5939 5247 5963 5968
refl 5934
law 5970
subst 5936 5928 5247 5969 5971
+ 1 5931
= 5932 5973
= 5930 1
* 1 148
* 5 146
= 5977 59
spec 5641 5 5642
refl 5976
law 5980
subst 5978 148 5241 5979 5981
spec 5966 5 5967
subst 5975 5976 5242 5982 5983
refl 5929
law 5985
subst 5974 5927 5242 5984 5986
subst 5933 5934 5892 5972 5987
* 5742 25
+ 5930 5964
= 5989 5990
* 17 364
* 5992 8
* 5992 5
* 5992 1
+ 5994 5995
= 5993 5996
all 5997
spec 74 5738 927
spec 5998 5 5999
spec 5991 5243 6000
subst 5926 5929 5892 5988 6001
refl 5923
law 6003
subst 5925 5917 5892 6002 6004
+ 1 5920
= 5921 6006
refl 5918
law 6008
subst 6007 5632 5622 5637 6009
subst 5922 5923 5893 6005 6010
* 5743 1
+ 59 5964
= 6012 6013
spec 79 5738 4686
spec 6014 5308 6015
subst 5891 5918 5893 6011 6016
subst 5891 5893 5748 5916 6017
refl 5888
law 6019
subst 5890 5882 5748 6018 6020
+ 1 5885
= 5886 6022
= 5884 1
* 51 5243
+ 5074 6025
* 51 5268
+ 4140 6027
= 6028 1
+ 5 6025
+ 17 6027
= 6031 25
spec 56 5243 927
refl 6030
law 6034
subst 6032 6025 5243 6033 6035
+ 1 6027
= 6028 6037
spec 56 5 927
refl 6026
law 6040
subst 6038 5074 5 6039 6041
subst 6029 6030 5308 6036 6042
* 51 25
+ 4140 55
= 6044 6045
* 51 8
+ 5074 55
= 6047 6048
all 6049
spec 74 51 927
spec 6050 5 6051
spec 6046 5243 6052
subst 6024 6026 5308 6043 6053
refl 5883
law 6055
subst 6023 5881 5308 6054 6056
subst 5887 5888 5749 6021 6057
* 5744 1
+ 55 6012
= 6059 6060
spec 4775 5739 4776
spec 6061 5308 6062
subst 5746 5883 5749 6058 6063
subst 5746 5749 5669 5880 6064
* 5740 445
* 5744 5237
= 6067 6059
refl 6066
law 6069
subst 6068 445 5308 5647 6070
* 1 5237
= 5238 6072
= 666 1
+ 5739 51
+ 5743 51
= 6076 1
+ 51 5738
+ 1 6078
+ 5 216
+ 51 8
= 6080 6081
spec 34 1 927
spec 33 51 6083
spec 6082 5738 6084
+ 5738 51
+ 1 6086
+ 5742 51
+ 5 6088
= 6089 8
+ 5742 1
+ 1 5742
= 6091 6092
spec 15 5738 927
spec 6093 51 6094
refl 6087
law 6096
subst 6090 6086 6078 6095 6097
+ 5743 1
+ 5 6091
= 6099 6100
spec 22 5738 4555
spec 6101 51 6102
subst 6077 6087 6079 6098 6103
subst 6077 6079 5740 6085 6104
s 5739
= 1 6076
+ 5739 0
s 6108
+ 5743 0
s 6110
= 6111 193
add0 5739
law 6113
refl 6109
law 6115
subst 6112 6108 5739 6114 6116
addS 5739 0
law 6118
subst 6077 6109 6106 6117 6119
refl 6075
law 6121
subst 6107 6075 6106 6120 6122
= 666 193
= 568 1
* 1736 1
* 4753 5
= 6127 1
+ 55 238
+ 5074 5465
= 6130 1
+ 1 238
+ 5 5465
= 6133 8
spec 5641 1 5642
refl 6132
law 6136
subst 6134 238 5738 6135 6137
+ 1 5465
= 6130 6139
refl 6129
law 6141
subst 6140 55 1 5171 6142
subst 6131 6132 5739 6138 6143
* 4753 1
+ 55 5112
= 6145 6146
spec 4775 112 4776
spec 6147 1 6148
subst 6128 6129 5739 6144 6149
= 568 64
refl 288
law 6152
subst 6151 283 1736 1760 6153
subst 6125 6126 5739 6150 6154
refl 444
law 6156
subst 6124 288 5739 6155 6157
subst 6074 6106 6075 6123 6158
subst 6074 6075 5740 6105 6159
refl 446
law 6161
subst 6073 444 5740 6160 6162
subst 5737 6066 5741 6071 6163
subst 5737 5741 5669 6065 6164
refl 447
law 6166
subst 5736 446 5669 6165 6167
subst 5240 5670 5253 5735 6168
subst 5240 5253 451 5665 6169
gen 6170
gen 6171
gen 6172
gen 6173
mp 456 5235 6174
intro 6175
imp 423 3972
all 6177
imp 6178 89
all 6179
imp 6180 89
imp 204 6181
all 6182
spec 6182 1 927
spec 92 1 927
mp 92 6184 6185
intro 6186
imp 287 3972
all 6188
imp 6189 89
all 6190
imp 6191 89
imp 379 6192
imp 6182 6193
all 6194
= 7 0
imp 6196 89
all 6197
imp 6198 89
imp 6199 434
all 6200
imp 6201 89
all 6202
imp 6203 89
imp 97 6204
ind 6182
* 6 112
s 6207
* 6208 1
* 303 0
s 6210
= 6209 6211
imp 6212 89
all 6213
imp 6214 89
imp 6199 6215
all 6216
spec 6202 0 927
spec 181 1 927
imp 97 186
imp 2543 6220
imp 108 2576
imp 1335 6222
all 6223
spec 125 193 927
spec 6224 0 6225
spec 6221 1 6226
mp 6199 6227 927
mp 97 6228 1213
mp 180 6219 6229
intro 6230
dne 6231
intro 6232
gen 6233
mp 6217 6218 6234
intro 6235
intro 6236
mp 6205 6206 6237
spec 3146 5 3147
mp 102 6239 3149
mp 379 6240 927
mp 204 927 6241
= 7 561
imp 6243 89
all 6244
imp 6245 89
* 2685 17
s 6247
= 3982 6248
imp 6249 89
all 6250
imp 6251 89
imp 6246 6252
all 6253
imp 6254 89
all 6255
imp 6256 89
* 384 5
= 6258 4183
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
= 113 112
imp 6265 89
all 6266
imp 6267 89
* 514 5
= 6269 4194
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 3963 6276
imp 4121 6277
imp 2683 6278
imp 2676 6279
imp 2187 2733
imp 229 6281
all 6282
* 685 5
s 4219
= 6284 6285
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 379 6292
imp 2810 6293
imp 6283 6294
imp 2729 6295
all 6296
= 216 519
imp 6298 89
all 6299
imp 6300 89
= 59 690
imp 6302 89
all 6303
imp 6304 89
imp 363 6305
imp 229 6306
all 6307
* 1103 5
* 750 1
s 6310
= 6309 6311
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 379 6318
imp 375 6319
imp 6308 6320
imp 6301 6321
all 6322
all 6323
spec 400 112 927
spec 6324 17 6325
spec 6297 17 6326
spec 6280 5 6327
mp 359 6328 927
mp 371 6329 927
spec 92 17 927
mp 6268 6330 6331
mp 906 6332 927
= 7 563
imp 6334 89
all 6335
imp 6336 89
* 4315 17
s 6338
= 4347 6339
imp 6340 89
all 6341
imp 6342 89
imp 6337 6343
all 6344
imp 6345 89
all 6346
imp 6347 89
= 7 1441
imp 6349 89
all 6350
imp 6351 89
* 2958 1
* 2977 17
s 6354
= 6353 6355
imp 6356 89
all 6357
imp 6358 89
imp 6352 6359
all 6360
imp 6361 89
all 6362
imp 6363 89
* 127 6339
+ 6365 17
* 4315 6366
s 6367
= 4347 6368
imp 6369 89
all 6370
imp 6371 89
imp 6337 6372
all 6373
* 17 4183
+ 6375 1
spec 6362 6376 927
* 1103 1
= 6378 5
imp 6379 89
all 6380
imp 6381 89
s 4424
* 4031 6383
* 112 6383
+ 6385 5
* 2685 6386
s 6387
= 1 6368
* 4315 1
s 6390
* 127 6391
+ 6392 1
* 4315 6393
s 6394
* 4317 6391
= 6395 6396
* 2977 1
s 6398
* 5 6399
+ 6400 1
* 2977 6401
s 6402
* 2977 5
s 6404
* 6405 6399
= 6403 6406
all 6407
spec 411 2685 927
spec 6408 112 6409
spec 6397 5 6410
refl 6388
law 6412
subst 6389 6388 6384 6411 6413
= 1 127
imp 6415 89
* 4317 6339
= 4347 6417
imp 6418 89
all 6419
imp 6420 89
* 2977 364
s 6422
= 6378 6423
imp 6424 89
all 6425
imp 6426 89
* 6423 5
= 6378 6428
imp 6429 89
all 6430
imp 6431 89
imp 6427 6432
= 4267 17
imp 6434 89
all 6435
imp 6436 89
= 4267 69
imp 6438 89
all 6439
imp 6440 89
imp 6437 6441
all 6442
* 193 512
s 6444
spec 249 6445 927
spec 6443 4031 6446
spec 6433 6383 6447
= 7 364
imp 6449 89
all 6450
imp 6451 89
= 6353 6423
imp 6453 89
all 6454
imp 6455 89
imp 4344 6456
spec 6457 1 927
spec 209 127 3915
spec 252 1 927
spec 251 127 6460
mp 6337 6461 927
mp 2027 6459 6462
mp 6416 6463 927
mp 6452 6458 6464
mp 4351 6448 6465
mp 6421 927 6466
intro 6467
* 2977 112
s 6469
* 6423 6470
= 6353 6471
imp 6472 89
all 6473
imp 6474 89
subst 3381 1 127 927 3506
* 1441 690
s 6477
* 6478 1
= 6479 5
imp 6480 89
all 6481
imp 6482 89
* 6383 4031
= 1 6417
* 4317 1
* 1 4317
= 6486 6487
spec 66 4031 927
spec 6488 6383 6489
refl 6384
law 6491
subst 6485 6384 6484 6490 6492
* 563 519
s 6494
* 6495 1
= 6496 6339
imp 6497 89
all 6498
imp 6499 89
= 6479 6470
imp 6501 89
all 6502
imp 6503 89
* 6470 5
= 6479 6505
imp 6506 89
all 6507
imp 6508 89
imp 6504 6509
* 2317 755
s 6511
* 6512 1
= 6513 17
imp 6514 89
all 6515
imp 6516 89
= 6513 69
imp 6518 89
all 6519
imp 6520 89
imp 6517 6521
all 6522
* 561 512
s 6524
spec 249 6525 927
spec 6523 6383 6526
spec 6510 4031 6527
* 6525 17
= 6529 6383
spec 6498 17 927
mp 6530 6531 927
intro 6532
mp 6500 6528 6533
subst 6483 6484 6384 6493 6534
subst 6475 127 1 6476 6535
mp 6421 927 6536
intro 6537
mp 6416 6468 6538
intro 6539
dne 6540
subst 6382 6384 6388 6414 6541
intro 6542
gen 6543
mp 6374 6377 6544
intro 6545
mp 6364 927 6546
intro 6547
gen 6548
mp 6261 927 6549
intro 6550
dne 6551
mp 6348 927 6552
intro 6553
gen 6554
mp 6264 6333 6555
intro 6556
dne 6557
mp 6257 927 6558
intro 6559
gen 6560
mp 6180 6242 6561
intro 6562
dne 6563
intro 6564
intro 6565
gen 6566
mp 6195 6238 6567
mp 6183 6187 6568
intro 6569
intro 6570
gen 6571
gen 6572
mp 443 6176 6573
intro 6574
s 148
* 17 6576
+ 6577 5
* 112 6578
s 6579
= 6580 1
* 17 17
* 5 6582
* 1 6583
* 1 17
+ 6585 5265
+ 6584 6586
+ 51 6587
s 348
* 6589 6576
= 1 6590
= 6590 1
+ 51 5265
+ 51 6585
* 6593 6594
+ 51 5243
+ 51 5241
* 6596 6597
= 6598 1
+ 6584 5265
+ 6594 6600
* 5 5246
+ 6602 5243
+ 6597 6603
= 6604 1
+ 6585 6600
+ 51 6606
+ 5241 6603
+ 51 6608
= 6609 216
+ 6602 1
+ 5241 6611
+ 5241 1
+ 6602 6613
= 6612 6614
+ 5266 8
+ 5266 1
+ 5 6617
= 6616 6618
all 6619
spec 34 6585 927
spec 6620 6584 6621
spec 6615 5265 6622
refl 6607
law 6624
subst 6610 6606 6587 6623 6625
+ 6597 1
+ 51 6613
= 6627 6628
+ 4771 1
= 6630 6081
all 6631
spec 23 51 927
spec 6632 6585 6633
spec 6629 6600 6634
subst 6605 6607 6588 6626 6635
* 51 6594
* 5265 6594
+ 6637 6638
* 51 6597
* 5243 6597
+ 6640 6641
= 6642 1
+ 6594 6638
+ 6597 6641
= 6645 6627
= 6641 1
+ 5265 6584
+ 5243 1
+ 1 5243
= 6649 6650
spec 15 5265 927
spec 6651 6584 6652
* 5265 6585
+ 5562 6654
* 5243 51
* 5243 5241
+ 6656 6657
= 6658 1
+ 5265 6654
+ 5243 6657
= 6661 6649
= 6657 1
* 1 6582
* 5 6664
* 5 5245
* 17 6666
= 6667 1
* 64 6582
spec 5571 6582 5572
* 59 6582
* 69 5245
* 1 5245
= 6672 6673
= 70 6585
spec 66 5 927
spec 6675 1 6676
refl 6671
law 6678
subst 6674 59 64 6677 6679
= 1 6672
* 148 1
* 112 59
= 6682 6683
all 6684
spec 86 5 927
spec 6685 1 6686
spec 84 6582 6687
subst 6681 6671 6665 6688 6679
subst 6668 6671 6669 6680 6689
subst 6668 6669 6584 6670 6690
* 17 6585
* 5 6692
* 112 5241
* 17 6694
= 6695 70
= 6694 1
* 6585 17
* 5241 1
* 5 238
= 6699 6700
spec 85 17 5109
spec 6701 17 6702
* 70 17
* 148 112
= 6705 5738
= 238 5738
spec 66 17 927
spec 6707 1 6708
refl 6704
law 6710
subst 6706 70 6585 6709 6711
= 1 6705
spec 5501 1 5502
spec 6684 17 6714
subst 6713 6704 6692 6715 6711
subst 6697 6704 6698 6712 6716
subst 6697 6698 6664 6703 6717
refl 6693
law 6719
subst 6696 6692 6664 6718 6720
* 17 238
= 5589 6722
spec 6685 17 6686
spec 6723 6585 6724
subst 6663 6693 6665 6721 6725
subst 6663 6665 6584 6691 6726
refl 6660
law 6728
subst 6662 6654 6584 6727 6729
+ 1 6657
= 6658 6731
spec 53 5265 927
refl 6655
law 6734
subst 6732 5562 5265 6733 6735
subst 6659 6660 6648 6730 6736
* 5243 216
+ 6656 5589
= 6738 6739
* 5268 8
* 5268 5
+ 6742 5495
= 6741 6743
all 6744
spec 74 5265 927
spec 6745 51 6746
spec 6740 6585 6747
subst 6647 6655 6648 6737 6748
subst 6647 6648 6600 6653 6749
refl 6644
law 6751
subst 6646 6638 6600 6750 6752
+ 1 6641
= 6642 6754
= 6640 1
* 51 51
* 51 6585
+ 6757 6758
* 51 5241
+ 6757 6760
= 6761 1
+ 51 6758
+ 51 6760
= 6764 216
spec 56 6585 927
refl 6763
law 6767
subst 6765 6758 6585 6766 6768
+ 1 6760
= 6761 6770
spec 56 51 927
refl 6759
law 6773
subst 6771 6757 51 6772 6774
subst 6762 6763 6594 6769 6775
* 51 216
+ 6757 55
= 6777 6778
spec 6050 51 6051
spec 6779 6585 6780
subst 6756 6759 6594 6776 6781
refl 6639
law 6783
subst 6755 6637 6594 6782 6784
subst 6643 6644 6601 6753 6785
* 6596 1
+ 55 5589
= 6787 6788
spec 4775 5265 4776
spec 6789 6594 6790
subst 6599 6639 6601 6786 6791
subst 6599 6601 6588 6636 6792
* 6593 402
* 6596 6576
= 6795 6787
= 6576 1
+ 6585 51
+ 1 5241
= 6613 6799
spec 15 6585 927
spec 6800 51 6801
s 6585
+ 5241 51
= 1 6804
= 6804 1
+ 6585 0
s 6807
+ 5241 0
s 6809
= 6810 193
add0 6585
law 6812
refl 6808
law 6814
subst 6811 6807 6585 6813 6815
addS 6585 0
law 6817
subst 6806 6808 6803 6816 6818
refl 6798
law 6820
subst 6805 6798 6803 6819 6821
= 6576 193
refl 402
law 6824
subst 6823 70 6585 6709 6825
subst 6797 6803 6798 6822 6826
subst 6797 6798 6594 6802 6827
refl 6794
law 6829
subst 6796 402 6594 6828 6830
* 1 6576
= 6590 6832
= 6589 1
+ 5265 51
spec 6651 51 6652
s 5265
+ 5243 51
= 1 6838
= 6838 1
+ 5265 0
s 6841
+ 5243 0
s 6843
= 6844 193
add0 5265
law 6846
refl 6842
law 6848
subst 6845 6841 5265 6847 6849
addS 5265 0
law 6851
subst 6840 6842 6837 6850 6852
refl 6835
law 6854
subst 6839 6835 6837 6853 6855
= 6589 193
spec 6707 5 6708
refl 407
law 6859
subst 6857 69 5265 6858 6860
subst 6834 6837 6835 6856 6861
subst 6834 6835 6593 6836 6862
refl 408
law 6864
subst 6833 407 6593 6863 6865
subst 6592 6794 6595 6831 6866
subst 6592 6595 6588 6793 6867
subst 6591 408 6588 6868 6865
+ 6587 51
+ 5241 5243
+ 6602 6871
+ 6872 51
= 6873 1
+ 51 6586
+ 6584 6875
+ 6602 216
+ 51 6611
= 6877 6878
* 17 5271
+ 6880 8
+ 6880 1
+ 5 6882
= 6881 6883
all 6884
spec 34 6584 927
spec 6885 51 6886
spec 6879 6586 6887
+ 6586 51
+ 6584 6889
+ 6871 51
+ 6602 6891
= 6892 6611
= 6891 1
+ 6585 6593
+ 5241 216
= 6896 6628
spec 6620 51 6621
spec 6897 5265 6898
+ 6585 6835
+ 5241 6838
= 6901 6613
refl 6900
law 6903
subst 6902 6835 6593 6836 6904
+ 6871 1
+ 5241 6649
= 6906 6907
+ 5266 5
+ 6909 1
= 6910 6616
all 6911
spec 23 6585 927
spec 6912 5265 6913
spec 6908 51 6914
subst 6894 6900 6895 6905 6915
subst 6894 6895 6875 6899 6916
refl 6890
law 6918
subst 6893 6889 6875 6917 6919
+ 6872 1
+ 6602 6906
= 6921 6922
+ 6880 5
+ 6924 1
= 6925 6881
all 6926
spec 23 6584 927
spec 6927 6586 6928
spec 6923 51 6929
subst 6874 6890 6876 6920 6930
subst 6874 6876 6588 6888 6931
s 6587
= 1 6873
+ 6587 0
s 6935
+ 6872 0
s 6937
= 6938 193
add0 6587
law 6940
refl 6936
law 6942
subst 6939 6935 6587 6941 6943
addS 6587 0
law 6945
subst 6874 6936 6933 6944 6946
refl 6870
law 6948
subst 6934 6870 6933 6947 6949
= 6580 193
= 6579 1
* 1 5265
+ 6953 5
+ 1 6954
* 17 6955
* 5 5243
+ 6957 17
+ 5 6958
* 112 6959
= 6960 1
* 17 6954
+ 70 6962
* 112 6958
+ 148 6964
= 6965 1
+ 6585 6962
+ 5241 6964
= 6968 6613
= 6964 1
* 17 6953
+ 6971 69
* 112 6957
+ 6973 348
= 6974 1
+ 6584 69
+ 6602 348
= 6977 6611
refl 6976
law 6979
subst 6978 69 5265 6858 6980
+ 1 348
= 6974 6982
= 6973 1
* 17 5265
* 1 6985
* 5 5938
= 6987 59
= 5938 1
* 5265 17
spec 6723 17 6724
* 69 17
= 5944 5738
refl 6992
law 6994
subst 6993 69 5265 6858 6995
= 1 5944
* 348 1
* 112 70
= 6998 6999
spec 5501 5 5502
spec 7000 17 7001
subst 6997 6992 6985 7002 6995
subst 6989 6992 6990 6996 7003
subst 6989 6990 6583 6991 7004
refl 6986
law 7006
subst 6988 6985 6583 7005 7007
* 6585 5265
spec 6701 5265 6702
* 70 5265
* 148 5243
= 7012 5244
refl 7011
law 7014
subst 7013 70 6585 6709 7015
= 1 7012
spec 6684 5265 6714
subst 7017 7011 6971 7018 7015
subst 6984 7011 7009 7016 7019
subst 6984 7009 6986 7010 7020
subst 6984 6986 6584 7008 7021
refl 6972
law 7023
subst 6983 6971 6584 7022 7024
subst 6975 6976 6600 6981 7025
+ 6957 1
* 112 7027
+ 6973 238
= 7028 7029
spec 5468 6953 5469
spec 7030 5 7031
subst 6970 6972 6600 7026 7032
refl 6967
law 7034
subst 6969 6962 6600 7033 7035
+ 1 6964
= 6965 7037
refl 6963
law 7039
subst 7038 70 6585 6709 7040
subst 6966 6967 6606 7036 7041
spec 5468 1 5469
spec 4622 6954 7043
subst 6961 6963 6606 7042 7044
subst 6961 6606 6587 6623 7045
= 6579 238
= 6578 1
+ 6954 1
+ 6958 5
= 7050 1
+ 6953 13
+ 6957 8
+ 5 7027
= 7053 7054
* 17 5268
+ 7056 8
+ 7056 1
+ 5 7058
= 7057 7059
all 7060
spec 34 6953 927
spec 7061 1 7062
spec 7055 5 7063
+ 6953 8
+ 6957 18
= 7066 7027
refl 7065
law 7068
subst 7067 8 13 4817 7069
+ 6958 1
+ 6957 25
= 7071 7072
+ 7056 5
+ 7074 1
= 7075 7057
all 7076
spec 23 6953 927
spec 7077 5 7078
spec 7073 1 7079
subst 7051 7065 7052 7070 7080
subst 7051 7052 6955 7064 7081
= 6578 13
= 6577 1
* 5 6594
* 17 6597
= 7086 1
+ 5 6953
spec 3941 6953 3942
* 5 6585
+ 4606 7090
* 17 5241
+ 4609 7092
= 7093 1
+ 5 7090
+ 17 7092
= 7096 25
= 7092 1
* 64 17
spec 5571 17 5572
* 59 17
* 69 112
= 7102 5738
refl 7101
law 7104
subst 7103 59 64 6677 7105
= 1 7102
spec 84 17 6687
subst 7107 7101 7090 7108 7105
subst 7098 7101 7099 7106 7109
subst 7098 7099 6953 7100 7110
refl 7095
law 7112
subst 7097 7090 6953 7111 7113
+ 1 7092
= 7093 7115
refl 7091
law 7117
subst 7116 4606 5 4632 7118
subst 7094 7095 7088 7114 7119
spec 4639 6585 4640
subst 7087 7091 7088 7120 7121
subst 7087 7088 6954 7089 7122
= 6577 70
refl 403
law 7125
subst 7124 402 6594 6828 7126
subst 7084 7085 6954 7123 7127
refl 404
law 7129
subst 7083 403 6954 7128 7130
subst 7048 7049 6955 7082 7131
refl 405
law 7133
subst 7047 404 6955 7132 7134
subst 6952 6956 6587 7046 7135
refl 406
law 7137
subst 6951 405 6587 7136 7138
subst 6581 6933 6870 6950 7139
subst 6581 6870 6588 6932 7140
subst 6581 6588 408 6869 7141
gen 7142
gen 7143
gen 7144
mp 412 6575 7145
intro 7146
* 766 5
* 6525 1
s 7149
= 7148 7150
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
= 58 364
imp 7158 89
all 7159
spec 2682 193 927
spec 220 1 927
mp 220 7161 7162
= 113 127
imp 7164 89
all 7165
imp 7166 89
imp 635 186
imp 807 7168
spec 6224 17 6225
spec 7169 112 7170
+ 193 5
= 7172 17
spec 421 5 927
+ 6 17
= 7175 1
+ 51 13
+ 168 5
= 1 7178
= 7178 1
+ 51 17
+ 7181 5
= 7182 1
+ 51 18
= 7184 216
refl 6081
law 7186
subst 7185 8 13 4817 7187
+ 7181 1
+ 51 25
= 7189 7190
spec 6632 5 6633
spec 7191 1 7192
subst 7183 6081 7177 7188 7193
= 7178 13
= 168 1
+ 5 51
spec 3941 51 3942
+ 17 51
= 1 7199
= 7199 1
+ 5 0
s 7202
+ 17 0
s 7204
= 7205 193
add0 5
law 7207
refl 7203
law 7209
subst 7206 7202 5 7208 7210
addS 5 0
law 7212
subst 7201 7203 6 7211 7213
refl 7197
law 7215
subst 7200 7197 6 7214 7216
subst 7196 7197 4771 7198 7217
refl 7
law 7219
subst 7195 6 4771 7218 7220
subst 7180 6630 7177 7194 7221
subst 7179 7 7177 7222 7220
+ 216 5
spec 6632 1 6633
spec 6631 5 7225
= 7175 42
= 6 1
+ 1 51
spec 15 1 927
spec 14 51 7230
= 1 7197
= 7197 1
+ 1 0
s 7234
= 7203 193
add0 1
law 7237
refl 7235
law 7239
subst 7236 7234 1 7238 7240
addS 1 0
law 7242
subst 7233 7235 193 7241 7243
refl 7229
law 7245
subst 7232 7229 193 7244 7246
subst 7228 7229 216 7231 7247
refl 7172
law 7249
subst 7227 193 216 7248 7250
subst 7176 7224 7177 7226 7251
subst 7176 7177 7 7223 7252
subst 7176 7 17 927 7253
mp 7173 7174 7254
intro 7255
mp 423 7171 7256
mp 7167 7257 927
mp 3963 7163 7258
* 1337 5
s 6496
= 7260 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
* 766 1
* 765 765
* 765 7270
s 7271
= 7269 7272
imp 7273 89
all 7274
= 216 765
imp 7276 89
all 7277
imp 7278 89
spec 346 380 927
= 216 568
imp 7281 89
all 7282
imp 7283 89
imp 229 7284
imp 4129 7285
spec 236 168 927
spec 7286 364 7287
mp 4125 7288 4161
mp 2729 7289 927
mp 7279 7280 7290
* 1568 5
s 6479
= 7292 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
* 561 17
* 561 1336
* 7301 7302
+ 7303 5
* 1337 7304
= 7305 7261
imp 7306 89
all 7307
imp 7308 89
* 283 5
* 283 765
* 7310 7311
+ 7312 1
spec 7298 7313 927
* 766 7313
* 6525 7312
s 7316
= 7315 7317
spec 7307 7312 927
= 7305 1
* 766 7312
+ 7321 7269
* 1337 7303
+ 7323 7260
= 7324 1
+ 7321 7272
* 1336 1336
* 1336 7327
s 7328
+ 7323 7329
= 7330 1
* 513 7312
s 7332
+ 7321 7333
* 854 7303
s 7335
+ 7323 7336
= 7337 1
+ 766 513
* 7339 7312
s 7340
+ 1337 854
* 7342 7303
s 7343
* 1 7303
s 7345
= 7344 7346
= 1 6495
= 6495 1
+ 283 168
* 7350 512
s 7351
+ 561 283
* 7353 519
s 7354
= 7355 1
+ 765 513
s 7357
= 1 7342
+ 1337 1
+ 1336 1
s 7361
= 7360 7362
spec 11 765 927
spec 7363 513 7364
refl 7339
law 7366
subst 7359 7339 7358 7365 7367
= 7355 193
* 7353 1
+ 571 288
= 7370 7371
+ 563 5
* 7373 1
+ 3377 59
= 7374 7375
all 7376
spec 80 283 927
spec 7377 168 7378
spec 7372 512 7379
refl 7352
law 7381
subst 7369 7351 7357 7380 7382
subst 7356 7358 7339 7368 7383
* 1 519
s 7385
= 6495 7386
+ 283 17
s 7388
= 1 7353
addS 283 17
law 7391
refl 7350
law 7393
subst 7390 7350 7389 7392 7394
= 563 193
+ 561 112
= 1 7397
refl 7388
law 7399
subst 7398 7388 127 927 7400
refl 561
law 7402
subst 7396 127 7388 7401 7403
subst 4783 7389 7350 7395 7404
refl 6525
law 7406
subst 7387 561 7350 7405 7407
subst 7349 7352 7339 7384 7408
subst 7348 6525 7339 7409 7407
refl 7341
law 7411
subst 7347 7339 6525 7410 7412
+ 7321 7332
s 7414
+ 7323 7335
s 7416
= 7417 193
= 1 7343
* 7342 1
* 1337 1
* 854 1
+ 7421 7422
= 7420 7423
+ 1568 5
* 7425 1
* 1568 1
+ 7427 59
= 7426 7428
all 7429
spec 80 766 927
spec 7430 513 7431
spec 7424 7312 7432
refl 7340
law 7434
subst 7419 7340 7414 7433 7435
refl 7415
law 7437
subst 7418 7414 7340 7436 7438
addS 7321 7332
law 7440
subst 7338 7415 7341 7439 7441
subst 7338 7341 7317 7413 7442
+ 7323 193
= 7330 7444
= 1 7335
= 7335 1
* 168 7310
* 512 7311
* 7448 7449
* 519 7302
* 1 7451
= 7452 7328
* 283 7301
= 1 7454
= 7454 1
* 168 5
* 283 7457
* 283 17
* 561 7459
= 7460 571
refl 7458
law 7462
subst 7461 7457 512 927 7463
+ 6957 5241
+ 5265 7465
+ 5 7466
= 1 7460
= 7460 1
+ 5 5265
* 1736 7470
* 4753 5248
= 7472 1
+ 7470 7465
+ 5248 1
+ 17 6649
= 7475 7476
spec 4512 5265 4513
spec 7477 7465 7478
* 51 7470
* 112 7470
+ 7480 7481
* 51 5248
* 127 5248
+ 7483 7484
= 7485 1
+ 7470 7481
+ 5248 7484
= 7488 7475
= 7484 1
+ 5241 6957
+ 1 5266
= 6617 7492
spec 15 5241 927
spec 7493 6957 7494
* 112 5265
+ 148 7496
* 127 5243
+ 146 7498
= 7499 1
+ 5241 7496
+ 5266 7498
= 7502 6617
= 7498 1
* 5 348
* 17 5236
= 7506 70
refl 7505
law 7508
subst 7507 348 5243 5643 7509
* 5241 17
* 5266 1
* 17 5112
= 7512 7513
spec 6685 112 6686
spec 7514 17 7515
* 148 17
* 146 112
= 7518 5738
refl 7517
law 7520
subst 7519 148 5241 5979 7521
= 1 7518
* 146 1
* 127 70
= 7524 7525
spec 5954 5 5955
spec 7526 17 7527
subst 7523 7517 7496 7528 7521
subst 7504 7517 7511 7522 7529
subst 7504 7511 7505 7516 7530
subst 7504 7505 6957 7510 7531
refl 7501
law 7533
subst 7503 7496 6957 7532 7534
+ 1 7498
= 7499 7536
refl 7497
law 7538
subst 7537 148 5241 5979 7539
subst 7500 7501 7491 7535 7540
* 127 25
+ 146 5112
= 7542 7543
* 364 8
+ 5114 4768
= 7545 7546
all 7547
spec 74 112 927
spec 7548 5 7549
spec 7544 5265 7550
subst 7490 7497 7491 7541 7551
subst 7490 7491 7465 7495 7552
refl 7487
law 7554
subst 7489 7481 7465 7553 7555
+ 1 7484
= 7485 7557
= 7483 1
* 51 5265
+ 5074 7560
+ 4140 6025
= 7562 1
+ 5 7560
+ 17 6025
= 7565 25
spec 56 5265 927
refl 7564
law 7568
subst 7566 7560 5265 7567 7569
+ 1 6025
= 7562 7571
refl 7561
law 7573
subst 7572 5074 5 6039 7574
subst 7563 7564 7470 7570 7575
spec 6046 5265 6052
subst 7559 7561 7470 7576 7577
refl 7482
law 7579
subst 7558 7480 7470 7578 7580
subst 7486 7487 7474 7556 7581
spec 6147 7470 6148
subst 7473 7482 7474 7582 7583
subst 7473 7474 7467 7479 7584
* 1736 7457
* 4753 7459
= 7587 6145
= 7459 1
* 7181 5
* 1736 17
= 7591 1
+ 5074 69
+ 4140 348
= 7594 1
+ 5 69
+ 17 348
= 7597 25
refl 7596
law 7599
subst 7598 69 5265 6858 7600
= 7594 6982
refl 7593
law 7603
subst 7602 5074 5 6039 7604
subst 7595 7596 7470 7601 7605
= 6126 6129
spec 4775 17 4776
spec 7607 5 7608
subst 7592 7593 7470 7606 7609
= 7459 6585
= 283 1
spec 2309 51 2310
= 1 1727
= 1727 1
= 1747 193
add0 17
law 7617
refl 7205
law 7619
subst 7616 7204 17 7618 7620
addS 17 0
law 7622
subst 7615 7205 168 7621 7623
refl 7199
law 7625
subst 7614 7199 168 7624 7626
subst 7612 7199 7181 7613 7627
refl 7457
law 7629
subst 7611 168 7181 7628 7630
subst 7589 7590 7470 7610 7631
refl 7586
law 7633
subst 7588 7457 7470 7632 7634
* 1 7459
= 7460 7636
subst 7637 283 1736 1760 7463
subst 7469 7586 7471 7635 7638
subst 7469 7471 7467 7585 7639
subst 7468 7458 7467 7640 7463
+ 5 5241
* 7181 7642
+ 17 5266
* 1736 7644
= 7645 1
+ 5265 6957
+ 7642 7647
+ 5243 7056
+ 7644 7649
= 7650 1
+ 5241 7647
+ 5 7652
+ 5266 7649
+ 17 7654
= 7655 25
= 7654 1
+ 5265 7491
+ 5266 7056
+ 5243 7659
= 7660 6649
refl 7658
law 7662
subst 7661 7491 7465 7495 7663
+ 5266 6649
+ 5243 6617
= 7665 7666
+ 5381 8
+ 5381 1
+ 5 7669
= 7668 7670
all 7671
spec 34 5241 927
spec 7672 5265 7673
spec 7667 6957 7674
subst 7657 7658 7466 7664 7675
refl 7653
law 7677
subst 7656 7652 7466 7676 7678
+ 7644 1
+ 17 6617
= 7680 7681
spec 4512 5241 4513
spec 7682 7647 7683
subst 7651 7653 7467 7679 7684
* 51 7642
* 17 7642
+ 7686 7687
* 51 7644
* 112 7644
+ 7689 7690
= 7691 1
+ 7642 7687
+ 7644 7690
= 7694 7680
= 7690 1
+ 69 7092
* 112 5266
+ 348 7698
= 7699 1
+ 5265 7092
+ 5243 7698
= 7702 6649
= 7698 1
* 5265 112
spec 6723 112 6724
* 348 127
= 7707 5104
refl 7102
law 7709
subst 7708 69 5265 6858 7710
= 1 7707
spec 7000 112 7001
subst 7712 7102 7092 7713 7710
subst 7704 7102 7705 7711 7714
subst 7704 7705 6957 7706 7715
refl 7701
law 7717
subst 7703 7092 6957 7716 7718
+ 1 7698
= 7699 7720
refl 7697
law 7722
subst 7721 69 5265 6858 7723
subst 7700 7701 7647 7719 7724
* 112 25
+ 348 238
= 7726 7727
spec 5468 5 5469
spec 7728 5241 7729
subst 7696 7697 7647 7725 7730
refl 7693
law 7732
subst 7695 7687 7647 7731 7733
+ 1 7690
= 7691 7735
= 7689 1
+ 5074 6760
* 51 5266
+ 4140 7739
= 7740 1
+ 5 6760
+ 17 7739
= 7743 25
spec 56 5241 927
refl 7742
law 7746
subst 7744 6760 5241 7745 7747
+ 1 7739
= 7740 7749
refl 7738
law 7751
subst 7750 5074 5 6039 7752
subst 7741 7742 7642 7748 7753
spec 6046 5241 6052
subst 7737 7738 7642 7754 7755
refl 7688
law 7757
subst 7736 7686 7642 7756 7758
subst 7692 7693 7648 7734 7759
spec 7607 7642 7608
subst 7646 7688 7648 7760 7761
subst 7646 7648 7467 7685 7762
* 7181 7310
* 1736 7301
= 7765 6126
= 7301 1
* 1736 5
* 4753 17
= 7769 1
+ 5074 148
+ 4140 146
= 7772 1
+ 5 148
+ 17 146
= 7775 25
refl 7774
law 7777
subst 7776 148 5241 5979 7778
+ 1 146
= 7772 7780
refl 7771
law 7782
subst 7781 5074 5 6039 7783
subst 7773 7774 7642 7779 7784
spec 6147 5 6148
subst 7770 7771 7642 7785 7786
= 7301 6585
refl 7310
law 7789
subst 7788 283 1736 1760 7790
subst 7767 7768 7642 7787 7791
refl 7764
law 7793
subst 7766 7310 7642 7792 7794
* 1 7301
= 7454 7796
refl 7448
law 7798
subst 7797 168 7181 7628 7799
subst 7456 7764 7643 7795 7800
subst 7456 7643 7467 7763 7801
subst 7456 7467 7458 7641 7802
subst 7456 7458 765 7464 7803
subst 7455 7448 765 7804 7799
* 1336 1
= 7806 7328
= 1 7451
= 7451 1
* 512 283
* 7810 765
* 519 561
* 7812 1336
* 1 1336
= 7813 7814
* 519 1
= 7816 7385
spec 66 512 927
spec 7817 283 7818
refl 7811
law 7820
subst 7815 7810 765 7819 7821
= 1 7813
* 7812 1
* 519 571
= 7824 7825
* 690 5
* 7827 1
* 690 59
= 7828 7829
all 7830
spec 86 512 927
spec 7831 283 7832
spec 7826 765 7833
subst 7823 7811 7449 7834 7821
subst 7809 7811 7270 7822 7835
refl 7449
law 7837
subst 7808 7449 7270 7836 7838
refl 7271
law 7840
subst 7807 7270 7449 7839 7841
subst 7453 765 7448 7805 7842
* 7301 1
* 854 7844
* 7454 7816
= 7845 7846
* 4236 59
* 690 1
* 568 7849
= 7848 7850
all 7851
* 3373 59
* 1986 70
= 7853 7854
all 7855
all 7856
spec 354 168 927
spec 7857 512 7858
spec 7852 7310 7859
spec 7847 7311 7860
subst 7447 7450 7271 7843 7861
refl 7332
law 7863
subst 7446 7332 7271 7862 7864
refl 7326
law 7866
subst 7445 7271 7332 7865 7867
subst 7331 7334 7317 7443 7868
+ 7323 1
= 7324 7870
refl 7322
law 7872
subst 7871 7269 7272 927 7873
subst 7325 7326 7317 7869 7874
+ 7303 1
* 1337 7876
+ 7323 7421
= 7877 7878
* 1568 8
+ 7292 7427
= 7880 7881
all 7882
spec 74 766 927
spec 7883 7312 7884
spec 7879 1 7885
subst 7320 7322 7317 7875 7886
mp 7318 7319 7887
intro 7888
mp 7309 7314 7889
intro 7890
mp 7300 927 7891
intro 7892
gen 7893
mp 7275 7291 7894
intro 7895
dne 7896
mp 7268 927 7897
intro 7898
gen 7899
mp 7160 7259 7900
intro 7901
dne 7902
mp 7157 927 7903
intro 7904
gen 7905
mp 378 927 7906
intro 7907
dne 7908
intro 7909
intro 7910
intro 7911
intro 7912
gen 7913
gen 7914
gen 7915
gen 7916
mp 401 7147 7917
intro 7918
* 5236 69
= 7920 1
* 112 83
* 112 69
* 127 7923
= 7924 1
* 112 5570
* 146 148
= 1 7927
spec 7526 70 7527
refl 350
law 7930
subst 7928 350 7926 7929 7931
= 7924 5112
= 7923 1
* 17 148
= 1 7935
= 7935 1
= 7935 70
refl 5570
law 7939
subst 7938 70 6585 6709 7940
subst 7937 7090 6953 7111 7941
subst 7936 5570 6953 7942 7940
* 17 64
= 7496 1
* 1 69
= 7505 59
refl 7946
law 7948
subst 7947 69 5265 6858 7949
* 6585 5
spec 6701 5 6702
* 70 5
= 7517 6585
refl 7953
law 7955
subst 7954 70 6585 6709 7956
= 1 7517
spec 6684 5 6714
subst 7958 7953 7944 7959 7956
subst 7945 7953 7951 7957 7960
subst 7945 7951 7946 7952 7961
subst 7945 7946 6953 7950 7962
= 7923 238
refl 83
law 7965
subst 7964 59 64 6677 7966
subst 7934 7944 6953 7963 7967
subst 7934 6953 5570 7943 7968
refl 7922
law 7970
subst 7933 83 5570 7969 7971
subst 7925 7926 350 7932 7972
spec 5953 59 5956
subst 7921 7922 350 7973 7974
gen 7975
gen 7976
gen 7977
gen 7978
mp 355 7919 7979
intro 7980
spec 337 1 927
mp 229 7982 927
* 168 1
* 17 6582
s 7985
= 7984 7986
imp 7987 89
all 7988
imp 7989 89
s 59
* 6 7991
= 7992 341
spec 7988 7991 927
s 64
* 193 7995
* 1 1
* 1 7997
s 7998
= 7996 7999
subst 2972 5 193 927 2974
s 6
* 6 5
s 8003
* 8002 8004
= 8005 1
+ 7997 7998
+ 7997 8007
+ 7997 8008
+ 1 8009
+ 1 8010
+ 1 8011
+ 51 8012
+ 51 8013
* 193 193
* 193 8015
s 8016
* 6 6
* 6 8018
s 8019
= 1 8020
= 8020 1
+ 8013 51
+ 339 340
+ 339 8024
+ 339 8025
+ 5 8026
+ 5 8027
+ 5 8028
+ 51 8029
+ 8030 51
= 8031 1
+ 8012 51
+ 51 8033
+ 8029 51
+ 51 8035
= 8036 216
= 8035 1
+ 51 8011
+ 1 8039
spec 6082 8011 6084
+ 8011 51
+ 1 8042
+ 8028 51
+ 5 8044
= 8045 8
= 8044 1
+ 51 8010
+ 1 8048
spec 6082 8010 6084
+ 8010 51
+ 1 8051
+ 8027 51
+ 5 8053
= 8054 8
= 8053 1
+ 51 8009
+ 1 8057
spec 6082 8009 6084
+ 8009 51
+ 1 8060
+ 8026 51
+ 5 8062
= 8063 8
= 8062 1
+ 51 8008
+ 7997 8066
+ 339 216
+ 339 1
+ 51 8069
= 8068 8070
+ 6582 8
+ 6582 1
+ 5 8073
= 8072 8074
all 8075
spec 34 7997 927
spec 8076 51 8077
spec 8071 8008 8078
+ 8008 51
+ 7997 8080
+ 8025 51
+ 339 8082
= 8083 8069
= 8082 1
+ 51 8007
+ 7997 8086
spec 8071 8007 8078
+ 8007 51
+ 7997 8089
+ 8024 51
+ 339 8091
= 8092 8069
= 8091 1
+ 51 7998
+ 7997 8095
spec 8071 7998 8078
+ 7998 51
+ 7997 8098
+ 340 51
+ 339 8100
= 8101 8069
+ 340 1
+ 1 340
= 8103 8104
spec 15 7998 927
spec 8105 51 8106
refl 8099
law 8108
subst 8102 8098 8095 8107 8109
+ 8024 1
+ 339 8103
= 8111 8112
+ 6582 5
+ 8114 1
= 8115 8072
all 8116
spec 23 7997 927
spec 8117 7998 8118
spec 8113 51 8119
subst 8094 8099 8096 8110 8120
subst 8094 8096 8086 8097 8121
refl 8090
law 8123
subst 8093 8089 8086 8122 8124
+ 8025 1
+ 339 8111
= 8126 8127
spec 8117 8007 8118
spec 8128 51 8129
subst 8085 8090 8087 8125 8130
subst 8085 8087 8066 8088 8131
refl 8081
law 8133
subst 8084 8080 8066 8132 8134
+ 8026 1
+ 339 8126
= 8136 8137
spec 8117 8008 8118
spec 8138 51 8139
subst 8065 8081 8067 8135 8140
subst 8065 8067 8057 8079 8141
refl 8061
law 8143
subst 8064 8060 8057 8142 8144
+ 8027 1
+ 5 8136
= 8146 8147
spec 22 8009 4555
spec 8148 51 8149
subst 8056 8061 8058 8145 8150
subst 8056 8058 8048 8059 8151
refl 8052
law 8153
subst 8055 8051 8048 8152 8154
+ 8028 1
+ 5 8146
= 8156 8157
spec 22 8010 4555
spec 8158 51 8159
subst 8047 8052 8049 8155 8160
subst 8047 8049 8039 8050 8161
refl 8043
law 8163
subst 8046 8042 8039 8162 8164
+ 8029 1
+ 5 8156
= 8166 8167
spec 22 8011 4555
spec 8168 51 8169
subst 8038 8043 8040 8165 8170
subst 8038 8040 8013 8041 8171
refl 8034
law 8173
subst 8037 8033 8013 8172 8174
+ 8030 1
+ 51 8166
= 8176 8177
spec 6632 8012 6633
spec 8178 51 8179
subst 8032 8034 8014 8175 8180
s 8013
= 1 8031
+ 8013 0
s 8184
+ 8030 0
s 8186
= 8187 193
add0 8013
law 8189
refl 8185
law 8191
subst 8188 8184 8013 8190 8192
addS 8013 0
law 8194
subst 8032 8185 8182 8193 8195
refl 8023
law 8197
subst 8183 8023 8182 8196 8198
= 8020 193
= 8019 1
+ 1 7997
+ 1 8202
+ 51 8203
* 216 8204
+ 5 339
+ 5 8206
+ 51 8207
* 4771 8208
= 8209 1
+ 1 8008
+ 8204 8211
+ 5 8025
+ 8208 8213
= 8214 1
+ 8203 8211
+ 51 8216
+ 8207 8213
+ 51 8218
= 8219 216
= 8218 1
+ 8202 8211
+ 1 8222
+ 8206 8213
+ 5 8224
= 8225 8
= 8224 1
+ 7997 8211
+ 1 8228
+ 339 8213
+ 5 8230
= 8231 8
+ 339 8
+ 5 8069
= 8233 8234
spec 8076 1 8077
spec 8235 8008 8236
refl 8229
law 8238
subst 8232 8228 8010 8237 8239
+ 8206 1
= 8241 8234
spec 22 7997 4555
spec 8242 8211 8243
subst 8227 8229 8011 8240 8244
refl 8223
law 8246
subst 8226 8222 8011 8245 8247
+ 8207 1
+ 5 8241
= 8249 8250
spec 22 8202 4555
spec 8251 8211 8252
subst 8221 8223 8012 8248 8253
refl 8217
law 8255
subst 8220 8216 8012 8254 8256
+ 8208 1
+ 51 8249
= 8258 8259
spec 6632 8203 6633
spec 8260 8211 8261
subst 8215 8217 8013 8257 8262
* 51 8204
* 1 8204
+ 8264 8265
* 51 8208
* 5 8208
+ 8267 8268
= 8269 1
+ 8204 8265
+ 8208 8268
= 8272 8258
= 8268 1
* 1 8203
+ 52 8275
* 5 8207
+ 4606 8277
= 8278 1
+ 1 8275
+ 5 8277
= 8281 8
= 8277 1
* 1 8202
+ 7997 8284
* 5 8206
+ 339 8286
= 8287 8069
* 5 8
+ 339 59
= 8289 8290
spec 73 1 4660
spec 8291 7997 8292
refl 8285
law 8294
subst 8288 8284 8007 8293 8295
spec 8291 8202 8292
subst 8283 8285 8008 8296 8297
refl 8280
law 8299
subst 8282 8275 8008 8298 8300
+ 1 8277
= 8278 8302
refl 8276
law 8304
subst 8303 52 1 4668 8305
subst 8279 8280 8211 8301 8306
spec 4675 8203 4676
subst 8274 8276 8211 8307 8308
refl 8271
law 8310
subst 8273 8265 8211 8309 8311
+ 1 8268
= 8269 8313
= 8267 1
* 51 8203
+ 6757 8316
* 51 8207
+ 6757 8318
= 8319 1
+ 51 8316
+ 51 8318
= 8322 216
= 8318 1
* 51 8202
+ 55 8325
* 51 8206
+ 5074 8327
= 8328 1
+ 1 8325
+ 5 8327
= 8331 8
= 8327 1
* 51 7997
+ 55 8334
* 51 339
+ 5074 8336
= 8337 1
+ 1 8334
+ 5 8336
= 8340 8
spec 56 7997 927
refl 8339
law 8343
subst 8341 8334 7997 8342 8344
+ 1 8336
= 8337 8346
refl 8335
law 8348
subst 8347 55 1 5171 8349
subst 8338 8339 8202 8345 8350
spec 6050 1 6051
spec 6049 7997 8352
subst 8333 8335 8202 8351 8353
refl 8330
law 8355
subst 8332 8325 8202 8354 8356
+ 1 8327
= 8328 8358
refl 8326
law 8360
subst 8359 55 1 5171 8361
subst 8329 8330 8203 8357 8362
spec 6049 8202 8352
subst 8324 8326 8203 8363 8364
refl 8321
law 8366
subst 8323 8316 8203 8365 8367
+ 1 8318
= 8319 8369
refl 8317
law 8371
subst 8370 6757 51 6772 8372
subst 8320 8321 8204 8368 8373
spec 6779 8203 6780
subst 8315 8317 8204 8374 8375
refl 8266
law 8377
subst 8314 8264 8204 8376 8378
subst 8270 8271 8212 8312 8379
spec 4775 1 4776
spec 4774 8204 8381
subst 8210 8266 8212 8380 8382
subst 8210 8212 8013 8263 8383
* 216 8015
* 4771 8018
= 8386 4772
= 8018 1
* 216 216
* 4771 4771
= 8390 1
+ 216 8202
spec 6631 8202 7225
* 1 216
+ 6777 8394
* 51 4771
* 5 4771
+ 8396 8397
= 8398 1
+ 216 8394
+ 4771 8397
= 8401 6630
= 8397 1
+ 52 7997
+ 4606 339
+ 1 339
= 8405 8406
refl 8404
law 8408
subst 8407 52 1 4668 8409
spec 4675 1 4676
subst 8403 8404 8202 8410 8411
refl 8400
law 8413
subst 8402 8394 8202 8412 8414
+ 1 8397
= 8398 8416
= 8396 1
+ 6757 5074
= 8419 1
+ 51 55
+ 51 5074
= 8422 216
refl 8421
law 8424
subst 8423 55 1 5171 8425
+ 1 5074
= 8419 8427
refl 6778
law 8429
subst 8428 6757 51 6772 8430
subst 8420 8421 216 8426 8431
spec 6779 1 6780
subst 8418 6778 216 8432 8433
refl 8395
law 8435
subst 8417 6777 216 8434 8436
subst 8399 8400 8392 8415 8437
spec 4774 216 8381
subst 8391 8395 8392 8438 8439
subst 8391 8392 8204 8393 8440
* 216 193
* 4771 6
= 8443 4772
refl 8442
law 8445
subst 8444 193 216 7248 8446
* 1 6
= 8018 8448
refl 8015
law 8450
subst 8449 193 216 7248 8451
subst 8388 8442 8389 8447 8452
subst 8388 8389 8204 8441 8453
refl 8385
law 8455
subst 8387 8015 8204 8454 8456
* 1 8018
= 8019 8458
refl 8016
law 8460
subst 8459 193 216 7248 8461
subst 8201 8385 8205 8457 8462
subst 8201 8205 8013 8384 8463
refl 8017
law 8465
subst 8200 8016 8013 8464 8466
subst 8022 8182 8023 8199 8467
subst 8022 8023 8014 8181 8468
subst 8021 8017 8014 8469 8466
+ 51 216
+ 51 8202
* 8471 8472
+ 51 4771
+ 51 8206
* 8474 8475
= 8476 1
+ 1 8211
+ 51 8478
+ 8472 8479
+ 5 8213
+ 51 8481
+ 8475 8482
= 8483 1
+ 8202 8479
+ 51 8485
+ 8206 8482
+ 51 8487
= 8488 216
= 8487 1
+ 7997 8479
+ 1 8491
+ 339 8482
+ 5 8493
= 8494 8
= 8493 1
+ 7997 8478
+ 51 8497
+ 339 8481
+ 51 8499
= 8500 216
= 8499 1
spec 8235 8211 8236
subst 8502 8229 8011 8240 8503
refl 8498
law 8505
subst 8501 8497 8011 8504 8506
spec 8071 8478 8078
subst 8496 8498 8039 8507 8508
refl 8492
law 8510
subst 8495 8491 8039 8509 8511
spec 8242 8479 8243
subst 8490 8492 8040 8512 8513
subst 8490 8040 8013 8041 8514
refl 8486
law 8516
subst 8489 8485 8013 8515 8517
+ 8475 1
+ 51 8241
= 8519 8520
spec 6632 8202 6633
spec 8521 8479 8522
subst 8484 8486 8014 8518 8523
* 51 8472
* 216 8472
+ 8525 8526
* 51 8475
* 4771 8475
+ 8528 8529
= 8530 1
+ 8472 8526
+ 8475 8529
= 8533 8519
= 8529 1
+ 1 8007
+ 8472 8536
+ 5 8024
+ 8475 8538
= 8539 1
+ 8202 8536
+ 51 8541
+ 8206 8538
+ 51 8543
= 8544 216
= 8543 1
+ 7997 8536
+ 1 8547
+ 339 8538
+ 5 8549
= 8550 8
spec 8235 8007 8236
refl 8548
law 8553
subst 8551 8547 8211 8552 8554
spec 8242 8536 8243
subst 8546 8548 8478 8555 8556
refl 8542
law 8558
subst 8545 8541 8478 8557 8559
spec 8521 8536 8522
subst 8540 8542 8479 8560 8561
* 1 8472
+ 8525 8563
* 5 8475
+ 8528 8565
= 8566 1
+ 8472 8563
+ 8475 8565
= 8569 8519
= 8565 1
+ 52 8284
+ 4606 8286
= 8573 1
+ 1 8284
+ 5 8286
= 8576 8
refl 8575
law 8578
subst 8577 8284 8007 8293 8579
+ 1 8286
= 8573 8581
refl 8572
law 8583
subst 8582 52 1 4668 8584
subst 8574 8575 8536 8580 8585
spec 4675 8202 4676
subst 8571 8572 8536 8586 8587
refl 8568
law 8589
subst 8570 8563 8536 8588 8590
+ 1 8565
= 8566 8592
= 8528 1
+ 6757 8325
+ 6757 8327
= 8596 1
+ 51 8325
+ 51 8327
= 8599 216
refl 8598
law 8601
subst 8600 8325 8202 8354 8602
= 8596 8358
refl 8595
law 8605
subst 8604 6757 51 6772 8606
subst 8597 8598 8472 8603 8607
spec 6779 8202 6780
subst 8594 8595 8472 8608 8609
refl 8564
law 8611
subst 8593 8525 8472 8610 8612
subst 8567 8568 8537 8591 8613
spec 4774 8472 8381
subst 8535 8564 8537 8614 8615
subst 8535 8537 8479 8562 8616
refl 8532
law 8618
subst 8534 8526 8479 8617 8619
+ 1 8529
= 8530 8621
refl 8527
law 8623
subst 8622 8525 8472 8610 8624
subst 8531 8532 8480 8620 8625
* 8474 1
+ 55 4772
= 8627 8628
spec 4775 216 4776
spec 8629 8472 8630
subst 8477 8527 8480 8626 8631
subst 8477 8480 8014 8524 8632
* 193 1
s 8634
* 8471 8635
* 8474 8004
= 8637 8627
= 8004 1
+ 8202 51
+ 8206 51
= 8641 1
+ 51 7997
+ 1 8643
spec 6082 7997 6084
+ 7997 51
+ 1 8646
+ 339 51
+ 5 8648
= 8649 8
= 8069 8406
spec 15 7997 927
spec 8651 51 8652
refl 8647
law 8654
subst 8650 8646 8643 8653 8655
spec 8242 51 8243
subst 8642 8647 8644 8656 8657
subst 8642 8644 8472 8645 8658
s 8202
= 1 8641
+ 8202 0
s 8662
+ 8206 0
s 8664
= 8665 193
add0 8202
law 8667
refl 8663
law 8669
subst 8666 8662 8202 8668 8670
addS 8202 0
law 8672
subst 8642 8663 8660 8671 8673
refl 8640
law 8675
subst 8661 8640 8660 8674 8676
= 8004 193
= 8003 1
* 216 1
* 4771 5
= 8681 1
+ 55 7997
+ 5074 339
= 8684 8406
refl 8683
law 8686
subst 8685 55 1 5171 8687
spec 4774 1 8381
subst 8682 8683 8202 8688 8689
= 8003 64
refl 8634
law 8692
subst 8691 193 216 7248 8693
subst 8679 8680 8202 8690 8694
refl 8635
law 8696
subst 8678 8634 8202 8695 8697
subst 8639 8660 8640 8677 8698
subst 8639 8640 8472 8659 8699
refl 8636
law 8701
subst 8638 8635 8472 8700 8702
* 1 8004
= 8005 8704
s 193
= 8002 1
+ 216 51
+ 4771 51
= 8709 1
+ 51 7229
+ 51 7197
= 8712 216
refl 8711
law 8714
subst 8713 7229 216 7231 8715
spec 6631 51 7225
subst 8710 8711 8471 8716 8717
s 216
= 1 8709
+ 216 0
s 8721
+ 4771 0
s 8723
= 8724 193
add0 216
law 8726
refl 8722
law 8728
subst 8725 8721 216 8727 8729
addS 216 0
law 8731
subst 8710 8722 8719 8730 8732
refl 8708
law 8734
subst 8720 8708 8719 8733 8735
= 8002 193
refl 8706
law 8738
subst 8737 193 216 7248 8739
subst 8707 8719 8708 8736 8740
subst 8707 8708 8471 8718 8741
* 8706 8635
refl 8743
law 8744
subst 8705 8706 8471 8742 8745
subst 8006 8636 8473 8703 8746
subst 8006 8473 8014 8633 8747
subst 8006 8014 8017 8470 8748
subst 8000 193 5 8001 8749
mp 7993 7994 8750
intro 8751
mp 7990 927 8752
intro 8753
gen 8754
mp 196 7983 8755
intro 8756
dne 8757
intro 8758
gen 8759
mp 347 7981 8760
intro 8761
spec 198 1 927
= 0 1
imp 8764 89
imp 229 8765
spec 189 0 927
spec 8766 1 8767
mp 229 8768 927
subst 3381 1 0 927 3506
mp 8764 8769 8770
intro 8771
mp 192 8763 8772
intro 8773
gen 8774
mp 338 8762 8775
intro 8776
imp 316 89
all 8778
= 3167 17
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
imp 616 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
* 193 5
spec 300 8790 927
spec 8789 17 8791
imp 624 89
all 8793
imp 8794 89
spec 8793 1 927
imp 3174 624
* 381 1
+ 8798 5
= 8799 512
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 735 8804
imp 8805 89
imp 8806 744
all 8807
= 309 519
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 307 8813
imp 8814 89
= 519 318
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 307 8820
imp 8821 89
imp 8815 8822
all 8823
all 8824
spec 329 112 927
spec 8825 17 8826
spec 8808 5 8827
spec 8797 1 8828
mp 316 8829 927
mp 325 8796 8830
intro 8831
mp 8795 927 8832
intro 8833
gen 8834
mp 8779 8792 8835
intro 8836
dne 8837
gen 8838
gen 8839
gen 8840
mp 336 8777 8841
intro 8842
mp 315 927 3313
intro 8844
dne 8845
mp 307 927 8846
mp 313 927 927
intro 8848
intro 8849
mp 315 927 8850
intro 8851
dne 8852
spec 464 1 927
= 364 1
= 1 3326
subst 8856 309 127 927 3337
subst 8855 309 318 3338 8857
mp 319 8854 8858
intro 8859
mp 466 927 8860
intro 8861
gen 8862
mp 312 8853 8863
intro 8864
dne 8865
mp 322 8847 8866
intro 8867
intro 8868
gen 8869
gen 8870
gen 8871
gen 8872
mp 330 8843 8873
intro 8874
= 289 168
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
imp 287 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 299 8885
all 8886
= 7 168
imp 8888 89
all 8889
imp 8890 89
+ 7984 5
= 8892 0
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
imp 8891 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
ind 299
+ 58 0
= 8904 0
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
imp 220 8909
imp 8910 89
spec 8900 0 927
mp 220 927 7162
* 193 0
+ 8914 0
= 8915 0
spec 8906 0 927
* 6 0
+ 8918 0
= 8919 1
mul0 193
law 8921
add0 8914
law 8923
subst 8920 8914 0 8922 8924
mp 8916 8917 8925
intro 8926
mp 8908 8913 8927
intro 8928
mp 8911 8912 8929
intro 8930
mp 8902 8903 8931
+ 571 5
= 8933 283
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 6246 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
mp 293 927 927
intro 8944
intro 8945
mp 295 927 8946
intro 8947
dne 8948
+ 3377 5
= 8950 561
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
imp 6337 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
= 6 283
imp 8961 89
+ 1241 1
= 8963 561
imp 8964 89
all 8965
imp 8966 89
+ 571 168
= 8968 283
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
imp 8967 8973
imp 8974 89
spec 8958 6 927
imp 7196 89
+ 782 1
= 8978 5
imp 8979 89
all 8980
imp 8981 89
imp 8977 8982
imp 2576 8983
spec 210 6 927
spec 8984 283 8985
mp 2530 8986 927
mp 8962 8987 927
mp 8967 927 8988
+ 288 6
= 8990 168
spec 8970 1 927
+ 568 168
= 8993 1
s 289
s 3360
= 8996 193
refl 8995
law 8998
subst 8997 289 17 927 8999
addS 288 5
law 9001
subst 8994 8995 168 9000 9002
mp 8991 8992 9003
intro 9004
mp 8972 8989 9005
intro 9006
mp 8975 8976 9007
intro 9008
mp 8960 927 9009
intro 9010
+ 571 0
= 9012 283
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 4129 9017
imp 9018 89
spec 8958 0 927
spec 220 112 927
mp 4129 927 9021
* 283 193
+ 9023 0
= 9024 168
spec 9014 193 927
+ 3808 0
= 9027 1
+ 288 283
= 3652 1
+ 64 1
+ 64 168
= 9031 9032
= 1 561
= 1 168
refl 6
law 9036
subst 9035 6 283 927 9037
refl 283
law 9039
subst 9034 283 6 9038 9040
+ 58 6
refl 9042
law 9043
subst 9033 6 283 9041 9044
subst 9030 8990 168 9003 9045
mulS 283 1
law 9047
add0 9023
law 9049
subst 9028 9023 9029 9048 9050
subst 9028 9029 168 9046 9051
mp 9025 9026 9052
intro 9053
mp 9016 9022 9054
intro 9055
mp 9019 9020 9056
intro 9057
mp 8960 927 9058
intro 9059
mp 8962 9011 9060
intro 9061
dne 9062
mp 8960 927 9063
intro 9064
gen 9065
mp 292 8949 9066
intro 9067
dne 9068
intro 9069
mp 295 927 3541
intro 9071
dne 9072
mp 287 9070 9073
mp 8943 927 9074
intro 9075
gen 9076
mp 298 927 9077
intro 9078
dne 9079
intro 9080
gen 9081
mp 8887 8932 9082
gen 9083
mp 301 8875 9084
intro 9085
= 8 283
imp 9087 89
all 9088
imp 9089 89
imp 9090 268
imp 229 9091
all 9092
imp 9093 272
imp 9094 89
imp 9095 89
imp 229 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
imp 280 9101
all 9102
imp 935 268
imp 229 9104
all 9105
imp 9106 200
imp 9107 89
imp 9108 89
imp 229 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
ind 280
= 59 168
imp 9116 89
all 9117
imp 9118 89
imp 935 9119
imp 229 9120
all 9121
imp 102 89
imp 9122 9123
imp 9124 89
imp 9125 89
imp 220 9126
imp 9127 89
spec 9112 193 927
= 216 0
imp 9130 89
all 9131
imp 9132 89
spec 181 0 927
imp 108 229
imp 225 9135
all 9136
spec 125 51 927
spec 9137 1 9138
spec 9136 0 9139
mp 229 9140 927
mp 935 9141 927
mp 9133 9134 9142
intro 9143
dne 9144
intro 9145
intro 9146
gen 9147
mp 9122 927 9148
mp 102 9149 3149
intro 9150
mp 9125 8913 9151
intro 9152
mp 9128 9129 9153
intro 9154
mp 9114 9115 9155
= 8 561
imp 9157 89
all 9158
imp 9159 89
imp 9160 268
imp 229 9161
all 9162
imp 635 89
imp 9163 9164
imp 9165 89
imp 9166 89
imp 229 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
* 5 168
= 216 9173
imp 9174 89
all 9175
imp 9176 89
* 17 283
= 59 9178
imp 9179 89
all 9180
imp 9181 89
imp 9090 9182
imp 229 9183
all 9184
= 113 9173
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 9185 9190
imp 9191 89
imp 9192 89
imp 9177 9193
imp 9194 89
spec 9170 8448 927
= 216 168
imp 9197 89
all 9198
imp 9199 89
spec 236 1 927
spec 235 6 9201
mp 229 9202 927
spec 220 5 927
mp 9200 9203 9204
mp 9177 927 9205
imp 9035 89
= 70 112
imp 9208 89
all 9209
imp 9210 89
= 70 148
imp 9212 89
all 9213
imp 9214 89
imp 9211 9215
spec 249 1 927
spec 248 5 9217
spec 9216 168 9218
imp 363 416
imp 229 9220
spec 9221 1 927
mp 229 9222 927
spec 251 17 6460
spec 209 168 3915
mp 9090 9225 927
mp 9207 9226 927
mp 287 9224 9227
mp 264 9223 9228
mp 268 9219 9229
mp 9182 927 9230
intro 9231
= 64 9173
spec 9180 5 927
= 6585 9178
subst 3381 1 168 927 3506
* 1 283
= 288 9237
spec 66 168 927
spec 9238 5 9239
subst 9235 168 1 9236 9240
mp 9233 9234 9241
intro 9242
mp 9182 927 9243
intro 9244
mp 9207 9232 9245
intro 9246
dne 9247
intro 9248
intro 9249
gen 9250
mp 9185 927 9251
= 8 9173
imp 9253 89
all 9254
imp 9255 89
spec 2301 1 2302
spec 4078 8448 9257
mp 121 9258 927
spec 259 1 927
spec 258 6 9260
mp 9200 9261 9204
mp 9256 9259 9262
mp 9189 9252 9263
intro 9264
mp 9192 9206 9265
intro 9266
mp 9195 9196 9267
intro 9268
intro 9269
mp 121 927 927
intro 9271
intro 9272
mp 273 927 9273
intro 9274
dne 9275
mp 121 9270 9276
intro 9277
mp 271 927 927
intro 9279
intro 9280
mp 273 927 9281
intro 9282
dne 9283
mp 271 9278 9284
intro 9285
mp 274 927 927
intro 9287
intro 9288
mp 276 927 9289
intro 9290
dne 9291
mp 274 9286 9292
intro 9293
mp 276 927 2496
intro 9295
dne 9296
mp 229 9294 9297
intro 9298
mp 277 9299 927
mp 9172 927 9300
intro 9301
gen 9302
mp 279 927 9303
intro 9304
dne 9305
intro 9306
gen 9307
mp 9103 9156 9308
gen 9309
mp 282 9086 9310
intro 9311
+ 4609 1
= 9313 69
imp 9314 89
all 9315
imp 9316 89
= 25 4609
imp 9318 89
all 9319
imp 9320 89
= 113 5454
imp 9322 89
all 9323
imp 9324 89
+ 5454 1
= 9326 5
imp 9327 89
all 9328
imp 9329 89
imp 9330 121
imp 9325 9331
spec 4079 4606 4080
spec 9332 59 9333
= 5 4606
spec 3922 4606 3923
= 1 4609
refl 4606
law 9338
subst 9337 4606 5 4632 9339
mp 9335 9336 9340
mp 9321 9334 9341
= 9326 148
imp 9343 89
all 9344
imp 9345 89
imp 229 9346
imp 6268 9347
= 147 5465
imp 9349 89
all 9350
imp 9351 89
imp 108 9352
imp 4121 9353
all 9354
* 364 17
+ 9356 1
= 9357 148
imp 9358 89
all 9359
imp 9360 89
imp 108 9361
imp 1803 9362
all 9363
all 9364
spec 157 5 927
spec 9365 5 9366
spec 9355 51 9367
spec 9348 1 9368
mp 1234 9369 1236
mp 229 9370 927
mp 9317 9342 9371
intro 9372
gen 9373
gen 9374
mp 260 9312 9375
intro 9376
+ 7199 1
= 9378 7197
imp 9379 89
all 9380
imp 9381 89
= 5333 18
imp 9383 89
all 9384
imp 9385 89
imp 9386 1798
all 9387
spec 166 5 927
spec 9388 1 9389
spec 164 51 9390
= 169 7197
imp 9392 89
all 9393
imp 9394 89
= 9378 168
imp 9396 89
all 9397
imp 9398 89
+ 1727 1
= 9400 283
imp 9401 89
all 9402
imp 9403 89
= 9400 5
imp 9405 89
all 9406
imp 9407 89
imp 2576 9408
imp 9404 9409
= 1695 17
imp 9411 89
all 9412
imp 9413 89
= 1695 5
imp 9415 89
all 9416
imp 9417 89
imp 108 9418
imp 9414 9419
all 9420
spec 125 7197 927
spec 9421 6 9422
spec 9410 7229 9423
= 7197 6
imp 7201 9408
spec 110 7197 927
spec 9426 6 9427
subst 9035 6 4771 7218 9037
subst 7201 4771 6 9429 7198
mp 9425 9428 9430
mp 9399 9424 9431
= 7 7197
imp 9433 89
all 9434
imp 9435 89
= 665 168
imp 9437 89
all 9438
imp 9439 89
imp 186 2576
imp 9440 9441
spec 2589 193 2590
spec 9442 7229 9443
mp 173 9444 927
= 193 7229
imp 7228 186
spec 110 193 927
spec 9447 7229 9448
subst 7232 7229 216 7231 7246
subst 7228 216 7229 9450 7248
mp 9446 9449 9451
mp 9436 9445 9452
mp 9395 9432 9453
mp 9382 9391 9454
intro 9455
gen 9456
gen 9457
mp 253 9377 9458
intro 9459
= 5112 348
imp 9461 89
all 9462
imp 9463 89
* 112 64
= 9465 69
spec 9462 64 927
* 127 5265
= 9468 1
* 238 5
* 5465 17
= 9471 6585
refl 9470
law 9473
subst 9472 238 17 927 9474
= 1 9471
spec 5954 1 5955
spec 5500 5 9477
subst 9476 9470 9465 9478 9474
subst 9469 9470 69 9475 9479
mp 9466 9467 9480
intro 9481
mp 9464 927 9482
intro 9483
gen 9484
mp 241 927 9485
intro 9486
dne 9487
intro 9488
gen 9489
gen 9490
gen 9491
mp 250 9460 9492
intro 9493
+ 6757 1
= 9495 69
imp 9496 89
all 9497
imp 9498 89
= 216 6757
imp 9500 89
all 9501
imp 9502 89
= 9495 5
imp 9504 89
all 9505
imp 9506 89
imp 9507 229
imp 9503 9508
spec 9137 6757 9138
spec 9509 59 9510
= 51 6757
= 51 1
imp 9513 229
spec 110 51 927
spec 9514 6757 9515
= 1 6757
refl 6757
law 9518
subst 9517 6757 51 6772 9519
mp 9512 9516 9520
mp 9503 9511 9521
= 9495 148
imp 9523 89
all 9524
imp 9525 89
imp 229 9526
imp 493 9527
= 4141 5465
imp 9529 89
all 9530
imp 9531 89
imp 108 9532
imp 359 9533
all 9534
spec 4156 5 4157
spec 9535 51 9536
spec 9528 1 9537
mp 225 9538 927
mp 229 9539 927
mp 9499 9522 9540
intro 9541
intro 9542
gen 9543
gen 9544
mp 237 9494 9545
intro 9546
imp 97 220
spec 175 0 927
spec 9548 1 9549
mp 97 9550 1213
gen 9551
mp 221 9547 9552
intro 9553
spec 2589 1 2590
spec 6223 5 9555
spec 2941 1 2942
mp 108 9557 927
mp 187 9558 927
mp 186 9556 9559
mp 204 9560 927
mp 2567 2568 9561
intro 9562
dne 9563
intro 9564
intro 9565
gen 9566
gen 9567
mp 215 9554 9568
intro 9569
mp 192 8763 927
spec 1371 1 927
+ 561 5
= 9573 1
= 1 133
refl 135
law 9576
subst 9575 135 17 927 9577
subst 4423 17 135 9578 4430
= 9573 128
+ 51 2308
+ 112 193
+ 127 6
= 1 9583
= 9583 1
+ 112 216
+ 127 4771
= 9587 1
+ 51 113
+ 51 1817
= 9590 216
spec 1739 1 1740
refl 9589
law 9593
subst 9591 113 2308 9592 9594
+ 127 216
+ 51 128
= 9596 9597
spec 5016 51 5017
spec 9598 1 9599
subst 9588 9589 9581 9595 9600
= 9583 128
refl 9582
law 9603
subst 9602 193 216 7248 9604
subst 9585 9586 9581 9601 9605
subst 9584 9582 9581 9606 9604
+ 1736 1
+ 4753 5
= 9609 1
+ 4753 1
= 9611 9597
spec 6632 112 6633
spec 9612 1 9613
subst 9610 9589 9581 9595 9614
= 9573 13
refl 665
law 9617
subst 9616 283 1736 1760 9618
subst 9574 9608 9581 9615 9619
subst 9574 9581 9582 9607 9620
subst 9580 193 5 8001 9621
subst 9574 135 17 9579 9622
mp 1332 9572 9623
intro 9624
mp 1373 927 9625
intro 9626
gen 9627
mp 196 9571 9628
intro 9629
dne 9630
mp 1335 927 9631
intro 9632
= 112 1
= 112 113
= 1 1746
refl 7204
law 9637
subst 9636 7204 17 7618 9638
subst 9635 0 1 8770 9639
subst 9634 25 5 927 9640
mp 37 927 9641
intro 9642
dne 9643
mp 1335 927 9644
intro 9645
mp 192 9633 9646
intro 9647
dne 9648
mp 1335 927 9649
intro 9650
gen 9651
mp 107 927 9652
intro 9653
dne 9654
intro 9655
intro 9656
gen 9657
gen 9658
mp 211 9570 9659
intro 9660
imp 186 89
= 8 168
imp 9663 89
all 9664
imp 9665 89
imp 9662 9666
all 9667
imp 206 9668
all 9669
imp 97 89
imp 9671 935
all 9672
ind 206
mp 97 927 1213
intro 9675
dne 9676
intro 9677
gen 9678
mp 9673 9674 9679
= 25 283
imp 9681 89
all 9682
imp 9683 89
spec 175 1 927
spec 174 17 9685
imp 9164 363
spec 9687 1 927
= 562 6
imp 9689 89
all 9690
imp 9691 89
imp 635 9692
spec 175 17 927
spec 9693 1 9694
mp 121 9695 927
subst 2586 193 5 8001 9696
mp 1335 927 9697
intro 9698
mp 272 9688 9699
mp 264 9686 9700
subst 9160 193 5 8001 9701
mp 9684 927 9702
intro 9703
gen 9704
mp 196 9571 9705
intro 9706
dne 9707
mp 9666 927 9708
intro 9709
spec 97 6 927
subst 9090 0 1 8770 9711
mp 9666 927 9712
intro 9713
mp 192 9710 9714
intro 9715
dne 9716
intro 9717
gen 9718
intro 9719
gen 9720
mp 9670 9680 9721
mp 207 9661 9722
intro 9723
= 193 0
imp 9725 89
= 6 193
imp 9727 89
all 9728
imp 9729 89
imp 9726 9730
imp 198 9731
all 9732
= 0 0
imp 9734 89
= 0 193
imp 9736 89
all 9737
imp 9738 89
imp 9735 9739
ind 198
refl 0
law 9742
mp 9734 927 9743
intro 9744
dne 9745
intro 9746
mp 9740 9741 9747
= 193 193
spec 9728 1 927
refl 193
law 9751
mp 9749 9750 9752
intro 9753
intro 9754
intro 9755
gen 9756
mp 9733 9748 9757
mp 199 9724 9758
intro 9759
mp 186 9556 927
spec 110 1 927
spec 109 5 9762
subst 2972 5 1 927 2974
mp 3381 9763 9764
mp 204 9761 9765
mp 2567 2568 9766
intro 9767
intro 9768
gen 9769
gen 9770
mp 190 9760 9771
intro 9772
nz 1
law 9774
+ 5 193
= 9776 7202
+ 1 6
= 9778 7234
= 6 0
imp 9779 9780
+ 1 168
= 9782 13
= 168 5
imp 9783 9784
all 9785
spec 46 193 927
spec 9786 0 9787
spec 9781 5 9788
+ 17 6
= 9790 1
= 1 7204
refl 7202
law 9793
subst 9792 7202 5 7208 9794
subst 7180 5 7202 9795 927
+ 17 4771
= 9797 1
+ 17 216
= 9799 7190
spec 4859 51 4860
spec 9800 1 9801
subst 9798 6081 7177 7188 9802
= 9790 25
refl 9776
law 9805
subst 9804 193 216 7248 9806
subst 9791 6080 7177 9803 9807
subst 9791 7177 7 7223 9808
subst 9791 7 7202 9796 9809
mp 9777 9789 9810
mp 9725 9775 9811
mp 89 927 9812
intro 9813
gen 9814
mp 179 927 9815
intro 9816
dne 9817
intro 9818
gen 9819
mp 182 9773 9820
intro 9821
spec 9438 1 927
+ 283 5
= 9824 193
= 1 135
refl 25
law 9827
subst 9826 25 5 927 9828
subst 2972 5 25 9829 2974
= 9824 1
+ 51 42
s 25
= 1 1582
= 1582 1
+ 42 51
+ 5 112
+ 9837 51
= 9838 1
+ 1 7181
spec 6082 17 6084
+ 1 7199
+ 5 1727
= 9843 8
refl 9842
law 9845
subst 9844 7199 7181 7613 9846
+ 9837 1
= 9848 4857
spec 22 17 4555
spec 9849 51 9850
subst 9839 9842 9840 9847 9851
subst 9839 9840 9832 9841 9852
s 42
= 1 9838
+ 42 0
s 9856
+ 9837 0
s 9858
= 9859 193
add0 42
law 9861
refl 9857
law 9863
subst 9860 9856 42 9862 9864
addS 42 0
law 9866
subst 9839 9857 9854 9865 9867
refl 9836
law 9869
subst 9855 9836 9854 9868 9870
= 1582 193
spec 2309 1 2310
refl 9833
law 9874
subst 9872 25 42 9873 9875
subst 9835 9854 9836 9871 9876
subst 9835 9836 9832 9853 9877
subst 9834 9833 9832 9878 9875
+ 1736 5
= 9880 1
+ 51 135
= 9882 216
refl 7190
law 9884
subst 9883 25 42 9873 9885
= 9608 9589
spec 6632 17 6633
spec 9887 1 9888
subst 9881 7190 9832 9886 9889
= 9824 13
refl 169
law 9892
subst 9891 168 7181 7628 9893
subst 9831 7189 9832 9890 9894
subst 9831 9832 9833 9879 9895
subst 9825 25 5 9830 9896
mp 170 9823 9897
intro 9898
mp 9440 927 9899
intro 9900
gen 9901
mp 107 927 9902
intro 9903
dne 9904
intro 9905
gen 9906
gen 9907
mp 176 9822 9908
intro 9909
spec 130 1 927
+ 113 5
= 9912 18
= 5333 113
= 1817 112
imp 9914 9915
= 1956 8
= 1955 5
imp 9917 9918
all 9919
spec 40 113 927
spec 9920 17 9921
spec 9916 5 9922
+ 1817 17
= 9924 1
+ 1 9837
+ 133 5
= 1 9927
= 9927 1
+ 17 127
+ 9930 5
= 9931 1
+ 5 2308
spec 32 112 4875
+ 17 1817
= 9935 25
refl 4857
law 9937
subst 9936 113 2308 9592 9938
+ 9930 1
+ 17 128
= 9940 9941
spec 4512 112 4513
spec 9942 1 9943
subst 9932 4857 9933 9939 9944
subst 9932 9933 9926 9934 9945
= 9927 13
spec 1739 5 1740
refl 159
law 9949
subst 9947 135 9837 9948 9950
subst 9929 9848 9926 9946 9951
subst 9928 159 9926 9952 9950
+ 2308 5
+ 5 127
+ 9955 17
= 9956 1
+ 1 135
+ 5 133
= 9959 8
refl 9958
law 9961
subst 9960 135 9837 9948 9962
+ 9955 1
= 9964 5025
spec 22 112 4555
spec 9965 5 9966
subst 9957 9958 9926 9963 9967
= 9924 42
refl 9912
law 9970
subst 9969 113 2308 9592 9971
subst 9925 9954 9926 9968 9972
subst 9925 9926 159 9953 9973
subst 9925 159 18 927 9974
mp 9913 9923 9975
mp 114 9911 9976
intro 9977
mp 132 927 9978
intro 9979
gen 9980
mp 162 927 9981
intro 9982
dne 9983
intro 9984
gen 9985
gen 9986
gen 9987
mp 167 9910 9988
intro 9989
* 364 112
+ 9991 1
= 9992 146
imp 9993 89
all 9994
imp 9995 89
* 512 127
+ 9997 1
= 9998 9991
imp 9999 89
all 10000
imp 10001 89
+ 5241 5112
+ 9991 10003
= 10004 146
spec 10000 10003 927
+ 5266 64
+ 9997 10007
= 10008 5738
= 1 1815
refl 475
law 10011
subst 10010 475 127 927 10012
subst 3328 127 475 10013 3330
* 1815 5
+ 5266 10015
+ 9997 10016
* 1815 1
= 10017 10018
= 1 1817
refl 113
law 10021
subst 10020 113 17 927 10022
subst 4423 17 113 10023 4430
= 10017 1
+ 5241 5381
+ 4436 10026
+ 64 10027
* 475 113
* 1815 1817
= 1 10030
= 10030 1
+ 5 364
* 10033 2308
+ 17 512
* 10035 9955
= 10036 1
+ 64 5241
+ 4436 5381
+ 10038 10039
+ 5265 5266
* 127 512
+ 4455 10042
+ 10041 10043
= 10044 1
+ 5241 10039
+ 64 10046
+ 5266 10043
+ 5265 10048
= 10049 5284
+ 5266 4482
+ 4455 6617
= 10051 10052
spec 7672 4436 7673
spec 10053 5381 10054
refl 10047
law 10056
subst 10050 10046 10027 10055 10057
+ 10041 1
+ 5265 6617
= 10059 10060
spec 5401 5241 5402
spec 10061 10039 10062
subst 10045 10047 10028 10058 10063
* 5 2308
* 364 2308
+ 10065 10066
* 17 9955
* 512 9955
+ 10068 10069
= 10070 1
+ 10038 10066
+ 10041 10069
= 10073 10059
= 10069 1
+ 4768 9991
+ 5085 9997
= 10077 1
+ 4436 9991
+ 4455 9997
= 10080 4482
spec 5092 112 5093
refl 10079
law 10083
subst 10081 9991 5381 10082 10084
+ 1 9997
= 10077 10086
refl 10076
law 10088
subst 10087 4768 4436 5094 10089
subst 10078 10079 10039 10085 10090
* 512 8
+ 5085 5091
= 10092 10093
* 519 8
* 519 5
+ 10096 7816
= 10095 10097
all 10098
spec 74 364 927
spec 10099 1 10100
spec 10094 112 10101
subst 10075 10076 10039 10091 10102
refl 10072
law 10104
subst 10074 10066 10039 10103 10105
+ 1 10069
= 10070 10107
= 10068 1
+ 59 5241
+ 69 5266
= 10111 7492
refl 10110
law 10113
subst 10112 59 64 6677 10114
spec 4623 1 4624
spec 72 112 10116
subst 10109 10110 10038 10115 10117
refl 10067
law 10119
subst 10108 10065 10038 10118 10120
subst 10071 10072 10040 10106 10121
* 10035 1
+ 70 5091
= 10123 10124
* 135 1
+ 238 59
= 10126 10127
all 10128
spec 80 5 927
spec 10129 364 10130
spec 10125 2308 10131
subst 10037 10067 10040 10122 10132
subst 10037 10040 10028 10064 10133
* 10033 113
* 10035 1817
= 10136 10123
refl 10135
law 10138
subst 10137 113 2308 9592 10139
* 1 1817
= 10030 10141
spec 4715 5 4716
refl 10029
law 10144
subst 10142 475 10033 10143 10145
subst 10032 10135 10034 10140 10146
subst 10032 10034 10028 10134 10147
subst 10031 10029 10028 10148 10145
+ 4436 5241
+ 64 10150
+ 5381 10151
+ 4455 5266
+ 5265 10153
+ 10042 10154
= 10155 1
+ 5381 10150
+ 64 10157
+ 10042 10153
+ 5265 10159
= 10160 5284
= 10159 1
+ 5381 5241
+ 4436 10163
+ 10042 5266
+ 4455 10165
= 10166 4482
+ 10042 1
+ 1 10042
= 10168 10169
spec 15 5381 927
spec 10170 5241 10171
refl 10164
law 10173
subst 10167 10163 10026 10172 10174
+ 10042 4482
+ 4455 10168
= 10176 10177
* 364 519
+ 10179 8
+ 10179 1
+ 5 10181
= 10180 10182
all 10183
spec 34 5381 927
spec 10184 4436 10185
spec 10178 5241 10186
subst 10162 10164 10027 10175 10187
refl 10158
law 10189
subst 10161 10157 10027 10188 10190
+ 10042 5284
+ 5265 10168
= 10192 10193
spec 10184 64 10185
spec 10194 10150 10195
subst 10156 10158 10028 10191 10196
* 475 1
+ 5241 10198
+ 5381 10199
+ 10042 10016
= 10201 10168
= 10016 1
+ 64 4436
+ 5241 10204
+ 5265 4455
+ 5266 10206
= 10207 1
+ 5241 4436
+ 64 10209
+ 5266 4455
+ 5265 10211
= 10212 5284
spec 7493 4436 7494
refl 10210
law 10215
subst 10213 10209 10150 10214 10216
+ 5266 5284
= 10218 10060
spec 7672 64 7673
spec 10219 4436 10220
subst 10208 10210 10151 10217 10221
= 10016 6617
= 10015 1
* 10033 1
* 10035 5
= 10226 1
+ 59 4768
+ 69 5085
= 10229 1
+ 64 4768
+ 5265 5085
= 10232 5284
refl 10231
law 10234
subst 10233 4768 4436 5094 10235
= 10229 5098
refl 10228
law 10238
subst 10237 59 64 6677 10239
subst 10230 10231 10204 10236 10240
spec 10125 1 10131
subst 10227 10228 10204 10241 10242
= 10015 64
refl 10198
law 10245
subst 10244 475 10033 10143 10246
subst 10224 10225 10204 10243 10247
refl 10199
law 10249
subst 10223 10198 10204 10248 10250
subst 10203 10205 10151 10222 10251
refl 10200
law 10253
subst 10202 10199 10151 10252 10254
+ 1 10016
= 10017 10256
+ 9991 10199
refl 10258
law 10259
subst 10257 9991 5381 10082 10260
subst 10025 10200 10152 10255 10261
subst 10025 10152 10028 10197 10262
subst 10025 10028 10029 10149 10263
subst 10019 113 17 10024 10264
subst 10009 475 127 10014 10265
mp 10005 10006 10266
intro 10267
mp 10002 927 10268
intro 10269
gen 10270
mp 116 927 10271
intro 10272
dne 10273
mp 9996 927 10274
intro 10275
gen 10276
mp 131 927 10277
intro 10278
dne 10279
intro 10280
intro 10281
gen 10282
gen 10283
gen 10284
gen 10285
mp 158 9990 10286
intro 10287
+ 364 112
+ 10289 1
= 10290 133
imp 10291 89
all 10292
imp 10293 89
+ 512 127
+ 10295 1
= 10296 10289
imp 10297 89
all 10298
imp 10299 89
+ 10289 8
= 10301 133
spec 10298 8 927
+ 10295 18
= 10304 2308
= 10304 1816
= 10304 1
+ 112 364
+ 5 10308
+ 1 10309
+ 475 113
+ 1815 1817
= 1 10312
= 10312 1
+ 10033 2308
+ 10035 9955
= 10316 1
+ 1 10308
+ 5 10318
spec 32 10308 4875
+ 364 2308
+ 5 10321
+ 512 9955
+ 17 10323
= 10324 25
= 10323 1
+ 1 10289
+ 5 10295
= 10328 8
spec 4715 112 4716
refl 10327
law 10331
subst 10329 10289 10308 10330 10332
+ 512 8
+ 5 1810
= 10334 10335
+ 519 8
+ 5 1825
= 10337 10338
all 10339
spec 34 364 927
spec 10340 1 10341
spec 10336 112 10342
subst 10326 10327 10318 10333 10343
refl 10322
law 10345
subst 10325 10321 10318 10344 10346
+ 10035 1
+ 17 1810
= 10348 10349
spec 4512 364 4513
spec 10350 2308 10351
subst 10317 10322 10319 10347 10352
subst 10317 10319 10310 10320 10353
+ 10033 113
+ 10035 1817
= 10356 10348
refl 10355
law 10358
subst 10357 113 2308 9592 10359
+ 1 1817
= 10312 10361
refl 10311
law 10363
subst 10362 475 10033 10143 10364
subst 10314 10355 10315 10360 10365
subst 10314 10315 10310 10354 10366
subst 10313 10311 10310 10367 10364
+ 10308 13
+ 127 512
+ 10370 4564
= 10371 1
+ 1 10033
+ 112 10373
+ 5 10035
+ 127 10375
= 10376 1
+ 112 10033
+ 1 10378
+ 127 10035
+ 5 10380
= 10381 8
+ 127 25
= 10383 9941
spec 5016 5 5017
spec 10384 364 10385
refl 10379
law 10387
subst 10382 10378 10309 10386 10388
spec 5026 10033 5027
subst 10377 10379 10310 10389 10390
+ 364 13
+ 112 10392
+ 512 4564
+ 127 10394
= 10395 128
= 10394 1
+ 1 475
+ 5 1815
= 10399 8
refl 10398
law 10401
subst 10400 475 10033 10143 10402
spec 10336 5 10342
subst 10397 10398 10373 10403 10404
refl 10393
law 10406
subst 10396 10392 10373 10405 10407
+ 10370 1
+ 127 1810
= 10409 10410
+ 475 1
= 10412 5013
all 10413
spec 23 112 927
spec 10414 364 10415
spec 10411 13 10416
subst 10372 10393 10374 10408 10417
subst 10372 10374 10310 10391 10418
+ 10308 8
+ 10370 18
= 10421 10409
refl 10420
law 10423
subst 10422 8 13 4817 10424
+ 1 18
= 10304 10426
refl 10301
law 10428
subst 10427 10289 10308 10330 10429
subst 10307 10420 10369 10425 10430
subst 10307 10369 10310 10419 10431
subst 10307 10310 10311 10368 10432
subst 10306 113 17 10024 10433
subst 10305 475 127 10014 10434
mp 10302 10303 10435
intro 10436
mp 10300 927 10437
intro 10438
gen 10439
mp 116 927 10440
intro 10441
dne 10442
mp 10294 927 10443
intro 10444
gen 10445
mp 131 927 10446
intro 10447
dne 10448
intro 10449
intro 10450
gen 10451
gen 10452
gen 10453
gen 10454
mp 145 10288 10455
intro 10456
= 5024 17
spec 1801 8 927
+ 364 18
= 10460 1
= 10460 13
= 1 1955
subst 10463 1817 112 927 2109
refl 112
law 10465
subst 6415 112 1817 10464 10466
+ 1 9955
+ 1955 5
= 1 10469
= 10469 1
+ 2305 5
= 10472 1
+ 5 1738
spec 32 127 4875
+ 17 475
= 10476 25
spec 4784 1 4785
refl 5025
law 10479
subst 10477 128 1738 10478 10480
+ 2305 1
+ 17 1799
= 10482 10483
spec 4512 127 4513
spec 10484 1 10485
subst 10473 5025 10474 10481 10486
subst 10473 10474 10468 10475 10487
= 10469 13
spec 4784 5 4785
refl 5333
law 10491
subst 10489 1817 9955 10490 10492
subst 10471 9964 10468 10488 10493
subst 10470 5333 10468 10494 10492
+ 127 13
+ 364 4564
= 10497 1
+ 5 1955
= 10499 8
refl 10361
law 10501
subst 10500 1817 9955 10490 10502
all 10336
spec 34 127 927
spec 10504 1 10505
spec 5015 5 10506
subst 10498 10361 10468 10503 10507
= 10460 1799
refl 5024
law 10510
subst 10509 8 13 4817 10511
subst 10461 10496 10468 10508 10512
subst 10461 10468 5333 10495 10513
subst 10462 1817 112 10467 10514
subst 10461 113 17 10024 10515
mp 10458 10459 10516
intro 10517
mp 1803 927 10518
intro 10519
gen 10520
mp 116 927 10521
intro 10522
dne 10523
mp 1798 927 10524
intro 10525
gen 10526
mp 116 927 10527
intro 10528
dne 10529
intro 10530
intro 10531
gen 10532
gen 10533
gen 10534
mp 126 10457 10535
intro 10536
= 7202 1
spec 106 0 927
= 7204 1
subst 10540 5 1 927 7208
mp 10538 10539 10541
intro 10542
intro 10543
gen 10544
gen 10545
mp 111 10537 10546
intro 10547
= 7229 193
spec 100 51 927
= 1 6
subst 10551 193 216 7248 9752
subst 7233 216 193 10552 7231
mp 10549 10550 10553
intro 10554
gen 10555
mp 103 10548 10556
intro 10557
spec 95 1 927
spec 3 1 927
mp 3 10559 10560
intro 10561
gen 10562
mp 98 10558 10563
intro 10564
= 7234 1
spec 90 0 927
mp 10566 10567 7238
intro 10568
gen 10569
mp 93 10565 10570
intro 10571
* 69 193
* 5 193
* 17 10574
= 10573 10575
imp 84 10576
all 10577
* 59 0
* 1 0
* 5 10580
= 10579 10581
ind 84
* 69 0
= 10584 1
* 5 0
* 17 0
= 10587 70
= 1 10586
mul0 1
law 10590
refl 10580
law 10592
subst 10589 10580 0 10591 10593
refl 10586
law 10595
subst 10588 0 10580 10594 10596
= 1 10587
mul0 5
law 10599
subst 10598 10586 0 10600 10596
subst 8764 10586 10581 10597 10601
mul0 59
law 10603
subst 10585 0 10581 10602 10604
mp 10582 10583 10605
* 348 6
= 10607 1
+ 82 69
* 348 5
+ 10610 348
= 10611 1
+ 83 69
+ 7923 348
= 10614 1
+ 59 5
* 17 10616
+ 69 17
* 112 10618
= 10619 238
* 17 6
= 1 10621
mulS 5 1
law 10623
refl 10574
law 10625
subst 10622 10574 10616 10624 10626
refl 10617
law 10628
subst 10620 10616 10574 10627 10629
= 1 10619
+ 69 1
* 112 10632
+ 7923 238
= 10633 10634
spec 5468 59 5469
spec 10635 5 10636
subst 10631 10617 10613 10637 10629
subst 10615 10617 10575 10630 10638
= 10611 6982
refl 10609
law 10641
subst 10640 82 83 927 10642
subst 10612 10613 10575 10639 10643
mulS 69 1
law 10645
subst 10608 10609 10575 10644 10646
intro 10647
gen 10648
mp 10578 10606 10649
gen 10650
gen 10651
mp 87 10572 10652
intro 10653
* 1407 5
= 10655 1
* 1 18
* 5 1407
= 10658 1
+ 6585 64
+ 5241 5265
= 10661 1
+ 70 64
+ 148 5265
+ 148 1
= 10664 10665
spec 66 1 927
spec 65 5 10667
refl 10663
law 10669
subst 10666 64 59 10668 10670
+ 1 5265
= 10661 10672
spec 65 17 10667
refl 10660
law 10675
subst 10673 6585 70 10674 10676
subst 10662 10663 77 10671 10677
* 5 113
+ 5241 59
= 10679 10680
spec 73 17 4660
spec 10681 5 10682
subst 10659 10660 77 10678 10683
* 1407 1
* 1 1407
= 10685 10686
spec 66 18 927
spec 10687 1 10688
subst 10656 10657 77 10684 10689
gen 10690
gen 10691
gen 10692
mp 81 10654 10693
intro 10694
* 17 9776
* 17 193
+ 69 10697
= 10696 10698
imp 72 10699
all 10700
* 5 7234
+ 59 10586
= 10702 10703
ind 72
* 17 7202
= 10706 1
= 69 1
+ 59 0
+ 69 0
= 10710 10632
refl 10709
law 10712
subst 10711 0 10586 10601 10713
= 1 10710
add0 59
law 10716
subst 10715 10709 59 10717 10713
subst 10708 10709 10703 10714 10718
= 10706 70
refl 10702
law 10721
subst 10720 7234 1 7238 10722
subst 10707 59 10703 10719 10723
mp 10704 10705 10724
* 112 9790
= 10726 1
* 17 9
* 112 780
= 10729 1
+ 68 17
* 112 18
+ 10732 112
= 10733 1
+ 71 17
+ 348 148
+ 10736 112
= 10737 1
+ 70 17
+ 69 10739
+ 148 112
+ 348 10741
+ 348 1
= 10742 10743
* 112 6
= 1 10745
mulS 17 1
law 10747
refl 10697
law 10749
subst 10746 10697 10739 10748 10750
refl 10740
law 10752
subst 10744 10739 10697 10751 10753
+ 10736 1
+ 348 10665
= 10755 10756
+ 5236 5
+ 10758 1
+ 5236 8
= 10759 10760
all 10761
spec 23 69 927
spec 10762 70 10763
spec 10757 17 10764
subst 10738 10740 10698 10754 10765
= 10733 2308
refl 10731
law 10768
subst 10767 68 71 927 10769
subst 10734 10735 10698 10766 10770
mulS 17 8
law 10772
subst 10730 10731 10698 10771 10773
= 10726 238
addS 5 1
law 10776
refl 10696
law 10778
subst 10775 9776 9 10777 10779
subst 10727 10728 10698 10774 10780
intro 10781
gen 10782
mp 10701 10725 10783
gen 10784
gen 10785
mp 75 10695 10786
intro 10787
= 10574 8790
imp 65 10789
all 10790
= 10580 48
ind 65
= 10586 1
* 0 5
= 1 10795
spec 49 1 927
refl 48
law 10798
subst 10796 48 0 10797 10799
subst 10794 0 48 10800 10591
mp 10792 10793 10801
= 10621 1
= 10618 1
+ 64 5
* 6 17
= 1 10806
spec 62 1 927
spec 61 5 10808
refl 8790
law 10810
subst 10807 8790 10805 10809 10811
= 10618 42
refl 10616
law 10814
subst 10813 59 64 927 10815
subst 10804 10805 8790 10812 10816
subst 10803 10616 8790 10817 10624
intro 10818
gen 10819
mp 10791 10802 10820
gen 10821
mp 67 10788 10822
intro 10823
* 6 193
+ 10574 193
= 10825 10826
imp 61 10827
all 10828
+ 10580 0
= 8914 10830
ind 61
= 8918 1
+ 10586 0
= 1 10834
add0 10580
law 10836
refl 10830
law 10838
subst 10835 10830 10580 10837 10839
subst 8764 10580 10830 10840 10594
subst 10833 0 10830 10841 8922
mp 10831 10832 10842
* 168 6
= 10844 1
+ 7457 168
= 10846 1
+ 60 6
+ 69 5
+ 10849 168
= 10850 1
+ 60 5
s 10852
+ 10849 17
s 10854
= 10855 1
+ 10616 1
s 10857
+ 10618 5
s 10859
= 10860 1
+ 10616 193
+ 10618 6
= 10863 9778
refl 10862
law 10865
subst 10864 10616 10574 10627 10866
= 1 10863
addS 10616 1
law 10869
subst 10868 10862 10858 10870 10866
subst 10861 10862 10826 10867 10871
= 10855 193
+ 10849 1
+ 10632 5
= 10874 10875
+ 445 1
+ 10743 5
= 10877 10878
all 10879
spec 29 59 927
spec 10880 1 10881
spec 10876 5 10882
refl 10853
law 10884
subst 10873 10852 10857 10883 10885
subst 10856 10858 10826 10872 10886
addS 60 5
law 10888
subst 10851 10853 10826 10887 10889
= 10846 9782
subst 10891 58 60 927 9044
subst 10847 10848 10826 10890 10892
mulS 6 1
law 10894
subst 10845 9042 10826 10893 10895
intro 10896
gen 10897
mp 10829 10843 10898
gen 10899
mp 63 10824 10900
intro 10901
* 51 193
= 10903 193
imp 56 10904
all 10905
* 51 0
= 10907 0
ind 56
mul0 51
law 10910
mp 10908 10909 10911
* 51 6
= 10913 1
+ 55 51
+ 5074 51
= 10916 1
+ 55 0
s 10918
+ 5074 0
s 10920
= 10921 1
s 55
s 5074
= 10924 193
refl 10923
law 10926
subst 10925 55 1 927 10927
= 10921 193
add0 55
law 10930
refl 10919
law 10932
subst 10929 10918 55 10931 10933
subst 10922 10923 193 10928 10934
addS 55 0
law 10936
subst 10917 10919 193 10935 10937
mulS 51 1
law 10939
subst 10914 10915 193 10938 10940
intro 10941
gen 10942
mp 10906 10912 10943
mp 57 10902 10944
intro 10945
= 4606 1
+ 10580 1
+ 10586 5
= 10949 1
= 10949 13
refl 10948
law 10952
subst 10951 10580 0 10591 10953
subst 10950 2 1 10560 10954
mulS 1 0
law 10956
subst 10947 10948 1 10955 10957
gen 10958
mp 54 10946 10959
intro 10960
* 0 193
= 10962 0
imp 49 10963
all 10964
* 0 0
= 10966 0
ind 49
mul0 0
law 10969
mp 10967 10968 10970
* 0 6
= 10972 1
+ 48 0
+ 10795 0
= 10975 1
add0 48
law 10977
subst 10976 48 0 927 10978
mulS 0 1
law 10980
subst 10973 10974 0 10979 10981
intro 10982
gen 10983
mp 10965 10971 10984
mp 50 10961 10985
intro 10986
= 113 25
imp 10988 3359
= 128 8
= 127 5
imp 10990 10991
all 10992
spec 40 17 927
spec 10993 5 10994
spec 10989 1 10995
= 135 1
= 9837 1
spec 14 5 7230
subst 10998 13 8 10999 927
subst 10997 42 8 11000 9873
mp 36 10996 11001
intro 11002
gen 11003
gen 11004
gen 11005
mp 47 10987 11006
intro 11007
+ 17 193
= 11009 9776
imp 11010 37
imp 38 11011
all 11012
= 7202 7234
imp 11014 104
ind 38
subst 10540 7234 1 7238 927
subst 2938 7202 1 11017 9795
intro 11018
mp 11015 11016 11019
= 9833 9
inj 25 8
law 11022
+ 112 6
= 11024 1
subst 11025 9776 9 10777 927
= 1 11024
addS 17 1
law 11028
refl 11009
law 11030
subst 11027 11009 9833 11029 11031
subst 9835 11009 9 11026 11032
mp 11021 11023 11033
mp 36 927 11034
intro 11035
intro 11036
gen 11037
mp 11013 11020 11038
gen 11039
gen 11040
mp 41 11008 11041
intro 11042
+ 112 18
= 11044 1
+ 1407 5
= 11046 1
+ 4564 1
+ 17 112
+ 11049 1
= 11050 5311
spec 4512 17 4513
spec 11051 1 11052
= 11046 13
spec 2309 5 2310
refl 19
law 11056
subst 11054 18 4564 11055 11057
subst 11047 11048 31 11053 11058
= 1 11046
= 1772 5310
spec 5335 5 5336
spec 11061 1 11062
subst 11060 19 20 11063 11057
subst 11045 19 31 11059 11064
gen 11065
gen 11066
gen 11067
mp 35 11043 11068
intro 11069
+ 17 13
+ 135 17
= 1 11072
spec 5335 1 5336
spec 4511 5 11074
refl 26
law 11076
subst 11073 26 11071 11075 11077
= 11044 113
refl 20
law 11080
subst 11079 8 13 4817 11081
subst 11045 11071 26 11078 11082
subst 11047 20 26 11083 11063
gen 11084
gen 11085
gen 11086
mp 30 11070 11087
intro 11088
+ 18 193
+ 17 9776
= 11090 11091
imp 21 11092
all 11093
+ 8 0
+ 5 7234
= 11095 11096
ind 21
+ 18 0
= 11099 1
= 18 25
= 1 7202
refl 7234
law 11103
subst 11102 7234 1 7238 11104
subst 11101 1 7234 11105 1916
add0 8
law 11107
subst 11100 8 11096 11106 11108
mp 11097 11098 11109
+ 1407 6
= 11111 1
s 19
s 11046
= 11114 1
s 20
s 11044
= 11117 1
+ 17 9
+ 112 780
= 11120 113
= 1 9790
subst 11122 9776 9 10777 9806
refl 11119
law 11124
subst 11121 9 9776 11123 11125
= 1 11120
addS 17 8
law 11128
subst 11127 11119 11116 11129 11125
subst 11118 11119 11091 11126 11130
= 11114 193
refl 11113
law 11133
subst 11132 19 20 927 11134
subst 11115 11116 11091 11131 11135
addS 18 1
law 11137
subst 11112 11113 11091 11136 11138
intro 11139
gen 11140
mp 11094 11110 11141
gen 11142
gen 11143
mp 24 11089 11144
intro 11145
= 9776 7172
imp 14 11147
all 11148
= 7234 2
ind 14
+ 0 5
= 1 11152
refl 2
law 11154
subst 11153 2 1 10560 11155
subst 10538 1 2 11156 7238
mp 11150 11151 11157
= 780 1
s 13
= 1 7175
spec 11 1 927
spec 10 5 11162
subst 11161 7172 11160 11163 7250
= 780 193
refl 9
law 11166
subst 11165 8 13 927 11167
subst 11159 11160 7172 11164 11168
subst 9791 9 7172 11169 10777
intro 11170
gen 11171
mp 11149 11158 11172
gen 11173
mp 16 11146 11174
intro 11175
+ 6 193
s 9776
= 11177 11178
imp 10 11179
all 11180
+ 193 0
= 11182 7235
ind 10
+ 6 0
= 11185 1
subst 9727 1 7234 11105 9752
add0 193
law 11188
subst 11186 193 7235 11187 11189
mp 11183 11184 11190
+ 168 6
= 11192 1
s 7
s 7178
= 11195 1
s 9
s 780
= 11198 193
refl 11197
law 11200
subst 11199 9 9776 11123 11201
= 11195 193
refl 11194
law 11204
subst 11203 7 9 927 11205
subst 11196 11197 11178 11202 11206
addS 6 1
law 11208
subst 11193 11194 11178 11207 11209
intro 11210
gen 11211
mp 11181 11191 11212
gen 11213
mp 12 11176 11214
intro 11215
+ 0 193
= 11217 193
imp 3 11218
all 11219
+ 0 0
= 11221 0
ind 3
add0 0
law 11224
mp 11222 11223 11225
+ 0 6
= 11227 1
s 2
s 11152
= 11230 193
refl 11229
law 11232
subst 11231 2 1 927 11233
addS 0 1
law 11235
subst 11228 11229 193 11234 11236
intro 11237
gen 11238
mp 11220 11226 11239
mp 4 11216 11240"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n6) → False)) → False))))) → (n4 = 0)))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + 0)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n6 + n7))))))))))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (∃ n7 : Nat, (((Nat.succ 0) + n7) = n6)))))) → (n4 = 0))))))))))) :=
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
