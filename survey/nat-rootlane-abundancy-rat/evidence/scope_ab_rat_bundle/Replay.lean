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
v n0
* 0 1
v n11
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n9
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
v n10
= 2 20
imp 21 5
all 22
imp 23 5
v n8
= 2 25
imp 26 5
all 27
imp 28 5
imp 29 16
imp 24 30
all 31
v n6
* 33 1
= 34 20
imp 35 5
all 36
imp 37 5
v n7
= 34 39
imp 40 5
all 41
imp 42 5
= 2 39
imp 44 5
all 45
imp 46 5
imp 29 47
imp 8 48
all 49
imp 50 5
imp 43 51
imp 52 5
imp 53 5
imp 38 54
imp 55 5
v n5
* 57 1
= 58 9
imp 59 5
all 60
imp 61 5
= 58 25
imp 63 5
all 64
imp 65 5
= 2 33
imp 67 5
all 68
imp 69 5
imp 13 70
imp 24 71
all 72
imp 73 5
imp 66 74
imp 75 5
imp 76 5
imp 62 77
imp 78 5
+ 15 1
= 80 33
imp 81 5
all 82
imp 83 5
= 80 57
imp 85 5
all 86
imp 87 5
v n3
* 57 89
= 90 9
v n4
v n2
* 92 93
= 94 25
* 92 0
= 96 39
= 58 33
* 57 92
= 2 99
imp 100 5
all 101
imp 102 5
* 89 93
= 2 104
imp 105 5
all 106
imp 107 5
imp 108 16
imp 103 109
all 110
* 33 57
* 112 1
* 20 9
= 113 114
imp 115 5
all 116
imp 117 5
* 25 39
= 113 119
imp 120 5
all 121
imp 122 5
* 3 20
= 2 124
imp 125 5
all 126
imp 127 5
* 9 25
= 2 129
imp 130 5
all 131
imp 132 5
* 39 33
= 2 134
imp 135 5
all 136
imp 137 5
imp 133 138
imp 128 139
all 140
imp 141 5
imp 123 142
imp 143 5
imp 144 5
imp 118 145
imp 146 5
imp 147 5
imp 111 148
imp 149 5
imp 98 150
imp 97 151
imp 95 152
imp 91 153
imp 88 154
imp 84 155
imp 79 156
imp 56 157
imp 32 158
imp 19 159
all 160
all 161
all 162
all 163
all 164
all 165
all 166
all 167
all 168
all 169
s 89
+ 171 1
s 92
* 173 0
s 174
= 172 175
imp 176 5
all 177
imp 178 5
* 1 175
+ 180 89
= 93 181
imp 182 5
all 183
imp 184 5
imp 185 5
imp 179 186
imp 187 5
s 93
+ 189 1
= 190 33
imp 191 5
all 192
imp 193 5
s 0
+ 195 1
* 189 39
s 197
= 196 198
imp 199 5
all 200
imp 201 5
* 1 198
+ 203 0
= 25 204
imp 205 5
all 206
imp 207 5
imp 208 5
imp 202 209
imp 210 5
* 189 89
s 212
= 196 213
imp 214 5
all 215
imp 216 5
* 1 213
+ 218 0
= 92 219
imp 220 5
all 221
imp 222 5
imp 223 5
imp 217 224
imp 225 5
imp 211 226
imp 194 227
all 228
all 229
imp 230 5
imp 188 231
imp 232 5
imp 233 5
all 234
imp 235 5
imp 236 5
all 237
imp 238 5
all 239
all 240
all 241
all 242
= 0 14
imp 244 5
= 2 93
imp 246 5
all 247
imp 248 5
= 80 0
imp 250 5
all 251
imp 252 5
+ 0 1
= 254 93
imp 255 5
all 256
imp 257 5
imp 258 5
imp 253 259
imp 260 5
imp 249 261
imp 245 262
all 263
all 264
= 190 0
imp 266 5
all 267
imp 268 5
imp 269 269
all 270
all 271
* 15 33
s 273
= 80 274
imp 275 5
all 276
imp 277 5
* 1 274
+ 279 14
= 39 280
imp 281 5
all 282
imp 283 5
imp 284 5
imp 278 285
imp 286 5
* 15 92
s 288
= 80 289
imp 290 5
all 291
imp 292 5
* 1 289
+ 294 14
= 57 295
imp 296 5
all 297
imp 298 5
imp 299 5
imp 293 300
imp 301 5
* 171 33
s 303
= 190 304
imp 305 5
all 306
imp 307 5
* 1 304
+ 309 93
= 39 310
imp 311 5
all 312
imp 313 5
imp 314 5
imp 308 315
imp 316 5
* 171 92
s 318
= 196 319
imp 320 5
all 321
imp 322 5
* 1 319
+ 324 0
= 57 325
imp 326 5
all 327
imp 328 5
imp 329 5
imp 323 330
imp 331 5
s 57
+ 333 1
= 334 25
imp 335 5
all 336
imp 337 5
+ 173 1
* 333 3
s 340
= 339 341
imp 342 5
all 343
imp 344 5
v n12
* 1 341
+ 347 92
= 346 348
imp 349 5
all 350
imp 351 5
imp 352 5
imp 345 353
imp 354 5
* 333 9
s 356
= 172 357
imp 358 5
all 359
imp 360 5
* 1 357
+ 362 89
= 20 363
imp 364 5
all 365
imp 366 5
imp 367 5
imp 361 368
imp 369 5
s 333
* 371 3
s 372
= 190 373
imp 374 5
all 375
imp 376 5
* 1 373
+ 378 93
= 346 379
imp 380 5
all 381
imp 382 5
imp 383 5
imp 377 384
imp 385 5
* 371 9
s 387
= 196 388
imp 389 5
all 390
imp 391 5
* 1 388
+ 393 0
= 20 394
imp 395 5
all 396
imp 397 5
imp 398 5
imp 392 399
imp 400 5
+ 92 1
= 402 89
imp 403 5
all 404
imp 405 5
+ 93 1
= 407 0
imp 408 5
all 409
imp 410 5
imp 406 411
imp 401 412
imp 386 413
imp 370 414
imp 355 415
imp 338 416
all 417
all 418
all 419
all 420
all 421
imp 422 411
imp 332 423
imp 317 424
imp 302 425
imp 287 426
all 427
all 428
all 429
all 430
all 431
all 432
all 433
= 0 94
= 334 92
imp 436 5
all 437
imp 438 5
= 80 89
imp 440 5
all 441
imp 442 5
* 92 89
+ 444 1
= 445 0
imp 446 5
all 447
imp 448 5
imp 449 269
imp 443 450
imp 439 451
imp 435 452
all 453
all 454
all 455
all 456
all 457
imp 458 5
imp 434 459
imp 460 5
imp 461 5
imp 272 462
imp 463 5
imp 464 5
imp 265 465
imp 466 5
imp 467 5
imp 243 468
imp 469 5
= 2 0
imp 471 5
all 472
imp 473 5
all 474
+ 0 93
= 1 476
= 172 93
imp 478 5
all 479
imp 480 5
s 15
* 482 89
s 483
+ 484 1
= 485 0
imp 486 5
all 487
imp 488 5
imp 481 489
imp 489 481
imp 491 5
imp 490 492
imp 493 5
imp 477 494
all 495
all 496
all 497
* 93 92
= 499 0
* 93 89
= 501 1
* 482 0
s 503
+ 504 1
= 505 93
imp 506 5
all 507
imp 508 5
* 482 92
s 510
+ 511 1
= 512 57
imp 513 5
all 514
imp 515 5
imp 509 516
imp 516 509
imp 518 5
imp 517 519
imp 520 5
imp 502 521
imp 500 522
imp 443 523
all 524
all 525
all 526
all 527
all 528
= 80 39
imp 530 5
all 531
imp 532 5
* 33 20
= 534 92
* 33 9
= 536 93
* 57 25
= 538 89
* 57 39
= 540 0
* 93 1
= 0 542
* 57 0
+ 544 1
= 545 92
imp 546 5
all 547
imp 548 5
* 3 25
+ 550 1
* 9 20
= 551 552
imp 553 5
all 554
imp 555 5
imp 549 556
imp 543 557
imp 541 558
imp 539 559
imp 537 560
imp 535 561
imp 84 562
imp 533 563
all 564
all 565
all 566
all 567
all 568
all 569
all 570
all 571
all 572
all 573
all 574
imp 575 5
imp 529 576
imp 577 5
imp 578 5
imp 498 579
imp 580 5
imp 581 5
imp 475 582
imp 583 5
imp 584 5
imp 470 585
imp 586 5
imp 587 5
imp 170 588
imp 589 5"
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
= 59 127
imp 246 89
all 247
imp 248 89
= 59 17
imp 250 89
all 251
imp 252 89
= 1 51
imp 253 254
imp 249 255
all 256
imp 249 254
imp 253 258
all 259
imp 257 260
all 261
all 262
imp 231 89
all 264
imp 265 89
imp 266 206
all 267
imp 253 253
imp 102 269
all 270
imp 271 89
imp 92 272
imp 273 89
imp 274 89
imp 102 275
imp 276 89
all 277
+ 51 1
= 279 5
imp 280 89
all 281
imp 282 89
imp 283 212
all 284
= 279 6
imp 286 89
all 287
imp 288 89
all 289
s 127
= 7 291
imp 292 89
all 293
imp 294 89
* 291 1
+ 296 5
= 297 17
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
imp 304 89
all 305
imp 306 89
all 307
all 308
= 7 127
imp 310 89
all 311
imp 312 89
+ 69 1
= 314 127
imp 315 89
imp 313 316
imp 317 89
imp 318 89
all 319
imp 320 89
imp 321 89
all 322
imp 323 89
imp 283 324
all 325
all 326
= 17 0
= 1 127
imp 328 329
= 279 127
imp 331 89
all 332
imp 333 89
* 127 1
+ 335 5
= 336 142
imp 337 89
all 338
imp 339 89
imp 340 89
imp 313 341
imp 342 89
imp 334 343
imp 344 89
imp 330 345
imp 346 89
imp 318 347
all 348
all 349
all 350
all 351
= 5 0
= 1 17
imp 353 354
= 279 17
imp 356 89
all 357
imp 358 89
= 7 17
imp 360 89
all 361
imp 362 89
+ 70 5
= 364 127
imp 365 89
all 366
imp 367 89
imp 368 89
imp 363 369
imp 370 89
imp 359 371
imp 372 89
imp 355 373
imp 374 89
imp 375 89
all 376
imp 377 89
all 378
all 379
imp 188 123
all 381
all 382
= 59 142
imp 384 89
all 385
imp 386 89
imp 249 253
imp 387 388
all 389
imp 390 89
imp 253 391
imp 392 89
imp 393 89
imp 249 394
imp 395 89
imp 387 253
imp 249 397
all 398
imp 399 89
imp 249 400
imp 401 89
imp 402 89
imp 253 403
imp 404 89
imp 396 405
all 406
all 407
all 408
= 335 17
imp 410 89
all 411
imp 412 89
= 335 18
imp 414 89
all 415
imp 416 89
= 335 5
imp 418 89
all 419
imp 420 89
imp 417 421
imp 413 422
all 423
all 424
all 425
imp 417 413
imp 421 427
all 428
all 429
all 430
+ 17 163
+ 0 335
= 432 433
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 70 5
imp 441 89
all 442
imp 443 89
imp 440 444
all 445
all 446
v n5
* 448 5
+ 142 449
* 448 1
+ 127 451
= 450 452
imp 453 89
all 454
imp 455 89
imp 456 89
all 457
imp 458 89
+ 127 449
+ 17 451
= 460 461
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
= 450 461
imp 469 89
all 470
imp 471 89
imp 472 89
all 473
imp 474 89
imp 468 475
imp 459 476
all 477
all 478
all 479
all 480
* 142 5
+ 127 482
* 142 1
+ 17 484
= 483 485
imp 486 89
all 487
imp 488 89
imp 489 89
all 490
imp 491 89
+ 17 482
+ 127 484
= 493 494
imp 495 89
all 496
imp 497 89
imp 498 89
all 499
imp 500 89
imp 492 501
all 502
all 503
all 504
= 484 127
imp 506 89
all 507
imp 508 89
imp 492 468
imp 509 510
all 511
all 512
all 513
all 514
imp 444 440
all 516
all 517
= 59 448
imp 519 89
all 520
imp 521 89
imp 522 253
imp 387 523
all 524
imp 525 89
imp 387 526
imp 527 89
imp 528 89
imp 249 529
imp 530 89
imp 249 523
all 532
imp 533 89
imp 387 534
imp 535 89
imp 536 89
imp 253 537
imp 538 89
imp 531 539
imp 459 540
all 541
all 542
all 543
all 544
imp 328 353
= 7 142
imp 547 89
all 548
imp 549 89
* 127 17
+ 551 1
= 552 142
imp 553 89
imp 550 554
imp 555 89
imp 556 89
all 557
imp 558 89
imp 334 559
imp 560 89
imp 546 561
imp 562 89
imp 318 563
all 564
all 565
all 566
all 567
imp 353 206
imp 359 321
imp 570 89
imp 569 571
imp 572 89
imp 573 89
all 574
imp 575 89
all 576
all 577
imp 215 363
all 579
all 580
s 142
+ 582 1
s 448
= 583 584
imp 585 89
all 586
imp 587 89
* 582 5
+ 589 127
= 590 448
* 582 1
+ 592 17
= 593 448
imp 594 219
imp 591 595
imp 588 596
all 597
all 598
all 599
all 600
all 601
all 602
+ 291 1
= 604 448
imp 605 89
all 606
imp 607 89
* 142 127
+ 609 17
= 610 448
imp 611 89
imp 608 612
imp 613 89
= 7 448
imp 615 89
all 616
imp 617 89
+ 482 1
= 619 448
imp 620 89
imp 618 621
imp 622 89
= 127 5
= 17 1
imp 625 89
imp 624 626
imp 627 89
imp 623 628
imp 614 629
all 630
all 631
all 632
all 633
all 634
all 635
imp 347 318
imp 563 637
imp 334 638
all 639
all 640
all 641
all 642
imp 347 315
imp 563 644
all 645
all 646
all 647
all 648
+ 142 335
= 432 650
imp 651 89
all 652
imp 653 89
imp 654 89
all 655
imp 656 89
imp 375 657
all 658
all 659
all 660
= 127 0
= 5 17
imp 662 663
= 279 142
imp 665 89
all 666
imp 667 89
= 184 142
imp 669 89
all 670
imp 671 89
+ 484 17
= 673 127
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
imp 668 680
imp 681 89
imp 664 682
imp 683 89
imp 522 397
all 685
imp 686 89
imp 249 687
imp 688 89
imp 689 89
imp 387 690
imp 691 89
imp 539 692
imp 684 693
all 694
all 695
all 696
all 697
= 25 127
imp 699 89
all 700
imp 701 89
imp 396 89
all 703
imp 704 89
imp 702 705
all 706
all 707
all 708
all 705
all 710
imp 444 421
imp 413 712
all 713
all 714
all 715
* 551 1
= 717 163
imp 718 89
all 719
imp 720 89
imp 444 721
all 722
all 723
all 724
imp 328 89
imp 721 444
imp 726 727
all 728
all 729
all 730
= 335 448
imp 732 89
all 733
imp 734 89
= 335 142
imp 736 89
all 737
imp 738 89
v n6
= 59 740
imp 741 89
all 742
imp 743 89
imp 522 387
imp 744 745
all 746
imp 747 89
imp 739 748
imp 749 89
imp 750 89
imp 735 751
imp 752 89
* 17 448
= 59 754
imp 755 89
all 756
imp 757 89
* 17 142
= 59 759
imp 760 89
all 761
imp 762 89
* 17 127
= 59 764
imp 765 89
all 766
imp 767 89
imp 763 768
imp 758 769
imp 753 770
all 771
all 772
all 773
all 774
all 775
imp 119 444
all 777
all 778
= 55 17
imp 780 89
all 781
imp 782 89
= 59 51
imp 784 89
all 785
imp 786 89
imp 253 787
imp 249 788
all 789
imp 790 89
imp 97 791
imp 792 89
imp 793 89
imp 783 794
imp 795 89
imp 257 796
all 797
all 798
= 335 69
imp 800 89
all 801
imp 802 89
imp 413 803
all 804
all 805
all 806
= 59 551
imp 808 89
all 809
imp 810 89
imp 811 249
imp 249 811
imp 813 89
imp 812 814
imp 815 89
imp 260 816
all 817
all 818
all 819
imp 387 254
imp 253 821
all 822
imp 811 253
imp 253 811
imp 825 89
imp 824 826
imp 827 89
imp 823 828
all 829
all 830
all 831
imp 387 255
all 833
imp 257 834
imp 413 835
all 836
all 837
all 838
= 59 609
imp 840 89
all 841
imp 842 89
imp 843 255
all 844
imp 257 845
imp 834 846
all 847
all 848
all 849
imp 522 258
all 851
imp 387 258
all 853
imp 522 255
all 855
* 448 142
= 59 857
imp 858 89
all 859
imp 860 89
imp 811 254
imp 861 862
all 863
imp 834 864
imp 856 865
imp 854 866
imp 852 867
all 868
all 869
all 870
all 871
imp 834 852
imp 444 873
imp 509 874
all 875
all 876
all 877
all 878
= 25 69
imp 880 89
all 881
imp 882 89
imp 283 883
all 884
all 885
imp 207 123
imp 444 887
all 888
all 889
= 48 5
imp 891 89
all 892
imp 893 89
imp 894 206
all 895
imp 253 119
imp 444 897
all 898
all 899
imp 787 254
all 901
= 69 142
= 70 127
imp 904 257
imp 903 905
imp 334 906
imp 753 907
all 908
all 909
all 910
all 911
all 912
= 70 142
imp 914 89
all 915
imp 916 89
imp 904 89
all 918
imp 919 89
imp 387 249
imp 522 921
all 922
imp 923 89
imp 920 924
imp 925 89
imp 926 89
imp 917 927
imp 928 89
* 5 17
* 930 1
* 5 142
= 931 932
imp 933 89
all 934
imp 935 89
* 5 127
= 931 937
imp 938 89
all 939
imp 940 89
all 770
imp 942 89
imp 941 943
imp 944 89
imp 945 89
imp 936 946
imp 947 89
imp 929 948
all 949
all 950
all 951
all 952
v n11
= 59 954
imp 955 89
all 956
imp 957 89
v n9
= 59 959
imp 960 89
all 961
imp 962 89
imp 963 254
imp 958 964
all 965
v n10
= 59 967
imp 968 89
all 969
imp 970 89
v n8
= 59 972
imp 973 89
all 974
imp 975 89
imp 976 254
imp 971 977
all 978
* 740 1
= 980 967
imp 981 89
all 982
imp 983 89
v n7
= 980 985
imp 986 89
all 987
imp 988 89
= 59 985
imp 990 89
all 991
imp 992 89
imp 976 993
imp 958 994
all 995
imp 996 89
imp 989 997
imp 998 89
imp 999 89
imp 984 1000
imp 1001 89
= 451 959
imp 1003 89
all 1004
imp 1005 89
= 451 972
imp 1007 89
all 1008
imp 1009 89
imp 963 744
imp 971 1011
all 1012
imp 1013 89
imp 1010 1014
imp 1015 89
imp 1016 89
imp 1006 1017
imp 1018 89
= 279 740
imp 1020 89
all 1021
imp 1022 89
= 279 448
imp 1024 89
all 1025
imp 1026 89
* 448 127
= 1028 959
= 161 972
= 482 985
= 451 740
* 740 448
* 1033 1
* 967 959
= 1034 1035
imp 1036 89
all 1037
imp 1038 89
* 972 985
= 1034 1040
imp 1041 89
all 1042
imp 1043 89
* 954 967
= 59 1045
imp 1046 89
all 1047
imp 1048 89
* 959 972
= 59 1050
imp 1051 89
all 1052
imp 1053 89
* 985 740
= 59 1055
imp 1056 89
all 1057
imp 1058 89
imp 1054 1059
imp 1049 1060
all 1061
imp 1062 89
imp 1044 1063
imp 1064 89
imp 1065 89
imp 1039 1066
imp 1067 89
imp 1068 89
imp 864 1069
imp 1070 89
imp 1032 1071
imp 1031 1072
imp 1030 1073
imp 1029 1074
imp 1027 1075
imp 1023 1076
imp 1019 1077
imp 1002 1078
imp 979 1079
imp 966 1080
all 1081
all 1082
all 1083
all 1084
all 1085
all 1086
all 1087
all 1088
all 1089
all 1090
= 279 69
imp 1092 89
all 1093
imp 1094 89
imp 283 1095
imp 359 1096
all 1097
all 1098
= 8 127
imp 1100 89
all 1101
imp 1102 89
imp 1103 253
imp 283 1104
all 1105
imp 136 89
imp 1106 1107
imp 1108 89
imp 1109 89
imp 283 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
all 1115
all 1116
* 183 127
s 1118
= 7 1119
imp 1120 89
all 1121
imp 1122 89
* 1119 1
+ 1124 5
= 1125 142
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
* 1 1119
+ 1133 5
= 142 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1123 1139
imp 1140 89
imp 1132 1141
all 1142
all 1143
all 1144
all 1145
imp 1141 89
all 1147
imp 1148 89
all 1149
all 1150
all 1151
* 5 5
* 5 1153
s 1154
= 58 1155
imp 1156 89
all 1157
imp 1158 89
imp 283 1159
all 1160
* 551 59
* 163 70
= 1162 1163
all 1164
all 1165
all 1166
all 1167
= 8 142
imp 1169 89
all 1170
imp 1171 89
imp 1172 522
imp 283 1173
all 1174
* 183 448
s 1176
* 1177 5
* 291 448
s 1179
* 1180 1
s 1181
= 1178 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 363 1189
imp 702 1190
imp 1175 1191
imp 668 1192
all 1193
all 1194
all 1195
all 1196
s 70
* 5 1198
+ 1199 1
* 17 1200
s 1201
s 69
* 1203 1198
= 1202 1204
all 1205
all 1206
all 1207
imp 219 249
imp 283 1209
all 1210
* 6 142
s 1212
* 1213 1
* 291 142
s 1215
* 1216 17
s 1217
= 1214 1218
imp 1219 89
all 1220
imp 1221 89
imp 313 1222
all 1223
imp 1224 89
all 1225
imp 1226 89
imp 1211 1227
imp 359 1228
all 1229
all 1230
s 296
+ 551 5
* 1232 1233
+ 17 1234
* 1 1233
+ 1236 17
* 1237 291
+ 1238 5
= 1235 1239
all 1240
all 1241
all 1242
all 1243
= 184 1216
imp 1245 89
all 1246
imp 1247 89
* 1 1216
+ 1249 17
= 448 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1248 1255
imp 1256 89
* 1216 1
= 1258 5
imp 1259 89
all 1260
imp 1261 89
+ 448 5
= 1263 1250
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1248 1268
imp 1269 89
imp 1262 1270
imp 1257 1271
all 1272
all 1273
all 1274
all 1275
all 1276
imp 1103 387
imp 283 1278
all 1279
= 5 1250
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1248 1285
imp 1286 89
= 184 448
imp 1288 89
all 1289
imp 1290 89
* 183 740
s 1292
= 7 1293
imp 1294 89
all 1295
imp 1296 89
* 1 1293
+ 1298 5
= 985 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1297 1304
imp 1305 89
= 127 1299
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1297 1311
imp 1312 89
imp 1306 1313
imp 1291 1314
all 1315
all 1316
imp 1317 89
imp 1287 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1103 1323
imp 1280 1324
imp 334 1325
all 1326
all 1327
all 1328
all 1329
imp 1141 1172
all 1331
all 1332
all 1333
all 1334
= 184 291
imp 1336 89
all 1337
imp 1338 89
+ 296 17
= 1340 142
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
imp 1339 1345
imp 1346 89
= 297 142
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
imp 295 1352
imp 1353 89
imp 1354 119
imp 1347 1355
all 1356
all 1357
all 1358
all 1359
imp 1141 1132
all 1361
all 1362
all 1363
all 1364
= 7 1216
imp 1366 89
all 1367
imp 1368 89
+ 1249 5
= 448 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1369 1375
imp 1376 89
imp 1377 119
imp 1257 1378
all 1379
all 1380
all 1381
all 1382
all 1383
= 143 5
imp 1385 89
all 1386
imp 1387 89
* 183 142
s 1389
= 7 1390
imp 1391 89
all 1392
imp 1393 89
* 1 1390
+ 1395 5
= 127 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1394 1401
imp 1402 89
imp 1306 1403
imp 1291 1404
all 1405
all 1406
imp 1407 89
all 1408
imp 1409 89
imp 1388 1410
imp 1106 1411
imp 283 1412
all 1413
all 1414
all 1415
all 1416
s 589
= 604 1418
imp 1419 89
all 1420
imp 1421 89
* 1 1418
+ 1423 127
= 17 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
imp 1422 1429
imp 1430 89
= 184 740
imp 1432 89
all 1433
imp 1434 89
* 183 985
s 1436
= 7 1437
imp 1438 89
all 1439
imp 1440 89
* 1 1437
+ 1442 5
= 972 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1441 1448
imp 1449 89
imp 1450 1141
imp 1435 1451
all 1452
all 1453
imp 1454 89
imp 1431 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
all 1463
all 1464
all 1465
all 1466
imp 353 89
imp 219 89
imp 283 1469
imp 1470 89
imp 253 1471
imp 1468 1472
all 1473
all 1474
imp 201 201
all 1476
all 1477
* 51 740
s 1479
= 279 1480
imp 1481 89
all 1482
imp 1483 89
* 1 1480
+ 1485 0
= 985 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1484 1491
imp 1492 89
* 51 142
s 1494
= 279 1495
imp 1496 89
all 1497
imp 1498 89
* 1 1495
+ 1500 0
= 448 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1499 1506
imp 1507 89
* 291 740
s 1509
= 184 1510
imp 1511 89
all 1512
imp 1513 89
* 1 1510
+ 1515 17
= 985 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
imp 1514 1521
imp 1522 89
+ 584 1
= 1524 972
imp 1525 89
all 1526
imp 1527 89
* 584 954
s 1529
= 583 1530
imp 1531 89
all 1532
imp 1533 89
v n12
* 1 1530
+ 1536 142
= 1535 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1534 1542
imp 1543 89
* 584 959
s 1545
= 604 1546
imp 1547 89
all 1548
imp 1549 89
* 1 1546
+ 1551 127
= 967 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1550 1557
imp 1558 89
s 584
* 1560 954
s 1561
= 184 1562
imp 1563 89
all 1564
imp 1565 89
* 1 1562
+ 1567 17
= 1535 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1566 1573
imp 1574 89
* 1560 959
s 1576
= 7 1577
imp 1578 89
all 1579
imp 1580 89
* 1 1577
+ 1582 5
= 967 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1581 1588
imp 1589 89
imp 147 123
imp 1590 1591
imp 1575 1592
imp 1559 1593
imp 1544 1594
imp 1528 1595
all 1596
all 1597
all 1598
all 1599
all 1600
imp 1601 123
imp 1377 1602
imp 1523 1603
imp 1508 1604
imp 1493 1605
all 1606
all 1607
all 1608
all 1609
all 1610
all 1611
all 1612
= 583 127
imp 1614 89
all 1615
imp 1616 89
s 161
+ 1618 1
= 1619 163
imp 1620 89
all 1621
imp 1622 89
imp 123 1623
imp 359 1624
imp 1617 1625
all 1626
all 1627
all 1628
all 1629
= 5 161
= 1524 142
imp 1632 89
all 1633
imp 1634 89
+ 609 1
= 1636 5
imp 1637 89
all 1638
imp 1639 89
imp 1640 201
imp 334 1641
imp 1635 1642
imp 1631 1643
all 1644
all 1645
all 1646
all 1647
all 1648
imp 1649 89
imp 1613 1650
imp 1651 89
imp 1652 89
imp 1478 1653
imp 1654 89
imp 1655 89
imp 1475 1656
imp 1657 89
imp 1658 89
imp 1467 1659
imp 1660 89
s 148
+ 1662 1
= 1663 150
imp 1664 89
all 1665
imp 1666 89
imp 123 1667
imp 1617 1668
all 1669
all 1670
all 1671
all 1672
s 150
+ 1674 1
= 1675 18
imp 1676 89
all 1677
imp 1678 89
= 604 17
imp 1680 89
all 1681
imp 1682 89
imp 1679 1683
all 1684
all 1685
all 1686
+ 5 17
= 1 1688
s 51
* 1690 127
s 1691
+ 1692 1
= 1693 5
imp 1694 89
all 1695
imp 1696 89
imp 1683 1697
imp 1697 1683
imp 1699 89
imp 1698 1700
imp 1701 89
imp 1689 1702
all 1703
all 1704
all 1705
s 163
+ 1707 1
= 1708 69
imp 1709 89
all 1710
imp 1711 89
imp 1712 1683
all 1713
all 1714
all 1715
= 759 5
= 764 1
* 1690 5
s 1719
+ 1720 1
= 1721 17
imp 1722 89
all 1723
imp 1724 89
* 1690 142
s 1726
+ 1727 1
= 1728 448
imp 1729 89
all 1730
imp 1731 89
imp 1725 1732
imp 1732 1725
imp 1734 89
imp 1733 1735
imp 1736 89
imp 1718 1737
imp 1717 1738
imp 334 1739
all 1740
all 1741
all 1742
all 1743
all 1744
= 279 985
imp 1746 89
all 1747
imp 1748 89
* 740 967
= 1750 142
* 740 959
= 1752 17
* 448 972
= 1754 127
* 448 985
= 1756 5
= 5 70
+ 449 1
= 1759 142
imp 1760 89
all 1761
imp 1762 89
* 954 972
+ 1764 1
* 959 967
= 1765 1766
imp 1767 89
all 1768
imp 1769 89
imp 1763 1770
imp 1758 1771
imp 1757 1772
imp 1755 1773
imp 1753 1774
imp 1751 1775
imp 1023 1776
imp 1749 1777
all 1778
all 1779
all 1780
all 1781
all 1782
all 1783
all 1784
all 1785
all 1786
all 1787
all 1788
imp 1789 89
imp 1745 1790
imp 1791 89
imp 1792 89
imp 1706 1793
imp 1794 89
imp 1795 89
imp 93 1796
imp 1797 89
imp 1798 89
imp 1661 1799
imp 1800 89
hyp
mp 1091 1802 1802
mp 1661 1802 1802
mp 93 1802 1802
mp 1706 1802 1802
mp 1745 1802 1802
mp 1789 1807 1802
intro 1808
mp 1792 1806 1809
intro 1810
mp 1795 1805 1811
intro 1812
mp 1798 1804 1813
intro 1814
mp 1801 1803 1815
intro 1816
intro 1817
* 1766 1055
s 1819
+ 1820 1
= 1821 1819
imp 1822 89
all 1823
imp 1824 89
* 972 959
* 1826 1033
spec 196 1827 1802
* 1764 1055
+ 1829 1
= 1830 1819
imp 1831 89
all 1832
imp 1833 89
= 1821 1829
imp 1835 89
all 1836
imp 1837 89
* 967 954
* 1839 1040
s 1840
+ 1841 1
* 1535 959
* 1843 1040
= 1842 1844
imp 1845 89
all 1846
imp 1847 89
+ 1844 1
= 1849 5
imp 1850 89
all 1851
imp 1852 89
= 1842 5
imp 1854 89
all 1855
imp 1856 89
imp 1853 1857
imp 1848 1858
* 954 1535
* 1860 1050
s 1861
+ 1862 1
= 1863 17
imp 1864 89
all 1865
imp 1866 89
= 1863 5
imp 1868 89
all 1869
imp 1870 89
imp 123 1871
imp 1867 1872
all 1873
* 967 985
* 1875 1033
s 1827
spec 140 1877 1802
spec 1874 1876 1878
spec 1859 1827 1879
+ 1055 1
= 1881 1055
imp 1882 89
all 1883
imp 1884 89
= 279 1055
imp 1886 89
all 1887
imp 1888 89
s 1766
+ 1890 1
= 1891 1764
imp 1892 89
all 1893
imp 1894 89
s 1839
+ 1896 1
= 1897 1843
imp 1898 89
all 1899
imp 1900 89
= 279 1040
imp 1902 89
all 1903
imp 1904 89
+ 1040 1
= 1906 5
imp 1907 89
all 1908
imp 1909 89
* 1843 5
= 1842 1911
imp 1912 89
all 1913
imp 1914 89
imp 1910 1915
imp 1905 1916
imp 1901 1917
s 1860
+ 1919 1
v n13
* 1921 967
= 1920 1922
imp 1923 89
all 1924
imp 1925 89
* 1860 17
s 1927
+ 1928 1
* 1922 5
= 1929 1930
imp 1931 89
all 1932
imp 1933 89
imp 123 1934
imp 359 1935
imp 1926 1936
all 1937
* 1535 1921
s 1939
+ 1940 1
= 1941 127
imp 1942 89
all 1943
imp 1944 89
* 1939 17
s 1946
+ 1947 1
= 1948 163
imp 1949 89
all 1950
imp 1951 89
imp 123 1952
imp 359 1953
imp 1945 1954
all 1955
all 1956
spec 1629 1826 1802
spec 1957 1875 1958
spec 1938 1033 1959
spec 1918 1033 1960
imp 1770 89
+ 1843 1
= 1963 5
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
= 7 1843
imp 1969 89
all 1970
imp 1971 89
imp 1968 1972
spec 580 1875 1802
spec 1973 1826 1974
mp 1962 1975 1802
mp 1895 1961 1976
= 279 972
imp 1978 89
all 1979
imp 1980 89
* 972 5
= 279 1982
imp 1983 89
all 1984
imp 1985 89
imp 283 1986
imp 1981 1987
spec 1098 740 1802
spec 1988 448 1989
mp 1749 1990 1802
mp 1023 1991 1802
mp 1889 1977 1992
spec 107 1033 1802
mp 1885 1993 1994
mp 1838 1880 1995
* 449 127
+ 1997 1
= 1998 1819
imp 1999 89
all 2000
imp 2001 89
= 1830 1997
imp 2003 89
all 2004
imp 2005 89
* 740 17
* 2007 142
= 1849 2008
imp 2009 89
all 2010
imp 2011 89
+ 2008 1
= 2013 5
imp 2014 89
all 2015
imp 2016 89
imp 2017 1853
imp 2012 2018
* 1922 1050
+ 2020 1
= 2021 17
imp 2022 89
all 2023
imp 2024 89
= 2021 5
imp 2026 89
all 2027
imp 2028 89
imp 123 2029
imp 2025 2030
all 2031
* 484 17
spec 140 1876 1802
spec 2032 2033 2034
spec 2019 1827 2035
= 1876 2033
= 1829 1
imp 2038 1853
spec 125 1876 1802
spec 2039 2033 2040
= 1 1997
= 1997 1
* 142 70
* 448 163
= 2045 1
* 448 17
= 2047 1
* 1750 5
* 985 954
* 2050 17
= 2051 1
* 1750 1756
* 740 972
* 2050 2054
= 2055 1
* 985 967
* 740 2057
* 448 2058
= 1 1829
* 448 740
* 2057 2061
* 972 954
* 740 985
* 2063 2064
= 2065 1
* 448 1750
* 985 2067
* 740 2050
* 972 2069
= 2070 1
* 985 1750
* 448 2072
* 972 2050
* 740 2074
= 2075 980
= 2074 1
* 2064 967
* 985 972
* 2079 1
* 972 1
* 985 2081
= 2080 2082
* 1982 1
* 972 59
= 2084 2085
all 2086
spec 86 740 1802
spec 2087 985 2088
spec 2083 967 2089
* 1055 967
* 1040 954
* 1 954
= 2092 2093
* 1 972
= 2081 2095
spec 66 985 1802
spec 2096 740 2097
refl 2091
law 2099
subst 2094 1055 2064 2098 2100
= 1 2092
* 1040 1
* 985 1
* 972 2104
= 2103 2105
* 959 5
* 2107 1
* 959 59
= 2108 2109
all 2110
spec 86 985 1802
spec 2111 740 2112
spec 2106 967 2113
subst 2102 2091 2072 2114 2100
subst 2077 2091 2078 2101 2115
subst 2077 2078 2058 2090 2116
refl 2073
law 2118
subst 2076 2072 2058 2117 2119
* 1756 1750
* 2054 1
* 740 2081
= 2122 2123
* 985 5
* 2125 1
* 985 59
= 2126 2127
all 2128
spec 86 448 1802
spec 2129 985 2130
spec 2124 1750 2131
* 985 448
* 2133 1750
* 972 740
* 2135 2050
* 1 2050
= 2136 2137
spec 2096 448 2097
refl 2134
law 2140
subst 2138 2133 1756 2139 2141
= 1 2136
* 2135 1
* 972 980
= 2144 2145
spec 2111 448 2112
spec 2146 1750 2147
subst 2143 2134 2068 2148 2141
subst 2071 2134 2121 2142 2149
subst 2071 2121 2073 2132 2150
subst 2071 2073 2059 2120 2151
* 967 2061
* 985 2153
* 954 2064
* 972 2155
= 2156 2081
= 2155 1
* 967 740
* 448 2159
* 954 985
* 740 2161
= 2162 980
* 954 1
= 2164 2093
spec 66 967 1802
spec 2165 740 2166
refl 2160
law 2168
subst 2163 2159 1750 2167 2169
* 448 967
* 2171 740
* 740 954
* 2173 1
* 740 2164
= 2174 2175
spec 2129 967 2130
spec 2176 740 2177
* 967 448
* 2179 740
* 954 740
* 2181 985
* 1 985
= 2182 2183
spec 2165 448 2166
refl 2180
law 2186
subst 2184 2179 2171 2185 2187
= 1 2182
* 2181 1
* 954 980
= 2190 2191
* 1535 5
* 2193 1
* 1535 59
= 2194 2195
all 2196
spec 86 967 1802
spec 2197 448 2198
spec 2192 740 2199
subst 2189 2180 2153 2200 2187
subst 2158 2180 2172 2188 2201
subst 2158 2172 2160 2178 2202
subst 2158 2160 2067 2170 2203
refl 2154
law 2205
subst 2157 2153 2067 2204 2206
* 2063 1
* 972 2164
= 2208 2209
spec 2111 967 2112
spec 2210 2061 2211
subst 2066 2154 2068 2207 2212
subst 2066 2068 2059 2152 2213
* 2057 1033
* 2063 1055
= 2216 2208
= 2104 2183
spec 66 740 1802
spec 2218 448 2219
refl 2215
law 2221
subst 2217 1033 2061 2220 2222
* 1 1055
= 1829 2224
spec 2165 985 2166
refl 1876
law 2227
subst 2225 1875 2057 2226 2228
subst 2038 2215 2062 2223 2229
subst 2038 2062 2059 2214 2230
subst 2060 1876 2059 2231 2228
* 448 2057
* 740 2233
* 740 2063
* 985 2235
= 2236 1
* 2061 2057
* 2064 1
* 740 2104
= 2239 2240
spec 2129 740 2130
spec 2241 2057 2242
* 1033 2057
* 1055 2063
* 1 2063
= 2245 2246
refl 2244
law 2248
subst 2247 1033 2061 2220 2249
= 1 2245
* 1055 1
* 985 980
= 2252 2253
spec 2087 448 2088
spec 2254 2057 2255
subst 2251 2244 2234 2256 2249
subst 2237 2244 2238 2250 2257
subst 2237 2238 2059 2243 2258
* 967 1756
* 740 2260
* 954 2054
* 985 2262
= 2263 2104
= 2262 1
* 448 1875
* 740 1764
= 2267 980
refl 2266
law 2269
subst 2268 1875 2057 2226 2270
* 2171 985
spec 2176 985 2177
* 2179 985
* 2181 972
= 2275 2095
refl 2274
law 2277
subst 2276 2179 2171 2185 2278
= 1 2275
spec 2192 985 2199
subst 2280 2274 2260 2281 2278
subst 2265 2274 2272 2279 2282
subst 2265 2272 2266 2273 2283
subst 2265 2266 2233 2271 2284
refl 2261
law 2286
subst 2264 2260 2233 2285 2287
* 2050 1
* 985 2164
= 2289 2290
spec 2087 967 2088
spec 2291 1756 2292
subst 2056 2261 2234 2288 2293
subst 2056 2234 2059 2259 2294
subst 2056 2059 1876 2232 2295
= 2051 2289
= 1 2054
refl 1756
law 2299
subst 2298 1756 5 1802 2300
refl 2049
law 2302
subst 2297 5 1756 2301 2303
subst 2052 2053 1876 2296 2304
* 1 17
= 2047 2306
= 1 2050
refl 1750
law 2309
subst 2308 1750 142 1802 2310
refl 482
law 2312
subst 2307 142 1750 2311 2313
subst 2048 2049 1876 2305 2314
= 2045 451
refl 5
law 2317
subst 354 5 70 1802 2318
refl 2044
law 2320
subst 2316 70 5 2319 2321
subst 2046 482 1876 2315 2322
* 1 759
= 1 2045
* 142 2306
* 448 937
= 2327 1
* 1 161
* 5 1028
= 2330 59
* 1 448
= 451 2332
spec 66 142 1802
spec 2333 17 2334
refl 2329
law 2336
subst 2331 161 759 2335 2337
* 1 142
* 2339 17
* 5 448
* 2341 1
* 5 451
= 2342 2343
spec 86 1 1802
spec 85 142 2345
spec 2344 17 2346
* 1 127
= 1997 2348
spec 2333 1 2334
refl 2033
law 2351
subst 2349 484 2339 2350 2352
* 449 1
* 448 59
= 2354 2355
* 740 5
* 2357 1
* 740 59
= 2358 2359
all 2360
spec 86 142 1802
spec 2361 1 2362
spec 2356 17 2363
subst 2042 2033 2326 2364 2352
subst 2328 2033 2340 2353 2365
subst 2328 2340 2329 2347 2366
subst 2328 2329 2324 2338 2367
= 335 2348
spec 66 17 1802
spec 2369 1 2370
subst 2316 70 2306 2371 2321
subst 2046 2326 2324 2368 2372
subst 2325 2044 2324 2373 2321
* 2341 127
= 2375 1
subst 2376 2329 2324 2338 2347
subst 2043 2340 2324 2377 2353
subst 2043 2324 2044 2374 2378
subst 2043 2044 1876 2323 2379
subst 2042 2033 1876 2380 2352
mp 2037 2041 2381
mp 2006 2036 2382
= 1636 1819
imp 2384 89
all 2385
imp 2386 89
= 1998 609
imp 2388 89
all 2389
imp 2390 89
= 2013 857
imp 2392 89
all 2393
imp 2394 89
+ 857 1
= 2396 5
imp 2397 89
all 2398
imp 2399 89
imp 2400 2017
imp 2395 2401
* 985 127
* 2403 448
+ 2404 1
= 2405 17
imp 2406 89
all 2407
imp 2408 89
= 2405 5
imp 2410 89
all 2411
imp 2412 89
imp 123 2413
imp 2409 2414
all 2415
spec 140 2033 1802
spec 2416 551 2417
spec 2402 1827 2418
= 128 127
imp 2420 89
all 2421
imp 2422 89
+ 2007 1
= 2424 448
imp 2425 89
all 2426
imp 2427 89
= 2013 449
imp 2429 89
all 2430
imp 2431 89
imp 1388 2432
imp 2428 2433
+ 2403 1
= 2435 740
imp 2436 89
all 2437
imp 2438 89
* 2403 17
+ 2440 1
= 2441 2357
imp 2442 89
all 2443
imp 2444 89
imp 123 2445
imp 2439 2446
all 2447
* 972 142
+ 2449 1
= 2450 127
imp 2451 89
all 2452
imp 2453 89
* 2449 17
+ 2455 1
= 2456 163
imp 2457 89
all 2458
imp 2459 89
imp 123 2460
imp 2454 2461
all 2462
all 2463
spec 172 484 1802
spec 2464 127 2465
spec 2448 17 2466
spec 2434 17 2467
mp 1763 2468 1802
spec 107 17 1802
mp 2423 2469 2470
mp 2391 2419 2471
= 551 1827
= 609 1
imp 2474 2400
spec 125 551 1802
spec 2475 1827 2476
* 1754 17
* 1752 127
= 2479 1
* 1754 1752
* 1752 2057
= 2482 1
* 740 1826
* 448 2484
= 1 1819
= 1819 1
* 1826 2061
* 1766 2064
= 2489 1
* 448 1752
* 972 2491
* 959 2058
= 2493 1
* 972 1752
* 448 2495
* 959 2057
* 740 2497
= 2498 980
= 2497 1
* 2054 959
* 985 959
* 2502 1
* 959 1
* 985 2504
= 2503 2505
spec 2087 972 2088
spec 2506 959 2507
* 2135 959
* 959 985
* 2510 967
* 1 967
= 2511 2512
* 1 959
= 2504 2514
spec 66 972 1802
spec 2515 740 2516
refl 2509
law 2518
subst 2513 2135 2054 2517 2519
= 1 2511
* 2510 1
* 959 2104
= 2522 2523
* 967 5
* 2525 1
* 967 59
= 2526 2527
all 2528
spec 86 972 1802
spec 2529 740 2530
spec 2524 959 2531
subst 2521 2509 2495 2532 2519
subst 2500 2509 2501 2520 2533
subst 2500 2501 2484 2508 2534
refl 2496
law 2536
subst 2499 2495 2484 2535 2537
* 1752 1
* 740 2504
= 2539 2540
spec 2129 972 2130
spec 2541 1752 2542
* 972 448
* 2544 1752
* 959 740
* 2546 2057
* 1 2057
= 2547 2548
spec 2515 448 2516
refl 2545
law 2551
subst 2549 2544 1754 2550 2552
= 1 2547
* 2546 1
* 959 980
= 2555 2556
spec 2529 448 2530
spec 2557 1752 2558
subst 2554 2545 2492 2559 2552
subst 2494 2545 2481 2553 2560
subst 2494 2481 2496 2543 2561
subst 2494 2496 2485 2538 2562
* 959 2061
* 972 2564
* 967 2064
* 959 2566
= 2567 2504
= 2566 1
* 448 2546
* 740 1875
= 2571 980
* 967 1
= 2573 2512
spec 66 959 1802
spec 2574 740 2575
refl 2570
law 2577
subst 2572 2546 1752 2576 2578
* 448 959
* 2580 740
* 1750 1
* 740 2573
= 2582 2583
spec 2129 959 2130
spec 2584 740 2585
* 959 448
* 2587 740
* 2159 985
= 2589 2183
spec 2574 448 2575
refl 2588
law 2592
subst 2590 2587 2580 2591 2593
= 1 2589
* 2159 1
* 967 980
= 2596 2597
* 954 5
* 2599 1
* 954 59
= 2600 2601
all 2602
spec 86 959 1802
spec 2603 448 2604
spec 2598 740 2605
subst 2595 2588 2564 2606 2593
subst 2569 2588 2581 2594 2607
subst 2569 2581 2570 2586 2608
subst 2569 2570 2491 2579 2609
refl 2565
law 2611
subst 2568 2564 2491 2610 2612
* 1766 1
* 959 2573
= 2614 2615
spec 2529 959 2530
spec 2616 2061 2617
subst 2490 2565 2492 2613 2618
subst 2490 2492 2485 2563 2619
= 1819 2614
refl 1827
law 2622
subst 2621 1033 2061 2220 2623
subst 2487 2488 2485 2620 2624
subst 2486 1827 2485 2625 2623
subst 2483 2496 2485 2538 2543
subst 2483 2485 1827 2626 2627
= 2479 2539
= 1 2057
refl 1752
law 2631
subst 2630 1752 17 1802 2632
refl 2478
law 2634
subst 2629 17 1752 2633 2635
subst 2480 2481 1827 2628 2636
= 609 2348
= 1 1752
refl 1754
law 2640
subst 2639 1754 127 1802 2641
refl 551
law 2643
subst 2638 127 1754 2642 2644
subst 2474 2478 1827 2637 2645
mp 2473 2477 2646
mp 2387 2472 2647
mp 2002 2383 2648
mp 1834 1996 2649
mp 1825 1828 2650
intro 2651
dne 2652
intro 2653
intro 2654
intro 2655
intro 2656
intro 2657
intro 2658
intro 2659
intro 2660
gen 2661
gen 2662
gen 2663
gen 2664
gen 2665
gen 2666
gen 2667
gen 2668
gen 2669
gen 2670
gen 2671
mp 1789 1818 2672
intro 2673
* 1726 127
s 2675
+ 2676 1
= 2677 1028
imp 2678 89
all 2679
imp 2680 89
* 1690 448
* 2682 5
s 2683
+ 2684 1
= 2685 2357
imp 2686 89
all 2687
imp 2688 89
s 2682
+ 2690 1
= 2691 740
imp 2692 89
all 2693
imp 2694 89
imp 2689 2695
* 1690 740
* 2697 5
s 2698
+ 2699 1
= 2700 69
imp 2701 89
all 2702
imp 2703 89
s 2697
+ 2705 1
= 2706 17
imp 2707 89
all 2708
imp 2709 89
imp 2704 2710
all 2711
spec 1715 1691 1802
spec 2712 142 2713
spec 2696 17 2714
= 1721 1028
imp 2716 89
all 2717
imp 2718 89
= 2677 1720
imp 2720 89
all 2721
imp 2722 89
* 2682 142
s 2724
+ 2725 1
* 1690 17
s 2727
= 2726 2728
imp 2729 89
all 2730
imp 2731 89
+ 2728 1
= 2733 5
imp 2734 89
all 2735
imp 2736 89
= 2726 5
imp 2738 89
all 2739
imp 2740 89
imp 2737 2741
imp 2732 2742
* 2697 448
s 2744
+ 2745 1
= 2746 17
imp 2747 89
all 2748
imp 2749 89
= 2746 5
imp 2751 89
all 2752
imp 2753 89
imp 123 2754
imp 2750 2755
all 2756
* 1690 1
s 2758
* 1691 17
s 2760
spec 140 2761 1802
spec 2757 2759 2762
spec 2743 161 2763
= 2761 2759
= 2676 1
imp 2766 2741
spec 125 2761 1802
spec 2767 2759 2768
= 2676 208
= 2675 1
* 1690 764
* 127 142
* 1690 2773
= 2774 2758
refl 2772
law 2776
subst 2775 764 1 1802 2777
+ 764 764
= 1 2774
= 2774 1
+ 51 51
* 2782 764
* 2782 2773
= 2784 1
* 51 764
+ 2786 2786
* 51 2773
+ 2788 2788
= 2789 1
+ 764 2786
+ 2773 2788
+ 2773 1
= 2792 2793
spec 56 764 1802
refl 2791
law 2796
subst 2794 2786 764 2795 2797
+ 1 2788
= 2789 2799
refl 2787
law 2801
subst 2800 2786 764 2795 2802
subst 2790 2791 2779 2798 2803
* 2782 1
+ 55 55
= 2805 2806
+ 51 5
* 2808 1
+ 55 59
= 2809 2810
all 2811
spec 80 51 1802
spec 2812 51 2813
spec 2807 764 2814
subst 2785 2787 2779 2804 2815
* 1 2773
= 2774 2817
= 1 2782
= 2782 1
+ 51 0
s 2821
= 2822 208
add0 51
law 2824
refl 2822
law 2826
subst 2823 2821 51 2825 2827
addS 51 0
law 2829
subst 2820 2822 1690 2828 2830
refl 2782
law 2832
subst 2819 2782 1690 2831 2833
subst 2818 1690 2782 2834 2777
subst 2781 2783 2779 2816 2835
subst 2780 2772 2779 2836 2777
+ 127 127
* 2838 17
+ 142 142
* 2840 127
= 2841 1
+ 551 551
+ 609 609
= 2844 1
+ 764 551
+ 2773 609
= 2847 2793
= 484 2339
spec 66 127 1802
spec 2849 17 2850
refl 2846
law 2852
subst 2848 551 764 2851 2853
+ 1 609
= 2844 2855
refl 2843
law 2857
subst 2856 551 764 2851 2858
subst 2845 2846 2779 2854 2859
* 2840 1
+ 484 484
= 2861 2862
* 1263 1
+ 451 59
= 2864 2865
all 2866
spec 80 127 1802
spec 2867 127 2868
spec 2863 17 2869
subst 2842 2843 2779 2860 2870
= 2675 2348
= 1726 1
* 2782 127
* 2782 142
= 2875 1
* 51 127
+ 2877 2877
+ 1494 1494
= 2879 1
+ 127 2877
+ 142 1494
= 2882 143
spec 56 127 1802
refl 2881
law 2885
subst 2883 2877 127 2884 2886
+ 1 1494
= 2879 2888
refl 2878
law 2890
subst 2889 2877 127 2884 2891
subst 2880 2881 2838 2887 2892
spec 2807 127 2814
subst 2876 2878 2838 2893 2894
= 1726 2339
refl 1691
law 2897
subst 2896 1690 2782 2834 2898
subst 2873 2874 2838 2895 2899
refl 2760
law 2901
subst 2872 1691 2838 2900 2902
subst 2771 2839 2779 2871 2903
subst 2771 2779 2772 2837 2904
subst 2771 2772 2758 2778 2905
refl 2761
law 2907
subst 2770 2760 2758 2906 2908
mp 2765 2769 2909
mp 2723 2764 2910
= 25 1028
imp 2912 89
all 2913
imp 2914 89
= 2733 127
imp 2916 89
all 2917
imp 2918 89
imp 136 2737
imp 2919 2920
= 1693 17
imp 2922 89
all 2923
imp 2924 89
imp 123 1697
imp 2925 2926
all 2927
spec 140 2759 1802
spec 2928 5 2929
spec 2921 161 2930
mp 1725 2931 1802
imp 625 136
spec 125 5 1802
spec 2933 161 2934
= 1 1028
refl 161
law 2937
subst 2936 161 759 2335 2938
* 127 448
= 1 2940
refl 759
law 2942
subst 2941 759 5 1802 2943
subst 625 759 161 2939 2944
mp 1631 2935 2945
mp 2915 2932 2946
mp 2719 2911 2947
mp 2681 2715 2948
intro 2949
mp 1733 1802 2950
= 2677 17
imp 2952 89
all 2953
imp 2954 89
= 1721 2676
imp 2956 89
all 2957
imp 2958 89
= 2733 2725
imp 2960 89
all 2961
imp 2962 89
imp 2741 2737
imp 2963 2964
spec 2928 2761 2929
spec 2965 5 2966
= 2759 2761
= 1720 1
imp 2969 2737
spec 125 2759 1802
spec 2970 2761 2971
= 1720 208
= 1 2675
subst 2974 2760 2758 2906 2902
refl 2759
law 2976
subst 2973 2758 2760 2975 2977
mp 2968 2972 2978
mp 2959 2967 2979
+ 1028 1
= 2981 17
imp 2982 89
all 2983
imp 2984 89
* 740 142
= 2726 2986
imp 2987 89
all 2988
imp 2989 89
+ 2986 1
= 2991 5
imp 2992 89
all 2993
imp 2994 89
imp 2995 2741
imp 2990 2996
spec 2757 161 2762
spec 2997 5 2998
= 2726 2357
imp 3000 89
all 3001
imp 3002 89
imp 1388 3003
imp 668 3004
imp 2695 3005
= 2706 985
imp 3007 89
all 3008
imp 3009 89
* 2697 17
s 3011
+ 3012 1
= 3013 2125
imp 3014 89
all 3015
imp 3016 89
imp 123 3017
imp 359 3018
imp 3010 3019
all 3020
* 1690 985
s 3022
+ 3023 1
= 3024 127
imp 3025 89
all 3026
imp 3027 89
* 3022 17
s 3029
+ 3030 1
= 3031 163
imp 3032 89
all 3033
imp 3034 89
imp 123 3035
imp 359 3036
imp 3028 3037
all 3038
all 3039
spec 1629 1691 1802
spec 3040 142 3041
spec 3021 17 3042
spec 3006 17 3043
mp 1732 3044 1802
mp 334 3045 1802
mp 2423 3046 2470
mp 2681 2999 3047
= 161 5
= 1028 1
imp 3050 2995
spec 125 161 1802
spec 3051 5 3052
subst 3050 759 5 1802 2335
mp 3049 3053 3054
mp 2985 3048 3055
mp 2955 2980 3056
intro 3057
mp 1734 2951 3058
intro 3059
intro 3060
intro 3061
intro 3062
gen 3063
gen 3064
gen 3065
gen 3066
gen 3067
mp 1745 2674 3068
intro 3069
imp 702 89
imp 1107 313
spec 580 5 1802
spec 3072 17 3073
= 1708 163
imp 3075 89
all 3076
imp 3077 89
spec 196 70 1802
= 314 163
imp 3080 89
all 3081
imp 3082 89
= 1619 551
imp 3084 89
all 3085
imp 3086 89
= 552 5
imp 3088 89
all 3089
imp 3090 89
= 1619 5
imp 3092 89
all 3093
imp 3094 89
imp 3091 3095
imp 3087 3096
s 1028
+ 3098 1
= 3099 17
imp 3100 89
all 3101
imp 3102 89
= 3099 5
imp 3104 89
all 3105
imp 3106 89
imp 123 3107
imp 3103 3108
all 3109
spec 140 1198 1802
spec 3110 59 3111
spec 3097 70 3112
mp 1712 3113 1802
= 128 142
imp 3115 89
all 3116
imp 3117 89
= 552 482
imp 3119 89
all 3120
imp 3121 89
imp 123 3122
imp 3118 3123
= 143 448
imp 3125 89
all 3126
imp 3127 89
= 162 449
imp 3129 89
all 3130
imp 3131 89
imp 123 3132
imp 3128 3133
all 3134
+ 448 1
= 3136 127
imp 3137 89
all 3138
imp 3139 89
+ 2047 1
= 3141 163
imp 3142 89
all 3143
imp 3144 89
imp 123 3145
imp 3140 3146
all 3147
all 3148
spec 172 5 1802
spec 3149 17 3150
spec 3135 1 3151
spec 3124 1 3152
mp 702 3153 1802
spec 107 1 1802
mp 107 3154 3155
mp 3083 3114 3156
mp 3078 3079 3157
intro 3158
mp 3071 3074 3159
intro 3160
gen 3161
gen 3162
gen 3163
mp 1716 3070 3164
intro 3165
s 2838
+ 3167 1
= 3168 5
imp 3169 89
all 3170
imp 3171 89
= 1693 3167
imp 3173 89
all 3174
imp 3175 89
s 2840
= 1728 3177
imp 3178 89
all 3179
imp 3180 89
+ 3177 1
= 3182 5
imp 3183 89
all 3184
imp 3185 89
= 1728 5
imp 3187 89
all 3188
imp 3189 89
imp 3186 3190
imp 3181 3191
= 2691 17
imp 3193 89
all 3194
imp 3195 89
= 2691 5
imp 3197 89
all 3198
imp 3199 89
imp 123 3200
imp 3196 3201
all 3202
+ 17 17
s 3204
spec 140 2728 1802
spec 3203 3205 3206
spec 3192 1 3207
= 2728 3205
= 1692 1
imp 3210 3190
spec 125 2728 1802
spec 3211 3205 3212
+ 51 3204
= 1 3167
= 3167 1
+ 3204 51
+ 2838 51
= 3218 1
+ 51 17
+ 17 3220
+ 127 279
+ 51 128
= 3222 3223
+ 142 8
+ 5 143
= 3225 3226
all 3227
spec 34 17 1802
spec 3228 51 3229
spec 3224 17 3230
+ 17 51
+ 17 3232
+ 127 51
+ 127 3234
= 3235 128
+ 1 127
= 128 3237
spec 15 17 1802
spec 3238 51 3239
refl 3233
law 3241
subst 3236 3232 3220 3240 3242
+ 2838 1
+ 127 128
= 3244 3245
+ 142 5
+ 3247 1
= 3248 3225
all 3249
spec 23 17 1802
spec 3250 17 3251
spec 3246 51 3252
subst 3219 3233 3221 3243 3253
subst 3219 3221 3214 3231 3254
= 1 3218
+ 3204 0
s 3257
+ 2838 0
s 3259
= 3260 208
add0 3204
law 3262
refl 3258
law 3264
subst 3261 3257 3204 3263 3265
addS 3204 0
law 3267
subst 3219 3258 3205 3266 3268
refl 3217
law 3270
subst 3256 3217 3205 3269 3271
subst 3216 3217 3214 3255 3272
refl 3205
law 3274
subst 3215 3205 3214 3273 3275
= 1692 208
= 1691 1
* 2782 17
= 2874 1
* 51 17
+ 3281 3281
= 2878 1
+ 17 3281
= 2881 128
spec 56 17 1802
refl 3284
law 3287
subst 3285 3281 17 3286 3288
+ 1 2877
= 2878 3290
refl 3282
law 3292
subst 3291 3281 17 3286 3293
subst 3283 3284 3204 3289 3294
spec 2807 17 2814
subst 3280 3282 3204 3295 3296
= 1691 2348
refl 2727
law 3299
subst 3298 1690 2782 2834 3300
subst 3278 3279 3204 3297 3301
refl 2728
law 3303
subst 3277 2727 3204 3302 3304
subst 3210 3205 3217 3272 3305
subst 3210 3217 3214 3255 3306
subst 3210 3214 3205 3276 3307
mp 3209 3213 3308
mp 3176 3208 3309
+ 17 127
+ 3311 1
= 3312 5
imp 3313 89
all 3314
imp 3315 89
= 3168 3311
imp 3317 89
all 3318
imp 3319 89
+ 127 142
= 3182 3321
imp 3322 89
all 3323
imp 3324 89
+ 3321 1
= 3326 5
imp 3327 89
all 3328
imp 3329 89
imp 3330 3186
imp 3325 3331
+ 448 448
s 3333
+ 3334 1
= 3335 17
imp 3336 89
all 3337
imp 3338 89
= 3335 5
imp 3340 89
all 3341
imp 3342 89
imp 123 3343
imp 3339 3344
all 3345
spec 140 3205 1802
spec 3346 1688 3347
spec 3332 1 3348
= 3182 150
imp 3350 89
all 3351
imp 3352 89
imp 1388 3353
imp 1617 3354
+ 448 17
s 3356
+ 3357 1
= 3358 3247
imp 3359 89
all 3360
imp 3361 89
imp 123 3362
imp 1635 3363
all 3364
s 740
+ 3366 1
= 3367 127
imp 3368 89
all 3369
imp 3370 89
+ 740 17
s 3372
+ 3373 1
= 3374 150
imp 3375 89
all 3376
imp 3377 89
imp 123 3378
imp 3371 3379
all 3380
all 3381
spec 1672 17 1802
spec 3382 5 3383
spec 3365 17 3384
spec 3355 17 3385
mp 1683 3386 1802
mp 2423 3387 2470
mp 3320 3349 3388
= 1688 1
= 3311 1
imp 3391 3330
spec 125 1688 1802
spec 3392 1 3393
= 1 5
refl 1
law 3396
subst 3395 1 1688 1802 3397
mp 3390 3394 3398
mp 3316 3389 3399
mp 3172 3310 3400
intro 3401
mp 1698 1802 3402
s 3247
+ 3404 1
= 3405 150
imp 3406 89
all 3407
imp 3408 89
imp 3409 1617
s 1263
+ 3411 1
= 3412 18
imp 3413 89
all 3414
imp 3415 89
= 1524 17
imp 3417 89
all 3418
imp 3419 89
imp 3416 3420
all 3421
spec 1686 17 1802
spec 3422 5 3423
spec 3410 17 3424
= 1693 3311
imp 3426 89
all 3427
imp 3428 89
= 3168 1692
imp 3430 89
all 3431
imp 3432 89
= 3182 1727
imp 3434 89
all 3435
imp 3436 89
imp 3190 3186
imp 3437 3438
spec 3346 2728 3347
spec 3439 1688 3440
= 3205 2728
imp 3216 3186
spec 125 3205 1802
spec 3443 2728 3444
= 1 1692
subst 3446 2728 3214 3307 3304
subst 3216 3214 2728 3447 3273
mp 3442 3445 3448
mp 3433 3441 3449
= 8 3311
imp 3451 89
all 3452
imp 3453 89
= 1728 17
imp 3455 89
all 3456
imp 3457 89
imp 123 3190
imp 3458 3459
spec 3203 1 3206
spec 3460 1688 3461
mp 1697 3462 1802
spec 125 1 1802
spec 124 1688 3464
mp 1689 3465 1802
mp 3454 3463 3466
mp 3429 3450 3467
mp 3320 3425 3468
intro 3469
mp 1699 3403 3470
intro 3471
intro 3472
gen 3473
gen 3474
gen 3475
mp 1706 3166 3476
intro 3477
+ 291 5
+ 3479 1
= 3480 18
imp 3481 89
all 3482
imp 3483 89
+ 582 5
+ 3485 1
= 3486 150
imp 3487 89
all 3488
imp 3489 89
imp 3490 1617
+ 584 5
+ 3492 1
= 3493 18
imp 3494 89
all 3495
imp 3496 89
imp 3497 3420
all 3498
spec 181 183 1802
spec 3499 5 3500
spec 3491 1 3501
= 3480 1674
imp 3503 89
all 3504
imp 3505 89
+ 582 17
+ 3507 1
= 3508 1662
imp 3509 89
all 3510
imp 3511 89
= 1663 5
imp 3513 89
all 3514
imp 3515 89
= 3508 5
imp 3517 89
all 3518
imp 3519 89
imp 3516 3520
imp 3512 3521
+ 584 127
+ 3523 1
= 3524 17
imp 3525 89
all 3526
imp 3527 89
= 3524 5
imp 3529 89
all 3530
imp 3531 89
imp 123 3532
imp 3528 3533
all 3534
s 25
spec 140 184 1802
spec 3535 3536 3537
spec 3522 8 3538
= 184 3536
= 3479 1
imp 3541 3520
spec 125 184 1802
spec 3542 3536 3543
s 128
= 604 3545
spec 11 17 1802
spec 3546 1 3547
mp 3540 3544 3548
mp 3506 3539 3549
mp 1679 3550 1802
mp 3484 3502 3551
intro 3552
gen 3553
gen 3554
gen 3555
mp 1687 3478 3556
intro 3557
= 3508 150
imp 3559 89
all 3560
imp 3561 89
= 1663 3507
imp 3563 89
all 3564
imp 3565 89
+ 448 127
s 3567
+ 3568 1
= 3569 3523
imp 3570 89
all 3571
imp 3572 89
= 3569 5
imp 3574 89
all 3575
imp 3576 89
imp 3532 3577
imp 3573 3578
+ 740 142
s 3580
+ 3581 1
= 3582 17
imp 3583 89
all 3584
imp 3585 89
= 3582 5
imp 3587 89
all 3588
imp 3589 89
imp 123 3590
imp 3586 3591
all 3592
spec 140 1674 1802
spec 3593 3479 3594
spec 3579 25 3595
= 1674 3479
= 1662 1
imp 3598 3577
spec 125 1674 1802
spec 3599 3479 3600
= 1 3507
s 143
= 583 3603
spec 11 127 1802
spec 3604 5 3605
refl 3479
law 3607
subst 3602 3479 1674 3606 3608
mp 3597 3601 3609
mp 3566 3596 3610
= 3524 3247
imp 3612 89
all 3613
imp 3614 89
imp 136 3615
imp 1635 3616
= 3367 448
imp 3618 89
all 3619
imp 3620 89
+ 3366 17
+ 3622 1
= 3623 1263
imp 3624 89
all 3625
imp 3626 89
imp 123 3627
imp 3621 3628
all 3629
s 985
+ 3631 1
= 3632 127
imp 3633 89
all 3634
imp 3635 89
+ 3631 17
+ 3637 1
= 3638 150
imp 3639 89
all 3640
imp 3641 89
imp 123 3642
imp 3636 3643
all 3644
all 3645
spec 159 291 1802
spec 3646 17 3647
spec 3630 5 3648
spec 3617 1 3649
mp 1617 3650 1802
mp 123 3651 1802
mp 3562 3611 3652
intro 3653
intro 3654
gen 3655
gen 3656
gen 3657
gen 3658
mp 1673 3558 3659
intro 3660
spec 92 1 1802
gen 3662
mp 93 3661 3663
intro 3664
mp 1467 1802 1802
mp 1475 1802 1802
mp 1478 1802 1802
mp 1613 1802 1802
mp 1649 3669 1802
intro 3670
mp 1652 3668 3671
intro 3672
mp 1655 3667 3673
intro 3674
mp 1658 3666 3675
intro 3676
mp 1661 3665 3677
intro 3678
subst 354 5 161 1802 2318
= 3099 609
imp 3681 89
all 3682
imp 3683 89
s 2986
+ 3685 1
= 3686 857
imp 3687 89
all 3688
imp 3689 89
= 3686 5
imp 3691 89
all 3692
imp 3693 89
imp 2400 3694
imp 3690 3695
s 2133
+ 3697 1
= 3698 17
imp 3699 89
all 3700
imp 3701 89
= 3698 5
imp 3703 89
all 3704
imp 3705 89
imp 123 3706
imp 3702 3707
all 3708
spec 140 1618 1802
spec 3709 551 3710
spec 3696 1 3711
= 3686 449
imp 3713 89
all 3714
imp 3715 89
imp 1388 3716
imp 668 3717
imp 3621 3718
= 3632 740
imp 3720 89
all 3721
imp 3722 89
* 985 17
s 3724
+ 3725 1
= 3726 2357
imp 3727 89
all 3728
imp 3729 89
imp 123 3730
imp 359 3731
imp 3723 3732
all 3733
s 972
+ 3735 1
= 3736 127
imp 3737 89
all 3738
imp 3739 89
* 972 17
s 3741
+ 3742 1
= 3743 163
imp 3744 89
all 3745
imp 3746 89
imp 123 3747
imp 359 3748
imp 3740 3749
all 3750
all 3751
spec 1629 142 1802
spec 3752 127 3753
spec 3734 17 3754
spec 3719 17 3755
mp 1635 3756 1802
mp 334 3757 1802
mp 2423 3758 2470
mp 3684 3712 3759
mp 1640 3760 1802
subst 363 161 5 3680 3761
intro 3762
intro 3763
intro 3764
intro 3765
gen 3766
gen 3767
gen 3768
gen 3769
gen 3770
mp 1649 3679 3771
intro 3772
* 582 17
+ 3774 1
= 3775 163
imp 3776 89
all 3777
imp 3778 89
= 1619 3774
imp 3780 89
all 3781
imp 3782 89
* 584 127
= 3099 3784
imp 3785 89
all 3786
imp 3787 89
+ 3784 1
= 3789 5
imp 3790 89
all 3791
imp 3792 89
imp 3793 3107
imp 3788 3794
= 3686 17
imp 3796 89
all 3797
imp 3798 89
imp 123 3694
imp 3799 3800
all 3801
* 291 5
spec 140 1707 1802
spec 3802 3803 3804
spec 3795 70 3805
+ 161 51
+ 3807 1
= 3808 3774
imp 3809 89
all 3810
imp 3811 89
= 1619 3807
imp 3813 89
all 3814
imp 3815 89
+ 1028 51
= 3099 3817
imp 3818 89
all 3819
imp 3820 89
+ 3817 1
= 3822 5
imp 3823 89
all 3824
imp 3825 89
imp 3826 3107
imp 3821 3827
+ 163 51
spec 3802 3829 3804
spec 3828 3803 3830
= 1707 3829
= 1618 1
imp 3833 3107
spec 125 1707 1802
spec 3834 3829 3835
+ 51 937
= 1 3807
= 3807 1
+ 937 51
+ 759 1
+ 1 759
= 3841 3842
spec 15 937 1802
spec 3843 51 3844
+ 1 51
= 3807 3846
spec 2849 5 2850
refl 3829
law 3849
subst 3847 163 937 3848 3850
subst 3839 3840 3837 3845 3851
subst 3838 3829 3837 3852 3850
s 937
+ 759 51
= 1 3855
= 3855 1
+ 937 0
s 3858
+ 759 0
s 3860
= 3861 208
add0 937
law 3863
refl 3859
law 3865
subst 3862 3858 937 3864 3866
addS 937 0
law 3868
subst 3857 3859 3854 3867 3869
refl 3840
law 3871
subst 3856 3840 3854 3870 3872
= 1618 208
refl 1707
law 3875
subst 3874 163 937 3848 3876
subst 3833 3854 3840 3873 3877
subst 3833 3840 3837 3845 3878
subst 3833 3837 3829 3853 3879
mp 3832 3836 3880
mp 3816 3831 3881
+ 161 17
+ 3883 1
= 3884 3774
imp 3885 89
all 3886
imp 3887 89
= 3808 3883
imp 3889 89
all 3890
imp 3891 89
+ 1028 127
= 3822 3893
imp 3894 89
all 3895
imp 3896 89
+ 3893 1
= 3898 5
imp 3899 89
all 3900
imp 3901 89
imp 3902 3826
imp 3897 3903
+ 2986 51
+ 3905 1
= 3906 17
imp 3907 89
all 3908
imp 3909 89
= 3906 5
imp 3911 89
all 3912
imp 3913 89
imp 123 3914
imp 3910 3915
all 3916
+ 163 5
spec 140 3829 1802
spec 3917 3918 3919
spec 3904 3803 3920
= 162 161
imp 3922 89
all 3923
imp 3924 89
= 2981 1028
imp 3926 89
all 3927
imp 3928 89
+ 1028 5
= 3822 3930
imp 3931 89
all 3932
imp 3933 89
imp 283 3934
imp 3929 3935
= 2991 2986
imp 3937 89
all 3938
imp 3939 89
+ 2986 17
+ 3941 1
+ 2986 5
= 3942 3943
imp 3944 89
all 3945
imp 3946 89
imp 123 3947
imp 3940 3948
all 3949
+ 2133 1
= 3951 127
imp 3952 89
all 3953
imp 3954 89
+ 2133 17
+ 3956 1
= 3957 150
imp 3958 89
all 3959
imp 3960 89
imp 123 3961
imp 3955 3962
all 3963
all 3964
spec 159 163 1802
spec 3965 163 3966
spec 3950 51 3967
spec 3936 5 3968
spec 107 163 1802
mp 3925 3969 3970
mp 359 3971 1802
mp 3892 3921 3972
= 3918 3803
= 3883 1
imp 3975 3902
spec 125 3918 1802
spec 3976 3803 3977
+ 5 937
= 1 3774
= 3774 1
+ 51 127
* 3982 5
+ 51 142
* 3984 17
= 3985 1
* 51 5
+ 3987 163
+ 3281 161
= 3989 1
+ 5 163
+ 17 161
= 3992 25
refl 3991
law 3994
subst 3993 163 937 3848 3995
+ 1 161
= 3989 3997
spec 56 5 1802
refl 3988
law 4000
subst 3998 3987 5 3999 4001
subst 3990 3991 3979 3996 4002
* 3984 1
+ 55 484
= 4004 4005
spec 2812 127 2813
spec 4006 5 4007
subst 3986 3988 3979 4003 4008
= 3774 2306
= 582 1
+ 1 142
= 143 4012
spec 15 127 1802
spec 4013 51 4014
+ 142 51
= 1 4016
= 4016 1
+ 127 0
s 4019
+ 142 0
s 4021
= 4022 208
add0 127
law 4024
refl 4020
law 4026
subst 4023 4019 127 4025 4027
addS 127 0
law 4029
subst 4018 4020 291 4028 4030
refl 3234
law 4032
subst 4017 3234 291 4031 4033
subst 4011 3234 3982 4015 4034
refl 3803
law 4036
subst 4010 291 3982 4035 4037
subst 3981 3983 3979 4009 4038
subst 3980 3803 3979 4039 4037
+ 937 5
spec 3843 5 3844
= 3883 42
refl 3918
law 4044
subst 4043 163 937 3848 4045
subst 3975 4041 3979 4042 4046
subst 3975 3979 3803 4040 4047
mp 3974 3978 4048
mp 3888 3973 4049
mp 3812 3882 4050
mp 3783 3806 4051
= 3789 482
imp 4053 89
all 4054
imp 4055 89
imp 136 4056
imp 1635 4057
* 3366 17
+ 4059 1
= 4060 449
imp 4061 89
all 4062
imp 4063 89
imp 123 4064
imp 3621 4065
all 4066
* 3631 17
+ 4068 1
= 4069 163
imp 4070 89
all 4071
imp 4072 89
imp 123 4073
imp 3636 4074
all 4075
all 4076
spec 172 291 1802
spec 4077 17 4078
spec 4067 5 4079
spec 4058 1 4080
mp 1617 4081 1802
mp 123 4082 1802
mp 3779 4052 4083
intro 4084
intro 4085
intro 4086
gen 4087
gen 4088
gen 4089
gen 4090
mp 1630 3773 4091
intro 4092
* 291 959
s 4094
= 184 4095
imp 4096 89
all 4097
imp 4098 89
* 1 4095
+ 4100 17
= 967 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 4099 4106
imp 4107 89
* 291 985
s 4109
= 7 4110
imp 4111 89
all 4112
imp 4113 89
* 1 4110
+ 4115 5
= 972 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 4114 4121
imp 4122 89
imp 4123 123
imp 4108 4124
all 4125
all 4126
imp 1172 4127
all 4128
* 582 985
s 4130
= 604 4131
imp 4132 89
all 4133
imp 4134 89
* 1 4131
+ 4136 127
= 972 4137
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
imp 4135 4142
imp 4143 89
* 582 448
s 4145
= 7 4146
imp 4147 89
all 4148
imp 4149 89
* 1 4146
+ 4151 5
= 740 4152
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
imp 4150 4157
imp 4158 89
imp 4159 136
imp 4144 4160
* 584 972
s 4162
= 184 4163
imp 4164 89
all 4165
imp 4166 89
* 1 4163
+ 4168 17
= 959 4169
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 4167 4174
imp 4175 89
* 584 740
s 4177
= 7 4178
imp 4179 89
all 4180
imp 4181 89
* 1 4178
+ 4183 5
= 985 4184
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 4182 4189
imp 4190 89
imp 4191 123
imp 4176 4192
all 4193
spec 4128 17 1802
mp 2423 4195 2470
spec 4194 5 4196
spec 4161 1 4197
mp 1523 4198 1802
mp 1377 4199 1802
intro 4200
s 291
* 4202 959
s 4203
= 184 4204
imp 4205 89
all 4206
imp 4207 89
* 1 4204
+ 4209 17
= 967 4210
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
imp 4208 4215
imp 4216 89
* 4202 985
s 4218
= 7 4219
imp 4220 89
all 4221
imp 4222 89
* 1 4219
+ 4224 5
= 972 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4223 4230
imp 4231 89
imp 4232 123
imp 4217 4233
all 4234
all 4235
imp 550 4236
imp 4128 4237
all 4238
= 2 127
imp 4240 89
all 4241
imp 4242 89
* 51 972
s 4244
= 184 4245
imp 4246 89
all 4247
imp 4248 89
* 1 4245
+ 4250 17
= 959 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4249 4256
imp 4257 89
= 7 1480
imp 4259 89
all 4260
imp 4261 89
+ 1485 5
= 985 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4262 4268
imp 4269 89
imp 4270 123
imp 4258 4271
all 4272
all 4273
imp 4243 4274
ind 4128
= 25 0
imp 4277 89
all 4278
imp 4279 89
= 128 0
imp 4281 89
all 4282
imp 4283 89
imp 112 136
imp 4284 4285
= 143 17
imp 4287 89
all 4288
imp 4289 89
imp 123 1388
imp 4290 4291
all 4292
spec 140 5 1802
spec 4293 0 4294
spec 4286 1 4295
spec 2933 0 2934
= 279 4245
imp 4298 89
all 4299
imp 4300 89
+ 4250 0
= 959 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4301 4307
imp 4308 89
* 51 959
s 4310
= 604 4311
imp 4312 89
all 4313
imp 4314 89
* 1 4311
+ 4316 127
= 967 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4315 4322
imp 4323 89
= 7 4311
imp 4325 89
all 4326
imp 4327 89
+ 4316 5
= 967 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 4328 4334
imp 4335 89
imp 4336 625
imp 4324 4337
* 51 967
s 4339
= 184 4340
imp 4341 89
all 4342
imp 4343 89
* 1 4340
+ 4345 17
= 954 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
imp 4344 4351
imp 4352 89
= 7 4340
imp 4354 89
all 4355
imp 4356 89
+ 4345 5
= 954 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 4357 4363
imp 4364 89
imp 4365 119
imp 4353 4366
all 4367
* 291 954
s 4369
= 184 4370
imp 4371 89
all 4372
imp 4373 89
* 1 4370
+ 4375 17
= 1535 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
imp 4374 4381
imp 4382 89
= 7 4370
imp 4384 89
all 4385
imp 4386 89
+ 4375 5
= 1535 4388
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
imp 4387 4393
imp 4394 89
imp 4395 119
imp 4383 4396
all 4397
all 4398
= 1921 1250
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 1248 4404
imp 4405 89
= 1921 1370
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 1369 4411
imp 4412 89
imp 4413 119
imp 4406 4414
all 4415
all 4416
all 4417
spec 1383 972 1802
spec 4418 985 4419
spec 4399 0 4420
spec 4368 5 4421
spec 4338 0 4422
mp 4258 4423 1802
mp 4309 4424 1802
mp 353 4297 4425
mp 4280 4296 4426
= 2 0
imp 4428 89
all 4429
imp 4430 89
imp 112 112
imp 4431 4432
= 2 17
imp 4434 89
all 4435
imp 4436 89
imp 123 112
imp 4437 4438
all 4439
spec 140 0 1802
spec 4440 0 4441
spec 4433 1 4442
spec 107 0 1802
mp 4431 4443 4444
= 0 1
imp 4446 112
spec 125 0 1802
spec 4447 1 4448
* 51 985
s 4450
= 184 4451
imp 4452 89
all 4453
imp 4454 89
* 1 4451
+ 4456 17
= 972 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4455 4462
imp 4463 89
= 7 4451
imp 4465 89
all 4466
imp 4467 89
+ 4456 5
= 972 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 4468 4474
imp 4475 89
imp 4476 119
imp 4464 4477
= 7 4245
imp 4479 89
all 4480
imp 4481 89
+ 4250 5
= 959 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4482 4488
imp 4489 89
imp 4490 119
imp 4258 4491
all 4492
= 7 4095
imp 4494 89
all 4495
imp 4496 89
+ 4100 5
= 967 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4497 4503
imp 4504 89
imp 4505 119
imp 4108 4506
all 4507
all 4508
= 954 1250
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 1248 4514
imp 4515 89
= 954 1370
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 1369 4521
imp 4522 89
imp 4523 119
imp 4516 4524
all 4525
all 4526
all 4527
spec 1383 740 1802
spec 4528 448 4529
spec 4509 0 4530
spec 4493 1 4531
spec 4478 0 4532
mp 4270 4533 1802
mp 1493 4534 1802
subst 3395 1 0 4535 3397
mp 4446 4449 4536
mp 112 4445 4537
mp 112 4427 4538
intro 4539
intro 4540
gen 4541
gen 4542
intro 4543
mp 4275 4276 4544
* 582 967
s 4546
= 7 4547
imp 4548 89
all 4549
imp 4550 89
* 1 4547
+ 4552 5
= 954 4553
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
imp 4551 4558
imp 4559 89
imp 4560 89
all 4561
* 183 954
s 4563
= 7 4564
imp 4565 89
all 4566
imp 4567 89
* 1 4564
+ 4569 5
= 1535 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4568 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
= 1921 1134
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 1123 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
all 4590
spec 1151 959 1802
spec 4591 972 4592
spec 4580 17 4593
= 7 1546
imp 4595 89
all 4596
imp 4597 89
+ 1551 5
= 967 4599
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
imp 4598 4604
imp 4605 89
imp 4606 89
all 4607
* 183 967
s 4609
= 7 4610
imp 4611 89
all 4612
imp 4613 89
* 1 4610
+ 4615 5
= 954 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4614 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
= 1535 1134
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 1123 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
all 4636
spec 1151 972 1802
spec 4637 985 4638
spec 4626 127 4639
= 604 1577
imp 4641 89
all 4642
imp 4643 89
+ 1582 127
= 967 4645
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 4644 4650
imp 4651 89
= 583 1562
imp 4653 89
all 4654
imp 4655 89
+ 1567 142
= 1535 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4656 4662
imp 4663 89
= 184 1530
imp 4665 89
all 4666
imp 4667 89
+ 1536 17
= 1535 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4668 4674
imp 4675 89
= 3367 959
imp 4677 89
all 4678
imp 4679 89
* 3366 1535
s 4681
= 604 4682
imp 4683 89
all 4684
imp 4685 89
* 1 4682
+ 4687 127
= 1921 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4686 4693
imp 4694 89
* 3366 967
s 4696
= 184 4697
imp 4698 89
all 4699
imp 4700 89
* 1 4697
+ 4702 17
= 954 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 4701 4708
imp 4709 89
s 3366
* 4711 1535
s 4712
= 1524 4713
imp 4714 89
all 4715
imp 4716 89
* 1 4713
+ 4718 448
= 1921 4719
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
imp 4717 4724
imp 4725 89
* 4711 967
s 4727
= 7 4728
imp 4729 89
all 4730
imp 4731 89
* 1 4728
+ 4733 5
= 954 4734
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
imp 4732 4739
imp 4740 89
= 3136 5
imp 4742 89
all 4743
imp 4744 89
imp 132 4745
imp 4741 4746
imp 4726 4747
imp 4710 4748
imp 4695 4749
imp 4680 4750
= 3632 967
imp 4752 89
all 4753
imp 4754 89
* 3631 1921
s 4756
= 583 4757
imp 4758 89
all 4759
imp 4760 89
v n14
* 1 4757
+ 4763 142
= 4762 4764
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
imp 4761 4769
imp 4770 89
* 3631 954
s 4772
= 604 4773
imp 4774 89
all 4775
imp 4776 89
* 1 4773
+ 4778 127
= 1535 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4777 4784
imp 4785 89
s 3631
* 4787 1921
s 4788
= 184 4789
imp 4790 89
all 4791
imp 4792 89
* 1 4789
+ 4794 17
= 4762 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4793 4800
imp 4801 89
* 4787 954
s 4803
= 7 4804
imp 4805 89
all 4806
imp 4807 89
* 1 4804
+ 4809 5
= 1535 4810
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 4808 4815
imp 4816 89
imp 4817 1591
imp 4802 4818
imp 4786 4819
imp 4771 4820
imp 4755 4821
all 4822
= 3736 954
imp 4824 89
all 4825
imp 4826 89
* 3735 4762
s 4828
= 1524 4829
imp 4830 89
all 4831
imp 4832 89
v n15
* 1 4829
+ 4835 448
= 4834 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4833 4841
imp 4842 89
* 3735 1535
s 4844
= 604 4845
imp 4846 89
all 4847
imp 4848 89
* 1 4845
+ 4850 127
= 1921 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
imp 4849 4856
imp 4857 89
s 3735
* 4859 4762
s 4860
= 184 4861
imp 4862 89
all 4863
imp 4864 89
* 1 4861
+ 4866 17
= 4834 4867
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 4865 4872
imp 4873 89
* 4859 1535
s 4875
= 7 4876
imp 4877 89
all 4878
imp 4879 89
* 1 4876
+ 4881 5
= 1921 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4880 4887
imp 4888 89
imp 3140 123
imp 4889 4890
imp 4874 4891
imp 4858 4892
imp 4843 4893
imp 4827 4894
all 4895
all 4896
s 959
+ 4898 1
= 4899 1535
imp 4900 89
all 4901
imp 4902 89
* 4898 4834
s 4904
= 583 4905
imp 4906 89
all 4907
imp 4908 89
v n16
* 1 4905
+ 4911 142
= 4910 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4909 4917
imp 4918 89
* 4898 1921
s 4920
= 604 4921
imp 4922 89
all 4923
imp 4924 89
* 1 4921
+ 4926 127
= 4762 4927
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
imp 4925 4932
imp 4933 89
s 4898
* 4935 4834
s 4936
= 184 4937
imp 4938 89
all 4939
imp 4940 89
* 1 4937
+ 4942 17
= 4910 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4941 4948
imp 4949 89
* 4935 1921
s 4951
= 7 4952
imp 4953 89
all 4954
imp 4955 89
* 1 4952
+ 4957 5
= 4762 4958
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
imp 4956 4963
imp 4964 89
imp 4965 1591
imp 4950 4966
imp 4934 4967
imp 4919 4968
imp 4903 4969
all 4970
all 4971
all 4972
= 1524 1921
imp 4974 89
all 4975
imp 4976 89
* 584 4910
s 4978
= 583 4979
imp 4980 89
all 4981
imp 4982 89
v n17
* 1 4979
+ 4985 142
= 4984 4986
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
imp 4983 4991
imp 4992 89
* 584 4762
s 4994
= 604 4995
imp 4996 89
all 4997
imp 4998 89
* 1 4995
+ 5000 127
= 4834 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 4999 5006
imp 5007 89
* 1560 4910
s 5009
= 184 5010
imp 5011 89
all 5012
imp 5013 89
* 1 5010
+ 5015 17
= 4984 5016
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
imp 5014 5021
imp 5022 89
* 1560 4762
s 5024
= 7 5025
imp 5026 89
all 5027
imp 5028 89
* 1 5025
+ 5030 5
= 4834 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5029 5036
imp 5037 89
imp 5038 1591
imp 5023 5039
imp 5008 5040
imp 4993 5041
imp 4977 5042
all 5043
all 5044
all 5045
all 5046
spec 5047 142 1802
spec 4973 5 5048
spec 4897 1 5049
spec 4823 127 5050
spec 4751 17 5051
mp 1528 5052 1802
mp 4676 5053 1802
mp 4606 5054 1802
mp 4664 5055 1802
mp 4652 5056 1802
= 7 4697
imp 5058 89
all 5059
imp 5060 89
+ 4702 5
= 954 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5061 5067
imp 5068 89
imp 5069 136
imp 4695 5070
= 184 4757
imp 5072 89
all 5073
imp 5074 89
+ 4763 17
= 4762 5076
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
imp 5075 5081
imp 5082 89
= 7 4773
imp 5084 89
all 5085
imp 5086 89
+ 4778 5
= 1535 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 5087 5093
imp 5094 89
imp 5095 123
imp 5083 5096
all 5097
= 3136 972
imp 5099 89
all 5100
imp 5101 89
= 3136 584
imp 5103 89
all 5104
imp 5105 89
+ 740 1
= 5107 3366
imp 5108 89
all 5109
imp 5110 89
= 3367 5
imp 5112 89
all 5113
imp 5114 89
= 5107 5
imp 5116 89
all 5117
imp 5118 89
imp 5115 5119
imp 5111 5120
+ 985 1
= 5122 17
imp 5123 89
all 5124
imp 5125 89
= 5122 5
imp 5127 89
all 5128
imp 5129 89
imp 123 5130
imp 5126 5131
all 5132
spec 140 142 1802
spec 5133 582 5134
spec 5121 985 5135
spec 117 142 1802
mp 5106 5136 5137
mp 1528 5138 1802
mp 5102 1802 5139
spec 5098 5 5140
spec 5071 1 5141
mp 4676 5142 1802
mp 4606 5143 1802
mp 123 5057 5144
mp 147 1802 5145
intro 5146
gen 5147
mp 4608 4640 5148
intro 5149
dne 5150
mp 132 1802 5151
intro 5152
gen 5153
mp 4562 4594 5154
intro 5155
dne 5156
intro 5157
intro 5158
gen 5159
gen 5160
intro 5161
intro 5162
gen 5163
mp 4239 4545 5164
mp 4129 4201 5165
intro 5166
intro 5167
intro 5168
intro 5169
intro 5170
gen 5171
gen 5172
gen 5173
gen 5174
gen 5175
gen 5176
gen 5177
mp 1613 4093 5178
intro 5179
intro 1802
gen 5181
gen 5182
mp 1478 5180 5183
intro 5184
imp 4446 89
imp 5186 283
imp 112 5187
spec 225 0 1802
spec 5188 1 5189
spec 112 1 1802
mp 112 5190 5191
= 48 17
imp 5193 89
all 5194
imp 5195 89
spec 895 5 1802
subst 249 1 0 1802 1802
mp 5196 5197 5198
mp 353 1802 5199
intro 5200
refl 0
law 5202
subst 206 0 1 1802 5203
mp 206 5201 5204
intro 5205
mp 5186 5192 5206
mp 283 1802 5207
spec 889 1 1802
spec 888 5 5209
mp 253 5210 1802
mp 1468 5211 1802
mp 219 5208 5212
intro 5213
intro 5214
intro 5215
gen 5216
gen 5217
mp 1475 5185 5218
intro 5219
imp 1172 253
imp 283 5221
all 5222
+ 3356 1
= 5224 5
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 5223 5229
imp 5230 89
imp 5231 89
imp 283 5232
imp 5233 89
imp 5234 89
all 5235
+ 740 127
+ 5237 1
= 5238 5
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 1106 5243
imp 5244 89
imp 5245 89
imp 283 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
spec 1116 128 1802
spec 5251 5 5252
* 584 5
s 5254
= 583 5255
imp 5256 89
all 5257
imp 5258 89
* 1 5255
+ 5260 142
= 17 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 5259 5266
imp 5267 89
= 184 985
imp 5269 89
all 5270
imp 5271 89
* 183 972
s 5273
= 7 5274
imp 5275 89
all 5276
imp 5277 89
* 1 5274
+ 5279 5
= 959 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5278 5285
imp 5286 89
imp 5287 1141
imp 5272 5288
all 5289
all 5290
imp 5291 89
imp 5268 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 1450 1403
imp 1435 5301
all 5302
all 5303
imp 5304 89
all 5305
= 8 448
imp 5307 89
all 5308
imp 5309 89
imp 5310 253
imp 283 5311
all 5312
imp 5287 1403
imp 5272 5314
all 5315
all 5316
imp 5317 89
all 5318
imp 5319 89
imp 5119 5320
imp 5313 5321
imp 283 5322
* 183 959
s 5324
= 7 5325
imp 5326 89
all 5327
imp 5328 89
* 1 5325
+ 5330 5
= 967 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 5329 5336
imp 5337 89
imp 5338 1403
imp 1291 5339
all 5340
all 5341
imp 5342 89
all 5343
imp 5344 89
imp 5130 5345
imp 1106 5346
imp 283 5347
all 5348
+ 972 1
= 5350 5
imp 5351 89
all 5352
imp 5353 89
= 954 1299
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 1297 5359
imp 5360 89
imp 5361 1403
imp 1291 5362
all 5363
all 5364
imp 5365 89
all 5366
imp 5367 89
imp 5354 5368
imp 1106 5369
imp 283 5370
all 5371
all 5372
spec 1416 142 1802
spec 5373 127 5374
spec 5349 17 5375
spec 5323 1 5376
mp 283 5377 1802
mp 5223 5378 1802
= 3136 3356
imp 5380 89
all 5381
imp 5382 89
= 5107 5237
imp 5384 89
all 5385
imp 5386 89
imp 5242 5119
imp 5387 5388
spec 5133 3247 5134
spec 5389 1 5390
= 3247 3247
spec 5381 5 1802
refl 3247
law 5394
mp 5392 5393 5395
intro 5396
mp 5383 5391 5397
mp 5228 5398 1802
mp 4745 5379 5399
* 3366 5
s 5401
= 1524 5402
imp 5403 89
all 5404
imp 5405 89
* 1 5402
+ 5407 448
= 17 5408
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 5406 5413
imp 5414 89
= 184 972
imp 5416 89
all 5417
imp 5418 89
imp 5338 1141
imp 5419 5420
all 5421
all 5422
imp 5423 89
imp 5415 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
s 3784
= 583 5433
imp 5434 89
all 5435
imp 5436 89
* 1 5433
+ 5438 142
= 5 5439
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 5437 5444
imp 5445 89
= 7 1177
imp 5447 89
all 5448
imp 5449 89
* 1 1177
+ 5451 5
= 142 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 5450 5457
imp 5458 89
= 127 5452
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 5450 5464
imp 5465 89
imp 5459 5466
imp 5272 5467
all 5468
all 5469
imp 5470 89
imp 5446 5471
imp 5472 89
imp 5473 89
all 5474
imp 5310 249
imp 283 5476
all 5477
= 8 740
imp 5479 89
all 5480
imp 5481 89
imp 5482 387
imp 283 5483
all 5484
* 3366 142
s 5486
= 184 5487
imp 5488 89
all 5489
imp 5490 89
* 1 5487
+ 5492 17
= 5 5493
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
imp 5491 5498
imp 5499 89
= 448 1299
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 1297 5505
imp 5506 89
imp 5507 1313
imp 5419 5508
all 5509
all 5510
imp 5511 89
imp 5500 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 1103 5517
imp 5485 5518
imp 334 5519
imp 1103 522
imp 283 5521
all 5522
= 184 1180
imp 5524 89
all 5525
imp 5526 89
* 1 1180
+ 5528 17
= 5 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5527 5534
imp 5535 89
= 740 1443
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
imp 1441 5541
imp 5542 89
= 127 1443
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 1441 5548
imp 5549 89
imp 5543 5550
imp 1291 5551
all 5552
all 5553
imp 5554 89
imp 5536 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 1172 5560
imp 5523 5561
imp 668 5562
all 5563
spec 1329 1 1802
spec 1328 5 5565
spec 5564 127 5566
spec 5520 17 5567
mp 359 5568 1802
mp 5478 5569 1802
= 5238 17
imp 5571 89
all 5572
imp 5573 89
= 128 5237
imp 5575 89
all 5576
imp 5577 89
+ 985 142
= 143 5579
imp 5580 89
all 5581
imp 5582 89
+ 5579 1
= 5584 5
imp 5585 89
all 5586
imp 5587 89
imp 5588 1388
imp 5583 5589
= 3136 17
imp 5591 89
all 5592
imp 5593 89
imp 123 4745
imp 5594 5595
all 5596
spec 140 17 1802
spec 5597 3356 5598
spec 5590 5 5599
+ 17 448
= 5601 3356
spec 5576 448 1802
spec 3238 448 3239
mp 5602 5603 5604
intro 5605
mp 5578 5600 5606
mp 5574 5607 1802
mp 132 5570 5608
* 3631 5
s 5610
= 3367 5611
imp 5612 89
all 5613
imp 5614 89
* 1 5611
+ 5616 740
= 17 5617
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
imp 5615 5622
imp 5623 89
= 184 959
imp 5625 89
all 5626
imp 5627 89
imp 4623 1141
imp 5628 5629
all 5630
all 5631
imp 5632 89
imp 5624 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
spec 5639 1 1802
imp 5287 5466
imp 5272 5643
all 5644
all 5645
imp 5646 89
imp 5446 5647
imp 5648 89
spec 5427 17 1802
mp 5446 1802 1802
= 604 972
imp 5652 89
all 5653
imp 5654 89
= 7 1510
imp 5656 89
all 5657
imp 5658 89
+ 1515 5
= 448 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 5659 5665
imp 5666 89
= 142 5660
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5659 5672
imp 5673 89
imp 5667 5674
imp 5655 5675
= 448 1443
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
imp 1441 5681
imp 5682 89
imp 5543 5683
imp 5628 5684
all 5685
spec 5686 5 1802
spec 5676 1 5687
mp 5272 5688 1802
imp 4505 5667
imp 5655 5690
imp 4623 5543
imp 5628 5692
all 5693
spec 5694 5 1802
spec 5691 1 5695
mp 5272 5696 1802
mp 5287 5697 1802
mp 5459 5689 5698
intro 5699
intro 5700
gen 5701
gen 5702
mp 5646 5651 5703
intro 5704
mp 5649 5650 5705
intro 5706
mp 5429 5642 5707
intro 5708
intro 5709
mp 5470 1802 1802
intro 5711
intro 5712
mp 5472 1802 5713
intro 5714
dne 5715
mp 5470 5710 5716
intro 5717
intro 5651
intro 5719
mp 5472 1802 5720
intro 5721
dne 5722
mp 5446 5718 5723
intro 5724
mp 5473 5725 1802
mp 5641 1802 5726
intro 5727
gen 5728
mp 5475 5609 5729
intro 5730
dne 5731
mp 5432 1802 5732
intro 5733
gen 5734
mp 5306 5400 5735
intro 5736
dne 5737
intro 5738
mp 5228 1802 1802
intro 5740
intro 5741
mp 5230 1802 5742
intro 5743
dne 5744
mp 5228 5739 5745
intro 5746
mp 5223 1802 1802
intro 5748
intro 5749
mp 5230 1802 5750
intro 5751
dne 5752
mp 5223 5747 5753
intro 5754
mp 5231 1802 1802
intro 5756
intro 5757
mp 5233 1802 5758
intro 5759
dne 5760
mp 5231 5755 5761
intro 5762
mp 283 1802 1802
intro 5764
intro 5765
mp 5233 1802 5766
intro 5767
dne 5768
mp 283 5763 5769
intro 5770
mp 5234 5771 1802
mp 5300 1802 5772
intro 5773
gen 5774
mp 5236 5253 5775
intro 5776
dne 5777
gen 5778
gen 5779
gen 5780
gen 5781
mp 1467 5220 5782
intro 5783
imp 1450 5466
imp 672 5785
all 5786
all 5787
imp 5788 89
all 5789
imp 5790 89
imp 1103 5791
all 5792
= 25 17
imp 5794 89
all 5795
imp 5796 89
spec 5792 5 1802
spec 107 5 1802
mp 5797 5798 5799
intro 5800
= 184 582
imp 5802 89
all 5803
imp 5804 89
imp 5805 5785
all 5806
all 5807
imp 5808 89
all 5809
imp 5810 89
imp 313 5811
imp 5792 5812
all 5813
= 184 0
imp 5815 89
all 5816
imp 5817 89
imp 5818 1404
all 5819
all 5820
imp 5821 89
all 5822
imp 5823 89
imp 4437 5824
ind 5792
= 740 5452
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
imp 5450 5831
imp 5832 89
= 0 1134
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 1123 5838
imp 5839 89
imp 5833 5840
imp 5818 5841
all 5842
all 5843
spec 5822 0 1802
= 184 17
imp 5846 89
all 5847
imp 5848 89
spec 196 5 1802
= 604 0
imp 5851 89
all 5852
imp 5853 89
= 604 5
imp 5855 89
all 5856
imp 5857 89
imp 112 5858
imp 5854 5859
= 583 17
imp 5861 89
all 5862
imp 5863 89
= 583 5
imp 5865 89
all 5866
imp 5867 89
imp 123 5868
imp 5864 5869
all 5870
spec 140 6 1802
spec 5871 0 5872
spec 5860 5 5873
mp 5818 5874 1802
spec 112 5 1802
mp 4437 5875 5876
mp 5849 5850 5877
intro 5878
dne 5879
intro 5880
intro 5881
gen 5882
gen 5883
mp 5844 5845 5884
intro 5885
intro 5886
mp 5825 5826 5887
mp 1103 1802 1802
= 184 584
imp 5890 89
all 5891
imp 5892 89
imp 5287 1313
imp 5893 5894
all 5895
all 5896
imp 5897 89
all 5898
imp 5899 89
= 985 5660
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 5659 5905
imp 5906 89
imp 5907 89
all 5908
imp 1450 89
all 5910
imp 5911 89
= 959 1134
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
imp 1123 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
all 5922
spec 1151 448 1802
spec 5923 142 5924
spec 5912 5 5925
= 184 3366
imp 5927 89
all 5928
imp 5929 89
imp 5338 5550
imp 5930 5931
all 5932
all 5933
imp 5934 89
all 5935
imp 5936 89
= 184 4146
imp 5938 89
all 5939
imp 5940 89
+ 4151 17
= 5 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 5941 5947
imp 5948 89
imp 5683 5550
imp 1435 5950
all 5951
all 5952
imp 5953 89
imp 5949 5954
imp 5955 89
imp 5956 89
all 5957
imp 5310 744
imp 283 5959
all 5960
= 184 4178
imp 5962 89
all 5963
imp 5964 89
+ 4183 17
= 5 5966
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
imp 5965 5971
imp 5972 89
= 740 5280
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5278 5978
imp 5979 89
= 127 5280
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 5278 5985
imp 5986 89
imp 5980 5987
imp 5272 5988
all 5989
all 5990
imp 5991 89
imp 5973 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5310 5997
imp 5961 5998
imp 1027 5999
imp 1103 993
imp 283 6001
all 6002
= 184 4110
imp 6004 89
all 6005
imp 6006 89
+ 4115 17
= 5 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 6007 6013
imp 6014 89
= 985 5331
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 5329 6020
imp 6021 89
= 127 5331
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 5329 6027
imp 6028 89
imp 6022 6029
imp 1291 6030
all 6031
all 6032
imp 6033 89
imp 6015 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 5482 6039
imp 6003 6040
imp 1023 6041
all 6042
= 972 1299
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 1297 6048
imp 6049 89
imp 6050 1313
imp 1291 6051
all 6052
all 6053
imp 6054 89
imp 1287 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 1103 6060
imp 1280 6061
imp 334 6062
all 6063
all 6064
spec 1329 5 1802
spec 6065 127 6066
spec 6043 17 6067
spec 6000 1 6068
mp 668 6069 1802
= 8 985
imp 6071 89
all 6072
imp 6073 89
imp 6074 744
imp 283 6075
spec 6076 1 1802
mp 283 6077 1802
= 143 740
imp 6079 89
all 6080
imp 6081 89
= 25 448
imp 6083 89
all 6084
imp 6085 89
imp 4745 123
imp 6086 6087
spec 140 1 1802
spec 139 127 6089
spec 6088 448 6090
mp 1172 6091 1802
mp 6082 6092 1802
mp 5482 6078 6093
intro 6094
intro 6095
gen 6096
mp 1175 6070 6097
= 5122 142
imp 6099 89
all 6100
imp 6101 89
= 25 972
imp 6103 89
all 6104
imp 6105 89
imp 5354 123
imp 6106 6107
spec 139 740 6089
spec 6108 127 6109
= 7 4131
imp 6111 89
all 6112
imp 6113 89
+ 4136 5
= 972 6115
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
imp 6114 6120
imp 6121 89
= 8 972
imp 6123 89
all 6124
imp 6125 89
imp 6122 6126
= 8 959
imp 6128 89
all 6129
imp 6130 89
imp 5287 6131
all 6132
= 967 1134
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 1123 6138
imp 6139 89
= 8 967
imp 6141 89
all 6142
imp 6143 89
imp 6140 6144
all 6145
all 6146
spec 1334 740 1802
spec 6147 448 6148
spec 6133 17 6149
spec 6127 1 6150
mp 5907 6151 1802
mp 6074 6110 6152
mp 6102 6153 1802
mp 1172 6098 6154
= 184 3631
imp 6156 89
all 6157
imp 6158 89
imp 4623 5987
imp 6159 6160
all 6161
all 6162
imp 6163 89
all 6164
imp 6165 89
spec 6164 1 1802
= 5 448
imp 6168 89
= 604 985
imp 6170 89
all 6171
imp 6172 89
* 291 972
s 6174
= 7 6175
imp 6176 89
all 6177
imp 6178 89
* 1 6175
+ 6180 5
= 740 6181
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
imp 6179 6186
imp 6187 89
= 142 6181
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 6179 6193
imp 6194 89
imp 6188 6195
imp 6173 6196
= 448 5331
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
imp 5329 6202
imp 6203 89
imp 6022 6204
imp 5419 6205
all 6206
spec 6207 5 1802
spec 6197 1 6208
mp 1435 6209 1802
* 291 967
s 6211
= 7 6212
imp 6213 89
all 6214
imp 6215 89
* 1 6212
+ 6217 5
= 954 6218
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
imp 6216 6223
imp 6224 89
imp 6225 6188
imp 6173 6226
imp 4577 6022
imp 5419 6228
all 6229
spec 6230 5 1802
spec 6227 1 6231
mp 1435 6232 1802
mp 5338 6233 1802
mp 5683 6210 6234
intro 6235
= 25 740
imp 6237 89
all 6238
imp 6239 89
imp 626 5858
imp 136 6241
spec 225 5 1802
spec 6242 448 6243
= 604 6
imp 6245 89
all 6246
imp 6247 89
imp 6248 136
spec 382 5 1802
spec 6249 448 6250
mp 5930 6251 1802
mp 6240 6244 6252
mp 6169 6253 1802
mp 1435 6236 6254
mp 5550 1802 6255
intro 6256
* 6 972
s 6258
= 184 6259
imp 6260 89
all 6261
imp 6262 89
* 1 6259
+ 6264 17
= 142 6265
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 6263 6270
imp 6271 89
subst 354 5 448 1802 2318
* 3366 959
s 6274
= 7 6275
imp 6276 89
all 6277
imp 6278 89
* 1 6275
+ 6280 5
= 967 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 6279 6286
imp 6287 89
* 3631 972
s 6289
= 7 6290
imp 6291 89
all 6292
imp 6293 89
* 1 6290
+ 6295 5
= 142 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6294 6301
imp 6302 89
= 583 6275
imp 6304 89
all 6305
imp 6306 89
+ 6280 142
= 967 6308
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 6307 6313
imp 6314 89
* 3631 967
s 6316
= 1524 6317
imp 6318 89
all 6319
imp 6320 89
* 1 6317
+ 6322 448
= 954 6323
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
imp 6321 6328
imp 6329 89
= 7 6317
imp 6331 89
all 6332
imp 6333 89
+ 6322 5
= 954 6335
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 6334 6340
imp 6341 89
= 142 1
imp 6342 6343
imp 6330 6344
* 3735 954
s 6346
= 184 6347
imp 6348 89
all 6349
imp 6350 89
* 1 6347
+ 6352 17
= 1535 6353
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
imp 6351 6358
imp 6359 89
= 7 6347
imp 6361 89
all 6362
imp 6363 89
+ 6352 5
= 1535 6365
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
imp 6364 6370
imp 6371 89
imp 6372 119
imp 6360 6373
all 6374
* 291 1535
s 6376
= 184 6377
imp 6378 89
all 6379
imp 6380 89
* 1 6377
+ 6382 17
= 1921 6383
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 6381 6388
imp 6389 89
= 7 6377
imp 6391 89
all 6392
imp 6393 89
+ 6382 5
= 1921 6395
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
imp 6394 6400
imp 6401 89
imp 6402 119
imp 6390 6403
all 6404
all 6405
= 4762 1250
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 1248 6411
imp 6412 89
= 4762 1370
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 1369 6418
imp 6419 89
imp 6420 119
imp 6413 6421
all 6422
all 6423
all 6424
spec 1383 959 1802
spec 6425 972 6426
spec 6406 448 6427
spec 6375 127 6428
spec 6345 1 6429
mp 6315 6430 1802
mp 6288 6431 1802
subst 6303 127 1 6432 1802
intro 6433
* 6 967
s 6435
= 184 6436
imp 6437 89
all 6438
imp 6439 89
* 1 6436
+ 6441 17
= 954 6442
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 6440 6447
imp 6448 89
= 1 740
refl 448
law 6451
subst 6450 448 5 6273 6452
subst 6449 5 448 6453 1802
mp 6288 6434 6454
subst 6272 448 5 6273 6455
mp 5550 1802 6456
intro 6457
mp 6169 6257 6458
intro 6459
dne 6460
intro 6461
intro 6462
gen 6463
gen 6464
mp 5934 6167 6465
intro 6466
intro 6467
mp 5953 1802 1802
intro 6469
intro 6470
mp 5955 1802 6471
intro 6472
dne 6473
mp 5953 6468 6474
intro 6475
mp 5949 1802 1802
intro 6477
intro 6478
mp 5955 1802 6479
intro 6480
dne 6481
mp 5949 6476 6482
intro 6483
mp 5956 6484 1802
mp 6166 1802 6485
intro 6486
gen 6487
mp 5958 6155 6488
intro 6489
dne 6490
mp 5937 1802 6491
intro 6492
gen 6493
mp 5909 5926 6494
intro 6495
dne 6496
mp 5900 1802 6497
intro 6498
gen 6499
mp 5790 5889 6500
intro 6501
dne 6502
intro 6503
= 25 183
imp 6505 89
all 6506
imp 6507 89
imp 201 123
imp 6508 6509
spec 139 208 6089
spec 6510 17 6511
spec 117 1 1802
mp 117 6512 6513
mp 313 6514 1802
mp 1103 6504 6515
intro 6516
intro 6517
gen 6518
mp 5814 5888 6519
mp 5793 5801 6520
intro 6521
intro 6522
intro 6523
gen 6524
gen 6525
gen 6526
gen 6527
mp 1417 5784 6528
intro 6529
+ 1258 5
= 6531 448
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 1369 6536
imp 6537 89
+ 1258 17
= 6539 448
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
imp 1248 6544
imp 6545 89
= 604 4146
imp 6547 89
all 6548
imp 6549 89
* 4146 1
+ 6551 127
= 6552 740
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 6550 6557
imp 6558 89
+ 6551 5
= 6560 740
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 4150 6565
imp 6566 89
imp 6567 625
imp 6559 6568
* 4178 1
+ 6570 17
= 6571 985
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 5965 6576
imp 6577 89
+ 6570 5
= 6579 985
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 4182 6584
imp 6585 89
imp 6586 119
imp 6578 6587
all 6588
= 1340 972
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 1339 6594
imp 6595 89
= 297 972
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 295 6601
imp 6602 89
imp 6603 119
imp 6596 6604
all 6605
all 6606
spec 1359 142 1802
spec 6607 1118 6608
spec 6589 5 6609
spec 6569 1 6610
imp 4159 6567
* 1293 1
+ 6613 5
= 6614 985
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 1297 6619
imp 6620 89
imp 1306 6621
all 6622
= 972 1134
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 1123 6628
imp 6629 89
= 1125 972
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 1123 6635
imp 6636 89
imp 6630 6637
all 6638
all 6639
spec 1364 142 1802
spec 6640 127 6641
spec 6623 17 6642
spec 6612 5 6643
mp 1257 6644 1802
mp 6546 6611 6645
spec 6612 1 6643
mp 1377 6647 1802
mp 6538 6646 6648
intro 6649
intro 6650
gen 6651
gen 6652
gen 6653
gen 6654
gen 6655
mp 1384 6530 6656
intro 6657
mp 1123 1802 1802
intro 6659
intro 6660
mp 1140 1802 6661
intro 6662
dne 6663
mp 1123 1802 6664
mp 1138 1802 1802
intro 6666
intro 6667
mp 1140 1802 6668
intro 6669
dne 6670
spec 6541 1 1802
* 1216 5
+ 6673 17
= 6674 1
= 1 448
refl 142
law 6677
subst 6676 142 1134 1802 6678
= 6674 42
= 1258 1249
spec 66 1119 1802
spec 6681 1 6682
refl 1125
law 6684
subst 6680 1124 1133 6683 6685
subst 6675 1134 142 6679 6686
mp 1126 6672 6687
intro 6688
mp 6543 1802 6689
intro 6690
gen 6691
mp 1137 6671 6692
intro 6693
dne 6694
mp 1129 6665 6695
intro 6696
intro 6697
gen 6698
gen 6699
gen 6700
gen 6701
mp 1365 6658 6702
intro 6703
imp 594 89
all 6705
= 127 17
+ 589 17
= 590 6708
= 4012 3237
= 142 127
imp 6710 6711
+ 1 448
= 6713 13
= 448 5
imp 6714 6715
all 6716
spec 46 127 1802
spec 6717 17 6718
spec 6712 589 6719
* 584 17
+ 6721 142
= 6722 1
= 740 1
* 584 1
+ 6725 127
+ 6721 127
= 6726 6727
imp 1103 625
imp 136 6729
spec 229 5 1802
spec 6730 1 6731
= 604 584
imp 6733 89
all 6734
imp 6735 89
= 583 3366
imp 6737 89
all 6738
imp 6739 89
+ 5254 127
= 6741 740
+ 6725 142
= 6743 740
imp 6744 219
imp 6742 6745
imp 6740 6746
= 1524 3631
imp 6748 89
all 6749
imp 6750 89
+ 5401 142
= 6752 985
* 3366 1
+ 6754 448
= 6755 985
imp 6756 219
imp 6753 6757
imp 6751 6758
all 6759
= 3367 3735
imp 6761 89
all 6762
imp 6763 89
+ 5610 448
= 6765 972
* 3631 1
+ 6767 17
= 6768 972
imp 6769 219
imp 6766 6770
imp 6764 6771
all 6772
all 6773
= 583 4898
imp 6775 89
all 6776
imp 6777 89
* 3735 5
+ 6779 127
= 6780 959
* 3735 1
+ 6782 17
= 6783 959
imp 6784 219
imp 6781 6785
imp 6778 6786
all 6787
all 6788
all 6789
= 590 967
= 593 967
imp 6792 219
imp 6791 6793
imp 588 6794
all 6795
all 6796
all 6797
all 6798
spec 602 448 1802
spec 6799 142 6800
spec 6790 17 6801
spec 6774 127 6802
spec 6760 1 6803
spec 6747 5 6804
mp 6736 6805 1802
mp 594 6806 1802
mp 591 6807 1802
mp 123 6732 6808
= 1524 3366
imp 6810 89
all 6811
imp 6812 89
= 6722 740
= 6726 740
imp 6815 1103
imp 6814 6816
imp 6813 6817
= 3367 3631
imp 6819 89
all 6820
imp 6821 89
+ 5401 448
= 6823 985
+ 6754 142
= 6825 985
imp 6826 219
imp 6824 6827
imp 6822 6828
all 6829
= 3632 3735
imp 6831 89
all 6832
imp 6833 89
+ 5610 740
= 6835 972
imp 6836 6770
imp 6834 6837
all 6838
all 6839
spec 6790 127 6801
spec 6840 17 6841
spec 6830 5 6842
spec 6818 1 6843
mp 588 6844 1802
mp 591 6845 1802
mp 594 6846 1802
mp 219 6809 6847
subst 354 5 1 6848 2318
subst 3395 1 5 6849 3397
refl 6708
law 6851
subst 6728 5 1 6850 6852
= 1 6741
refl 593
law 6855
subst 6854 593 448 1802 6856
subst 6724 593 6708 6853 6857
subst 6723 448 6708 6858 1802
mp 6709 6720 6859
mp 6707 1802 6860
intro 6861
gen 6862
mp 6706 1802 6863
intro 6864
dne 6865
mp 37 1802 6866
intro 6867
gen 6868
mp 1343 1802 6869
intro 6870
dne 6871
intro 6872
mp 1351 1802 1802
intro 6874
intro 6875
mp 1353 1802 6876
intro 6877
dne 6878
mp 1351 6873 6879
intro 6880
mp 295 1802 1802
intro 6882
intro 6883
mp 1353 1802 6884
intro 6885
dne 6886
mp 295 6881 6887
intro 6888
mp 1354 6889 1802
intro 6890
mp 1344 1802 1802
intro 6892
intro 6893
mp 1346 1802 6894
intro 6895
dne 6896
mp 1344 6891 6897
intro 6898
mp 1339 1802 1802
intro 6900
intro 6901
mp 1346 1802 6902
intro 6903
dne 6904
mp 1339 6899 6905
intro 6906
mp 1347 6907 1802
intro 6908
intro 6909
gen 6910
gen 6911
gen 6912
gen 6913
mp 1360 6704 6914
intro 6915
+ 5 1133
= 6917 142
spec 6084 1133 1802
* 5 1216
+ 17 6920
= 6921 1
= 25 42
spec 15 5 1802
spec 6923 1133 6924
subst 6922 1134 142 6679 6925
mp 6918 6919 6926
intro 6927
mp 6086 1802 6928
intro 6929
gen 6930
mp 1137 6671 6931
intro 6932
dne 6933
intro 6934
gen 6935
gen 6936
gen 6937
gen 6938
mp 1335 6916 6939
intro 6940
* 6 448
s 6942
* 6943 1
* 4146 17
s 6945
= 6944 6946
imp 6947 89
all 6948
imp 6949 89
imp 550 6950
all 6951
imp 6952 89
all 6953
imp 219 522
imp 283 6955
all 6956
* 6 740
s 6958
* 6959 1
* 1510 17
s 6961
= 6960 6962
imp 6963 89
all 6964
imp 6965 89
imp 313 6966
all 6967
imp 6968 89
all 6969
imp 6970 89
imp 6957 6971
imp 668 6972
spec 1230 17 1802
spec 6973 5 6974
mp 334 6975 1802
mp 1280 6976 1802
+ 4151 127
= 5 6978
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
imp 6550 6983
imp 6984 89
imp 1450 5550
imp 1435 6986
all 6987
all 6988
imp 6989 89
imp 6985 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
s 6673
* 1215 448
+ 6997 17
* 6996 6998
+ 448 6999
= 7000 1250
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
imp 1248 7005
imp 7006 89
* 4178 127
s 7008
* 4177 985
+ 7010 142
* 7009 7011
+ 985 7012
= 7013 1299
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 1297 7018
imp 7019 89
imp 1306 7020
imp 1291 7021
all 7022
all 7023
imp 7024 89
imp 7007 7025
imp 7026 89
s 1124
* 1118 142
+ 7029 5
* 7028 7030
+ 142 7031
spec 6993 7032 1802
= 25 1215
imp 7034 89
all 7035
imp 7036 89
imp 136 6248
spec 190 5 1802
spec 7038 1118 7039
= 143 1215
imp 7041 89
all 7042
imp 7043 89
= 25 142
imp 7045 89
all 7046
imp 7047 89
= 128 448
imp 7049 89
all 7050
imp 7051 89
imp 4745 136
imp 7052 7053
spec 4293 127 4294
spec 7054 1118 7055
mp 7048 7056 1802
+ 1494 1
= 7058 1215
imp 7059 89
all 7060
imp 7061 89
= 143 1494
imp 7063 89
all 7064
imp 7065 89
* 51 448
= 3136 7067
imp 7068 89
all 7069
imp 7070 89
+ 7067 1
= 7072 5
imp 7073 89
all 7074
imp 7075 89
imp 7076 4745
imp 7071 7077
= 5107 17
imp 7079 89
all 7080
imp 7081 89
imp 123 5119
imp 7082 7083
all 7084
spec 140 127 1802
spec 7085 2877 7086
spec 7078 1118 7087
= 127 2877
imp 6343 4745
spec 125 127 1802
spec 7090 2877 7091
= 1 1494
refl 2877
law 7094
subst 7093 2877 127 2884 7095
mp 7089 7092 7096
mp 7066 7088 7097
= 143 142
imp 7099 89
all 7100
imp 7101 89
= 279 291
imp 7103 89
all 7104
imp 7105 89
= 279 582
imp 7107 89
all 7108
imp 7109 89
= 7072 589
imp 7111 89
all 7112
imp 7113 89
imp 4745 7114
imp 7110 7115
= 279 584
imp 7117 89
all 7118
imp 7119 89
+ 3281 1
= 7121 5254
imp 7122 89
all 7123
imp 7124 89
imp 123 7125
imp 7120 7126
all 7127
= 7121 163
imp 7129 89
all 7130
imp 7131 89
imp 123 7132
imp 334 7133
all 7134
all 7135
spec 172 51 1802
spec 7136 183 7137
spec 7128 127 7138
spec 7116 127 7139
spec 289 17 1802
mp 7106 7140 7141
spec 107 127 1802
mp 7102 7142 7143
mp 7062 7098 7144
mp 7044 7057 7145
mp 7037 7040 7146
mp 1248 1802 7147
* 1 7030
+ 7149 142
* 7150 1119
+ 7151 5
= 7032 7152
spec 7002 7150 1802
s 1258
* 7155 6998
+ 448 7156
* 1 6998
+ 7158 448
* 7159 1216
+ 7160 17
= 7157 7161
s 6551
* 4145 740
+ 7164 5
* 7163 7165
+ 740 7166
* 1 7165
+ 7168 740
* 7169 4146
+ 7170 5
= 7167 7171
all 7172
s 6570
* 4177 17
+ 7175 5
* 7174 7176
+ 17 7177
* 1 7176
+ 7179 17
* 7180 4178
+ 7181 5
= 7178 7182
all 7183
all 7184
spec 1243 1118 1802
spec 7185 142 7186
spec 7173 5 7187
spec 7162 1 7188
mp 7153 7154 7189
intro 7190
mp 7004 7148 7191
intro 7192
mp 7007 1802 7193
= 6613 7012
imp 7195 89
all 7196
imp 7197 89
= 972 6008
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
imp 6007 7203
imp 7204 89
* 4110 1
= 7206 5
imp 7207 89
all 7208
imp 7209 89
+ 972 5
= 7211 6008
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 6007 7216
imp 7217 89
imp 7210 7218
imp 7205 7219
+ 7164 127
* 6946 7221
* 582 972
s 7223
= 184 7224
imp 7225 89
all 7226
imp 7227 89
* 1 7224
+ 7229 17
= 959 7230
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 7228 7235
imp 7236 89
* 7224 1
= 7238 5
imp 7239 89
all 7240
imp 7241 89
+ 959 5
= 7243 7230
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 7228 7248
imp 7249 89
imp 7242 7250
imp 7237 7251
all 7252
* 4095 1
= 7254 5
imp 7255 89
all 7256
imp 7257 89
+ 967 5
= 7259 4101
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 4099 7264
imp 7265 89
imp 7258 7266
imp 4108 7267
all 7268
all 7269
+ 954 5
= 7271 1250
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 1248 7276
imp 7277 89
imp 1262 7278
imp 4516 7279
all 7280
all 7281
all 7282
spec 1276 740 1802
spec 7283 448 7284
spec 7270 5 7285
spec 7253 1 7286
spec 7220 7222 7287
mp 1306 7288 1802
= 6613 7009
imp 7290 89
all 7291
imp 7292 89
* 3366 985
s 7294
* 7295 142
s 7296
= 7206 7297
imp 7298 89
all 7299
imp 7300 89
* 7297 5
= 7206 7302
imp 7303 89
all 7304
imp 7305 89
imp 7301 7306
= 7238 17
imp 7308 89
all 7309
imp 7310 89
= 7238 69
imp 7312 89
all 7313
imp 7314 89
imp 7311 7315
all 7316
spec 806 6943 1802
spec 7317 6946 7318
spec 7307 7221 7319
= 7 740
imp 7321 89
all 7322
imp 7323 89
* 6 985
s 7325
* 7326 1
= 7327 7297
imp 7328 89
all 7329
imp 7330 89
imp 7324 7331
spec 7332 5 1802
mp 1291 7333 1802
mp 7293 7320 7334
mp 7198 7289 7335
intro 7336
intro 7337
gen 7338
gen 7339
mp 7024 7194 7340
intro 7341
mp 7027 7033 7342
intro 7343
mp 6995 1802 7344
intro 7345
gen 7346
mp 6954 6977 7347
intro 7348
dne 7349
intro 7350
intro 7351
intro 7352
gen 7353
gen 7354
gen 7355
gen 7356
mp 1330 6941 7357
intro 7358
mp 1248 1802 1802
intro 7360
intro 7361
mp 1256 1802 7362
intro 7363
dne 7364
mp 1248 1802 7365
mp 1254 1802 1802
intro 7367
intro 7368
mp 1256 1802 7369
intro 7370
dne 7371
= 3372 6978
imp 7373 89
all 7374
imp 7375 89
= 6551 17
imp 7377 89
all 7378
+ 985 127
+ 4183 142
= 7380 7381
imp 7382 89
all 7383
imp 7384 89
* 8 4146
+ 7386 127
= 3372 7387
spec 7383 8 1802
* 18 4178
+ 7390 142
= 3237 7391
* 5 4146
+ 7393 127
= 1 985
refl 740
law 7396
subst 7395 740 7394 1802 7397
* 17 4178
+ 7399 142
+ 7400 1
= 7401 7391
* 4178 5
= 1 7403
refl 6551
law 7405
subst 7404 6551 17 1802 7406
refl 17
law 7408
subst 329 17 6551 7407 7409
+ 7400 7403
= 7411 1
* 142 448
* 1 7413
* 5 7413
+ 2341 127
+ 7415 7416
+ 5 7417
+ 2332 7418
+ 7414 7419
+ 1 7420
= 1 7391
= 7391 1
+ 7415 2341
+ 5 7424
+ 2332 7425
+ 7414 7426
+ 1 7427
+ 7428 127
* 5 2061
* 5 740
* 17 2061
* 17 740
+ 7432 7433
+ 17 7434
+ 7431 7435
+ 7430 7436
+ 5 7437
+ 7438 142
= 7439 1
+ 7427 127
+ 1 7441
+ 7437 142
+ 5 7443
= 7444 8
= 7443 1
+ 7426 127
+ 7414 7447
+ 7436 142
+ 7430 7449
+ 7430 1
= 7450 7451
= 7449 1
+ 7425 127
+ 2332 7454
+ 7435 142
+ 7431 7456
+ 7431 1
= 7457 7458
= 7456 1
+ 7424 127
+ 5 7461
+ 7434 142
+ 17 7463
= 7464 25
+ 7434 1
+ 7433 1
+ 7432 7467
= 7466 7468
* 127 2064
+ 7470 5
+ 7471 1
+ 7470 8
= 7472 7473
all 7474
spec 23 7415 1802
spec 7475 2341 7476
spec 7469 127 7477
refl 7462
law 7479
subst 7465 7461 7417 7478 7480
+ 7435 1
+ 17 7466
= 7482 7483
+ 127 8
= 174 7485
all 7486
spec 23 5 1802
spec 7487 7424 7488
spec 7484 127 7489
subst 7460 7462 7418 7481 7490
refl 7455
law 7492
subst 7459 7454 7418 7491 7493
+ 7436 1
+ 7431 7482
= 7495 7496
* 17 985
+ 7498 5
+ 7499 1
+ 7498 8
= 7500 7501
all 7502
spec 23 2332 1802
spec 7503 7425 7504
spec 7497 127 7505
subst 7453 7455 7419 7494 7506
refl 7448
law 7508
subst 7452 7447 7419 7507 7509
+ 7437 1
+ 7430 7495
= 7511 7512
* 17 2064
+ 7514 5
+ 7515 1
+ 7514 8
= 7516 7517
all 7518
spec 23 7414 1802
spec 7519 7426 7520
spec 7513 127 7521
subst 7446 7448 7420 7510 7522
refl 7442
law 7524
subst 7445 7441 7420 7523 7525
+ 7438 1
+ 5 7511
= 7527 7528
spec 23 1 1802
spec 22 7427 7530
spec 7529 127 7531
subst 7440 7442 7421 7526 7532
= 7391 4012
= 7390 1
+ 7413 448
+ 51 7536
* 13 7537
+ 2061 740
+ 51 7539
* 1688 7540
= 7541 1
+ 7414 2332
+ 1 7543
+ 7544 7425
+ 7430 7431
+ 5 7546
+ 7547 7435
= 7548 1
+ 7543 7425
+ 1 7550
+ 7546 7435
+ 5 7552
= 7553 8
+ 7546 1
+ 7430 7458
= 7555 7556
spec 7519 2332 7520
spec 7557 7425 7558
refl 7551
law 7560
subst 7554 7550 7427 7559 7561
+ 7547 1
+ 5 7555
= 7563 7564
spec 22 7543 7530
spec 7565 7425 7566
subst 7549 7551 7428 7562 7567
* 1 7537
* 5 7537
+ 7569 7570
* 5 7540
* 17 7540
+ 7572 7573
= 7574 1
+ 7544 7570
+ 7547 7573
= 7577 7563
= 7573 1
* 5 51
* 5 7536
+ 7580 7581
* 17 51
* 17 7539
+ 7583 7584
= 7585 1
+ 5 7581
+ 17 7584
= 7588 25
+ 2061 1
* 17 7590
+ 7432 70
= 7591 7592
* 127 8
+ 163 335
= 7594 7595
all 7596
spec 74 5 1802
spec 7597 7413 7598
spec 7593 448 7599
refl 7587
law 7601
subst 7589 7581 7424 7600 7602
+ 1 7584
= 7585 7604
spec 53 5 1802
refl 7582
law 7607
subst 7605 7580 5 7606 7608
subst 7586 7587 7425 7603 7609
* 17 279
+ 7583 70
= 7611 7612
spec 7597 51 7598
spec 7613 7536 7614
subst 7579 7582 7425 7610 7615
refl 7576
law 7617
subst 7578 7570 7425 7616 7618
+ 1 7573
= 7574 7620
= 7572 1
* 1 7536
+ 52 7623
* 5 7539
+ 7580 7625
= 7626 1
+ 1 7623
+ 5 7625
= 7629 8
* 5 7590
+ 7430 59
= 7631 7632
spec 74 1 1802
spec 73 7413 7634
spec 7633 448 7635
refl 7628
law 7637
subst 7630 7623 7543 7636 7638
+ 1 7625
= 7626 7640
spec 53 1 1802
refl 7624
law 7643
subst 7641 52 1 7642 7644
subst 7627 7628 7544 7639 7645
* 5 279
+ 7580 59
= 7647 7648
spec 73 51 7634
spec 7649 7536 7650
subst 7622 7624 7544 7646 7651
refl 7571
law 7653
subst 7621 7569 7544 7652 7654
subst 7575 7576 7545 7619 7655
* 1688 1
+ 59 70
= 7657 7658
spec 80 1 1802
spec 79 5 7660
spec 7659 7537 7661
subst 7542 7571 7545 7656 7662
subst 7542 7545 7428 7568 7663
* 13 4146
* 1688 4178
= 7666 7657
= 4178 1
+ 7536 51
+ 7539 51
= 7670 1
+ 51 448
+ 7413 7672
+ 2061 279
+ 51 7590
= 7674 7675
+ 2064 8
+ 2064 1
+ 5 7678
= 7677 7679
all 7680
spec 34 7413 1802
spec 7681 51 7682
spec 7676 448 7683
+ 448 51
+ 7413 7685
+ 740 51
+ 2061 7687
= 7688 7590
+ 1 740
= 5107 7690
spec 15 448 1802
spec 7691 51 7692
refl 7686
law 7694
subst 7689 7685 7672 7693 7695
+ 7539 1
+ 2061 5107
= 7697 7698
+ 2064 5
+ 7700 1
= 7701 7677
all 7702
spec 23 7413 1802
spec 7703 448 7704
spec 7699 51 7705
subst 7671 7686 7673 7696 7706
subst 7671 7673 7537 7684 7707
s 7536
= 1 7670
+ 7536 0
s 7711
+ 7539 0
s 7713
= 7714 208
add0 7536
law 7716
refl 7712
law 7718
subst 7715 7711 7536 7717 7719
addS 7536 0
law 7721
subst 7671 7712 7709 7720 7722
refl 7669
law 7724
subst 7710 7669 7709 7723 7725
= 4178 208
= 4177 1
* 3984 448
* 7672 740
= 7730 1
+ 448 7413
spec 7691 7413 7692
+ 7067 7413
+ 1479 2061
+ 1 2061
= 7735 7736
spec 56 448 1802
refl 7734
law 7739
subst 7737 7067 448 7738 7740
* 7672 1
+ 55 451
= 7742 7743
spec 2812 142 2813
spec 7744 448 7745
subst 7731 7734 7732 7741 7746
subst 7731 7732 7536 7733 7747
* 1 740
= 4177 7749
= 584 1
= 3136 6713
spec 15 142 1802
spec 7752 51 7753
= 1 7685
= 7685 1
+ 448 0
s 7757
= 7758 208
add0 142
law 7760
refl 4022
law 7762
subst 7759 4021 142 7761 7763
addS 142 0
law 7765
subst 7756 4022 582 7764 7766
refl 4016
law 7768
subst 7755 4016 582 7767 7769
subst 7751 4016 3984 7754 7770
refl 4145
law 7772
subst 7750 582 3984 7771 7773
subst 7728 7729 7536 7748 7774
refl 4146
law 7776
subst 7727 4145 7536 7775 7777
subst 7668 7709 7669 7726 7778
subst 7668 7669 7537 7708 7779
refl 7665
law 7781
subst 7667 4146 7537 7780 7782
= 7390 4183
spec 6923 1 6924
refl 7386
law 7786
subst 7784 8 13 7785 7787
subst 7535 7665 7538 7783 7788
subst 7535 7538 7428 7664 7789
refl 7387
law 7791
subst 7534 7386 7428 7790 7792
subst 7423 7429 7421 7533 7793
subst 7422 7387 7421 7794 7792
+ 7418 7544
+ 7433 142
+ 7432 7797
+ 17 7798
+ 7799 7547
= 7800 1
+ 2332 7417
+ 7414 7802
+ 1 7803
+ 5 7804
+ 7431 7798
+ 7430 7806
+ 5 7807
+ 17 7808
= 7809 1
+ 5 7803
+ 1 7811
+ 17 7807
+ 5 7813
= 7814 8
= 7813 1
+ 5 7802
+ 7414 7817
+ 17 7806
+ 7430 7819
= 7820 7451
+ 17 7458
+ 7431 25
= 7822 7823
+ 5 128
= 7485 7825
all 7826
spec 34 5 1802
spec 7827 2332 7828
spec 7824 7417 7829
refl 7818
law 7831
subst 7821 7817 7419 7830 7832
+ 17 7451
+ 7430 25
= 7834 7835
spec 7827 7414 7828
spec 7836 7802 7837
subst 7816 7818 7420 7833 7838
refl 7812
law 7840
subst 7815 7811 7420 7839 7841
spec 7827 1 7828
spec 32 7803 7843
subst 7810 7812 7421 7842 7844
+ 7417 7544
+ 5 7846
+ 7798 7547
+ 17 7848
= 7849 25
= 7848 1
+ 2332 7416
+ 7414 7852
+ 1 7853
+ 7415 7854
+ 7431 7797
+ 7430 7856
+ 5 7857
+ 7432 7858
= 7859 1
+ 7415 7853
+ 1 7861
+ 7432 7857
+ 5 7863
= 7864 8
= 7863 1
+ 7415 7852
+ 7414 7867
+ 7432 7856
+ 7430 7869
= 7870 7451
+ 7432 7458
+ 7432 1
+ 7431 7873
= 7872 7874
+ 7470 1
+ 5 7876
= 7473 7877
all 7878
spec 34 7415 1802
spec 7879 2332 7880
spec 7875 7416 7881
refl 7868
law 7883
subst 7871 7867 7802 7882 7884
+ 7432 7451
+ 7430 7873
= 7886 7887
spec 7879 7414 7880
spec 7888 7852 7889
subst 7866 7868 7803 7885 7890
refl 7862
law 7892
subst 7865 7861 7803 7891 7893
+ 7432 8
+ 5 7873
= 7895 7896
spec 7879 1 7880
spec 7897 7853 7898
subst 7860 7862 7804 7894 7899
+ 7416 7544
+ 7415 7901
+ 7797 7547
+ 7432 7903
= 7904 7873
= 7903 1
+ 2332 127
+ 7414 7907
+ 1 7908
+ 2341 7909
+ 7431 142
+ 7430 7911
+ 5 7912
+ 7433 7913
= 7914 1
+ 2341 7908
+ 1 7916
+ 7433 7912
+ 5 7918
= 7919 8
= 7918 1
+ 2341 7907
+ 7414 7922
+ 7433 7911
+ 7430 7924
= 7925 7451
+ 7433 7458
+ 7431 7467
= 7927 7928
* 127 985
+ 7930 8
+ 7930 1
+ 5 7932
= 7931 7933
all 7934
spec 34 2341 1802
spec 7935 2332 7936
spec 7929 127 7937
refl 7923
law 7939
subst 7926 7922 7852 7938 7940
+ 7433 7451
+ 7430 7467
= 7942 7943
spec 7935 7414 7936
spec 7944 7907 7945
subst 7921 7923 7853 7941 7946
refl 7917
law 7948
subst 7920 7916 7853 7947 7949
+ 7433 8
+ 5 7467
= 7951 7952
spec 7935 1 7936
spec 7953 7908 7954
subst 7915 7917 7854 7950 7955
+ 127 7544
+ 2341 7957
+ 142 7547
+ 7433 7959
= 7960 7467
= 7959 1
+ 127 7543
+ 1 7963
+ 142 7546
+ 5 7965
= 7966 8
= 7965 1
+ 127 2332
+ 7414 7969
+ 142 7431
+ 7430 7971
= 7972 7451
spec 4013 2332 4014
refl 7970
law 7975
subst 7973 7969 7907 7974 7976
+ 142 7451
+ 7430 143
= 7978 7979
+ 448 8
+ 5 3136
= 7981 7982
all 7983
spec 34 127 1802
spec 7984 7414 7985
spec 7980 2332 7986
subst 7968 7970 7908 7977 7987
refl 7964
law 7989
subst 7967 7963 7908 7988 7990
spec 7984 1 7985
spec 3227 7543 7992
subst 7962 7964 7909 7991 7993
refl 7958
law 7995
subst 7961 7957 7909 7994 7996
+ 7797 1
+ 7433 143
= 7998 7999
+ 7930 5
+ 8001 1
= 8002 7931
all 8003
spec 23 2341 1802
spec 8004 127 8005
spec 8000 7544 8006
subst 7906 7958 7910 7997 8007
subst 7906 7910 7854 7956 8008
refl 7902
law 8010
subst 7905 7901 7854 8009 8011
+ 7798 1
+ 7432 7998
= 8013 8014
spec 7475 7416 7476
spec 8015 7544 8016
subst 7851 7902 7855 8012 8017
subst 7851 7855 7804 7900 8018
refl 7847
law 8020
subst 7850 7846 7804 8019 8021
+ 7799 1
+ 17 8013
= 8023 8024
spec 7487 7417 7488
spec 8025 7544 8026
subst 7801 7847 7805 8022 8027
subst 7801 7805 7421 7845 8028
+ 7418 6551
+ 7799 7403
= 8031 8023
= 7403 1
* 7537 1
* 7540 5
= 8035 1
* 7536 1
+ 55 8037
* 7539 5
+ 3987 8039
= 8040 1
+ 1 8037
+ 5 8039
= 8043 8
= 8039 1
* 7413 1
+ 8046 451
* 2061 5
+ 8048 2357
= 8049 1
+ 7414 451
+ 7430 2357
= 8052 7451
= 980 7749
spec 66 448 1802
spec 8054 1 8055
refl 8051
law 8057
subst 8053 451 2332 8056 8058
+ 1 2357
= 8049 8060
= 8048 1
* 142 2332
* 448 7431
= 8064 1
* 2339 448
spec 2344 448 2346
* 484 448
* 449 740
= 8069 7749
refl 8068
law 8071
subst 8070 484 2339 2350 8072
= 1 8069
spec 2356 448 2363
subst 8074 8068 8063 8075 8072
subst 8065 8068 8066 8073 8076
subst 8065 8066 7414 8067 8077
* 142 451
* 448 2357
= 8080 451
refl 8079
law 8082
subst 8081 451 2332 8056 8083
* 2061 1
* 448 980
= 8085 8086
spec 2361 448 2362
spec 8087 1 8088
subst 8062 8079 8063 8084 8089
subst 8062 8063 7414 8078 8090
refl 8047
law 8092
subst 8061 8046 7414 8091 8093
subst 8050 8051 7543 8059 8094
* 7539 1
+ 8085 980
= 8096 8097
* 7700 1
+ 2239 59
= 8099 8100
all 8101
spec 80 7413 1802
spec 8102 448 8103
spec 8098 1 8104
subst 8045 8047 7543 8095 8105
refl 8042
law 8107
subst 8044 8037 7543 8106 8108
+ 1 8039
= 8040 8110
spec 56 1 1802
refl 8038
law 8113
subst 8111 55 1 8112 8114
subst 8041 8042 7544 8109 8115
* 7540 1
+ 55 8096
= 8117 8118
spec 2812 7536 2813
spec 8119 1 8120
subst 8036 8038 7544 8116 8121
= 7403 64
subst 8123 4146 7537 7780 7406
subst 8033 8034 7544 8122 8124
refl 8030
law 8126
subst 8032 6551 7544 8125 8127
+ 1 7403
= 7411 8129
= 7400 1
= 7400 4012
= 7399 1
= 7399 70
refl 7393
law 8135
subst 8134 4146 7537 7780 8136
subst 8133 7570 7425 7616 8137
refl 7394
law 8139
subst 8132 7393 7425 8138 8140
subst 8131 7454 7418 7491 8141
+ 7394 6551
refl 8143
law 8144
subst 8130 7394 7418 8142 8145
subst 7412 8030 7796 8128 8146
subst 7412 7796 7421 8029 8147
subst 7412 7421 7387 7795 8148
subst 7402 6551 17 7410 8149
subst 7392 7394 740 7398 8150
mp 7388 7389 8151
intro 8152
mp 7385 1802 8153
intro 8154
gen 8155
mp 7379 1802 8156
intro 8157
dne 8158
mp 7376 1802 8159
intro 8160
gen 8161
mp 1253 7372 8162
intro 8163
dne 8164
mp 1267 7366 8165
intro 8166
intro 8167
intro 8168
gen 8169
gen 8170
gen 8171
gen 8172
gen 8173
mp 1277 7359 8174
intro 8175
* 1418 610
+ 127 8177
= 8178 1
* 1 937
* 1 764
* 127 127
* 17 8182
* 1 8183
+ 17 764
+ 5 8185
+ 8184 8186
+ 8181 8187
+ 8180 8188
+ 64 8189
* 5 610
+ 8191 127
* 8192 582
+ 8193 17
= 1 8194
= 8194 1
+ 8184 8185
+ 8181 8197
+ 8180 8198
+ 64 8199
+ 8200 5
* 5 759
* 5 2773
* 142 142
* 127 8204
* 5 8205
+ 127 2773
+ 8206 8207
+ 8203 8208
+ 8202 8209
+ 930 8210
+ 8211 17
= 8212 1
+ 8199 5
+ 64 8214
+ 8210 17
+ 930 8216
+ 930 1
= 8217 8218
= 8216 1
+ 8198 5
+ 8180 8221
+ 8209 17
+ 8202 8223
+ 8202 1
= 8224 8225
= 8223 1
+ 8197 5
+ 8181 8228
+ 8208 17
+ 8203 8230
+ 8203 1
= 8231 8232
= 8230 1
+ 8185 5
+ 8184 8235
+ 8207 17
+ 8206 8237
+ 8206 1
= 8238 8239
= 8237 1
+ 5 764
+ 17 8242
+ 127 25
+ 17 128
= 8244 8245
spec 3228 5 3229
spec 8246 764 8247
+ 764 5
+ 17 8249
+ 2773 17
+ 127 8251
= 8252 128
+ 1 2773
= 2793 8254
spec 15 764 1802
spec 8255 5 8256
refl 8250
law 8258
subst 8253 8249 8242 8257 8259
+ 8207 1
+ 127 2793
= 8261 8262
spec 3250 764 3251
spec 8263 5 8264
subst 8241 8250 8243 8260 8265
subst 8241 8243 8186 8248 8266
refl 8236
law 8268
subst 8240 8235 8186 8267 8269
+ 8208 1
+ 8206 8261
= 8271 8272
* 448 448
* 142 8274
* 17 8275
+ 8276 5
+ 8277 1
+ 8276 8
= 8278 8279
all 8280
spec 23 8184 1802
spec 8281 8185 8282
spec 8273 5 8283
subst 8234 8236 8187 8270 8284
refl 8229
law 8286
subst 8233 8228 8187 8285 8287
+ 8209 1
+ 8203 8271
= 8289 8290
* 17 7413
+ 8292 5
+ 8293 1
+ 8292 8
= 8294 8295
all 8296
spec 23 8181 1802
spec 8297 8197 8298
spec 8291 5 8299
subst 8227 8229 8188 8288 8300
refl 8222
law 8302
subst 8226 8221 8188 8301 8303
+ 8210 1
+ 8202 8289
= 8305 8306
* 17 2940
+ 8308 5
+ 8309 1
+ 8308 8
= 8310 8311
all 8312
spec 23 8180 1802
spec 8313 8198 8314
spec 8307 5 8315
subst 8220 8222 8189 8304 8316
refl 8215
law 8318
subst 8219 8214 8189 8317 8319
+ 8211 1
+ 930 8305
= 8321 8322
+ 8249 1
+ 764 8
= 8324 8325
all 8326
spec 23 64 1802
spec 8327 8199 8328
spec 8323 5 8329
subst 8213 8215 8190 8320 8330
= 8194 42
= 8193 1
+ 8181 17
+ 64 8334
* 8335 3982
+ 8203 127
+ 930 8337
* 8338 3984
= 8339 1
+ 64 8180
+ 8341 8198
+ 930 8202
+ 8343 1
+ 930 8225
= 8344 8345
spec 8327 8180 8328
spec 8346 8198 8347
* 64 3982
* 8334 3982
+ 8349 8350
* 930 3984
* 8337 3984
+ 8352 8353
= 8354 1
+ 8341 8350
+ 8343 8353
= 8357 8344
= 8353 1
+ 8181 8184
+ 8360 8185
+ 8203 8206
+ 8362 1
+ 8203 8239
= 8363 8364
spec 8297 8184 8298
spec 8365 8185 8366
* 8181 3982
* 17 3982
+ 8368 8369
* 8203 3984
* 127 3984
+ 8371 8372
= 8373 1
+ 8360 8369
+ 8362 8372
= 8376 8363
= 8372 1
+ 7583 764
* 127 51
+ 8380 2773
= 8381 8254
spec 53 17 1802
refl 8379
law 8384
subst 8382 7583 17 8383 8385
* 127 279
+ 8380 335
= 8387 8388
* 142 8
+ 482 484
= 8390 8391
all 8392
spec 74 17 1802
spec 8393 51 8394
spec 8389 127 8395
subst 8378 8379 8185 8386 8396
refl 8375
law 8398
subst 8377 8369 8185 8397 8399
+ 1 8372
= 8373 8401
= 8371 1
* 8181 51
* 8181 127
+ 8404 8405
* 8203 51
* 8203 142
+ 8407 8408
= 8409 1
+ 8181 8405
+ 8203 8408
= 8412 8232
= 8408 1
* 764 127
* 1 8415
* 2773 142
* 5 8417
= 8418 59
* 2773 1
* 127 484
= 8420 8421
* 482 1
* 142 59
= 8423 8424
all 8425
spec 86 17 1802
spec 8426 127 8427
spec 8422 127 8428
refl 8416
law 8430
subst 8419 8415 8183 8429 8431
* 8203 1
* 5 8420
= 8433 8434
spec 85 764 2345
spec 8435 127 8436
subst 8414 8416 8184 8432 8437
refl 8411
law 8439
subst 8413 8405 8184 8438 8440
+ 1 8408
= 8409 8442
spec 53 8181 1802
refl 8406
law 8445
subst 8443 8404 8181 8444 8446
subst 8410 8411 8360 8441 8447
* 8203 279
+ 8407 8433
= 8449 8450
* 8292 8
* 8292 5
* 8292 1
+ 8453 8454
= 8452 8455
all 8456
spec 74 8181 1802
spec 8457 51 8458
spec 8451 127 8459
subst 8403 8406 8360 8448 8460
refl 8370
law 8462
subst 8402 8368 8360 8461 8463
subst 8374 8375 8361 8400 8464
* 8337 1
+ 8433 335
= 8466 8467
* 8293 1
+ 8454 59
= 8469 8470
all 8471
spec 80 8181 1802
spec 8472 17 8473
spec 8468 3982 8474
subst 8359 8370 8361 8465 8475
subst 8359 8361 8198 8367 8476
refl 8356
law 8478
subst 8358 8350 8198 8477 8479
+ 1 8353
= 8354 8481
= 8352 1
* 64 51
* 64 127
+ 8484 8485
* 930 51
* 930 142
+ 8487 8488
= 8489 1
+ 64 8485
+ 930 8488
= 8492 8218
* 5 70
= 931 8494
spec 85 5 2345
spec 8495 127 8496
refl 8491
law 8498
subst 8493 8485 8180 8497 8499
+ 1 8488
= 8489 8501
spec 53 64 1802
refl 8486
law 8504
subst 8502 8484 64 8503 8505
subst 8490 8491 8341 8500 8506
* 930 279
+ 8487 931
= 8508 8509
* 764 8
* 764 5
* 764 1
+ 8512 8513
= 8511 8514
all 8515
spec 74 64 1802
spec 8516 51 8517
spec 8510 127 8518
subst 8483 8486 8341 8507 8519
refl 8351
law 8521
subst 8482 8349 8341 8520 8522
subst 8355 8356 8342 8480 8523
* 8338 1
+ 931 8466
= 8525 8526
* 8249 1
+ 8513 59
= 8528 8529
all 8530
spec 80 64 1802
spec 8531 8334 8532
spec 8527 3982 8533
subst 8340 8351 8342 8524 8534
subst 8340 8342 8200 8348 8535
* 8335 291
* 8338 582
= 8538 8525
refl 8537
law 8540
subst 8539 291 3982 4035 8541
* 1 582
= 8193 8543
= 8192 1
+ 64 8181
+ 8546 17
+ 930 8203
+ 8548 1
+ 930 8232
= 8549 8550
spec 8327 8181 8328
spec 8551 17 8552
= 8192 3237
= 8191 1
* 1 8242
* 5 25
+ 930 59
= 8557 8558
spec 73 5 7634
spec 8559 764 8560
= 8191 59
= 610 1
= 610 42
refl 1233
law 8565
subst 8564 551 764 2851 8566
subst 8563 8249 8242 8257 8567
refl 1236
law 8569
subst 8562 1233 8242 8568 8570
subst 8555 8556 8546 8561 8571
refl 1237
law 8573
subst 8554 1236 8546 8572 8574
subst 8545 8547 8335 8553 8575
refl 1238
law 8577
subst 8544 1237 8335 8576 8578
subst 8333 8537 8336 8542 8579
subst 8333 8336 8200 8536 8580
refl 1239
law 8582
subst 8332 1238 8200 8581 8583
subst 8196 8201 8190 8331 8584
subst 8195 1239 8190 8585 8583
+ 8184 8242
+ 8181 8587
+ 8180 8588
+ 64 8589
+ 17 8590
+ 17 2773
+ 8206 8592
+ 8203 8593
+ 8202 8594
+ 930 8595
+ 127 8596
= 8597 1
+ 17 8589
+ 64 8599
+ 127 8595
+ 930 8601
= 8602 8218
= 8601 1
+ 17 8588
+ 8180 8605
+ 127 8594
+ 8202 8607
= 8608 8225
= 8607 1
+ 17 8587
+ 8181 8611
+ 127 8593
+ 8203 8613
= 8614 8232
= 8613 1
+ 8184 8243
+ 127 8592
+ 8206 8618
= 8619 8239
refl 8617
law 8621
subst 8620 8243 8186 8248 8622
+ 127 8239
+ 8206 128
= 8624 8625
spec 3228 8184 3229
spec 8626 8242 8627
subst 8616 8617 8187 8623 8628
refl 8612
law 8630
subst 8615 8611 8187 8629 8631
+ 127 8232
+ 8203 128
= 8633 8634
spec 3228 8181 3229
spec 8635 8587 8636
subst 8610 8612 8188 8632 8637
refl 8606
law 8639
subst 8609 8605 8188 8638 8640
+ 127 8225
+ 8202 128
= 8642 8643
spec 3228 8180 3229
spec 8644 8588 8645
subst 8604 8606 8189 8641 8646
refl 8600
law 8648
subst 8603 8599 8189 8647 8649
+ 127 8218
+ 930 128
= 8651 8652
spec 3228 64 3229
spec 8653 8589 8654
subst 8598 8600 8190 8650 8655
= 8178 128
= 8177 1
+ 1 2348
+ 51 8659
* 8660 8242
+ 5 932
+ 51 8662
* 8663 8592
= 8664 1
+ 8180 8360
+ 64 8666
+ 8242 8667
+ 8202 8362
+ 930 8669
+ 8592 8670
= 8671 1
+ 8184 764
+ 8181 8673
+ 8180 8674
+ 64 8675
+ 5 8676
+ 8206 2773
+ 8203 8678
+ 8202 8679
+ 930 8680
+ 17 8681
= 8682 1
+ 5 8675
+ 64 8684
+ 17 8680
+ 930 8686
= 8687 8218
= 8686 1
+ 5 8674
+ 8180 8690
+ 17 8679
+ 8202 8692
= 8693 8225
= 8692 1
+ 5 8673
+ 8181 8696
+ 17 8678
+ 8203 8698
= 8699 8232
+ 17 8239
+ 8206 25
= 8701 8702
spec 7827 8184 7828
spec 8703 764 8704
refl 8697
law 8706
subst 8700 8696 8587 8705 8707
+ 17 8232
+ 8203 25
= 8709 8710
spec 7827 8181 7828
spec 8711 8673 8712
subst 8695 8697 8588 8708 8713
refl 8691
law 8715
subst 8694 8690 8588 8714 8716
+ 17 8225
+ 8202 25
= 8718 8719
spec 7827 8180 7828
spec 8720 8674 8721
subst 8689 8691 8589 8717 8722
refl 8685
law 8724
subst 8688 8684 8589 8723 8725
+ 17 8218
+ 930 25
= 8727 8728
spec 7827 64 7828
spec 8729 8675 8730
subst 8683 8685 8590 8726 8731
+ 764 8667
+ 5 8733
+ 2773 8670
+ 17 8735
= 8736 25
= 8735 1
+ 764 8666
+ 64 8739
+ 2773 8669
+ 930 8741
= 8742 8218
= 8741 1
+ 764 8360
+ 8180 8745
+ 2773 8362
+ 8202 8747
= 8748 8225
= 8747 1
+ 764 8184
+ 8181 8751
+ 2773 8206
+ 8203 8753
= 8754 8232
spec 8255 8184 8256
refl 8752
law 8757
subst 8755 8751 8673 8756 8758
+ 2773 8232
+ 8203 2793
= 8760 8761
+ 7413 8
+ 7413 1
+ 5 8764
= 8763 8765
all 8766
spec 34 764 1802
spec 8767 8181 8768
spec 8762 8184 8769
subst 8750 8752 8674 8759 8770
refl 8746
law 8772
subst 8749 8745 8674 8771 8773
+ 2773 8225
+ 8202 2793
= 8775 8776
spec 8767 8180 8768
spec 8777 8360 8778
subst 8744 8746 8675 8774 8779
refl 8740
law 8781
subst 8743 8739 8675 8780 8782
+ 2773 8218
+ 930 2793
= 8784 8785
spec 8767 64 8768
spec 8786 8666 8787
subst 8738 8740 8676 8783 8788
refl 8734
law 8790
subst 8737 8733 8676 8789 8791
+ 8592 1
+ 17 2793
= 8793 8794
spec 7487 764 7488
spec 8795 8667 8796
subst 8672 8734 8677 8792 8797
subst 8672 8677 8590 8732 8798
* 51 8242
* 8659 8242
+ 8800 8801
* 51 8592
* 8662 8592
+ 8803 8804
= 8805 1
+ 8242 8801
+ 8592 8804
= 8808 8793
= 8804 1
+ 8180 8184
+ 8546 8811
+ 8202 8206
+ 8548 8813
= 8814 1
+ 8181 8811
+ 64 8816
+ 8203 8813
+ 930 8818
= 8819 8218
+ 8203 8225
+ 8202 8232
= 8821 8822
+ 8292 1
+ 5 8824
= 8295 8825
all 8826
spec 34 8181 1802
spec 8827 8180 8828
spec 8823 8184 8829
refl 8817
law 8831
subst 8820 8816 8666 8830 8832
spec 8551 8811 8552
subst 8815 8817 8667 8833 8834
* 2348 8242
+ 8556 8836
* 5 8592
* 932 8592
+ 8838 8839
= 8840 1
+ 8546 8836
+ 8548 8839
= 8843 8549
= 8839 1
* 2348 5
* 2348 764
+ 8846 8847
* 932 17
* 932 2773
+ 8849 8850
= 8851 1
+ 8180 8847
+ 8202 8850
= 8854 8225
= 8850 1
* 127 764
* 1 8857
* 142 2773
* 5 8859
= 8860 59
= 8859 1
* 551 127
* 609 142
= 8864 2339
refl 8863
law 8866
subst 8865 551 764 2851 8867
= 1 8864
* 609 1
* 142 335
= 8870 8871
all 2356
spec 86 127 1802
spec 8873 17 8874
spec 8872 127 8875
subst 8869 8863 8857 8876 8867
subst 8862 8863 8415 8868 8877
subst 8862 8415 8183 8429 8878
refl 8858
law 8880
subst 8861 8857 8183 8879 8881
* 932 1
* 5 484
= 8883 8884
spec 85 127 2345
spec 8885 764 8886
subst 8856 8858 8184 8882 8887
refl 8853
law 8889
subst 8855 8847 8184 8888 8890
+ 1 8850
= 8851 8892
= 8849 1
* 1 163
* 5 161
= 8896 59
refl 8895
law 8898
subst 8897 163 937 3848 8899
spec 8885 5 8886
subst 8894 8895 8180 8900 8901
refl 8848
law 8903
subst 8893 8846 8180 8902 8904
subst 8852 8853 8811 8891 8905
* 932 25
+ 8849 8883
= 8907 8908
* 754 8
* 754 5
* 754 1
+ 8911 8912
= 8910 8913
all 8914
spec 74 2348 1802
spec 8915 5 8916
spec 8909 764 8917
subst 8845 8848 8811 8906 8918
refl 8842
law 8920
subst 8844 8836 8811 8919 8921
+ 1 8839
= 8840 8923
refl 8837
law 8925
subst 8924 8556 8546 8561 8926
subst 8841 8842 8812 8922 8927
* 8662 1
+ 59 8883
= 8929 8930
spec 79 2348 7660
spec 8931 8242 8932
subst 8810 8837 8812 8928 8933
subst 8810 8812 8667 8835 8934
refl 8807
law 8936
subst 8809 8801 8667 8935 8937
+ 1 8804
= 8805 8939
= 8803 1
+ 3987 2786
+ 3281 2788
= 8943 1
+ 5 2786
+ 17 2788
= 8946 25
refl 8945
law 8948
subst 8947 2786 764 2795 8949
= 8943 2799
refl 8942
law 8952
subst 8951 3987 5 3999 8953
subst 8944 8945 8242 8950 8954
* 51 25
+ 3281 55
= 8956 8957
* 51 8
+ 3987 55
= 8959 8960
all 8961
spec 74 51 1802
spec 8962 5 8963
spec 8958 764 8964
subst 8941 8942 8242 8955 8965
refl 8802
law 8967
subst 8940 8800 8242 8966 8968
subst 8806 8807 8668 8938 8969
* 8663 1
+ 55 8929
= 8971 8972
spec 2812 8659 2813
spec 8973 8242 8974
subst 8665 8802 8668 8970 8975
subst 8665 8668 8590 8799 8976
* 8660 1233
* 8663 610
= 8979 8971
refl 8978
law 8981
subst 8980 1233 8242 8568 8982
* 1 610
= 8177 8984
= 1418 1
+ 8659 51
+ 8662 51
= 8988 1
+ 51 2348
+ 1 8990
+ 5 279
+ 51 8
= 8992 8993
spec 34 1 1802
spec 33 51 8995
spec 8994 2348 8996
+ 2348 51
+ 1 8998
+ 932 51
+ 5 9000
= 9001 8
+ 932 1
+ 1 932
= 9003 9004
spec 15 2348 1802
spec 9005 51 9006
refl 8999
law 9008
subst 9002 8998 8990 9007 9009
+ 8662 1
+ 5 9003
= 9011 9012
spec 22 2348 7530
spec 9013 51 9014
subst 8989 8999 8991 9010 9015
subst 8989 8991 8660 8997 9016
s 8659
= 1 8988
+ 8659 0
s 9020
+ 8662 0
s 9022
= 9023 208
add0 8659
law 9025
refl 9021
law 9027
subst 9024 9020 8659 9026 9028
addS 8659 0
law 9030
subst 8989 9021 9018 9029 9031
refl 8987
law 9033
subst 9019 8987 9018 9032 9034
= 1418 208
= 589 1
* 3982 1
* 3984 5
= 9039 1
+ 55 335
+ 3987 482
= 9042 1
+ 1 335
+ 5 482
= 9045 8
spec 2849 1 2850
refl 9044
law 9048
subst 9046 335 2348 9047 9049
+ 1 482
= 9042 9051
refl 9041
law 9053
subst 9052 55 1 8112 9054
subst 9043 9044 8659 9050 9055
spec 4006 1 4007
subst 9040 9041 8659 9056 9057
= 589 64
refl 296
law 9060
subst 9059 291 3982 4035 9061
subst 9037 9038 8659 9058 9062
refl 1232
law 9064
subst 9036 296 8659 9063 9065
subst 8986 9018 8987 9035 9066
subst 8986 8987 8660 9017 9067
refl 1234
law 9069
subst 8985 1232 8660 9068 9070
subst 8658 8978 8661 8983 9071
subst 8658 8661 8590 8977 9072
refl 1235
law 9074
subst 8657 1234 8590 9073 9075
subst 8179 8591 8190 8656 9076
subst 8179 8190 1239 8586 9077
gen 9078
gen 9079
gen 9080
gen 9081
mp 1244 8176 9082
intro 9083
imp 313 6950
all 9085
imp 9086 89
all 9087
imp 9088 89
imp 219 9089
all 9090
spec 9090 1 1802
mp 107 9092 3155
intro 9093
imp 295 6950
all 9095
imp 9096 89
all 9097
imp 9098 89
imp 363 9099
imp 9090 9100
all 9101
= 7 0
imp 9103 89
all 9104
imp 9105 89
imp 9106 1222
all 9107
imp 9108 89
all 9109
imp 9110 89
imp 112 9111
ind 9090
* 6 127
s 9114
* 9115 1
* 1119 0
s 9117
= 9116 9118
imp 9119 89
all 9120
imp 9121 89
imp 9106 9122
all 9123
spec 9109 0 1802
spec 196 1 1802
imp 112 201
imp 5818 9127
imp 123 5858
imp 1683 9129
all 9130
spec 140 208 1802
spec 9131 0 9132
spec 9128 1 9133
mp 9106 9134 1802
mp 112 9135 5191
mp 195 9126 9136
intro 9137
dne 9138
intro 9139
gen 9140
mp 9124 9125 9141
intro 9142
intro 9143
mp 9112 9113 9144
spec 6510 5 6511
mp 117 9146 6513
mp 363 9147 1802
mp 219 1802 9148
= 7 582
imp 9150 89
all 9151
imp 9152 89
* 4178 17
s 9154
= 6960 9155
imp 9156 89
all 9157
imp 9158 89
imp 9153 9159
all 9160
imp 9161 89
all 9162
imp 9163 89
* 1180 5
= 9165 7163
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
all 9170
= 184 127
imp 9172 89
all 9173
imp 9174 89
* 1293 5
= 9176 7174
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 550 9183
imp 7102 9184
imp 5961 9185
imp 1027 9186
imp 5482 993
imp 283 9188
all 9189
* 1437 5
s 7206
= 9191 9192
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 363 9199
imp 6086 9200
imp 9190 9201
imp 1023 9202
all 9203
imp 1172 976
imp 283 9205
all 9206
* 5274 5
* 6175 1
s 9209
= 9208 9210
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
imp 363 9217
imp 702 9218
imp 9207 9219
imp 1749 9220
all 9221
all 9222
spec 1196 127 1802
spec 9223 17 9224
spec 9204 17 9225
spec 9187 5 9226
mp 668 9227 1802
mp 1175 9228 1802
mp 2423 9229 2470
mp 9175 9230 1802
= 7 584
imp 9232 89
all 9233
imp 9234 89
* 7295 17
s 9236
= 7327 9237
imp 9238 89
all 9239
imp 9240 89
imp 9235 9241
all 9242
imp 9243 89
all 9244
imp 9245 89
= 7 3366
imp 9247 89
all 9248
imp 9249 89
* 6259 1
* 6290 17
s 9252
= 9251 9253
imp 9254 89
all 9255
imp 9256 89
imp 9250 9257
all 9258
imp 9259 89
all 9260
imp 9261 89
* 142 9237
+ 9263 17
* 7295 9264
s 9265
= 7327 9266
imp 9267 89
all 9268
imp 9269 89
imp 9235 9270
all 9271
* 17 7163
+ 9273 1
spec 9260 9274 1802
* 5274 1
= 9276 5
imp 9277 89
all 9278
imp 9279 89
s 7403
* 7009 9281
* 127 9281
+ 9283 5
* 4178 9284
s 9285
= 1 9266
* 7295 1
s 9288
* 142 9289
+ 9290 1
* 7295 9291
s 9292
* 7297 9289
= 9293 9294
* 6290 1
s 9296
* 5 9297
+ 9298 1
* 6290 9299
s 9300
* 6290 5
s 9302
* 9303 9297
= 9301 9304
all 9305
spec 1207 4178 1802
spec 9306 127 9307
spec 9295 5 9308
refl 9286
law 9310
subst 9287 9286 9282 9309 9311
= 1 142
imp 9313 89
* 7297 9237
= 7327 9315
imp 9316 89
all 9317
imp 9318 89
* 6290 448
s 9320
= 9276 9321
imp 9322 89
all 9323
imp 9324 89
* 9321 5
= 9276 9326
imp 9327 89
all 9328
imp 9329 89
imp 9325 9330
= 7254 17
imp 9332 89
all 9333
imp 9334 89
= 7254 69
imp 9336 89
all 9337
imp 9338 89
imp 9335 9339
all 9340
* 208 740
s 9342
spec 806 9343 1802
spec 9341 7009 9344
spec 9331 9281 9345
= 9251 9321
imp 9347 89
all 9348
imp 9349 89
imp 7324 9350
spec 9351 1 1802
spec 225 1 1802
spec 224 142 9353
spec 382 1 1802
spec 381 142 9355
mp 9235 9356 1802
mp 5310 9354 9357
mp 9314 9358 1802
mp 618 9352 9359
mp 7331 9346 9360
mp 9319 1802 9361
intro 9362
* 6290 127
s 9364
* 9321 9365
= 9251 9366
imp 9367 89
all 9368
imp 9369 89
subst 3395 1 142 1802 3397
* 3366 972
s 9372
* 9373 1
= 9374 5
imp 9375 89
all 9376
imp 9377 89
* 9281 7009
= 1 9315
* 7297 1
* 1 7297
= 9381 9382
spec 66 7009 1802
spec 9383 9281 9384
refl 9282
law 9386
subst 9380 9282 9379 9385 9387
* 584 985
s 9389
* 9390 1
= 9391 9237
imp 9392 89
all 9393
imp 9394 89
= 9374 9365
imp 9396 89
all 9397
imp 9398 89
* 9365 5
= 9374 9400
imp 9401 89
all 9402
imp 9403 89
imp 9399 9404
* 3631 959
s 9406
* 9407 1
= 9408 17
imp 9409 89
all 9410
imp 9411 89
= 9408 69
imp 9413 89
all 9414
imp 9415 89
imp 9412 9416
all 9417
* 582 740
s 9419
spec 806 9420 1802
spec 9418 9281 9421
spec 9405 7009 9422
* 9420 17
= 9424 9281
spec 9393 17 1802
mp 9425 9426 1802
intro 9427
mp 9395 9423 9428
subst 9378 9379 9282 9388 9429
subst 9370 142 1 9371 9430
mp 9319 1802 9431
intro 9432
mp 9314 9363 9433
intro 9434
dne 9435
subst 9280 9282 9286 9312 9436
intro 9437
gen 9438
mp 9272 9275 9439
intro 9440
mp 9262 1802 9441
intro 9442
gen 9443
mp 9168 1802 9444
intro 9445
dne 9446
mp 9246 1802 9447
intro 9448
gen 9449
mp 9171 9231 9450
intro 9451
dne 9452
mp 9164 1802 9453
intro 9454
gen 9455
mp 9088 9149 9456
intro 9457
dne 9458
intro 9459
intro 9460
gen 9461
mp 9102 9145 9462
mp 9091 9094 9463
intro 9464
intro 9465
gen 9466
gen 9467
mp 1231 9084 9468
intro 9469
* 17 1707
+ 9471 5
* 127 9472
s 9473
= 9474 1
* 17 17
* 5 9476
* 1 9477
+ 2306 930
+ 9478 9479
+ 51 9480
s 551
* 9482 1707
= 1 9483
= 9483 1
+ 51 930
+ 51 2306
* 9486 9487
+ 51 764
* 9489 3837
= 9490 1
+ 9478 930
+ 9487 9492
* 5 8183
+ 9494 764
+ 3837 9495
= 9496 1
+ 2306 9492
+ 51 9498
+ 937 9495
+ 51 9500
= 9501 279
+ 9494 1
+ 937 9503
+ 937 1
+ 9494 9505
= 9504 9506
+ 759 8
+ 5 3841
= 9508 9509
all 9510
spec 34 2306 1802
spec 9511 9478 9512
spec 9507 930 9513
refl 9499
law 9515
subst 9502 9498 9480 9514 9516
+ 3837 1
+ 51 9505
= 9518 9519
+ 2808 1
= 9521 8993
all 9522
spec 23 51 1802
spec 9523 2306 9524
spec 9520 9492 9525
subst 9497 9499 9481 9517 9526
* 51 9487
* 930 9487
+ 9528 9529
* 51 3837
* 764 3837
+ 9531 9532
= 9533 1
+ 9487 9529
+ 3837 9532
= 9536 9518
= 9532 1
+ 930 9478
+ 764 1
+ 1 764
= 9540 9541
spec 15 930 1802
spec 9542 9478 9543
* 930 2306
+ 8487 9545
* 764 51
* 764 937
+ 9547 9548
= 9549 1
+ 930 9545
+ 764 9548
= 9552 9540
= 9548 1
* 1 9476
* 5 9555
* 5 8182
* 17 9557
= 9558 1
* 64 9476
spec 8495 9476 8496
* 59 9476
* 69 8182
* 1 8182
= 9563 9564
= 70 2306
spec 66 5 1802
spec 9566 1 9567
refl 9562
law 9569
subst 9565 59 64 9568 9570
= 1 9563
* 163 1
* 127 59
= 9573 9574
all 9575
spec 86 5 1802
spec 9576 1 9577
spec 84 9476 9578
subst 9572 9562 9556 9579 9570
subst 9559 9562 9560 9571 9580
subst 9559 9560 9478 9561 9581
* 17 2306
* 5 9583
* 127 937
* 17 9585
= 9586 70
= 9585 1
* 2306 17
* 937 1
* 5 335
= 9590 9591
spec 85 17 2345
spec 9592 17 9593
* 70 17
* 163 127
= 9596 2348
refl 9595
law 9598
subst 9597 70 2306 2371 9599
= 1 9596
spec 8426 1 8427
spec 9575 17 9602
subst 9601 9595 9583 9603 9599
subst 9588 9595 9589 9600 9604
subst 9588 9589 9555 9594 9605
refl 9584
law 9607
subst 9587 9583 9555 9606 9608
* 17 335
= 8513 9610
spec 9576 17 9577
spec 9611 2306 9612
subst 9554 9584 9556 9609 9613
subst 9554 9556 9478 9582 9614
refl 9551
law 9616
subst 9553 9545 9478 9615 9617
+ 1 9548
= 9549 9619
spec 53 930 1802
refl 9546
law 9622
subst 9620 8487 930 9621 9623
subst 9550 9551 9539 9618 9624
* 764 279
+ 9547 8513
= 9626 9627
* 2773 8
* 2773 5
+ 9630 8420
= 9629 9631
all 9632
spec 74 930 1802
spec 9633 51 9634
spec 9628 2306 9635
subst 9538 9546 9539 9625 9636
subst 9538 9539 9492 9544 9637
refl 9535
law 9639
subst 9537 9529 9492 9638 9640
+ 1 9532
= 9533 9642
= 9531 1
* 51 51
* 51 2306
+ 9645 9646
* 51 937
+ 9645 9648
= 9649 1
+ 51 9646
+ 51 9648
= 9652 279
spec 56 2306 1802
refl 9651
law 9655
subst 9653 9646 2306 9654 9656
+ 1 9648
= 9649 9658
spec 56 51 1802
refl 9647
law 9661
subst 9659 9645 51 9660 9662
subst 9650 9651 9487 9657 9663
* 51 279
+ 9645 55
= 9665 9666
spec 8962 51 8963
spec 9667 2306 9668
subst 9644 9647 9487 9664 9669
refl 9530
law 9671
subst 9643 9528 9487 9670 9672
subst 9534 9535 9493 9641 9673
* 9489 1
+ 55 8513
= 9675 9676
spec 2812 930 2813
spec 9677 9487 9678
subst 9491 9530 9493 9674 9679
subst 9491 9493 9481 9527 9680
* 9486 1198
* 9489 1707
= 9683 9675
= 1707 1
+ 2306 51
+ 1 937
= 9505 9687
spec 15 2306 1802
spec 9688 51 9689
s 2306
= 1 3840
= 3840 1
+ 2306 0
s 9694
= 3859 208
add0 2306
law 9697
refl 9695
law 9699
subst 9696 9694 2306 9698 9700
addS 2306 0
law 9702
subst 9693 9695 9691 9701 9703
refl 9686
law 9705
subst 9692 9686 9691 9704 9706
= 1707 208
refl 1198
law 9709
subst 9708 70 2306 2371 9710
subst 9685 9691 9686 9707 9711
subst 9685 9686 9487 9690 9712
refl 9682
law 9714
subst 9684 1198 9487 9713 9715
* 1 1707
= 9483 9717
= 9482 1
+ 930 51
spec 9542 51 9543
s 930
+ 764 51
= 1 9723
= 9723 1
+ 930 0
s 9726
+ 764 0
s 9728
= 9729 208
add0 930
law 9731
refl 9727
law 9733
subst 9730 9726 930 9732 9734
addS 930 0
law 9736
subst 9725 9727 9722 9735 9737
refl 9720
law 9739
subst 9724 9720 9722 9738 9740
= 9482 208
spec 2369 5 2370
refl 1203
law 9744
subst 9742 69 930 9743 9745
subst 9719 9722 9720 9741 9746
subst 9719 9720 9486 9721 9747
refl 1204
law 9749
subst 9718 1203 9486 9748 9750
subst 9485 9682 9488 9716 9751
subst 9485 9488 9481 9681 9752
subst 9484 1204 9481 9753 9750
+ 9480 51
+ 937 764
+ 9494 9756
+ 9757 51
= 9758 1
+ 51 9479
+ 9478 9760
+ 9494 279
+ 51 9503
= 9762 9763
* 17 8205
+ 9765 8
+ 9765 1
+ 5 9767
= 9766 9768
all 9769
spec 34 9478 1802
spec 9770 51 9771
spec 9764 9479 9772
+ 9479 51
+ 9478 9774
+ 9756 51
+ 9494 9776
= 9777 9503
= 9776 1
+ 2306 9486
+ 937 279
= 9781 9519
spec 9511 51 9512
spec 9782 930 9783
+ 2306 9720
+ 937 9723
= 9786 9505
refl 9785
law 9788
subst 9787 9720 9486 9721 9789
+ 9756 1
+ 937 9540
= 9791 9792
+ 759 5
+ 9794 1
= 9795 9508
all 9796
spec 23 2306 1802
spec 9797 930 9798
spec 9793 51 9799
subst 9779 9785 9780 9790 9800
subst 9779 9780 9760 9784 9801
refl 9775
law 9803
subst 9778 9774 9760 9802 9804
+ 9757 1
+ 9494 9791
= 9806 9807
+ 9765 5
+ 9809 1
= 9810 9766
all 9811
spec 23 9478 1802
spec 9812 9479 9813
spec 9808 51 9814
subst 9759 9775 9761 9805 9815
subst 9759 9761 9481 9773 9816
s 9480
= 1 9758
+ 9480 0
s 9820
+ 9757 0
s 9822
= 9823 208
add0 9480
law 9825
refl 9821
law 9827
subst 9824 9820 9480 9826 9828
addS 9480 0
law 9830
subst 9759 9821 9818 9829 9831
refl 9755
law 9833
subst 9819 9755 9818 9832 9834
= 9474 208
= 9473 1
* 1 930
+ 9838 5
+ 1 9839
* 17 9840
* 5 764
+ 9842 17
+ 5 9843
* 127 9844
= 9845 1
* 17 9839
+ 70 9847
* 127 9843
+ 163 9849
= 9850 1
+ 2306 9847
+ 937 9849
= 9853 9505
= 9849 1
* 17 9838
+ 9856 69
* 127 9842
+ 9858 551
= 9859 1
+ 9478 69
+ 9494 551
= 9862 9503
refl 9861
law 9864
subst 9863 69 930 9743 9865
+ 1 551
= 9859 9867
= 9858 1
* 17 930
* 1 9870
* 5 8857
= 9872 59
= 8857 1
* 930 17
spec 9611 17 9612
* 69 17
= 8863 2348
refl 9877
law 9879
subst 9878 69 930 9743 9880
= 1 8863
* 127 70
= 717 9883
spec 8426 5 8427
spec 9884 17 9885
subst 9882 9877 9870 9886 9880
subst 9874 9877 9875 9881 9887
subst 9874 9875 9477 9876 9888
refl 9871
law 9890
subst 9873 9870 9477 9889 9891
* 2306 930
spec 9592 930 9593
* 70 930
* 163 764
= 9896 8181
refl 9895
law 9898
subst 9897 70 2306 2371 9899
= 1 9896
spec 9575 930 9602
subst 9901 9895 9856 9902 9899
subst 9869 9895 9893 9900 9903
subst 9869 9893 9871 9894 9904
subst 9869 9871 9478 9892 9905
refl 9857
law 9907
subst 9868 9856 9478 9906 9908
subst 9860 9861 9492 9866 9909
+ 9842 1
* 127 9911
+ 9858 335
= 9912 9913
spec 8393 9838 8394
spec 9914 5 9915
subst 9855 9857 9492 9910 9916
refl 9852
law 9918
subst 9854 9847 9492 9917 9919
+ 1 9849
= 9850 9921
refl 9848
law 9923
subst 9922 70 2306 2371 9924
subst 9851 9852 9498 9920 9925
spec 8393 1 8394
spec 7596 9839 9927
subst 9846 9848 9498 9926 9928
subst 9846 9498 9480 9514 9929
= 9473 335
= 9472 1
+ 9839 1
+ 9843 5
= 9934 1
+ 9838 13
+ 9842 8
+ 5 9911
= 9937 9938
* 17 2773
+ 9940 8
+ 9940 1
+ 5 9942
= 9941 9943
all 9944
spec 34 9838 1802
spec 9945 1 9946
spec 9939 5 9947
+ 9838 8
+ 9842 18
= 9950 9911
refl 9949
law 9952
subst 9951 8 13 7785 9953
+ 9843 1
+ 9842 25
= 9955 9956
+ 9940 5
+ 9958 1
= 9959 9941
all 9960
spec 23 9838 1802
spec 9961 5 9962
spec 9957 1 9963
subst 9935 9949 9936 9954 9964
subst 9935 9936 9840 9948 9965
= 9472 13
= 9471 1
* 5 9487
* 17 3837
= 9970 1
+ 5 9838
spec 6923 9838 6924
* 5 2306
+ 7580 9974
* 17 937
+ 7583 9976
= 9977 1
+ 5 9974
+ 17 9976
= 9980 25
= 9976 1
* 64 17
spec 8495 17 8496
* 59 17
* 69 127
= 9986 2348
refl 9985
law 9988
subst 9987 59 64 9568 9989
= 1 9986
spec 84 17 9578
subst 9991 9985 9974 9992 9989
subst 9982 9985 9983 9990 9993
subst 9982 9983 9838 9984 9994
refl 9979
law 9996
subst 9981 9974 9838 9995 9997
+ 1 9976
= 9977 9999
refl 9975
law 10001
subst 10000 7580 5 7606 10002
subst 9978 9979 9972 9998 10003
spec 7613 2306 7614
subst 9971 9975 9972 10004 10005
subst 9971 9972 9839 9973 10006
= 9471 70
refl 1199
law 10009
subst 10008 1198 9487 9713 10010
subst 9968 9969 9839 10007 10011
refl 1200
law 10013
subst 9967 1199 9839 10012 10014
subst 9932 9933 9840 9966 10015
refl 1201
law 10017
subst 9931 1200 9840 10016 10018
subst 9837 9841 9480 9930 10019
refl 1202
law 10021
subst 9836 1201 9480 10020 10022
subst 9475 9818 9755 9835 10023
subst 9475 9755 9481 9817 10024
subst 9475 9481 1204 9754 10025
gen 10026
gen 10027
gen 10028
mp 1208 9470 10029
intro 10030
* 1510 5
* 9420 1
s 10033
= 10032 10034
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
= 58 448
imp 10042 89
all 10043
spec 5960 208 1802
spec 289 1 1802
mp 289 10045 10046
imp 1388 201
imp 672 10048
spec 9131 17 9132
spec 10049 127 10050
+ 208 5
= 10052 17
spec 311 5 1802
+ 6 17
= 10055 1
+ 51 13
+ 183 5
= 1 10058
= 10058 1
+ 3220 5
= 10061 1
+ 51 18
= 10063 279
refl 8993
law 10065
subst 10064 8 13 7785 10066
+ 3220 1
+ 51 25
= 10068 10069
spec 9523 5 9524
spec 10070 1 10071
subst 10062 8993 10057 10067 10072
= 10058 13
= 183 1
+ 5 51
spec 6923 51 6924
= 1 3232
= 3232 1
+ 5 0
s 10080
+ 17 0
s 10082
= 10083 208
add0 5
law 10085
refl 10081
law 10087
subst 10084 10080 5 10086 10088
addS 5 0
law 10090
subst 10079 10081 6 10089 10091
refl 10076
law 10093
subst 10078 10076 6 10092 10094
subst 10075 10076 2808 10077 10095
refl 7
law 10097
subst 10074 6 2808 10096 10098
subst 10060 9521 10057 10073 10099
subst 10059 7 10057 10100 10098
+ 279 5
spec 9523 1 9524
spec 9522 5 10103
= 10055 42
= 6 1
spec 15 1 1802
spec 14 51 10107
= 1 10076
= 10076 1
+ 1 0
s 10111
= 10081 208
add0 1
law 10114
refl 10112
law 10116
subst 10113 10111 1 10115 10117
addS 1 0
law 10119
subst 10110 10112 208 10118 10120
refl 3846
law 10122
subst 10109 3846 208 10121 10123
subst 10106 3846 279 10108 10124
refl 10052
law 10126
subst 10105 208 279 10125 10127
subst 10056 10102 10057 10104 10128
subst 10056 10057 7 10101 10129
subst 10056 7 17 1802 10130
mp 10053 10054 10131
intro 10132
mp 313 10051 10133
mp 3118 10134 1802
mp 550 10047 10135
* 4131 5
s 9391
= 10137 10138
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
* 1510 1
* 1509 1509
* 1509 10147
s 10148
= 10146 10149
imp 10150 89
all 10151
= 279 1509
imp 10153 89
all 10154
imp 10155 89
spec 1160 1176 1802
= 279 589
imp 10158 89
all 10159
imp 10160 89
imp 283 10161
imp 7110 10162
spec 1098 183 1802
spec 10163 448 10164
mp 7106 10165 7141
mp 1023 10166 1802
mp 10156 10157 10167
* 4163 5
s 9374
= 10169 10170
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
* 582 4130
* 3774 10178
+ 10179 5
* 4131 10180
= 10181 10138
imp 10182 89
all 10183
imp 10184 89
* 291 1509
* 3803 10186
+ 10187 1
spec 10175 10188 1802
* 1510 10188
* 9420 10187
s 10191
= 10190 10192
spec 10183 10187 1802
= 10181 1
* 1510 10187
+ 10196 10146
* 4131 10179
+ 10198 10137
= 10199 1
+ 10196 10149
* 4130 4130
* 4130 10202
s 10203
+ 10198 10204
= 10205 1
* 1292 10187
s 10207
+ 10196 10208
* 4109 10179
s 10210
+ 10198 10211
= 10212 1
+ 1510 1292
* 10214 10187
s 10215
+ 4131 4109
* 10217 10179
s 10218
* 1 10179
s 10220
= 10219 10221
= 1 9390
= 9390 1
+ 291 183
* 10225 740
s 10226
+ 582 291
* 10228 985
s 10229
= 10230 1
+ 1509 1292
s 10232
= 1 10217
+ 4131 1
+ 4130 1
s 10236
= 10235 10237
spec 11 1509 1802
spec 10238 1292 10239
refl 10214
law 10241
subst 10234 10214 10233 10240 10242
= 10230 208
* 10228 1
+ 592 296
= 10245 10246
* 3492 1
+ 6725 59
= 10248 10249
all 10250
spec 80 291 1802
spec 10251 183 10252
spec 10247 740 10253
refl 10227
law 10255
subst 10244 10226 10232 10254 10256
subst 10231 10233 10214 10243 10257
s 2183
= 9390 10259
+ 291 17
s 10261
= 1 10228
addS 291 17
law 10264
refl 10225
law 10266
subst 10263 10225 10262 10265 10267
= 584 208
+ 582 127
= 1 10270
refl 10261
law 10272
subst 10271 10261 142 1802 10273
refl 582
law 10275
subst 10269 142 10261 10274 10276
subst 7751 10262 10225 10268 10277
refl 9420
law 10279
subst 10260 582 10225 10278 10280
subst 10224 10227 10214 10258 10281
subst 10223 9420 10214 10282 10280
refl 10216
law 10284
subst 10222 10214 9420 10283 10285
+ 10196 10207
s 10287
+ 10198 10210
s 10289
= 10290 208
= 1 10218
* 10217 1
* 4131 1
* 4109 1
+ 10294 10295
= 10293 10296
+ 4163 5
* 10298 1
* 4163 1
+ 10300 59
= 10299 10301
all 10302
spec 80 1510 1802
spec 10303 1292 10304
spec 10297 10187 10305
refl 10215
law 10307
subst 10292 10215 10287 10306 10308
refl 10288
law 10310
subst 10291 10287 10215 10309 10311
addS 10196 10207
law 10313
subst 10213 10288 10216 10312 10314
subst 10213 10216 10192 10286 10315
+ 10198 208
= 10205 10317
= 1 10210
= 10210 1
* 183 3803
* 740 10186
* 10321 10322
* 985 10178
* 1 10324
= 10325 10203
* 291 3774
= 1 10327
= 10327 1
* 183 5
* 291 10330
* 291 17
* 582 10332
= 10333 592
refl 10331
law 10335
subst 10334 10330 740 1802 10336
+ 9842 937
+ 930 10338
+ 5 10339
= 1 10333
= 10333 1
+ 5 930
* 3982 10343
* 3984 8185
= 10345 1
+ 10343 10338
+ 8185 1
+ 17 9540
= 10348 10349
spec 7487 930 7488
spec 10350 10338 10351
* 51 10343
* 127 10343
+ 10353 10354
* 51 8185
* 142 8185
+ 10356 10357
= 10358 1
+ 10343 10354
+ 8185 10357
= 10361 10348
= 10357 1
+ 937 9842
spec 3843 9842 3844
* 127 930
+ 163 10366
* 142 764
+ 161 10368
= 10369 1
+ 937 10366
+ 759 10368
= 10372 3841
= 10368 1
* 5 551
* 17 609
= 10376 70
refl 10375
law 10378
subst 10377 551 764 2851 10379
* 937 17
* 759 1
* 17 484
= 10382 10383
spec 9576 127 9577
spec 10384 17 10385
* 163 17
* 161 127
= 10388 2348
refl 10387
law 10390
subst 10389 163 937 3848 10391
= 1 10388
* 161 1
= 10394 2044
spec 8873 5 8874
spec 10395 17 10396
subst 10393 10387 10366 10397 10391
subst 10374 10387 10381 10392 10398
subst 10374 10381 10375 10386 10399
subst 10374 10375 9842 10380 10400
refl 10371
law 10402
subst 10373 10366 9842 10401 10403
+ 1 10368
= 10369 10405
refl 10367
law 10407
subst 10406 163 937 3848 10408
subst 10370 10371 10364 10404 10409
* 142 25
+ 161 484
= 10411 10412
* 448 8
+ 449 451
= 10414 10415
all 10416
spec 74 127 1802
spec 10417 5 10418
spec 10413 930 10419
subst 10363 10367 10364 10410 10420
subst 10363 10364 10338 10365 10421
refl 10360
law 10423
subst 10362 10354 10338 10422 10424
+ 1 10357
= 10358 10426
= 10356 1
* 51 930
+ 3987 10429
+ 3281 2786
= 10431 1
+ 5 10429
+ 17 2786
= 10434 25
spec 56 930 1802
refl 10433
law 10437
subst 10435 10429 930 10436 10438
+ 1 2786
= 10431 10440
refl 10430
law 10442
subst 10441 3987 5 3999 10443
subst 10432 10433 10343 10439 10444
spec 8958 930 8964
subst 10428 10430 10343 10445 10446
refl 10355
law 10448
subst 10427 10353 10343 10447 10449
subst 10359 10360 10347 10425 10450
spec 4006 10343 4007
subst 10346 10355 10347 10451 10452
subst 10346 10347 10340 10352 10453
* 3982 10330
* 3984 10332
= 10456 4004
= 10332 1
* 3220 5
* 3982 17
= 10460 1
+ 3987 69
+ 3281 551
= 10463 1
+ 5 69
+ 17 551
= 10466 25
refl 10465
law 10468
subst 10467 69 930 9743 10469
= 10463 9867
refl 10462
law 10472
subst 10471 3987 5 3999 10473
subst 10464 10465 10343 10470 10474
= 9038 9041
spec 2812 17 2813
spec 10476 5 10477
subst 10461 10462 10343 10475 10478
= 10332 2306
= 291 1
= 1 3234
= 3234 1
= 4020 208
add0 17
law 10485
refl 10083
law 10487
subst 10484 10082 17 10486 10488
addS 17 0
law 10490
subst 10483 10083 183 10489 10491
refl 3232
law 10493
subst 10482 3232 183 10492 10494
subst 10481 3232 3220 3240 10495
refl 10330
law 10497
subst 10480 183 3220 10496 10498
subst 10458 10459 10343 10479 10499
refl 10455
law 10501
subst 10457 10330 10343 10500 10502
* 1 10332
= 10333 10504
subst 10505 291 3982 4035 10336
subst 10342 10455 10344 10503 10506
subst 10342 10344 10340 10454 10507
subst 10341 10331 10340 10508 10336
* 3220 3979
+ 17 759
* 3982 10511
= 10512 1
+ 930 9842
+ 3979 10514
+ 764 9940
+ 10511 10516
= 10517 1
+ 937 10514
+ 5 10519
+ 759 10516
+ 17 10521
= 10522 25
= 10521 1
+ 930 10364
+ 759 9940
+ 764 10526
= 10527 9540
refl 10525
law 10529
subst 10528 10364 10338 10365 10530
+ 759 9540
+ 764 3841
= 10532 10533
+ 2940 8
+ 2940 1
+ 5 10536
= 10535 10537
all 10538
spec 34 937 1802
spec 10539 930 10540
spec 10534 9842 10541
subst 10524 10525 10339 10531 10542
refl 10520
law 10544
subst 10523 10519 10339 10543 10545
+ 10511 1
+ 17 3841
= 10547 10548
spec 7487 937 7488
spec 10549 10514 10550
subst 10518 10520 10340 10546 10551
* 51 3979
* 17 3979
+ 10553 10554
* 51 10511
* 127 10511
+ 10556 10557
= 10558 1
+ 3979 10554
+ 10511 10557
= 10561 10547
= 10557 1
+ 69 9976
* 127 759
+ 551 10565
= 10566 1
+ 930 9976
+ 764 10565
= 10569 9540
= 10565 1
* 930 127
spec 9611 127 9612
* 551 142
= 10574 2339
refl 9986
law 10576
subst 10575 69 930 9743 10577
= 1 10574
spec 9884 127 9885
subst 10579 9986 9976 10580 10577
subst 10571 9986 10572 10578 10581
subst 10571 10572 9842 10573 10582
refl 10568
law 10584
subst 10570 9976 9842 10583 10585
+ 1 10565
= 10566 10587
refl 10564
law 10589
subst 10588 69 930 9743 10590
subst 10567 10568 10514 10586 10591
* 127 25
+ 551 335
= 10593 10594
spec 8393 5 8394
spec 10595 937 10596
subst 10563 10564 10514 10592 10597
refl 10560
law 10599
subst 10562 10554 10514 10598 10600
+ 1 10557
= 10558 10602
= 10556 1
+ 3987 9648
* 51 759
+ 3281 10606
= 10607 1
+ 5 9648
+ 17 10606
= 10610 25
spec 56 937 1802
refl 10609
law 10613
subst 10611 9648 937 10612 10614
+ 1 10606
= 10607 10616
refl 10605
law 10618
subst 10617 3987 5 3999 10619
subst 10608 10609 3979 10615 10620
spec 8958 937 8964
subst 10604 10605 3979 10621 10622
refl 10555
law 10624
subst 10603 10553 3979 10623 10625
subst 10559 10560 10515 10601 10626
spec 10476 3979 10477
subst 10513 10555 10515 10627 10628
subst 10513 10515 10340 10552 10629
* 3220 3803
* 3982 3774
= 10632 9038
refl 10631
law 10634
subst 10633 3803 3979 4039 10635
* 1 3774
= 10327 10637
refl 10321
law 10639
subst 10638 183 3220 10496 10640
subst 10329 10631 10510 10636 10641
subst 10329 10510 10340 10630 10642
subst 10329 10340 10331 10509 10643
subst 10329 10331 1509 10337 10644
subst 10328 10321 1509 10645 10640
* 4130 1
= 10647 10203
= 1 10324
= 10324 1
* 740 291
* 10651 1509
* 985 582
* 10653 4130
* 1 4130
= 10654 10655
spec 2218 291 2219
refl 10652
law 10658
subst 10656 10651 1509 10657 10659
= 1 10654
* 10653 1
* 985 592
= 10662 10663
spec 2087 291 2088
spec 10664 1509 10665
subst 10661 10652 10322 10666 10659
subst 10650 10652 10147 10660 10667
refl 10322
law 10669
subst 10649 10322 10147 10668 10670
refl 10148
law 10672
subst 10648 10147 10322 10671 10673
subst 10326 1509 10321 10646 10674
* 3774 1
* 4109 10676
* 10327 2104
= 10677 10678
* 7223 59
* 589 2081
= 10680 10681
all 10682
* 6721 59
* 5254 70
= 10684 10685
all 10686
all 10687
spec 1167 183 1802
spec 10688 740 10689
spec 10683 3803 10690
spec 10679 10186 10691
subst 10320 10323 10148 10675 10692
refl 10207
law 10694
subst 10319 10207 10148 10693 10695
refl 10201
law 10697
subst 10318 10148 10207 10696 10698
subst 10206 10209 10192 10316 10699
+ 10198 1
= 10199 10701
refl 10197
law 10703
subst 10702 10146 10149 1802 10704
subst 10200 10201 10192 10700 10705
+ 10179 1
* 4131 10707
+ 10198 10294
= 10708 10709
* 4163 8
+ 10169 10300
= 10711 10712
all 10713
spec 74 1510 1802
spec 10714 10187 10715
spec 10710 1 10716
subst 10195 10197 10192 10706 10717
mp 10193 10194 10718
intro 10719
mp 10185 10189 10720
intro 10721
mp 10177 1802 10722
intro 10723
gen 10724
mp 10152 10168 10725
intro 10726
dne 10727
mp 10145 1802 10728
intro 10729
gen 10730
mp 10044 10136 10731
intro 10732
dne 10733
mp 10041 1802 10734
intro 10735
gen 10736
mp 362 1802 10737
intro 10738
dne 10739
intro 10740
intro 10741
intro 10742
intro 10743
gen 10744
gen 10745
gen 10746
gen 10747
mp 1197 10031 10748
intro 10749
* 609 69
= 10751 1
* 127 83
* 127 69
* 142 10754
= 10755 1
* 127 8494
* 161 163
= 1 10758
spec 10395 70 10396
refl 1163
law 10761
subst 10759 1163 10757 10760 10762
= 10755 484
= 10754 1
* 17 163
= 1 10766
= 10766 1
= 10766 70
refl 8494
law 10770
subst 10769 70 2306 2371 10771
subst 10768 9974 9838 9995 10772
subst 10767 8494 9838 10773 10771
* 17 64
= 10366 1
* 1 69
= 10375 59
refl 10777
law 10779
subst 10778 69 930 9743 10780
* 2306 5
spec 9592 5 9593
* 70 5
= 10387 2306
refl 10784
law 10786
subst 10785 70 2306 2371 10787
= 1 10387
spec 9575 5 9602
subst 10789 10784 10775 10790 10787
subst 10776 10784 10782 10788 10791
subst 10776 10782 10777 10783 10792
subst 10776 10777 9838 10781 10793
= 10754 335
refl 83
law 10796
subst 10795 59 64 9568 10797
subst 10765 10775 9838 10794 10798
subst 10765 9838 8494 10774 10799
refl 10753
law 10801
subst 10764 83 8494 10800 10802
subst 10756 10757 1163 10763 10803
spec 8872 59 8875
subst 10752 10753 1163 10804 10805
gen 10806
gen 10807
gen 10808
gen 10809
mp 1168 10750 10810
intro 10811
spec 284 1 1802
mp 283 10813 1802
* 183 1
* 17 9476
s 10816
= 10815 10817
imp 10818 89
all 10819
imp 10820 89
s 59
* 6 10822
= 10823 1155
spec 10819 10822 1802
s 64
* 208 10826
* 1 1
* 1 10828
s 10829
= 10827 10830
subst 354 5 208 1802 2318
s 6
* 6 5
s 10834
* 10833 10835
= 10836 1
+ 10828 10829
+ 10828 10838
+ 10828 10839
+ 1 10840
+ 1 10841
+ 1 10842
+ 51 10843
+ 51 10844
* 208 208
* 208 10846
s 10847
* 6 6
* 6 10849
s 10850
= 1 10851
= 10851 1
+ 10844 51
+ 1153 1154
+ 1153 10855
+ 1153 10856
+ 5 10857
+ 5 10858
+ 5 10859
+ 51 10860
+ 10861 51
= 10862 1
+ 10843 51
+ 51 10864
+ 10860 51
+ 51 10866
= 10867 279
= 10866 1
+ 51 10842
+ 1 10870
spec 8994 10842 8996
+ 10842 51
+ 1 10873
+ 10859 51
+ 5 10875
= 10876 8
= 10875 1
+ 51 10841
+ 1 10879
spec 8994 10841 8996
+ 10841 51
+ 1 10882
+ 10858 51
+ 5 10884
= 10885 8
= 10884 1
+ 51 10840
+ 1 10888
spec 8994 10840 8996
+ 10840 51
+ 1 10891
+ 10857 51
+ 5 10893
= 10894 8
= 10893 1
+ 51 10839
+ 10828 10897
+ 1153 279
+ 1153 1
+ 51 10900
= 10899 10901
+ 9476 8
+ 9476 1
+ 5 10904
= 10903 10905
all 10906
spec 34 10828 1802
spec 10907 51 10908
spec 10902 10839 10909
+ 10839 51
+ 10828 10911
+ 10856 51
+ 1153 10913
= 10914 10900
= 10913 1
+ 51 10838
+ 10828 10917
spec 10902 10838 10909
+ 10838 51
+ 10828 10920
+ 10855 51
+ 1153 10922
= 10923 10900
= 10922 1
+ 51 10829
+ 10828 10926
spec 10902 10829 10909
+ 10829 51
+ 10828 10929
+ 1154 51
+ 1153 10931
= 10932 10900
+ 1154 1
+ 1 1154
= 10934 10935
spec 15 10829 1802
spec 10936 51 10937
refl 10930
law 10939
subst 10933 10929 10926 10938 10940
+ 10855 1
+ 1153 10934
= 10942 10943
+ 9476 5
+ 10945 1
= 10946 10903
all 10947
spec 23 10828 1802
spec 10948 10829 10949
spec 10944 51 10950
subst 10925 10930 10927 10941 10951
subst 10925 10927 10917 10928 10952
refl 10921
law 10954
subst 10924 10920 10917 10953 10955
+ 10856 1
+ 1153 10942
= 10957 10958
spec 10948 10838 10949
spec 10959 51 10960
subst 10916 10921 10918 10956 10961
subst 10916 10918 10897 10919 10962
refl 10912
law 10964
subst 10915 10911 10897 10963 10965
+ 10857 1
+ 1153 10957
= 10967 10968
spec 10948 10839 10949
spec 10969 51 10970
subst 10896 10912 10898 10966 10971
subst 10896 10898 10888 10910 10972
refl 10892
law 10974
subst 10895 10891 10888 10973 10975
+ 10858 1
+ 5 10967
= 10977 10978
spec 22 10840 7530
spec 10979 51 10980
subst 10887 10892 10889 10976 10981
subst 10887 10889 10879 10890 10982
refl 10883
law 10984
subst 10886 10882 10879 10983 10985
+ 10859 1
+ 5 10977
= 10987 10988
spec 22 10841 7530
spec 10989 51 10990
subst 10878 10883 10880 10986 10991
subst 10878 10880 10870 10881 10992
refl 10874
law 10994
subst 10877 10873 10870 10993 10995
+ 10860 1
+ 5 10987
= 10997 10998
spec 22 10842 7530
spec 10999 51 11000
subst 10869 10874 10871 10996 11001
subst 10869 10871 10844 10872 11002
refl 10865
law 11004
subst 10868 10864 10844 11003 11005
+ 10861 1
+ 51 10997
= 11007 11008
spec 9523 10843 9524
spec 11009 51 11010
subst 10863 10865 10845 11006 11011
s 10844
= 1 10862
+ 10844 0
s 11015
+ 10861 0
s 11017
= 11018 208
add0 10844
law 11020
refl 11016
law 11022
subst 11019 11015 10844 11021 11023
addS 10844 0
law 11025
subst 10863 11016 11013 11024 11026
refl 10854
law 11028
subst 11014 10854 11013 11027 11029
= 10851 208
= 10850 1
+ 1 10828
+ 1 11033
+ 51 11034
* 279 11035
+ 5 1153
+ 5 11037
+ 51 11038
* 2808 11039
= 11040 1
+ 1 10839
+ 11035 11042
+ 5 10856
+ 11039 11044
= 11045 1
+ 11034 11042
+ 51 11047
+ 11038 11044
+ 51 11049
= 11050 279
= 11049 1
+ 11033 11042
+ 1 11053
+ 11037 11044
+ 5 11055
= 11056 8
= 11055 1
+ 10828 11042
+ 1 11059
+ 1153 11044
+ 5 11061
= 11062 8
+ 1153 8
+ 5 10900
= 11064 11065
spec 10907 1 10908
spec 11066 10839 11067
refl 11060
law 11069
subst 11063 11059 10841 11068 11070
+ 11037 1
= 11072 11065
spec 22 10828 7530
spec 11073 11042 11074
subst 11058 11060 10842 11071 11075
refl 11054
law 11077
subst 11057 11053 10842 11076 11078
+ 11038 1
+ 5 11072
= 11080 11081
spec 22 11033 7530
spec 11082 11042 11083
subst 11052 11054 10843 11079 11084
refl 11048
law 11086
subst 11051 11047 10843 11085 11087
+ 11039 1
+ 51 11080
= 11089 11090
spec 9523 11034 9524
spec 11091 11042 11092
subst 11046 11048 10844 11088 11093
* 51 11035
* 1 11035
+ 11095 11096
* 51 11039
* 5 11039
+ 11098 11099
= 11100 1
+ 11035 11096
+ 11039 11099
= 11103 11089
= 11099 1
* 1 11034
+ 52 11106
* 5 11038
+ 7580 11108
= 11109 1
+ 1 11106
+ 5 11108
= 11112 8
= 11108 1
* 1 11033
+ 10828 11115
* 5 11037
+ 1153 11117
= 11118 10900
* 5 8
+ 1153 59
= 11120 11121
spec 73 1 7634
spec 11122 10828 11123
refl 11116
law 11125
subst 11119 11115 10838 11124 11126
spec 11122 11033 11123
subst 11114 11116 10839 11127 11128
refl 11111
law 11130
subst 11113 11106 10839 11129 11131
+ 1 11108
= 11109 11133
refl 11107
law 11135
subst 11134 52 1 7642 11136
subst 11110 11111 11042 11132 11137
spec 7649 11034 7650
subst 11105 11107 11042 11138 11139
refl 11102
law 11141
subst 11104 11096 11042 11140 11142
+ 1 11099
= 11100 11144
= 11098 1
* 51 11034
+ 9645 11147
* 51 11038
+ 9645 11149
= 11150 1
+ 51 11147
+ 51 11149
= 11153 279
= 11149 1
* 51 11033
+ 55 11156
* 51 11037
+ 3987 11158
= 11159 1
+ 1 11156
+ 5 11158
= 11162 8
= 11158 1
* 51 10828
+ 55 11165
* 51 1153
+ 3987 11167
= 11168 1
+ 1 11165
+ 5 11167
= 11171 8
spec 56 10828 1802
refl 11170
law 11174
subst 11172 11165 10828 11173 11175
+ 1 11167
= 11168 11177
refl 11166
law 11179
subst 11178 55 1 8112 11180
subst 11169 11170 11033 11176 11181
spec 8962 1 8963
spec 8961 10828 11183
subst 11164 11166 11033 11182 11184
refl 11161
law 11186
subst 11163 11156 11033 11185 11187
+ 1 11158
= 11159 11189
refl 11157
law 11191
subst 11190 55 1 8112 11192
subst 11160 11161 11034 11188 11193
spec 8961 11033 11183
subst 11155 11157 11034 11194 11195
refl 11152
law 11197
subst 11154 11147 11034 11196 11198
+ 1 11149
= 11150 11200
refl 11148
law 11202
subst 11201 9645 51 9660 11203
subst 11151 11152 11035 11199 11204
spec 9667 11034 9668
subst 11146 11148 11035 11205 11206
refl 11097
law 11208
subst 11145 11095 11035 11207 11209
subst 11101 11102 11043 11143 11210
spec 2812 1 2813
spec 2811 11035 11212
subst 11041 11097 11043 11211 11213
subst 11041 11043 10844 11094 11214
* 279 10846
* 2808 10849
= 11217 2809
= 10849 1
* 279 279
* 2808 2808
= 11221 1
+ 279 11033
spec 9522 11033 10103
* 1 279
+ 9665 11225
* 51 2808
* 5 2808
+ 11227 11228
= 11229 1
+ 279 11225
+ 2808 11228
= 11232 9521
= 11228 1
+ 52 10828
+ 7580 1153
+ 1 1153
= 11236 11237
refl 11235
law 11239
subst 11238 52 1 7642 11240
spec 7649 1 7650
subst 11234 11235 11033 11241 11242
refl 11231
law 11244
subst 11233 11225 11033 11243 11245
+ 1 11228
= 11229 11247
= 11227 1
+ 9645 3987
= 11250 1
+ 51 55
+ 51 3987
= 11253 279
refl 11252
law 11255
subst 11254 55 1 8112 11256
+ 1 3987
= 11250 11258
refl 9666
law 11260
subst 11259 9645 51 9660 11261
subst 11251 11252 279 11257 11262
spec 9667 1 9668
subst 11249 9666 279 11263 11264
refl 11226
law 11266
subst 11248 9665 279 11265 11267
subst 11230 11231 11223 11246 11268
spec 2811 279 11212
subst 11222 11226 11223 11269 11270
subst 11222 11223 11035 11224 11271
* 279 208
* 2808 6
= 11274 2809
refl 11273
law 11276
subst 11275 208 279 10125 11277
* 1 6
= 10849 11279
refl 10846
law 11281
subst 11280 208 279 10125 11282
subst 11219 11273 11220 11278 11283
subst 11219 11220 11035 11272 11284
refl 11216
law 11286
subst 11218 10846 11035 11285 11287
* 1 10849
= 10850 11289
refl 10847
law 11291
subst 11290 208 279 10125 11292
subst 11032 11216 11036 11288 11293
subst 11032 11036 10844 11215 11294
refl 10848
law 11296
subst 11031 10847 10844 11295 11297
subst 10853 11013 10854 11030 11298
subst 10853 10854 10845 11012 11299
subst 10852 10848 10845 11300 11297
+ 51 279
+ 51 11033
* 11302 11303
+ 51 2808
+ 51 11037
* 11305 11306
= 11307 1
+ 1 11042
+ 51 11309
+ 11303 11310
+ 5 11044
+ 51 11312
+ 11306 11313
= 11314 1
+ 11033 11310
+ 51 11316
+ 11037 11313
+ 51 11318
= 11319 279
= 11318 1
+ 10828 11310
+ 1 11322
+ 1153 11313
+ 5 11324
= 11325 8
= 11324 1
+ 10828 11309
+ 51 11328
+ 1153 11312
+ 51 11330
= 11331 279
= 11330 1
spec 11066 11042 11067
subst 11333 11060 10842 11071 11334
refl 11329
law 11336
subst 11332 11328 10842 11335 11337
spec 10902 11309 10909
subst 11327 11329 10870 11338 11339
refl 11323
law 11341
subst 11326 11322 10870 11340 11342
spec 11073 11310 11074
subst 11321 11323 10871 11343 11344
subst 11321 10871 10844 10872 11345
refl 11317
law 11347
subst 11320 11316 10844 11346 11348
+ 11306 1
+ 51 11072
= 11350 11351
spec 9523 11033 9524
spec 11352 11310 11353
subst 11315 11317 10845 11349 11354
* 51 11303
* 279 11303
+ 11356 11357
* 51 11306
* 2808 11306
+ 11359 11360
= 11361 1
+ 11303 11357
+ 11306 11360
= 11364 11350
= 11360 1
+ 1 10838
+ 11303 11367
+ 5 10855
+ 11306 11369
= 11370 1
+ 11033 11367
+ 51 11372
+ 11037 11369
+ 51 11374
= 11375 279
= 11374 1
+ 10828 11367
+ 1 11378
+ 1153 11369
+ 5 11380
= 11381 8
spec 11066 10838 11067
refl 11379
law 11384
subst 11382 11378 11042 11383 11385
spec 11073 11367 11074
subst 11377 11379 11309 11386 11387
refl 11373
law 11389
subst 11376 11372 11309 11388 11390
spec 11352 11367 11353
subst 11371 11373 11310 11391 11392
* 1 11303
+ 11356 11394
* 5 11306
+ 11359 11396
= 11397 1
+ 11303 11394
+ 11306 11396
= 11400 11350
= 11396 1
+ 52 11115
+ 7580 11117
= 11404 1
+ 1 11115
+ 5 11117
= 11407 8
refl 11406
law 11409
subst 11408 11115 10838 11124 11410
+ 1 11117
= 11404 11412
refl 11403
law 11414
subst 11413 52 1 7642 11415
subst 11405 11406 11367 11411 11416
spec 7649 11033 7650
subst 11402 11403 11367 11417 11418
refl 11399
law 11420
subst 11401 11394 11367 11419 11421
+ 1 11396
= 11397 11423
= 11359 1
+ 9645 11156
+ 9645 11158
= 11427 1
+ 51 11156
+ 51 11158
= 11430 279
refl 11429
law 11432
subst 11431 11156 11033 11185 11433
= 11427 11189
refl 11426
law 11436
subst 11435 9645 51 9660 11437
subst 11428 11429 11303 11434 11438
spec 9667 11033 9668
subst 11425 11426 11303 11439 11440
refl 11395
law 11442
subst 11424 11356 11303 11441 11443
subst 11398 11399 11368 11422 11444
spec 2811 11303 11212
subst 11366 11395 11368 11445 11446
subst 11366 11368 11310 11393 11447
refl 11363
law 11449
subst 11365 11357 11310 11448 11450
+ 1 11360
= 11361 11452
refl 11358
law 11454
subst 11453 11356 11303 11441 11455
subst 11362 11363 11311 11451 11456
* 11305 1
+ 55 2809
= 11458 11459
spec 2812 279 2813
spec 11460 11303 11461
subst 11308 11358 11311 11457 11462
subst 11308 11311 10845 11355 11463
* 208 1
s 11465
* 11302 11466
* 11305 10835
= 11468 11458
= 10835 1
+ 11033 51
+ 11037 51
= 11472 1
+ 51 10828
+ 1 11474
spec 8994 10828 8996
+ 10828 51
+ 1 11477
+ 1153 51
+ 5 11479
= 11480 8
= 10900 11237
spec 15 10828 1802
spec 11482 51 11483
refl 11478
law 11485
subst 11481 11477 11474 11484 11486
spec 11073 51 11074
subst 11473 11478 11475 11487 11488
subst 11473 11475 11303 11476 11489
s 11033
= 1 11472
+ 11033 0
s 11493
+ 11037 0
s 11495
= 11496 208
add0 11033
law 11498
refl 11494
law 11500
subst 11497 11493 11033 11499 11501
addS 11033 0
law 11503
subst 11473 11494 11491 11502 11504
refl 11471
law 11506
subst 11492 11471 11491 11505 11507
= 10835 208
= 10834 1
* 279 1
* 2808 5
= 11512 1
+ 55 10828
+ 3987 1153
= 11515 11237
refl 11514
law 11517
subst 11516 55 1 8112 11518
spec 2811 1 11212
subst 11513 11514 11033 11519 11520
= 10834 64
refl 11465
law 11523
subst 11522 208 279 10125 11524
subst 11510 11511 11033 11521 11525
refl 11466
law 11527
subst 11509 11465 11033 11526 11528
subst 11470 11491 11471 11508 11529
subst 11470 11471 11303 11490 11530
refl 11467
law 11532
subst 11469 11466 11303 11531 11533
* 1 10835
= 10836 11535
s 208
= 10833 1
+ 279 51
+ 2808 51
= 11540 1
+ 51 3846
+ 51 10076
= 11543 279
refl 11542
law 11545
subst 11544 3846 279 10108 11546
spec 9522 51 10103
subst 11541 11542 11302 11547 11548
s 279
= 1 11540
+ 279 0
s 11552
+ 2808 0
s 11554
= 11555 208
add0 279
law 11557
refl 11553
law 11559
subst 11556 11552 279 11558 11560
addS 279 0
law 11562
subst 11541 11553 11550 11561 11563
refl 11539
law 11565
subst 11551 11539 11550 11564 11566
= 10833 208
refl 11537
law 11569
subst 11568 208 279 10125 11570
subst 11538 11550 11539 11567 11571
subst 11538 11539 11302 11549 11572
* 11537 11466
refl 11574
law 11575
subst 11536 11537 11302 11573 11576
subst 10837 11467 11304 11534 11577
subst 10837 11304 10845 11464 11578
subst 10837 10845 10848 11301 11579
subst 10831 208 5 10832 11580
mp 10824 10825 11581
intro 11582
mp 10821 1802 11583
intro 11584
gen 11585
mp 211 10814 11586
intro 11587
dne 11588
intro 11589
gen 11590
mp 1161 10812 11591
intro 11592
imp 1132 89
all 11594
= 6531 17
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
imp 1369 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
* 208 5
spec 308 11606 1802
spec 11605 17 11607
imp 1377 89
all 11609
imp 11610 89
spec 11609 1 1802
imp 6538 1377
* 1177 1
+ 11614 5
= 11615 740
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
imp 5450 11620
imp 11621 89
imp 11622 5833
all 11623
= 1125 985
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
imp 1123 11629
imp 11630 89
= 985 1134
imp 11632 89
all 11633
imp 11634 89
imp 11635 89
imp 1123 11636
imp 11637 89
imp 11631 11638
all 11639
all 11640
spec 1145 127 1802
spec 11641 17 11642
spec 11624 5 11643
spec 11613 1 11644
mp 1132 11645 1802
mp 1141 11612 11646
intro 11647
mp 11611 1802 11648
intro 11649
gen 11650
mp 11595 11608 11651
intro 11652
dne 11653
gen 11654
gen 11655
gen 11656
mp 1152 11593 11657
intro 11658
mp 1131 1802 6661
intro 11660
dne 11661
mp 1123 1802 11662
mp 1129 1802 1802
intro 11664
intro 11665
mp 1131 1802 11666
intro 11667
dne 11668
spec 1252 1 1802
= 448 1
= 1 6674
subst 11672 1125 142 1802 6685
subst 11671 1125 1134 6686 11673
mp 1135 11670 11674
intro 11675
mp 1254 1802 11676
intro 11677
gen 11678
mp 1128 11669 11679
intro 11680
dne 11681
mp 1138 11663 11682
intro 11683
intro 11684
gen 11685
gen 11686
gen 11687
gen 11688
mp 1146 11659 11689
intro 11690
= 8 291
imp 11692 89
all 11693
imp 11694 89
imp 11695 253
imp 283 11696
all 11697
imp 11698 1107
imp 11699 89
imp 11700 89
imp 283 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 1115 11706
all 11707
imp 266 253
imp 283 11709
all 11710
imp 11711 215
imp 11712 89
imp 11713 89
imp 283 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
ind 1115
= 59 183
imp 11721 89
all 11722
imp 11723 89
imp 266 11724
imp 283 11725
all 11726
imp 117 89
imp 11727 11728
imp 11729 89
imp 11730 89
imp 289 11731
imp 11732 89
spec 11717 208 1802
mp 289 1802 10046
= 279 0
imp 11736 89
all 11737
imp 11738 89
spec 196 0 1802
imp 123 283
imp 359 11741
all 11742
spec 140 51 1802
spec 11743 1 11744
spec 11742 0 11745
mp 283 11746 1802
mp 266 11747 1802
mp 11739 11740 11748
intro 11749
dne 11750
intro 11751
intro 11752
gen 11753
mp 11727 1802 11754
mp 117 11755 6513
intro 11756
mp 11730 11735 11757
intro 11758
mp 11733 11734 11759
intro 11760
mp 11719 11720 11761
= 8 582
imp 11763 89
all 11764
imp 11765 89
imp 11766 253
imp 283 11767
all 11768
imp 1388 89
imp 11769 11770
imp 11771 89
imp 11772 89
imp 283 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
* 5 183
= 279 11779
imp 11780 89
all 11781
imp 11782 89
* 17 291
= 59 11784
imp 11785 89
all 11786
imp 11787 89
imp 11695 11788
imp 283 11789
all 11790
= 128 11779
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
imp 11791 11796
imp 11797 89
imp 11798 89
imp 11783 11799
imp 11800 89
spec 11776 11279 1802
= 279 183
imp 11803 89
all 11804
imp 11805 89
spec 1098 1 1802
spec 1097 6 11807
mp 283 11808 1802
spec 289 5 1802
mp 11806 11809 11810
mp 11783 1802 11811
= 1 183
imp 11813 89
= 70 163
imp 11815 89
all 11816
imp 11817 89
imp 920 11818
spec 806 1 1802
spec 805 5 11820
spec 11819 183 11821
imp 1172 249
imp 283 11823
spec 11824 1 1802
mp 283 11825 1802
spec 381 17 9355
spec 224 183 9353
mp 11695 11828 1802
mp 11814 11829 1802
mp 295 11827 11830
mp 1103 11826 11831
mp 253 11822 11832
mp 11788 1802 11833
intro 11834
= 64 11779
spec 11786 5 1802
= 2306 11784
subst 3395 1 183 1802 3397
* 1 291
= 296 11840
spec 66 183 1802
spec 11841 5 11842
subst 11838 183 1 11839 11843
mp 11836 11837 11844
intro 11845
mp 11788 1802 11846
intro 11847
mp 11814 11835 11848
intro 11849
dne 11850
intro 11851
intro 11852
gen 11853
mp 11791 1802 11854
= 8 11779
imp 11856 89
all 11857
imp 11858 89
spec 5597 1 5598
spec 4292 11279 11860
mp 136 11861 1802
spec 885 1 1802
spec 884 6 11863
mp 11806 11864 11810
mp 11859 11862 11865
mp 11795 11855 11866
intro 11867
mp 11798 11812 11868
intro 11869
mp 11801 11802 11870
intro 11871
intro 11872
mp 136 1802 1802
intro 11874
intro 11875
mp 1108 1802 11876
intro 11877
dne 11878
mp 136 11873 11879
intro 11880
mp 1106 1802 1802
intro 11882
intro 11883
mp 1108 1802 11884
intro 11885
dne 11886
mp 1106 11881 11887
intro 11888
mp 1109 1802 1802
intro 11890
intro 11891
mp 1111 1802 11892
intro 11893
dne 11894
mp 1109 11889 11895
intro 11896
mp 1111 1802 5766
intro 11898
dne 11899
mp 283 11897 11900
intro 11901
mp 1112 11902 1802
mp 11778 1802 11903
intro 11904
gen 11905
mp 1114 1802 11906
intro 11907
dne 11908
intro 11909
gen 11910
mp 11708 11762 11911
gen 11912
mp 1117 11691 11913
intro 11914
+ 9645 1
= 11916 69
imp 11917 89
all 11918
imp 11919 89
= 279 9645
imp 11921 89
all 11922
imp 11923 89
= 11916 5
imp 11925 89
all 11926
imp 11927 89
imp 11928 283
imp 11924 11929
spec 11743 9645 11744
spec 11930 59 11931
= 51 9645
= 51 1
imp 11934 283
spec 125 51 1802
spec 11935 9645 11936
= 1 9645
refl 9645
law 11939
subst 11938 9645 51 9660 11940
mp 11933 11937 11941
mp 11924 11932 11942
= 11916 163
imp 11944 89
all 11945
imp 11946 89
imp 283 11947
imp 334 11948
= 7121 482
imp 11950 89
all 11951
imp 11952 89
imp 123 11953
imp 668 11954
all 11955
spec 7136 5 7137
spec 11956 51 11957
spec 11949 1 11958
mp 359 11959 1802
mp 283 11960 1802
mp 11920 11943 11961
intro 11962
intro 11963
gen 11964
gen 11965
mp 1099 11915 11966
intro 11967
imp 744 821
all 11969
imp 522 821
all 11971
imp 744 255
all 11973
= 59 1033
imp 11975 89
all 11976
imp 11977 89
= 59 161
imp 11979 89
all 11980
imp 11981 89
imp 11982 254
imp 11978 11983
all 11984
imp 856 11985
imp 11974 11986
imp 11972 11987
imp 11970 11988
imp 993 258
all 11990
imp 744 258
all 11992
imp 993 255
all 11994
imp 1059 862
all 11996
imp 11974 11997
imp 11995 11998
imp 11993 11999
imp 11991 12000
all 12001
imp 976 258
all 12003
imp 976 255
all 12005
= 59 2449
imp 12007 89
all 12008
imp 12009 89
imp 12010 862
all 12011
imp 834 12012
imp 12006 12013
imp 854 12014
imp 12004 12015
all 12016
all 12017
spec 871 127 1802
spec 12018 17 12019
spec 12002 5 12020
spec 11989 1 12021
= 70 972
imp 12023 89
all 12024
imp 12025 89
= 484 967
imp 12027 89
all 12028
imp 12029 89
= 451 954
imp 12031 89
all 12032
imp 12033 89
= 59 1535
imp 12035 89
all 12036
imp 12037 89
imp 12038 255
all 12039
imp 12040 11970
imp 421 12041
imp 12034 12042
= 980 1535
imp 12044 89
all 12045
imp 12046 89
= 59 1921
imp 12048 89
all 12049
imp 12050 89
imp 12051 255
all 12052
imp 12053 11991
imp 444 12054
imp 12047 12055
all 12056
= 2104 127
imp 12058 89
all 12059
imp 12060 89
imp 834 12004
imp 444 12062
imp 12061 12063
all 12064
all 12065
spec 878 127 1802
spec 12066 959 12067
spec 12057 5 12068
spec 12043 985 12069
= 2940 959
spec 12028 448 1802
* 142 740
= 12073 1
= 1 2986
spec 8054 127 8055
refl 1028
law 12077
subst 12075 1028 2940 12076 12078
subst 12074 1028 959 1802 12079
mp 12071 12072 12080
intro 12081
mp 12030 12070 12082
= 932 985
spec 12024 142 1802
= 754 1
= 1 2047
spec 2333 5 2334
subst 12087 482 932 12088 2313
subst 12086 482 985 1802 12089
mp 12084 12085 12090
intro 12091
mp 12026 12083 12092
mp 966 12093 1802
mp 852 12022 12094
= 980 959
imp 12096 89
all 12097
imp 12098 89
imp 971 993
imp 958 12100
all 12101
imp 12102 89
imp 12099 12103
imp 12104 89
imp 12105 89
imp 984 12106
imp 12107 89
imp 1007 856
imp 1029 12109
imp 1023 12110
imp 12108 12111
= 2104 954
imp 12113 89
all 12114
imp 12115 89
= 2104 967
imp 12117 89
all 12118
imp 12119 89
imp 958 976
imp 12038 12121
all 12122
imp 12123 89
imp 12120 12124
imp 12125 89
imp 12126 89
imp 12116 12127
imp 12128 89
= 2357 967
imp 12096 257
imp 12130 12131
imp 1749 12132
imp 12129 12133
all 12134
= 335 1535
imp 12136 89
all 12137
imp 12138 89
= 335 954
imp 12140 89
all 12141
imp 12142 89
imp 12038 387
imp 12051 12144
all 12145
imp 12146 89
imp 12143 12147
imp 12148 89
imp 12149 89
imp 12139 12150
imp 12151 89
= 69 954
= 70 967
imp 12154 257
imp 12153 12155
imp 334 12156
imp 12152 12157
all 12158
all 12159
= 335 1921
imp 12161 89
all 12162
imp 12163 89
= 59 4762
imp 12165 89
all 12166
imp 12167 89
imp 12168 745
all 12169
imp 12170 89
imp 739 12171
imp 12172 89
imp 12173 89
imp 12164 12174
imp 12175 89
= 69 1535
imp 12177 905
imp 334 12178
imp 12176 12179
all 12180
all 12181
all 12182
spec 912 972 1802
spec 12183 985 12184
spec 12160 142 12185
spec 12135 17 12186
spec 12112 5 12187
mp 1019 12188 1802
mp 1027 12189 1802
mp 1030 12190 1802
mp 1031 12191 1802
mp 854 12095 12192
= 2104 972
imp 12194 89
all 12195
imp 12196 89
imp 963 976
imp 12038 12198
all 12199
imp 12200 89
imp 12197 12201
imp 12202 89
imp 12203 89
imp 12116 12204
imp 12205 89
= 2986 967
imp 986 11974
imp 12207 12208
imp 1749 12209
imp 12206 12210
= 2081 1535
imp 12212 89
all 12213
imp 12214 89
= 2081 959
imp 12216 89
all 12217
imp 12218 89
imp 971 963
imp 12051 12220
all 12221
imp 12222 89
imp 12219 12223
imp 12224 89
imp 12225 89
imp 12215 12226
imp 12227 89
= 2125 954
imp 12194 257
imp 12229 12230
imp 1981 12231
imp 12228 12232
all 12233
= 335 967
imp 12235 89
all 12236
imp 12237 89
imp 958 387
imp 12168 12239
all 12240
imp 12241 89
imp 12238 12242
imp 12243 89
imp 12244 89
imp 12164 12245
imp 12246 89
= 70 959
imp 12248 257
imp 12177 12249
imp 334 12250
imp 12247 12251
all 12252
all 12253
= 335 4762
imp 12255 89
all 12256
imp 12257 89
= 59 4834
imp 12259 89
all 12260
imp 12261 89
imp 12262 745
all 12263
imp 12264 89
imp 739 12265
imp 12266 89
imp 12267 89
imp 12258 12268
imp 12269 89
= 69 1921
imp 12271 905
imp 334 12272
imp 12270 12273
all 12274
all 12275
all 12276
spec 912 959 1802
spec 12277 740 12278
spec 12254 448 12279
spec 12234 127 12280
spec 12211 1 12281
mp 1002 12282 1802
mp 1023 12283 1802
mp 1029 12284 1802
mp 1032 12285 1802
mp 856 12193 12286
= 335 959
imp 12288 89
all 12289
imp 12290 89
imp 958 255
all 12292
imp 12293 852
imp 444 12294
imp 12030 12295
imp 12040 11993
imp 444 12297
imp 12034 12298
all 12299
= 980 127
imp 12301 89
all 12302
imp 12303 89
imp 834 11991
imp 444 12305
imp 12304 12306
all 12307
all 12308
spec 878 17 1802
spec 12309 972 12310
spec 12300 1 12311
spec 12296 740 12312
= 759 972
spec 12289 142 1802
= 2940 1
subst 12316 161 972 1802 2939
mp 12314 12315 12317
intro 12318
mp 12291 12313 12319
= 2332 740
spec 991 448 1802
= 7431 1
= 1 2357
refl 451
law 12325
subst 12324 451 2332 8056 12326
subst 12323 451 740 1802 12327
mp 12321 12322 12328
intro 12329
mp 993 12320 12330
mp 979 12331 1802
mp 834 12287 12332
mp 864 1802 12333
* 1535 954
= 59 12335
imp 12336 89
all 12337
imp 12338 89
= 59 1035
imp 12340 89
all 12341
imp 12342 89
imp 12343 253
imp 12339 12344
all 12345
imp 12346 89
imp 1054 12347
imp 12348 89
imp 12349 89
imp 1049 12350
imp 12351 89
* 857 51
* 1033 51
= 12354 1
= 1 1033
spec 8054 142 8055
refl 857
law 12358
subst 12356 857 7413 12357 12359
* 7413 51
spec 53 7413 1802
= 12354 52
refl 12353
law 12364
subst 12363 857 7413 12357 12365
subst 12355 12361 7413 12362 12366
subst 12355 7413 857 12360 12367
* 1055 51
* 12369 1
= 12370 1045
imp 12371 89
all 12372
imp 12373 89
= 12370 5
imp 12375 89
all 12376
imp 12377 89
* 1040 51
= 59 12379
imp 12380 89
all 12381
imp 12382 89
imp 253 12383
imp 12339 12384
all 12385
imp 12386 89
imp 12378 12387
imp 12388 89
imp 12389 89
imp 12374 12390
imp 12391 89
* 857 59
* 1033 69
= 12394 1
* 482 451
* 2047 2357
= 12397 1
* 985 451
* 972 2357
= 12400 2081
refl 12399
law 12402
subst 12401 451 740 1802 12403
* 1 2357
= 12397 12405
refl 12396
law 12407
subst 12406 482 985 1802 12408
subst 12398 12399 1055 12404 12409
* 1 7415
= 1 12397
* 932 2332
* 754 7431
= 12414 1
* 5 7414
* 17 7430
= 12417 1
* 64 7413
spec 8495 7413 8496
* 59 7413
* 69 2061
* 1 2061
= 12422 12423
refl 12421
law 12425
subst 12424 59 64 9568 12426
= 1 12422
spec 84 7413 9578
subst 12428 12421 12416 12429 12426
subst 12418 12421 12419 12427 12430
subst 12418 12419 12411 12420 12431
* 5 8063
* 17 8064
= 12434 70
refl 12433
law 12436
subst 12435 8063 7414 8078 12437
* 17 451
= 8912 12439
spec 9576 142 9577
spec 12440 2332 12441
subst 12415 12433 12416 12438 12442
subst 12415 12416 12411 12432 12443
* 932 451
* 754 2357
= 12446 8912
refl 12445
law 12448
subst 12447 451 2332 8056 12449
subst 12406 482 932 12088 12408
subst 12398 12445 12413 12450 12451
subst 12398 12413 12411 12444 12452
subst 12412 12396 12411 12453 12408
* 7413 64
* 2061 930
= 12456 1
* 1 2341
* 142 12458
* 5 7433
* 448 12460
= 12461 1
* 142 2341
* 1 12463
* 448 7433
* 5 12465
= 12466 59
= 12465 1
* 932 448
spec 12440 448 12441
* 482 448
* 2047 740
= 12472 7749
refl 12471
law 12474
subst 12473 482 932 12088 12475
= 1 12472
* 2047 1
* 448 70
= 12478 12479
spec 2361 5 2362
spec 12480 448 12481
subst 12477 12471 12463 12482 12475
subst 12468 12471 12469 12476 12483
subst 12468 12469 7415 12470 12484
refl 12464
law 12486
subst 12467 12463 7415 12485 12487
* 2339 2341
spec 2344 2341 2346
* 484 2341
* 449 7433
* 1 7433
= 12492 12493
refl 12491
law 12495
subst 12494 484 2339 2350 12496
= 1 12492
spec 2356 2341 2363
subst 12498 12491 12459 12499 12496
subst 12462 12491 12489 12497 12500
subst 12462 12489 12464 12490 12501
subst 12462 12464 12411 12488 12502
* 448 64
* 142 12504
* 740 930
* 448 12506
= 12507 451
= 12506 1
* 1 449
* 5 2007
= 12511 59
spec 8054 5 8055
refl 12510
law 12514
subst 12512 449 2341 12513 12515
* 2332 5
* 7431 1
* 5 980
= 12518 12519
spec 85 448 2345
spec 12520 5 12521
* 451 5
* 2357 17
= 12524 2306
refl 12523
law 12526
subst 12525 451 2332 8056 12527
= 1 12524
spec 2129 1 2130
spec 2360 5 12530
subst 12529 12523 12504 12531 12527
subst 12509 12523 12517 12528 12532
subst 12509 12517 12510 12522 12533
subst 12509 12510 12458 12516 12534
refl 12505
law 12536
subst 12508 12504 12458 12535 12537
spec 8087 64 8088
subst 12457 12505 12459 12538 12539
subst 12457 12459 12411 12503 12540
* 7413 59
* 2061 69
= 12543 8085
refl 12542
law 12545
subst 12544 59 64 9568 12546
= 12394 10777
refl 12393
law 12549
subst 12548 857 7413 12357 12550
subst 12395 12542 12455 12547 12551
subst 12395 12455 12411 12541 12552
subst 12395 12411 12396 12454 12553
subst 12395 12396 1055 12410 12554
* 1055 551
= 12370 12556
imp 12557 89
all 12558
imp 12559 89
* 1040 609
= 59 12561
imp 12562 89
all 12563
imp 12564 89
imp 12565 12383
imp 253 12566
all 12567
imp 12568 89
imp 12560 12569
imp 12570 89
imp 12571 89
imp 12378 12572
imp 12573 89
* 857 551
* 1033 609
= 12576 1
* 1028 161
* 2986 1028
= 12579 1
* 959 161
* 967 1028
= 12582 2573
refl 12581
law 12584
subst 12583 161 972 1802 12585
* 1 1028
= 12579 12587
refl 12578
law 12589
subst 12588 1028 959 1802 12590
subst 12580 12581 1050 12586 12591
* 127 7413
* 17 12593
= 1 12579
* 2940 759
* 12073 2940
= 12597 1
* 127 8292
* 127 2061
* 142 12600
= 12601 1
* 764 7413
spec 8422 7413 8428
* 551 7413
* 609 2061
= 12606 12423
refl 12605
law 12608
subst 12607 551 764 2851 12609
= 1 12606
spec 8872 7413 8875
subst 12611 12605 12599 12612 12609
subst 12602 12605 12603 12610 12613
subst 12602 12603 12594 12604 12614
* 448 759
* 127 12616
* 740 2940
* 142 12618
= 12619 484
= 12618 1
* 17 857
* 127 1033
= 12623 335
refl 12622
law 12625
subst 12624 857 7413 12357 12626
* 754 142
* 127 740
* 12629 1
* 127 980
= 12630 12631
spec 8426 448 8427
spec 12632 142 12633
* 2047 142
* 740 127
* 12636 448
= 12637 2332
spec 8054 17 8055
refl 12635
law 12640
subst 12638 2047 754 12639 12641
= 1 12637
* 12636 1
* 740 335
= 12644 12645
spec 2129 17 2130
spec 12646 142 12647
subst 12643 12635 12616 12648 12641
subst 12621 12635 12628 12642 12649
subst 12621 12628 12622 12634 12650
subst 12621 12622 8292 12627 12651
refl 12617
law 12653
subst 12620 12616 8292 12652 12654
* 12073 1
* 142 980
= 12656 12657
spec 8873 448 8874
spec 12658 759 12659
subst 12598 12617 12599 12655 12660
subst 12598 12599 12594 12615 12661
* 2940 161
* 12073 1028
= 12664 12656
refl 12663
law 12666
subst 12665 161 759 2335 12667
subst 12588 1028 2940 12076 12590
subst 12580 12663 12596 12668 12669
subst 12580 12596 12594 12662 12670
subst 12595 12578 12594 12671 12590
* 7413 764
* 2061 2773
= 12674 1
* 142 8308
* 127 12073
* 448 12677
= 12678 1
* 142 2940
* 17 12680
* 448 12073
* 127 12682
= 12683 335
= 12682 1
* 2773 448
= 8046 8079
spec 8873 142 8874
spec 12687 448 12688
* 609 448
* 857 740
= 12691 7749
spec 2333 127 2334
refl 12690
law 12694
subst 12692 609 2773 12693 12695
= 1 12691
* 857 1
* 448 484
= 12698 12699
spec 2361 127 2362
spec 12700 448 12701
subst 12697 12690 12680 12702 12695
subst 12685 12690 12686 12696 12703
subst 12685 12686 12593 12689 12704
refl 12681
law 12706
subst 12684 12680 12593 12705 12707
* 759 2940
* 2940 1
* 127 451
= 12710 12711
spec 8426 142 8427
spec 12712 2940 12713
* 161 2940
* 1028 12073
* 1 12073
= 12716 12717
refl 12715
law 12719
subst 12718 161 759 2335 12720
= 1 12716
* 1028 1
* 448 335
= 12723 12724
spec 2361 17 2362
spec 12725 2940 12726
subst 12722 12715 12676 12727 12720
subst 12679 12715 12709 12721 12728
subst 12679 12709 12681 12714 12729
subst 12679 12681 12594 12708 12730
* 448 764
* 142 12732
* 740 2773
* 448 12734
= 12735 451
= 12734 1
* 17 1028
* 127 2986
= 12739 335
refl 12738
law 12741
subst 12740 1028 2940 12076 12742
* 754 127
spec 12632 127 12633
* 2047 127
* 12636 142
= 12747 2339
refl 12746
law 12749
subst 12748 2047 754 12639 12750
= 1 12747
spec 12646 127 12647
subst 12752 12746 12732 12753 12750
subst 12737 12746 12744 12751 12754
subst 12737 12744 12738 12745 12755
subst 12737 12738 8308 12743 12756
refl 12733
law 12758
subst 12736 12732 8308 12757 12759
spec 8087 764 8088
subst 12675 12733 12676 12760 12761
subst 12675 12676 12594 12731 12762
* 7413 551
* 2061 609
= 12765 8085
refl 12764
law 12767
subst 12766 551 764 2851 12768
* 1 609
= 12576 12770
refl 12575
law 12772
subst 12771 857 7413 12357 12773
subst 12577 12764 12673 12769 12774
subst 12577 12673 12594 12763 12775
subst 12577 12594 12578 12672 12776
subst 12577 12578 1050 12592 12777
= 55 609
imp 12779 89
all 12780
imp 12781 89
= 55 69
imp 12783 89
all 12784
imp 12785 89
imp 811 787
imp 861 12787
all 12788
imp 12789 89
imp 12786 12790
imp 12791 89
imp 12792 89
imp 12782 12793
imp 12794 89
= 55 857
imp 12796 89
all 12797
imp 12798 89
= 55 551
imp 12800 89
all 12801
imp 12802 89
imp 843 787
imp 11978 12804
all 12805
imp 12806 89
imp 12803 12807
imp 12808 89
imp 12809 89
imp 12799 12810
imp 12811 89
* 7580 1
* 5 857
= 12813 12814
imp 12815 89
all 12816
imp 12817 89
= 12813 10375
imp 12819 89
all 12820
imp 12821 89
* 17 1033
= 59 12823
imp 12824 89
all 12825
imp 12826 89
= 59 10376
imp 12828 89
all 12829
imp 12830 89
= 59 7583
imp 12832 89
all 12833
imp 12834 89
imp 12831 12835
imp 12827 12836
all 12837
imp 12838 89
imp 12822 12839
imp 12840 89
imp 12841 89
imp 12818 12842
imp 12843 89
imp 12812 12844
= 70 1033
imp 12846 89
all 12847
imp 12848 89
= 70 609
imp 12850 89
all 12851
imp 12852 89
imp 861 249
imp 1059 12854
all 12855
imp 12856 89
imp 12853 12857
imp 12858 89
imp 12859 89
imp 12849 12860
imp 12861 89
* 5 1033
= 931 12863
imp 12864 89
all 12865
imp 12866 89
* 5 609
= 931 12868
imp 12869 89
all 12870
imp 12871 89
* 17 1055
= 59 12873
imp 12874 89
all 12875
imp 12876 89
= 59 12622
imp 12878 89
all 12879
imp 12880 89
imp 12881 768
imp 12877 12882
all 12883
imp 12884 89
imp 12872 12885
imp 12886 89
imp 12887 89
imp 12867 12888
imp 12889 89
imp 12862 12890
all 12891
= 70 1055
imp 12893 89
all 12894
imp 12895 89
= 59 1040
imp 12897 89
all 12898
imp 12899 89
imp 12900 921
all 12901
imp 12902 89
imp 920 12903
imp 12904 89
imp 12905 89
imp 12896 12906
imp 12907 89
* 5 1055
= 931 12909
imp 12910 89
all 12911
imp 12912 89
* 17 1040
= 59 12914
imp 12915 89
all 12916
imp 12917 89
imp 12918 769
all 12919
imp 12920 89
imp 941 12921
imp 12922 89
imp 12923 89
imp 12913 12924
imp 12925 89
imp 12908 12926
all 12927
all 12928
spec 952 551 1802
spec 12929 59 12930
spec 12892 51 12931
spec 12845 857 12932
imp 11978 255
all 12934
imp 11978 788
all 12936
imp 12937 89
imp 97 12938
imp 12939 89
imp 12940 89
imp 12799 12941
imp 12942 89
imp 12935 12943
spec 798 551 1802
spec 12944 59 12945
mp 864 12946 12333
mp 12795 12933 12947
subst 12574 12575 1050 12778 12948
subst 12392 12393 1055 12555 12949
subst 12352 12353 857 12368 12950
mp 1068 12334 12951
intro 12952
intro 12953
intro 12954
intro 12955
intro 12956
intro 12957
intro 12958
intro 12959
intro 12960
intro 12961
intro 12962
gen 12963
gen 12964
gen 12965
gen 12966
gen 12967
gen 12968
gen 12969
gen 12970
gen 12971
gen 12972
mp 1091 11968 12973
intro 12974
= 8513 69
imp 12976 89
all 12977
imp 12978 89
imp 421 12979
spec 724 1 1802
spec 723 5 12981
spec 12980 127 12982
mp 917 1802 1802
intro 12984
intro 12985
mp 928 1802 12986
intro 12987
dne 12988
mp 917 12983 12989
mp 936 1802 12990
spec 12980 17 12982
mp 926 1802 1802
intro 12993
intro 12994
mp 928 1802 12995
intro 12996
dne 12997
mp 920 1802 1802
intro 12999
intro 13000
mp 925 12998 13001
intro 13002
dne 13003
mp 920 12992 13004
mp 941 1802 13005
= 484 740
imp 13007 89
all 13008
imp 13009 89
= 484 448
imp 13011 89
all 13012
imp 13013 89
imp 744 522
imp 993 13015
all 13016
imp 13017 89
imp 13014 13018
imp 13019 89
imp 13020 89
imp 13010 13021
imp 13022 89
= 59 12629
imp 13024 89
all 13025
imp 13026 89
= 59 2940
imp 13028 89
all 13029
imp 13030 89
= 59 2773
imp 13032 89
all 13033
imp 13034 89
imp 13031 13035
imp 13027 13036
imp 13023 13037
= 451 985
imp 13039 89
all 13040
imp 13041 89
imp 1032 89
all 13043
imp 13044 89
imp 993 744
imp 976 13046
all 13047
imp 13048 89
imp 13045 13049
imp 13050 89
imp 13051 89
imp 13042 13052
imp 13053 89
= 59 7498
imp 13055 89
all 13056
imp 13057 89
= 59 7433
imp 13059 89
all 13060
imp 13061 89
imp 13062 758
imp 13058 13063
imp 13054 13064
all 13065
= 335 972
imp 13067 89
all 13068
imp 13069 89
= 335 985
imp 13071 89
all 13072
imp 13073 89
imp 976 387
imp 963 13075
all 13076
imp 13077 89
imp 13074 13078
imp 13079 89
imp 13080 89
imp 13070 13081
imp 13082 89
* 17 972
= 59 13084
imp 13085 89
all 13086
imp 13087 89
imp 13058 768
imp 13088 13089
imp 13083 13090
all 13091
all 13092
imp 971 745
all 13094
imp 13095 89
imp 739 13096
imp 13097 89
imp 13098 89
imp 12291 13099
imp 13100 89
* 17 959
= 59 13102
imp 13103 89
all 13104
imp 13105 89
imp 13106 769
imp 13101 13107
all 13108
all 13109
all 13110
spec 775 142 1802
spec 13111 127 13112
spec 13093 17 13113
spec 13066 5 13114
spec 13038 1 13115
mp 753 13116 1802
mp 758 13117 1802
mp 763 13118 1802
intro 13119
intro 13120
gen 13121
mp 942 13006 13122
intro 13123
mp 945 12991 13124
intro 13125
intro 13126
gen 13127
gen 13128
gen 13129
gen 13130
mp 953 12975 13131
intro 13132
spec 901 1 1802
* 142 51
= 8423 13135
imp 13136 89
all 13137
imp 13138 89
imp 662 89
= 142 0
imp 13141 89
= 12478 449
imp 13143 89
all 13144
imp 13145 89
imp 13146 444
imp 13142 13147
= 448 0
imp 13149 89
* 2007 1
= 13151 2357
imp 13152 89
all 13153
imp 13154 89
imp 13155 444
imp 13150 13156
all 13157
spec 730 127 1802
spec 13158 1 13159
spec 13148 51 13160
= 0 127
imp 283 5186
spec 204 0 1802
spec 13163 127 13164
mp 668 13165 1802
refl 127
law 13167
subst 9313 127 0 1802 13168
mp 13162 13166 13169
intro 13170
mp 13140 13161 13171
= 12478 5
imp 13173 89
all 13174
imp 13175 89
= 1 13135
spec 53 127 1802
refl 8380
law 13179
subst 13177 8380 127 13178 13180
= 8423 448
imp 13182 89
all 13183
imp 13184 89
= 8423 740
imp 13186 89
all 13187
imp 13188 89
mp 13020 1802 1802
intro 13190
intro 13191
mp 13022 1802 13192
intro 13193
dne 13194
mp 13017 1802 1802
intro 13196
intro 13197
mp 13019 13195 13198
intro 13199
dne 13200
spec 13016 335 13201
imp 444 13146
imp 444 13155
all 13204
spec 724 127 1802
spec 13205 1 13206
spec 13203 17 13207
mp 249 13208 1802
subst 13176 551 448 1802 13209
mp 13189 13202 13210
spec 13203 5 13207
mp 253 13212 1802
subst 13176 163 142 1802 13213
mp 13185 13211 13214
subst 13176 127 8380 13181 13215
mp 13139 13172 13216
mp 787 13134 13217
intro 13218
intro 13219
gen 13220
intro 13221
intro 13222
intro 13223
intro 13224
gen 13225
gen 13226
gen 13227
gen 13228
gen 13229
mp 913 13133 13230
intro 13231
spec 899 1 1802
spec 898 51 13233
mp 787 13234 1802
spec 97 1 1802
mp 97 13235 13236
intro 13237
gen 13238
mp 902 13232 13239
intro 13240
imp 207 136
imp 421 13242
spec 889 5 1802
spec 13243 1 13244
mp 444 13245 1802
mp 207 13246 1802
mp 123 6732 13247
mp 219 13248 5212
mp 119 1802 13249
intro 13250
subst 354 5 0 1802 2318
subst 119 0 5 13252 1802
intro 13253
mp 353 13254 5199
subst 3395 1 5 13255 3397
mp 119 1802 13256
intro 13257
mp 207 13251 13258
intro 13259
dne 13260
mp 119 1802 13261
intro 13262
subst 3395 1 0 1802 3397
subst 625 0 1 13264 1802
intro 13265
spec 895 1 1802
subst 253 5 0 1802 1802
mp 894 13267 13268
mp 206 13266 13269
mp 119 1802 13270
intro 13271
mp 1468 13263 13272
intro 13273
dne 13274
intro 13275
intro 13276
gen 13277
gen 13278
mp 900 13241 13279
intro 13280
spec 49 1 1802
* 0 5
= 1 13283
refl 48
law 13285
subst 13284 48 5 1802 13286
subst 625 48 0 13282 13287
mp 353 1802 13288
intro 13289
gen 13290
mp 893 1802 13291
intro 13292
dne 13293
intro 13294
gen 13295
mp 896 13281 13296
intro 13297
+ 163 1
= 13299 17
imp 13300 89
all 13301
imp 13302 89
= 128 163
imp 13304 89
all 13305
imp 13306 89
= 143 161
imp 13308 89
all 13309
imp 13310 89
= 162 5
imp 13312 89
all 13313
imp 13314 89
imp 13315 1388
imp 13311 13316
spec 5597 70 5598
spec 13317 5 13318
= 143 482
imp 13320 89
all 13321
imp 13322 89
imp 283 13323
spec 885 17 1802
spec 13324 1 13325
mp 206 1802 5204
intro 13327
mp 5186 5192 13328
mp 283 13326 13329
mp 13307 13319 13330
= 163 1
imp 13332 13315
spec 125 70 1802
spec 13333 5 13334
mp 441 13335 1802
mp 13303 13331 13336
intro 13337
* 17 0
mul0 17
law 13340
= 163 335
refl 70
law 13343
subst 13342 1 0 1802 13344
subst 13332 13339 0 13341 13345
= 1 163
subst 13347 70 5 1802 13344
subst 625 70 0 13346 13348
mp 353 1802 13349
intro 13350
mp 207 13338 13351
mp 132 1802 13352
intro 13353
gen 13354
mp 443 1802 13355
intro 13356
dne 13357
intro 13358
intro 13359
gen 13360
gen 13361
mp 890 13298 13362
intro 13363
+ 7583 1
= 13365 69
imp 13366 89
all 13367
imp 13368 89
= 25 7583
imp 13370 89
all 13371
imp 13372 89
= 128 8380
imp 13374 89
all 13375
imp 13376 89
+ 8380 1
= 13378 5
imp 13379 89
all 13380
imp 13381 89
imp 13382 136
imp 13377 13383
spec 4293 7580 4294
spec 13384 59 13385
= 5 7580
spec 2933 7580 2934
= 1 7583
refl 7580
law 13390
subst 13389 7580 5 7606 13391
mp 13387 13388 13392
mp 13373 13386 13393
= 13378 163
imp 13395 89
all 13396
imp 13397 89
imp 283 13398
imp 2423 13399
= 162 482
imp 13401 89
all 13402
imp 13403 89
imp 123 13404
imp 7102 13405
all 13406
spec 3149 5 3150
spec 13407 51 13408
spec 13400 1 13409
mp 5797 13410 5799
mp 283 13411 1802
mp 13369 13394 13412
intro 13413
gen 13414
gen 13415
mp 886 13364 13416
intro 13417
spec 851 1 1802
= 451 142
imp 13420 89
all 13421
imp 13422 89
= 70 740
imp 13424 89
all 13425
imp 13426 89
= 980 5
imp 13428 89
all 13429
imp 13430 89
imp 13431 444
imp 13427 13432
spec 715 1 1802
spec 714 142 13434
spec 13433 127 13435
mp 522 13436 1802
mp 13423 13437 1802
mp 387 13419 13438
= 484 5
imp 13440 89
all 13441
imp 13442 89
imp 13443 444
imp 917 13444
spec 714 17 13434
spec 13445 5 13446
mp 249 13447 1802
mp 413 13448 1802
mp 253 13439 13449
intro 13450
intro 13451
gen 13452
intro 13453
intro 13454
intro 13455
gen 13456
gen 13457
gen 13458
gen 13459
mp 879 13418 13460
intro 13461
imp 861 254
imp 811 13463
all 13464
imp 843 254
imp 253 13466
all 13467
imp 845 13468
spec 262 59 1802
spec 13469 551 13470
imp 253 13463
all 13472
imp 249 13463
all 13474
= 59 1028
imp 13476 89
all 13477
imp 13478 89
imp 13479 255
all 13480
imp 257 13481
imp 856 13482
all 13483
spec 849 5 1802
spec 13484 1 13485
spec 847 551 13486
imp 861 258
all 13488
imp 11978 254
imp 253 13490
all 13491
imp 12935 13492
spec 262 551 1802
spec 13493 5 13494
imp 856 12935
imp 11974 13496
= 59 2403
imp 13498 89
all 13499
imp 13500 89
imp 13501 255
all 13502
imp 257 13503
imp 11995 13504
all 13505
spec 849 127 1802
spec 13506 17 13507
spec 13497 5 13508
mp 852 13509 1802
mp 854 13510 1802
mp 13489 13495 13511
mp 13475 13487 13512
imp 861 255
all 13514
spec 13493 1 13494
spec 13497 1 13508
mp 856 13517 1802
mp 834 13518 1802
mp 13515 13516 13519
mp 13473 13513 13520
mp 13465 13471 13521
intro 13522
intro 13523
intro 13524
intro 13525
gen 13526
gen 13527
gen 13528
gen 13529
mp 872 13462 13530
intro 13531
spec 853 1 1802
imp 843 249
imp 249 843
imp 13535 89
imp 13534 13536
imp 522 254
imp 253 13538
all 13539
imp 744 254
imp 253 13541
all 13542
imp 861 387
imp 387 861
imp 13545 89
imp 13544 13546
imp 13547 89
imp 13543 13548
imp 993 254
imp 253 13550
all 13551
= 59 2007
imp 13553 89
all 13554
imp 13555 89
imp 13556 253
imp 253 13556
imp 13558 89
imp 13557 13559
imp 13560 89
imp 13552 13561
all 13562
spec 831 127 1802
spec 13563 17 13564
spec 13549 1 13565
imp 249 13538
all 13567
imp 834 257
imp 920 13569
spec 838 1 1802
spec 837 5 13571
spec 13570 127 13572
mp 253 13573 1802
imp 11974 13543
spec 262 127 1802
spec 13575 5 13576
mp 852 13577 1802
mp 13568 13574 13578
mp 13540 13566 13579
mp 13534 1802 1802
intro 13581
intro 13582
mp 13537 13580 13583
intro 13584
dne 13585
mp 843 13586 1802
mp 249 13533 13587
mp 253 13588 1802
intro 13589
intro 13590
gen 13591
intro 13592
intro 13593
gen 13594
gen 13595
gen 13596
mp 850 13532 13597
intro 13598
= 70 448
imp 13600 89
all 13601
imp 13602 89
= 451 5
imp 13604 89
all 13605
imp 13606 89
imp 13607 444
imp 13603 13608
spec 714 127 13434
spec 13609 17 13610
mp 387 13611 1802
mp 509 13612 1802
mp 249 13533 13613
mp 253 13614 1802
intro 13615
intro 13616
gen 13617
intro 13618
intro 13619
gen 13620
gen 13621
gen 13622
mp 839 13599 13623
intro 13624
imp 768 253
imp 253 768
imp 13627 89
imp 13626 13628
imp 13035 249
imp 249 13035
imp 13631 89
imp 13630 13632
imp 13633 89
imp 13540 13634
imp 11982 387
imp 387 11982
imp 13637 89
imp 13636 13638
imp 13639 89
imp 260 13640
all 13641
spec 819 5 1802
spec 13642 17 13643
spec 13635 1 13644
mp 823 13645 1802
mp 13626 1802 1802
intro 13647
intro 13648
mp 13629 13646 13649
intro 13650
dne 13651
subst 444 69 930 9743 1802
mp 768 13652 13653
intro 13654
mp 824 1802 13655
= 1 551
refl 69
law 13658
subst 13657 69 930 9743 13659
spec 11819 17 11821
mp 253 13661 1802
subst 444 930 69 13660 13662
intro 13663
mp 825 13656 13664
intro 13665
intro 13666
gen 13667
gen 13668
gen 13669
mp 832 13625 13670
intro 13671
= 59 163
imp 13673 89
all 13674
imp 13675 89
imp 249 787
imp 253 13677
all 13678
imp 13679 89
imp 783 13680
imp 13681 89
imp 13682 89
imp 97 13683
imp 13684 89
= 55 127
imp 13686 89
all 13687
imp 13688 89
imp 387 787
imp 249 13690
all 13691
imp 13692 89
imp 13689 13693
imp 13694 89
imp 13695 89
imp 783 13696
imp 13697 89
= 59 13135
imp 13699 89
all 13700
imp 13701 89
imp 843 13702
imp 11982 13703
imp 13698 13704
= 55 142
imp 13706 89
all 13707
imp 13708 89
imp 522 787
imp 387 13710
all 13711
imp 13712 89
imp 13709 13713
imp 13714 89
imp 13715 89
imp 13689 13716
imp 13717 89
imp 763 12835
imp 768 13719
imp 13718 13720
all 13721
imp 744 387
imp 522 13723
all 13724
imp 13725 89
imp 735 13726
imp 13727 89
imp 13728 89
imp 739 13729
imp 13730 89
imp 758 768
imp 763 13732
imp 13731 13733
all 13734
all 13735
spec 775 1 1802
spec 774 5 13737
spec 13736 51 13738
spec 13722 17 13739
spec 13705 1 13740
spec 798 1 1802
spec 797 5 13742
mp 260 13743 1802
mp 13685 13741 13744
= 2306 70
spec 13674 17 1802
subst 13347 70 2306 2371 13344
mp 13746 13747 13748
intro 13749
mp 13676 13745 13750
mp 811 13751 1802
subst 444 7583 17 8383 13752
intro 13753
mp 812 1802 13754
= 70 482
imp 13756 89
all 13757
imp 13758 89
imp 917 13759
spec 805 17 11820
spec 13760 5 13761
mp 249 13762 1802
intro 13763
mp 813 13755 13764
intro 13765
intro 13766
gen 13767
gen 13768
gen 13769
mp 820 13672 13770
intro 13771
= 484 551
imp 13773 89
all 13774
imp 13775 89
* 127 64
= 13777 69
spec 13774 64 1802
* 142 930
= 13780 1
* 335 5
* 482 17
= 13783 2306
refl 13782
law 13785
subst 13784 335 17 1802 13786
= 1 13783
spec 8873 1 8874
spec 8425 5 13789
subst 13788 13782 13777 13790 13786
subst 13781 13782 69 13787 13791
mp 13778 13779 13792
intro 13793
mp 13776 1802 13794
intro 13795
gen 13796
mp 412 1802 13797
intro 13798
dne 13799
intro 13800
gen 13801
gen 13802
gen 13803
mp 807 13772 13804
intro 13805
spec 97 5 1802
mp 783 1802 13807
mp 97 1802 13236
spec 778 1 1802
spec 777 51 13810
mp 249 13533 1802
mp 253 13812 1802
mp 254 13811 13813
intro 13814
intro 13815
gen 13816
mp 790 13809 13817
intro 13818
mp 793 13808 13819
intro 13820
intro 13821
gen 13822
gen 13823
mp 799 13806 13824
intro 13825
spec 92 5 1802
subst 421 5 1 1802 13827
intro 13828
gen 13829
gen 13830
mp 779 13826 13831
intro 13832
* 142 985
= 59 13834
imp 13835 89
all 13836
imp 13837 89
= 59 12073
imp 13839 89
all 13840
imp 13841 89
imp 13842 253
imp 13838 13843
all 13844
imp 13845 89
imp 13031 13846
imp 13847 89
imp 13848 89
imp 13027 13849
imp 13850 89
imp 13851 89
all 13852
= 59 1754
imp 13854 89
all 13855
imp 13856 89
imp 13857 388
all 13858
imp 13859 89
imp 253 13860
imp 13861 89
imp 13862 89
imp 13838 13863
imp 13864 89
imp 13865 89
all 13866
imp 13867 89
spec 710 932 1802
spec 13868 937 13869
= 70 2773
imp 13871 89
all 13872
imp 13873 89
= 335 2940
imp 13875 89
all 13876
imp 13877 89
= 335 12629
imp 13879 89
all 13880
imp 13881 89
mp 13848 1802 1802
intro 13883
intro 13884
mp 13850 1802 13885
intro 13886
dne 13887
mp 13845 1802 1802
intro 13889
intro 13890
mp 13847 13888 13891
intro 13892
dne 13893
spec 13844 17 13894
= 754 754
spec 13880 448 1802
refl 754
law 13898
mp 13896 13897 13899
intro 13900
mp 13882 13895 13901
= 759 759
spec 13876 142 1802
mp 13903 13904 2943
intro 13905
mp 13878 13902 13906
= 335 7413
imp 13908 89
all 13909
imp 13910 89
= 70 7413
imp 13912 89
all 13913
imp 13914 89
imp 421 13443
imp 509 13916
= 451 17
imp 13918 89
all 13919
imp 13920 89
imp 444 13607
imp 13921 13922
all 13923
spec 715 17 1802
spec 13924 5 13925
spec 13917 2773 13926
= 335 12073
imp 13928 89
all 13929
imp 13930 89
= 335 13834
imp 13932 89
all 13933
imp 13934 89
= 59 1756
imp 13936 89
all 13937
imp 13938 89
imp 13939 249
imp 13857 13940
= 70 12073
imp 13942 89
all 13943
imp 13944 89
all 13941
imp 13946 89
imp 13945 13947
= 70 13834
imp 13949 89
all 13950
imp 13951 89
imp 13948 89
imp 13953 89
imp 13952 13954
mp 13953 1802 1802
intro 13956
intro 13957
mp 13955 1802 13958
intro 13959
dne 13960
mp 13946 1802 1802
intro 13962
intro 13963
mp 13948 13961 13964
intro 13965
dne 13966
spec 13941 17 13967
mp 13935 13968 1802
mp 13931 13969 1802
mp 413 13927 13970
= 59 2061
imp 13972 89
all 13973
imp 13974 89
spec 13203 142 13207
mp 13051 1802 1802
intro 13977
intro 13978
mp 13053 1802 13979
intro 13980
dne 13981
mp 13048 1802 1802
intro 13983
intro 13984
mp 13050 13982 13985
intro 13986
dne 13987
spec 13047 1 13988
= 8423 13834
imp 13990 89
all 13991
imp 13992 89
spec 13148 740 13160
mp 13140 13994 1802
= 1 482
refl 335
law 13997
subst 13996 335 5 1802 13998
mp 13952 1802 1802
intro 14000
intro 14001
mp 13955 1802 14002
intro 14003
dne 14004
subst 13857 5 335 13999 14005
mp 13993 13995 14006
mp 993 13989 14007
= 8423 12073
imp 14009 89
all 14010
imp 14011 89
spec 13148 448 13160
mp 13140 14013 1802
mp 13945 1802 1802
intro 14015
intro 14016
mp 13948 13961 14017
intro 14018
dne 14019
subst 13939 5 335 13999 14020
mp 14012 14014 14021
mp 744 14008 14022
mp 522 13976 14023
subst 13975 335 5 1802 14024
mp 13915 13971 14025
mp 13911 1802 14026
intro 14027
gen 14028
mp 420 13907 14029
intro 14030
dne 14031
mp 13874 1802 14032
intro 14033
gen 14034
mp 13853 13870 14035
intro 14036
dne 14037
mp 768 1802 14038
intro 14039
= 1 764
= 2348 0
spec 49 17 1802
subst 14042 0 5 13252 14043
refl 930
law 14045
subst 14041 930 0 14044 14046
spec 102 1 1802
subst 444 0 930 14047 14048
mp 768 1802 14049
intro 14050
mp 1468 14040 14051
intro 14052
dne 14053
intro 14054
intro 14055
intro 14056
gen 14057
gen 14058
gen 14059
gen 14060
gen 14061
mp 776 13833 14062
intro 14063
spec 411 1 1802
= 142 208
imp 14066 89
all 14067
spec 213 127 1802
mp 13140 14069 1802
= 163 17
* 163 208
= 14072 235
* 161 208
* 127 208
= 14074 14075
= 161 127
imp 14076 14077
* 1028 208
= 14079 236
= 1028 5
imp 14080 14081
all 14082
spec 244 163 1802
spec 14083 17 14084
spec 14078 1 14085
= 10394 335
* 161 448
= 14088 1
* 609 5
* 857 17
= 14091 1
subst 14092 161 759 2335 1802
= 1 14091
* 7413 17
= 14095 1
* 127 932
* 142 754
= 14098 1
* 937 142
spec 10384 142 10385
* 163 142
= 14088 2332
refl 14102
law 14104
subst 14103 163 937 3848 14105
= 1 14088
spec 10395 142 10396
subst 14107 14102 14097 14108 14105
subst 14099 14102 14100 14106 14109
subst 14099 14100 8203 14101 14110
* 127 482
* 142 2047
= 14113 484
refl 14112
law 14115
subst 14114 482 932 12088 14116
spec 12687 5 12688
subst 14096 14112 14097 14117 14118
subst 14096 14097 8203 14111 14119
= 14091 2306
refl 14090
law 14122
subst 14121 609 2773 12693 14123
subst 14092 9630 8203 14120 14124
subst 14094 14090 8203 14125 14123
subst 14089 14100 8203 14101 14106
subst 14089 8203 14090 14126 14127
subst 14089 14090 759 14093 14128
subst 14087 142 208 1802 14129
mp 14073 14086 14130
mp 14071 1802 14131
intro 14132
gen 14133
mp 14068 14070 14134
intro 14135
dne 14136
mp 441 14065 14137
intro 14138
mp 413 1802 14139
intro 14140
gen 14141
mp 720 1802 14142
intro 14143
dne 14144
intro 14145
intro 14146
gen 14147
gen 14148
gen 14149
mp 731 14064 14150
intro 14151
= 8870 161
imp 14153 89
all 14154
imp 14155 89
spec 14154 1 1802
= 14090 1
* 142 163
= 14159 484
refl 9883
law 14161
subst 14160 70 5 1802 14162
= 1 14159
= 14159 1
* 127 2306
* 142 937
= 14167 1
* 1 551
= 12868 59
refl 14169
law 14171
subst 14170 551 764 2851 14172
* 2348 17
spec 8885 17 8886
* 335 17
* 482 127
= 14177 2348
refl 14176
law 14179
subst 14178 335 2348 9047 14180
= 1 14177
spec 8425 17 13789
subst 14182 14176 14166 14183 14180
subst 14168 14176 14174 14181 14184
subst 14168 14174 14169 14175 14185
subst 14168 14169 8181 14173 14186
subst 14160 70 2306 2371 14162
subst 14165 14166 8181 14187 14188
subst 14164 9883 8181 14189 14162
= 9630 1
* 17 2348
= 14097 1
* 2306 127
spec 9592 127 9593
* 70 127
= 14102 2339
refl 14196
law 14198
subst 14197 70 2306 2371 14199
= 1 14102
spec 9575 127 9602
subst 14201 14196 14192 14202 14199
subst 14193 14196 14194 14200 14203
subst 14193 14194 8181 14195 14204
= 14112 335
refl 9610
law 14207
subst 14206 335 2348 9047 14208
spec 8422 1 8428
subst 14191 9610 14192 14209 14210
subst 14191 14192 8181 14205 14211
= 14090 64
refl 717
law 14214
subst 14213 551 764 2851 14215
subst 14158 8513 8181 14212 14216
subst 14158 8181 9883 14190 14217
subst 14158 9883 163 14163 14218
mp 718 14157 14219
intro 14220
mp 14156 1802 14221
intro 14222
gen 14223
mp 443 1802 14224
intro 14225
dne 14226
intro 14227
gen 14228
gen 14229
gen 14230
mp 725 14152 14231
intro 14232
= 484 17
imp 14234 89
all 14235
imp 14236 89
= 451 127
imp 14238 89
all 14239
imp 14240 89
= 8424 17
spec 14239 59 1802
* 448 69
= 14244 1
* 2047 5
= 14246 1
= 14246 64
refl 8423
law 14249
subst 14248 482 127 1802 14250
subst 14247 335 17 1802 14251
= 1 14246
spec 12480 1 12481
subst 14253 8423 8424 14254 14250
subst 14245 8423 17 14252 14255
mp 14242 14243 14256
intro 14257
mp 14241 1802 14258
intro 14259
gen 14260
mp 412 1802 14261
intro 14262
dne 14263
mp 14237 1802 14264
intro 14265
gen 14266
mp 412 1802 14267
intro 14268
dne 14269
intro 14270
intro 14271
gen 14272
gen 14273
gen 14274
mp 716 14233 14275
intro 14276
imp 522 388
all 14278
imp 14279 89
imp 253 14280
imp 14281 89
imp 14282 89
imp 387 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 2423 14288
imp 7048 705
all 14290
spec 708 5 1802
spec 14291 5 14292
spec 14289 1 14293
mp 5797 14294 5799
gen 14295
gen 14296
mp 711 14277 14297
intro 14298
= 25 291
imp 14300 89
all 14301
imp 14302 89
imp 14303 705
all 14304
all 14305
imp 708 14306
all 14307
imp 4280 705
all 14309
all 14310
ind 708
imp 249 269
all 14313
imp 14314 89
imp 92 14315
imp 14316 89
imp 14317 89
imp 253 14318
imp 14319 89
spec 703 1 1802
= 70 17
imp 14322 89
all 14323
imp 14324 89
imp 249 249
imp 253 14326
all 14327
imp 14328 89
imp 14325 14329
imp 14330 89
imp 14331 89
imp 444 14332
imp 14333 89
spec 267 5 1802
mp 4280 14335 1802
subst 354 5 0 14336 2318
spec 277 1 1802
subst 14334 0 5 14337 14338
mp 14320 14321 14339
intro 14340
intro 14341
gen 14342
gen 14343
mp 14311 14312 14344
imp 328 3395
= 336 17
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
imp 313 14351
imp 14352 89
imp 334 14353
imp 14354 89
imp 14346 14355
imp 14356 89
imp 14357 89
all 14358
spec 379 1 1802
spec 378 5 14360
imp 692 89
all 14362
imp 14363 89
imp 539 89
all 14365
imp 6086 705
imp 6240 705
all 14368
spec 14369 1 1802
spec 14367 17 14370
spec 381 127 9355
= 128 582
imp 14373 89
all 14374
imp 14375 89
spec 10049 291 10050
mp 14354 1802 1802
intro 14378
intro 14379
mp 14356 1802 14380
intro 14381
dne 14382
= 0 17
imp 14384 89
spec 5188 17 5189
spec 112 17 1802
mp 4243 14386 14387
subst 206 0 17 1802 5203
mp 328 1802 14389
intro 14390
mp 14385 14388 14391
mp 334 14383 14392
mp 313 1802 1802
intro 14394
intro 14395
mp 14352 14393 14396
intro 14397
dne 14398
mp 313 14377 14399
mp 14376 14400 1802
mp 9153 14372 14401
mp 1172 14371 14402
imp 744 523
all 14404
imp 14405 89
imp 387 14406
imp 14407 89
imp 14408 89
imp 522 14409
imp 14410 89
imp 14411 89
all 14412
imp 14413 89
spec 14412 1 1802
= 17 127
imp 13141 14416
+ 451 127
= 14418 142
imp 14419 89
all 14420
imp 14421 89
imp 14422 89
imp 608 14423
imp 14424 89
imp 1027 14425
imp 14426 89
imp 14417 14427
imp 14428 89
imp 744 253
imp 387 14430
all 14431
imp 14432 89
imp 522 14433
imp 14434 89
imp 14435 89
imp 249 14436
imp 14437 89
imp 14438 14411
imp 14429 14439
= 5 142
imp 13149 14441
+ 980 17
= 14443 448
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
imp 1435 14448
imp 14449 89
imp 1023 14450
imp 14451 89
imp 14442 14452
imp 14453 89
imp 993 253
imp 249 14455
all 14456
imp 14457 89
imp 744 14458
imp 14459 89
imp 14460 89
imp 253 14461
imp 14462 89
imp 993 14430
all 14464
imp 14465 89
imp 522 14466
imp 14467 89
imp 14468 89
imp 744 14469
imp 14470 89
imp 14463 14471
imp 14454 14472
all 14473
= 740 0
imp 14475 663
+ 2104 17
= 14477 127
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
imp 5272 14482
imp 14483 89
imp 1749 14484
imp 14485 89
imp 14476 14486
imp 14487 89
imp 976 253
imp 249 14489
all 14490
imp 14491 89
imp 993 14492
imp 14493 89
imp 14494 89
imp 253 14495
imp 14496 89
imp 976 397
all 14498
imp 14499 89
imp 249 14500
imp 14501 89
imp 14502 89
imp 993 14503
imp 14504 89
imp 14497 14505
imp 14488 14506
all 14507
all 14508
spec 697 127 1802
spec 14509 17 14510
spec 14474 5 14511
spec 14440 1 14512
mp 684 14513 1802
mp 539 14514 1802
mp 692 14415 14515
intro 14516
mp 14414 1802 14517
intro 14518
gen 14519
mp 14366 14403 14520
intro 14521
dne 14522
mp 14364 1802 14523
intro 14524
gen 14525
mp 14359 14361 14526
intro 14527
dne 14528
mp 705 1802 14529
intro 14530
subst 14334 0 5 13252 14338
mp 14320 14321 14532
intro 14533
mp 705 1802 14534
intro 14535
mp 1468 14531 14536
intro 14537
dne 14538
intro 14539
gen 14540
gen 14541
intro 14542
gen 14543
mp 14308 14345 14544
mp 709 14299 14545
intro 14546
imp 522 14430
all 14548
imp 14549 89
imp 522 14550
imp 14551 89
imp 14552 89
imp 387 14553
imp 14554 89
imp 14555 14411
imp 744 388
all 14557
imp 14558 89
imp 253 14559
imp 14560 89
imp 14561 89
imp 522 14562
imp 14563 89
imp 249 14430
all 14565
imp 14566 89
imp 522 14567
imp 14568 89
imp 14569 89
imp 253 14570
imp 14571 89
imp 14564 14572
all 14573
spec 408 17 1802
spec 14574 127 14575
spec 14556 1 14576
+ 142 451
= 460 14578
imp 14579 89
all 14580
imp 14581 89
imp 14582 89
all 14583
imp 14584 89
+ 142 2357
+ 448 980
= 14586 14587
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
all 14592
imp 14593 89
imp 14438 14555
imp 14594 14595
+ 448 2125
+ 127 2104
= 14597 14598
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
all 14603
imp 14604 89
imp 522 14455
all 14606
imp 14607 89
imp 744 14608
imp 14609 89
imp 14610 89
imp 387 14611
imp 14612 89
imp 14613 14463
imp 14605 14614
all 14615
+ 142 1982
+ 127 2081
= 14617 14618
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
imp 387 14489
all 14626
imp 14627 89
imp 993 14628
imp 14629 89
imp 14630 89
imp 249 14631
imp 14632 89
imp 14633 14497
imp 14625 14634
all 14635
all 14636
spec 544 127 1802
spec 14637 5 14638
spec 14616 17 14639
spec 14596 1 14640
imp 13141 329
+ 451 5
= 14643 142
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
imp 618 14648
imp 14649 89
imp 1027 14650
imp 14651 89
imp 14642 14652
imp 14653 89
+ 17 2357
= 14655 14587
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
all 14660
imp 14661 89
imp 14654 14662
imp 353 9313
= 364 448
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
imp 363 14669
imp 14670 89
imp 359 14671
imp 14672 89
imp 14664 14673
imp 14674 89
+ 740 335
= 432 14676
imp 14677 89
all 14678
imp 14679 89
imp 14680 89
all 14681
imp 14682 89
imp 14675 14683
all 14684
spec 660 17 1802
spec 14685 127 14686
spec 14663 5 14687
mp 684 14688 1802
mp 14585 14641 14689
mp 539 14690 1802
mp 531 14577 14691
intro 14692
intro 14693
gen 14694
gen 14695
gen 14696
gen 14697
mp 698 14547 14698
intro 14699
imp 328 206
= 13299 142
imp 14702 89
imp 550 14703
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
imp 334 14708
imp 14709 89
imp 14701 14710
imp 14711 89
imp 14712 89
all 14713
= 314 448
imp 14715 89
imp 313 14716
imp 14717 89
imp 14718 89
all 14719
imp 14720 89
imp 359 14721
imp 14722 89
imp 569 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
spec 577 17 1802
spec 14728 5 14729
+ 448 484
= 483 14731
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
all 14736
imp 14737 89
spec 14736 1 1802
+ 5 70
+ 127 13339
= 14740 14741
spec 652 0 1802
= 432 1
+ 163 17
= 14745 1
* 127 0
+ 142 14747
= 1 14748
= 14748 1
= 14748 143
refl 14741
law 14752
subst 14751 13339 0 13341 14753
subst 14750 4019 127 4025 14754
subst 14749 14741 127 14755 14753
= 5 127
imp 328 14757
+ 335 17
= 14759 142
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
imp 9175 14764
imp 14765 89
imp 334 14766
imp 14767 89
imp 14758 14768
imp 14769 89
imp 662 353
= 162 448
imp 14772 89
imp 618 14773
imp 14774 89
imp 14775 89
all 14776
imp 14777 89
imp 668 14778
imp 14779 89
imp 14771 14780
imp 14781 89
imp 662 9313
+ 484 5
= 14784 448
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
imp 550 14789
imp 14790 89
imp 668 14791
imp 14792 89
imp 14783 14793
imp 14794 89
imp 14795 14702
imp 14782 14796
imp 13141 353
= 3141 740
imp 14799 89
imp 7324 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
imp 1027 14805
imp 14806 89
imp 14798 14807
imp 14808 89
imp 13141 6676
= 14643 740
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
imp 618 14815
imp 14816 89
imp 1027 14817
imp 14818 89
imp 14810 14819
imp 14820 89
imp 14821 620
imp 14809 14822
all 14823
= 552 985
imp 14825 89
imp 550 14826
imp 14827 89
imp 14828 89
all 14829
imp 14830 89
imp 334 14831
imp 14832 89
imp 546 14833
imp 14834 89
imp 328 6450
= 336 985
imp 14837 89
all 14838
imp 14839 89
imp 14840 89
imp 313 14841
imp 14842 89
imp 334 14843
imp 14844 89
imp 14836 14845
imp 14846 89
= 314 740
imp 14847 14848
imp 14835 14849
all 14850
all 14851
spec 648 127 1802
spec 14852 17 14853
spec 14824 1 14854
spec 14797 5 14855
mp 14712 14856 1802
mp 14770 14857 1802
subst 14746 127 14741 14756 14858
+ 2306 5
= 1 14745
= 14745 42
refl 364
law 14863
subst 14862 70 2306 2371 14864
subst 14861 364 14860 14865 14864
+ 5 2306
spec 6923 2306 6924
= 432 25
refl 14740
law 14870
subst 14869 70 2306 2371 14871
subst 14744 14867 14860 14868 14872
subst 14744 14860 364 14866 14873
subst 14744 364 14741 14859 14874
mp 14742 14743 14875
intro 14876
mp 654 14739 14877
intro 14878
mp 14738 1802 14879
intro 14880
gen 14881
mp 14714 14730 14882
intro 14883
dne 14884
intro 14885
gen 14886
gen 14887
gen 14888
mp 661 14700 14889
intro 14890
imp 662 328
= 1636 448
imp 14893 89
imp 618 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
imp 668 14899
imp 14900 89
imp 14892 14901
imp 14902 89
imp 14795 556
imp 14903 14904
imp 668 14905
imp 14821 623
imp 14809 14907
imp 1027 14908
all 14909
imp 14848 89
imp 313 14911
imp 14912 89
imp 14847 14913
imp 14835 14914
imp 334 14915
all 14916
all 14917
spec 642 127 1802
spec 14918 17 14919
spec 14910 5 14920
spec 14906 1 14921
mp 334 14922 14392
mp 563 14923 1802
mp 347 14924 1802
mp 315 1802 1802
intro 14926
intro 14927
mp 317 14925 14928
intro 14929
dne 14930
mp 315 1802 14931
intro 14932
= 1233 1
mp 330 1802 1802
intro 14935
intro 14936
mp 346 1802 14937
intro 14938
dne 14939
mp 328 14940 1802
spec 3 1 1802
= 1233 13
= 551 1
spec 49 5 1802
= 551 2306
subst 14946 17 0 1802 13659
subst 14944 13283 0 14945 14947
refl 314
law 14949
subst 14943 69 0 14948 14950
subst 14934 2 1 14942 14951
subst 14934 1 127 14941 14952
mp 315 1802 14953
intro 14954
mp 726 14933 14955
intro 14956
dne 14957
intro 14958
intro 14959
gen 14960
gen 14961
gen 14962
gen 14963
mp 649 14891 14964
intro 14965
mp 560 1802 1802
intro 14967
intro 14968
mp 562 1802 14969
intro 14970
dne 14971
mp 334 14972 1802
= 1233 142
imp 14974 89
imp 672 14975
imp 14976 89
= 673 448
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
imp 672 14982
imp 14983 89
imp 608 14979
imp 14985 89
= 2396 740
imp 14987 89
imp 7324 14988
imp 14989 89
= 127 1
imp 663 89
imp 14991 14992
+ 609 5
= 14994 448
imp 14995 89
imp 1291 14996
imp 14997 89
= 604 740
imp 14999 89
all 15000
imp 15001 89
+ 857 17
= 15003 740
imp 15004 89
imp 15002 15005
imp 15006 89
= 1759 740
imp 15008 89
imp 7324 15009
imp 15010 89
= 142 5
imp 15012 626
imp 15013 89
imp 15011 15014
imp 15007 15015
= 583 985
imp 15017 89
all 15018
imp 15019 89
+ 1033 127
= 15021 985
imp 15022 89
imp 15020 15023
imp 15024 89
= 7 985
imp 15026 89
all 15027
imp 15028 89
+ 2357 1
= 15030 985
imp 15031 89
imp 15029 15032
imp 15033 89
imp 14991 89
imp 6715 15035
imp 15036 89
imp 15034 15037
imp 15025 15038
all 15039
+ 1055 17
= 15041 972
imp 15042 89
imp 5655 15043
imp 15044 89
= 7 972
imp 15046 89
all 15047
imp 15048 89
+ 2125 1
= 15050 972
imp 15051 89
imp 15049 15052
imp 15053 89
= 740 5
imp 15055 626
imp 15056 89
imp 15054 15057
imp 15045 15058
all 15059
all 15060
= 604 959
imp 15062 89
all 15063
imp 15064 89
* 972 127
+ 15066 17
= 15067 959
imp 15068 89
imp 15065 15069
imp 15070 89
= 7 959
imp 15072 89
all 15073
imp 15074 89
+ 1982 1
= 15076 959
imp 15077 89
imp 15075 15078
imp 15079 89
imp 15080 628
imp 15071 15081
all 15082
all 15083
all 15084
= 610 967
imp 15086 89
imp 608 15087
imp 15088 89
= 619 967
imp 15090 89
imp 618 15091
imp 15092 89
imp 15093 628
imp 15089 15094
all 15095
all 15096
all 15097
all 15098
spec 635 448 1802
spec 15099 142 15100
spec 15085 127 15101
spec 15061 5 15102
spec 15040 1 15103
spec 15016 17 15104
mp 14998 15105 1802
mp 14986 15106 1802
mp 663 1802 1802
intro 15108
intro 15109
mp 14993 15107 15110
intro 15111
dne 15112
subst 14990 5 17 15113 1802
intro 15114
mp 608 1802 1802
mp 14978 15116 1802
intro 15117
mp 14986 15115 15118
mp 614 1802 15119
intro 15120
gen 15121
mp 14980 1802 15122
intro 15123
dne 15124
intro 15125
mp 14981 1802 1802
intro 15127
intro 15128
mp 14983 1802 15129
intro 15130
dne 15131
mp 14981 15126 15132
intro 15133
mp 672 1802 1802
intro 15135
intro 15136
mp 14983 1802 15137
intro 15138
dne 15139
mp 672 15134 15140
intro 15141
imp 662 14441
imp 668 14984
imp 15144 89
imp 15143 15145
mp 15144 1802 1802
intro 15147
intro 15148
mp 15146 1802 15149
intro 15150
dne 15151
mp 668 15152 1802
mp 14984 15142 15153
intro 15154
mp 553 1802 1802
intro 15156
intro 15157
mp 555 1802 15158
intro 15159
dne 15160
mp 553 15155 15161
intro 15162
mp 550 1802 1802
intro 15164
intro 15165
mp 555 1802 15166
intro 15167
dne 15168
mp 550 15163 15169
intro 15170
mp 556 15171 1802
mp 14977 1802 15172
intro 15173
gen 15174
mp 558 14973 15175
intro 15176
dne 15177
intro 15178
intro 15179
intro 15180
gen 15181
gen 15182
gen 15183
gen 15184
mp 643 14966 15185
intro 15186
= 448 208
imp 15188 89
all 15189
spec 284 142 1802
imp 5868 283
imp 7110 15192
spec 11743 183 11744
spec 15193 142 15194
imp 112 289
spec 190 0 1802
spec 15196 17 15197
mp 4243 15198 14387
mp 7106 15195 15199
intro 15116
intro 15201
mp 613 1802 15202
intro 15203
dne 15204
mp 608 15200 15205
mp 1027 15191 15206
= 142 17
imp 624 89
imp 15208 15209
imp 15210 89
= 583 6
imp 15212 89
all 15213
imp 15214 89
* 208 142
+ 15216 127
= 15217 740
imp 15218 89
imp 15215 15219
imp 15220 89
* 208 17
+ 15222 5
= 15223 740
imp 15224 89
imp 188 15225
imp 15226 89
imp 5482 11671
imp 5119 15228
spec 229 142 1802
spec 15229 17 15230
= 604 183
imp 15232 89
all 15233
imp 15234 89
+ 9114 17
= 15236 985
+ 58 142
= 15238 985
imp 15239 1172
imp 15237 15240
imp 15235 15241
= 583 291
imp 15243 89
all 15244
imp 15245 89
+ 10330 127
= 15247 972
+ 10815 448
= 15249 972
imp 15250 219
imp 15248 15251
imp 15246 15252
all 15253
= 1524 582
imp 15255 89
all 15256
imp 15257 89
+ 3803 142
= 15259 959
= 1340 959
imp 15261 219
imp 15260 15262
imp 15258 15263
all 15264
all 15265
= 590 954
= 593 954
imp 15268 219
imp 15267 15269
imp 588 15270
all 15271
all 15272
all 15273
all 15274
spec 602 740 1802
spec 15275 1 15276
spec 6798 5 15277
spec 15266 127 15278
spec 15254 17 15279
spec 15242 142 15280
mp 188 15281 1802
mp 15224 15282 1802
mp 15218 15283 1802
mp 3140 15231 15284
= 1524 183
imp 15286 89
all 15287
imp 15288 89
+ 6942 142
= 15290 985
+ 58 17
= 15292 985
imp 15293 5482
imp 15291 15294
imp 15289 15295
= 3367 291
imp 15297 89
all 15298
imp 15299 89
+ 10330 448
= 15301 972
+ 10815 127
= 15303 972
imp 15304 219
imp 15302 15305
imp 15300 15306
all 15307
= 3632 582
imp 15309 89
all 15310
imp 15311 89
+ 3803 740
= 15313 959
imp 15314 15262
imp 15312 15315
all 15316
all 15317
spec 6798 127 15277
spec 15318 5 15319
spec 15308 142 15320
spec 15296 17 15321
mp 15215 15322 1802
mp 15218 15323 1802
mp 15224 15324 1802
mp 7052 15285 15325
mp 15208 1802 15326
+ 15216 5
= 15217 15328
= 4012 42
imp 15330 15208
spec 6717 5 6718
spec 15331 15216 15332
= 15290 1
= 985 1
= 15236 15292
subst 6676 142 17 15326 6678
refl 15223
law 15338
subst 15336 17 142 15337 15339
= 1 15236
subst 15341 15223 740 1802 15339
subst 15335 15223 15328 15340 15342
subst 15334 740 15328 15343 1802
mp 15329 15333 15344
mp 624 15327 15345
intro 15346
intro 15347
mp 15224 1802 1802
intro 15349
intro 15350
mp 15226 1802 15351
intro 15352
dne 15353
mp 15224 15348 15354
intro 15355
mp 188 1802 1802
intro 15357
intro 15358
mp 15226 1802 15359
intro 15360
dne 15361
mp 188 15356 15362
intro 15363
+ 2348 17
= 15365 985
imp 15366 89
imp 5858 15367
imp 15368 89
subst 15369 448 208 1802 1802
mp 15227 15364 15370
intro 15371
mp 15218 1802 1802
intro 15373
intro 15374
mp 15220 1802 15375
intro 15376
dne 15377
mp 15218 15372 15378
intro 15379
mp 15215 1802 1802
intro 15381
intro 15382
mp 15220 1802 15383
intro 15384
dne 15385
mp 15215 15380 15386
intro 15387
= 1524 5
imp 15389 89
all 15390
imp 15391 89
+ 2332 142
= 15393 985
imp 15394 89
imp 15392 15395
imp 15396 89
subst 15397 448 208 1802 1802
mp 15221 15388 15398
mp 15211 1802 15399
intro 15400
gen 15401
mp 15190 15207 15402
intro 15403
dne 15404
intro 15405
intro 15406
gen 15407
gen 15408
gen 15409
gen 15410
gen 15411
gen 15412
mp 636 15187 15413
intro 15414
s 6722
+ 15416 1
= 15417 6722
imp 15418 89
all 15419
imp 15420 89
spec 196 590 1802
+ 6741 1
= 15423 6722
imp 15424 89
all 15425
imp 15426 89
= 15417 6741
imp 15428 89
all 15429
imp 15430 89
* 3366 127
+ 15432 448
s 15433
+ 15434 1
+ 4059 142
= 15435 15436
imp 15437 89
all 15438
imp 15439 89
+ 15436 1
= 15441 5
imp 15442 89
all 15443
imp 15444 89
= 15435 5
imp 15446 89
all 15447
imp 15448 89
imp 15445 15449
imp 15440 15450
* 3631 142
+ 15452 740
s 15453
+ 15454 1
= 15455 17
imp 15456 89
all 15457
imp 15458 89
= 15455 5
imp 15460 89
all 15461
imp 15462 89
imp 123 15463
imp 15459 15464
all 15465
s 590
spec 140 15467 1802
spec 15466 593 15468
spec 15451 590 15469
+ 6721 584
+ 15471 1
= 15472 6741
imp 15473 89
all 15474
imp 15475 89
= 15417 15471
imp 15477 89
all 15478
imp 15479 89
+ 15432 3366
= 15435 15481
imp 15482 89
all 15483
imp 15484 89
+ 15481 1
= 15486 5
imp 15487 89
all 15488
imp 15489 89
imp 15490 15449
imp 15485 15491
+ 589 582
spec 15466 15493 15468
spec 15492 593 15494
+ 6721 582
+ 15496 1
= 15497 15471
imp 15498 89
all 15499
imp 15500 89
= 15417 15496
imp 15502 89
all 15503
imp 15504 89
+ 15432 584
= 15435 15506
imp 15507 89
all 15508
imp 15509 89
+ 15506 1
= 15511 5
imp 15512 89
all 15513
imp 15514 89
imp 15515 15449
imp 15510 15516
+ 589 291
spec 15466 15518 15468
spec 15517 15493 15519
= 15467 15518
= 15416 1
imp 15522 15449
spec 125 15467 1802
spec 15523 15518 15524
= 1 15496
addS 589 127
law 15527
refl 15518
law 15529
subst 15526 15518 15467 15528 15530
mp 15521 15525 15531
mp 15505 15520 15532
+ 6721 1
= 15534 6721
imp 15535 89
all 15536
imp 15537 89
+ 15432 1
= 15539 15432
imp 15540 89
all 15541
imp 15542 89
+ 15432 5
= 15511 15544
imp 15545 89
all 15546
imp 15547 89
imp 15392 15548
imp 15543 15549
+ 15452 1
= 15551 15452
imp 15552 89
all 15553
imp 15554 89
+ 15452 17
+ 15556 1
+ 15452 5
= 15557 15558
imp 15559 89
all 15560
imp 15561 89
imp 123 15562
imp 15555 15563
all 15564
* 3735 448
+ 15566 1
= 15567 127
imp 15568 89
all 15569
imp 15570 89
+ 15566 17
+ 15572 1
= 15573 150
imp 15574 89
all 15575
imp 15576 89
imp 123 15577
imp 15571 15578
all 15579
all 15580
spec 159 589 1802
spec 15581 589 15582
spec 15565 291 15583
spec 15550 582 15584
spec 107 589 1802
mp 15538 15585 15586
mp 588 15587 1802
mp 15501 15533 15588
mp 15480 15495 15589
+ 5254 1
= 15591 6741
imp 15592 89
all 15593
imp 15594 89
= 15472 5254
imp 15596 89
all 15597
imp 15598 89
= 15486 4059
imp 15600 89
all 15601
imp 15602 89
= 4060 5
imp 15604 89
all 15605
imp 15606 89
imp 15607 15490
imp 15603 15608
+ 15452 3631
+ 15610 1
= 15611 17
imp 15612 89
all 15613
imp 15614 89
= 15611 5
imp 15616 89
all 15617
imp 15618 89
imp 123 15619
imp 15615 15620
all 15621
spec 140 15493 1802
spec 15622 592 15623
spec 15609 593 15624
* 584 183
+ 15626 1
= 15627 5254
imp 15628 89
all 15629
imp 15630 89
= 15472 15626
imp 15632 89
all 15633
imp 15634 89
* 3366 291
= 15486 15636
imp 15637 89
all 15638
imp 15639 89
+ 15636 1
= 15641 5
imp 15642 89
all 15643
imp 15644 89
imp 15645 15490
imp 15640 15646
* 582 6
spec 15622 15648 15623
spec 15647 592 15649
= 15493 15648
= 15471 1
imp 15652 15490
spec 125 15493 1802
spec 15653 15648 15654
= 1 15626
mulS 582 5
law 15657
refl 15648
law 15659
subst 15656 15648 15493 15658 15660
mp 15651 15655 15661
mp 15635 15650 15662
= 1524 584
imp 15664 89
all 15665
imp 15666 89
= 3367 3366
imp 15668 89
all 15669
imp 15670 89
= 15641 5401
imp 15672 89
all 15673
imp 15674 89
imp 5858 15675
imp 15671 15676
= 3632 3631
imp 15678 89
all 15679
imp 15680 89
= 4069 5610
imp 15682 89
all 15683
imp 15684 89
imp 123 15685
imp 15681 15686
all 15687
* 3735 17
+ 15689 1
= 15690 163
imp 15691 89
all 15692
imp 15693 89
imp 123 15694
imp 3740 15695
all 15696
all 15697
spec 172 582 1802
spec 15698 582 15699
spec 15688 6 15700
spec 15677 1 15701
spec 107 582 1802
mp 15667 15702 15703
mp 201 15704 1802
mp 15631 15663 15705
mp 15599 15625 15706
= 593 593
spec 15593 17 1802
mp 15708 15709 6856
intro 15710
mp 15595 15707 15711
mp 15476 15590 15712
mp 15431 15470 15713
= 593 590
= 6741 1
imp 15716 15445
spec 125 593 1802
spec 15717 590 15718
= 1 6722
refl 590
law 15721
subst 15720 590 448 1802 15722
subst 15716 448 590 15723 1802
mp 15715 15719 15724
mp 15427 15714 15725
mp 15421 15422 15726
intro 15727
spec 580 1 1802
spec 579 5 15729
mp 1469 15730 1802
mp 201 15728 15731
intro 15732
dne 15733
intro 15734
intro 15735
intro 15736
gen 15737
gen 15738
gen 15739
gen 15740
gen 15741
gen 15742
mp 603 15415 15743
intro 15744
imp 3395 89
spec 224 5 9353
imp 1107 1103
spec 221 5 1802
spec 15748 1 15749
mp 215 15750 1802
mp 219 15747 15751
spec 2933 1 2934
subst 3395 1 5 1802 3397
mp 119 15753 15754
mp 123 1802 15755
intro 15756
mp 15746 15752 15757
intro 15758
gen 15759
gen 15760
mp 581 15745 15761
intro 15762
= 314 142
imp 15764 89
imp 313 15765
imp 15766 89
imp 15767 89
all 15768
imp 15769 89
imp 15770 89
all 15771
imp 15772 89
imp 283 15773
spec 326 5 1802
spec 15774 1 15775
mp 283 15776 13329
imp 14714 89
imp 662 206
imp 623 89
all 15780
imp 15781 89
imp 668 15782
imp 15783 89
imp 15779 15784
imp 15785 89
imp 15786 89
all 15787
imp 15788 89
spec 15787 5 1802
imp 556 14903
imp 623 14809
all 15792
imp 14913 14835
all 15794
all 15795
spec 567 127 1802
spec 15796 17 15797
spec 15793 5 15798
spec 15791 1 15799
mp 318 15800 1802
mp 563 15790 15801
intro 15802
mp 15789 1802 15803
intro 15804
gen 15805
mp 320 1802 15806
intro 15807
dne 15808
mp 15778 1802 15809
intro 15810
gen 15811
mp 323 15777 15812
intro 15813
dne 15814
mp 576 1802 15815
intro 15816
= 0 0
imp 206 15818
* 5 0
+ 15820 1
= 15821 17
imp 15822 89
imp 363 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
imp 283 15828
imp 15829 89
imp 15819 15830
imp 15831 89
spec 574 0 1802
intro 5203
mp 15819 1802 15834
spec 13163 1 13164
mp 283 15836 1802
mp 4446 15837 13264
intro 15838
dne 15839
intro 15840
mp 15829 15835 15841
intro 15842
mp 15832 15833 15843
intro 15844
mp 576 1802 15845
intro 15846
mp 207 15817 15847
intro 15848
dne 15849
gen 15850
gen 15851
mp 578 15763 15852
intro 15853
spec 13163 17 13164
imp 201 283
imp 11806 15856
spec 11743 208 11744
spec 15857 17 15858
spec 15196 1 15197
mp 112 15860 5191
mp 289 15859 15861
mp 317 1802 14396
intro 15863
dne 15864
mp 313 15862 15865
mp 334 15855 15866
subst 329 17 0 1802 7409
mp 14384 15867 15868
intro 15869
dne 15870
intro 15871
mp 546 1802 15872
spec 557 1 1802
mp 318 15874 1802
intro 15875
intro 15876
mp 560 15873 15877
intro 15878
intro 15879
gen 15880
gen 15881
gen 15882
gen 15883
mp 568 15854 15884
intro 15885
+ 127 69
+ 0 70
= 15887 15888
imp 15889 89
all 15890
imp 15891 89
imp 15892 89
all 15893
imp 15894 89
spec 446 1 1802
spec 445 5 15896
+ 142 69
= 15898 15888
imp 15899 89
all 15900
imp 15901 89
imp 15902 89
all 15903
imp 15904 89
+ 142 70
= 15887 15906
imp 15907 89
all 15908
imp 15909 89
imp 15910 89
all 15911
imp 15912 89
+ 142 163
+ 448 335
= 15914 15915
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
all 15920
imp 15921 89
+ 448 163
+ 17 335
= 15923 15924
imp 15925 89
all 15926
imp 15927 89
imp 15928 89
all 15929
imp 15930 89
= 15914 15924
imp 15932 89
all 15933
imp 15934 89
imp 15935 89
all 15936
imp 15937 89
imp 15931 15938
imp 15922 15939
+ 448 482
= 15941 494
imp 15942 89
all 15943
imp 15944 89
imp 15945 89
all 15946
imp 15947 89
= 15941 485
imp 15949 89
all 15950
imp 15951 89
imp 15952 89
all 15953
imp 15954 89
imp 492 15955
imp 15948 15956
all 15957
spec 480 1 1802
spec 479 5 15959
spec 15958 17 15960
spec 15940 0 15961
+ 127 70
= 15898 15963
imp 15964 89
all 15965
imp 15966 89
imp 15967 89
all 15968
imp 15969 89
= 432 15915
imp 15971 89
all 15972
imp 15973 89
imp 15974 89
all 15975
imp 15976 89
imp 15931 15977
spec 504 1 1802
spec 503 17 15979
spec 15978 5 15980
+ 448 2357
+ 17 980
= 15982 15983
imp 15984 89
all 15985
imp 15986 89
imp 15987 89
all 15988
imp 15989 89
imp 15990 15931
imp 13603 15991
= 335 740
imp 15993 89
all 15994
imp 15995 89
+ 127 2125
+ 17 2104
= 15997 15998
imp 15999 89
all 16000
imp 16001 89
imp 16002 89
all 16003
imp 16004 89
imp 16005 492
imp 15996 16006
all 16007
spec 514 1 1802
spec 513 127 16009
spec 16008 17 16010
spec 15992 5 16011
mp 528 1802 1802
intro 16013
intro 16014
mp 530 1802 16015
intro 16016
dne 16017
mp 387 1802 1802
intro 16019
intro 16020
mp 527 16018 16021
intro 16022
dne 16023
mp 387 16012 16024
mp 459 16025 1802
mp 15970 15981 16026
mp 15913 15962 16027
spec 517 1 1802
spec 516 17 16029
mp 249 1802 1802
intro 16031
intro 16032
mp 530 1802 16033
intro 16034
dne 16035
mp 249 16030 16036
mp 15905 16028 16037
mp 15895 15897 16038
mp 253 1802 16039
mp 387 1802 16024
imp 744 249
imp 522 16042
all 16043
imp 16044 89
imp 13603 16045
imp 16046 89
imp 16047 89
imp 917 16048
mp 16047 1802 1802
intro 16050
intro 16051
mp 16049 1802 16052
intro 16053
dne 16054
mp 16044 1802 1802
intro 16056
intro 16057
mp 16046 16055 16058
intro 16059
dne 16060
spec 16043 1 16061
+ 448 69
= 16063 15888
imp 16064 89
all 16065
imp 16066 89
imp 16067 89
all 16068
imp 16069 89
spec 445 127 15896
= 16063 15906
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
all 16076
imp 16077 89
+ 740 163
= 16079 15915
imp 16080 89
all 16081
imp 16082 89
imp 16083 89
all 16084
imp 16085 89
= 16079 15924
imp 16087 89
all 16088
imp 16089 89
imp 16090 89
all 16091
imp 16092 89
imp 15931 16093
imp 16086 16094
+ 985 482
= 16096 494
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
all 16101
imp 16102 89
= 16096 485
imp 16104 89
all 16105
imp 16106 89
imp 16107 89
all 16108
imp 16109 89
imp 492 16110
imp 16103 16111
all 16112
spec 479 127 15959
spec 16113 17 16114
spec 16095 0 16115
+ 448 70
= 15898 16117
imp 16118 89
all 16119
imp 16120 89
imp 16121 89
all 16122
imp 16123 89
spec 15978 127 15980
= 14597 15998
imp 16126 89
all 16127
imp 16128 89
imp 16129 89
all 16130
imp 16131 89
imp 16132 15931
imp 13427 16133
+ 127 1982
+ 17 2081
= 16135 16136
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
imp 16143 492
imp 13074 16144
all 16145
spec 513 142 16009
spec 16146 17 16147
spec 16134 127 16148
mp 522 16149 1802
+ 142 980
= 15982 16151
imp 16152 89
all 16153
imp 16154 89
imp 16155 89
all 16156
imp 16157 89
+ 740 2125
= 16159 15998
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
all 16164
imp 16165 89
+ 17 2125
+ 740 2104
= 16167 16168
imp 16169 89
all 16170
imp 16171 89
imp 16172 89
all 16173
imp 16174 89
imp 16166 16175
+ 17 1982
= 16177 14618
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
imp 16143 16184
all 16185
spec 504 142 1802
spec 16186 127 16187
spec 16176 17 16188
mp 16158 16189 1802
mp 14594 16150 16190
mp 16124 16125 16191
mp 16078 16116 16192
mp 249 16030 1802
mp 15905 16193 16194
mp 16070 16071 16195
mp 387 16062 16196
mp 522 16197 1802
intro 16198
intro 16199
gen 16200
mp 533 16041 16201
intro 16202
mp 536 16040 16203
intro 16204
intro 16205
intro 16206
gen 16207
gen 16208
gen 16209
gen 16210
mp 545 15886 16211
intro 16212
+ 0 484
= 483 16214
imp 16215 89
all 16216
imp 16217 89
imp 16218 89
all 16219
imp 16220 89
+ 17 14747
= 16222 433
imp 16223 89
all 16224
imp 16225 89
spec 16219 0 1802
+ 5 13339
= 16228 15888
spec 16224 1 1802
= 16222 1
+ 0 163
= 1 16232
= 16232 1
+ 0 2306
spec 3 2306 1802
= 16232 2
refl 15888
law 16238
subst 16237 70 2306 2371 16239
subst 16234 16235 2306 16236 16240
subst 16233 15888 2306 16241 16239
subst 13332 2306 15888 16242 2371
subst 625 70 15888 16243 13348
= 16222 25
refl 16228
law 16246
subst 16245 13339 0 13341 16247
subst 16231 10080 5 10086 16248
subst 16231 5 15888 16244 16249
mp 16229 16230 16250
intro 16251
mp 16226 16227 16252
intro 16253
mp 16221 1802 16254
intro 16255
gen 16256
mp 443 1802 16257
intro 16258
dne 16259
intro 16260
gen 16261
gen 16262
mp 518 16213 16263
intro 16264
+ 127 980
= 14586 16266
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
all 16271
imp 16272 89
+ 142 2104
= 14597 16274
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
all 16279
imp 16280 89
+ 740 1982
+ 448 2081
= 16282 16283
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
all 16288
imp 16289 89
* 985 551
+ 448 16291
= 16292 16274
imp 16293 89
all 16294
imp 16295 89
spec 16288 69 1802
* 740 69
+ 142 16298
* 740 70
+ 127 16300
= 16299 16301
spec 16294 70 1802
= 16292 1
* 2007 5
+ 142 16305
+ 448 2440
= 16307 1
+ 448 2007
= 16309 1
= 14586 1
+ 127 13151
* 2403 5
+ 142 16313
= 16314 1
+ 12493 127
* 985 163
+ 142 16317
= 1 16318
= 16318 1
+ 127 12493
spec 4013 12493 4014
= 16318 143
= 16317 1
* 740 2306
* 985 937
= 16326 1
* 1 2007
* 5 2403
= 16329 59
spec 2218 17 2219
refl 16328
law 16332
subst 16330 2007 7433 16331 16333
* 7749 17
* 5 985
* 16336 1
* 5 2104
= 16337 16338
spec 85 740 2345
spec 16339 17 16340
* 980 17
* 2125 127
= 16343 2348
spec 2218 1 2219
refl 16342
law 16346
subst 16344 980 7749 16345 16347
= 1 16343
spec 2087 1 2088
spec 2128 17 16350
subst 16349 16342 16325 16351 16347
subst 16327 16342 16335 16348 16352
subst 16327 16335 16328 16341 16353
subst 16327 16328 12493 16334 16354
= 16317 2104
refl 16300
law 16357
subst 16356 70 2306 2371 16358
subst 16324 16325 12493 16355 16359
refl 16301
law 16361
subst 16323 16300 12493 16360 16362
subst 16320 16321 16316 16322 16363
subst 16319 16301 16316 16364 16362
= 16314 143
= 16313 1
* 7433 1
* 7930 5
= 16369 1
* 17 7749
* 127 16336
= 16372 1
* 2306 740
spec 9592 740 9593
* 70 740
* 163 985
= 16377 2183
refl 16376
law 16379
subst 16378 70 2306 2371 16380
= 1 16377
spec 9575 740 9602
subst 16382 16376 16371 16383 16380
subst 16373 16376 16374 16381 16384
subst 16373 16374 12493 16375 16385
* 17 980
* 127 2125
= 16388 335
refl 16387
law 16390
subst 16389 980 7749 16345 16391
* 7930 1
* 127 2104
= 16393 16394
spec 8426 740 8427
spec 16395 1 16396
subst 16370 16387 16371 16392 16397
subst 16370 16371 12493 16386 16398
= 16313 64
refl 13151
law 16401
subst 16400 2007 7433 16331 16402
subst 16367 16368 12493 16399 16403
refl 16312
law 16405
subst 16366 13151 12493 16404 16406
subst 16315 16321 16316 16322 16407
subst 16315 16316 16301 16365 16408
+ 142 64
= 14586 16410
= 1 2403
refl 2007
law 16413
subst 16412 2007 448 1802 16414
refl 452
law 16416
subst 16411 448 2007 16415 16417
subst 16311 16312 16301 16409 16418
subst 16310 452 16301 16419 1802
+ 448 2306
= 16307 16421
refl 16306
law 16423
subst 16422 2007 448 1802 16424
subst 16308 450 16301 16420 16425
+ 12460 142
= 1 16307
+ 142 12460
spec 7752 12460 7753
= 16307 3136
= 2440 1
* 7433 5
* 7930 17
= 16434 1
* 17 7431
* 127 7498
= 16437 1
* 930 740
spec 9611 740 9612
* 69 740
* 551 985
= 16442 2183
refl 16441
law 16444
subst 16443 69 930 9743 16445
= 1 16442
spec 9884 740 9885
subst 16447 16441 16436 16448 16445
subst 16438 16441 16439 16446 16449
subst 16438 16439 12460 16440 16450
* 17 2357
* 127 3724
= 16453 335
spec 2218 5 2219
refl 16452
law 16456
subst 16454 2357 7431 16455 16457
spec 16395 5 16396
subst 16435 16452 16436 16458 16459
subst 16435 16436 12460 16451 16460
= 2440 2306
refl 16305
law 16463
subst 16462 2007 7433 16331 16464
subst 16432 16433 12460 16461 16465
subst 16431 16305 12460 16466 16424
subst 16308 16429 16427 16430 16467
subst 16428 16306 16427 16468 16424
= 16292 3136
= 16291 1
* 985 764
= 16472 1
* 17 2403
= 16474 70
refl 12511
law 16476
subst 16475 2007 7433 16331 16477
* 7431 17
* 7498 1
* 17 2104
= 16480 16481
spec 9576 740 9577
spec 16482 17 16483
* 3724 127
= 16485 2348
refl 12524
law 16487
subst 16486 2357 7431 16455 16488
= 1 16485
* 3724 1
* 985 70
= 16491 16492
spec 2087 5 2088
spec 16493 17 16494
subst 16490 12524 12506 16495 16488
subst 16473 12524 16479 16489 16496
subst 16473 16479 12511 16484 16497
subst 16473 12511 12460 16478 16498
= 16291 2104
refl 16298
law 16501
subst 16500 69 930 9743 16502
subst 16471 12506 12460 16499 16503
refl 16299
law 16505
subst 16470 16298 12460 16504 16506
subst 16304 16429 16427 16430 16507
subst 16304 16427 16306 16469 16508
subst 16304 16306 16301 16426 16509
mp 16302 16303 16510
intro 16511
mp 16296 16297 16512
intro 16513
mp 16290 1802 16514
intro 16515
gen 16516
mp 455 1802 16517
intro 16518
dne 16519
mp 16281 1802 16520
intro 16521
gen 16522
mp 458 1802 16523
intro 16524
dne 16525
mp 16273 1802 16526
intro 16527
gen 16528
mp 508 1802 16529
intro 16530
dne 16531
intro 16532
intro 16533
gen 16534
gen 16535
gen 16536
gen 16537
mp 515 16265 16538
intro 16539
spec 14592 1 1802
= 485 483
spec 14580 5 1802
+ 142 2047
= 1 16544
refl 483
law 16546
subst 16545 483 485 1802 16547
mp 16542 16543 16548
intro 16549
mp 14582 16541 16550
intro 16551
mp 14594 1802 16552
intro 16553
gen 16554
mp 488 1802 16555
intro 16556
dne 16557
mp 14585 1802 16558
intro 16559
gen 16560
mp 491 1802 16561
intro 16562
dne 16563
intro 16564
gen 16565
gen 16566
gen 16567
mp 505 16540 16568
intro 16569
= 15982 16266
imp 16571 89
all 16572
imp 16573 89
imp 16574 89
all 16575
imp 16576 89
= 16159 16274
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
+ 985 1982
= 16585 16283
imp 16586 89
all 16587
imp 16588 89
imp 16589 89
all 16590
imp 16591 89
+ 972 2107
+ 740 2504
= 16593 16594
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
all 16599
imp 16600 89
* 972 148
+ 985 16602
= 16603 16283
imp 16604 89
all 16605
imp 16606 89
spec 16599 150 1802
* 985 150
+ 740 16609
* 985 25
+ 142 16611
= 16610 16612
spec 16605 25 1802
= 16603 1
+ 740 2403
+ 16616 2125
+ 985 2449
+ 16618 3741
= 16619 1
+ 448 3724
+ 16621 2125
+ 740 15066
+ 16623 3741
= 16624 1
+ 14597 3724
+ 740 3741
+ 16627 15066
= 16628 1
+ 16274 3724
+ 448 1982
+ 16631 15066
= 16632 1
+ 7498 142
+ 2183 16634
* 972 150
+ 448 16636
= 1 16637
= 16637 1
+ 2183 7498
+ 142 16640
* 5 972
* 127 972
+ 16642 16643
+ 448 16644
= 16645 1
+ 142 7498
+ 2183 16647
+ 448 16643
+ 16642 16649
+ 16642 1
= 16650 16651
spec 7752 7498 7753
refl 16648
law 16654
subst 16652 16647 16634 16653 16655
+ 448 16651
+ 16642 3136
= 16657 16658
+ 740 8
+ 5 5107
= 16660 16661
all 16662
spec 34 142 1802
spec 16663 2183 16664
spec 16659 7498 16665
subst 16646 16648 16635 16656 16666
= 16637 3136
= 16636 1
* 985 42
+ 5 127
* 972 16671
= 16672 1
+ 2104 3724
+ 1982 15066
= 16675 1
+ 2183 3724
+ 16642 15066
= 16678 16651
spec 2096 17 2097
refl 16677
law 16681
subst 16679 3724 7498 16680 16682
+ 1 15066
= 16675 16684
spec 2096 1 2097
refl 16674
law 16687
subst 16685 2104 2183 16686 16688
subst 16676 16677 16640 16683 16689
* 972 8
+ 1982 2081
= 16691 16692
* 959 8
+ 2107 2504
= 16694 16695
all 16696
spec 74 985 1802
spec 16697 1 16698
spec 16693 17 16699
subst 16673 16674 16640 16690 16700
= 16636 2081
spec 3238 1 3239
refl 16611
law 16704
subst 16702 25 42 16703 16705
subst 16669 16670 16640 16701 16706
refl 16612
law 16708
subst 16668 16611 16640 16707 16709
subst 16639 16641 16635 16667 16710
subst 16638 16612 16635 16711 16709
+ 2183 142
+ 16713 7498
+ 16642 448
+ 16715 16643
= 16716 1
+ 16715 1
= 16718 16658
+ 13102 5
+ 16720 1
+ 13102 8
= 16721 16722
all 16723
spec 23 2183 1802
spec 16724 142 16725
spec 16719 7498 16726
subst 16717 16648 16635 16656 16727
+ 16713 3724
+ 16715 15066
= 16730 16718
refl 16729
law 16732
subst 16731 3724 7498 16680 16733
= 16632 16684
= 16631 1
+ 142 2183
spec 7752 2183 7753
= 16631 3136
refl 16274
law 16740
subst 16739 2104 2183 16686 16741
subst 16736 16737 16713 16738 16742
refl 16630
law 16744
subst 16735 16274 16713 16743 16745
subst 16633 16729 16714 16734 16746
subst 16633 16714 16635 16728 16747
subst 16633 16635 16612 16712 16748
= 16628 16684
refl 16626
law 16751
subst 16750 14597 16274 1802 16752
subst 16629 16630 16612 16749 16753
+ 7498 448
+ 16336 16755
= 1 16628
+ 16336 448
+ 16758 7498
+ 13084 740
+ 16760 16643
= 16761 1
+ 448 7498
+ 16336 16763
+ 740 16643
+ 13084 16765
+ 13084 1
= 16766 16767
spec 7691 7498 7692
refl 16764
law 16770
subst 16768 16763 16755 16769 16771
+ 16760 1
+ 13084 5107
= 16773 16774
* 127 959
+ 16776 5
+ 16777 1
+ 16776 8
= 16778 16779
all 16780
spec 23 16336 1802
spec 16781 448 16782
spec 16775 7498 16783
subst 16762 16764 16756 16772 16784
+ 16758 3724
+ 16760 15066
= 16787 16773
refl 16786
law 16789
subst 16788 3724 7498 16680 16790
= 16627 1
+ 448 16336
spec 7691 16336 7692
= 16627 5107
spec 2096 5 2097
refl 14597
law 16797
subst 16795 2125 16336 16796 16798
subst 16792 16793 16758 16794 16799
subst 16750 14597 16758 16800 16752
subst 16629 16786 16759 16791 16801
subst 16629 16759 16756 16785 16802
subst 16757 16626 16756 16803 16752
+ 16755 16336
+ 16643 740
+ 16806 13084
= 16807 1
+ 7498 16758
+ 16643 16767
+ 16643 1
+ 13084 16811
= 16810 16812
* 142 959
+ 16814 8
+ 16814 1
+ 5 16816
= 16815 16817
all 16818
spec 34 7498 1802
spec 16819 16336 16820
spec 16813 448 16821
+ 7498 16793
+ 740 13084
+ 16643 16824
= 16825 16811
refl 16823
law 16827
subst 16826 16793 16758 16794 16828
+ 16806 1
+ 16643 5107
= 16830 16831
+ 16814 5
+ 16833 1
= 16834 16815
all 16835
spec 23 7498 1802
spec 16836 448 16837
spec 16832 16336 16838
subst 16808 16823 16809 16829 16839
subst 16808 16809 16756 16822 16840
+ 16755 2125
+ 16806 3741
= 16843 16830
refl 16842
law 16845
subst 16844 2125 16336 16796 16846
+ 1 3741
= 16624 16848
= 16623 1
= 16623 5107
refl 16621
law 16852
subst 16851 3724 7498 16680 16853
subst 16850 16763 16755 16769 16854
refl 16622
law 16856
subst 16849 16621 16755 16855 16857
subst 16625 16842 16805 16847 16858
subst 16625 16805 16756 16841 16859
subst 16625 16756 16626 16804 16860
subst 16625 16626 16612 16754 16861
= 16619 16848
refl 16617
law 16864
subst 16863 16616 16621 1802 16865
subst 16620 16622 16612 16862 16866
+ 7930 740
+ 16336 16868
= 1 16619
+ 16868 16336
* 142 972
+ 16872 985
+ 16873 13084
= 16874 1
+ 16336 740
+ 7930 16876
+ 16872 16767
+ 16872 1
+ 13084 16879
= 16878 16880
+ 2580 8
+ 2580 1
+ 5 16883
= 16882 16884
all 16885
spec 34 7930 1802
spec 16886 16336 16887
spec 16881 740 16888
+ 740 16336
+ 7930 16890
+ 985 13084
+ 16872 16892
= 16893 16879
+ 1 985
= 5122 16895
spec 15 740 1802
spec 16896 16336 16897
refl 16891
law 16899
subst 16894 16890 16876 16898 16900
+ 16873 1
+ 16872 5122
= 16902 16903
+ 2580 5
+ 16905 1
= 16906 16882
all 16907
spec 23 7930 1802
spec 16908 740 16909
spec 16904 16336 16910
subst 16875 16891 16877 16901 16911
subst 16875 16877 16869 16889 16912
+ 16868 2125
+ 16873 3741
= 16915 16902
refl 16914
law 16917
subst 16916 2125 16336 16796 16918
= 16618 1
+ 740 7930
spec 16896 7930 16897
= 16618 5122
spec 2096 127 2097
refl 16616
law 16925
subst 16923 2403 7930 16924 16926
subst 16920 16921 16868 16922 16927
subst 16863 16616 16868 16928 16865
subst 16620 16914 16871 16919 16929
subst 16620 16871 16869 16913 16930
subst 16870 16617 16869 16931 16865
+ 16336 7930
+ 740 16933
+ 13084 16872
+ 985 16935
= 16936 1
+ 16336 16921
+ 985 16872
+ 13084 16939
= 16940 16767
refl 16938
law 16942
subst 16941 16921 16868 16922 16943
+ 985 16767
+ 13084 5122
= 16945 16946
+ 972 8
+ 5 5350
= 16948 16949
all 16950
spec 34 740 1802
spec 16951 16336 16952
spec 16947 7930 16953
subst 16937 16938 16869 16944 16954
= 16603 5122
= 16602 1
* 985 16671
+ 17 142
* 972 16959
= 16960 1
+ 2125 2403
+ 3741 2449
= 16963 1
+ 16336 2403
+ 13084 2449
= 16966 16767
refl 16965
law 16968
subst 16967 2403 7930 16924 16969
+ 1 2449
= 16963 16971
refl 16962
law 16973
subst 16972 2125 16336 16796 16974
subst 16964 16965 16933 16970 16975
* 972 25
+ 3741 2081
= 16977 16978
spec 16697 5 16698
spec 16979 127 16980
subst 16961 16962 16933 16976 16981
= 16602 2081
spec 4013 5 4014
refl 16609
law 16985
subst 16983 150 16671 16984 16986
subst 16957 16958 16933 16982 16987
refl 16610
law 16989
subst 16956 16609 16933 16988 16990
subst 16615 16934 16869 16955 16991
subst 16615 16869 16617 16932 16992
subst 16615 16617 16612 16867 16993
mp 16613 16614 16994
intro 16995
mp 16607 16608 16996
intro 16997
mp 16601 1802 16998
intro 16999
gen 17000
mp 16277 1802 17001
intro 17002
dne 17003
mp 16592 1802 17004
intro 17005
gen 17006
mp 16280 1802 17007
intro 17008
dne 17009
mp 16584 1802 17010
intro 17011
gen 17012
mp 455 1802 17013
intro 17014
dne 17015
mp 16577 1802 17016
intro 17017
gen 17018
mp 458 1802 17019
intro 17020
dne 17021
intro 17022
intro 17023
gen 17024
gen 17025
gen 17026
gen 17027
mp 481 16570 17028
intro 17029
+ 127 161
= 484 17031
imp 17032 89
all 17033
imp 17034 89
= 484 161
imp 17036 89
all 17037
imp 17038 89
= 451 3247
imp 17040 89
all 17041
imp 17042 89
imp 17043 13423
imp 13607 17044
= 980 18
imp 17046 89
all 17047
imp 17048 89
= 980 17
imp 17050 89
all 17051
imp 17052 89
imp 17049 17053
imp 13431 17054
all 17055
spec 430 127 1802
spec 17056 17 17057
spec 17045 163 17058
= 163 163
spec 17037 5 1802
refl 163
law 17062
mp 17060 17061 17063
intro 17064
mp 17039 17059 17065
= 335 432
spec 17033 1 1802
= 482 1
= 1 17031
refl 432
law 17071
subst 17070 432 433 1802 17072
+ 0 482
= 1 17074
= 17074 1
+ 0 2348
spec 3 2348 1802
= 17074 2
refl 433
law 17080
subst 17079 335 2348 9047 17081
subst 17076 17077 2348 17078 17082
subst 17075 433 2348 17083 17081
subst 17069 2348 433 17084 9047
subst 17069 433 432 17073 17085
mp 17067 17068 17086
intro 17087
mp 17035 17066 17088
mp 509 1802 17089
intro 17090
gen 17091
mp 436 1802 17092
intro 17093
dne 17094
mp 413 1802 17095
intro 17096
gen 17097
mp 439 1802 17098
intro 17099
dne 17100
intro 17101
gen 17102
gen 17103
mp 447 17030 17104
intro 17105
= 335 1688
imp 17107 89
all 17108
imp 17109 89
= 484 18
imp 17111 89
all 17112
imp 17113 89
imp 17114 13443
imp 14237 17115
= 451 18
imp 17117 89
all 17118
imp 17119 89
imp 17120 13607
imp 13921 17121
all 17122
spec 425 17 1802
spec 17123 1 17124
spec 17116 5 17125
mp 421 17126 1802
subst 13443 8 13 7785 1802
mp 17110 17127 17128
intro 17129
intro 17130
gen 17131
gen 17132
gen 17133
mp 431 17106 17134
intro 17135
+ 127 17
= 484 17137
imp 17138 89
all 17139
+ 142 127
+ 17141 1
= 17142 142
imp 17143 89
all 17144
imp 17145 89
spec 102 142 1802
subst 13431 0 17 15868 17147
intro 17148
spec 267 17 1802
+ 0 142
= 3326 17151
imp 17152 89
all 17153
imp 17154 89
+ 0 5
= 3248 17156
imp 17157 89
all 17158
imp 17159 89
= 143 0
imp 17161 89
all 17162
imp 17163 89
imp 17160 17164
+ 1263 1
= 17166 18
imp 17167 89
all 17168
imp 17169 89
imp 17170 5594
all 17171
spec 181 17 1802
spec 17172 0 17173
spec 17165 127 17174
= 17142 17151
imp 17176 89
all 17177
imp 17178 89
= 3326 17141
imp 17180 89
all 17181
imp 17182 89
+ 142 448
+ 17184 1
+ 448 142
= 17185 17186
imp 17187 89
all 17188
imp 17189 89
+ 17186 1
= 17191 5
imp 17192 89
all 17193
imp 17194 89
= 17185 5
imp 17196 89
all 17197
imp 17198 89
imp 17195 17199
imp 17190 17200
+ 0 127
+ 448 740
+ 17203 1
= 17204 17
imp 17205 89
all 17206
imp 17207 89
= 17204 5
imp 17209 89
all 17210
imp 17211 89
imp 123 17212
imp 17208 17213
all 17214
spec 140 3311 1802
spec 17215 17137 17216
spec 17201 17202 17217
= 3311 17137
= 3321 1
imp 17220 17199
spec 125 3311 1802
spec 17221 17137 17222
= 1 17141
spec 4013 17 4014
refl 17137
law 17226
subst 17224 17137 3311 17225 17227
mp 17219 17223 17228
mp 17183 17218 17229
= 143 17151
imp 17231 89
all 17232
imp 17233 89
= 17191 448
imp 17235 89
all 17236
imp 17237 89
imp 4745 17195
imp 17238 17239
+ 740 448
+ 17241 1
= 17242 17
imp 17243 89
all 17244
imp 17245 89
= 17242 5
imp 17247 89
all 17248
imp 17249 89
imp 123 17250
imp 17246 17251
all 17252
spec 140 17137 1802
spec 17253 127 17254
spec 17240 17202 17255
mp 17146 17256 1802
= 127 17202
spec 7090 17202 7091
= 1 17151
spec 3 127 1802
refl 17202
law 17262
subst 17260 17202 127 17261 17263
mp 17258 17259 17264
mp 17234 17257 17265
mp 17179 17230 17266
mp 17155 17175 17267
mp 4284 17150 17268
mp 328 17149 17269
intro 17270
= 17142 449
imp 17272 89
all 17273
imp 17274 89
= 17191 2007
imp 17276 89
all 17277
imp 17278 89
= 2424 5
imp 17280 89
all 17281
imp 17282 89
imp 17283 17195
imp 17279 17284
spec 17253 484 17254
spec 17285 127 17286
= 17137 484
= 17141 1
imp 17289 17195
spec 125 17137 1802
spec 17290 484 17291
= 1 449
refl 484
law 17294
subst 17293 484 17137 1802 17295
mp 17288 17292 17296
mp 17275 17287 17297
= 3141 142
imp 17299 89
all 17300
imp 17301 89
= 1759 2047
imp 17303 89
all 17304
imp 17305 89
= 2424 12636
imp 17307 89
all 17308
imp 17309 89
+ 12636 1
= 17311 5
imp 17312 89
all 17313
imp 17314 89
imp 17315 17283
imp 17310 17316
= 2435 17
imp 17318 89
all 17319
imp 17320 89
= 2435 5
imp 17322 89
all 17323
imp 17324 89
imp 123 17325
imp 17321 17326
all 17327
spec 140 484 1802
spec 17328 482 17329
spec 17317 127 17330
= 3136 448
imp 17332 89
all 17333
imp 17334 89
= 5107 740
imp 17336 89
all 17337
imp 17338 89
= 2424 2357
imp 17340 89
all 17341
imp 17342 89
imp 123 17343
imp 17339 17344
= 5122 985
imp 17346 89
all 17347
imp 17348 89
+ 3724 1
= 17350 2125
imp 17351 89
all 17352
imp 17353 89
imp 123 17354
imp 17349 17355
all 17356
= 5350 127
imp 17358 89
all 17359
imp 17360 89
+ 3741 1
= 17362 163
imp 17363 89
all 17364
imp 17365 89
imp 123 17366
imp 17361 17367
all 17368
all 17369
spec 172 142 1802
spec 17370 142 17371
spec 17357 1 17372
spec 17345 5 17373
spec 107 142 1802
mp 17335 17374 17375
mp 219 17376 15751
mp 17306 17331 17377
= 482 127
imp 2048 17315
spec 125 482 1802
spec 17380 127 17381
mp 17379 17382 1802
mp 17302 17378 17383
mp 1763 17298 17384
mp 17146 17271 17385
mp 14241 1802 17386
intro 17387
= 980 142
imp 17389 89
all 17390
imp 17391 89
spec 17390 1 1802
= 14578 17141
= 8060 4012
= 2357 142
imp 17395 17396
+ 1 3724
= 17398 13
= 3724 5
imp 17399 17400
all 17401
spec 46 451 1802
spec 17402 127 17403
spec 17397 142 17404
= 15982 1
+ 2047 451
+ 12636 2357
= 17408 1
* 448 25
* 740 150
= 17411 1
= 17411 980
refl 17410
law 17414
subst 17413 25 5 1802 17415
subst 17412 449 17141 1802 17416
= 1 17411
* 740 128
+ 12636 980
= 17419 17420
* 985 8
+ 2125 2104
= 17422 17423
all 17424
spec 74 448 1802
spec 17425 17 17426
spec 17421 1 17427
subst 17418 17410 17407 17428 17415
subst 17409 17410 17141 17417 17429
= 15982 8060
= 1 12636
refl 2047
law 17433
subst 17432 2047 142 1802 17434
refl 14578
law 17436
subst 17431 142 2047 17435 17437
subst 17406 17407 17141 17430 17438
mp 17394 17405 17439
mp 14238 17393 17440
intro 17441
mp 17392 1802 17442
intro 17443
gen 17444
mp 122 1802 17445
intro 17446
dne 17447
mp 14241 1802 17448
intro 17449
mp 215 17388 17450
intro 17451
dne 17452
mp 14241 1802 17453
intro 17454
gen 17455
mp 17140 1802 17456
intro 17457
dne 17458
mp 14237 1802 17459
intro 17460
gen 17461
mp 412 1802 17462
intro 17463
dne 17464
intro 17465
intro 17466
gen 17467
gen 17468
gen 17469
mp 426 17136 17470
intro 17471
mp 393 1802 1802
intro 17473
intro 17474
mp 395 1802 17475
intro 17476
dne 17477
mp 253 1802 1802
intro 17479
intro 17480
mp 392 17478 17481
intro 17482
dne 17483
mp 253 1802 17484
mp 395 1802 16033
intro 17486
dne 17487
mp 249 1802 17488
mp 923 1802 1802
intro 17490
intro 17491
mp 925 12998 17492
intro 17493
dne 17494
spec 922 1 17495
mp 387 17496 1802
mp 249 17497 1802
intro 17498
intro 17499
gen 17500
mp 399 17489 17501
intro 17502
mp 402 17485 17503
intro 17504
intro 17505
gen 17506
gen 17507
gen 17508
mp 409 17472 17509
intro 17510
+ 3232 1
= 17512 10076
imp 17513 89
all 17514
imp 17515 89
= 3248 18
imp 17517 89
all 17518
imp 17519 89
imp 17520 4290
all 17521
spec 181 5 1802
spec 17522 1 17523
spec 179 51 17524
= 184 10076
imp 17526 89
all 17527
imp 17528 89
= 17512 183
imp 17530 89
all 17531
imp 17532 89
+ 3234 1
= 17534 291
imp 17535 89
all 17536
imp 17537 89
= 17534 5
imp 17539 89
all 17540
imp 17541 89
imp 5858 17542
imp 17538 17543
+ 4016 1
= 17545 17
imp 17546 89
all 17547
imp 17548 89
= 17545 5
imp 17550 89
all 17551
imp 17552 89
imp 123 17553
imp 17549 17554
all 17555
spec 140 10076 1802
spec 17556 6 17557
spec 17544 3846 17558
= 10076 6
imp 10079 17542
spec 125 10076 1802
spec 17561 6 17562
refl 6
law 17564
subst 11813 6 2808 10096 17565
subst 10079 2808 6 17566 10077
mp 17560 17563 17567
mp 17533 17559 17568
= 7 10076
imp 17570 89
all 17571
imp 17572 89
imp 201 5858
imp 15235 17574
spec 5871 208 5872
spec 17575 3846 17576
mp 188 17577 1802
= 208 3846
imp 10106 201
spec 125 208 1802
spec 17580 3846 17581
subst 10109 3846 279 10108 10123
subst 10106 279 3846 17583 10125
mp 17579 17582 17584
mp 17573 17578 17585
mp 17529 17569 17586
mp 17516 17525 17587
intro 17588
gen 17589
gen 17590
mp 383 17511 17591
intro 17592
imp 347 89
all 17594
imp 17595 89
imp 14795 89
all 17597
imp 17598 89
spec 17597 1 1802
imp 556 14795
imp 623 14821
all 17602
imp 14913 14847
all 17604
all 17605
spec 351 127 1802
spec 17606 17 17607
spec 17603 5 17608
spec 17601 1 17609
mp 318 17610 1802
mp 347 17600 17611
intro 17612
mp 17599 1802 17613
intro 17614
gen 17615
mp 320 1802 17616
intro 17617
dne 17618
mp 17596 1802 17619
intro 17620
gen 17621
mp 323 15777 17622
intro 17623
dne 17624
mp 378 1802 17625
intro 17626
= 5 5
imp 206 17628
+ 59 17
= 17630 17
imp 17631 89
all 17632
imp 17633 89
imp 17634 89
imp 201 17635
imp 17636 89
imp 283 17637
imp 17638 89
imp 17629 17639
imp 17640 89
spec 376 5 1802
intro 2318
mp 17629 1802 17643
mp 17638 17644 15841
intro 17645
mp 17641 17642 17646
intro 17647
mp 378 1802 17648
intro 17649
mp 207 17627 17650
intro 17651
dne 17652
gen 17653
gen 17654
mp 380 17593 17655
intro 17656
mp 330 1802 15872
mp 313 1802 15865
spec 338 5 1802
mp 317 1802 14928
intro 17661
dne 17662
mp 315 17660 17663
intro 17664
mp 340 17659 17665
intro 17666
intro 17667
mp 344 17658 17668
intro 17669
intro 17670
gen 17671
gen 17672
gen 17673
gen 17674
mp 352 17657 17675
intro 17676
imp 14708 89
all 17678
imp 17679 89
imp 14721 89
all 17681
imp 17682 89
= 7 183
imp 17684 89
all 17685
imp 17686 89
+ 10815 5
= 17688 142
imp 17689 89
all 17690
imp 17691 89
imp 17692 89
imp 17687 17693
imp 17694 89
imp 17695 89
all 17696
spec 308 1 1802
spec 307 17 17698
+ 3803 1
= 17700 448
imp 17701 89
imp 9153 17702
imp 17703 89
imp 17704 89
all 17705
imp 17706 89
imp 17707 89
all 17708
imp 17709 89
+ 589 1
= 17711 740
imp 17712 89
imp 9235 17713
imp 17714 89
imp 17715 89
all 17716
imp 17717 89
imp 17718 89
all 17719
imp 17720 89
spec 17719 1 1802
imp 1339 17690
imp 17723 89
spec 17705 5 1802
mp 17689 6900 1802
intro 17726
mp 17724 17725 17727
intro 17728
mp 17707 17722 17729
intro 17730
mp 17721 1802 17731
intro 17732
gen 17733
mp 17691 1802 17734
intro 17735
dne 17736
intro 17737
mp 17692 1802 1802
intro 17739
intro 17740
mp 17694 1802 17741
intro 17742
dne 17743
mp 17692 17738 17744
intro 17745
mp 17687 1802 1802
intro 17747
intro 17748
mp 17694 1802 17749
intro 17750
dne 17751
mp 17687 17746 17752
intro 17753
mp 17695 17754 1802
mp 17710 1802 17755
intro 17756
gen 17757
mp 17697 17699 17758
intro 17759
dne 17760
subst 17683 208 5 10832 17761
mp 17680 1802 17762
intro 17763
gen 17764
mp 211 10814 17765
intro 17766
dne 17767
intro 17768
gen 17769
gen 17770
mp 327 17677 17771
intro 17772
= 297 183
imp 17774 89
all 17775
imp 17776 89
imp 17777 89
imp 295 17778
imp 17779 89
imp 17780 89
all 17781
imp 17782 89
imp 307 17783
all 17784
= 17688 0
imp 17786 89
all 17787
imp 17788 89
imp 17789 89
imp 17687 17790
imp 17791 89
imp 17792 89
all 17793
imp 17794 89
ind 307
+ 58 0
= 17797 0
imp 17798 89
all 17799
imp 17800 89
imp 17801 89
imp 289 17802
imp 17803 89
spec 17793 0 1802
* 208 0
+ 17806 0
= 17807 0
spec 17799 0 1802
* 6 0
+ 17810 0
= 17811 1
mul0 208
law 17813
add0 17806
law 17815
subst 17812 17806 0 17814 17816
mp 17808 17809 17817
intro 17818
mp 17801 11735 17819
intro 17820
mp 17804 17805 17821
intro 17822
mp 17795 17796 17823
+ 592 5
= 17825 291
imp 17826 89
all 17827
imp 17828 89
imp 17829 89
imp 9153 17830
imp 17831 89
imp 17832 89
all 17833
imp 17834 89
mp 301 1802 1802
intro 17836
intro 17837
mp 303 1802 17838
intro 17839
dne 17840
+ 6725 5
= 17842 582
imp 17843 89
all 17844
imp 17845 89
imp 17846 89
imp 9235 17847
imp 17848 89
imp 17849 89
all 17850
imp 17851 89
= 6 291
imp 17853 89
s 183
+ 17855 1
= 17856 582
imp 17857 89
all 17858
imp 17859 89
+ 592 183
= 17861 291
imp 17862 89
all 17863
imp 17864 89
imp 17865 89
imp 17860 17866
imp 17867 89
spec 17850 6 1802
imp 10075 89
+ 4202 1
= 17871 5
imp 17872 89
all 17873
imp 17874 89
imp 17870 17875
imp 5858 17876
spec 225 6 1802
spec 17877 291 17878
mp 5805 17879 1802
mp 17854 17880 1802
mp 17860 1802 17881
+ 296 6
= 17883 183
spec 17863 1 1802
+ 589 183
= 17886 1
s 297
s 6708
= 17889 208
refl 17888
law 17891
subst 17890 297 17 1802 17892
addS 296 5
law 17894
subst 17887 17888 183 17893 17895
mp 17884 17885 17896
intro 17897
mp 17865 17882 17898
intro 17899
mp 17868 17869 17900
intro 17901
mp 17852 1802 17902
intro 17903
+ 592 0
= 17905 291
imp 17906 89
all 17907
imp 17908 89
imp 17909 89
imp 7110 17910
imp 17911 89
spec 17850 0 1802
spec 289 127 1802
mp 7110 1802 17914
* 291 208
+ 17916 0
= 17917 183
spec 17907 208 1802
+ 15648 0
= 17920 1
+ 296 291
= 15493 1
+ 64 1
+ 64 183
= 17924 17925
= 1 582
subst 11813 6 291 1802 17565
refl 291
law 17929
subst 17927 291 6 17928 17930
+ 58 6
refl 17932
law 17933
subst 17926 6 291 17931 17934
subst 17923 17883 183 17896 17935
mulS 291 1
law 17937
add0 17916
law 17939
subst 17921 17916 17922 17938 17940
subst 17921 17922 183 17936 17941
mp 17918 17919 17942
intro 17943
mp 17909 17915 17944
intro 17945
mp 17912 17913 17946
intro 17947
mp 17852 1802 17948
intro 17949
mp 17854 17904 17950
intro 17951
dne 17952
mp 17852 1802 17953
intro 17954
gen 17955
mp 300 17841 17956
intro 17957
dne 17958
intro 17959
mp 303 1802 6884
intro 17961
dne 17962
mp 295 17960 17963
mp 17835 1802 17964
intro 17965
gen 17966
mp 306 1802 17967
intro 17968
dne 17969
intro 17970
gen 17971
mp 17785 17824 17972
gen 17973
mp 309 17773 17974
intro 17975
gen 15861
mp 290 17976 17977
intro 17978
spec 213 1 1802
mp 207 17980 15839
intro 17981
gen 17982
mp 285 17979 17983
intro 17984
mp 102 1802 14048
mp 92 1802 3662
intro 5181
gen 17988
mp 271 17987 17989
intro 17990
mp 274 17986 17991
intro 17992
gen 17993
mp 278 17985 17994
intro 17995
spec 229 1 1802
spec 228 0 17997
mp 266 17998 1802
mp 112 17999 5191
intro 18000
gen 18001
mp 268 17996 18002
intro 18003
intro 13813
intro 18005
gen 18006
intro 18007
gen 18008
gen 18009
mp 263 18004 18010
intro 18011
imp 132 89
= 236 235
= 235 14075
imp 18015 14416
imp 3118 18016
= 14075 236
imp 18018 624
imp 4290 18019
all 18020
spec 241 5 1802
spec 18021 17 18022
spec 18017 1 18023
imp 11770 1172
spec 221 17 1802
spec 18025 5 18026
mp 18013 18027 1802
mp 702 18024 18028
* 127 6
= 1 18030
refl 235
law 18032
subst 18031 235 236 1802 18033
mp 18014 18029 18034
subst 354 5 17 18035 2318
mp 37 1802 18036
intro 18037
= 14075 235
imp 18039 6707
imp 147 18040
* 142 208
= 18042 236
imp 18043 15012
imp 5594 18044
all 18045
spec 241 17 1802
spec 18046 5 18047
spec 18041 1 18048
mp 132 18049 1802
mp 237 18050 1802
mp 37 1802 18051
intro 18052
mp 18013 18038 18053
intro 18054
dne 18055
intro 18056
gen 18057
gen 18058
gen 18059
mp 245 18012 18060
intro 18061
= 11279 0
= 142 143
= 1 4021
refl 4019
law 18066
subst 18065 4019 127 4025 18067
subst 18064 0 1 13264 18068
subst 6343 128 17 1802 18069
intro 18070
= 17924 0
= 8218 0
imp 18073 206
spec 233 64 1802
spec 18074 1 18075
+ 930 5
= 18077 1
= 1 11779
mulS 1 5
law 18080
refl 11279
law 18082
subst 18079 11279 17924 18081 18083
subst 18078 11279 0 1802 18084
mp 18072 18076 18085
mp 206 18071 18086
intro 18087
+ 18030 11279
+ 18030 0
= 18089 18090
+ 1 11779
= 18092 10111
= 11779 0
imp 18093 18094
+ 1 11784
= 18096 13
= 11784 5
imp 18097 18098
all 18099
spec 46 11279 1802
spec 18100 0 18101
spec 18095 18030 18102
* 142 183
+ 18104 11779
= 18105 1
* 128 6
* 3247 183
= 18108 1
* 17 6
* 127 183
= 18111 1
+ 18104 0
= 1 18113
add0 18030
law 18115
refl 18090
law 18117
subst 18114 18090 18030 18116 18118
= 1 18104
refl 18030
law 18121
subst 18120 18030 18110 1802 18122
subst 18112 18030 18090 18119 18123
* 1 183
= 18108 18125
refl 18107
law 18127
subst 18126 128 17 1802 18128
subst 18109 18110 18090 18124 18129
+ 937 127
+ 64 18131
+ 1 18132
= 1 18108
* 3237 2808
+ 5 142
* 18136 3220
= 18137 1
+ 1 64
+ 18139 18131
+ 10343 1
+ 5 8218
= 18141 18142
spec 22 64 7530
spec 18143 18131 18144
* 1 2808
* 127 2808
+ 18146 18147
* 5 3220
* 142 3220
+ 18149 18150
= 18151 1
+ 18139 18147
+ 10343 18150
= 18154 18141
= 18150 1
+ 127 937
spec 4013 937 4014
+ 8380 163
+ 13135 161
= 18160 1
+ 127 163
+ 142 161
= 18163 143
refl 18162
law 18165
subst 18164 163 937 3848 18166
= 18160 3997
refl 18159
law 18169
subst 18168 8380 127 13178 18170
subst 18161 18162 18157 18167 18171
* 142 279
+ 13135 484
= 18173 18174
spec 10417 51 10418
spec 18175 5 18176
subst 18156 18159 18157 18172 18177
subst 18156 18157 18131 18158 18178
refl 18153
law 18180
subst 18155 18147 18131 18179 18181
+ 1 18150
= 18151 18183
= 18149 1
+ 52 64
+ 7580 930
+ 1 930
= 18187 18188
refl 18186
law 18190
subst 18189 52 1 7642 18191
spec 7649 5 7650
subst 18185 18186 18139 18192 18193
refl 18148
law 18195
subst 18184 18146 18139 18194 18196
subst 18152 18153 18140 18182 18197
* 18136 1
+ 59 484
= 18199 18200
spec 79 127 7660
spec 18201 2808 18202
subst 18138 18148 18140 18198 18203
subst 18138 18140 18133 18145 18204
* 3237 6
* 18136 183
= 18207 18199
refl 18206
law 18209
subst 18208 6 2808 10096 18210
spec 4013 1 4014
subst 18126 128 3237 18212 18128
subst 18109 18206 18135 18211 18213
subst 18109 18135 18133 18205 18214
subst 18134 18107 18133 18215 18128
+ 18131 18139
+ 759 142
+ 18218 10343
= 18219 1
+ 64 127
+ 1 18221
+ 937 18222
+ 930 142
+ 5 18224
+ 759 18225
= 18226 1
+ 937 18221
+ 1 18228
+ 759 18224
+ 5 18230
= 18231 8
+ 759 8218
+ 930 3841
= 18233 18234
spec 10539 64 10540
spec 18235 127 18236
refl 18229
law 18238
subst 18232 18228 18132 18237 18239
spec 10539 1 10540
spec 9510 18221 18241
subst 18227 18229 18133 18240 18242
+ 127 18139
+ 937 18244
+ 142 10343
+ 759 18246
= 18247 3841
= 18246 1
+ 127 64
+ 1 18250
+ 142 930
+ 5 18252
= 18253 8
spec 4013 64 4014
refl 18251
law 18256
subst 18254 18250 18221 18255 18257
spec 3227 64 7992
subst 18249 18251 18222 18258 18259
refl 18245
law 18261
subst 18248 18244 18222 18260 18262
+ 18218 1
+ 759 143
= 18264 18265
+ 2940 5
+ 18267 1
= 18268 10535
all 18269
spec 23 937 1802
spec 18270 127 18271
spec 18266 18139 18272
subst 18220 18245 18223 18263 18273
subst 18220 18223 18133 18243 18274
+ 18131 11279
+ 18218 11779
= 18277 18264
= 11779 1
= 11779 59
subst 18280 6 2808 10096 18083
subst 18279 18146 18139 18194 18281
refl 18276
law 18283
subst 18278 11279 18139 18282 18284
= 18105 18092
= 18104 1
= 18104 484
subst 18288 6 2808 10096 18122
subst 18287 18147 18131 18179 18289
refl 18089
law 18291
subst 18286 18030 18131 18290 18292
subst 18106 18276 18217 18285 18293
subst 18106 18217 18133 18275 18294
subst 18106 18133 18107 18216 18295
subst 18106 18107 18090 18130 18296
mp 18091 18103 18297
mp 18063 18088 18298
mp 6707 1802 18299
intro 18300
gen 18301
mp 131 1802 18302
intro 18303
dne 18304
intro 18305
intro 18306
gen 18307
gen 18308
gen 18309
mp 242 18062 18310
intro 18311
+ 5 208
= 18313 0
= 208 0
imp 18314 18315
imp 232 18316
all 18317
= 10111 0
imp 18319 15818
ind 232
mp 18320 18321 15834
= 9 0
nz 8
law 18324
s 18
= 18326 1
+ 17 6
= 1 18328
addS 5 1
law 18330
refl 18313
law 18332
subst 18329 18313 9 18331 18333
subst 18327 18313 0 1802 18334
mp 18323 18325 18335
intro 18336
dne 18337
intro 18338
intro 18339
gen 18340
mp 18318 18322 18341
gen 18342
mp 234 18312 18343
intro 18344
spec 5871 1 5872
spec 9130 5 18346
spec 6242 1 6243
mp 123 18348 1802
mp 202 18349 1802
mp 201 18347 18350
mp 219 18351 1802
mp 5849 5850 18352
intro 18353
dne 18354
intro 18355
intro 18356
gen 18357
gen 18358
mp 230 18345 18359
intro 18360
mp 207 17980 1802
spec 1615 1 1802
= 3485 1
= 1 148
refl 150
law 18366
subst 18365 150 17 1802 18367
subst 329 17 150 18368 7409
= 3485 143
+ 51 3237
+ 127 208
+ 142 6
= 1 18373
= 18373 1
+ 142 2808
= 18376 1
+ 51 3247
= 18378 279
refl 3223
law 18380
subst 18379 128 3237 18212 18381
+ 142 279
+ 51 143
= 18383 18384
spec 7984 51 7985
spec 18385 1 18386
subst 18377 3223 18371 18382 18387
= 18373 143
refl 18372
law 18390
subst 18389 208 279 10125 18391
subst 18375 3222 18371 18388 18392
subst 18374 18372 18371 18393 18391
+ 3982 1
+ 3984 5
= 18396 1
+ 3984 1
= 18398 18384
spec 9523 127 9524
spec 18399 1 18400
subst 18397 3223 18371 18382 18401
= 3485 13
refl 604
law 18404
subst 18403 291 3982 4035 18405
subst 18364 18395 18371 18402 18406
subst 18364 18371 18372 18394 18407
subst 18370 208 5 10832 18408
subst 18364 150 17 18369 18409
mp 1680 18363 18410
intro 18411
mp 1617 1802 18412
intro 18413
gen 18414
mp 211 18362 18415
intro 18416
dne 18417
mp 1683 1802 18418
intro 18419
= 127 128
= 1 4019
refl 10082
law 18423
subst 18422 10082 17 10486 18424
subst 18421 0 1 13264 18425
subst 14991 25 5 1802 18426
mp 37 1802 18427
intro 18428
dne 18429
mp 1683 1802 18430
intro 18431
mp 207 18420 18432
intro 18433
dne 18434
mp 1683 1802 18435
intro 18436
gen 18437
mp 122 1802 18438
intro 18439
dne 18440
intro 18441
intro 18442
gen 18443
gen 18444
mp 226 18361 18445
intro 18446
imp 201 89
= 8 183
imp 18449 89
all 18450
imp 18451 89
imp 18448 18452
all 18453
imp 221 18454
all 18455
imp 112 89
imp 18457 266
all 18458
ind 221
mp 112 1802 5191
intro 18461
dne 18462
intro 18463
gen 18464
mp 18459 18460 18465
spec 190 1 1802
spec 189 17 18467
spec 18025 1 1802
imp 1388 15215
spec 190 17 1802
spec 18470 1 18471
mp 136 18472 1802
subst 5868 208 5 10832 18473
mp 1683 1802 18474
intro 18475
mp 1107 18469 18476
mp 1103 18468 18477
subst 11766 208 5 10832 18478
mp 14303 1802 18479
intro 18480
gen 18481
mp 211 18362 18482
intro 18483
dne 18484
mp 18452 1802 18485
intro 18486
spec 112 6 1802
subst 11695 0 1 13264 18488
mp 18452 1802 18489
intro 18490
mp 207 18487 18491
intro 18492
dne 18493
intro 18494
gen 18495
intro 18496
gen 18497
mp 18456 18466 18498
mp 222 18447 18499
intro 18500
imp 18315 89
= 6 208
imp 18503 89
all 18504
imp 18505 89
imp 18502 18506
imp 213 18507
all 18508
imp 15818 89
= 0 208
imp 18511 89
all 18512
imp 18513 89
imp 18510 18514
ind 213
mp 15818 1802 5203
intro 18517
dne 18518
intro 18519
mp 18515 18516 18520
= 208 208
spec 18504 1 1802
refl 208
law 18524
mp 18522 18523 18525
intro 18526
intro 18527
intro 18528
gen 18529
mp 18509 18521 18530
mp 214 18501 18531
intro 18532
mp 201 18347 1802
spec 124 5 3464
subst 354 5 1 1802 2318
mp 3395 18535 18536
mp 219 18534 18537
mp 5849 5850 18538
intro 18539
intro 18540
gen 18541
gen 18542
mp 205 18533 18543
intro 18544
nz 1
law 18546
= 18313 10080
+ 1 6
= 18549 10111
= 6 0
imp 18550 18551
+ 1 183
= 18553 13
= 183 5
imp 18554 18555
all 18556
spec 46 208 1802
spec 18557 0 18558
spec 18552 5 18559
= 18328 1
= 1 10082
refl 10080
law 18563
subst 18562 10080 5 10086 18564
subst 10060 5 10080 18565 1802
+ 17 2808
= 18567 1
+ 17 279
= 18569 10069
spec 7827 51 7828
spec 18570 1 18571
subst 18568 8993 10057 10067 18572
= 18328 25
subst 18574 208 279 10125 18333
subst 18561 8992 10057 18573 18575
subst 18561 10057 7 10101 18576
subst 18561 7 10080 18566 18577
mp 18548 18560 18578
mp 18315 18547 18579
mp 89 1802 18580
intro 18581
gen 18582
mp 194 1802 18583
intro 18584
dne 18585
intro 18586
gen 18587
mp 197 18545 18588
intro 18589
spec 15233 1 1802
= 3479 208
= 1 150
refl 25
law 18594
subst 18593 25 5 1802 18595
subst 354 5 25 18596 2318
+ 51 42
= 1 1674
= 1674 1
+ 42 51
+ 16671 51
= 18602 1
+ 1 3220
spec 8994 17 8996
+ 1 3232
+ 5 3234
= 18607 8
refl 18606
law 18609
subst 18608 3232 3220 3240 18610
+ 16671 1
= 18612 7825
spec 22 17 7530
spec 18613 51 18614
subst 18603 18606 18604 18611 18615
subst 18603 18604 18598 18605 18616
s 42
= 1 18602
+ 42 0
s 18620
+ 16671 0
s 18622
= 18623 208
add0 42
law 18625
refl 18621
law 18627
subst 18624 18620 42 18626 18628
addS 42 0
law 18630
subst 18603 18621 18618 18629 18631
refl 18601
law 18633
subst 18619 18601 18618 18632 18634
= 1674 208
refl 3536
law 18637
subst 18636 25 42 16703 18638
subst 18600 18618 18601 18635 18639
subst 18600 18601 18598 18617 18640
subst 18599 3536 18598 18641 18638
+ 3982 5
= 18643 1
+ 51 150
= 18645 279
refl 10069
law 18647
subst 18646 25 42 16703 18648
= 18395 3223
spec 9523 17 9524
spec 18650 1 18651
subst 18644 10069 18598 18649 18652
= 3479 13
refl 184
law 18655
subst 18654 183 3220 10496 18656
subst 3541 10068 18598 18653 18657
subst 3541 18598 3536 18642 18658
subst 18592 25 5 18597 18659
mp 185 18591 18660
intro 18661
mp 15235 1802 18662
intro 18663
gen 18664
mp 122 1802 18665
intro 18666
dne 18667
intro 18668
gen 18669
gen 18670
mp 191 18590 18671
intro 18672
spec 145 1 1802
+ 128 5
= 18675 18
= 3248 128
= 3247 127
imp 18677 18678
= 5224 8
= 3356 5
imp 18680 18681
all 18682
spec 40 128 1802
spec 18683 17 18684
spec 18679 5 18685
+ 3247 17
= 18687 1
+ 1 16671
+ 148 5
= 1 18690
= 18690 1
+ 16959 5
= 18693 1
+ 5 3237
spec 32 127 7843
+ 17 3247
= 18697 25
refl 7825
law 18699
subst 18698 128 3237 18212 18700
+ 16959 1
+ 17 143
= 18702 18703
spec 7487 127 7488
spec 18704 1 18705
subst 18694 7825 18695 18701 18706
subst 18694 18695 18689 18696 18707
= 18690 13
refl 174
law 18710
subst 18709 150 16671 16984 18711
subst 18692 18612 18689 18708 18712
subst 18691 174 18689 18713 18711
+ 3237 5
+ 18136 17
= 18716 1
+ 1 150
+ 5 148
= 18719 8
refl 18718
law 18721
subst 18720 150 16671 16984 18722
+ 18136 1
= 18724 3226
spec 22 127 7530
spec 18725 5 18726
subst 18717 18718 18689 18723 18727
= 18687 42
refl 18675
law 18730
subst 18729 128 3237 18212 18731
subst 18688 18715 18689 18728 18732
subst 18688 18689 174 18714 18733
subst 18688 174 18 1802 18734
mp 18676 18686 18735
mp 129 18674 18736
intro 18737
mp 147 1802 18738
intro 18739
gen 18740
mp 177 1802 18741
intro 18742
dne 18743
intro 18744
gen 18745
gen 18746
gen 18747
mp 182 18673 18748
intro 18749
= 2981 161
imp 18751 89
all 18752
imp 18753 89
= 2991 1028
imp 18755 89
all 18756
imp 18757 89
+ 937 484
+ 1028 18759
= 18760 161
spec 18756 18759 1802
+ 759 64
+ 2986 18763
= 18764 2348
= 1 3372
refl 1263
law 18767
subst 18766 1263 142 1802 18768
subst 6676 142 1263 18769 6678
* 3372 5
+ 759 18771
+ 2986 18772
* 3372 1
= 18773 18774
= 1 3247
refl 128
law 18777
subst 18776 128 17 1802 18778
subst 329 17 128 18779 7409
= 18773 1
+ 937 2940
+ 2332 18782
+ 64 18783
* 1263 128
* 3372 3247
= 1 18786
= 18786 1
+ 5 448
* 18789 3237
+ 17 740
* 18791 18136
= 18792 1
+ 64 937
+ 2332 2940
+ 18794 18795
+ 930 759
+ 7431 12073
+ 18797 18798
= 18799 1
+ 937 18795
+ 64 18801
+ 759 18798
+ 930 18803
= 18804 8218
+ 759 7458
+ 7431 3841
= 18806 18807
spec 10539 2332 10540
spec 18808 2940 18809
refl 18802
law 18811
subst 18805 18801 18783 18810 18812
+ 18797 1
= 18814 18234
spec 8327 937 8328
spec 18815 18795 18816
subst 18800 18802 18784 18813 18817
* 5 3237
* 448 3237
+ 18819 18820
* 17 18136
* 740 18136
+ 18822 18823
= 18824 1
+ 18794 18820
+ 18797 18823
= 18827 18814
= 18823 1
+ 451 1028
+ 2357 2986
= 18831 1
+ 2332 1028
+ 7431 2986
= 18834 7458
refl 18833
law 18836
subst 18835 1028 2940 12076 18837
+ 1 2986
= 18831 18839
refl 18830
law 18841
subst 18840 451 2332 8056 18842
subst 18832 18833 18795 18838 18843
* 740 8
+ 2357 980
= 18845 18846
spec 17425 1 17426
spec 18847 127 18848
subst 18829 18830 18795 18844 18849
refl 18826
law 18851
subst 18828 18820 18795 18850 18852
+ 1 18823
= 18824 18854
= 18822 1
+ 59 937
+ 69 759
= 18858 3842
refl 18857
law 18860
subst 18859 59 64 9568 18861
spec 7597 1 7598
spec 72 127 18863
subst 18856 18857 18794 18862 18864
refl 18821
law 18866
subst 18855 18819 18794 18865 18867
subst 18825 18826 18796 18853 18868
* 18791 1
+ 70 980
= 18870 18871
* 150 1
+ 335 59
= 18873 18874
all 18875
spec 80 5 1802
spec 18876 448 18877
spec 18872 3237 18878
subst 18793 18821 18796 18869 18879
subst 18793 18796 18784 18818 18880
* 18789 128
* 18791 3247
= 18883 18870
refl 18882
law 18885
subst 18884 128 3237 18212 18886
* 1 3247
= 18786 18888
spec 7691 5 7692
refl 18785
law 18891
subst 18889 1263 18789 18890 18892
subst 18788 18882 18790 18887 18893
subst 18788 18790 18784 18881 18894
subst 18787 18785 18784 18895 18892
+ 2332 937
+ 64 18897
+ 2940 18898
+ 7431 759
+ 930 18900
+ 12073 18901
= 18902 1
+ 2940 18897
+ 64 18904
+ 12073 18900
+ 930 18906
= 18907 8218
= 18906 1
+ 2940 937
+ 2332 18910
+ 12073 759
+ 7431 18912
= 18913 7458
+ 12073 1
+ 1 12073
= 18915 18916
spec 15 2940 1802
spec 18917 937 18918
refl 18911
law 18920
subst 18914 18910 18782 18919 18921
+ 12073 7458
+ 7431 18915
= 18923 18924
+ 1756 8
+ 1756 1
+ 5 18927
= 18926 18928
all 18929
spec 34 2940 1802
spec 18930 2332 18931
spec 18925 937 18932
subst 18909 18911 18783 18922 18933
refl 18905
law 18935
subst 18908 18904 18783 18934 18936
+ 12073 8218
+ 930 18915
= 18938 18939
spec 18930 64 18931
spec 18940 18897 18941
subst 18903 18905 18784 18937 18942
+ 937 2864
+ 2940 18944
+ 12073 18772
= 18946 18915
= 18772 1
+ 64 2332
+ 937 18949
+ 930 7431
+ 759 18951
= 18952 1
+ 937 2332
+ 64 18954
+ 759 7431
+ 930 18956
= 18957 8218
spec 3843 2332 3844
refl 18955
law 18960
subst 18958 18954 18897 18959 18961
spec 18235 2332 18236
subst 18953 18955 18898 18962 18963
= 18772 3841
= 18771 1
* 18789 1
* 18791 5
= 18968 1
+ 59 451
+ 69 2357
= 18971 1
+ 64 451
+ 930 2357
= 18974 8218
refl 18973
law 18976
subst 18975 451 2332 8056 18977
= 18971 8060
refl 18970
law 18980
subst 18979 59 64 9568 18981
subst 18972 18973 18949 18978 18982
spec 18872 1 18878
subst 18969 18970 18949 18983 18984
= 18771 64
refl 2864
law 18987
subst 18986 1263 18789 18890 18988
subst 18966 18967 18949 18985 18989
refl 18944
law 18991
subst 18965 2864 18949 18990 18992
subst 18948 18950 18898 18964 18993
refl 18945
law 18995
subst 18947 18944 18898 18994 18996
+ 1 18772
= 18773 18998
+ 1028 18944
refl 19000
law 19001
subst 18999 1028 2940 12076 19002
subst 18781 18945 18899 18997 19003
subst 18781 18899 18784 18943 19004
subst 18781 18784 18785 18896 19005
subst 18775 128 17 18780 19006
subst 18765 1263 142 18770 19007
mp 18761 18762 19008
intro 19009
mp 18758 1802 19010
intro 19011
gen 19012
mp 131 1802 19013
intro 19014
dne 19015
mp 18754 1802 19016
intro 19017
gen 19018
mp 146 1802 19019
intro 19020
dne 19021
intro 19022
intro 19023
gen 19024
gen 19025
gen 19026
gen 19027
mp 173 18750 19028
intro 19029
+ 3567 1
= 19031 148
imp 19032 89
all 19033
imp 19034 89
+ 3580 1
= 19036 3567
imp 19037 89
all 19038
imp 19039 89
+ 3567 8
= 19041 148
spec 19038 8 1802
+ 3580 18
= 19044 3237
+ 3372 1
= 19044 19046
= 19044 1
+ 127 448
+ 5 19049
+ 1 19050
+ 1263 128
+ 3372 3247
= 1 19053
= 19053 1
+ 18789 3237
+ 18791 18136
= 19057 1
+ 1 19049
+ 5 19059
spec 32 19049 7843
+ 448 3237
+ 5 19062
+ 740 18136
+ 17 19064
= 19065 25
= 19064 1
+ 1 3567
+ 5 3580
= 19069 8
spec 7691 127 7692
refl 19068
law 19072
subst 19070 3567 19049 19071 19073
+ 985 8
+ 5 5122
= 19075 19076
all 19077
spec 34 448 1802
spec 19078 1 19079
spec 16662 127 19080
subst 19067 19068 19059 19074 19081
refl 19063
law 19083
subst 19066 19062 19059 19082 19084
+ 18791 1
+ 17 5107
= 19086 19087
spec 7487 448 7488
spec 19088 3237 19089
subst 19058 19063 19060 19085 19090
subst 19058 19060 19051 19061 19091
+ 18789 128
+ 18791 3247
= 19094 19086
refl 19093
law 19096
subst 19095 128 3237 18212 19097
+ 1 3247
= 19053 19099
refl 19052
law 19101
subst 19100 1263 18789 18890 19102
subst 19055 19093 19056 19098 19103
subst 19055 19056 19051 19092 19104
subst 19054 19052 19051 19105 19102
+ 19049 13
+ 142 740
+ 19108 1688
= 19109 1
+ 1 18789
+ 127 19111
+ 5 18791
+ 142 19113
= 19114 1
+ 127 18789
+ 1 19116
+ 142 18791
+ 5 19118
= 19119 8
+ 142 25
= 19121 18703
spec 7984 5 7985
spec 19122 448 19123
refl 19117
law 19125
subst 19120 19116 19050 19124 19126
spec 3227 18789 7992
subst 19115 19117 19051 19127 19128
+ 448 13
+ 127 19130
+ 740 1688
+ 142 19132
= 19133 143
= 19132 1
+ 1 1263
+ 5 3372
= 19137 8
refl 19136
law 19139
subst 19138 1263 18789 18890 19140
spec 16662 5 19080
subst 19135 19136 19111 19141 19142
refl 19131
law 19144
subst 19134 19130 19111 19143 19145
+ 19108 1
+ 142 5107
= 19147 19148
= 17166 7981
all 19150
spec 23 127 1802
spec 19151 448 19152
spec 19149 13 19153
subst 19110 19131 19112 19146 19154
subst 19110 19112 19051 19129 19155
+ 19049 8
+ 19108 18
= 19158 19147
refl 19157
law 19160
subst 19159 8 13 7785 19161
+ 1 18
= 19044 19163
refl 19041
law 19165
subst 19164 3567 19049 19071 19166
subst 19048 19157 19107 19162 19167
subst 19048 19107 19051 19156 19168
subst 19048 19051 19052 19106 19169
subst 19047 128 17 18780 19170
subst 19045 1263 142 18770 19171
mp 19042 19043 19172
intro 19173
mp 19040 1802 19174
intro 19175
gen 19176
mp 131 1802 19177
intro 19178
dne 19179
mp 19035 1802 19180
intro 19181
gen 19182
mp 146 1802 19183
intro 19184
dne 19185
intro 19186
intro 19187
gen 19188
gen 19189
gen 19190
gen 19191
mp 160 19030 19192
intro 19193
= 3225 17
spec 3138 8 1802
+ 448 18
= 19197 1
= 19197 13
= 1 3356
subst 19200 3247 127 1802 5395
subst 9313 127 3247 19201 13168
+ 1 18136
+ 3356 5
= 1 19204
= 19204 1
+ 5601 5
= 19207 1
+ 5 4012
spec 32 142 7843
+ 17 1263
= 19211 25
spec 7752 1 7753
refl 3226
law 19214
subst 19212 143 4012 19213 19215
+ 5601 1
+ 17 3136
= 19217 19218
spec 7487 142 7488
spec 19219 1 19220
subst 19208 3226 19209 19216 19221
subst 19208 19209 19203 19210 19222
= 19204 13
spec 7752 5 7753
refl 3248
law 19226
subst 19224 3247 18136 19225 19227
subst 19206 18724 19203 19223 19228
subst 19205 3248 19203 19229 19227
+ 142 13
+ 448 1688
= 19232 1
+ 5 3356
= 19234 8
refl 19099
law 19236
subst 19235 3247 18136 19225 19237
spec 16663 1 16664
spec 7983 5 19239
subst 19233 19099 19203 19238 19240
= 19197 3136
refl 3225
law 19243
subst 19242 8 13 7785 19244
subst 19198 19231 19203 19241 19245
subst 19198 19203 3248 19230 19246
subst 19199 3247 127 19202 19247
subst 19198 128 17 18780 19248
mp 19195 19196 19249
intro 19250
mp 3140 1802 19251
intro 19252
gen 19253
mp 131 1802 19254
intro 19255
dne 19256
mp 4290 1802 19257
intro 19258
gen 19259
mp 131 1802 19260
intro 19261
dne 19262
intro 19263
intro 19264
gen 19265
gen 19266
gen 19267
mp 141 19194 19268
intro 19269
= 10080 1
spec 121 0 1802
= 10082 1
subst 19273 5 1 1802 10086
mp 19271 19272 19274
intro 19275
intro 19276
gen 19277
gen 19278
mp 126 19270 19279
intro 19280
= 3846 208
spec 115 51 1802
= 1 6
subst 19284 208 279 10125 18525
subst 10110 279 208 19285 10108
mp 19282 19283 19286
intro 19287
gen 19288
mp 118 19281 19289
intro 19290
spec 110 1 1802
mp 3 19292 14942
intro 19293
gen 19294
mp 113 19291 19295
intro 19296
= 10111 1
spec 105 0 1802
mp 19298 19299 10115
intro 19300
gen 19301
mp 108 19297 19302
intro 19303
* 1 0
= 19305 0
spec 100 0 1802
mul0 1
law 19308
mp 19306 19307 19309
intro 19310
gen 19311
mp 103 19304 19312
intro 19313
spec 95 1 1802
mp 56 19315 8112
intro 19316
gen 19317
mp 98 19314 19318
intro 19319
spec 90 51 1802
mp 53 19321 7642
intro 19322
gen 19323
mp 93 19320 19324
intro 19325
* 69 208
* 17 236
= 19327 19328
imp 84 19329
all 19330
* 59 0
* 5 19305
= 19332 19333
ind 84
* 69 0
= 19336 1
= 13339 70
= 1 15820
refl 19305
law 19340
subst 19339 19305 0 19309 19341
refl 15820
law 19343
subst 19338 0 19305 19342 19344
= 1 13339
mul0 5
law 19347
subst 19346 15820 0 19348 19344
subst 4446 15820 19333 19345 19349
mul0 59
law 19351
subst 19337 0 19333 19350 19352
mp 19334 19335 19353
* 551 6
= 19355 1
+ 82 69
* 551 5
+ 19358 551
= 19359 1
+ 83 69
+ 10754 551
= 19362 1
+ 59 5
* 17 19364
+ 69 17
* 127 19366
= 19367 335
= 1 18110
mulS 5 1
law 19370
refl 236
law 19372
subst 19369 236 19364 19371 19373
refl 19365
law 19375
subst 19368 19364 236 19374 19376
= 1 19367
* 127 314
+ 10754 335
= 19379 19380
spec 8393 59 8394
spec 19381 5 19382
subst 19378 19365 19361 19383 19376
subst 19363 19365 19328 19377 19384
= 19359 9867
refl 19357
law 19387
subst 19386 82 83 1802 19388
subst 19360 19361 19328 19385 19389
mulS 69 1
law 19391
subst 19356 19357 19328 19390 19392
intro 19393
gen 19394
mp 19331 19354 19395
gen 19396
gen 19397
mp 87 19326 19398
intro 19399
* 17137 5
= 19401 1
* 1 18
* 5 17137
= 19404 1
+ 2306 64
+ 937 930
= 19407 1
+ 70 64
+ 163 930
= 19410 13299
spec 66 1 1802
spec 65 5 19412
refl 19409
law 19414
subst 19411 64 59 19413 19415
= 19407 18188
spec 65 17 19412
refl 19406
law 19419
subst 19417 2306 70 19418 19420
subst 19408 19409 77 19416 19421
* 5 128
+ 937 59
= 19423 19424
spec 73 17 7634
spec 19425 5 19426
subst 19405 19406 77 19422 19427
* 17137 1
* 1 17137
= 19429 19430
spec 66 18 1802
spec 19431 1 19432
subst 19402 19403 77 19428 19433
gen 19434
gen 19435
gen 19436
mp 81 19400 19437
intro 19438
* 17 18313
+ 69 235
= 19440 19441
imp 72 19442
all 19443
* 5 10111
+ 59 15820
= 19445 19446
ind 72
* 17 10080
= 19449 1
= 69 1
+ 59 0
+ 69 0
= 19453 314
refl 19452
law 19455
subst 19454 0 15820 19349 19456
= 1 19453
add0 59
law 19459
subst 19458 19452 59 19460 19456
subst 19451 19452 19446 19457 19461
= 19449 70
refl 19445
law 19464
subst 19463 10111 1 10115 19465
subst 19450 59 19446 19462 19466
mp 19447 19448 19467
* 127 18328
= 19469 1
* 17 9
* 127 18326
= 19472 1
+ 68 17
* 127 18
+ 19475 127
= 19476 1
+ 71 17
+ 551 163
+ 19479 127
= 19480 1
+ 70 17
+ 69 19482
+ 163 127
+ 551 19484
= 19485 552
mulS 17 1
law 19487
subst 18031 235 19482 19488 18033
refl 19483
law 19490
subst 19486 19482 235 19489 19491
+ 19479 1
+ 551 13299
= 19493 19494
+ 14994 1
+ 609 8
= 19496 19497
all 19498
spec 23 69 1802
spec 19499 70 19500
spec 19495 17 19501
subst 19481 19483 19441 19492 19502
= 19476 3237
refl 19474
law 19505
subst 19504 68 71 1802 19506
subst 19477 19478 19441 19503 19507
mulS 17 8
law 19509
subst 19473 19474 19441 19508 19510
= 19469 335
refl 19440
law 19513
subst 19512 18313 9 18331 19514
subst 19470 19471 19441 19511 19515
intro 19516
gen 19517
mp 19444 19468 19518
gen 19519
gen 19520
mp 75 19439 19521
intro 19522
= 236 11606
imp 65 19524
all 19525
= 19305 48
ind 65
= 15820 1
subst 13284 48 0 13282 13286
subst 19529 0 48 19530 19309
mp 19527 19528 19531
= 18110 1
= 19366 1
+ 64 5
* 6 17
= 1 19536
spec 62 1 1802
spec 61 5 19538
refl 11606
law 19540
subst 19537 11606 19535 19539 19541
= 19366 42
refl 19364
law 19544
subst 19543 59 64 1802 19545
subst 19534 19535 11606 19542 19546
subst 19533 19364 11606 19547 19371
intro 19548
gen 19549
mp 19526 19532 19550
gen 19551
mp 67 19523 19552
intro 19553
* 6 208
+ 236 208
= 19555 19556
imp 61 19557
all 19558
+ 19305 0
= 17806 19560
ind 61
= 17810 1
+ 15820 0
= 1 19564
add0 19305
law 19566
refl 19560
law 19568
subst 19565 19560 19305 19567 19569
subst 4446 19305 19560 19570 19342
subst 19563 0 19560 19571 17814
mp 19561 19562 19572
* 183 6
= 19574 1
+ 10330 183
= 19576 1
+ 60 6
+ 69 5
+ 19579 183
= 19580 1
+ 60 5
s 19582
+ 19579 17
s 19584
= 19585 1
+ 19364 1
s 19587
+ 19366 5
s 19589
= 19590 1
+ 19364 208
+ 19366 6
= 19593 18549
refl 19592
law 19595
subst 19594 19364 236 19374 19596
= 1 19593
addS 19364 1
law 19599
subst 19598 19592 19588 19600 19596
subst 19591 19592 19556 19597 19601
= 19585 208
+ 19579 1
+ 314 5
= 19604 19605
+ 1233 1
+ 552 5
= 19607 19608
all 19609
spec 29 59 1802
spec 19610 1 19611
spec 19606 5 19612
refl 19583
law 19614
subst 19603 19582 19587 19613 19615
subst 19586 19588 19556 19602 19616
addS 60 5
law 19618
subst 19581 19583 19556 19617 19619
= 19576 18553
subst 19621 58 60 1802 17934
subst 19577 19578 19556 19620 19622
mulS 6 1
law 19624
subst 19575 17932 19556 19623 19625
intro 19626
gen 19627
mp 19559 19573 19628
gen 19629
mp 63 19554 19630
intro 19631
* 51 208
= 19633 208
imp 56 19634
all 19635
* 51 0
= 19637 0
ind 56
mul0 51
law 19640
mp 19638 19639 19641
* 51 6
= 19643 1
+ 55 51
+ 3987 51
= 19646 1
+ 55 0
s 19648
+ 3987 0
s 19650
= 19651 1
s 55
s 3987
= 19654 208
refl 19653
law 19656
subst 19655 55 1 1802 19657
= 19651 208
add0 55
law 19660
refl 19649
law 19662
subst 19659 19648 55 19661 19663
subst 19652 19653 208 19658 19664
addS 55 0
law 19666
subst 19647 19649 208 19665 19667
mulS 51 1
law 19669
subst 19644 19645 208 19668 19670
intro 19671
gen 19672
mp 19636 19642 19673
mp 57 19632 19674
intro 19675
= 7580 1
+ 19305 1
+ 15820 5
= 19679 1
= 19679 13
refl 19678
law 19682
subst 19681 19305 0 19309 19683
subst 19680 2 1 14942 19684
mulS 1 0
law 19686
subst 19677 19678 1 19685 19687
gen 19688
mp 54 19676 19689
intro 19690
* 0 208
= 19692 0
imp 49 19693
all 19694
* 0 0
= 19696 0
ind 49
mul0 0
law 19699
mp 19697 19698 19700
* 0 6
= 19702 1
+ 48 0
+ 13283 0
= 19705 1
add0 48
law 19707
subst 19706 48 0 1802 19708
mulS 0 1
law 19710
subst 19703 19704 0 19709 19711
intro 19712
gen 19713
mp 19695 19701 19714
mp 50 19691 19715
intro 19716
= 128 25
imp 19718 6707
= 143 8
imp 19720 15012
all 19721
spec 40 17 1802
spec 19722 5 19723
spec 19719 1 19724
= 150 1
= 16671 1
spec 14 5 10107
subst 19727 13 8 19728 1802
subst 19726 42 8 19729 16703
mp 36 19725 19730
intro 19731
gen 19732
gen 19733
gen 19734
mp 47 19717 19735
intro 19736
+ 17 208
= 19738 18313
imp 19739 37
imp 38 19740
all 19741
= 10080 10111
imp 19743 119
ind 38
subst 19273 10111 1 10115 1802
subst 625 10080 1 19746 18565
intro 19747
mp 19744 19745 19748
= 3536 9
inj 25 8
law 19751
+ 127 6
= 19753 1
subst 19754 18313 9 18331 1802
= 1 19753
addS 17 1
law 19757
refl 19738
law 19759
subst 19756 19738 3536 19758 19760
subst 18600 19738 9 19755 19761
mp 19750 19752 19762
mp 36 1802 19763
intro 19764
intro 19765
gen 19766
mp 19742 19749 19767
gen 19768
gen 19769
mp 41 19737 19770
intro 19771
+ 127 18
= 19773 1
+ 17137 5
= 19775 1
+ 1688 1
= 3312 8245
spec 7487 17 7488
spec 19778 1 19779
= 19775 13
spec 3238 5 3239
refl 19
law 19783
subst 19781 18 1688 19782 19784
subst 19776 19777 31 19780 19785
= 1 19775
+ 17137 1
= 19788 8244
spec 3250 5 3251
spec 19789 1 19790
subst 19787 19 20 19791 19784
subst 19774 19 31 19786 19792
gen 19793
gen 19794
gen 19795
mp 35 19772 19796
intro 19797
+ 17 13
+ 150 17
= 1 19800
spec 3250 1 3251
spec 7486 5 19802
refl 26
law 19804
subst 19801 26 19799 19803 19805
= 19773 128
refl 20
law 19808
subst 19807 8 13 7785 19809
subst 19774 19799 26 19806 19810
subst 19776 20 26 19811 19791
gen 19812
gen 19813
gen 19814
mp 30 19798 19815
intro 19816
+ 18 208
+ 17 18313
= 19818 19819
imp 21 19820
all 19821
+ 8 0
+ 5 10111
= 19823 19824
ind 21
+ 18 0
= 19827 1
= 18 25
= 1 10080
refl 10111
law 19831
subst 19830 10111 1 10115 19832
refl 8
law 19834
subst 19829 1 10111 19833 19835
add0 8
law 19837
subst 19828 8 19824 19836 19838
mp 19825 19826 19839
+ 17137 6
= 19841 1
s 19
s 19775
= 19844 1
s 20
s 19773
= 19847 1
+ 17 9
+ 127 18326
= 19850 128
refl 19849
law 19852
subst 19851 9 18313 18334 19853
= 1 19850
addS 17 8
law 19856
subst 19855 19849 19846 19857 19853
subst 19848 19849 19819 19854 19858
= 19844 208
refl 19843
law 19861
subst 19860 19 20 1802 19862
subst 19845 19846 19819 19859 19863
addS 18 1
law 19865
subst 19842 19843 19819 19864 19866
intro 19867
gen 19868
mp 19822 19840 19869
gen 19870
gen 19871
mp 24 19817 19872
intro 19873
= 18313 10052
imp 14 19875
all 19876
= 10111 2
ind 14
= 1 17156
refl 2
law 19881
subst 19880 2 1 14942 19882
subst 19271 1 2 19883 10115
mp 19878 19879 19884
s 13
= 1 10055
spec 11 1 1802
spec 10 5 19888
subst 19887 10052 19886 19889 10127
= 18326 208
refl 9
law 19892
subst 19891 8 13 1802 19893
subst 18327 19886 10052 19890 19894
subst 18561 9 10052 19895 18331
intro 19896
gen 19897
mp 19877 19885 19898
gen 19899
mp 16 19874 19900
intro 19901
+ 6 208
s 18313
= 19903 19904
imp 10 19905
all 19906
+ 208 0
= 19908 10112
ind 10
+ 6 0
= 19911 1
subst 18503 1 10111 19833 18525
add0 208
law 19914
subst 19912 208 10112 19913 19915
mp 19909 19910 19916
+ 183 6
= 19918 1
s 7
s 10058
= 19921 1
s 9
s 18326
= 19924 208
refl 19923
law 19926
subst 19925 9 18313 18334 19927
= 19921 208
refl 19920
law 19930
subst 19929 7 9 1802 19931
subst 19922 19923 19904 19928 19932
addS 6 1
law 19934
subst 19919 19920 19904 19933 19935
intro 19936
gen 19937
mp 19907 19917 19938
gen 19939
mp 12 19902 19940
intro 19941
+ 0 208
= 19943 208
imp 3 19944
all 19945
+ 0 0
= 19947 0
ind 3
add0 0
law 19950
mp 19948 19949 19951
+ 0 6
= 19953 1
s 2
s 17156
= 19956 208
refl 19955
law 19958
subst 19957 2 1 1802 19959
addS 0 1
law 19961
subst 19954 19955 208 19960 19962
intro 19963
gen 19964
mp 19946 19952 19965
mp 4 19942 19966"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, (((n4 * n10) = n0) → False)) → False) → (((((∀ n10 : Nat, (((n4 * n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n1) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n6 * n7)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n8 * n9)) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n0 * n1)) → False)) → False) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n2 * n3)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n0 * n1)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n2 * n3)) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = (n4 * n5)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))) → ((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((n8 + n12) = n9) → False)) → False) → ((∀ n12 : Nat, (((n10 + n12) = n11) → False)) → False)))))))))))) → ((∀ n7 : Nat, (((n5 + n7) = n6) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n3 = (n0 * n2)) → (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((n1 * n2) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False)))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((n0 * n1) = n0) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n2 = (n1 + n0)) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n2) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → (((n2 * n0) = n3) → (((n2 * n1) = n4) → (((((∀ n5 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n5) = n0) → False)) → False)) → ((((∀ n5 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) + n5) = n3) → False)) → False)) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n4) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n5) → False)) → False) → (((n4 * n0) = n6) → (((n4 * n1) = n8) → (((n5 * n2) = n7) → (((n5 * n3) = n9) → ((n9 = (n8 * n10)) → (((∀ n11 : Nat, ((((n6 * n10) + n11) = n7) → False)) → False) → ((∀ n11 : Nat, ((((n0 * n3) + n11) = (n2 * n1)) → False)) → False)))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (n10 = (Nat.succ 0))))) → (((∃ n10 : Nat, ((n4 * n10) = n0)) ∧ ((∃ n10 : Nat, ((n4 * n10) = n3)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (∃ n11 : Nat, ((n10 * n11) = n4))))))) → (((∃ n10 : Nat, ((n5 * n10) = n1)) ∧ ((∃ n10 : Nat, ((n5 * n10) = n2)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (∃ n11 : Nat, ((n10 * n11) = n5))))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n6 * n7))) → ((∃ n11 : Nat, ((n10 * n11) = (n8 * n9))) → (n10 = (Nat.succ 0))))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n0 * n1))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n2 * n3))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n0 * n1))) → ((∃ n11 : Nat, ((n10 * n11) = (n2 * n3))) → (∃ n11 : Nat, ((n10 * n11) = (n4 * n5))))))))))))))))))))))))))))) ∧ (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∃ n2 : Nat, ((n1 + n2) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n7) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)))) → ((∃ n12 : Nat, ((n8 + n12) = n9)) → (∃ n12 : Nat, ((n10 + n12) = n11))))))))))))) → (∃ n7 : Nat, ((n5 + n7) = n6)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n3 = (n0 * n2)) → ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → ((∃ n5 : Nat, (((n1 * n2) + n5) = n4)) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, ((n0 * n1) = n0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n2 = (n1 + n0)) → (((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n2))) ∧ ((∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (((n2 * n0) = n3) → (((n2 * n1) = n4) → (((∃ n5 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) + n5) = n3)) → (∃ n5 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n5) = n0))) ∧ ((∃ n5 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n5) = n0)) → (∃ n5 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) + n5) = n3)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n4)) → ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n5)) → (((n4 * n0) = n6) → (((n4 * n1) = n8) → (((n5 * n2) = n7) → (((n5 * n3) = n9) → ((n9 = (n8 * n10)) → ((∃ n11 : Nat, (((n6 * n10) + n11) = n7)) → (∃ n11 : Nat, (((n0 * n3) + n11) = (n2 * n1))))))))))))))))))))))))))) :=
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
