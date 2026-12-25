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
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 1
+ 22 2
* 22 4
s 24
= 23 25
imp 26 8
all 27
imp 28 8
* 2 25
+ 30 1
= 12 31
imp 32 8
all 33
imp 34 8
imp 35 8
imp 29 36
imp 37 8
v n3
s 39
s 40
+ 41 2
v n12
= 42 43
imp 44 8
all 45
imp 46 8
s 12
+ 48 2
v n4
* 40 50
s 51
= 49 52
imp 53 8
all 54
imp 55 8
v n5
* 2 52
+ 58 12
= 57 59
imp 60 8
all 61
imp 62 8
imp 63 8
imp 56 64
imp 65 8
s 4
+ 67 2
* 41 50
s 69
= 68 70
imp 71 8
all 72
imp 73 8
* 2 70
+ 75 4
= 57 76
imp 77 8
all 78
imp 79 8
imp 80 8
imp 74 81
imp 82 8
+ 12 4
s 84
+ 85 2
s 41
* 87 50
s 88
= 86 89
imp 90 8
all 91
imp 92 8
* 2 89
+ 94 84
= 57 95
imp 96 8
all 97
imp 98 8
imp 99 8
imp 93 100
imp 101 8
imp 83 102
imp 66 103
imp 47 104
all 105
all 106
all 107
v n7
s 109
+ 110 2
v n9
s 112
* 113 4
s 114
= 111 115
imp 116 8
all 117
imp 118 8
* 2 115
+ 120 109
= 12 121
imp 122 8
all 123
imp 124 8
imp 125 8
imp 119 126
imp 127 8
imp 128 8
imp 108 129
imp 130 8
imp 131 8
imp 38 132
imp 133 8
imp 134 8
imp 21 135
imp 136 8
imp 137 8
all 138
imp 139 8
imp 140 8
all 141
imp 142 8
v n11
= 42 144
imp 145 8
all 146
imp 147 8
imp 148 104
all 149
all 150
all 151
v n6
s 153
+ 154 2
v n8
s 156
* 157 4
s 158
= 155 159
imp 160 8
all 161
imp 162 8
* 2 159
+ 164 153
= 12 165
imp 166 8
all 167
imp 168 8
imp 169 8
imp 163 170
imp 171 8
imp 172 8
imp 152 173
imp 174 8
imp 175 8
imp 38 176
imp 177 8
imp 178 8
imp 21 179
imp 180 8
imp 181 8
all 182
imp 183 8
imp 184 8
all 185
imp 186 8
* 39 2
= 188 109
imp 189 8
all 190
imp 191 8
= 188 153
imp 193 8
all 194
imp 195 8
* 4 2
= 197 156
imp 198 8
all 199
imp 200 8
= 197 109
imp 202 8
all 203
imp 204 8
= 197 50
imp 206 8
all 207
imp 208 8
imp 205 209
imp 201 210
all 211
imp 212 8
imp 196 213
imp 214 8
imp 215 8
imp 192 216
imp 217 8
= 42 156
imp 219 8
all 220
imp 221 8
imp 222 104
all 223
all 224
all 225
s 50
+ 227 2
s 57
* 229 4
s 230
= 228 231
imp 232 8
all 233
imp 234 8
* 2 231
+ 236 50
= 12 237
imp 238 8
all 239
imp 240 8
imp 241 8
imp 235 242
imp 243 8
imp 244 8
imp 226 245
imp 246 8
imp 247 8
imp 38 248
imp 249 8
imp 250 8
imp 21 251
imp 252 8
imp 253 8
all 254
imp 255 8
imp 256 8
all 257
imp 258 8
= 197 57
imp 260 8
all 261
imp 262 8
= 197 153
imp 264 8
all 265
imp 266 8
= 197 12
imp 268 8
all 269
imp 270 8
imp 263 271
imp 267 272
all 273
imp 274 8
imp 209 275
imp 276 8
imp 277 8
imp 263 278
imp 279 8
= 2 4
imp 280 281
imp 259 282
imp 218 283
imp 187 284
imp 143 285
all 286
all 287
all 288
all 289
all 290
all 291
all 292"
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
= 246 5
imp 247 89
all 248
imp 249 89
= 25 69
imp 251 89
all 252
imp 253 89
imp 250 254
all 255
all 256
= 70 5
imp 258 89
all 259
imp 260 89
imp 207 123
imp 261 262
all 263
all 264
= 48 5
imp 266 89
all 267
imp 268 89
imp 269 206
all 270
= 59 17
imp 272 89
all 273
imp 274 89
imp 275 119
imp 261 276
all 277
all 278
= 70 142
imp 280 89
all 281
imp 282 89
= 70 127
imp 284 89
all 285
imp 286 89
v n5
= 59 288
imp 289 89
all 290
imp 291 89
= 59 142
imp 293 89
all 294
imp 295 89
= 59 127
imp 297 89
all 298
imp 299 89
imp 296 300
imp 292 301
all 302
imp 303 89
imp 287 304
imp 305 89
imp 306 89
imp 283 307
imp 308 89
imp 296 275
imp 292 310
all 311
imp 312 89
imp 300 313
imp 314 89
imp 315 89
imp 296 316
imp 317 89
imp 318 119
imp 309 319
all 320
all 321
all 322
all 323
imp 250 212
all 325
= 246 6
imp 327 89
all 328
imp 329 89
all 330
s 127
= 7 332
imp 333 89
all 334
imp 335 89
* 332 1
+ 337 5
= 338 17
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
imp 345 89
all 346
imp 347 89
all 348
all 349
= 7 127
imp 351 89
all 352
imp 353 89
+ 69 1
= 355 127
imp 356 89
imp 354 357
imp 358 89
imp 359 89
all 360
imp 361 89
imp 362 89
all 363
imp 364 89
imp 250 365
all 366
all 367
* 51 5
s 369
= 246 370
imp 371 89
all 372
imp 373 89
* 1 370
+ 375 0
= 17 376
imp 377 89
all 378
imp 379 89
imp 380 89
imp 374 381
imp 382 89
s 51
+ 384 1
* 384 5
s 386
= 385 387
imp 388 89
all 389
imp 390 89
* 1 387
+ 392 51
= 17 393
imp 394 89
all 395
imp 396 89
imp 397 89
imp 391 398
imp 399 89
s 332
+ 401 1
= 402 0
imp 403 89
all 404
imp 405 89
* 332 142
s 407
= 184 408
imp 409 89
all 410
imp 411 89
* 1 408
+ 413 17
= 288 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 412 419
imp 420 89
* 401 142
s 422
= 7 423
imp 424 89
all 425
imp 426 89
* 1 423
+ 428 5
= 288 429
imp 430 89
all 431
imp 432 89
imp 433 89
imp 427 434
imp 435 89
s 18
+ 437 1
s 401
* 439 142
s 440
= 438 441
imp 442 89
all 443
imp 444 89
* 1 441
+ 446 18
= 288 447
imp 448 89
all 449
imp 450 89
imp 451 89
imp 445 452
imp 453 89
imp 436 454
imp 421 455
imp 406 456
all 457
all 458
all 459
imp 383 89
imp 460 461
imp 462 89
imp 463 89
imp 400 464
imp 465 89
imp 466 89
imp 383 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 472 89
all 473
imp 474 89
= 402 51
imp 476 89
all 477
imp 478 89
imp 479 456
all 480
all 481
all 482
imp 400 89
imp 483 484
imp 485 89
imp 486 89
imp 400 487
imp 488 89
imp 489 89
imp 383 490
imp 491 89
imp 492 89
all 493
imp 494 89
imp 495 89
all 496
imp 497 89
* 183 127
s 499
= 7 500
imp 501 89
all 502
imp 503 89
* 500 1
+ 505 5
= 506 142
imp 507 89
all 508
imp 509 89
imp 510 89
imp 504 511
imp 512 89
* 1 500
+ 514 5
= 142 515
imp 516 89
all 517
imp 518 89
imp 519 89
imp 504 520
imp 521 89
imp 513 522
all 523
all 524
all 525
all 526
imp 522 89
all 528
imp 529 89
all 530
all 531
all 532
= 246 17
imp 534 89
all 535
imp 536 89
= 246 69
imp 538 89
all 539
imp 540 89
imp 250 541
imp 537 542
all 543
all 544
* 127 1
= 546 17
imp 547 89
all 548
imp 549 89
= 546 69
imp 551 89
all 552
imp 553 89
imp 550 554
all 555
all 556
all 557
imp 188 123
all 559
all 560
= 8 127
imp 562 89
all 563
imp 564 89
imp 565 275
imp 250 566
all 567
imp 136 89
imp 568 569
imp 570 89
imp 571 89
imp 250 572
imp 573 89
imp 574 89
all 575
imp 576 89
all 577
all 578
* 5 5
* 5 580
s 581
= 58 582
imp 583 89
all 584
imp 585 89
imp 250 586
all 587
* 127 17
* 589 59
* 163 70
= 590 591
all 592
all 593
all 594
all 595
= 246 142
imp 597 89
all 598
imp 599 89
= 8 142
imp 601 89
all 602
imp 603 89
imp 604 292
imp 250 605
all 606
= 25 127
imp 608 89
all 609
imp 610 89
= 7 17
imp 612 89
all 613
imp 614 89
* 183 288
s 616
* 617 5
* 332 288
s 619
* 620 1
s 621
= 618 622
imp 623 89
all 624
imp 625 89
imp 626 89
all 627
imp 628 89
imp 615 629
imp 611 630
imp 607 631
imp 600 632
all 633
all 634
all 635
all 636
s 70
* 5 638
+ 639 1
* 17 640
s 641
s 69
* 643 638
= 642 644
all 645
all 646
all 647
imp 219 300
imp 250 649
all 650
* 6 142
s 652
* 653 1
* 408 17
s 655
= 654 656
imp 657 89
all 658
imp 659 89
imp 354 660
all 661
imp 662 89
all 663
imp 664 89
imp 651 665
imp 537 666
all 667
all 668
s 337
+ 589 5
* 670 671
+ 17 672
* 1 671
+ 674 17
* 675 332
+ 676 5
= 673 677
all 678
all 679
all 680
all 681
* 408 1
= 683 5
imp 684 89
all 685
imp 686 89
+ 288 5
= 688 414
imp 689 89
all 690
imp 691 89
imp 692 89
imp 412 693
imp 694 89
imp 687 695
imp 421 696
all 697
all 698
all 699
all 700
all 701
= 246 127
imp 703 89
all 704
imp 705 89
imp 565 296
imp 250 707
all 708
= 5 414
imp 710 89
all 711
imp 712 89
imp 713 89
imp 412 714
imp 715 89
= 184 288
imp 717 89
all 718
imp 719 89
v n6
* 183 721
s 722
= 7 723
imp 724 89
all 725
imp 726 89
v n7
* 1 723
+ 729 5
= 728 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 727 735
imp 736 89
= 127 730
imp 738 89
all 739
imp 740 89
imp 741 89
imp 727 742
imp 743 89
imp 737 744
imp 720 745
all 746
all 747
imp 748 89
imp 716 749
imp 750 89
imp 751 89
all 752
imp 753 89
imp 565 754
imp 709 755
imp 706 756
all 757
all 758
all 759
all 760
imp 522 604
all 762
all 763
all 764
all 765
imp 215 615
all 767
all 768
s 142
+ 770 1
s 288
= 771 772
imp 773 89
all 774
imp 775 89
* 770 5
+ 777 127
= 778 288
* 770 1
+ 780 17
= 781 288
imp 782 219
imp 779 783
imp 776 784
all 785
all 786
all 787
all 788
all 789
all 790
= 184 332
imp 792 89
all 793
imp 794 89
+ 337 17
= 796 142
imp 797 89
all 798
imp 799 89
imp 800 89
imp 795 801
imp 802 89
= 338 142
imp 804 89
all 805
imp 806 89
imp 807 89
imp 336 808
imp 809 89
imp 810 119
imp 803 811
all 812
all 813
all 814
all 815
imp 522 513
all 817
all 818
all 819
all 820
= 7 408
imp 822 89
all 823
imp 824 89
+ 413 5
= 288 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 825 831
imp 832 89
imp 833 119
imp 421 834
all 835
all 836
all 837
all 838
all 839
= 143 5
imp 841 89
all 842
imp 843 89
* 183 142
s 845
= 7 846
imp 847 89
all 848
imp 849 89
* 1 846
+ 851 5
= 127 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 850 857
imp 858 89
imp 737 859
imp 720 860
all 861
all 862
imp 863 89
all 864
imp 865 89
imp 844 866
imp 568 867
imp 250 868
all 869
all 870
all 871
all 872
+ 332 1
s 777
= 874 875
imp 876 89
all 877
imp 878 89
* 1 875
+ 880 127
= 17 881
imp 882 89
all 883
imp 884 89
imp 885 89
imp 879 886
imp 887 89
= 184 721
imp 889 89
all 890
imp 891 89
* 183 728
s 893
= 7 894
imp 895 89
all 896
imp 897 89
v n8
* 1 894
+ 900 5
= 899 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 898 906
imp 907 89
imp 908 522
imp 892 909
all 910
all 911
imp 912 89
imp 888 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 918 89
all 919
imp 920 89
all 921
all 922
all 923
all 924
* 183 899
s 926
= 7 927
imp 928 89
all 929
imp 930 89
v n9
* 1 927
+ 933 5
= 932 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 931 939
imp 940 89
imp 941 737
imp 720 942
all 943
all 944
= 184 127
imp 946 89
all 947
imp 948 89
= 288 852
imp 950 89
all 951
imp 952 89
imp 953 89
imp 850 954
imp 955 89
imp 956 737
imp 949 957
imp 945 958
all 959
all 960
all 961
all 962
all 963
all 964
all 965
s 728
= 402 967
imp 968 89
all 969
imp 970 89
imp 971 456
all 972
all 973
all 974
s 770
* 976 5
s 977
= 874 978
imp 979 89
all 980
imp 981 89
* 1 978
+ 983 127
= 17 984
imp 985 89
all 986
imp 987 89
imp 988 89
imp 982 989
imp 990 89
imp 991 89
imp 975 992
imp 993 89
imp 994 89
imp 400 995
imp 996 89
imp 997 89
imp 383 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
= 402 899
imp 1007 89
all 1008
imp 1009 89
imp 1010 456
all 1011
all 1012
all 1013
* 772 5
s 1015
= 874 1016
imp 1017 89
all 1018
imp 1019 89
* 1 1016
+ 1021 127
= 17 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1020 1027
imp 1028 89
imp 1029 89
imp 1014 1030
imp 1031 89
imp 1032 89
imp 400 1033
imp 1034 89
imp 1035 89
imp 383 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
s 899
s 1045
= 402 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 456
all 1051
all 1052
all 1053
+ 127 142
s 1055
+ 1056 1
s 772
s 1058
* 1059 5
s 1060
= 1057 1061
imp 1062 89
all 1063
imp 1064 89
* 1 1061
+ 1066 1055
= 17 1067
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1065 1072
imp 1073 89
imp 1074 89
imp 1054 1075
imp 1076 89
imp 1077 89
imp 400 1078
imp 1079 89
imp 1080 89
imp 383 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1044 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1006 1095
all 1096
all 1097
imp 1006 89
all 1099
imp 1100 89
all 1101
= 402 728
imp 1103 89
all 1104
imp 1105 89
imp 1106 456
all 1107
all 1108
all 1109
imp 888 89
imp 1110 1111
imp 1112 89
imp 1113 89
imp 400 1114
imp 1115 89
imp 1116 89
imp 383 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
all 1128
= 874 370
imp 1130 89
all 1131
imp 1132 89
+ 375 127
= 17 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1133 1139
imp 1140 89
imp 1141 89
imp 460 1142
imp 1143 89
imp 1144 89
imp 400 1145
imp 1146 89
imp 1147 89
imp 383 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 206
all 1157
= 874 387
imp 1159 89
all 1160
imp 1161 89
+ 392 127
= 17 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1162 1168
imp 1169 89
imp 1170 89
imp 483 1171
imp 1172 89
imp 1173 89
imp 400 1174
imp 1175 89
imp 1176 89
imp 383 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
= 1 51
imp 1185 1186
all 1187
s 967
= 402 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 456
all 1194
all 1195
all 1196
s 976
* 1198 5
s 1199
= 874 1200
imp 1201 89
all 1202
imp 1203 89
* 1 1200
+ 1205 127
= 17 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 1204 1211
imp 1212 89
imp 1213 89
imp 1197 1214
imp 1215 89
imp 1216 89
imp 400 1217
imp 1218 89
imp 1219 89
imp 383 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
= 402 932
imp 1229 89
all 1230
imp 1231 89
imp 1232 456
all 1233
all 1234
all 1235
s 721
* 1237 5
s 1238
= 771 1239
imp 1240 89
all 1241
imp 1242 89
* 1 1239
+ 1244 142
= 17 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1243 1250
imp 1251 89
imp 1252 89
imp 1236 1253
imp 1254 89
imp 1255 89
imp 400 1256
imp 1257 89
imp 1258 89
imp 383 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
s 932
= 402 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 456
all 1273
all 1274
all 1275
s 1237
* 1277 5
s 1278
= 874 1279
imp 1280 89
all 1281
imp 1282 89
* 1 1279
+ 1284 127
= 17 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1283 1290
imp 1291 89
imp 1292 89
imp 1276 1293
imp 1294 89
imp 1295 89
imp 400 1296
imp 1297 89
imp 1298 89
imp 383 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
= 17 8
imp 1308 89
imp 1307 1309
imp 1310 89
imp 1311 89
imp 1267 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1228 1320
all 1321
all 1322
= 771 1016
imp 1324 89
all 1325
imp 1326 89
+ 1021 142
= 17 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1327 1333
imp 1334 89
imp 1335 89
imp 1014 1336
imp 1337 89
imp 1338 89
imp 400 1339
imp 1340 89
imp 1341 89
imp 383 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1044 119
imp 1350 1351
all 1352
all 1353
= 402 1045
imp 1355 89
all 1356
imp 1357 89
imp 1358 456
all 1359
all 1360
all 1361
* 1058 5
s 1363
= 771 1364
imp 1365 89
all 1366
imp 1367 89
* 1 1364
+ 1369 142
= 17 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1368 1375
imp 1376 89
imp 1377 89
imp 1362 1378
imp 1379 89
imp 1380 89
imp 400 1381
imp 1382 89
imp 1383 89
imp 383 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
= 874 1364
imp 1393 89
all 1394
imp 1395 89
+ 1369 127
= 17 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1396 1402
imp 1403 89
imp 1404 89
imp 1362 1405
imp 1406 89
imp 1407 89
imp 400 1408
imp 1409 89
imp 1410 89
imp 383 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1419 119
imp 1392 1420
all 1421
all 1422
imp 1423 89
imp 1354 1424
imp 1425 89
all 1426
all 1354
imp 300 275
imp 296 1429
all 1430
imp 1431 89
imp 275 1432
imp 1433 89
imp 1434 89
imp 300 1435
imp 1436 89
imp 300 310
all 1438
imp 1439 89
imp 300 1440
imp 1441 89
imp 1442 89
imp 275 1443
imp 1444 89
imp 1437 1445
all 1446
all 1447
all 1448
imp 231 89
all 1450
imp 1451 89
imp 1452 206
all 1453
= 546 18
imp 1455 89
all 1456
imp 1457 89
= 546 5
imp 1459 89
all 1460
imp 1461 89
imp 1458 1462
imp 550 1463
all 1464
all 1465
all 1466
imp 1458 550
imp 1462 1468
all 1469
all 1470
all 1471
+ 17 163
+ 0 546
= 1473 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 261
all 1482
all 1483
* 288 5
+ 142 1485
* 288 1
+ 127 1487
= 1486 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
+ 127 1485
+ 17 1487
= 1496 1497
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
= 1486 1497
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1504 1511
imp 1495 1512
all 1513
all 1514
all 1515
all 1516
* 142 5
+ 127 1518
* 142 1
+ 17 1520
= 1519 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
+ 17 1518
+ 127 1520
= 1529 1530
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1528 1537
all 1538
all 1539
all 1540
= 1520 127
imp 1542 89
all 1543
imp 1544 89
imp 1528 1504
imp 1545 1546
all 1547
all 1548
all 1549
all 1550
imp 261 1481
all 1552
all 1553
imp 292 275
imp 296 1555
all 1556
imp 1557 89
imp 296 1558
imp 1559 89
imp 1560 89
imp 300 1561
imp 1562 89
imp 300 1555
all 1564
imp 1565 89
imp 296 1566
imp 1567 89
imp 1568 89
imp 275 1569
imp 1570 89
imp 1563 1571
imp 1495 1572
all 1573
all 1574
all 1575
all 1576
+ 142 127
s 1578
+ 1579 1
= 1580 1061
imp 1581 89
all 1582
imp 1583 89
+ 1066 1578
= 17 1585
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1584 1590
imp 1591 89
imp 1592 89
imp 1054 1593
imp 1594 89
imp 1595 89
imp 400 1596
imp 1597 89
imp 1598 89
imp 383 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1419 1607
imp 1350 1608
all 1609
all 1610
all 1611
+ 772 1
= 1613 1239
imp 1614 89
all 1615
imp 1616 89
+ 1244 288
= 17 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1617 1623
imp 1624 89
imp 1625 89
imp 1236 1626
imp 1627 89
imp 1628 89
imp 400 1629
imp 1630 89
imp 1631 89
imp 383 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
= 771 1279
imp 1641 89
all 1642
imp 1643 89
+ 1284 142
= 17 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1644 1650
imp 1651 89
imp 1652 89
imp 1276 1653
imp 1654 89
imp 1655 89
imp 400 1656
imp 1657 89
imp 1658 89
imp 383 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
s 1268
= 402 1668
imp 1669 89
all 1670
imp 1671 89
imp 1672 456
all 1673
all 1674
all 1675
s 1277
* 1677 5
s 1678
= 874 1679
imp 1680 89
all 1681
imp 1682 89
* 1 1679
+ 1684 127
= 17 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1683 1690
imp 1691 89
imp 1692 89
imp 1676 1693
imp 1694 89
imp 1695 89
imp 400 1696
imp 1697 89
imp 1698 89
imp 383 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
= 1 18
imp 1707 1708
imp 1667 1709
imp 1640 1710
all 1711
all 1712
all 1713
all 1714
v n11
+ 1716 899
s 1717
= 402 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 456
all 1723
all 1724
all 1725
* 728 142
* 721 127
+ 1727 1728
s 1729
+ 1730 1
+ 899 288
s 1732
s 1733
* 1734 5
s 1735
= 1731 1736
imp 1737 89
all 1738
imp 1739 89
* 1 1736
+ 1741 1729
= 17 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1740 1747
imp 1748 89
imp 1749 89
imp 1726 1750
imp 1751 89
imp 1752 89
imp 400 1753
imp 1754 89
imp 1755 89
imp 383 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
s 1718
= 402 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 456
all 1770
all 1771
all 1772
* 728 127
* 721 1578
+ 1774 1775
s 1776
+ 1777 1
s 1734
* 1779 5
s 1780
= 1778 1781
imp 1782 89
all 1783
imp 1784 89
* 1 1781
+ 1786 1776
= 17 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1785 1792
imp 1793 89
imp 1794 89
imp 1773 1795
imp 1796 89
imp 1797 89
imp 400 1798
imp 1799 89
imp 1800 89
imp 383 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1764 1810
imp 1811 89
imp 1419 1812
imp 1350 1813
all 1814
all 1815
all 1816
imp 1419 1817
imp 1350 1818
all 1819
all 1820
all 1821
imp 275 275
imp 102 1823
all 1824
imp 1825 89
imp 92 1826
imp 1827 89
imp 1828 89
imp 102 1829
imp 1830 89
all 1831
= 17 0
= 1 127
imp 1833 1834
+ 546 5
= 1836 142
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 354 1841
imp 1842 89
imp 706 1843
imp 1844 89
imp 1835 1845
imp 1846 89
imp 359 1847
all 1848
all 1849
all 1850
all 1851
= 5 0
= 1 17
imp 1853 1854
+ 70 5
= 1856 127
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 615 1861
imp 1862 89
imp 537 1863
imp 1864 89
imp 1855 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
all 1870
all 1871
imp 1833 1853
= 7 142
imp 1874 89
all 1875
imp 1876 89
+ 589 1
= 1878 142
imp 1879 89
imp 1877 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 706 1885
imp 1886 89
imp 1873 1887
imp 1888 89
imp 359 1889
all 1890
all 1891
all 1892
all 1893
imp 1853 206
imp 537 362
imp 1896 89
imp 1895 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
all 1902
all 1903
= 874 288
imp 1905 89
all 1906
imp 1907 89
* 142 127
+ 1909 17
= 1910 288
imp 1911 89
imp 1908 1912
imp 1913 89
= 7 288
imp 1915 89
all 1916
imp 1917 89
+ 1518 1
= 1919 288
imp 1920 89
imp 1918 1921
imp 1922 89
= 127 5
= 17 1
imp 1925 89
imp 1924 1926
imp 1927 89
imp 1923 1928
imp 1914 1929
all 1930
all 1931
all 1932
all 1933
all 1934
all 1935
imp 1847 359
imp 1889 1937
imp 706 1938
all 1939
all 1940
all 1941
all 1942
imp 1847 356
imp 1889 1944
all 1945
all 1946
all 1947
all 1948
+ 142 546
= 1473 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1867 1957
all 1958
all 1959
all 1960
= 127 0
= 5 17
imp 1962 1963
= 184 142
imp 1965 89
all 1966
imp 1967 89
+ 1520 17
= 1969 127
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 1968 1974
imp 1975 89
imp 600 1976
imp 1977 89
imp 1964 1978
imp 1979 89
imp 1571 318
imp 1980 1981
all 1982
all 1983
all 1984
all 1985
imp 1437 89
all 1987
imp 1988 89
imp 611 1989
all 1990
all 1991
all 1992
all 1989
all 1994
imp 261 1462
imp 550 1996
all 1997
all 1998
all 1999
* 589 1
= 2001 163
imp 2002 89
all 2003
imp 2004 89
imp 261 2005
all 2006
all 2007
all 2008
imp 1833 89
imp 2005 261
imp 2010 2011
all 2012
all 2013
all 2014
= 546 288
imp 2016 89
all 2017
imp 2018 89
= 546 142
imp 2020 89
all 2021
imp 2022 89
= 59 721
imp 2024 89
all 2025
imp 2026 89
imp 292 296
imp 2027 2028
all 2029
imp 2030 89
imp 2023 2031
imp 2032 89
imp 2033 89
imp 2019 2034
imp 2035 89
* 17 288
= 59 2037
imp 2038 89
all 2039
imp 2040 89
* 17 142
= 59 2042
imp 2043 89
all 2044
imp 2045 89
* 17 127
= 59 2047
imp 2048 89
all 2049
imp 2050 89
imp 2046 2051
imp 2041 2052
imp 2036 2053
all 2054
all 2055
all 2056
all 2057
all 2058
imp 119 261
all 2060
all 2061
imp 275 1186
imp 300 2063
all 2064
= 55 17
imp 2066 89
all 2067
imp 2068 89
= 59 51
imp 2070 89
all 2071
imp 2072 89
imp 275 2073
imp 300 2074
all 2075
imp 2076 89
imp 97 2077
imp 2078 89
imp 2079 89
imp 2069 2080
imp 2081 89
imp 2065 2082
all 2083
all 2084
imp 300 1186
imp 275 2086
all 2087
= 59 589
imp 2089 89
all 2090
imp 2091 89
imp 2092 300
imp 300 2092
imp 2094 89
imp 2093 2095
imp 2096 89
imp 2088 2097
all 2098
all 2099
all 2100
imp 296 2063
all 2102
imp 2065 2103
imp 550 2104
all 2105
all 2106
all 2107
imp 292 2086
all 2109
= 59 1909
imp 2111 89
all 2112
imp 2113 89
imp 2114 275
imp 292 2115
all 2116
imp 2117 89
imp 2092 2118
imp 2119 89
imp 2120 89
imp 296 2121
imp 2122 89
imp 318 2123
imp 2110 2124
all 2125
all 2126
all 2127
all 2128
imp 2073 1186
all 2130
imp 2065 2088
all 2132
all 2133
imp 296 1186
imp 300 2135
all 2136
imp 275 2135
all 2138
imp 2137 2139
imp 1528 2140
all 2141
all 2142
all 2143
imp 1419 2065
imp 1350 2145
all 2146
all 2147
all 2148
= 402 1716
imp 2150 89
all 2151
imp 2152 89
imp 2153 456
all 2154
all 2155
all 2156
+ 1237 1
* 1045 5
s 2159
= 2158 2160
imp 2161 89
all 2162
imp 2163 89
* 1 2160
+ 2165 721
= 17 2166
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 2164 2171
imp 2172 89
imp 2173 89
imp 2157 2174
imp 2175 89
imp 2176 89
imp 400 2177
imp 2178 89
imp 2179 89
imp 383 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
v n10
= 402 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 456
all 2194
all 2195
all 2196
* 967 5
s 2198
= 1613 2199
imp 2200 89
all 2201
imp 2202 89
* 1 2199
+ 2204 288
= 17 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2203 2210
imp 2211 89
imp 2212 89
imp 2197 2213
imp 2214 89
imp 2215 89
imp 400 2216
imp 2217 89
imp 2218 89
imp 383 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
+ 2189 1716
= 402 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 456
all 2233
all 2234
all 2235
+ 728 899
s 2237
* 2238 5
s 2239
= 771 2240
imp 2241 89
all 2242
imp 2243 89
* 1 2240
+ 2245 142
= 17 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2244 2251
imp 2252 89
imp 2253 89
imp 2236 2254
imp 2255 89
imp 2256 89
imp 400 2257
imp 2258 89
imp 2259 89
imp 383 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 292 1429
all 2269
imp 2270 89
imp 275 2271
imp 2272 89
imp 2273 89
imp 296 2274
imp 2275 89
imp 318 2276
imp 2268 2277
imp 2227 2278
imp 2188 2279
all 2280
all 2281
all 2282
all 2283
all 2284
all 2285
v n12
* 728 2287
+ 1716 2288
= 402 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 456
all 2294
all 2295
all 2296
* 142 932
+ 899 2298
s 2299
* 2300 5
s 2301
= 874 2302
imp 2303 89
all 2304
imp 2305 89
* 1 2302
+ 2307 127
= 17 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2306 2313
imp 2314 89
imp 2315 89
imp 2297 2316
imp 2317 89
imp 2318 89
imp 400 2319
imp 2320 89
imp 2321 89
imp 383 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 275 296
imp 2027 2331
all 2332
imp 2333 89
imp 1462 2334
imp 2335 89
imp 2336 89
imp 2019 2337
imp 2338 89
imp 2330 2339
all 2340
all 2341
imp 1437 2342
imp 1267 2343
imp 2227 2344
all 2345
all 2346
all 2347
all 2348
all 2349
= 2158 728
imp 2351 89
all 2352
imp 2353 89
= 1520 721
imp 2355 89
all 2356
imp 2357 89
= 1520 288
imp 2359 89
all 2360
imp 2361 89
= 59 728
imp 2363 89
all 2364
imp 2365 89
imp 2027 292
imp 2366 2367
all 2368
imp 2369 89
imp 2362 2370
imp 2371 89
imp 2372 89
imp 2358 2373
imp 2374 89
= 771 2160
imp 2376 89
all 2377
imp 2378 89
+ 2165 142
= 17 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2379 2385
imp 2386 89
imp 2387 89
imp 2157 2388
imp 2389 89
imp 2390 89
imp 400 2391
imp 2392 89
imp 2393 89
imp 383 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
= 874 2199
imp 2403 89
all 2404
imp 2405 89
+ 2204 127
= 17 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2406 2412
imp 2413 89
imp 2414 89
imp 2197 2415
imp 2416 89
imp 2417 89
imp 400 2418
imp 2419 89
imp 2420 89
imp 383 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 300 2331
all 2430
imp 2431 89
imp 1462 2432
imp 2433 89
imp 2434 89
imp 550 2435
imp 2436 89
imp 2429 2437
imp 2402 2438
imp 1640 2439
imp 2375 2440
imp 2354 2441
all 2442
all 2443
all 2444
all 2445
all 2446
all 2447
all 2448
= 1487 728
imp 2450 89
all 2451
imp 2452 89
= 1487 721
imp 2454 89
all 2455
imp 2456 89
= 59 899
imp 2458 89
all 2459
imp 2460 89
imp 2366 2027
imp 2461 2462
all 2463
imp 2464 89
imp 2457 2465
imp 2466 89
imp 2467 89
imp 2453 2468
imp 2469 89
= 2158 2199
imp 2471 89
all 2472
imp 2473 89
+ 2204 721
= 17 2475
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 2474 2480
imp 2481 89
imp 2482 89
imp 2197 2483
imp 2484 89
imp 2485 89
imp 400 2486
imp 2487 89
imp 2488 89
imp 383 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
= 402 2287
imp 2498 89
all 2499
imp 2500 89
imp 2501 456
all 2502
all 2503
all 2504
* 1268 5
s 2506
= 1613 2507
imp 2508 89
all 2509
imp 2510 89
* 1 2507
+ 2512 288
= 17 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
imp 2511 2518
imp 2519 89
imp 2520 89
imp 2505 2521
imp 2522 89
imp 2523 89
imp 400 2524
imp 2525 89
imp 2526 89
imp 383 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
= 127 1
imp 1437 2536
imp 2402 2537
imp 2535 2538
imp 2497 2539
imp 2470 2540
all 2541
all 2542
all 2543
all 2544
all 2545
all 2546
all 2547
imp 2027 1555
all 2549
imp 2550 89
imp 296 2551
imp 2552 89
imp 2553 89
imp 292 2554
imp 2555 89
+ 967 1
= 2557 2507
imp 2558 89
all 2559
imp 2560 89
+ 2512 728
= 17 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2561 2567
imp 2568 89
imp 2569 89
imp 2505 2570
imp 2571 89
imp 2572 89
imp 400 2573
imp 2574 89
imp 2575 89
imp 383 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
= 546 728
imp 2585 89
all 2586
imp 2587 89
= 546 721
imp 2589 89
all 2590
imp 2591 89
imp 2366 296
imp 2461 2593
all 2594
imp 2595 89
imp 2592 2596
imp 2597 89
imp 2598 89
imp 2588 2599
imp 2600 89
= 1520 899
imp 2602 89
all 2603
imp 2604 89
= 1520 728
imp 2606 89
all 2607
imp 2608 89
= 59 932
imp 2610 89
all 2611
imp 2612 89
imp 2461 292
imp 2613 2614
all 2615
imp 2616 89
imp 2609 2617
imp 2618 89
imp 2619 89
imp 2605 2620
imp 2621 89
v n13
= 402 2623
imp 2624 89
all 2625
imp 2626 89
imp 2627 456
all 2628
all 2629
all 2630
+ 1045 1
s 2189
* 2633 5
s 2634
= 2632 2635
imp 2636 89
all 2637
imp 2638 89
* 1 2635
+ 2640 899
= 17 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2639 2646
imp 2647 89
imp 2648 89
imp 2631 2649
imp 2650 89
imp 2651 89
imp 400 2652
imp 2653 89
imp 2654 89
imp 383 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2027 275
imp 2366 2664
all 2665
imp 2666 89
imp 292 2667
imp 2668 89
imp 2669 89
imp 2027 2670
imp 2671 89
imp 2672 1925
imp 2584 2673
imp 2663 2674
imp 1640 2675
imp 2622 2676
= 1487 932
imp 2678 89
all 2679
imp 2680 89
= 1487 899
imp 2682 89
all 2683
imp 2684 89
= 59 2189
imp 2686 89
all 2687
imp 2688 89
imp 2613 2027
imp 2689 2690
all 2691
imp 2692 89
imp 2685 2693
imp 2694 89
imp 2695 89
imp 2681 2696
imp 2697 89
v n14
= 402 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 456
all 2704
all 2705
all 2706
+ 1268 1
s 1716
* 2709 5
s 2710
= 2708 2711
imp 2712 89
all 2713
imp 2714 89
* 1 2711
+ 2716 932
= 17 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2715 2722
imp 2723 89
imp 2724 89
imp 2707 2725
imp 2726 89
imp 2727 89
imp 400 2728
imp 2729 89
imp 2730 89
imp 383 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
= 771 2635
imp 2740 89
all 2741
imp 2742 89
+ 2640 142
= 17 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2743 2749
imp 2750 89
imp 2751 89
imp 2631 2752
imp 2753 89
imp 2754 89
imp 400 2755
imp 2756 89
imp 2757 89
imp 383 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2461 1429
all 2767
imp 2768 89
imp 275 2769
imp 2770 89
imp 2771 89
imp 2366 2772
imp 2773 89
imp 2774 2536
imp 2766 2775
imp 2739 2776
imp 2497 2777
imp 2698 2778
all 2779
* 721 1
= 2781 2189
imp 2782 89
all 2783
imp 2784 89
= 2781 932
imp 2786 89
all 2787
imp 2788 89
= 59 1716
imp 2790 89
all 2791
imp 2792 89
imp 2689 2366
imp 2793 2794
all 2795
imp 2796 89
imp 2789 2797
imp 2798 89
imp 2799 89
imp 2785 2800
imp 2801 89
= 2557 2160
imp 2803 89
all 2804
imp 2805 89
+ 2165 728
= 17 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 2806 2812
imp 2813 89
imp 2814 89
imp 2157 2815
imp 2816 89
imp 2817 89
imp 400 2818
imp 2819 89
imp 2820 89
imp 383 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
v n15
= 402 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 456
all 2835
all 2836
all 2837
s 2287
* 2839 5
s 2840
= 1613 2841
imp 2842 89
all 2843
imp 2844 89
* 1 2841
+ 2846 288
= 17 2847
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
imp 2845 2852
imp 2853 89
imp 2854 89
imp 2838 2855
imp 2856 89
imp 2857 89
imp 400 2858
imp 2859 89
imp 2860 89
imp 383 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
= 771 2711
imp 2870 89
all 2871
imp 2872 89
+ 2716 142
= 17 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2873 2879
imp 2880 89
imp 2881 89
imp 2707 2882
imp 2883 89
imp 2884 89
imp 400 2885
imp 2886 89
imp 2887 89
imp 383 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
= 142 1
imp 1437 2897
imp 2896 2898
imp 2869 2899
imp 2829 2900
imp 2802 2901
all 2902
all 2903
* 728 1
= 2905 1716
imp 2906 89
all 2907
imp 2908 89
= 2905 2189
imp 2910 89
all 2911
imp 2912 89
= 59 2287
imp 2914 89
all 2915
imp 2916 89
imp 2793 2461
imp 2917 2918
all 2919
imp 2920 89
imp 2913 2921
imp 2922 89
imp 2923 89
imp 2909 2924
imp 2925 89
= 2158 2507
imp 2927 89
all 2928
imp 2929 89
+ 2512 721
= 17 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 2930 2936
imp 2937 89
imp 2938 89
imp 2505 2939
imp 2940 89
imp 2941 89
imp 400 2942
imp 2943 89
imp 2944 89
imp 383 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
v n16
= 402 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 456
all 2959
all 2960
all 2961
s 2623
* 2963 5
s 2964
= 1613 2965
imp 2966 89
all 2967
imp 2968 89
* 1 2965
+ 2970 288
= 17 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 2969 2976
imp 2977 89
imp 2978 89
imp 2962 2979
imp 2980 89
imp 2981 89
imp 400 2982
imp 2983 89
imp 2984 89
imp 383 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
= 771 2841
imp 2994 89
all 2995
imp 2996 89
+ 2846 142
= 17 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2997 3003
imp 3004 89
imp 3005 89
imp 2838 3006
imp 3007 89
imp 3008 89
imp 400 3009
imp 3010 89
imp 3011 89
imp 383 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 2537
imp 2993 3021
imp 2953 3022
imp 2926 3023
all 3024
all 3025
all 3026
= 1487 2287
imp 3028 89
all 3029
imp 3030 89
= 1487 1716
imp 3032 89
all 3033
imp 3034 89
= 59 2623
imp 3036 89
all 3037
imp 3038 89
imp 2917 2027
imp 3039 3040
all 3041
imp 3042 89
imp 3035 3043
imp 3044 89
imp 3045 89
imp 3031 3046
imp 3047 89
v n17
= 402 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 456
all 3054
all 3055
all 3056
s 2699
* 3058 5
s 3059
= 1613 3060
imp 3061 89
all 3062
imp 3063 89
* 1 3060
+ 3065 288
= 17 3066
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 3064 3071
imp 3072 89
imp 3073 89
imp 3057 3074
imp 3075 89
imp 3076 89
imp 400 3077
imp 3078 89
imp 3079 89
imp 383 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
= 771 2965
imp 3089 89
all 3090
imp 3091 89
+ 2970 142
= 17 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3092 3098
imp 3099 89
imp 3100 89
imp 2962 3101
imp 3102 89
imp 3103 89
imp 400 3104
imp 3105 89
imp 3106 89
imp 383 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 2537
imp 3088 3116
imp 2497 3117
imp 3048 3118
all 3119
all 3120
all 3121
all 3122
= 1487 2623
imp 3124 89
all 3125
imp 3126 89
= 59 2699
imp 3128 89
all 3129
imp 3130 89
imp 3131 2462
all 3132
imp 3133 89
imp 2457 3134
imp 3135 89
imp 3136 89
imp 3127 3137
imp 3138 89
v n18
= 402 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 456
all 3145
all 3146
all 3147
s 2830
* 3149 5
s 3150
= 1613 3151
imp 3152 89
all 3153
imp 3154 89
* 1 3151
+ 3156 288
= 17 3157
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 3155 3162
imp 3163 89
imp 3164 89
imp 3148 3165
imp 3166 89
imp 3167 89
imp 400 3168
imp 3169 89
imp 3170 89
imp 383 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 2538
imp 2497 3180
imp 3139 3181
all 3182
all 3183
all 3184
all 3185
all 3186
hyp
spec 2547 721 3188
spec 3187 288 3189
spec 3123 17 3190
spec 3027 5 3191
spec 2904 142 3192
spec 2780 127 3193
spec 2677 1 3194
mp 2601 3195 3188
mp 1350 3196 3188
mp 2584 3197 3188
mp 2188 3198 3188
mp 2556 3199 3188
refl 5
law 3201
subst 1854 5 1 3200 3202
intro 3203
intro 3204
intro 3205
intro 3206
intro 3207
gen 3208
gen 3209
gen 3210
gen 3211
gen 3212
gen 3213
gen 3214
intro 3215
= 1520 17
imp 3217 89
all 3218
imp 3219 89
imp 300 292
imp 296 3221
all 3222
imp 3223 89
imp 3220 3224
imp 3225 89
imp 3226 89
imp 1545 3227
imp 3228 89
= 1487 142
imp 3230 89
all 3231
imp 3232 89
= 1487 127
imp 3234 89
all 3235
imp 3236 89
imp 296 2027
imp 292 3238
all 3239
imp 3240 89
imp 3237 3241
imp 3242 89
imp 3243 89
imp 3233 3244
imp 3245 89
imp 318 2897
imp 3246 3247
= 70 288
imp 3249 89
all 3250
imp 3251 89
imp 292 300
imp 2027 3253
all 3254
imp 3255 89
imp 283 3256
imp 3257 89
imp 3258 89
imp 3252 3259
imp 3260 89
imp 2556 119
imp 3261 3262
all 3263
= 70 721
imp 3265 89
all 3266
imp 3267 89
imp 2366 301
all 3269
imp 3270 89
imp 287 3271
imp 3272 89
imp 3273 89
imp 3268 3274
imp 3275 89
imp 2366 310
all 3277
imp 3278 89
imp 300 3279
imp 3280 89
imp 3281 89
imp 2027 3282
imp 3283 89
imp 3284 119
imp 3276 3285
all 3286
all 3287
spec 323 17 3188
spec 3288 5 3289
spec 3264 127 3290
spec 3248 1 3291
= 2557 967
imp 3293 89
all 3294
imp 3295 89
= 2632 1045
imp 3297 89
all 3298
imp 3299 89
= 2781 899
imp 3301 89
all 3302
imp 3303 89
= 2781 728
imp 3305 89
all 3306
imp 3307 89
imp 2461 2366
imp 2613 3309
all 3310
imp 3311 89
imp 3308 3312
imp 3313 89
imp 3314 89
imp 3304 3315
imp 3316 89
= 2158 2635
imp 3318 89
all 3319
imp 3320 89
+ 2640 721
= 17 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3321 3327
imp 3328 89
imp 3329 89
imp 2631 3330
imp 3331 89
imp 3332 89
imp 400 3333
imp 3334 89
imp 3335 89
imp 383 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
= 874 2507
imp 3345 89
all 3346
imp 3347 89
+ 2512 127
= 17 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3348 3354
imp 3355 89
imp 3356 89
imp 2505 3357
imp 3358 89
imp 3359 89
imp 400 3360
imp 3361 89
imp 3362 89
imp 383 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
= 1487 5
imp 3372 89
all 3373
imp 3374 89
imp 275 2027
imp 292 3376
all 3377
imp 3378 89
imp 3375 3379
imp 3380 89
imp 3381 89
imp 3233 3382
imp 3383 89
imp 3371 3384
imp 3344 3385
imp 2829 3386
imp 3317 3387
imp 3300 3388
= 2708 1268
imp 3390 89
all 3391
imp 3392 89
= 2905 932
imp 3394 89
all 3395
imp 3396 89
= 2905 899
imp 3398 89
all 3399
imp 3400 89
imp 2613 2461
imp 2689 3402
all 3403
imp 3404 89
imp 3401 3405
imp 3406 89
imp 3407 89
imp 3397 3408
imp 3409 89
= 2632 2507
imp 3411 89
all 3412
imp 3413 89
+ 2512 899
= 17 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 3414 3420
imp 3421 89
imp 3422 89
imp 2505 3423
imp 3424 89
imp 3425 89
imp 400 3426
imp 3427 89
imp 3428 89
imp 383 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
= 874 2635
imp 3438 89
all 3439
imp 3440 89
+ 2640 127
= 17 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3441 3447
imp 3448 89
imp 3449 89
imp 2631 3450
imp 3451 89
imp 3452 89
imp 400 3453
imp 3454 89
imp 3455 89
imp 383 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
= 2781 17
imp 3465 89
all 3466
imp 3467 89
= 2781 5
imp 3469 89
all 3470
imp 3471 89
imp 275 2366
imp 300 3473
all 3474
imp 3475 89
imp 3472 3476
imp 3477 89
imp 3478 89
imp 3468 3479
imp 3480 89
imp 3464 3481
imp 2896 3482
imp 3437 3483
imp 3410 3484
imp 3393 3485
all 3486
+ 2633 1
= 3488 2633
imp 3489 89
all 3490
imp 3491 89
* 899 1
= 3493 2189
imp 3494 89
all 3495
imp 3496 89
= 3493 932
imp 3498 89
all 3499
imp 3500 89
imp 2689 2613
imp 2793 3502
all 3503
imp 3504 89
imp 3501 3505
imp 3506 89
imp 3507 89
imp 3497 3508
imp 3509 89
= 1613 2635
imp 3511 89
all 3512
imp 3513 89
+ 2640 288
= 17 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 3514 3520
imp 3521 89
imp 3522 89
imp 2631 3523
imp 3524 89
imp 3525 89
imp 400 3526
imp 3527 89
imp 3528 89
imp 383 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
= 874 2711
imp 3538 89
all 3539
imp 3540 89
+ 2716 127
= 17 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3541 3547
imp 3548 89
imp 3549 89
imp 2707 3550
imp 3551 89
imp 3552 89
imp 400 3553
imp 3554 89
imp 3555 89
imp 383 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 2437
imp 3020 3565
imp 3537 3566
imp 3510 3567
imp 3492 3568
all 3569
all 3570
+ 2709 1
= 3572 2709
imp 3573 89
all 3574
imp 3575 89
= 1520 1716
imp 3577 89
all 3578
imp 3579 89
= 1520 2189
imp 3581 89
all 3582
imp 3583 89
imp 2793 292
imp 2917 3585
all 3586
imp 3587 89
imp 3584 3588
imp 3589 89
imp 3590 89
imp 3580 3591
imp 3592 89
= 874 2841
imp 3594 89
all 3595
imp 3596 89
+ 2846 127
= 17 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3597 3603
imp 3604 89
imp 3605 89
imp 2838 3606
imp 3607 89
imp 3608 89
imp 400 3609
imp 3610 89
imp 3611 89
imp 383 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 2437
imp 3115 3621
imp 1640 3622
imp 3593 3623
imp 3576 3624
all 3625
all 3626
all 3627
+ 2839 1
= 3629 2839
imp 3630 89
all 3631
imp 3632 89
= 1520 2287
imp 3634 89
all 3635
imp 3636 89
imp 3039 2367
all 3638
imp 3639 89
imp 2362 3640
imp 3641 89
imp 3642 89
imp 3637 3643
imp 3644 89
= 771 3060
imp 3646 89
all 3647
imp 3648 89
+ 3065 142
= 17 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 3649 3655
imp 3656 89
imp 3657 89
imp 3057 3658
imp 3659 89
imp 3660 89
imp 400 3661
imp 3662 89
imp 3663 89
imp 383 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 2438
imp 1640 3673
imp 3645 3674
imp 3633 3675
all 3676
all 3677
all 3678
all 3679
= 2158 2963
imp 3681 89
all 3682
imp 3683 89
imp 3684 2441
all 3685
all 3686
all 3687
all 3688
all 3689
spec 2448 1237 3188
spec 3690 721 3691
spec 3680 288 3692
spec 3628 142 3693
spec 3571 127 3694
spec 3487 17 3695
spec 3389 5 3696
spec 107 1237 3188
mp 3296 3697 3698
mp 2470 3699 3188
mp 2497 3700 3188
mp 2535 3701 3188
mp 2402 3702 3188
mp 3229 3292 3703
mp 1437 3704 3188
intro 3705
intro 3706
intro 3707
intro 3708
intro 3709
gen 3710
gen 3711
gen 3712
gen 3713
gen 3714
gen 3715
gen 3716
mp 2548 3216 3717
intro 3718
= 2158 967
imp 3720 89
all 3721
imp 3722 89
imp 3723 2441
all 3724
all 3725
all 3726
all 3727
all 3728
all 3729
imp 2448 3730
all 3731
= 2158 0
imp 3733 89
all 3734
imp 3735 89
imp 3736 2441
all 3737
all 3738
all 3739
all 3740
all 3741
all 3742
ind 2448
= 2158 721
imp 3745 89
all 3746
imp 3747 89
spec 196 288 3188
= 2 721
imp 3750 89
all 3751
imp 3752 89
= 2557 0
imp 3754 89
all 3755
imp 3756 89
= 2557 5
imp 3758 89
all 3759
imp 3760 89
imp 112 3761
imp 3757 3762
= 2632 17
imp 3764 89
all 3765
imp 3766 89
= 2632 5
imp 3768 89
all 3769
imp 3770 89
imp 123 3771
imp 3767 3772
all 3773
spec 140 772 3188
spec 3774 0 3775
spec 3763 288 3776
mp 3736 3777 3188
spec 112 288 3188
mp 3753 3778 3779
mp 3748 3749 3780
intro 3781
dne 3782
intro 3783
intro 3784
intro 3785
intro 3786
intro 3787
gen 3788
gen 3789
gen 3790
gen 3791
gen 3792
gen 3793
mp 3743 3744 3794
= 288 0
imp 3796 89
= 7 899
imp 3798 89
all 3799
imp 3800 89
* 728 5
+ 3802 1
= 3803 721
imp 3804 89
imp 3801 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
= 246 721
imp 3813 89
all 3814
imp 3815 89
= 355 728
imp 3817 89
imp 354 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 250 3826
spec 367 142 3188
spec 3827 288 3828
= 0 288
imp 3830 89
= 0 1
imp 3832 89
imp 3833 250
imp 112 3834
spec 225 0 3188
spec 3835 288 3836
mp 3753 3837 3779
refl 0
law 3839
subst 206 0 288 3188 3840
mp 3796 3188 3841
intro 3842
mp 3831 3838 3843
mp 3816 3829 3844
spec 1128 1 3188
= 2781 288
imp 3847 89
all 3848
imp 3849 89
= 2781 142
imp 3851 89
all 3852
imp 3853 89
imp 292 2366
imp 2027 3855
all 3856
imp 3857 89
imp 3854 3858
imp 3859 89
imp 3860 89
imp 3850 3861
imp 3862 89
* 899 2699
+ 728 3864
= 402 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 456
all 3870
all 3871
all 3872
* 288 1716
+ 142 3874
s 3875
* 3876 5
s 3877
= 2158 3878
imp 3879 89
all 3880
imp 3881 89
* 1 3878
+ 3883 721
= 17 3884
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 3882 3889
imp 3890 89
imp 3891 89
imp 3873 3892
imp 3893 89
imp 3894 89
imp 400 3895
imp 3896 89
imp 3897 89
imp 383 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
* 932 2830
+ 899 3907
= 402 3908
imp 3909 89
all 3910
imp 3911 89
imp 3912 456
all 3913
all 3914
all 3915
* 721 2287
+ 288 3917
s 3918
* 3919 5
s 3920
= 874 3921
imp 3922 89
all 3923
imp 3924 89
* 1 3921
+ 3926 127
= 17 3927
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
imp 3925 3932
imp 3933 89
imp 3934 89
imp 3916 3935
imp 3936 89
imp 3937 89
imp 400 3938
imp 3939 89
imp 3940 89
imp 383 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
= 2905 721
imp 3950 89
all 3951
imp 3952 89
= 2905 5
imp 3954 89
all 3955
imp 3956 89
imp 275 2461
imp 2366 3958
all 3959
imp 3960 89
imp 3957 3961
imp 3962 89
imp 3963 89
imp 3953 3964
imp 3965 89
imp 3949 3966
* 728 2954
+ 932 3968
= 402 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 456
all 3974
all 3975
all 3976
* 142 2623
+ 721 3978
s 3979
* 3980 5
s 3981
= 874 3982
imp 3983 89
all 3984
imp 3985 89
* 1 3982
+ 3987 127
= 17 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3986 3993
imp 3994 89
imp 3995 89
imp 3977 3996
imp 3997 89
imp 3998 89
imp 400 3999
imp 4000 89
imp 4001 89
imp 383 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
= 3493 728
imp 4011 89
all 4012
imp 4013 89
= 3493 5
imp 4015 89
all 4016
imp 4017 89
imp 275 2613
imp 2461 4019
all 4020
imp 4021 89
imp 4018 4022
imp 4023 89
imp 4024 89
imp 4014 4025
imp 4026 89
imp 4010 4027
all 4028
imp 2027 3473
all 4030
imp 4031 89
imp 3472 4032
imp 4033 89
imp 4034 89
imp 3850 4035
imp 4036 89
= 2557 2711
imp 4038 89
all 4039
imp 4040 89
+ 2716 728
= 17 4042
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
imp 4041 4047
imp 4048 89
imp 4049 89
imp 2707 4050
imp 4051 89
imp 4052 89
imp 400 4053
imp 4054 89
imp 4055 89
imp 383 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
= 2632 2841
imp 4065 89
all 4066
imp 4067 89
+ 2846 899
= 17 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4068 4074
imp 4075 89
imp 4076 89
imp 2838 4077
imp 4078 89
imp 4079 89
imp 400 4080
imp 4081 89
imp 4082 89
imp 383 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 2366 1429
all 4092
imp 4093 89
imp 275 4094
imp 4095 89
imp 4096 89
imp 2027 4097
imp 4098 89
* 728 3049
+ 2189 4100
= 402 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 456
all 4106
all 4107
all 4108
* 142 2699
+ 728 4110
s 4111
* 4112 5
s 4113
= 874 4114
imp 4115 89
all 4116
imp 4117 89
* 1 4114
+ 4119 127
= 17 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4118 4125
imp 4126 89
imp 4127 89
imp 4109 4128
imp 4129 89
imp 4130 89
imp 400 4131
imp 4132 89
imp 4133 89
imp 383 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
= 546 899
imp 4143 89
all 4144
imp 4145 89
imp 2613 2331
all 4147
imp 4148 89
imp 1462 4149
imp 4150 89
imp 4151 89
imp 4146 4152
imp 4153 89
imp 4142 4154
all 4155
all 4156
imp 4099 4157
imp 1350 4158
imp 4091 4159
= 2708 2965
imp 4161 89
all 4162
imp 4163 89
+ 2970 932
= 17 4165
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
imp 4164 4170
imp 4171 89
imp 4172 89
imp 2962 4173
imp 4174 89
imp 4175 89
imp 400 4176
imp 4177 89
imp 4178 89
imp 383 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
* 728 3140
+ 1716 4188
= 402 4189
imp 4190 89
all 4191
imp 4192 89
imp 4193 456
all 4194
all 4195
all 4196
* 142 2830
+ 899 4198
s 4199
* 4200 5
s 4201
= 874 4202
imp 4203 89
all 4204
imp 4205 89
* 1 4202
+ 4207 127
= 17 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4206 4213
imp 4214 89
imp 4215 89
imp 4197 4216
imp 4217 89
imp 4218 89
imp 400 4219
imp 4220 89
imp 4221 89
imp 383 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
= 546 932
imp 4231 89
all 4232
imp 4233 89
imp 2689 2331
all 4235
imp 4236 89
imp 1462 4237
imp 4238 89
imp 4239 89
imp 4234 4240
imp 4241 89
imp 4230 4242
all 4243
all 4244
imp 2774 4245
imp 1267 4246
imp 4187 4247
all 4248
= 771 2199
imp 4250 89
all 4251
imp 4252 89
+ 2204 142
= 17 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 4253 4259
imp 4260 89
imp 4261 89
imp 2197 4262
imp 4263 89
imp 4264 89
imp 400 4265
imp 4266 89
imp 4267 89
imp 383 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
v n19
* 728 4277
+ 2287 4278
= 402 4279
imp 4280 89
all 4281
imp 4282 89
imp 4283 456
all 4284
all 4285
all 4286
* 142 2954
+ 932 4288
s 4289
* 4290 5
s 4291
= 874 4292
imp 4293 89
all 4294
imp 4295 89
* 1 4292
+ 4297 127
= 17 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4296 4303
imp 4304 89
imp 4305 89
imp 4287 4306
imp 4307 89
imp 4308 89
imp 400 4309
imp 4310 89
imp 4311 89
imp 383 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 2339
all 4321
all 4322
imp 1437 4323
imp 4276 4324
imp 3088 4325
all 4326
all 4327
v n20
* 728 4329
+ 1716 4330
= 402 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 456
all 4336
all 4337
all 4338
* 142 3049
+ 899 4340
s 4341
* 4342 5
s 4343
= 874 4344
imp 4345 89
all 4346
imp 4347 89
* 1 4344
+ 4349 127
= 17 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4348 4355
imp 4356 89
imp 4357 89
imp 4339 4358
imp 4359 89
imp 4360 89
imp 400 4361
imp 4362 89
imp 4363 89
imp 383 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 2339
all 4373
all 4374
imp 1437 4375
imp 1267 4376
imp 3179 4377
all 4378
all 4379
all 4380
spec 2349 899 3188
spec 4381 5 4382
spec 4328 142 4383
spec 4249 1 4384
spec 4160 288 4385
mp 4064 4386 3188
mp 1125 4387 3188
imp 2027 2366
imp 275 4389
all 4390
imp 4391 89
imp 3850 4392
imp 4393 89
imp 4394 89
imp 3472 4395
imp 4396 89
imp 2366 275
imp 300 4398
all 4399
imp 4400 89
imp 2027 4401
imp 4402 89
imp 4403 89
imp 275 4404
imp 4405 89
imp 4406 4099
spec 1448 1 3188
spec 1447 142 4408
spec 4407 288 4409
= 2905 17
imp 4411 89
all 4412
imp 4413 89
imp 2689 2461
imp 300 4415
all 4416
imp 4417 89
imp 3397 4418
imp 4419 89
imp 4420 89
imp 4414 4421
imp 4422 89
= 184 2189
imp 4424 89
all 4425
imp 4426 89
= 874 1716
imp 4428 89
all 4429
imp 4430 89
= 3493 127
imp 4432 89
all 4433
imp 4434 89
imp 2793 2613
imp 296 4436
all 4437
imp 4438 89
imp 3497 4439
imp 4440 89
imp 4441 89
imp 4435 4442
imp 4443 89
= 2708 2635
imp 4445 89
all 4446
imp 4447 89
+ 2640 932
= 17 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4448 4454
imp 4455 89
imp 4456 89
imp 2631 4457
imp 4458 89
imp 4459 89
imp 400 4460
imp 4461 89
imp 4462 89
imp 383 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 300 3958
all 4472
imp 4473 89
imp 3957 4474
imp 4475 89
imp 4476 89
imp 4414 4477
imp 4478 89
imp 3620 4479
imp 1350 4480
imp 4471 4481
imp 4444 4482
imp 4431 4483
= 771 2287
imp 4485 89
all 4486
imp 4487 89
* 932 1
= 4489 142
imp 4490 89
all 4491
imp 4492 89
= 4489 1716
imp 4494 89
all 4495
imp 4496 89
imp 2917 2689
imp 292 4498
all 4499
imp 4500 89
imp 4497 4501
imp 4502 89
imp 4503 89
imp 4493 4504
imp 4505 89
= 3488 2711
imp 4507 89
all 4508
imp 4509 89
+ 2716 2189
= 17 4511
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 4510 4516
imp 4517 89
imp 4518 89
imp 2707 4519
imp 4520 89
imp 4521 89
imp 400 4522
imp 4523 89
imp 4524 89
imp 383 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
= 874 2965
imp 4534 89
all 4535
imp 4536 89
+ 2970 127
= 17 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4537 4543
imp 4544 89
imp 4545 89
imp 2962 4546
imp 4547 89
imp 4548 89
imp 400 4549
imp 4550 89
imp 4551 89
imp 383 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
= 3493 17
imp 4561 89
all 4562
imp 4563 89
imp 300 4019
all 4565
imp 4566 89
imp 4018 4567
imp 4568 89
imp 4569 89
imp 4564 4570
imp 4571 89
imp 4560 4572
imp 1267 4573
imp 4533 4574
imp 4506 4575
imp 4488 4576
all 4577
= 1613 2623
imp 4579 89
all 4580
imp 4581 89
* 2189 1
= 4583 288
imp 4584 89
all 4585
imp 4586 89
= 4583 2287
imp 4588 89
all 4589
imp 4590 89
imp 3039 2793
imp 2027 4592
all 4593
imp 4594 89
imp 4591 4595
imp 4596 89
imp 4597 89
imp 4587 4598
imp 4599 89
= 874 3060
imp 4601 89
all 4602
imp 4603 89
+ 3065 127
= 17 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 4604 4610
imp 4611 89
imp 4612 89
imp 3057 4613
imp 4614 89
imp 4615 89
imp 400 4616
imp 4617 89
imp 4618 89
imp 383 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 2437
imp 4276 4628
imp 2869 4629
imp 4600 4630
imp 4582 4631
all 4632
all 4633
= 2158 2699
imp 4635 89
all 4636
imp 4637 89
= 1520 2623
imp 4639 89
all 4640
imp 4641 89
imp 3131 292
imp 2366 4643
all 4644
imp 4645 89
imp 4642 4646
imp 4647 89
imp 4648 89
imp 2358 4649
imp 4650 89
= 874 3151
imp 4652 89
all 4653
imp 4654 89
+ 3156 127
= 17 4656
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
imp 4655 4661
imp 4662 89
imp 4663 89
imp 3148 4664
imp 4665 89
imp 4666 89
imp 400 4667
imp 4668 89
imp 4669 89
imp 383 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 2437
imp 2402 4679
imp 1640 4680
imp 4651 4681
imp 4638 4682
all 4683
all 4684
all 4685
= 2557 2830
imp 4687 89
all 4688
imp 4689 89
imp 2461 2367
all 4691
imp 4692 89
imp 2362 4693
imp 4694 89
imp 4695 89
imp 2609 4696
imp 4697 89
= 771 2507
imp 4699 89
all 4700
imp 4701 89
+ 2512 142
= 17 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 4702 4708
imp 4709 89
imp 4710 89
imp 2505 4711
imp 4712 89
imp 4713 89
imp 400 4714
imp 4715 89
imp 4716 89
imp 383 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 2438
imp 1640 4726
imp 4698 4727
imp 4690 4728
all 4729
all 4730
all 4731
all 4732
= 2158 2954
imp 4734 89
all 4735
imp 4736 89
imp 4737 2441
all 4738
all 4739
all 4740
all 4741
all 4742
spec 4743 5 3188
spec 4733 899 4744
spec 4686 721 4745
spec 4634 288 4746
spec 4578 1 4747
spec 4484 142 4748
+ 932 1
= 4750 2189
imp 4751 89
all 4752
imp 4753 89
= 184 932
imp 4755 89
all 4756
imp 4757 89
= 874 2189
imp 4759 89
all 4760
imp 4761 89
+ 2189 1
= 4763 5
imp 4764 89
all 4765
imp 4766 89
= 874 5
imp 4768 89
all 4769
imp 4770 89
imp 4767 4771
imp 4762 4772
= 771 17
imp 4774 89
all 4775
imp 4776 89
= 771 5
imp 4778 89
all 4779
imp 4780 89
imp 123 4781
imp 4777 4782
all 4783
spec 140 6 3188
spec 4784 899 4785
spec 4773 932 4786
mp 4758 4787 3188
= 2708 2633
imp 4789 89
all 4790
imp 4791 89
= 3488 6
imp 4793 89
all 4794
imp 4795 89
imp 4796 4767
spec 560 899 3188
spec 4797 932 4798
mp 4792 4799 3188
mp 4754 4788 4800
mp 4427 4749 4801
imp 2613 4415
all 4803
imp 4804 89
imp 3397 4805
imp 4806 89
imp 4807 89
imp 3401 4808
imp 4809 89
* 2189 5
+ 932 4811
+ 127 4583
= 4812 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
* 1716 5
+ 2189 4821
* 1716 1
+ 142 4823
= 4822 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 2793 275
imp 2689 4832
all 4833
imp 4834 89
imp 2689 4835
imp 4836 89
imp 4837 89
imp 2613 4838
imp 4839 89
imp 296 4832
all 4841
imp 4842 89
imp 2689 4843
imp 4844 89
imp 4845 89
imp 300 4846
imp 4847 89
imp 4840 4848
imp 4831 4849
* 2287 5
+ 1716 4851
* 2287 1
+ 127 4853
= 4852 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 2917 275
imp 2793 4862
all 4863
imp 4864 89
imp 2793 4865
imp 4866 89
imp 4867 89
imp 2689 4868
imp 4869 89
imp 300 4862
all 4871
imp 4872 89
imp 2793 4873
imp 4874 89
imp 4875 89
imp 275 4876
imp 4877 89
imp 4870 4878
imp 4861 4879
all 4880
* 2623 5
+ 142 4882
* 2623 1
+ 127 4884
= 4883 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 3039 275
imp 296 4893
all 4894
imp 4895 89
imp 2917 4896
imp 4897 89
imp 4898 89
imp 300 4899
imp 4900 89
imp 300 4893
all 4902
imp 4903 89
imp 2917 4904
imp 4905 89
imp 4906 89
imp 275 4907
imp 4908 89
imp 4901 4909
imp 4892 4910
all 4911
all 4912
spec 1576 899 3188
spec 4913 728 4914
spec 4881 5 4915
spec 4850 721 4916
* 932 0
+ 899 4918
+ 17 4489
= 4919 4920
imp 4921 89
all 4922
imp 4923 89
spec 4818 0 3188
* 899 0
+ 728 4926
* 899 17
+ 5 4928
= 4927 4929
spec 4922 17 3188
= 4919 1
= 899 1
+ 4928 5
* 932 127
+ 4935 17
= 4936 1
* 17 899
+ 5 4938
+ 17 4935
= 1 4940
= 4940 25
* 1 932
= 4489 4943
spec 66 899 3188
spec 4944 17 4945
refl 4929
law 4947
subst 4942 4928 4938 4946 4948
subst 4941 4929 4939 4949 4948
+ 4938 5
* 127 932
+ 4952 1
+ 1 4952
= 4953 4954
spec 15 4938 3188
spec 4955 5 4956
= 4936 42
refl 4934
law 4959
subst 4958 4928 4938 4946 4960
subst 4937 4951 4939 4957 4961
subst 4937 4939 4929 4950 4962
= 1 4936
subst 4964 4934 728 3188 4960
subst 4933 4934 4929 4963 4965
+ 728 0
add0 728
law 4968
+ 899 1
= 4919 4970
mul0 899
law 4972
refl 4927
law 4974
subst 4971 4926 0 4973 4975
subst 4932 4967 728 4969 4976
subst 4932 728 4929 4966 4977
mp 4930 4931 4978
intro 4979
mp 4924 4925 4980
intro 4981
mp 4820 4917 4982
imp 2689 275
imp 2793 4984
all 4985
imp 4986 89
imp 2613 4987
imp 4988 89
imp 4989 89
imp 2689 4990
imp 4991 89
imp 4992 4840
imp 2917 1429
all 4994
imp 4995 89
imp 275 4996
imp 4997 89
imp 4998 89
imp 2793 4999
imp 5000 89
imp 5001 4878
all 5002
spec 1448 899 3188
spec 5003 728 5004
spec 4993 721 5005
mp 3410 5006 3188
mp 4810 4983 5007
mp 4423 4802 5008
mp 3437 5009 3188
mp 1125 5010 3188
mp 4064 5011 3188
mp 4397 4410 5012
mp 4037 4388 5013
spec 4029 17 5014
spec 3967 127 5015
= 402 721
imp 5017 89
all 5018
imp 5019 89
imp 5020 456
all 5021
all 5022
all 5023
* 332 5
s 5025
= 2557 5026
imp 5027 89
all 5028
imp 5029 89
* 1 5026
+ 5031 728
= 17 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5030 5037
imp 5038 89
imp 5039 89
imp 5024 5040
imp 5041 89
imp 5042 89
imp 400 5043
imp 5044 89
imp 5045 89
imp 383 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
subst 4933 4934 4939 4962 4965
subst 5054 728 4939 5055 3188
mp 3906 5016 5056
mp 3863 3188 5057
intro 5058
gen 5059
mp 1127 3846 5060
intro 5061
dne 5062
intro 5063
mp 3804 3188 3188
intro 5065
intro 5066
mp 3806 3188 5067
intro 5068
dne 5069
mp 3804 5064 5070
intro 5071
mp 3801 3188 3188
intro 5073
intro 5074
mp 3806 3188 5075
intro 5076
dne 5077
mp 3801 5072 5078
intro 5079
mp 3807 5080 3188
mp 3246 3188 5081
intro 5082
gen 5083
mp 3809 3188 5084
intro 5085
dne 5086
mp 3229 3188 5087
intro 5088
gen 5089
mp 3812 3845 5090
intro 5091
dne 5092
mp 2437 3188 5093
intro 5094
= 1520 5
imp 5096 89
all 5097
imp 5098 89
imp 275 3221
all 5100
imp 5101 89
imp 3220 5102
imp 5103 89
imp 5104 89
imp 5099 5105
imp 5106 89
= 771 370
imp 5108 89
all 5109
imp 5110 89
+ 375 142
= 17 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5111 5117
imp 5118 89
imp 5119 89
imp 460 5120
imp 5121 89
imp 5122 89
imp 400 5123
imp 5124 89
imp 5125 89
imp 383 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
spec 1157 5 3188
= 1613 5026
imp 5136 89
all 5137
imp 5138 89
+ 5031 288
= 17 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 5139 5145
imp 5146 89
imp 5147 89
imp 5024 5148
imp 5149 89
imp 5150 89
imp 400 5151
imp 5152 89
imp 5153 89
imp 383 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
subst 5162 288 0 3188 3188
mp 5134 5135 5163
subst 1854 5 0 5164 3202
imp 102 1429
all 5166
imp 5167 89
imp 275 5168
imp 5169 89
imp 5170 89
imp 102 5171
imp 5172 89
= 874 2160
imp 5174 89
all 5175
imp 5176 89
+ 2165 127
= 17 5178
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 5177 5183
imp 5184 89
imp 5185 89
imp 2157 5186
imp 5187 89
imp 5188 89
imp 400 5189
imp 5190 89
imp 5191 89
imp 383 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 119
imp 2402 5201
imp 3371 119
imp 4725 5203
all 5204
spec 1354 142 3188
spec 5205 1 5206
spec 5202 17 5207
mp 2429 5208 3188
= 2158 5026
imp 5210 89
all 5211
imp 5212 89
+ 5031 721
= 17 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5213 5219
imp 5220 89
imp 5221 89
imp 5024 5222
imp 5223 89
imp 5224 89
imp 400 5225
imp 5226 89
imp 5227 89
imp 383 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
= 1 288
= 1520 0
imp 5238 89
all 5239
imp 5240 89
imp 102 2367
all 5242
imp 5243 89
imp 2362 5244
imp 5245 89
imp 5246 89
imp 5241 5247
imp 5248 89
= 1487 0
imp 5250 89
all 5251
imp 5252 89
= 1487 288
imp 5254 89
all 5255
imp 5256 89
imp 2027 2027
imp 102 5258
all 5259
imp 5260 89
imp 5257 5261
imp 5262 89
imp 5263 89
imp 5253 5264
imp 5265 89
= 2781 0
imp 5267 89
all 5268
imp 5269 89
= 2781 721
imp 5271 89
all 5272
imp 5273 89
imp 2366 2366
imp 102 5275
all 5276
imp 5277 89
imp 5274 5278
imp 5279 89
imp 5280 89
imp 5270 5281
imp 5282 89
imp 102 4398
all 5284
imp 5285 89
imp 2027 5286
imp 5287 89
imp 5288 89
imp 102 5289
imp 5290 89
= 288 1
imp 5291 5292
imp 5283 5293
= 70 0
imp 5295 89
all 5296
imp 5297 89
= 70 728
imp 5299 89
all 5300
imp 5301 89
imp 2461 300
imp 102 5303
all 5304
imp 5305 89
imp 5302 5306
imp 5307 89
imp 5308 89
imp 5298 5309
imp 5310 89
imp 2461 275
imp 102 5312
all 5313
imp 5314 89
imp 2366 5315
imp 5316 89
imp 5317 89
imp 102 5318
imp 5319 89
imp 5320 119
imp 5311 5321
all 5322
imp 102 301
all 5324
imp 5325 89
imp 287 5326
imp 5327 89
imp 5328 89
imp 5298 5329
imp 5330 89
imp 102 310
all 5332
imp 5333 89
imp 300 5334
imp 5335 89
imp 5336 89
imp 102 5337
imp 5338 89
imp 5339 119
imp 5331 5340
all 5341
all 5342
spec 323 0 3188
spec 5343 142 5344
spec 5323 142 5345
spec 5294 127 5346
spec 1831 142 3188
mp 5266 5347 5348
imp 275 2462
all 5350
imp 5351 89
imp 2457 5352
imp 5353 89
imp 5354 89
imp 3375 5355
imp 5356 89
subst 5357 288 0 3188 3188
mp 5249 5349 5358
refl 142
law 5360
subst 5237 142 127 5359 5361
subst 5236 127 142 5362 3188
mp 2227 5209 5363
spec 1831 1 3188
subst 5173 1 17 5364 5365
subst 5107 0 5 5165 5366
mp 2437 3188 5367
intro 5368
mp 3797 5095 5369
intro 5370
dne 5371
intro 5372
intro 5373
intro 5374
intro 5375
intro 5376
gen 5377
gen 5378
gen 5379
gen 5380
gen 5381
gen 5382
intro 5383
gen 5384
mp 3732 3795 5385
mp 2449 3719 5386
intro 5387
* 967 2287
+ 1716 5389
= 402 5390
imp 5391 89
all 5392
imp 5393 89
imp 5394 456
all 5395
all 5396
all 5397
* 770 932
+ 899 5399
s 5400
* 5401 5
s 5402
= 874 5403
imp 5404 89
all 5405
imp 5406 89
* 1 5403
+ 5408 127
= 17 5409
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
imp 5407 5414
imp 5415 89
imp 5416 89
imp 5398 5417
imp 5418 89
imp 5419 89
imp 400 5420
imp 5421 89
imp 5422 89
imp 383 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 2339
all 5432
imp 2341 5433
all 5434
* 0 1716
+ 2189 5436
= 402 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 456
all 5442
all 5443
all 5444
* 0 899
+ 728 5446
s 5447
* 5448 5
s 5449
= 874 5450
imp 5451 89
all 5452
imp 5453 89
* 1 5450
+ 5455 127
= 17 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5454 5461
imp 5462 89
imp 5463 89
imp 5445 5464
imp 5465 89
imp 5466 89
imp 400 5467
imp 5468 89
imp 5469 89
imp 383 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 275 300
imp 292 5479
all 5480
imp 5481 89
imp 261 5482
imp 5483 89
imp 5484 89
imp 283 5485
imp 5486 89
imp 5478 5487
all 5488
ind 2341
imp 5200 2536
imp 2188 5491
spec 5205 17 5206
spec 5492 1 5493
mp 2227 5494 3188
= 771 5026
imp 5496 89
all 5497
imp 5498 89
+ 5031 142
= 17 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5499 5505
imp 5506 89
imp 5507 89
imp 5024 5508
imp 5509 89
imp 5510 89
imp 400 5511
imp 5512 89
imp 5513 89
imp 383 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
* 0 288
+ 142 5523
* 0 721
+ 288 5525
= 5526 1
+ 142 0
add0 142
law 5529
+ 288 1
= 5526 5531
spec 49 288 3188
refl 5524
law 5534
subst 5532 5523 0 5533 5535
subst 5527 5528 142 5530 5536
subst 5522 5524 142 5537 3188
mp 2429 5495 5538
subst 2339 17 1 5539 3188
intro 5540
gen 5541
mp 5489 5490 5542
* 899 2623
+ 2287 5544
= 402 5545
imp 5546 89
all 5547
imp 5548 89
imp 5549 456
all 5550
all 5551
all 5552
* 288 2189
+ 932 5554
s 5555
* 5556 5
s 5557
= 874 5558
imp 5559 89
all 5560
imp 5561 89
* 1 5558
+ 5563 127
= 17 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5562 5569
imp 5570 89
imp 5571 89
imp 5553 5572
imp 5573 89
imp 5574 89
imp 400 5575
imp 5576 89
imp 5577 89
imp 383 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
* 5 721
+ 288 5589
spec 1128 5590 3188
imp 2366 3221
all 5592
imp 5593 89
imp 3220 5594
imp 5595 89
imp 5596 89
imp 2358 5597
imp 5598 89
imp 275 292
imp 2366 5600
all 5601
imp 5602 89
imp 5099 5603
imp 5604 89
imp 5605 89
imp 2358 5606
imp 5607 89
+ 5545 2623
= 402 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 456
all 5614
all 5615
all 5616
+ 5555 2189
s 5618
* 5619 5
s 5620
= 771 5621
imp 5622 89
all 5623
imp 5624 89
* 1 5621
+ 5626 142
= 17 5627
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 5625 5632
imp 5633 89
imp 5634 89
imp 5617 5635
imp 5636 89
imp 5637 89
imp 400 5638
imp 5639 89
imp 5640 89
imp 383 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
* 932 2699
+ 2623 5650
= 402 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 456
all 5656
all 5657
all 5658
* 721 1716
+ 2189 5660
s 5661
* 5662 5
s 5663
= 771 5664
imp 5665 89
all 5666
imp 5667 89
* 1 5664
+ 5669 142
= 17 5670
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
imp 5668 5675
imp 5676 89
imp 5677 89
imp 5659 5678
imp 5679 89
imp 5680 89
imp 400 5681
imp 5682 89
imp 5683 89
imp 383 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
+ 5651 2699
= 402 5693
imp 5694 89
all 5695
imp 5696 89
imp 5697 456
all 5698
all 5699
all 5700
+ 5661 1716
s 5702
* 5703 5
s 5704
= 1613 5705
imp 5706 89
all 5707
imp 5708 89
* 1 5705
+ 5710 288
= 17 5711
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
imp 5709 5716
imp 5717 89
imp 5718 89
imp 5701 5719
imp 5720 89
imp 5721 89
imp 400 5722
imp 5723 89
imp 5724 89
imp 383 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 2461 310
all 5734
imp 5735 89
imp 300 5736
imp 5737 89
imp 5738 89
imp 2366 5739
imp 5740 89
imp 2774 5741
imp 5733 5742
imp 5692 5743
imp 2739 5744
= 3488 2841
imp 5746 89
all 5747
imp 5748 89
+ 2846 2189
= 17 5750
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 5749 5755
imp 5756 89
imp 5757 89
imp 2838 5758
imp 5759 89
imp 5760 89
imp 400 5761
imp 5762 89
imp 5763 89
imp 383 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
* 2189 2830
+ 2699 5773
= 402 5774
imp 5775 89
all 5776
imp 5777 89
imp 5778 456
all 5779
all 5780
all 5781
s 2289
* 5783 5
s 5784
= 1613 5785
imp 5786 89
all 5787
imp 5788 89
* 1 5785
+ 5790 288
= 17 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 5789 5796
imp 5797 89
imp 5798 89
imp 5782 5799
imp 5800 89
imp 5801 89
imp 400 5802
imp 5803 89
imp 5804 89
imp 383 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
+ 5774 2830
= 402 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 456
all 5819
all 5820
all 5821
+ 2289 2287
s 5823
* 5824 5
s 5825
= 771 5826
imp 5827 89
all 5828
imp 5829 89
* 1 5826
+ 5831 142
= 17 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 5830 5837
imp 5838 89
imp 5839 89
imp 5822 5840
imp 5841 89
imp 5842 89
imp 400 5843
imp 5844 89
imp 5845 89
imp 383 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 2613 310
all 5855
imp 5856 89
imp 300 5857
imp 5858 89
imp 5859 89
imp 2461 5860
imp 5861 89
imp 2613 1429
all 5863
imp 5864 89
imp 275 5865
imp 5866 89
imp 5867 89
imp 2461 5868
imp 5869 89
imp 5862 5870
imp 5854 5871
imp 5813 5872
imp 5772 5873
all 5874
= 3572 2965
imp 5876 89
all 5877
imp 5878 89
+ 2970 1716
= 17 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5879 5885
imp 5886 89
imp 5887 89
imp 2962 5888
imp 5889 89
imp 5890 89
imp 400 5891
imp 5892 89
imp 5893 89
imp 383 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
* 1716 2954
+ 2830 5903
= 402 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 456
all 5909
all 5910
all 5911
s 5545
* 5913 5
s 5914
= 1613 5915
imp 5916 89
all 5917
imp 5918 89
* 1 5915
+ 5920 288
= 17 5921
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 5919 5926
imp 5927 89
imp 5928 89
imp 5912 5929
imp 5930 89
imp 5931 89
imp 400 5932
imp 5933 89
imp 5934 89
imp 383 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
+ 5904 2954
= 402 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 456
all 5949
all 5950
all 5951
s 5609
* 5953 5
s 5954
= 771 5955
imp 5956 89
all 5957
imp 5958 89
* 1 5955
+ 5960 142
= 17 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 5959 5966
imp 5967 89
imp 5968 89
imp 5952 5969
imp 5970 89
imp 5971 89
imp 400 5972
imp 5973 89
imp 5974 89
imp 383 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 2689 310
all 5984
imp 5985 89
imp 300 5986
imp 5987 89
imp 5988 89
imp 2613 5989
imp 5990 89
imp 2689 1429
all 5992
imp 5993 89
imp 275 5994
imp 5995 89
imp 5996 89
imp 2613 5997
imp 5998 89
imp 5991 5999
imp 5983 6000
imp 5943 6001
imp 5902 6002
all 6003
all 6004
= 2158 3060
imp 6006 89
all 6007
imp 6008 89
+ 3065 721
= 17 6010
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
imp 6009 6015
imp 6016 89
imp 6017 89
imp 3057 6018
imp 6019 89
imp 6020 89
imp 400 6021
imp 6022 89
imp 6023 89
imp 383 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
* 2287 3049
+ 2954 6033
= 402 6034
imp 6035 89
all 6036
imp 6037 89
imp 6038 456
all 6039
all 6040
all 6041
s 5651
* 6043 5
s 6044
= 1613 6045
imp 6046 89
all 6047
imp 6048 89
* 1 6045
+ 6050 288
= 17 6051
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 6049 6056
imp 6057 89
imp 6058 89
imp 6042 6059
imp 6060 89
imp 6061 89
imp 400 6062
imp 6063 89
imp 6064 89
imp 383 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
+ 6034 3049
= 402 6074
imp 6075 89
all 6076
imp 6077 89
imp 6078 456
all 6079
all 6080
all 6081
s 5693
* 6083 5
s 6084
= 771 6085
imp 6086 89
all 6087
imp 6088 89
* 1 6085
+ 6090 142
= 17 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 6089 6096
imp 6097 89
imp 6098 89
imp 6082 6099
imp 6100 89
imp 6101 89
imp 400 6102
imp 6103 89
imp 6104 89
imp 383 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6113 2277
imp 6073 6114
imp 6032 6115
all 6116
all 6117
all 6118
= 2158 3151
imp 6120 89
all 6121
imp 6122 89
+ 3156 721
= 17 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6123 6129
imp 6130 89
imp 6131 89
imp 3148 6132
imp 6133 89
imp 6134 89
imp 400 6135
imp 6136 89
imp 6137 89
imp 383 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
+ 2189 3140
= 402 6147
imp 6148 89
all 6149
imp 6150 89
imp 6151 456
all 6152
all 6153
all 6154
+ 728 2830
s 6156
* 6157 5
s 6158
= 771 6159
imp 6160 89
all 6161
imp 6162 89
* 1 6159
+ 6164 142
= 17 6165
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6163 6170
imp 6171 89
imp 6172 89
imp 6155 6173
imp 6174 89
imp 6175 89
imp 400 6176
imp 6177 89
imp 6178 89
imp 383 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 2277
imp 2227 6188
imp 6146 6189
all 6190
all 6191
all 6192
all 6193
* 17 728
+ 721 6195
spec 2285 728 3188
spec 6194 6196 6197
spec 6119 288 6198
spec 6005 1 6199
spec 5875 5 6200
spec 5745 127 6201
mp 2663 6202 3188
mp 5586 6203 3188
+ 721 893
+ 6196 728
* 332 899
+ 728 6207
= 6208 1
+ 721 728
+ 6195 6210
* 127 899
+ 728 6212
+ 6213 899
= 1 6214
= 6214 1
+ 6195 721
+ 6217 728
+ 6212 728
+ 6219 1
+ 728 1
+ 6212 6221
= 6220 6222
+ 2298 5
+ 6224 1
+ 2298 8
= 6225 6226
all 6227
spec 23 6195 3188
spec 6228 721 6229
spec 6223 728 6230
+ 1 899
= 6214 6232
+ 1 728
= 6221 6234
spec 15 721 3188
spec 6235 6195 6236
refl 6206
law 6238
subst 6233 6196 6217 6237 6239
subst 6216 6218 6211 6231 6240
subst 6215 6206 6211 6241 6239
+ 6195 728
+ 721 6243
+ 6212 1
+ 728 6245
= 6246 6222
+ 899 8
+ 5 4970
= 6248 6249
all 6250
spec 34 721 3188
spec 6251 6195 6252
spec 6247 728 6253
= 6208 6221
= 6207 1
+ 51 17
* 6257 728
+ 51 127
* 6259 899
= 6260 1
+ 728 6195
= 4970 6232
spec 15 728 3188
spec 6263 6195 6264
* 51 728
+ 6266 6195
* 51 899
+ 6268 6212
+ 1 6212
= 6269 6270
spec 56 728 3188
refl 6267
law 6273
subst 6271 6266 728 6272 6274
* 6259 1
+ 55 546
= 6276 6277
+ 51 5
* 6279 1
+ 55 59
= 6280 6281
all 6282
spec 80 51 3188
spec 6283 17 6284
spec 6278 728 6285
subst 6261 6267 6262 6275 6286
subst 6261 6262 6243 6265 6287
* 1 899
= 6207 6289
= 332 1
+ 17 51
+ 1 127
= 128 6293
spec 15 17 3188
spec 6294 51 6295
+ 127 51
= 1 6297
= 6297 1
+ 17 0
s 6300
+ 127 0
s 6302
= 6303 208
add0 17
law 6305
refl 6301
law 6307
subst 6304 6300 17 6306 6308
addS 17 0
law 6310
subst 6299 6301 183 6309 6311
refl 6292
law 6313
subst 6298 6292 183 6312 6314
subst 6291 6292 6257 6296 6315
refl 893
law 6317
subst 6290 183 6257 6316 6318
subst 6256 6258 6243 6288 6319
refl 6205
law 6321
subst 6255 893 6243 6320 6322
subst 6209 6244 6211 6254 6323
subst 6209 6211 6206 6242 6324
subst 5162 6205 6206 6325 3188
mp 5649 6204 6326
= 874 5664
imp 6328 89
all 6329
imp 6330 89
+ 5669 127
= 17 6332
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 6331 6337
imp 6338 89
imp 6339 89
imp 5659 6340
imp 6341 89
imp 6342 89
imp 400 6343
imp 6344 89
imp 6345 89
imp 383 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 2461 3376
all 6355
imp 6356 89
imp 3375 6357
imp 6358 89
imp 6359 89
imp 2453 6360
imp 6361 89
imp 6354 6362
spec 6363 1 3188
mp 5586 6364 3188
mp 5608 6327 6365
mp 5599 3188 6366
intro 6367
gen 6368
mp 5588 5591 6369
intro 6370
dne 6371
intro 6372
gen 6373
intro 6374
gen 6375
mp 5435 5543 6376
intro 6377
intro 6378
intro 6379
gen 6380
gen 6381
gen 6382
gen 6383
gen 6384
mp 2350 5388 6385
intro 6386
= 142 0
imp 6388 89
= 288 208
imp 6390 89
all 6391
spec 213 142 3188
mp 6389 6393 3188
imp 2027 301
all 6395
imp 6396 89
imp 287 6397
imp 6398 89
imp 6399 89
imp 3252 6400
imp 6401 89
imp 2366 2028
all 6403
imp 6404 89
imp 2023 6405
imp 6406 89
imp 6407 89
imp 2592 6408
imp 6409 89
= 402 3058
imp 6411 89
all 6412
imp 6413 89
imp 6414 456
all 6415
all 6416
all 6417
s 2709
* 6419 5
s 6420
= 874 6421
imp 6422 89
all 6423
imp 6424 89
* 1 6421
+ 6426 127
= 17 6427
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
imp 6425 6432
imp 6433 89
imp 6434 89
imp 6418 6435
imp 6436 89
imp 6437 89
imp 400 6438
imp 6439 89
imp 6440 89
imp 383 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
spec 1128 967 3188
imp 2027 2614
all 6453
imp 6454 89
imp 2609 6455
imp 6456 89
imp 6457 89
imp 2362 6458
imp 6459 89
imp 2613 275
imp 2366 6461
all 6462
imp 6463 89
imp 2461 6464
imp 6465 89
imp 6466 89
imp 2027 6467
imp 6468 89
imp 2613 4398
all 6470
imp 6471 89
imp 2027 6472
imp 6473 89
imp 6474 89
imp 2461 6475
imp 6476 89
imp 6469 6477
imp 300 5312
all 6479
imp 6480 89
imp 2366 6481
imp 6482 89
imp 6483 89
imp 275 6484
imp 6485 89
imp 2774 6486
all 6487
spec 1448 142 3188
spec 6488 721 6489
spec 6478 127 6490
* 721 5
= 1520 6492
imp 6493 89
all 6494
imp 6495 89
* 728 17
= 59 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 2614
all 6502
imp 6503 89
imp 2609 6504
imp 6505 89
imp 6506 89
imp 6496 6507
imp 6508 89
* 899 5
+ 6497 6510
+ 721 3493
= 6511 6512
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
* 899 127
* 932 5
+ 6520 6521
+ 728 4489
= 6522 6523
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
= 59 6520
imp 6531 89
all 6532
imp 6533 89
imp 6534 6461
all 6535
imp 6536 89
imp 2461 6537
imp 6538 89
imp 6539 89
imp 6501 6540
imp 6541 89
imp 6542 6469
imp 6530 6543
* 932 142
+ 6545 4811
= 6546 4813
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
= 59 6545
imp 6554 89
all 6555
imp 6556 89
imp 6557 4984
all 6558
imp 6559 89
imp 2613 6560
imp 6561 89
imp 6562 89
imp 6534 6563
imp 6564 89
imp 300 4984
all 6566
imp 6567 89
imp 2613 6568
imp 6569 89
imp 6570 89
imp 275 6571
imp 6572 89
imp 6565 6573
imp 6553 6574
all 6575
+ 142 4821
+ 127 4823
= 6577 6578
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 300 4832
all 6586
imp 6587 89
imp 2689 6588
imp 6589 89
imp 6590 89
imp 275 6591
imp 6592 89
imp 4848 6593
imp 6585 6594
all 6595
all 6596
spec 1576 721 3188
spec 6597 1487 6598
spec 6576 142 6599
spec 6544 127 6600
+ 6492 6497
+ 288 2905
= 6602 6603
imp 6604 89
all 6605
imp 6606 89
spec 6517 5 3188
+ 1487 6492
* 721 0
+ 142 6610
= 6609 6611
spec 6605 0 3188
* 728 0
+ 1 6614
= 6602 6615
* 1 288
+ 6492 6617
+ 2699 899
s 6619
= 402 6620
imp 6621 89
all 6622
imp 6623 89
imp 6624 456
all 6625
all 6626
all 6627
+ 6545 6212
s 6629
+ 6630 1
+ 1716 288
s 6632
s 6633
* 6634 5
s 6635
= 6631 6636
imp 6637 89
all 6638
imp 6639 89
* 1 6636
+ 6641 6629
= 17 6642
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
imp 6640 6647
imp 6648 89
imp 6649 89
imp 6628 6650
imp 6651 89
imp 6652 89
imp 400 6653
imp 6654 89
imp 6655 89
imp 383 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
= 2557 6636
imp 6665 89
all 6666
imp 6667 89
+ 6641 728
= 17 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 6668 6674
imp 6675 89
imp 6676 89
imp 6628 6677
imp 6678 89
imp 6679 89
imp 400 6680
imp 6681 89
imp 6682 89
imp 383 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
+ 2830 932
s 6692
= 402 6693
imp 6694 89
all 6695
imp 6696 89
imp 6697 456
all 6698
all 6699
all 6700
+ 2287 721
s 6702
s 6703
* 6704 5
s 6705
= 2632 6706
imp 6707 89
all 6708
imp 6709 89
* 1 6706
+ 6711 899
= 17 6712
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 6710 6717
imp 6718 89
imp 6719 89
imp 6701 6720
imp 6721 89
imp 6722 89
imp 400 6723
imp 6724 89
imp 6725 89
imp 383 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
= 874 6706
imp 6735 89
all 6736
imp 6737 89
+ 6711 127
= 17 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 6738 6744
imp 6745 89
imp 6746 89
imp 6701 6747
imp 6748 89
imp 6749 89
imp 400 6750
imp 6751 89
imp 6752 89
imp 383 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 5292
imp 6734 6762
+ 2954 2189
s 6764
= 402 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 456
all 6770
all 6771
all 6772
+ 2623 728
s 6774
s 6775
* 6776 5
s 6777
= 771 6778
imp 6779 89
all 6780
imp 6781 89
* 1 6778
+ 6783 142
= 17 6784
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 6782 6789
imp 6790 89
imp 6791 89
imp 6773 6792
imp 6793 89
imp 6794 89
imp 400 6795
imp 6796 89
imp 6797 89
imp 383 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
= 874 6778
imp 6807 89
all 6808
imp 6809 89
+ 6783 127
= 17 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 6810 6816
imp 6817 89
imp 6818 89
imp 6773 6819
imp 6820 89
imp 6821 89
imp 400 6822
imp 6823 89
imp 6824 89
imp 383 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6833 119
imp 6806 6834
all 6835
+ 899 17
s 6837
spec 1354 6838 3188
spec 6836 142 6839
spec 6763 6618 6840
= 2632 5026
imp 6842 89
all 6843
imp 6844 89
+ 5031 899
= 17 6846
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 6845 6851
imp 6852 89
imp 6853 89
imp 5024 6854
imp 6855 89
imp 6856 89
imp 400 6857
imp 6858 89
imp 6859 89
imp 383 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
+ 1 932
+ 932 127
s 6870
= 6869 6871
= 1 899
refl 728
law 6874
subst 6873 728 183 3188 6875
+ 332 932
= 6877 1
+ 17 899
+ 51 6879
= 1 6871
= 6871 1
+ 6879 51
+ 127 932
+ 6884 51
= 6885 1
+ 51 899
+ 17 6887
+ 127 246
+ 51 128
= 6889 6890
+ 142 8
+ 5 143
= 6892 6893
all 6894
spec 34 17 3188
spec 6895 51 6896
spec 6891 899 6897
+ 899 51
+ 17 6899
+ 932 51
+ 127 6901
= 6902 128
= 4750 6869
spec 15 899 3188
spec 6904 51 6905
refl 6900
law 6907
subst 6903 6899 6887 6906 6908
+ 6884 1
+ 127 4750
= 6910 6911
+ 142 5
+ 6913 1
= 6914 6892
all 6915
spec 23 17 3188
spec 6916 899 6917
spec 6912 51 6918
subst 6886 6900 6888 6909 6919
subst 6886 6888 6880 6898 6920
s 6879
= 1 6885
+ 6879 0
s 6924
+ 6884 0
s 6926
= 6927 208
add0 6879
law 6929
refl 6925
law 6931
subst 6928 6924 6879 6930 6932
addS 6879 0
law 6934
subst 6886 6925 6922 6933 6935
refl 6883
law 6937
subst 6923 6883 6922 6936 6938
= 6871 208
spec 6904 17 6905
refl 6838
law 6942
subst 6940 6837 6879 6941 6943
subst 6882 6922 6883 6939 6944
subst 6882 6883 6880 6921 6945
subst 6881 6838 6880 6946 6943
+ 6257 899
+ 6259 1
= 6949 6890
+ 6279 1
+ 51 8
= 6951 6952
all 6953
spec 23 51 3188
spec 6954 17 6955
spec 6950 899 6956
= 6877 6869
+ 183 899
refl 6959
law 6960
subst 6958 183 6257 6316 6961
subst 6878 6948 6880 6957 6962
subst 6878 6880 6838 6947 6963
subst 6872 183 728 6876 6964
subst 6868 2237 6838 6965 3188
mp 6691 6841 6966
s 6620
= 402 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 456
all 6973
all 6974
all 6975
* 932 899
+ 142 899
* 127 6978
+ 6977 6979
s 6980
+ 6981 1
s 6634
* 6983 5
s 6984
= 6982 6985
imp 6986 89
all 6987
imp 6988 89
* 1 6985
+ 6990 6980
= 17 6991
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 6989 6996
imp 6997 89
imp 6998 89
imp 6976 6999
imp 7000 89
imp 7001 89
imp 400 7002
imp 7003 89
imp 7004 89
imp 383 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
imp 6664 7014
= 2632 1364
imp 7016 89
all 7017
imp 7018 89
+ 1369 899
= 17 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 7019 7025
imp 7026 89
imp 7027 89
imp 1362 7028
imp 7029 89
imp 7030 89
imp 400 7031
imp 7032 89
imp 7033 89
imp 383 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
* 2189 288
+ 7043 1909
s 7044
+ 7045 1
= 7046 6706
imp 7047 89
all 7048
imp 7049 89
+ 6711 7044
= 17 7051
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
imp 7050 7056
imp 7057 89
imp 7058 89
imp 6701 7059
imp 7060 89
imp 7061 89
imp 400 7062
imp 7063 89
imp 7064 89
imp 383 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
s 6693
= 402 7074
imp 7075 89
all 7076
imp 7077 89
imp 7078 456
all 7079
all 7080
all 7081
* 2189 127
+ 288 127
* 142 7084
+ 7083 7085
s 7086
+ 7087 1
s 6704
* 7089 5
s 7090
= 7088 7091
imp 7092 89
all 7093
imp 7094 89
* 1 7091
+ 7096 7086
= 17 7097
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 7095 7102
imp 7103 89
imp 7104 89
imp 7082 7105
imp 7106 89
imp 7107 89
imp 400 7108
imp 7109 89
imp 7110 89
imp 383 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 7073 7120
imp 7121 89
imp 1307 7122
imp 1640 7123
= 402 2633
imp 7125 89
all 7126
imp 7127 89
imp 7128 456
all 7129
all 7130
all 7131
* 1189 5
s 7133
= 874 7134
imp 7135 89
all 7136
imp 7137 89
* 1 7134
+ 7139 127
= 17 7140
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
imp 7138 7145
imp 7146 89
imp 7147 89
imp 7132 7148
imp 7149 89
imp 7150 89
imp 400 7151
imp 7152 89
imp 7153 89
imp 383 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
* 1716 142
* 288 127
+ 7163 7164
s 7165
+ 7166 1
= 7167 6778
imp 7168 89
all 7169
imp 7170 89
+ 6783 7165
= 17 7172
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
imp 7171 7177
imp 7178 89
imp 7179 89
imp 6773 7180
imp 7181 89
imp 7182 89
imp 400 7183
imp 7184 89
imp 7185 89
imp 383 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
s 6765
= 402 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 456
all 7200
all 7201
all 7202
* 1716 127
* 288 1578
+ 7204 7205
s 7206
+ 7207 1
s 6776
* 7209 5
s 7210
= 7208 7211
imp 7212 89
all 7213
imp 7214 89
* 1 7211
+ 7216 7206
= 17 7217
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 7215 7222
imp 7223 89
imp 7224 89
imp 7203 7225
imp 7226 89
imp 7227 89
imp 400 7228
imp 7229 89
imp 7230 89
imp 383 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
imp 7194 7240
imp 7241 89
imp 7162 7242
imp 4276 7243
all 7244
+ 3049 899
s 7246
= 402 7247
imp 7248 89
all 7249
imp 7250 89
imp 7251 456
all 7252
all 7253
all 7254
* 2287 142
+ 7256 1728
s 7257
+ 7258 1
+ 2699 288
s 7260
s 7261
* 7262 5
s 7263
= 7259 7264
imp 7265 89
all 7266
imp 7267 89
* 1 7264
+ 7269 7257
= 17 7270
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
imp 7268 7275
imp 7276 89
imp 7277 89
imp 7255 7278
imp 7279 89
imp 7280 89
imp 400 7281
imp 7282 89
imp 7283 89
imp 383 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
s 7247
= 402 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 456
all 7298
all 7299
all 7300
* 2287 127
+ 7302 1775
s 7303
+ 7304 1
s 7262
* 7306 5
s 7307
= 7305 7308
imp 7309 89
all 7310
imp 7311 89
* 1 7308
+ 7313 7303
= 17 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7312 7319
imp 7320 89
imp 7321 89
imp 7301 7322
imp 7323 89
imp 7324 89
imp 400 7325
imp 7326 89
imp 7327 89
imp 383 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 7292 7337
imp 7338 89
imp 1419 7339
imp 1350 7340
all 7341
all 7342
= 402 3149
imp 7344 89
all 7345
imp 7346 89
imp 7347 456
all 7348
all 7349
all 7350
s 2839
* 7352 5
s 7353
= 874 7354
imp 7355 89
all 7356
imp 7357 89
* 1 7354
+ 7359 127
= 17 7360
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 7358 7365
imp 7366 89
imp 7367 89
imp 7351 7368
imp 7369 89
imp 7370 89
imp 400 7371
imp 7372 89
imp 7373 89
imp 383 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
+ 3140 899
s 7383
= 402 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 456
all 7389
all 7390
all 7391
* 2623 142
+ 7393 1728
s 7394
+ 7395 1
+ 2830 288
s 7397
s 7398
* 7399 5
s 7400
= 7396 7401
imp 7402 89
all 7403
imp 7404 89
* 1 7401
+ 7406 7394
= 17 7407
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
imp 7405 7412
imp 7413 89
imp 7414 89
imp 7392 7415
imp 7416 89
imp 7417 89
imp 400 7418
imp 7419 89
imp 7420 89
imp 383 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
s 7384
= 402 7430
imp 7431 89
all 7432
imp 7433 89
imp 7434 456
all 7435
all 7436
all 7437
* 2623 127
+ 7439 1775
s 7440
+ 7441 1
s 7399
* 7443 5
s 7444
= 7442 7445
imp 7446 89
all 7447
imp 7448 89
* 1 7445
+ 7450 7440
= 17 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 7449 7456
imp 7457 89
imp 7458 89
imp 7438 7459
imp 7460 89
imp 7461 89
imp 400 7462
imp 7463 89
imp 7464 89
imp 383 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
imp 7429 7474
imp 7475 89
imp 1419 7476
imp 1350 7477
all 7478
all 7479
all 7480
imp 7382 7481
imp 5772 7482
s 2954
= 402 7484
imp 7485 89
all 7486
imp 7487 89
imp 7488 456
all 7489
all 7490
all 7491
s 2963
* 7493 5
s 7494
= 874 7495
imp 7496 89
all 7497
imp 7498 89
* 1 7495
+ 7500 127
= 17 7501
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
imp 7499 7506
imp 7507 89
imp 7508 89
imp 7492 7509
imp 7510 89
imp 7511 89
imp 400 7512
imp 7513 89
imp 7514 89
imp 383 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
+ 4277 899
s 7524
= 402 7525
imp 7526 89
all 7527
imp 7528 89
imp 7529 456
all 7530
all 7531
all 7532
+ 2954 288
s 7534
s 7535
* 7536 5
s 7537
= 1731 7538
imp 7539 89
all 7540
imp 7541 89
* 1 7538
+ 7543 1729
= 17 7544
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 7542 7549
imp 7550 89
imp 7551 89
imp 7533 7552
imp 7553 89
imp 7554 89
imp 400 7555
imp 7556 89
imp 7557 89
imp 383 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
s 7525
= 402 7567
imp 7568 89
all 7569
imp 7570 89
imp 7571 456
all 7572
all 7573
all 7574
s 7536
* 7576 5
s 7577
= 1778 7578
imp 7579 89
all 7580
imp 7581 89
* 1 7578
+ 7583 1776
= 17 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7582 7589
imp 7590 89
imp 7591 89
imp 7575 7592
imp 7593 89
imp 7594 89
imp 400 7595
imp 7596 89
imp 7597 89
imp 383 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 7566 7607
imp 7608 89
imp 1419 7609
imp 1350 7610
all 7611
all 7612
all 7613
imp 7523 7614
imp 3115 7615
all 7616
spec 1821 899 3188
spec 7617 721 7618
spec 7483 1 7619
mp 2739 7620 3188
mp 6449 7621 3188
spec 7343 17 7622
spec 7245 5 7623
spec 7124 288 7624
mp 1350 7625 3188
= 2708 5026
imp 7627 89
all 7628
imp 7629 89
+ 5031 932
= 17 7631
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
imp 7630 7636
imp 7637 89
imp 7638 89
imp 5024 7639
imp 7640 89
imp 7641 89
imp 400 7642
imp 7643 89
imp 7644 89
imp 383 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
subst 7653 728 183 3188 3188
mp 7042 7626 7654
mp 6664 3188 3188
intro 7656
intro 7657
mp 7015 7655 7658
intro 7659
dne 7660
mp 6664 6967 7661
subst 5237 142 6618 7662 5361
= 6602 1
+ 6617 5589
+ 6618 6610
+ 6497 5589
+ 7667 6614
= 1 7668
= 7668 1
+ 7665 0
add0 7665
law 7672
+ 7665 6610
+ 5589 6195
+ 7675 6614
+ 7675 1
= 7676 7677
mul0 721
law 7679
refl 7674
law 7681
subst 7678 6610 0 7680 7682
= 7668 6615
= 7667 1
+ 5589 6617
+ 6195 1
+ 1 6195
= 7687 7688
spec 15 5589 3188
spec 7689 6617 7690
+ 1 5589
= 7667 7692
* 1 728
= 2905 7694
spec 66 721 3188
spec 7695 5 7696
refl 6618
law 7698
subst 7693 6492 5589 7697 7699
subst 7685 7686 7665 7691 7700
refl 7666
law 7702
subst 7684 6618 7665 7701 7703
subst 7670 7674 7671 7683 7704
subst 7670 7671 7665 7673 7705
subst 7669 7666 7665 7706 7703
+ 6617 6492
+ 5589 6497
+ 5589 1
= 7709 7710
refl 7708
law 7712
subst 7711 6492 5589 7697 7713
+ 1 6497
= 6602 7715
* 1 721
= 2781 7717
spec 66 288 3188
spec 7718 1 7719
refl 6609
law 7721
subst 7716 1487 6617 7720 7722
subst 7664 7708 7665 7714 7723
subst 7664 7665 7666 7707 7724
subst 6616 6618 142 7663 7725
mp 6612 6613 7726
intro 7727
mp 6607 6608 7728
intro 7729
mp 6519 6601 7730
imp 6501 292
imp 2461 7732
all 7733
imp 7734 89
imp 6496 7735
imp 7736 89
imp 7737 89
imp 2609 7738
imp 7739 89
imp 6534 275
imp 2613 7741
all 7742
imp 7743 89
imp 6501 7744
imp 7745 89
imp 7746 89
imp 2461 7747
imp 7748 89
imp 7749 6542
imp 5999 6573
all 7751
spec 1448 721 3188
spec 7752 1487 7753
spec 7750 127 7754
imp 2366 292
imp 2461 7756
all 7757
imp 7758 89
imp 2358 7759
imp 7760 89
imp 7761 89
imp 2609 7762
imp 7763 89
imp 2461 2063
all 7765
imp 2613 2086
all 7767
imp 2613 5312
all 7769
imp 7770 89
imp 2366 7771
imp 7772 89
imp 7773 89
imp 2461 7774
imp 7775 89
imp 7776 7749
imp 7768 7777
imp 2689 2086
all 7779
imp 2689 6461
all 7781
imp 7782 89
imp 2461 7783
imp 7784 89
imp 7785 89
imp 2613 7786
imp 7787 89
= 59 4928
imp 7789 89
all 7790
imp 7791 89
= 59 4935
imp 7793 89
all 7794
imp 7795 89
imp 7796 275
imp 2689 7797
all 7798
imp 7799 89
imp 7792 7800
imp 7801 89
imp 7802 89
imp 2613 7803
imp 7804 89
imp 7788 7805
imp 7780 7806
all 7807
imp 2793 2086
all 7809
imp 2793 310
all 7811
imp 7812 89
imp 300 7813
imp 7814 89
imp 7815 89
imp 2689 7816
imp 7817 89
imp 2793 2115
all 7819
imp 7820 89
imp 2092 7821
imp 7822 89
imp 7823 89
imp 2689 7824
imp 7825 89
imp 7818 7826
imp 7810 7827
all 7828
all 7829
spec 2128 721 3188
spec 7830 288 7831
spec 7808 1 7832
spec 7778 127 7833
imp 2613 2063
all 7835
imp 7382 7836
imp 5772 7837
imp 7523 2065
imp 3115 7839
all 7840
spec 2148 899 3188
spec 7841 721 7842
spec 7838 1 7843
mp 2739 7844 3188
mp 6449 7845 3188
mp 7766 7834 7846
mp 7764 7847 3188
mp 7740 7755 7848
mp 6509 7731 7849
mp 6460 6491 7850
mp 4698 3188 7851
intro 7852
gen 7853
mp 6451 6452 7854
intro 7855
dne 7856
mp 6410 3188 7857
intro 7858
gen 7859
mp 1127 3846 7860
intro 7861
dne 7862
mp 6402 3188 7863
intro 7864
gen 7865
mp 6392 6394 7866
intro 7867
dne 7868
mp 2276 3188 7869
intro 7870
imp 296 2664
all 7872
imp 7873 89
imp 292 7874
imp 7875 89
imp 7876 89
imp 300 7877
imp 7878 89
imp 2027 310
all 7880
imp 7881 89
imp 300 7882
imp 7883 89
imp 7884 89
imp 292 7885
imp 7886 89
imp 7879 7887
imp 2276 1571
all 7889
spec 1448 5 3188
spec 7890 127 7891
spec 7888 1 7892
+ 288 6492
+ 142 2781
= 7894 7895
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 292 2664
all 7903
imp 7904 89
imp 292 7905
imp 7906 89
imp 7907 89
imp 296 7908
imp 7909 89
imp 7910 7879
imp 7902 7911
+ 721 3802
+ 127 2905
= 7913 7914
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 2027 4398
all 7922
imp 7923 89
imp 2027 7924
imp 7925 89
imp 7926 89
imp 292 7927
imp 7928 89
imp 7929 4406
imp 7921 7930
all 7931
+ 142 6510
+ 127 3493
= 7933 7934
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 296 5312
all 7942
imp 7943 89
imp 2366 7944
imp 7945 89
imp 7946 89
imp 300 7947
imp 7948 89
imp 7949 6486
imp 7941 7950
all 7951
all 7952
spec 1576 127 3188
spec 7953 17 7954
spec 7932 5 7955
spec 7912 1 7956
* 142 51
+ 127 7958
= 7959 1521
imp 7960 89
all 7961
imp 7962 89
spec 1493 51 3188
* 127 51
+ 17 7965
* 127 0
+ 5 7967
= 7966 7968
spec 7961 0 3188
+ 1 7958
* 142 0
+ 17 7972
= 7971 7973
= 1613 370
imp 7975 89
all 7976
imp 7977 89
+ 375 288
= 17 7979
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
imp 7978 7984
imp 7985 89
imp 7986 89
imp 460 7987
imp 7988 89
imp 7989 89
imp 400 7990
imp 7991 89
imp 7992 89
imp 383 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
spec 1157 17 3188
subst 5236 142 0 3188 3188
mp 8001 8002 8003
refl 17
law 8005
subst 1834 17 0 8004 8006
+ 0 7958
+ 1 7972
= 8008 8009
imp 3371 1925
imp 2535 8011
imp 3464 119
imp 2766 8013
all 8014
spec 1354 288 3188
spec 8015 5 8016
spec 8012 127 8017
+ 142 288
+ 1 721
= 8020 721
subst 5237 142 0 3188 5361
spec 3 288 3188
subst 8021 0 142 8022 8023
subst 5162 8019 288 8024 3188
mp 2402 8018 8025
mp 2188 8026 3188
subst 1854 5 127 8027 3202
= 8008 1
+ 127 7967
+ 142 7972
= 1 8031
= 8031 1
add0 127
law 8034
= 8031 143
mul0 127
law 8037
refl 8030
law 8039
subst 8036 7967 0 8038 8040
subst 8033 6302 127 8035 8041
subst 8032 8030 127 8042 8040
+ 0 127
spec 3 127 3188
= 8008 2
spec 53 127 3188
+ 0 7965
refl 8048
law 8049
subst 8046 7965 127 8047 8050
subst 8029 8044 127 8045 8051
subst 8029 127 8030 8043 8052
subst 8010 127 5 8028 8053
subst 7974 0 17 8007 8054
mp 7969 7970 8055
intro 8056
mp 7963 7964 8057
intro 8058
mp 1495 7957 8059
imp 2556 7910
imp 4099 4406
all 8062
spec 1448 127 3188
spec 8063 17 8064
spec 8061 1 8065
mp 318 8066 3188
mp 1563 8060 8067
mp 1571 7893 8068
mp 2276 3188 8069
intro 8070
mp 6389 7871 8071
intro 8072
dne 8073
intro 8074
intro 8075
intro 8076
intro 8077
gen 8078
gen 8079
gen 8080
gen 8081
gen 8082
gen 8083
mp 2286 6387 8084
intro 8085
= 874 1061
imp 8087 89
all 8088
imp 8089 89
+ 1066 127
= 17 8091
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
imp 8090 8096
imp 8097 89
imp 8098 89
imp 1054 8099
imp 8100 89
imp 8101 89
imp 400 8102
imp 8103 89
imp 8104 89
imp 383 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 2065
imp 1392 8114
all 8115
all 8116
imp 2148 8117
all 8118
imp 1185 2065
imp 5134 8120
all 8121
all 8122
ind 2148
= 1 5
spec 1187 1 3188
mp 1185 8126 3188
refl 1
law 8128
subst 8125 1 51 8127 8129
spec 2130 1 3188
mp 2073 8131 3188
intro 8132
intro 8133
gen 8134
subst 2103 51 1 8130 8135
intro 8136
intro 8137
gen 8138
gen 8139
mp 8123 8124 8140
= 874 1239
imp 8142 89
all 8143
imp 8144 89
+ 1244 127
= 17 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 8145 8151
imp 8152 89
imp 8153 89
imp 1236 8154
imp 8155 89
imp 8156 89
imp 400 8157
imp 8158 89
imp 8159 89
imp 383 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
all 8169
spec 1128 17 3188
imp 296 2086
all 8172
imp 2103 2139
spec 2133 5 3188
spec 8174 17 8175
imp 292 1186
imp 300 8177
all 8178
imp 275 8177
all 8180
imp 8179 8181
imp 1504 8182
+ 127 6492
+ 17 2781
= 8184 8185
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 2027 1186
imp 300 8193
all 8194
imp 275 8193
all 8196
imp 8195 8197
imp 8192 8198
all 8199
spec 2143 17 3188
spec 8200 1 8201
spec 8183 5 8202
+ 5 7965
+ 17 546
= 8204 8205
imp 8206 89
all 8207
imp 8208 89
spec 1535 51 3188
* 17 51
+ 1 8211
* 17 0
+ 5 8213
= 8212 8214
spec 8207 0 3188
= 8204 1
+ 5 127
= 8218 1
+ 17 7967
= 1 8220
= 8220 1
+ 5 0
add0 5
law 8224
= 8220 25
mul0 17
law 8227
refl 8214
law 8229
subst 8226 8213 0 8228 8230
subst 8222 8223 5 8225 8231
subst 8221 8214 5 8232 8230
= 771 1679
imp 8234 89
all 8235
imp 8236 89
+ 1684 142
= 17 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8237 8243
imp 8244 89
imp 8245 89
imp 1676 8246
imp 8247 89
imp 8248 89
imp 400 8249
imp 8250 89
imp 8251 89
imp 383 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
= 1613 1279
imp 8261 89
all 8262
imp 8263 89
+ 1284 288
= 17 8265
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 8264 8270
imp 8271 89
imp 8272 89
imp 1276 8273
imp 8274 89
imp 8275 89
imp 400 8276
imp 8277 89
imp 8278 89
imp 383 8279
imp 8280 89
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
= 2158 7134
imp 8288 89
all 8289
imp 8290 89
+ 7139 721
= 17 8292
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
imp 8291 8297
imp 8298 89
imp 8299 89
imp 7132 8300
imp 8301 89
imp 8302 89
imp 400 8303
imp 8304 89
imp 8305 89
imp 383 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
s 2633
= 402 8315
imp 8316 89
all 8317
imp 8318 89
imp 8319 456
all 8320
all 8321
all 8322
s 1189
* 8324 5
s 8325
= 874 8326
imp 8327 89
all 8328
imp 8329 89
* 1 8326
+ 8331 127
= 17 8332
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
imp 8330 8337
imp 8338 89
imp 8339 89
imp 8323 8340
imp 8341 89
imp 8342 89
imp 400 8343
imp 8344 89
imp 8345 89
imp 383 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
= 1 8218
imp 8354 8355
imp 8314 8356
imp 4276 8357
= 1613 2160
imp 8359 89
all 8360
imp 8361 89
+ 2165 288
= 17 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 8362 8368
imp 8369 89
imp 8370 89
imp 2157 8371
imp 8372 89
imp 8373 89
imp 400 8374
imp 8375 89
imp 8376 89
imp 383 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
= 402 2709
imp 8386 89
all 8387
imp 8388 89
imp 8389 456
all 8390
all 8391
all 8392
* 1046 5
s 8394
= 771 8395
imp 8396 89
all 8397
imp 8398 89
* 1 8395
+ 8400 142
= 17 8401
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
imp 8399 8406
imp 8407 89
imp 8408 89
imp 8393 8409
imp 8410 89
imp 8411 89
imp 400 8412
imp 8413 89
imp 8414 89
imp 383 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
= 402 6419
imp 8424 89
all 8425
imp 8426 89
imp 8427 456
all 8428
all 8429
all 8430
s 1046
* 8432 5
s 8433
= 874 8434
imp 8435 89
all 8436
imp 8437 89
* 1 8434
+ 8439 127
= 17 8440
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 8438 8445
imp 8446 89
imp 8447 89
imp 8431 8448
imp 8449 89
imp 8450 89
imp 400 8451
imp 8452 89
imp 8453 89
imp 383 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 8462 1708
imp 8423 8463
imp 8385 8464
all 8465
= 402 2839
imp 8467 89
all 8468
imp 8469 89
imp 8470 456
all 8471
all 8472
all 8473
* 1668 5
s 8475
= 771 8476
imp 8477 89
all 8478
imp 8479 89
* 1 8476
+ 8481 142
= 17 8482
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
imp 8480 8487
imp 8488 89
imp 8489 89
imp 8474 8490
imp 8491 89
imp 8492 89
imp 400 8493
imp 8494 89
imp 8495 89
imp 383 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
= 402 7352
imp 8505 89
all 8506
imp 8507 89
imp 8508 456
all 8509
all 8510
all 8511
s 1668
* 8513 5
s 8514
= 874 8515
imp 8516 89
all 8517
imp 8518 89
* 1 8515
+ 8520 127
= 17 8521
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
imp 8519 8526
imp 8527 89
imp 8528 89
imp 8512 8529
imp 8530 89
imp 8531 89
imp 400 8532
imp 8533 89
imp 8534 89
imp 383 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8543 1708
imp 8504 8544
imp 2535 8545
all 8546
all 8547
spec 1714 127 3188
spec 8548 1 8549
spec 8466 17 8550
spec 8358 5 8551
mp 8168 8552 3188
mp 8287 8553 3188
mp 8260 8554 3188
subst 1854 5 42 8555 3202
subst 8219 5 8214 8233 8556
= 8204 8
spec 53 17 3188
refl 8212
law 8560
subst 8558 8211 17 8559 8561
subst 8217 42 8214 8557 8562
mp 8215 8216 8563
intro 8564
mp 8209 8210 8565
intro 8566
mp 1537 8203 8567
imp 7162 2065
imp 4276 8569
= 874 8395
imp 8571 89
all 8572
imp 8573 89
+ 8400 127
= 17 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8574 8580
imp 8581 89
imp 8582 89
imp 8393 8583
imp 8584 89
imp 8585 89
imp 400 8586
imp 8587 89
imp 8588 89
imp 383 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8597 2065
imp 2402 8598
all 8599
spec 8600 1 3188
spec 8570 17 8601
mp 8168 8602 3188
mp 8287 8603 3188
mp 2139 8568 8604
mp 2137 8176 8605
mp 8173 3188 8606
intro 8607
gen 8608
mp 8170 8171 8609
intro 8610
dne 8611
intro 8612
intro 8613
gen 8614
gen 8615
intro 8616
gen 8617
mp 8119 8141 8618
mp 2149 8086 8619
intro 8620
imp 296 8177
spec 8622 1 3188
+ 142 69
+ 0 70
= 8624 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
spec 1483 1 3188
spec 1482 17 8633
+ 127 69
= 8635 8625
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
+ 127 70
= 8624 8643
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
all 8648
imp 8649 89
+ 288 163
= 8651 1950
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
+ 142 163
= 8659 8205
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
= 8651 8205
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8666 8673
imp 8658 8674
+ 721 1518
= 8676 1530
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
= 8676 1521
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 1528 8690
imp 8683 8691
all 8692
spec 1516 1 3188
spec 1515 17 8694
spec 8693 5 8695
spec 8675 0 8696
+ 142 70
= 8635 8698
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8666 1957
spec 1540 1 3188
spec 1539 5 8707
spec 8706 17 8708
+ 142 1487
= 1496 8710
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
+ 142 6492
= 8718 8185
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8725 8666
imp 3252 8726
+ 127 3802
+ 17 2905
= 8728 8729
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 8736 1528
imp 2592 8737
all 8738
spec 1550 1 3188
spec 1549 127 8740
spec 8739 5 8741
spec 8727 17 8742
mp 296 8743 3188
= 7894 8185
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
+ 17 6492
+ 288 2781
= 8752 8753
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 8751 8760
+ 17 3802
= 8762 7914
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
all 8767
imp 8768 89
imp 8736 8769
all 8770
spec 1540 127 3188
spec 8771 17 8772
spec 8761 5 8773
mp 1495 8774 3188
mp 8717 8744 8775
mp 8705 8709 8776
mp 8650 8697 8777
spec 1553 1 3188
spec 1552 5 8779
mp 275 8780 3188
mp 8642 8778 8781
mp 8632 8634 8782
mp 300 8623 8783
mp 296 8784 3188
intro 8785
intro 8786
gen 8787
intro 8788
intro 8789
gen 8790
gen 8791
gen 8792
mp 2144 8621 8793
intro 8794
spec 8172 1 3188
mp 300 8796 3188
mp 275 8797 3188
intro 8798
intro 8799
gen 8800
intro 8801
gen 8802
gen 8803
mp 2134 8795 8804
intro 8805
spec 278 1 3188
spec 277 51 8807
mp 2073 8808 3188
spec 97 1 3188
mp 97 8809 8810
intro 8811
gen 8812
mp 2131 8806 8813
intro 8814
mp 296 3188 3188
intro 8816
intro 8817
mp 317 3188 8818
intro 8819
dne 8820
mp 296 3188 8821
= 70 1518
imp 8823 89
all 8824
imp 8825 89
imp 283 8826
spec 557 1 3188
spec 556 17 8828
spec 8827 5 8829
mp 315 3188 3188
intro 8831
intro 8832
mp 317 3188 8833
intro 8834
dne 8835
mp 300 3188 3188
intro 8837
intro 8838
mp 314 8836 8839
intro 8840
dne 8841
mp 300 8830 8842
mp 2092 3188 8843
mp 3258 3188 3188
intro 8845
intro 8846
mp 3260 3188 8847
intro 8848
dne 8849
mp 3255 3188 3188
intro 8851
intro 8852
mp 3257 8850 8853
intro 8854
dne 8855
spec 3254 1 8856
mp 292 8857 3188
imp 2114 296
imp 296 2114
imp 8860 89
imp 8859 8861
* 288 142
= 59 8863
imp 8864 89
all 8865
imp 8866 89
imp 8867 292
imp 292 8867
imp 8869 89
imp 8868 8870
imp 8871 89
imp 8181 8872
* 721 17
= 59 8874
imp 8875 89
all 8876
imp 8877 89
imp 8878 2027
imp 2027 8878
imp 8880 89
imp 8879 8881
imp 8882 89
imp 2088 8883
all 8884
spec 2100 127 3188
spec 8885 17 8886
spec 8873 1 8887
imp 2027 2135
all 8889
imp 2366 2063
all 8891
imp 8892 2065
imp 3268 8893
spec 2107 1 3188
spec 2106 142 8895
spec 8894 17 8896
mp 292 8897 3188
mp 8890 8898 3188
mp 2139 8888 8899
mp 8859 3188 3188
intro 8901
intro 8902
mp 8862 8900 8903
intro 8904
dne 8905
mp 2114 8906 3188
mp 296 8858 8907
intro 8908
intro 8909
gen 8910
mp 2117 8844 8911
intro 8912
mp 2120 8822 8913
intro 8914
intro 8915
intro 8916
gen 8917
gen 8918
gen 8919
gen 8920
mp 2129 8815 8921
intro 8922
imp 3375 261
imp 3252 8924
spec 1999 1 3188
spec 1998 127 8926
spec 8925 17 8927
mp 296 8928 3188
mp 1545 8929 3188
mp 300 8796 8930
mp 275 8931 3188
intro 8932
intro 8933
gen 8934
intro 8935
intro 8936
gen 8937
gen 8938
gen 8939
mp 2108 8923 8940
intro 8941
= 59 163
imp 8943 89
all 8944
imp 8945 89
imp 300 2073
imp 275 8947
all 8948
imp 8949 89
imp 2069 8950
imp 8951 89
imp 8952 89
imp 97 8953
imp 8954 89
= 55 127
imp 8956 89
all 8957
imp 8958 89
imp 296 2073
imp 300 8960
all 8961
imp 8962 89
imp 8959 8963
imp 8964 89
imp 8965 89
imp 2069 8966
imp 8967 89
= 59 161
imp 8969 89
all 8970
imp 8971 89
= 59 7958
imp 8973 89
all 8974
imp 8975 89
imp 2114 8976
imp 8972 8977
imp 8968 8978
= 55 142
imp 8980 89
all 8981
imp 8982 89
imp 292 2073
imp 296 8984
all 8985
imp 8986 89
imp 8983 8987
imp 8988 89
imp 8989 89
imp 8959 8990
imp 8991 89
= 59 8211
imp 8993 89
all 8994
imp 8995 89
imp 2046 8996
imp 2051 8997
imp 8992 8998
all 8999
imp 2027 296
imp 292 9001
all 9002
imp 9003 89
imp 2019 9004
imp 9005 89
imp 9006 89
imp 2023 9007
imp 9008 89
imp 2041 2051
imp 2046 9010
imp 9009 9011
all 9012
all 9013
spec 2058 1 3188
spec 2057 5 9015
spec 9014 51 9016
spec 9000 17 9017
spec 8979 1 9018
spec 2084 1 3188
spec 2083 5 9020
mp 2088 9021 3188
mp 8955 9019 9022
* 1 17
= 9024 70
spec 8944 17 3188
= 1 163
* 1 127
= 546 9028
spec 66 17 3188
spec 9029 1 9030
refl 70
law 9032
subst 9027 70 9024 9031 9033
mp 9025 9026 9034
intro 9035
mp 8946 9023 9036
mp 2092 9037 3188
subst 261 8211 17 8559 9038
intro 9039
mp 2093 3188 9040
mp 300 8830 3188
intro 9042
mp 2094 9041 9043
intro 9044
intro 9045
gen 9046
gen 9047
gen 9048
mp 2101 8942 9049
intro 9050
spec 97 5 3188
mp 2069 3188 9052
mp 97 3188 8810
spec 2061 1 3188
spec 2060 51 9055
mp 1186 9056 8798
intro 9057
intro 9058
gen 9059
mp 2076 9054 9060
intro 9061
mp 2079 9053 9062
intro 9063
intro 9064
gen 9065
gen 9066
mp 2085 9051 9067
intro 9068
spec 92 5 3188
subst 1462 5 1 3188 9070
intro 9071
gen 9072
gen 9073
mp 2062 9069 9074
intro 9075
imp 1853 89
* 127 721
= 59 9078
imp 9079 89
all 9080
imp 9081 89
* 127 288
= 59 9083
imp 9084 89
all 9085
imp 9086 89
* 142 728
= 59 9088
imp 9089 89
all 9090
imp 9091 89
* 142 721
= 59 9093
imp 9094 89
all 9095
imp 9096 89
imp 9097 275
imp 9092 9098
all 9099
imp 9100 89
imp 9087 9101
imp 9102 89
imp 9103 89
imp 9082 9104
imp 9105 89
imp 9106 89
all 9107
* 288 899
= 59 9109
imp 9110 89
all 9111
imp 9112 89
imp 9113 1429
all 9114
imp 9115 89
imp 275 9116
imp 9117 89
imp 9118 89
imp 9092 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
* 5 127
* 5 142
spec 1994 9126 3188
spec 9124 9125 9127
* 127 142
= 70 9129
imp 9130 89
all 9131
imp 9132 89
= 546 9083
imp 9134 89
all 9135
imp 9136 89
= 546 9078
imp 9138 89
all 9139
imp 9140 89
mp 9103 3188 3188
intro 9142
intro 9143
mp 9105 3188 9144
intro 9145
dne 9146
mp 9100 3188 3188
intro 9148
intro 9149
mp 9102 9147 9150
intro 9151
dne 9152
spec 9099 17 9153
= 2037 2037
spec 9139 288 3188
refl 2037
law 9157
mp 9155 9156 9158
intro 9159
mp 9141 9154 9160
= 2042 2042
spec 9135 142 3188
refl 2042
law 9164
mp 9162 9163 9165
intro 9166
mp 9137 9161 9167
* 142 288
= 546 9169
imp 9170 89
all 9171
imp 9172 89
= 70 9169
imp 9174 89
all 9175
imp 9176 89
imp 1462 5099
imp 1545 9178
= 1487 17
imp 9180 89
all 9181
imp 9182 89
imp 261 3375
imp 9183 9184
all 9185
spec 1999 17 3188
spec 9186 5 9187
spec 9179 9129 9188
= 546 9093
imp 9190 89
all 9191
imp 9192 89
= 546 9088
imp 9194 89
all 9195
imp 9196 89
* 288 728
= 59 9198
imp 9199 89
all 9200
imp 9201 89
imp 9202 300
imp 9113 9203
= 70 9093
imp 9205 89
all 9206
imp 9207 89
all 9204
imp 9209 89
imp 9208 9210
= 70 9088
imp 9212 89
all 9213
imp 9214 89
imp 9211 89
imp 9216 89
imp 9215 9217
mp 9216 3188 3188
intro 9219
intro 9220
mp 9218 3188 9221
intro 9222
dne 9223
mp 9209 3188 3188
intro 9225
intro 9226
mp 9211 9224 9227
intro 9228
dne 9229
spec 9204 17 9230
mp 9197 9231 3188
mp 9193 9232 3188
mp 550 9189 9233
* 288 721
= 59 9235
imp 9236 89
all 9237
imp 9238 89
* 288 17
* 9240 1
= 9241 1485
imp 9242 89
all 9243
imp 9244 89
imp 261 9245
* 8874 1
= 9247 6492
imp 9248 89
all 9249
imp 9250 89
imp 261 9251
all 9252
spec 2008 127 3188
spec 9253 1 9254
spec 9246 142 9255
mp 2467 3188 3188
intro 9257
intro 9258
mp 2469 3188 9259
intro 9260
dne 9261
mp 2464 3188 3188
intro 9263
intro 9264
mp 2466 9262 9265
intro 9266
dne 9267
spec 2463 1 9268
* 1518 1
= 9270 9088
imp 9271 89
all 9272
imp 9273 89
imp 1962 89
imp 9245 261
imp 6389 9276
imp 9251 261
imp 3797 9278
all 9279
spec 2014 127 3188
spec 9280 1 9281
spec 9277 721 9282
mp 9275 9283 3188
= 1 1518
refl 546
law 9286
subst 9285 546 5 3188 9287
mp 9215 3188 3188
intro 9289
intro 9290
mp 9218 3188 9291
intro 9292
dne 9293
subst 9113 5 546 9288 9294
mp 9274 9284 9295
mp 2366 9269 9296
= 9270 9093
imp 9298 89
all 9299
imp 9300 89
spec 9277 288 9282
mp 9275 9302 3188
mp 9208 3188 3188
intro 9304
intro 9305
mp 9211 9224 9306
intro 9307
dne 9308
subst 9202 5 546 9288 9309
mp 9301 9303 9310
mp 2027 9297 9311
mp 292 9256 9312
subst 9239 546 5 3188 9313
mp 9177 9234 9314
mp 9173 3188 9315
intro 9316
gen 9317
mp 1461 9168 9318
intro 9319
dne 9320
mp 9133 3188 9321
intro 9322
gen 9323
mp 9108 9128 9324
intro 9325
dne 9326
mp 2051 3188 9327
intro 9328
* 5 17
= 1 2047
= 9028 0
subst 1854 5 0 3188 3202
spec 49 17 3188
subst 9332 0 5 9333 9334
refl 9330
law 9336
subst 9331 9330 0 9335 9337
spec 102 1 3188
subst 261 0 9330 9338 9339
mp 2051 3188 9340
intro 9341
mp 9077 9329 9342
intro 9343
dne 9344
intro 9345
intro 9346
intro 9347
gen 9348
gen 9349
gen 9350
gen 9351
gen 9352
mp 2059 9076 9353
intro 9354
spec 548 1 3188
= 142 208
imp 9357 89
all 9358
spec 213 127 3188
mp 9275 9360 3188
= 163 17
* 163 208
= 9363 235
* 161 208
* 127 208
= 9365 9366
= 161 127
imp 9367 9368
* 7164 208
= 9370 236
= 7164 5
imp 9371 9372
all 9373
spec 244 163 3188
spec 9374 17 9375
spec 9369 1 9376
* 161 1
= 9378 546
* 161 288
= 9380 1
* 1909 5
* 8863 17
= 9383 1
= 1487 6617
spec 66 142 3188
spec 9385 17 9386
subst 9384 161 2042 9387 3188
* 5 9129
= 1 9383
* 9129 5
* 9169 17
= 9392 1
* 127 9126
* 142 2037
= 9395 1
* 9125 142
* 2042 1
* 17 1520
= 9398 9399
* 163 1
* 127 59
= 9401 9402
all 9403
spec 86 5 3188
spec 9404 127 9405
spec 9400 142 9406
* 163 142
= 9380 6617
* 1 142
= 1520 9410
spec 66 127 3188
spec 9411 5 9412
refl 9408
law 9414
subst 9409 163 9125 9413 9415
= 1 9380
* 142 70
= 9378 9418
* 1485 1
* 288 59
= 9420 9421
all 9422
spec 86 127 3188
spec 9423 5 9424
spec 9419 142 9425
subst 9417 9408 9394 9426 9415
subst 9396 9408 9397 9416 9427
subst 9396 9397 9389 9407 9428
* 127 1518
* 142 9240
= 9431 1520
spec 9385 5 9386
refl 9430
law 9434
subst 9432 1518 9126 9433 9435
* 9169 1
* 142 1487
= 9437 9438
spec 9423 142 9424
spec 9439 5 9440
subst 9393 9430 9394 9436 9441
subst 9393 9394 9389 9429 9442
= 9383 9024
spec 9385 127 9386
refl 9382
law 9446
subst 9444 1909 9129 9445 9447
subst 9384 9391 9389 9443 9448
subst 9390 9382 9389 9449 9447
subst 9381 9397 9389 9407 9416
subst 9381 9389 9382 9450 9451
subst 9381 9382 2042 9388 9452
subst 9379 142 208 3188 9453
mp 9364 9377 9454
mp 9362 3188 9455
intro 9456
gen 9457
mp 9359 9361 9458
intro 9459
dne 9460
mp 258 9356 9461
intro 9462
mp 550 3188 9463
intro 9464
gen 9465
mp 2004 3188 9466
intro 9467
dne 9468
intro 9469
intro 9470
gen 9471
gen 9472
gen 9473
mp 2015 9355 9474
intro 9475
* 1909 1
= 9477 161
imp 9478 89
all 9479
imp 9480 89
spec 9479 1 3188
= 9382 1
* 127 70
* 142 163
= 9485 1520
refl 9484
law 9487
subst 9486 70 5 3188 9488
* 1 2047
= 1 9485
= 9485 1
* 127 9024
* 142 9125
= 9494 1
* 1 589
* 5 1909
= 9497 59
spec 9411 17 9412
refl 9496
law 9500
subst 9498 589 2047 9499 9501
* 9028 17
* 9126 1
* 5 1520
= 9504 9505
spec 86 1 3188
spec 85 127 9507
spec 9506 17 9508
* 546 17
* 1518 127
= 9511 9028
spec 9411 1 9412
refl 9510
law 9514
subst 9512 546 9028 9513 9515
= 1 9511
* 142 59
= 9270 9518
spec 9423 1 9424
spec 9519 17 9520
subst 9517 9510 9493 9521 9515
subst 9495 9510 9503 9516 9522
subst 9495 9503 9496 9509 9523
subst 9495 9496 9490 9502 9524
subst 9486 70 9024 9031 9488
subst 9492 9493 9490 9525 9526
subst 9491 9484 9490 9527 9488
* 2047 1
= 9391 1
* 17 9028
= 9394 1
* 9024 127
* 9125 1
* 5 546
= 9534 9535
spec 85 17 9507
spec 9536 127 9537
* 70 127
= 9408 9410
refl 9539
law 9541
subst 9540 70 9024 9031 9542
= 1 9408
all 9519
spec 86 17 3188
spec 9545 1 9546
spec 9403 127 9547
subst 9544 9539 9531 9548 9542
subst 9532 9539 9533 9543 9549
subst 9532 9533 9490 9538 9550
* 17 546
= 9430 546
refl 9552
law 9554
subst 9553 546 9028 9513 9555
* 9129 1
* 127 1520
= 9557 9558
spec 9545 127 9546
spec 9559 1 9560
subst 9530 9552 9531 9556 9561
subst 9530 9531 9490 9551 9562
= 9382 64
refl 2001
law 9565
subst 9564 589 2047 9499 9566
subst 9483 9529 9490 9563 9567
subst 9483 9490 9484 9528 9568
subst 9483 9484 163 9489 9569
mp 2002 9482 9570
intro 9571
mp 9481 3188 9572
intro 9573
gen 9574
mp 260 3188 9575
intro 9576
dne 9577
intro 9578
gen 9579
gen 9580
gen 9581
mp 2009 9476 9582
intro 9583
= 9518 17
spec 3235 59 3188
* 288 69
= 9587 1
* 9240 5
= 9589 1
= 9589 64
refl 9270
law 9592
subst 9591 1518 127 3188 9593
subst 9590 546 17 3188 9594
= 1 9589
* 288 70
= 9241 9597
* 6492 1
* 721 59
= 9599 9600
all 9601
spec 86 142 3188
spec 9602 5 9603
spec 9598 1 9604
subst 9596 9270 9518 9605 9593
subst 9588 9270 17 9595 9606
mp 9585 9586 9607
intro 9608
mp 3237 3188 9609
intro 9610
gen 9611
mp 549 3188 9612
intro 9613
dne 9614
mp 3220 3188 9615
intro 9616
gen 9617
mp 549 3188 9618
intro 9619
dne 9620
intro 9621
intro 9622
gen 9623
gen 9624
gen 9625
mp 2000 9584 9626
intro 9627
= 25 17
imp 9629 89
all 9630
imp 9631 89
= 128 127
imp 9633 89
all 9634
imp 9635 89
imp 2276 89
all 9637
imp 9638 89
imp 9636 9639
= 25 142
imp 9641 89
all 9642
imp 9643 89
imp 9644 1989
all 9645
spec 1992 5 3188
spec 9646 5 9647
spec 9640 1 9648
spec 107 5 3188
mp 9632 9649 9650
gen 9651
gen 9652
mp 1995 9628 9653
intro 9654
= 25 332
imp 9656 89
all 9657
imp 9658 89
imp 9659 1989
all 9660
all 9661
imp 1992 9662
all 9663
= 25 0
imp 9665 89
all 9666
imp 9667 89
imp 9668 1989
all 9669
all 9670
ind 1992
imp 300 1823
all 9673
imp 9674 89
imp 92 9675
imp 9676 89
imp 9677 89
imp 275 9678
imp 9679 89
spec 1987 1 3188
= 70 17
imp 9682 89
all 9683
imp 9684 89
imp 300 300
imp 275 9686
all 9687
imp 9688 89
imp 9685 9689
imp 9690 89
imp 9691 89
imp 261 9692
imp 9693 89
spec 1453 5 3188
mp 9668 9695 3188
subst 1854 5 0 9696 3202
subst 9694 0 5 9697 5365
mp 9680 9681 9698
intro 9699
intro 9700
gen 9701
gen 9702
mp 9671 9672 9703
imp 1833 8125
= 1836 17
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
imp 354 9710
imp 9711 89
imp 706 9712
imp 9713 89
imp 9705 9714
imp 9715 89
imp 9716 89
all 9717
spec 1871 1 3188
spec 1870 5 9719
imp 318 89
all 9721
imp 9722 89
imp 1571 89
all 9724
= 25 288
imp 9726 89
all 9727
imp 9728 89
imp 9729 1989
= 25 721
imp 9731 89
all 9732
imp 9733 89
imp 9734 1989
all 9735
spec 9736 1 3188
spec 9730 17 9737
= 7 770
imp 9739 89
all 9740
imp 9741 89
spec 560 1 3188
spec 559 127 9743
= 128 770
imp 9745 89
all 9746
imp 9747 89
imp 844 201
imp 1968 9749
= 874 17
imp 9751 89
all 9752
imp 9753 89
imp 123 4771
imp 9754 9755
all 9756
spec 140 208 3188
spec 9757 17 9758
spec 9750 332 9759
mp 9713 3188 3188
intro 9761
intro 9762
mp 9715 3188 9763
intro 9764
dne 9765
= 0 17
imp 9767 89
= 2 127
imp 9769 89
all 9770
imp 9771 89
spec 3835 17 3836
spec 112 17 3188
mp 9772 9773 9774
subst 206 0 17 3188 3840
mp 1833 3188 9776
intro 9777
mp 9768 9775 9778
mp 706 9766 9779
mp 354 3188 3188
intro 9781
intro 9782
mp 9711 9780 9783
intro 9784
dne 9785
mp 354 9760 9786
mp 9748 9787 3188
mp 9742 9744 9788
mp 604 9738 9789
imp 2556 89
all 9791
imp 9792 89
spec 9791 1 3188
= 17 127
imp 6388 9795
= 246 288
imp 9797 89
all 9798
imp 9799 89
+ 1487 127
= 9801 142
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
imp 1908 9806
imp 9807 89
imp 9800 9808
imp 9809 89
imp 9796 9810
imp 9811 89
imp 7879 2556
imp 9812 9813
= 5 142
imp 3796 9815
+ 2781 17
= 9817 288
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
imp 892 9822
imp 9823 89
imp 3816 9824
imp 9825 89
imp 9816 9826
imp 9827 89
imp 4406 2672
imp 9828 9829
all 9830
= 721 0
imp 9832 1963
= 246 728
imp 9834 89
all 9835
imp 9836 89
= 184 728
imp 9838 89
all 9839
imp 9840 89
+ 2905 17
= 9842 127
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
imp 9841 9847
imp 9848 89
imp 9837 9849
imp 9850 89
imp 9833 9851
imp 9852 89
imp 6486 5741
imp 9853 9854
all 9855
all 9856
spec 1985 127 3188
spec 9857 17 9858
spec 9831 5 9859
spec 9814 1 9860
mp 1980 9861 3188
mp 1571 9862 3188
mp 318 9794 9863
intro 9864
mp 9793 3188 9865
intro 9866
gen 9867
mp 9725 9790 9868
intro 9869
dne 9870
mp 9723 3188 9871
intro 9872
gen 9873
mp 9718 9720 9874
intro 9875
dne 9876
mp 1989 3188 9877
intro 9878
subst 9694 0 5 9333 5365
mp 9680 9681 9880
intro 9881
mp 1989 3188 9882
intro 9883
mp 9077 9879 9884
intro 9885
dne 9886
intro 9887
gen 9888
gen 9889
intro 9890
gen 9891
mp 9664 9704 9892
mp 1993 9655 9893
intro 9894
imp 7910 2556
imp 2027 1429
all 9897
imp 9898 89
imp 275 9899
imp 9900 89
imp 9901 89
imp 292 9902
imp 9903 89
imp 300 2664
all 9905
imp 9906 89
imp 292 9907
imp 9908 89
imp 9909 89
imp 275 9910
imp 9911 89
imp 9904 9912
all 9913
spec 1448 17 3188
spec 9914 127 9915
spec 9896 1 9916
= 8718 8753
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 7879 7910
imp 9924 9925
+ 288 3802
= 9927 7914
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
imp 292 4398
all 9935
imp 9936 89
imp 2027 9937
imp 9938 89
imp 9939 89
imp 296 9940
imp 9941 89
imp 9942 4406
imp 9934 9943
all 9944
spec 7953 5 7954
spec 9945 17 9946
spec 9926 1 9947
imp 6388 1834
+ 1487 5
= 9950 142
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
imp 1918 9955
imp 9956 89
imp 9800 9957
imp 9958 89
imp 9949 9959
imp 9960 89
imp 9961 8760
= 1 142
imp 1853 9963
= 1856 288
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
imp 615 9969
imp 9970 89
imp 537 9971
imp 9972 89
imp 9964 9973
imp 9974 89
+ 721 546
= 1473 9976
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 9975 9983
all 9984
spec 1960 17 3188
spec 9985 127 9986
spec 9962 5 9987
mp 1980 9988 3188
mp 8717 9948 9989
mp 1571 9990 3188
mp 1563 9917 9991
intro 9992
intro 9993
gen 9994
gen 9995
gen 9996
gen 9997
mp 1986 9895 9998
intro 9999
imp 1833 206
+ 163 1
= 10002 142
imp 10003 89
imp 1877 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
imp 706 10009
imp 10010 89
imp 10001 10011
imp 10012 89
imp 10013 89
all 10014
= 355 288
imp 10016 89
imp 354 10017
imp 10018 89
imp 10019 89
all 10020
imp 10021 89
imp 537 10022
imp 10023 89
imp 1895 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
spec 1903 17 3188
spec 10029 5 10030
+ 288 1520
= 1519 10032
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
spec 10037 1 3188
+ 5 70
+ 127 8213
= 10041 10042
spec 1952 0 3188
= 1473 1
+ 163 17
= 10046 1
+ 142 7967
= 1 10048
= 10048 1
= 10048 143
refl 10042
law 10052
subst 10051 8213 0 8228 10053
subst 10050 6302 127 8035 10054
subst 10049 10042 127 10055 10053
= 5 127
imp 1833 10057
+ 546 17
= 10059 142
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
imp 949 10064
imp 10065 89
imp 706 10066
imp 10067 89
imp 10058 10068
imp 10069 89
imp 1962 1853
= 162 288
imp 10072 89
imp 1918 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 600 10078
imp 10079 89
imp 10071 10080
imp 10081 89
imp 1962 9963
+ 1520 5
= 10084 288
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
imp 1877 10089
imp 10090 89
imp 600 10091
imp 10092 89
imp 10083 10093
imp 10094 89
imp 10095 10003
imp 10082 10096
imp 6388 1853
= 7 721
imp 10099 89
all 10100
imp 10101 89
+ 9240 1
= 10103 721
imp 10104 89
imp 10102 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
imp 9800 10110
imp 10111 89
imp 10098 10112
imp 10113 89
imp 6388 5237
= 9950 721
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
imp 1918 10120
imp 10121 89
imp 9800 10122
imp 10123 89
imp 10115 10124
imp 10125 89
imp 10126 1920
imp 10114 10127
all 10128
= 1878 728
imp 10130 89
imp 1877 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 706 10136
imp 10137 89
imp 1873 10138
imp 10139 89
= 1 721
imp 1833 10141
= 1836 728
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
imp 354 10147
imp 10148 89
imp 706 10149
imp 10150 89
imp 10142 10151
imp 10152 89
= 355 721
imp 10153 10154
imp 10140 10155
all 10156
all 10157
spec 1948 127 3188
spec 10158 17 10159
spec 10129 1 10160
spec 10097 5 10161
mp 10013 10162 3188
mp 10070 10163 3188
subst 10047 127 10042 10056 10164
+ 9024 5
= 1 10046
= 10046 42
refl 1856
law 10169
subst 10168 70 9024 9031 10170
subst 10167 1856 10166 10171 10170
+ 5 9024
= 25 42
spec 15 5 3188
spec 10174 9024 10175
= 1473 25
refl 10041
law 10178
subst 10177 70 9024 9031 10179
subst 10045 10173 10166 10176 10180
subst 10045 10166 1856 10172 10181
subst 10045 1856 10042 10165 10182
mp 10043 10044 10183
intro 10184
mp 1954 10040 10185
intro 10186
mp 10039 3188 10187
intro 10188
gen 10189
mp 10015 10031 10190
intro 10191
dne 10192
intro 10193
gen 10194
gen 10195
gen 10196
mp 1961 10000 10197
intro 10198
imp 1962 1833
+ 1909 1
= 10201 288
imp 10202 89
imp 1918 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 600 10208
imp 10209 89
imp 10200 10210
imp 10211 89
imp 10095 1882
imp 10212 10213
imp 600 10214
imp 10126 1923
imp 10114 10216
imp 9800 10217
all 10218
imp 10154 89
imp 354 10220
imp 10221 89
imp 10153 10222
imp 10140 10223
imp 706 10224
all 10225
all 10226
spec 1942 127 3188
spec 10227 17 10228
spec 10219 5 10229
spec 10215 1 10230
mp 706 10231 9779
mp 1889 10232 3188
mp 1847 10233 3188
mp 356 3188 3188
intro 10235
intro 10236
mp 358 10234 10237
intro 10238
dne 10239
mp 356 3188 10240
intro 10241
= 671 1
mp 1835 3188 3188
intro 10244
intro 10245
mp 1846 3188 10246
intro 10247
dne 10248
mp 1833 10249 3188
spec 3 1 3188
= 671 13
= 589 1
* 0 5
spec 49 5 3188
= 589 9024
refl 69
law 10257
subst 10256 17 0 3188 10258
subst 10253 10254 0 10255 10259
refl 355
law 10261
subst 10252 69 0 10260 10262
subst 10243 2 1 10251 10263
subst 10243 1 127 10250 10264
mp 356 3188 10265
intro 10266
mp 2010 10242 10267
intro 10268
dne 10269
intro 10270
intro 10271
gen 10272
gen 10273
gen 10274
gen 10275
mp 1949 10199 10276
intro 10277
mp 1886 3188 3188
intro 10279
intro 10280
mp 1888 3188 10281
intro 10282
dne 10283
mp 706 10284 3188
= 671 142
imp 10286 89
imp 1968 10287
imp 10288 89
= 1969 288
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
imp 1968 10294
imp 10295 89
imp 1908 10291
imp 10297 89
+ 8863 1
= 10299 721
imp 10300 89
imp 10102 10301
imp 10302 89
imp 1963 89
imp 2536 10304
+ 1909 5
= 10306 288
imp 10307 89
imp 720 10308
imp 10309 89
= 874 721
imp 10311 89
all 10312
imp 10313 89
+ 8863 17
= 10315 721
imp 10316 89
imp 10314 10317
imp 10318 89
+ 1485 1
= 10320 721
imp 10321 89
imp 10102 10322
imp 10323 89
= 142 5
imp 10325 1926
imp 10326 89
imp 10324 10327
imp 10319 10328
= 771 728
imp 10330 89
all 10331
imp 10332 89
* 721 288
+ 10334 127
= 10335 728
imp 10336 89
imp 10333 10337
imp 10338 89
= 7 728
imp 10340 89
all 10341
imp 10342 89
+ 6492 1
= 10344 728
imp 10345 89
imp 10343 10346
imp 10347 89
= 288 5
imp 2536 89
imp 10349 10350
imp 10351 89
imp 10348 10352
imp 10339 10353
all 10354
= 874 899
imp 10356 89
all 10357
imp 10358 89
* 728 721
+ 10360 17
= 10361 899
imp 10362 89
imp 10359 10363
imp 10364 89
= 3803 899
imp 10366 89
imp 3801 10367
imp 10368 89
= 721 5
imp 10370 1926
imp 10371 89
imp 10369 10372
imp 10365 10373
all 10374
all 10375
= 874 932
imp 10377 89
all 10378
imp 10379 89
+ 6520 17
= 10381 932
imp 10382 89
imp 10380 10383
imp 10384 89
= 7 932
imp 10386 89
all 10387
imp 10388 89
+ 6510 1
= 10390 932
imp 10391 89
imp 10389 10392
imp 10393 89
imp 10394 1928
imp 10385 10395
all 10396
all 10397
all 10398
= 1910 2189
imp 10400 89
imp 1908 10401
imp 10402 89
= 1919 2189
imp 10404 89
imp 1918 10405
imp 10406 89
imp 10407 1928
imp 10403 10408
all 10409
all 10410
all 10411
all 10412
spec 1935 288 3188
spec 10413 142 10414
spec 10399 127 10415
spec 10376 5 10416
spec 10355 1 10417
spec 10329 17 10418
mp 10310 10419 3188
mp 10298 10420 3188
mp 1963 3188 3188
intro 10422
intro 10423
mp 10305 10421 10424
intro 10425
dne 10426
subst 10303 5 17 10427 3188
intro 10428
mp 1908 3188 3188
mp 10290 10430 3188
intro 10431
mp 10298 10429 10432
mp 1914 3188 10433
intro 10434
gen 10435
mp 10292 3188 10436
intro 10437
dne 10438
intro 10439
mp 10293 3188 3188
intro 10441
intro 10442
mp 10295 3188 10443
intro 10444
dne 10445
mp 10293 10440 10446
intro 10447
mp 1968 3188 3188
intro 10449
intro 10450
mp 10295 3188 10451
intro 10452
dne 10453
mp 1968 10448 10454
intro 10455
imp 1962 9815
imp 600 10296
imp 10458 89
imp 10457 10459
mp 10458 3188 3188
intro 10461
intro 10462
mp 10460 3188 10463
intro 10464
dne 10465
mp 600 10466 3188
mp 10296 10456 10467
intro 10468
mp 1879 3188 3188
intro 10470
intro 10471
mp 1881 3188 10472
intro 10473
dne 10474
mp 1879 10469 10475
intro 10476
mp 1877 3188 3188
intro 10478
intro 10479
mp 1881 3188 10480
intro 10481
dne 10482
mp 1877 10477 10483
intro 10484
mp 1882 10485 3188
mp 10289 3188 10486
intro 10487
gen 10488
mp 1884 10285 10489
intro 10490
dne 10491
intro 10492
intro 10493
intro 10494
gen 10495
gen 10496
gen 10497
gen 10498
mp 1943 10278 10499
intro 10500
spec 325 142 3188
= 246 332
imp 10503 89
all 10504
imp 10505 89
= 246 770
imp 10507 89
all 10508
imp 10509 89
imp 4781 250
imp 10510 10511
imp 123 250
imp 537 10513
all 10514
spec 140 51 3188
spec 10515 183 10516
spec 10512 142 10517
imp 112 330
spec 190 0 3188
spec 10519 17 10520
mp 9772 10521 9774
mp 10506 10518 10522
intro 10430
intro 10524
mp 1913 3188 10525
intro 10526
dne 10527
mp 1908 10523 10528
mp 9800 10502 10529
= 142 17
imp 1924 89
imp 10531 10532
imp 10533 89
= 771 6
imp 10535 89
all 10536
imp 10537 89
* 208 142
+ 10539 127
= 10540 721
imp 10541 89
imp 10538 10542
imp 10543 89
* 208 17
+ 10545 5
= 10546 721
imp 10547 89
imp 188 10548
imp 10549 89
= 128 288
imp 10551 89
all 10552
imp 10553 89
= 5531 127
imp 10555 89
all 10556
imp 10557 89
+ 721 1
= 10559 5
imp 10560 89
all 10561
imp 10562 89
= 8 721
imp 10564 89
all 10565
imp 10566 89
imp 10567 5292
imp 10563 10568
spec 229 142 3188
spec 10569 17 10570
= 874 183
imp 10572 89
all 10573
imp 10574 89
* 6 127
+ 10576 17
= 10577 728
+ 58 142
= 10579 728
imp 10580 604
imp 10578 10581
imp 10575 10582
= 771 332
imp 10584 89
all 10585
imp 10586 89
* 183 5
+ 10588 127
= 10589 899
* 183 1
+ 10591 288
= 10592 899
imp 10593 219
imp 10590 10594
imp 10587 10595
all 10596
= 1613 770
imp 10598 89
all 10599
imp 10600 89
+ 5025 142
= 10602 932
= 796 932
imp 10604 219
imp 10603 10605
imp 10601 10606
all 10607
all 10608
= 778 2189
= 781 2189
imp 10611 219
imp 10610 10612
imp 776 10613
all 10614
all 10615
all 10616
= 778 1716
= 781 1716
imp 10619 219
imp 10618 10620
imp 776 10621
all 10622
all 10623
all 10624
all 10625
spec 790 721 3188
spec 10626 1 10627
spec 10617 5 10628
spec 10609 127 10629
spec 10597 17 10630
spec 10583 142 10631
mp 188 10632 3188
mp 10547 10633 3188
mp 10541 10634 3188
mp 10558 10571 10635
= 1613 183
imp 10637 89
all 10638
imp 10639 89
* 6 288
+ 10641 142
= 10642 728
+ 58 17
= 10644 728
imp 10645 10567
imp 10643 10646
imp 10640 10647
= 2158 332
imp 10649 89
all 10650
imp 10651 89
+ 10588 288
= 10653 899
+ 10591 127
= 10655 899
imp 10656 219
imp 10654 10657
imp 10652 10658
all 10659
= 2557 770
imp 10661 89
all 10662
imp 10663 89
+ 5025 721
= 10665 932
imp 10666 10605
imp 10664 10667
all 10668
all 10669
spec 10617 127 10628
spec 10670 5 10671
spec 10660 142 10672
spec 10648 17 10673
mp 10538 10674 3188
mp 10541 10675 3188
mp 10547 10676 3188
mp 10554 10636 10677
mp 10531 3188 10678
+ 10539 5
= 10540 10680
+ 1 142
= 10682 42
imp 10683 10531
+ 1 288
= 10685 13
imp 10686 10349
all 10687
spec 46 127 3188
spec 10688 5 10689
spec 10684 10539 10690
= 10642 1
= 728 1
= 10577 10644
subst 5237 142 17 10678 5361
refl 10546
law 10696
subst 10694 17 142 10695 10697
= 1 10577
subst 10699 10546 721 3188 10697
subst 10693 10546 10680 10698 10700
subst 10692 721 10680 10701 3188
mp 10681 10691 10702
mp 1924 10679 10703
intro 10704
intro 10705
mp 10547 3188 3188
intro 10707
intro 10708
mp 10549 3188 10709
intro 10710
dne 10711
mp 10547 10706 10712
intro 10713
mp 188 3188 3188
intro 10715
intro 10716
mp 10549 3188 10717
intro 10718
dne 10719
mp 188 10714 10720
intro 10721
+ 9028 17
= 10723 728
imp 10724 89
imp 4771 10725
imp 10726 89
subst 10727 288 208 3188 3188
mp 10550 10722 10728
intro 10729
mp 10541 3188 3188
intro 10731
intro 10732
mp 10543 3188 10733
intro 10734
dne 10735
mp 10541 10730 10736
intro 10737
mp 10538 3188 3188
intro 10739
intro 10740
mp 10543 3188 10741
intro 10742
dne 10743
mp 10538 10738 10744
intro 10745
= 1613 5
imp 10747 89
all 10748
imp 10749 89
+ 6617 142
= 10751 728
imp 10752 89
imp 10750 10753
imp 10754 89
subst 10755 288 208 3188 3188
mp 10544 10746 10756
mp 10534 3188 10757
intro 10758
gen 10759
mp 6392 10530 10760
intro 10761
dne 10762
intro 10763
intro 10764
gen 10765
gen 10766
gen 10767
gen 10768
gen 10769
gen 10770
mp 1936 10501 10771
intro 10772
= 355 142
imp 10774 89
imp 354 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
imp 250 10783
spec 367 5 3188
spec 10784 1 10785
spec 3835 1 3836
spec 112 1 3188
mp 112 10787 10788
subst 206 0 1 3188 3840
mp 206 3188 10790
intro 10791
mp 3833 10789 10792
mp 250 10786 10793
imp 10015 89
imp 1962 206
imp 1923 89
all 10797
imp 10798 89
imp 600 10799
imp 10800 89
imp 10796 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
spec 10804 5 3188
imp 1882 10212
imp 1923 10114
all 10809
imp 10222 10140
all 10811
all 10812
spec 1893 127 3188
spec 10813 17 10814
spec 10810 5 10815
spec 10808 1 10816
mp 359 10817 3188
mp 1889 10807 10818
intro 10819
mp 10806 3188 10820
intro 10821
gen 10822
mp 361 3188 10823
intro 10824
dne 10825
mp 10795 3188 10826
intro 10827
gen 10828
mp 364 10794 10829
intro 10830
dne 10831
mp 1902 3188 10832
intro 10833
= 0 0
imp 206 10835
* 5 0
+ 10837 1
= 10838 17
imp 10839 89
imp 615 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
imp 250 10845
imp 10846 89
imp 10836 10847
imp 10848 89
spec 1900 0 3188
intro 3840
mp 10836 3188 10851
imp 250 3833
spec 204 0 3188
spec 10853 1 10854
mp 250 10855 3188
subst 8125 1 0 3188 8129
mp 3832 10856 10857
intro 10858
dne 10859
intro 10860
mp 10846 10852 10861
intro 10862
mp 10849 10850 10863
intro 10864
mp 1902 3188 10865
intro 10866
mp 207 10834 10867
intro 10868
dne 10869
gen 10870
gen 10871
mp 1904 10773 10872
intro 10873
spec 10853 17 10854
= 246 183
imp 10876 89
all 10877
imp 10878 89
imp 201 250
imp 10879 10880
spec 10515 208 10516
spec 10881 17 10882
spec 10519 1 10520
mp 112 10884 10788
mp 330 10883 10885
mp 358 3188 9783
intro 10887
dne 10888
mp 354 10886 10889
mp 706 10875 10890
subst 1834 17 0 3188 8006
mp 9767 10891 10892
intro 10893
dne 10894
intro 10895
mp 1873 3188 10896
spec 1883 1 3188
mp 359 10898 3188
intro 10899
intro 10900
mp 1886 10897 10901
intro 10902
intro 10903
gen 10904
gen 10905
gen 10906
gen 10907
mp 1894 10874 10908
intro 10909
imp 1847 89
all 10911
imp 10912 89
imp 10095 89
all 10914
imp 10915 89
spec 10914 1 3188
imp 1882 10095
imp 1923 10126
all 10919
imp 10222 10153
all 10921
all 10922
spec 1851 127 3188
spec 10923 17 10924
spec 10920 5 10925
spec 10918 1 10926
mp 359 10927 3188
mp 1847 10917 10928
intro 10929
mp 10916 3188 10930
intro 10931
gen 10932
mp 361 3188 10933
intro 10934
dne 10935
mp 10913 3188 10936
intro 10937
gen 10938
mp 364 10794 10939
intro 10940
dne 10941
mp 1870 3188 10942
intro 10943
= 5 5
imp 206 10945
+ 59 17
= 10947 17
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
imp 201 10952
imp 10953 89
imp 250 10954
imp 10955 89
imp 10946 10956
imp 10957 89
spec 1868 5 3188
intro 3202
mp 10946 3188 10960
mp 10955 10961 10861
intro 10962
mp 10958 10959 10963
intro 10964
mp 1870 3188 10965
intro 10966
mp 207 10944 10967
intro 10968
dne 10969
gen 10970
gen 10971
mp 1872 10910 10972
intro 10973
mp 1835 3188 10896
mp 354 3188 10889
spec 1838 5 3188
mp 358 3188 10237
intro 10978
dne 10979
mp 356 10977 10980
intro 10981
mp 1840 10976 10982
intro 10983
intro 10984
mp 1844 10975 10985
intro 10986
intro 10987
gen 10988
gen 10989
gen 10990
gen 10991
mp 1852 10974 10992
intro 10993
mp 102 3188 9339
spec 92 1 3188
mp 92 3188 10996
intro 3188
intro 10998
gen 10999
mp 1825 10997 11000
intro 11001
mp 1828 10995 11002
intro 11003
gen 11004
mp 1832 10994 11005
intro 11006
+ 1716 1045
s 11008
= 402 11009
imp 11010 89
all 11011
imp 11012 89
imp 11013 456
all 11014
all 11015
all 11016
+ 899 772
s 11018
s 11019
* 11020 5
s 11021
= 1731 11022
imp 11023 89
all 11024
imp 11025 89
* 1 11022
+ 11027 1729
= 17 11028
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
imp 11026 11033
imp 11034 89
imp 11035 89
imp 11017 11036
imp 11037 89
imp 11038 89
imp 400 11039
imp 11040 89
imp 11041 89
imp 383 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
s 11009
= 402 11051
imp 11052 89
all 11053
imp 11054 89
imp 11055 456
all 11056
all 11057
all 11058
s 11020
* 11060 5
s 11061
= 1778 11062
imp 11063 89
all 11064
imp 11065 89
* 1 11062
+ 11067 1776
= 17 11068
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
imp 11066 11073
imp 11074 89
imp 11075 89
imp 11059 11076
imp 11077 89
imp 11078 89
imp 400 11079
imp 11080 89
imp 11081 89
imp 383 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
imp 11050 11091
imp 11092 89
imp 8113 11093
imp 1392 11094
all 11095
all 11096
imp 1816 11097
all 11098
+ 2189 0
s 11100
= 402 11101
imp 11102 89
all 11103
imp 11104 89
imp 11105 456
all 11106
all 11107
all 11108
* 721 142
+ 11110 7164
s 11111
+ 11112 1
s 4967
s 11114
* 11115 5
s 11116
= 11113 11117
imp 11118 89
all 11119
imp 11120 89
* 1 11117
+ 11122 11111
= 17 11123
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
imp 11121 11128
imp 11129 89
imp 11130 89
imp 11109 11131
imp 11132 89
imp 11133 89
imp 400 11134
imp 11135 89
imp 11136 89
imp 383 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
s 11101
= 402 11146
imp 11147 89
all 11148
imp 11149 89
imp 11150 456
all 11151
all 11152
all 11153
+ 1728 7205
s 11155
+ 11156 1
s 11115
* 11158 5
s 11159
= 11157 11160
imp 11161 89
all 11162
imp 11163 89
* 1 11160
+ 11165 11155
= 17 11166
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
imp 11164 11171
imp 11172 89
imp 11173 89
imp 11154 11174
imp 11175 89
imp 11176 89
imp 400 11177
imp 11178 89
imp 11179 89
imp 383 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
imp 11145 11189
imp 11190 89
imp 1185 11191
imp 5134 11192
all 11193
all 11194
ind 1816
+ 1716 0
s 11197
= 402 11198
imp 11199 89
all 11200
imp 11201 89
imp 11202 456
all 11203
all 11204
all 11205
+ 899 0
s 11207
s 11208
* 11209 5
s 11210
= 874 11211
imp 11212 89
all 11213
imp 11214 89
* 1 11211
+ 11216 127
= 17 11217
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
imp 11215 11222
imp 11223 89
imp 11224 89
imp 11206 11225
imp 11226 89
imp 11227 89
imp 400 11228
imp 11229 89
imp 11230 89
imp 383 11231
imp 11232 89
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
all 11237
imp 11238 89
+ 163 70
+ 161 163
= 1 11241
+ 1520 163
= 11243 127
mp 5134 5135 3188
subst 1854 5 0 11245 3202
+ 7972 546
= 11247 127
+ 7972 7965
= 11249 1
+ 0 17
spec 3 17 3188
+ 0 8211
= 8048 2
refl 11253
law 11255
subst 11254 8211 17 8559 11256
+ 1 7965
= 11249 11258
+ 7967 8211
refl 11260
law 11261
subst 11259 7967 0 8038 11262
subst 11250 11253 11251 11257 11263
subst 11250 11251 17 11252 11264
subst 11248 51 1 8130 11265
subst 11244 0 5 11246 11266
refl 11240
law 11268
subst 11242 11240 17 11267 11269
s 5528
= 772 1
+ 51 142
+ 288 0
s 11274
= 1 11275
= 11275 1
+ 142 51
= 5531 10685
spec 15 142 3188
spec 11279 51 11280
+ 288 51
= 1 11282
= 11282 1
= 11275 208
refl 11271
law 11286
subst 11285 5528 142 5530 11287
addS 142 0
law 11289
subst 11284 11271 770 11288 11290
refl 11278
law 11292
subst 11283 11278 770 11291 11293
subst 11277 770 11278 11294 11288
subst 11277 11278 11273 11281 11295
subst 11276 11271 11273 11296 11287
subst 11272 11278 11273 11281 11294
subst 11272 11273 11271 11297 11298
subst 5236 770 11271 11299 3188
subst 11239 17 11240 11270 11300
mp 11145 3188 11301
s 11198
= 402 11303
imp 11304 89
all 11305
imp 11306 89
imp 11307 456
all 11308
all 11309
all 11310
s 11209
* 11312 5
s 11313
= 874 11314
imp 11315 89
all 11316
imp 11317 89
* 1 11314
+ 11319 127
= 17 11320
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
imp 11318 11325
imp 11326 89
imp 11327 89
imp 11311 11328
imp 11329 89
imp 11330 89
imp 400 11331
imp 11332 89
imp 11333 89
imp 383 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
all 11340
imp 11341 89
+ 127 17
+ 546 68
* 127 18
+ 1518 11345
= 1 11346
* 127 13
+ 1518 11348
= 11349 1578
* 127 2
+ 1520 11351
= 11352 1578
+ 0 51
* 127 11354
+ 7958 11355
= 11356 1
+ 17 127
= 1 1578
= 143 10682
spec 15 127 3188
spec 11360 17 11361
refl 11343
law 11363
subst 11359 11343 11358 11362 11364
* 17 11354
+ 127 11366
+ 142 11355
= 11368 143
= 11355 1
= 11355 546
spec 3 51 3188
refl 11366
law 11373
subst 11371 11354 51 11372 11374
subst 11370 8211 17 8559 11375
refl 11367
law 11377
subst 11369 11366 17 11376 11378
+ 1 11355
= 11356 11380
+ 7965 11366
refl 11382
law 11383
subst 11381 7965 127 8047 11384
subst 11357 11367 11343 11379 11385
subst 11357 11343 11358 11362 11386
subst 11357 11358 11343 11365 11387
subst 11353 51 1 8130 11388
subst 11350 0 5 11246 11389
refl 11344
law 11391
subst 11347 11344 11343 11390 11392
+ 728 721
s 11394
+ 11395 1
= 11396 5026
imp 11397 89
all 11398
imp 11399 89
+ 5031 11394
= 17 11401
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
imp 11400 11406
imp 11407 89
imp 11408 89
imp 5024 11409
imp 11410 89
imp 11411 89
imp 400 11412
imp 11413 89
imp 11414 89
imp 383 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
s 11271
= 1058 1
+ 51 11273
s 11275
= 1 11427
= 11427 1
+ 11273 51
+ 51 288
+ 11431 51
= 11432 1
+ 51 11278
+ 51 11282
= 11435 246
refl 11434
law 11437
subst 11436 11278 11273 11281 11438
+ 11431 1
+ 51 5531
= 11440 11441
spec 6954 142 6955
spec 11442 51 11443
subst 11433 11434 11426 11439 11444
s 11273
= 1 11432
+ 11273 0
s 11448
+ 11431 0
s 11450
= 11451 208
add0 11273
law 11453
refl 11449
law 11455
subst 11452 11448 11273 11454 11456
addS 11273 0
law 11458
subst 11433 11449 11446 11457 11459
refl 11430
law 11461
subst 11447 11430 11446 11460 11462
= 11427 208
refl 11424
law 11465
subst 11464 11271 11273 11296 11466
subst 11429 11446 11430 11463 11467
subst 11429 11430 11426 11445 11468
subst 11428 11424 11426 11469 11466
= 1058 208
refl 976
law 11472
subst 11471 770 11273 11298 11473
subst 11425 11446 11430 11463 11474
subst 11425 11430 11426 11445 11475
subst 11425 11426 11424 11470 11476
= 1613 7134
imp 11478 89
all 11479
imp 11480 89
+ 7139 288
= 17 11482
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
imp 11481 11487
imp 11488 89
imp 11489 89
imp 7132 11490
imp 11491 89
imp 11492 89
imp 400 11493
imp 11494 89
imp 11495 89
imp 383 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
+ 728 127
s 11505
+ 11506 1
= 11507 8434
imp 11508 89
all 11509
imp 11510 89
+ 8439 11505
= 17 11512
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
imp 11511 11517
imp 11518 89
imp 11519 89
imp 8431 11520
imp 11521 89
imp 11522 89
imp 400 11523
imp 11524 89
imp 11525 89
imp 383 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 8597 11534
imp 2829 11535
= 874 8476
imp 11537 89
all 11538
imp 11539 89
+ 8481 127
= 17 11541
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
imp 11540 11546
imp 11547 89
imp 11548 89
imp 8474 11549
imp 11550 89
imp 11551 89
imp 400 11552
imp 11553 89
imp 11554 89
imp 383 11555
imp 11556 89
imp 11557 89
all 11558
imp 11559 89
imp 11560 89
all 11561
imp 11562 89
= 1580 8515
imp 11564 89
all 11565
imp 11566 89
+ 8520 1578
= 17 11568
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
imp 11567 11573
imp 11574 89
imp 11575 89
imp 8512 11576
imp 11577 89
imp 11578 89
imp 400 11579
imp 11580 89
imp 11581 89
imp 383 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 11563 11590
imp 4725 11591
all 11592
spec 1611 142 3188
spec 11593 127 11594
spec 11536 17 11595
mp 2497 11596 3188
mp 11504 11597 3188
subst 11423 976 11424 11477 11598
subst 11342 11343 11344 11393 11599
mp 11188 11302 11600
intro 11601
intro 11602
intro 11603
gen 11604
gen 11605
mp 11195 11196 11606
+ 2287 1268
s 11608
= 402 11609
imp 11610 89
all 11611
imp 11612 89
imp 11613 456
all 11614
all 11615
all 11616
* 899 288
+ 11618 1727
s 11619
+ 11620 1
+ 932 1237
s 11622
s 11623
* 11624 5
s 11625
= 11621 11626
imp 11627 89
all 11628
imp 11629 89
* 1 11626
+ 11631 11619
= 17 11632
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
imp 11630 11637
imp 11638 89
imp 11639 89
imp 11617 11640
imp 11641 89
imp 11642 89
imp 400 11643
imp 11644 89
imp 11645 89
imp 383 11646
imp 11647 89
imp 11648 89
all 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
s 11609
= 402 11655
imp 11656 89
all 11657
imp 11658 89
imp 11659 456
all 11660
all 11661
all 11662
* 899 142
+ 288 142
* 728 11665
+ 11664 11666
s 11667
+ 11668 1
s 11624
* 11670 5
s 11671
= 11669 11672
imp 11673 89
all 11674
imp 11675 89
* 1 11672
+ 11677 11667
= 17 11678
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
imp 11676 11683
imp 11684 89
imp 11685 89
imp 11663 11686
imp 11687 89
imp 11688 89
imp 400 11689
imp 11690 89
imp 11691 89
imp 383 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
imp 11654 11701
imp 11702 89
+ 2287 932
s 11704
= 402 11705
imp 11706 89
all 11707
imp 11708 89
imp 11709 456
all 11710
all 11711
all 11712
* 728 288
+ 6520 11714
s 11715
+ 11716 1
+ 932 721
s 11718
s 11719
* 11720 5
s 11721
= 11717 11722
imp 11723 89
all 11724
imp 11725 89
* 1 11722
+ 11727 11715
= 17 11728
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
imp 11726 11733
imp 11734 89
imp 11735 89
imp 11713 11736
imp 11737 89
imp 11738 89
imp 400 11739
imp 11740 89
imp 11741 89
imp 383 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
s 11705
= 402 11751
imp 11752 89
all 11753
imp 11754 89
imp 11755 456
all 11756
all 11757
all 11758
+ 127 288
* 728 11760
+ 11618 11761
s 11762
+ 11763 1
s 11720
* 11765 5
s 11766
= 11764 11767
imp 11768 89
all 11769
imp 11770 89
* 1 11767
+ 11772 11762
= 17 11773
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
imp 11771 11778
imp 11779 89
imp 11780 89
imp 11759 11781
imp 11782 89
imp 11783 89
imp 400 11784
imp 11785 89
imp 11786 89
imp 383 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
imp 11750 11796
imp 11797 89
+ 2623 2633
s 11799
= 402 11800
imp 11801 89
all 11802
imp 11803 89
imp 11804 456
all 11805
all 11806
all 11807
+ 2189 967
s 11809
s 11810
* 11811 5
s 11812
= 874 11813
imp 11814 89
all 11815
imp 11816 89
* 1 11813
+ 11818 127
= 17 11819
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
imp 11817 11824
imp 11825 89
imp 11826 89
imp 11808 11827
imp 11828 89
imp 11829 89
imp 400 11830
imp 11831 89
imp 11832 89
imp 383 11833
imp 11834 89
imp 11835 89
all 11836
imp 11837 89
imp 11838 89
all 11839
imp 11840 89
* 142 42
+ 9240 11842
+ 9240 1518
+ 1728 9240
= 1 11845
+ 1728 1487
* 288 8218
+ 1728 11848
= 11847 11849
refl 11843
law 11851
subst 11850 42 5 8556 11852
refl 11844
law 11854
subst 11846 11844 11843 11853 11855
* 932 721
+ 142 721
* 899 11858
+ 11857 11859
s 11860
+ 11861 1
= 11862 5026
imp 11863 89
all 11864
imp 11865 89
+ 5031 11860
= 17 11867
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 11866 11872
imp 11873 89
imp 11874 89
imp 5024 11875
imp 11876 89
imp 11877 89
imp 400 11878
imp 11879 89
imp 11880 89
imp 383 11881
imp 11882 89
imp 11883 89
all 11884
imp 11885 89
imp 11886 89
all 11887
imp 11888 89
+ 721 127
s 11890
s 11891
+ 721 332
s 11893
+ 728 142
s 11895
s 11896
= 11897 1
+ 127 721
+ 51 11899
+ 51 11900
+ 728 770
s 11902
= 1 11903
= 11903 1
+ 11900 51
+ 142 728
+ 51 11907
+ 11908 51
= 11909 1
+ 11899 51
+ 51 11911
+ 11907 51
+ 51 11913
= 11914 246
= 11913 1
+ 51 721
+ 127 11917
+ 142 246
+ 51 143
= 11919 11920
+ 288 8
+ 5 5531
= 11922 11923
all 11924
spec 34 127 3188
spec 11925 51 11926
spec 11921 721 11927
+ 721 51
+ 127 11929
+ 728 51
+ 142 11931
= 11932 143
spec 6235 51 6236
refl 11930
law 11935
subst 11933 11929 11917 11934 11936
+ 11907 1
+ 142 6221
= 11938 11939
+ 688 1
= 11941 11922
all 11942
spec 23 127 3188
spec 11943 721 11944
spec 11940 51 11945
subst 11916 11930 11918 11937 11946
subst 11916 11918 11900 11928 11947
refl 11912
law 11949
subst 11915 11911 11900 11948 11950
+ 11908 1
+ 51 11938
= 11952 11953
spec 6954 11899 6955
spec 11954 51 11955
subst 11910 11912 11901 11951 11956
s 11900
= 1 11909
+ 11900 0
s 11960
+ 11908 0
s 11962
= 11963 208
add0 11900
law 11965
refl 11961
law 11967
subst 11964 11960 11900 11966 11968
addS 11900 0
law 11970
subst 11910 11961 11958 11969 11971
refl 11906
law 11973
subst 11959 11906 11958 11972 11974
= 11903 208
= 11902 1
+ 721 6259
+ 728 11273
= 11979 1
+ 51 11890
+ 51 11895
= 11982 246
spec 6235 127 6236
refl 11981
law 11985
subst 11983 11890 11899 11984 11986
+ 728 246
+ 51 6221
= 11988 11989
spec 6251 51 6252
spec 11990 127 11991
subst 11980 11981 11900 11987 11992
= 11902 6221
= 770 1
spec 11360 51 11361
= 1 11278
= 11278 1
= 11271 208
refl 6303
law 12000
subst 11999 6302 127 8035 12001
addS 127 0
law 12003
subst 11998 6303 332 12002 12004
refl 6297
law 12006
subst 11997 6297 332 12005 12007
subst 11995 6297 6259 11996 12008
refl 11893
law 12010
subst 11994 332 6259 12009 12011
subst 11977 11978 11900 11993 12012
refl 11894
law 12014
subst 11976 11893 11900 12013 12015
subst 11905 11958 11906 11975 12016
subst 11905 11906 11901 11957 12017
subst 11904 11894 11901 12018 12015
= 11897 208
= 11896 1
s 11899
= 1 11913
+ 11899 0
s 12024
+ 11907 0
s 12026
= 12027 208
add0 11899
law 12029
refl 12025
law 12031
subst 12028 12024 11899 12030 12032
addS 11899 0
law 12034
subst 11916 12025 12022 12033 12035
refl 11911
law 12037
subst 12023 11911 12022 12036 12038
= 11896 208
refl 11891
law 12041
subst 12040 11890 11899 11984 12042
subst 12021 12022 11911 12039 12043
subst 12021 11911 11900 11948 12044
refl 11892
law 12046
subst 12020 11891 11900 12045 12047
subst 11898 11958 11906 11975 12048
subst 11898 11906 11901 11957 12049
subst 11898 11901 11894 12019 12050
mp 11795 3188 3188
intro 12052
intro 12053
mp 11797 3188 12054
intro 12055
dne 12056
subst 11889 11892 11894 12051 12057
subst 11841 11843 11844 11856 12058
mp 11654 3188 12059
s 11800
= 402 12061
imp 12062 89
all 12063
imp 12064 89
imp 12065 456
all 12066
all 12067
all 12068
s 11811
* 12070 5
s 12071
= 874 12072
imp 12073 89
all 12074
imp 12075 89
* 1 12072
+ 12077 127
= 17 12078
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
imp 12076 12083
imp 12084 89
imp 12085 89
imp 12069 12086
imp 12087 89
imp 12088 89
imp 400 12089
imp 12090 89
imp 12091 89
imp 383 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
+ 1487 161
+ 12101 11843
* 142 18
+ 1485 12103
* 288 11343
+ 8874 12105
= 1 12106
* 288 128
+ 2781 12108
+ 6492 7164
+ 12110 11849
= 12109 12111
* 721 8218
+ 127 8218
* 288 12114
+ 12113 12115
= 12116 1
+ 2042 2037
+ 2042 12118
+ 6617 12119
+ 9410 12120
= 1 12111
= 12111 1
+ 6617 2042
+ 9410 12118
+ 12124 12125
+ 5589 9083
* 5 288
+ 9083 9078
+ 12128 12129
+ 12127 12130
= 12131 1
+ 9410 12119
+ 6617 12133
+ 12128 1
+ 5589 12135
+ 12128 7710
= 12136 12137
+ 6195 8
+ 5 7687
= 12139 12140
all 12141
spec 34 6617 3188
spec 12142 9410 12143
spec 12138 12119 12144
+ 2042 12125
+ 6617 12146
+ 9083 12130
+ 5589 12148
= 12149 7710
+ 9083 12135
+ 9083 1
+ 12128 12152
= 12151 12153
+ 9093 8
+ 9093 1
+ 5 12156
= 12155 12157
all 12158
spec 34 2042 3188
spec 12159 9410 12160
spec 12154 12118 12161
refl 12147
law 12163
subst 12150 12146 12133 12162 12164
+ 12127 1
+ 5589 12152
= 12166 12167
+ 6195 5
+ 12169 1
= 12170 12139
all 12171
spec 23 6617 3188
spec 12172 2042 12173
spec 12168 12125 12174
subst 12132 12147 12134 12165 12175
subst 12132 12134 12121 12145 12176
+ 12124 11843
+ 12127 11849
= 12179 12166
= 11849 1
+ 9410 2042
+ 2037 12182
+ 12128 9083
+ 9078 12184
= 12185 1
+ 2037 2042
+ 9410 12187
+ 9078 9083
+ 12128 12189
= 12190 12135
+ 9078 1
+ 1 9078
= 12192 12193
spec 15 2037 3188
spec 12194 2042 12195
refl 12188
law 12197
subst 12191 12187 12118 12196 12198
+ 9078 12135
+ 12128 12192
= 12200 12201
+ 9088 8
+ 9088 1
+ 5 12204
= 12203 12205
all 12206
spec 34 2037 3188
spec 12207 9410 12208
spec 12202 2042 12209
subst 12186 12188 12125 12199 12210
+ 2037 11842
+ 9078 11848
= 12213 12192
= 11848 1
+ 1520 161
+ 1485 7164
= 12217 1
+ 9410 161
+ 12128 7164
= 12220 12135
refl 12219
law 12222
subst 12221 161 2042 9387 12223
+ 1 7164
= 12217 12225
spec 9385 1 9386
refl 12216
law 12228
subst 12226 1520 9410 12227 12229
subst 12218 12219 12182 12224 12230
* 288 8
+ 1485 1487
= 12232 12233
* 721 8
+ 6492 2781
= 12235 12236
all 12237
spec 74 142 3188
spec 12238 1 12239
spec 12234 17 12240
subst 12215 12216 12182 12231 12241
refl 12212
law 12243
subst 12214 11842 12182 12242 12244
+ 1 11848
= 11849 12246
spec 7718 17 7719
subst 12247 9240 2037 12248 11852
subst 12181 12212 12183 12245 12249
subst 12181 12183 12125 12211 12250
refl 12178
law 12252
subst 12180 11843 12125 12251 12253
+ 1 11849
= 12111 12255
= 12110 1
+ 6617 161
+ 5589 7164
= 12259 7710
refl 12258
law 12261
subst 12260 161 2042 9387 12262
= 12110 12225
refl 12101
law 12265
subst 12264 1487 6617 7720 12266
subst 12257 12258 12124 12263 12267
refl 12102
law 12269
subst 12256 12101 12124 12268 12270
subst 12123 12178 12126 12254 12271
subst 12123 12126 12121 12177 12272
subst 12122 12102 12121 12273 12270
+ 6617 2037
+ 2042 2042
+ 9410 12276
+ 12275 12277
+ 5589 9078
+ 9083 9083
+ 12128 12280
+ 12279 12281
= 12282 1
+ 2037 12277
+ 6617 12284
+ 9078 12281
+ 5589 12286
= 12287 7710
= 12286 1
+ 2037 12276
+ 9410 12290
+ 9078 12280
+ 12128 12292
= 12293 12135
= 12292 1
+ 2042 12187
+ 9083 12189
= 12297 12152
refl 12296
law 12299
subst 12298 12187 12118 12196 12300
+ 9078 12152
+ 9083 12192
= 12302 12303
spec 12207 2042 12208
spec 12304 2042 12305
subst 12295 12296 12119 12301 12306
refl 12291
law 12308
subst 12294 12290 12119 12307 12309
spec 12202 12276 12209
subst 12289 12291 12133 12310 12311
refl 12285
law 12313
subst 12288 12284 12133 12312 12314
+ 12279 1
+ 5589 12192
= 12316 12317
spec 12172 2037 12173
spec 12318 12277 12319
subst 12283 12285 12134 12315 12320
subst 12283 12134 12121 12145 12321
+ 17 42
* 142 12323
+ 12275 12324
+ 12279 12115
= 12326 12316
= 12115 1
+ 17 17
+ 1 12329
* 142 12330
+ 127 127
+ 5 12332
* 288 12333
= 12334 1
* 142 12329
+ 1520 12336
* 288 12332
+ 1485 12338
= 12339 1
+ 9410 12336
+ 12128 12338
= 12342 12135
= 12338 1
+ 161 161
+ 7164 7164
= 12346 1
+ 2042 161
+ 9083 7164
= 12349 12152
refl 12348
law 12351
subst 12350 161 2042 9387 12352
= 12346 12225
refl 12345
law 12355
subst 12354 161 2042 9387 12356
subst 12347 12348 12276 12353 12357
+ 7164 1487
= 12108 12359
spec 12238 17 12239
spec 12360 17 12361
subst 12344 12345 12276 12358 12362
refl 12341
law 12364
subst 12343 12336 12276 12363 12365
+ 1 12338
= 12339 12367
refl 12337
law 12369
subst 12368 1520 9410 12227 12370
subst 12340 12341 12277 12366 12371
spec 12234 12329 12240
subst 12335 12337 12277 12372 12373
= 12115 1487
+ 127 8
+ 5 128
= 12376 12377
spec 6895 1 6896
spec 12378 17 12379
refl 12324
law 12381
subst 12375 12323 12330 12380 12382
subst 12328 12331 12277 12374 12383
refl 12325
law 12385
subst 12327 12324 12277 12384 12386
+ 1 12115
= 12116 12388
* 288 42
= 12113 1
+ 1487 9240
+ 6492 1728
= 12393 1
+ 6617 9240
+ 5589 1728
= 12396 7710
refl 12395
law 12398
subst 12397 9240 2037 12248 12399
+ 1 1728
= 12393 12401
refl 12392
law 12403
subst 12402 1487 6617 7720 12404
subst 12394 12395 12275 12400 12405
* 728 8
+ 3802 2905
= 12407 12408
all 12409
spec 74 288 3188
spec 12410 1 12411
spec 12237 17 12412
subst 12391 12392 12275 12406 12413
+ 12390 12324
refl 12415
law 12416
subst 12389 12390 12275 12414 12417
subst 12117 12325 12278 12387 12418
subst 12117 12278 12121 12322 12419
subst 12117 12121 12102 12274 12420
subst 12112 42 5 8556 12421
refl 12104
law 12423
subst 12107 12104 12102 12422 12424
* 899 721
+ 6545 12426
+ 12427 11860
s 12428
+ 12429 1
= 12430 5026
imp 12431 89
all 12432
imp 12433 89
+ 5031 12428
= 17 12435
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
imp 12434 12440
imp 12441 89
imp 12442 89
imp 5024 12443
imp 12444 89
imp 12445 89
imp 400 12446
imp 12447 89
imp 12448 89
imp 383 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
s 11892
s 11894
s 11897
= 12460 1
+ 51 11901
s 11903
= 1 12463
= 12463 1
+ 11901 51
+ 51 11908
+ 12467 51
= 12468 1
+ 51 11906
+ 51 11909
= 12471 246
refl 12470
law 12473
subst 12472 11906 11901 11957 12474
+ 12467 1
+ 51 11952
= 12476 12477
spec 6954 11900 6955
spec 12478 51 12479
subst 12469 12470 12462 12475 12480
s 11901
= 1 12468
+ 11901 0
s 12484
+ 12467 0
s 12486
= 12487 208
add0 11901
law 12489
refl 12485
law 12491
subst 12488 12484 11901 12490 12492
addS 11901 0
law 12494
subst 12469 12485 12482 12493 12495
refl 12466
law 12497
subst 12483 12466 12482 12496 12498
= 12463 208
refl 12459
law 12501
subst 12500 11894 11901 12018 12502
subst 12465 12482 12466 12499 12503
subst 12465 12466 12462 12481 12504
subst 12464 12459 12462 12505 12502
= 12460 208
refl 12458
law 12508
subst 12507 11892 11901 12050 12509
subst 12461 12482 12466 12499 12510
subst 12461 12466 12462 12481 12511
subst 12461 12462 12459 12506 12512
+ 2623 2189
s 12514
= 402 12515
imp 12516 89
all 12517
imp 12518 89
imp 12519 456
all 12520
all 12521
all 12522
s 12427
+ 12524 1
+ 2189 728
s 12526
s 12527
* 12528 5
s 12529
= 12525 12530
imp 12531 89
all 12532
imp 12533 89
* 1 12530
+ 12535 12427
= 17 12536
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
imp 12534 12541
imp 12542 89
imp 12543 89
imp 12523 12544
imp 12545 89
imp 12546 89
imp 400 12547
imp 12548 89
imp 12549 89
imp 383 12550
imp 12551 89
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
all 12556
imp 12557 89
s 12515
= 402 12559
imp 12560 89
all 12561
imp 12562 89
imp 12563 456
all 12564
all 12565
all 12566
s 12528
* 12568 5
s 12569
= 874 12570
imp 12571 89
all 12572
imp 12573 89
* 1 12570
+ 12575 127
= 17 12576
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
imp 12574 12581
imp 12582 89
imp 12583 89
imp 12567 12584
imp 12585 89
imp 12586 89
imp 400 12587
imp 12588 89
imp 12589 89
imp 383 12590
imp 12591 89
imp 12592 89
all 12593
imp 12594 89
imp 12595 89
all 12596
imp 12597 89
s 12559
= 402 12599
imp 12600 89
all 12601
imp 12602 89
imp 12603 456
all 12604
all 12605
all 12606
+ 12427 127
s 12608
+ 12609 1
s 12568
* 12611 5
s 12612
= 12610 12613
imp 12614 89
all 12615
imp 12616 89
* 1 12613
+ 12618 12608
= 17 12619
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
imp 12617 12624
imp 12625 89
imp 12626 89
imp 12607 12627
imp 12628 89
imp 12629 89
imp 400 12630
imp 12631 89
imp 12632 89
imp 383 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
imp 12598 12641
imp 12558 12642
+ 2699 1716
s 12644
= 402 12645
imp 12646 89
all 12647
imp 12648 89
imp 12649 456
all 12650
all 12651
all 12652
* 1765 5
s 12654
= 771 12655
imp 12656 89
all 12657
imp 12658 89
* 1 12655
+ 12660 142
= 17 12661
imp 12662 89
all 12663
imp 12664 89
imp 12665 89
imp 12659 12666
imp 12667 89
imp 12668 89
imp 12653 12669
imp 12670 89
imp 12671 89
imp 400 12672
imp 12673 89
imp 12674 89
imp 383 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
s 12645
= 402 12684
imp 12685 89
all 12686
imp 12687 89
imp 12688 456
all 12689
all 12690
all 12691
s 1765
* 12693 5
s 12694
= 874 12695
imp 12696 89
all 12697
imp 12698 89
* 1 12695
+ 12700 127
= 17 12701
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
imp 12699 12706
imp 12707 89
imp 12708 89
imp 12692 12709
imp 12710 89
imp 12711 89
imp 400 12712
imp 12713 89
imp 12714 89
imp 383 12715
imp 12716 89
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
all 12721
imp 12722 89
s 12684
= 402 12724
imp 12725 89
all 12726
imp 12727 89
imp 12728 456
all 12729
all 12730
all 12731
s 12693
* 12733 5
s 12734
= 1580 12735
imp 12736 89
all 12737
imp 12738 89
* 1 12735
+ 12740 1578
= 17 12741
imp 12742 89
all 12743
imp 12744 89
imp 12745 89
imp 12739 12746
imp 12747 89
imp 12748 89
imp 12732 12749
imp 12750 89
imp 12751 89
imp 400 12752
imp 12753 89
imp 12754 89
imp 383 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 12723 12763
imp 12683 12764
all 12765
spec 1611 11891 3188
spec 12766 12101 12767
spec 12643 11843 12768
mp 11750 3188 3188
intro 12770
intro 12771
mp 11797 3188 12772
intro 12773
dne 12774
mp 11750 12769 12775
mp 11795 12776 12057
subst 12457 12458 12459 12513 12777
subst 12100 12102 12104 12425 12778
mp 11700 12060 12779
intro 12780
intro 12781
+ 6545 6520
s 12783
+ 12784 1
= 12785 12530
imp 12786 89
all 12787
imp 12788 89
+ 12535 12783
= 17 12790
imp 12791 89
all 12792
imp 12793 89
imp 12794 89
imp 12789 12795
imp 12796 89
imp 12797 89
imp 12523 12798
imp 12799 89
imp 12800 89
imp 400 12801
imp 12802 89
imp 12803 89
imp 383 12804
imp 12805 89
imp 12806 89
all 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
* 899 1578
+ 4935 12813
s 12814
+ 12815 1
= 12816 12570
imp 12817 89
all 12818
imp 12819 89
+ 12575 12814
= 17 12821
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
imp 12820 12826
imp 12827 89
imp 12828 89
imp 12567 12829
imp 12830 89
imp 12831 89
imp 400 12832
imp 12833 89
imp 12834 89
imp 383 12835
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
imp 12812 12844
imp 12845 89
imp 7162 12846
imp 4276 12847
* 2189 142
+ 12849 4935
s 12850
+ 12851 1
= 12852 12655
imp 12853 89
all 12854
imp 12855 89
+ 12660 12850
= 17 12857
imp 12858 89
all 12859
imp 12860 89
imp 12861 89
imp 12856 12862
imp 12863 89
imp 12864 89
imp 12653 12865
imp 12866 89
imp 12867 89
imp 400 12868
imp 12869 89
imp 12870 89
imp 383 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
* 932 1578
+ 7083 12880
s 12881
+ 12882 1
= 12883 12695
imp 12884 89
all 12885
imp 12886 89
+ 12700 12881
= 17 12888
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
imp 12887 12893
imp 12894 89
imp 12895 89
imp 12692 12896
imp 12897 89
imp 12898 89
imp 400 12899
imp 12900 89
imp 12901 89
imp 383 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
imp 12879 12911
imp 12912 89
imp 8597 12913
imp 2402 12914
all 12915
spec 12916 1 3188
spec 12848 17 12917
mp 8168 12918 3188
mp 8287 12919 3188
mp 11798 12782 12920
mp 11703 3188 12921
intro 12922
gen 12923
mp 8170 8171 12924
intro 12925
dne 12926
intro 12927
intro 12928
gen 12929
gen 12930
intro 12931
gen 12932
mp 11099 11607 12933
intro 12934
intro 12935
gen 12936
gen 12937
gen 12938
mp 1822 11007 12939
intro 12940
s 11665
+ 12942 1
= 12943 1679
imp 12944 89
all 12945
imp 12946 89
+ 1684 11665
= 17 12948
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
imp 12947 12953
imp 12954 89
imp 12955 89
imp 1676 12956
imp 12957 89
imp 12958 89
imp 400 12959
imp 12960 89
imp 12961 89
imp 383 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
= 771 8326
imp 12971 89
all 12972
imp 12973 89
+ 8331 142
= 17 12975
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
imp 12974 12980
imp 12981 89
imp 12982 89
imp 8323 12983
imp 12984 89
imp 12985 89
imp 400 12986
imp 12987 89
imp 12988 89
imp 383 12989
imp 12990 89
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
all 12995
imp 12996 89
imp 8354 119
imp 12997 12998
= 771 8434
imp 13000 89
all 13001
imp 13002 89
+ 8439 142
= 17 13004
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
imp 13003 13009
imp 13010 89
imp 13011 89
imp 8431 13012
imp 13013 89
imp 13014 89
imp 400 13015
imp 13016 89
imp 13017 89
imp 383 13018
imp 13019 89
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
all 13024
imp 13025 89
imp 8462 119
imp 13026 13027
all 13028
spec 1354 401 3188
spec 13029 1 13030
spec 12999 18 13031
mp 1707 13032 3188
+ 11891 1
= 13034 8326
imp 13035 89
all 13036
imp 13037 89
+ 8331 11890
= 17 13039
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 13038 13044
imp 13045 89
imp 13046 89
imp 8323 13047
imp 13048 89
imp 13049 89
imp 400 13050
imp 13051 89
imp 13052 89
imp 383 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 7162 13061
imp 2497 13062
= 1580 8434
imp 13064 89
all 13065
imp 13066 89
+ 8439 1578
= 17 13068
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
imp 13067 13073
imp 13074 89
imp 13075 89
imp 8431 13076
imp 13077 89
imp 13078 89
imp 400 13079
imp 13080 89
imp 13081 89
imp 383 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 8597 13090
imp 2402 13091
all 13092
spec 1611 127 3188
spec 13093 17 13094
spec 13063 5 13095
mp 1640 13096 3188
mp 1667 13097 3188
mp 12970 13033 13098
intro 13099
intro 13100
intro 13101
gen 13102
gen 13103
gen 13104
gen 13105
mp 1715 12941 13106
intro 13107
= 1057 1679
imp 13109 89
all 13110
imp 13111 89
+ 1684 1055
= 17 13113
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
imp 13112 13118
imp 13119 89
imp 13120 89
imp 1676 13121
imp 13122 89
imp 13123 89
imp 400 13124
imp 13125 89
imp 13126 89
imp 383 13127
imp 13128 89
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
all 13133
imp 13134 89
imp 13135 89
imp 8168 13136
imp 13137 89
imp 13138 89
all 13139
= 1057 8326
imp 13141 89
all 13142
imp 13143 89
+ 8331 1055
= 17 13145
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
imp 13144 13150
imp 13151 89
imp 13152 89
imp 8323 13153
imp 13154 89
imp 13155 89
imp 400 13156
imp 13157 89
imp 13158 89
imp 383 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
imp 2429 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
imp 1307 13173
spec 1097 17 3188
spec 13174 1 13175
mp 1419 13176 3188
s 11760
+ 13178 1
= 13179 8326
imp 13180 89
all 13181
imp 13182 89
+ 8331 11760
= 17 13184
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
imp 13183 13189
imp 13190 89
imp 13191 89
imp 8323 13192
imp 13193 89
imp 13194 89
imp 400 13195
imp 13196 89
imp 13197 89
imp 383 13198
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
all 13204
imp 13205 89
imp 2429 119
imp 4276 13207
all 5202
spec 1354 127 3188
spec 13209 1 13210
spec 13208 17 13211
mp 8168 3188 3188
intro 13213
intro 13214
mp 13137 3188 13215
intro 13216
dne 13217
mp 8168 13212 13218
mp 1640 13219 3188
mp 13135 3188 3188
intro 13221
intro 13222
mp 13137 3188 13223
intro 13224
dne 13225
subst 13206 1 17 13220 13226
mp 12970 3188 13227
intro 13228
gen 13229
mp 13140 13177 13230
intro 13231
dne 13232
intro 13233
intro 13234
gen 13235
gen 13236
gen 13237
mp 1612 13108 13238
intro 13239
spec 1482 5 8633
+ 288 546
= 8659 13242
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
imp 8673 8666
imp 13249 13250
+ 288 1518
= 13252 1530
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
all 13257
imp 13258 89
= 13252 1521
imp 13260 89
all 13261
imp 13262 89
imp 13263 89
all 13264
imp 13265 89
imp 1528 13266
imp 13259 13267
all 13268
spec 1515 5 8694
spec 13269 17 13270
spec 13251 0 13271
= 1473 13242
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
all 13277
imp 13278 89
imp 8673 13279
spec 1539 17 8707
spec 13280 5 13281
imp 8751 8673
imp 3252 13283
spec 8739 17 8741
spec 13284 5 13285
mp 1560 3188 3188
intro 13287
intro 13288
mp 1562 3188 13289
intro 13290
dne 13291
mp 1559 13292 8818
intro 13293
dne 13294
mp 296 13286 13295
mp 1495 13296 3188
mp 8650 13282 13297
mp 8705 13272 13298
spec 1552 17 8779
mp 1562 3188 8839
intro 13301
dne 13302
mp 300 13300 13303
mp 8632 13299 13304
mp 8642 13241 13305
mp 275 3188 13306
mp 296 3188 13295
imp 2027 300
imp 292 13309
all 13310
imp 13311 89
imp 3252 13312
imp 13313 89
imp 13314 89
imp 283 13315
mp 13314 3188 3188
intro 13317
intro 13318
mp 13316 3188 13319
intro 13320
dne 13321
mp 13311 3188 3188
intro 13323
intro 13324
mp 13313 13322 13325
intro 13326
dne 13327
spec 13310 1 13328
+ 288 69
= 13330 8625
imp 13331 89
all 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
spec 1482 127 8633
= 13330 8698
imp 13339 89
all 13340
imp 13341 89
imp 13342 89
all 13343
imp 13344 89
+ 721 163
= 13346 13242
imp 13347 89
all 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
= 13346 8205
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
imp 8673 13360
imp 13353 13361
+ 728 1518
= 13363 1530
imp 13364 89
all 13365
imp 13366 89
imp 13367 89
all 13368
imp 13369 89
= 13363 1521
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
imp 1528 13377
imp 13370 13378
all 13379
spec 1515 127 8694
spec 13380 17 13381
spec 13362 0 13382
+ 288 70
= 8624 13384
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
all 13389
imp 13390 89
spec 13280 127 13281
= 9927 8729
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
imp 13399 8673
imp 3268 13400
+ 127 6510
+ 17 3493
= 13402 13403
imp 13404 89
all 13405
imp 13406 89
imp 13407 89
all 13408
imp 13409 89
imp 13410 1528
imp 2588 13411
all 13412
spec 1549 142 8740
spec 13413 17 13414
spec 13401 127 13415
mp 292 13416 3188
= 7913 8729
imp 13418 89
all 13419
imp 13420 89
imp 13421 89
all 13422
imp 13423 89
+ 721 2905
= 8762 13425
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
all 13430
imp 13431 89
imp 13424 13432
+ 17 6510
= 13434 7934
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
all 13439
imp 13440 89
imp 13410 13441
all 13442
spec 1540 142 3188
spec 13443 127 13444
spec 13433 17 13445
mp 7902 13446 3188
mp 9924 13417 13447
mp 13391 13392 13448
mp 13345 13383 13449
mp 300 13300 3188
mp 8632 13450 13451
mp 13337 13338 13452
mp 296 13329 13453
mp 292 13454 3188
intro 13455
intro 13456
gen 13457
mp 1565 13308 13458
intro 13459
mp 1568 13307 13460
intro 13461
intro 13462
intro 13463
gen 13464
gen 13465
gen 13466
gen 13467
mp 1577 13240 13468
intro 13469
+ 0 1520
= 1519 13471
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
= 8220 1474
imp 13479 89
all 13480
imp 13481 89
spec 13476 0 3188
= 8214 8625
spec 13480 1 3188
= 163 1
+ 0 163
= 1 13487
= 13487 1
+ 0 9024
spec 3 9024 3188
= 13487 2
refl 8625
law 13493
subst 13492 70 9024 9031 13494
subst 13489 13490 9024 13491 13495
subst 13488 8625 9024 13496 13494
subst 13486 9024 8625 13497 9031
subst 9027 70 5 3188 9033
subst 1925 70 8625 13498 13499
subst 8222 5 8625 13500 8232
mp 13484 13485 13501
intro 13502
mp 13482 13483 13503
intro 13504
mp 13478 3188 13505
intro 13506
gen 13507
mp 260 3188 13508
intro 13509
dne 13510
intro 13511
gen 13512
gen 13513
mp 1554 13470 13514
intro 13515
+ 127 2781
= 8718 13517
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
all 13522
imp 13523 89
+ 142 2905
= 9927 13525
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
+ 721 6510
+ 288 3493
= 13533 13534
imp 13535 89
all 13536
imp 13537 89
imp 13538 89
all 13539
imp 13540 89
* 728 589
+ 288 13542
= 13543 13525
imp 13544 89
all 13545
imp 13546 89
spec 13539 69 3188
* 721 69
+ 142 13549
* 721 70
+ 127 13551
= 13550 13552
spec 13545 70 3188
= 13543 1
* 8874 5
+ 142 13556
* 1774 17
+ 288 13558
= 13559 1
+ 288 8874
= 13561 1
= 8718 1
+ 127 9247
* 1774 5
+ 142 13565
= 13566 1
* 17 721
* 1 13568
+ 13569 127
* 728 163
+ 142 13571
= 1 13572
= 13572 1
+ 127 13569
spec 11360 13569 11361
= 13572 143
= 13571 1
* 721 9024
* 728 9125
= 13580 1
* 1 8874
* 5 1774
= 13583 59
spec 7695 17 7696
refl 13582
law 13586
subst 13584 8874 13568 13585 13587
* 7717 17
* 5 728
* 13590 1
* 5 2905
= 13591 13592
spec 85 721 9507
spec 13593 17 13594
* 2781 17
* 3802 127
= 13597 9028
spec 7695 1 7696
refl 13596
law 13600
subst 13598 2781 7717 13599 13601
= 1 13597
* 3802 1
* 728 59
= 13604 13605
* 6510 1
* 899 59
= 13607 13608
all 13609
spec 86 721 3188
spec 13610 1 13611
spec 13606 17 13612
subst 13603 13596 13579 13613 13601
subst 13581 13596 13589 13602 13614
subst 13581 13589 13582 13595 13615
subst 13581 13582 13569 13588 13616
= 13571 2905
refl 13551
law 13619
subst 13618 70 9024 9031 13620
subst 13578 13579 13569 13617 13621
refl 13552
law 13623
subst 13577 13551 13569 13622 13624
subst 13574 13575 13570 13576 13625
subst 13573 13552 13570 13626 13624
= 13566 143
= 13565 1
* 13568 1
* 127 728
* 13631 5
= 13632 1
* 17 7717
* 127 13590
= 13635 1
* 9024 721
spec 9536 721 9537
* 70 721
* 163 728
= 13640 7694
refl 13639
law 13642
subst 13641 70 9024 9031 13643
= 1 13640
spec 9403 721 9547
subst 13645 13639 13634 13646 13643
subst 13636 13639 13637 13644 13647
subst 13636 13637 13569 13638 13648
* 17 2781
* 127 3802
= 13651 546
refl 13650
law 13653
subst 13652 2781 7717 13599 13654
* 13631 1
* 127 2905
= 13656 13657
spec 9545 721 9546
spec 13658 1 13659
subst 13633 13650 13634 13655 13660
subst 13633 13634 13569 13649 13661
= 13565 64
refl 9247
law 13664
subst 13663 8874 13568 13585 13665
subst 13629 13630 13569 13662 13666
refl 13564
law 13668
subst 13628 9247 13569 13667 13669
subst 13567 13575 13570 13576 13670
subst 13567 13570 13552 13627 13671
+ 142 64
= 8718 13673
= 1 1774
refl 8874
law 13676
subst 13675 8874 288 3188 13677
refl 1488
law 13679
subst 13674 288 8874 13678 13680
subst 13563 13564 13552 13672 13681
subst 13562 1488 13552 13682 3188
+ 288 9024
= 13559 13684
refl 13557
law 13686
subst 13685 8874 288 3188 13687
subst 13560 1486 13552 13683 13688
* 5 13568
+ 13690 142
= 1 13559
+ 142 13690
spec 11279 13690 11280
= 13559 5531
= 13558 1
* 13568 5
* 13631 17
= 13698 1
* 17 5589
* 127 6195
= 13701 1
* 9330 721
= 9529 9552
spec 9404 17 9405
spec 13704 721 13705
* 69 721
* 589 728
= 13708 7694
spec 9029 5 9030
refl 13707
law 13711
subst 13709 69 9330 13710 13712
= 1 13708
= 2001 9484
spec 9545 5 9546
spec 13715 721 13716
subst 13714 13707 13700 13717 13712
subst 13702 13707 13703 13713 13718
subst 13702 13703 13690 13706 13719
* 17 6492
* 127 6497
= 13722 546
refl 13721
law 13724
subst 13723 6492 5589 7697 13725
spec 13658 5 13659
subst 13699 13721 13700 13726 13727
subst 13699 13700 13690 13720 13728
= 13558 9024
refl 13556
law 13731
subst 13730 8874 13568 13585 13732
subst 13696 13697 13690 13729 13733
subst 13695 13556 13690 13734 13687
subst 13560 13693 13691 13694 13735
subst 13692 13557 13691 13736 13687
= 13543 5531
= 13542 1
* 721 9330
* 728 2047
= 13741 1
* 5 8874
* 17 1774
= 13744 70
refl 13743
law 13746
subst 13745 8874 13568 13585 13747
* 5589 17
* 6195 1
* 17 2905
= 13750 13751
spec 9404 721 9405
spec 13752 17 13753
* 6492 17
* 6497 127
= 13756 9028
refl 13755
law 13758
subst 13757 6492 5589 7697 13759
= 1 13756
* 6497 1
* 728 70
= 13762 13763
spec 13610 5 13611
spec 13764 17 13765
subst 13761 13755 13740 13766 13759
subst 13742 13755 13749 13760 13767
subst 13742 13749 13743 13754 13768
subst 13742 13743 13690 13748 13769
= 13542 2905
refl 13549
law 13772
subst 13771 69 9330 13710 13773
subst 13739 13740 13690 13770 13774
refl 13550
law 13776
subst 13738 13549 13690 13775 13777
subst 13555 13693 13691 13694 13778
subst 13555 13691 13557 13737 13779
subst 13555 13557 13552 13689 13780
mp 13553 13554 13781
intro 13782
mp 13547 13548 13783
intro 13784
mp 13541 3188 13785
intro 13786
gen 13787
mp 1491 3188 13788
intro 13789
dne 13790
mp 13532 3188 13791
intro 13792
gen 13793
mp 1494 3188 13794
intro 13795
dne 13796
mp 13524 3188 13797
intro 13798
gen 13799
mp 1544 3188 13800
intro 13801
dne 13802
intro 13803
intro 13804
gen 13805
gen 13806
gen 13807
gen 13808
mp 1551 13516 13809
intro 13810
spec 9922 1 3188
= 1521 1519
spec 8712 5 3188
+ 142 9240
= 1 13815
refl 1519
law 13817
subst 13816 1519 1521 3188 13818
mp 13813 13814 13819
intro 13820
mp 8714 13812 13821
intro 13822
mp 9924 3188 13823
intro 13824
gen 13825
mp 1524 3188 13826
intro 13827
dne 13828
mp 8717 3188 13829
intro 13830
gen 13831
mp 1527 3188 13832
intro 13833
dne 13834
intro 13835
gen 13836
gen 13837
gen 13838
mp 1541 13811 13839
intro 13840
= 7894 13517
imp 13842 89
all 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
= 7913 13525
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
+ 728 6510
= 13856 13534
imp 13857 89
all 13858
imp 13859 89
imp 13860 89
all 13861
imp 13862 89
+ 899 6521
+ 721 4489
= 13864 13865
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
all 13870
imp 13871 89
* 899 148
+ 728 13873
= 13874 13534
imp 13875 89
all 13876
imp 13877 89
spec 13870 150 3188
* 728 150
+ 721 13880
* 728 25
+ 142 13882
= 13881 13883
spec 13876 25 3188
= 13874 1
+ 721 1774
+ 13887 3802
+ 728 11664
+ 13889 4928
= 13890 1
+ 288 6497
+ 13892 3802
+ 721 6520
+ 13894 4928
= 13895 1
+ 9927 6497
+ 721 4928
+ 13898 6520
= 13899 1
+ 13525 6497
+ 288 6510
+ 13902 6520
= 13903 1
+ 6195 142
+ 7694 13905
* 899 150
+ 288 13907
= 1 13908
= 13908 1
+ 7694 6195
+ 142 13911
* 5 899
+ 13913 6212
+ 288 13914
= 13915 1
+ 142 6195
+ 7694 13917
+ 288 6212
+ 13913 13919
+ 13913 1
= 13920 13921
spec 11279 6195 11280
refl 13918
law 13924
subst 13922 13917 13905 13923 13925
+ 288 13921
+ 13913 5531
= 13927 13928
+ 721 8
+ 5 10559
= 13930 13931
all 13932
spec 34 142 3188
spec 13933 7694 13934
spec 13929 6195 13935
subst 13916 13918 13906 13926 13936
= 13908 5531
= 13907 1
* 728 42
* 899 8218
= 13941 1
+ 2905 6497
+ 6510 6520
= 13944 1
+ 7694 6497
+ 13913 6520
= 13947 13921
= 3493 6289
spec 66 728 3188
spec 13949 17 13950
refl 13946
law 13952
subst 13948 6497 6195 13951 13953
+ 1 6520
= 13944 13955
spec 13949 1 13950
refl 13943
law 13958
subst 13956 2905 7694 13957 13959
subst 13945 13946 13911 13954 13960
* 899 8
+ 6510 3493
= 13962 13963
* 932 8
+ 6521 4489
= 13965 13966
all 13967
spec 74 728 3188
spec 13968 1 13969
spec 13964 17 13970
subst 13942 13943 13911 13961 13971
= 13907 3493
spec 6294 1 6295
refl 13882
law 13975
subst 13973 25 42 13974 13976
subst 13939 13940 13911 13972 13977
refl 13883
law 13979
subst 13938 13882 13911 13978 13980
subst 13910 13912 13906 13937 13981
subst 13909 13883 13906 13982 13980
+ 7694 142
+ 13984 6195
+ 13913 288
+ 13986 6212
= 13987 1
+ 13986 1
= 13989 13928
* 17 932
+ 13991 5
+ 13992 1
+ 13991 8
= 13993 13994
all 13995
spec 23 7694 3188
spec 13996 142 13997
spec 13990 6195 13998
subst 13988 13918 13906 13926 13999
+ 13984 6497
+ 13986 6520
= 14002 13989
refl 14001
law 14004
subst 14003 6497 6195 13951 14005
= 13903 13955
= 13902 1
+ 142 7694
spec 11279 7694 11280
= 13902 5531
refl 13525
law 14012
subst 14011 2905 7694 13957 14013
subst 14008 14009 13984 14010 14014
refl 13901
law 14016
subst 14007 13525 13984 14015 14017
subst 13904 14001 13985 14006 14018
subst 13904 13985 13906 14000 14019
subst 13904 13906 13883 13983 14020
= 13899 13955
refl 13897
law 14023
subst 14022 9927 13525 3188 14024
subst 13900 13901 13883 14021 14025
+ 6195 288
+ 13590 14027
= 1 13899
+ 13590 288
+ 14030 6195
+ 4938 721
+ 14032 6212
= 14033 1
+ 288 6195
+ 13590 14035
+ 721 6212
+ 4938 14037
+ 4938 1
= 14038 14039
= 10559 8020
spec 15 288 3188
spec 14041 6195 14042
refl 14036
law 14044
subst 14040 14035 14027 14043 14045
+ 14032 1
+ 4938 10559
= 14047 14048
+ 4952 5
+ 14050 1
+ 4952 8
= 14051 14052
all 14053
spec 23 13590 3188
spec 14054 288 14055
spec 14049 6195 14056
subst 14034 14036 14028 14046 14057
+ 14030 6497
+ 14032 6520
= 14060 14047
refl 14059
law 14062
subst 14061 6497 6195 13951 14063
= 13898 1
+ 288 13590
spec 14041 13590 14042
= 13898 10559
spec 13949 5 13950
refl 9927
law 14070
subst 14068 3802 13590 14069 14071
subst 14065 14066 14030 14067 14072
subst 14022 9927 14030 14073 14024
subst 13900 14059 14031 14064 14074
subst 13900 14031 14028 14058 14075
subst 14029 13897 14028 14076 14024
+ 14027 13590
+ 6212 721
+ 14079 4938
= 14080 1
+ 6195 14030
+ 6212 14039
+ 4938 6245
= 14083 14084
+ 2298 1
+ 5 14086
= 6226 14087
all 14088
spec 34 6195 3188
spec 14089 13590 14090
spec 14085 288 14091
+ 6195 14066
+ 721 4938
+ 6212 14094
= 14095 6245
refl 14093
law 14097
subst 14096 14066 14030 14067 14098
+ 14079 1
+ 6212 10559
= 14100 14101
spec 6228 288 6229
spec 14102 13590 14103
subst 14081 14093 14082 14099 14104
subst 14081 14082 14028 14092 14105
+ 14027 3802
+ 14079 4928
= 14108 14100
refl 14107
law 14110
subst 14109 3802 13590 14069 14111
+ 1 4928
= 13895 14113
= 13894 1
= 13894 10559
refl 13892
law 14117
subst 14116 6497 6195 13951 14118
subst 14115 14035 14027 14043 14119
refl 13893
law 14121
subst 14114 13892 14027 14120 14122
subst 13896 14107 14078 14112 14123
subst 13896 14078 14028 14106 14124
subst 13896 14028 13897 14077 14125
subst 13896 13897 13883 14026 14126
= 13890 14113
refl 13888
law 14129
subst 14128 13887 13892 3188 14130
subst 13891 13893 13883 14127 14131
+ 13631 721
+ 13590 14133
= 1 13890
+ 14133 13590
* 142 899
+ 14137 728
+ 14138 4938
= 14139 1
+ 13590 721
+ 13631 14141
+ 14137 14039
+ 14137 1
+ 4938 14144
= 14143 14145
* 288 932
+ 14147 8
+ 14147 1
+ 5 14149
= 14148 14150
all 14151
spec 34 13631 3188
spec 14152 13590 14153
spec 14146 721 14154
+ 721 13590
+ 13631 14156
+ 728 4938
+ 14137 14158
= 14159 14144
spec 6235 13590 6236
refl 14157
law 14162
subst 14160 14156 14141 14161 14163
+ 14138 1
+ 14137 6221
= 14165 14166
+ 14147 5
+ 14168 1
= 14169 14148
all 14170
spec 23 13631 3188
spec 14171 721 14172
spec 14167 13590 14173
subst 14140 14157 14142 14164 14174
subst 14140 14142 14134 14155 14175
+ 14133 3802
+ 14138 4928
= 14178 14165
refl 14177
law 14180
subst 14179 3802 13590 14069 14181
= 13889 1
+ 721 13631
spec 6235 13631 6236
= 13889 6221
spec 13949 127 13950
refl 13887
law 14188
subst 14186 1774 13631 14187 14189
subst 14183 14184 14133 14185 14190
subst 14128 13887 14133 14191 14130
subst 13891 14177 14136 14182 14192
subst 13891 14136 14134 14176 14193
subst 14135 13888 14134 14194 14130
+ 13590 13631
+ 721 14196
+ 4938 14137
+ 728 14198
= 14199 1
+ 13590 14184
+ 728 14137
+ 4938 14202
= 14203 14039
refl 14201
law 14205
subst 14204 14184 14133 14185 14206
+ 728 14039
+ 4938 6221
= 14208 14209
spec 6251 13590 6252
spec 14210 13631 14211
subst 14200 14201 14134 14207 14212
= 13874 6221
= 13873 1
* 728 8218
+ 17 142
* 899 14217
= 14218 1
+ 3802 1774
+ 4928 11664
= 14221 1
+ 13590 1774
+ 4938 11664
= 14224 14039
refl 14223
law 14226
subst 14225 1774 13631 14187 14227
+ 1 11664
= 14221 14229
refl 14220
law 14231
subst 14230 3802 13590 14069 14232
subst 14222 14223 14196 14228 14233
* 899 25
+ 4928 3493
= 14235 14236
spec 13968 5 13969
spec 14237 127 14238
subst 14219 14220 14196 14234 14239
= 13873 3493
spec 11360 5 11361
refl 13880
law 14243
subst 14241 150 8218 14242 14244
subst 14215 14216 14196 14240 14245
refl 13881
law 14247
subst 14214 13880 14196 14246 14248
subst 13886 14197 14134 14213 14249
subst 13886 14134 13888 14195 14250
subst 13886 13888 13883 14132 14251
mp 13884 13885 14252
intro 14253
mp 13878 13879 14254
intro 14255
mp 13872 3188 14256
intro 14257
gen 14258
mp 13528 3188 14259
intro 14260
dne 14261
mp 13863 3188 14262
intro 14263
gen 14264
mp 13531 3188 14265
intro 14266
dne 14267
mp 13855 3188 14268
intro 14269
gen 14270
mp 1491 3188 14271
intro 14272
dne 14273
mp 13848 3188 14274
intro 14275
gen 14276
mp 1494 3188 14277
intro 14278
dne 14279
intro 14280
intro 14281
gen 14282
gen 14283
gen 14284
gen 14285
mp 1517 13841 14286
intro 14287
+ 127 161
= 1520 14289
imp 14290 89
all 14291
imp 14292 89
= 1520 161
imp 14294 89
all 14295
imp 14296 89
= 1487 6913
imp 14298 89
all 14299
imp 14300 89
imp 14301 3233
imp 3375 14302
= 2781 18
imp 14304 89
all 14305
imp 14306 89
imp 14307 3468
imp 3472 14308
all 14309
spec 1471 127 3188
spec 14310 17 14311
spec 14303 163 14312
= 163 163
spec 14295 5 3188
refl 163
law 14316
mp 14314 14315 14317
intro 14318
mp 14297 14313 14319
= 546 1473
spec 14291 1 3188
= 1518 1
= 1 14289
refl 1473
law 14325
subst 14324 1473 1474 3188 14326
+ 0 1518
= 1 14328
= 14328 1
+ 0 9028
spec 3 9028 3188
= 14328 2
refl 1474
law 14334
subst 14333 546 9028 9513 14335
subst 14330 14331 9028 14332 14336
subst 14329 1474 9028 14337 14335
subst 14323 9028 1474 14338 9513
subst 14323 1474 1473 14327 14339
mp 14321 14322 14340
intro 14341
mp 14293 14320 14342
mp 1545 3188 14343
intro 14344
gen 14345
mp 1477 3188 14346
intro 14347
dne 14348
mp 550 3188 14349
intro 14350
gen 14351
mp 1480 3188 14352
intro 14353
dne 14354
intro 14355
gen 14356
gen 14357
mp 1484 14288 14358
intro 14359
+ 5 17
= 546 14361
imp 14362 89
all 14363
imp 14364 89
= 1520 18
imp 14366 89
all 14367
imp 14368 89
imp 14369 5099
imp 3220 14370
= 1487 18
imp 14372 89
all 14373
imp 14374 89
imp 14375 3375
imp 9183 14376
all 14377
spec 1466 17 3188
spec 14378 1 14379
spec 14371 5 14380
mp 1462 14381 3188
spec 10174 1 10175
subst 5099 8 13 14383 3188
mp 14365 14382 14384
intro 14385
intro 14386
gen 14387
gen 14388
gen 14389
mp 1472 14360 14390
intro 14391
= 1520 11343
imp 14393 89
all 14394
+ 1578 1
= 14396 142
imp 14397 89
all 14398
imp 14399 89
spec 102 142 3188
subst 3472 0 17 10892 14401
intro 14402
= 128 0
imp 14404 89
all 14405
imp 14406 89
spec 1453 17 3188
+ 1055 1
+ 0 142
= 14409 14410
imp 14411 89
all 14412
imp 14413 89
+ 0 5
= 6914 14415
imp 14416 89
all 14417
imp 14418 89
= 143 0
imp 14420 89
all 14421
imp 14422 89
imp 14419 14423
= 11941 18
imp 14425 89
all 14426
imp 14427 89
= 5531 17
imp 14429 89
all 14430
imp 14431 89
imp 14428 14432
all 14433
spec 181 17 3188
spec 14434 0 14435
spec 14424 127 14436
= 14396 14410
imp 14438 89
all 14439
imp 14440 89
= 14409 1578
imp 14442 89
all 14443
imp 14444 89
+ 8019 1
= 14446 11665
imp 14447 89
all 14448
imp 14449 89
+ 11665 1
= 14451 5
imp 14452 89
all 14453
imp 14454 89
= 14446 5
imp 14456 89
all 14457
imp 14458 89
imp 14455 14459
imp 14450 14460
+ 288 721
+ 14462 1
= 14463 17
imp 14464 89
all 14465
imp 14466 89
= 14463 5
imp 14468 89
all 14469
imp 14470 89
imp 123 14471
imp 14467 14472
all 14473
spec 140 11358 3188
spec 14474 11343 14475
spec 14461 8044 14476
= 11358 11343
= 1055 1
imp 14479 14459
spec 125 11358 3188
spec 14480 11343 14481
mp 14478 14482 11365
mp 14445 14477 14483
= 143 14410
imp 14485 89
all 14486
imp 14487 89
= 14451 288
imp 14489 89
all 14490
imp 14491 89
= 5531 5
imp 14493 89
all 14494
imp 14495 89
imp 14496 14455
imp 14492 14497
+ 721 288
+ 14499 1
= 14500 17
imp 14501 89
all 14502
imp 14503 89
= 14500 5
imp 14505 89
all 14506
imp 14507 89
imp 123 14508
imp 14504 14509
all 14510
spec 140 11343 3188
spec 14511 127 14512
spec 14498 8044 14513
mp 14400 14514 3188
= 127 8044
imp 2897 14496
spec 125 127 3188
spec 14517 8044 14518
= 1 14410
refl 8044
law 14521
subst 14520 8044 127 8045 14522
mp 14516 14519 14523
mp 14488 14515 14524
mp 14441 14484 14525
mp 14414 14437 14526
mp 14407 14408 14527
mp 1833 14403 14528
intro 14529
= 10320 142
imp 14531 89
all 14532
imp 14533 89
= 14396 1485
imp 14535 89
all 14536
imp 14537 89
= 14451 8874
imp 14539 89
all 14540
imp 14541 89
+ 8874 1
= 14543 5
imp 14544 89
all 14545
imp 14546 89
imp 14547 14455
imp 14542 14548
spec 14511 1520 14512
spec 14549 127 14550
= 11343 1520
= 1578 1
imp 14553 14455
spec 125 11343 3188
spec 14554 1520 14555
= 1 1485
refl 1520
law 14558
subst 14557 1520 11343 3188 14559
mp 14552 14556 14560
mp 14538 14551 14561
= 10103 142
imp 14563 89
all 14564
imp 14565 89
= 10320 9240
imp 14567 89
all 14568
imp 14569 89
= 14543 1728
imp 14571 89
all 14572
imp 14573 89
+ 1728 1
= 14575 5
imp 14576 89
all 14577
imp 14578 89
imp 14579 14547
imp 14574 14580
+ 1774 1
= 14582 17
imp 14583 89
all 14584
imp 14585 89
= 14582 5
imp 14587 89
all 14588
imp 14589 89
imp 123 14590
imp 14586 14591
all 14592
spec 140 1520 3188
spec 14593 1518 14594
spec 14581 127 14595
= 5531 288
imp 14597 89
all 14598
imp 14599 89
= 10559 721
imp 14601 89
all 14602
imp 14603 89
= 14543 6492
imp 14605 89
all 14606
imp 14607 89
imp 123 14608
imp 14604 14609
= 6221 728
imp 14611 89
all 14612
imp 14613 89
+ 6497 1
= 14615 3802
imp 14616 89
all 14617
imp 14618 89
imp 123 14619
imp 14614 14620
all 14621
= 4970 127
imp 14623 89
all 14624
imp 14625 89
+ 4928 1
= 14627 163
imp 14628 89
all 14629
imp 14630 89
imp 123 14631
imp 14626 14632
all 14633
all 14634
spec 172 142 3188
spec 14635 142 14636
spec 14622 1 14637
spec 14610 5 14638
spec 107 142 3188
mp 14600 14639 14640
imp 569 565
spec 221 5 3188
spec 14642 1 14643
mp 215 14644 3188
mp 219 14641 14645
mp 14570 14596 14646
= 1518 127
= 9240 1
imp 14649 14579
spec 125 1518 3188
spec 14650 127 14651
mp 14648 14652 3188
mp 14566 14647 14653
mp 14534 14562 14654
mp 14400 14530 14655
mp 3237 3188 14656
intro 14657
spec 3852 1 3188
= 8710 1578
+ 1 6492
= 14661 10682
= 6492 142
imp 14662 14663
= 7715 13
= 6497 5
imp 14665 14666
all 14667
spec 46 1487 3188
spec 14668 127 14669
spec 14664 142 14670
= 7894 1
+ 9240 1487
+ 1728 6492
= 14674 1
* 288 25
* 721 150
= 14677 1
= 14677 2781
refl 14676
law 14680
subst 14679 25 5 3188 14681
subst 14678 1485 1578 3188 14682
= 1 14677
* 721 128
+ 1728 2781
= 14685 14686
spec 12410 17 12411
spec 14687 1 14688
subst 14684 14676 14673 14689 14681
subst 14675 14676 1578 14683 14690
= 7894 14661
= 1 1728
refl 9240
law 14694
subst 14693 9240 142 3188 14695
refl 8710
law 14697
subst 14692 142 9240 14696 14698
subst 14672 14673 1578 14691 14699
mp 14660 14671 14700
mp 3234 14659 14701
intro 14702
mp 3854 3188 14703
intro 14704
gen 14705
mp 122 3188 14706
intro 14707
dne 14708
mp 3237 3188 14709
intro 14710
mp 215 14658 14711
intro 14712
dne 14713
mp 3237 3188 14714
intro 14715
gen 14716
mp 14395 3188 14717
intro 14718
dne 14719
mp 3220 3188 14720
intro 14721
gen 14722
mp 549 3188 14723
intro 14724
dne 14725
intro 14726
intro 14727
gen 14728
gen 14729
gen 14730
mp 1467 14392 14731
intro 14732
spec 229 1 3188
spec 228 0 14734
mp 1452 14735 3188
mp 112 14736 10788
intro 14737
gen 14738
mp 1454 14733 14739
intro 14740
mp 1434 3188 3188
intro 14742
intro 14743
mp 1436 3188 14744
intro 14745
dne 14746
mp 275 3188 3188
intro 14748
intro 14749
mp 1433 14747 14750
intro 14751
dne 14752
mp 275 3188 14753
mp 1436 3188 8839
intro 14755
dne 14756
mp 300 3188 14757
mp 306 3188 3188
intro 14759
intro 14760
mp 308 3188 14761
intro 14762
dne 14763
mp 303 3188 3188
intro 14765
intro 14766
mp 305 14764 14767
intro 14768
dne 14769
spec 302 1 14770
mp 296 14771 3188
mp 300 14772 3188
intro 14773
intro 14774
gen 14775
mp 1439 14758 14776
intro 14777
mp 1442 14754 14778
intro 14779
intro 14780
gen 14781
gen 14782
gen 14783
mp 1449 14741 14784
intro 14785
spec 1426 1 3188
mp 1354 3188 3188
intro 14788
intro 14789
mp 1425 14787 14790
intro 14791
dne 14792
gen 14793
mp 1428 14786 14794
intro 14795
= 771 1061
imp 14797 89
all 14798
imp 14799 89
+ 1066 142
= 17 14801
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
imp 14800 14806
imp 14807 89
imp 14808 89
imp 1054 14809
imp 14810 89
imp 14811 89
imp 400 14812
imp 14813 89
imp 14814 89
imp 383 14815
imp 14816 89
imp 14817 89
all 14818
imp 14819 89
imp 14820 89
all 14821
imp 14822 89
imp 8113 119
imp 14823 14824
all 14825
all 14826
imp 14827 89
imp 1423 14828
imp 14829 89
imp 1426 14830
all 14831
imp 1156 119
imp 5134 14833
all 14834
all 14835
= 771 387
imp 14837 89
all 14838
imp 14839 89
+ 392 142
= 17 14841
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
imp 14840 14846
imp 14847 89
imp 14848 89
imp 483 14849
imp 14850 89
imp 14851 89
imp 400 14852
imp 14853 89
imp 14854 89
imp 383 14855
imp 14856 89
imp 14857 89
all 14858
imp 14859 89
imp 14860 89
all 14861
imp 14862 89
imp 1185 119
imp 14863 14864
all 14865
all 14866
imp 14867 89
imp 14836 14868
imp 14869 89
ind 1426
spec 1157 1 3188
mp 1156 14872 3188
subst 8125 1 0 14873 8129
subst 1925 0 1 14874 11245
intro 14875
intro 14876
gen 14877
gen 14878
mp 14836 3188 14879
spec 1187 5 3188
mp 14863 14881 3188
subst 1925 51 1 8130 14882
intro 14883
intro 14884
gen 14885
gen 14886
mp 14867 14880 14887
intro 14888
mp 14870 14871 14889
mp 1423 3188 3188
intro 14891
intro 14892
mp 1425 3188 14893
intro 14894
dne 14895
mp 1423 3188 14896
= 127 8
imp 14898 89
imp 7162 14899
imp 14900 89
imp 14901 89
imp 4276 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
imp 14907 89
all 14908
imp 8597 1309
imp 14910 89
imp 14911 89
imp 2402 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
all 14918
imp 14919 89
imp 1707 14920
spec 1322 17 3188
spec 14921 5 14922
mp 14823 14923 3188
= 127 17
= 142 8
imp 14926 89
imp 11563 14927
imp 14928 89
imp 14929 89
imp 4725 14930
imp 14931 89
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
all 14936
= 1613 8326
imp 14938 89
all 14939
imp 14940 89
+ 8331 288
= 17 14942
imp 14943 89
all 14944
imp 14945 89
imp 14946 89
imp 14941 14947
imp 14948 89
imp 14949 89
imp 8323 14950
imp 14951 89
imp 14952 89
imp 400 14953
imp 14954 89
imp 14955 89
imp 383 14956
imp 14957 89
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
all 14962
imp 14963 89
= 402 2963
imp 14965 89
all 14966
imp 14967 89
imp 14968 456
all 14969
all 14970
all 14971
* 8315 5
s 14973
= 874 14974
imp 14975 89
all 14976
imp 14977 89
* 1 14974
+ 14979 127
= 17 14980
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
imp 14978 14985
imp 14986 89
imp 14987 89
imp 14972 14988
imp 14989 89
imp 14990 89
imp 400 14991
imp 14992 89
imp 14993 89
imp 383 14994
imp 14995 89
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
imp 15002 1309
imp 15003 89
imp 15004 89
imp 2766 15005
imp 15006 89
imp 15007 89
all 15008
imp 15009 89
imp 15010 89
all 15011
imp 15012 89
imp 8462 15013
spec 1322 142 3188
spec 15014 17 15015
mp 14964 15016 3188
= 142 127
= 288 142
= 721 1
subst 5237 142 8 3188 5361
= 6293 18
= 2557 2635
imp 15023 89
all 15024
imp 15025 89
+ 2640 728
= 17 15027
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
imp 15026 15032
imp 15033 89
imp 15034 89
imp 2631 15035
imp 15036 89
imp 15037 89
imp 400 15038
imp 15039 89
imp 15040 89
imp 383 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 3464 2897
imp 15049 15050
imp 3564 119
imp 2896 15052
all 15053
all 15054
= 771 6421
imp 15056 89
all 15057
imp 15058 89
+ 6426 142
= 17 15060
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
imp 15059 15065
imp 15066 89
imp 15067 89
imp 6418 15068
imp 15069 89
imp 15070 89
imp 400 15071
imp 15072 89
imp 15073 89
imp 383 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
imp 6449 119
imp 15082 15083
all 15084
all 15085
imp 15086 89
imp 15055 15087
mp 15055 3188 3188
intro 15089
intro 15090
mp 15088 3188 15091
intro 15092
dne 15093
spec 15054 127 15094
spec 15051 5 15095
mp 2953 15096 3188
mp 4725 15097 3188
refl 127
law 15099
subst 9963 127 5 15098 15100
= 25 18
= 1613 8476
imp 15103 89
all 15104
imp 15105 89
+ 8481 288
= 17 15107
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
imp 15106 15112
imp 15113 89
imp 15114 89
imp 8474 15115
imp 15116 89
imp 15117 89
imp 400 15118
imp 15119 89
imp 15120 89
imp 383 15121
imp 15122 89
imp 15123 89
all 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
= 2158 14974
imp 15130 89
all 15131
imp 15132 89
+ 14979 721
= 17 15134
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
imp 15133 15139
imp 15140 89
imp 15141 89
imp 14972 15142
imp 15143 89
imp 15144 89
imp 400 15145
imp 15146 89
imp 15147 89
imp 383 15148
imp 15149 89
imp 15150 89
all 15151
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
imp 15002 2536
imp 15156 15157
mp 15086 3188 3188
intro 15159
intro 15160
mp 15088 3188 15161
intro 15162
dne 15163
spec 15085 17 15164
spec 15158 1 15165
mp 15129 15166 3188
mp 11563 15167 3188
subst 1834 17 1 15168 8006
refl 8
law 15170
subst 15102 1 17 15169 15171
subst 15022 5 127 15101 15172
subst 14553 8 142 15021 15173
subst 15020 11343 142 15174 3188
intro 15175
mp 14926 3188 3188
intro 15177
intro 15178
mp 14928 3188 15179
intro 15180
dne 15181
mp 14926 15176 15182
intro 15183
mp 11563 3188 3188
intro 15185
intro 15186
mp 14928 3188 15187
intro 15188
dne 15189
mp 11563 15184 15190
intro 15191
mp 14929 3188 3188
intro 15193
intro 15194
mp 14931 3188 15195
intro 15196
dne 15197
mp 14929 15192 15198
intro 15199
mp 4725 3188 3188
intro 15201
intro 15202
mp 14931 3188 15203
intro 15204
dne 15205
mp 4725 15200 15206
intro 15207
mp 14932 15208 3188
mp 15019 3188 15209
intro 15210
gen 15211
mp 14934 3188 15212
intro 15213
dne 15214
mp 15018 3188 15215
intro 15216
gen 15217
mp 14937 15017 15218
intro 15219
dne 15220
intro 15221
mp 14898 3188 3188
intro 15223
intro 15224
mp 14900 3188 15225
intro 15226
dne 15227
mp 14898 15222 15228
intro 15229
mp 7162 3188 3188
intro 15231
intro 15232
mp 14900 3188 15233
intro 15234
dne 15235
mp 7162 15230 15236
intro 15237
mp 14901 3188 3188
intro 15239
intro 15240
mp 14903 3188 15241
intro 15242
dne 15243
mp 14901 15238 15244
intro 15245
mp 4276 3188 3188
intro 15247
intro 15248
mp 14903 3188 15249
intro 15250
dne 15251
mp 4276 15246 15252
intro 15253
mp 14904 15254 3188
mp 14925 3188 15255
intro 15256
gen 15257
mp 14906 3188 15258
intro 15259
dne 15260
mp 37 3188 15261
intro 15262
gen 15263
mp 14909 14924 15264
intro 15265
dne 15266
intro 15267
intro 15268
gen 15269
gen 15270
mp 14827 14897 15271
intro 15272
intro 15273
gen 15274
mp 14832 14890 15275
mp 1427 14796 15276
intro 15277
imp 14909 89
imp 8597 14927
imp 15280 89
imp 15281 89
imp 2402 15282
imp 15283 89
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
all 15288
imp 15289 89
* 772 17
s 15291
= 7 15292
imp 15293 89
all 15294
imp 15295 89
* 1 15292
+ 15297 5
= 127 15298
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
imp 15296 15303
imp 15304 89
imp 15305 89
all 15306
= 288 515
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
imp 504 15312
imp 15313 89
imp 15314 89
all 15315
imp 15316 89
all 15317
spec 532 5 3188
spec 15318 1 15319
spec 530 127 15320
= 288 8
imp 15322 89
imp 11563 15323
imp 15324 89
imp 15325 89
imp 4725 15326
imp 15327 89
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
all 15332
imp 15333 89
* 1277 127
s 15335
= 7 15336
imp 15337 89
all 15338
imp 15339 89
* 1 15336
+ 15341 5
= 142 15342
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
imp 15340 15347
imp 15348 89
imp 15349 89
all 15350
imp 956 89
all 15352
imp 15353 89
= 721 515
imp 15355 89
all 15356
imp 15357 89
imp 15358 89
imp 504 15359
imp 15360 89
imp 15361 89
all 15362
imp 15363 89
all 15364
spec 532 17 3188
spec 15365 5 15366
spec 15354 770 15367
= 721 8
imp 15369 89
imp 15002 15370
imp 15371 89
imp 15372 89
imp 2766 15373
imp 15374 89
imp 15375 89
all 15376
imp 15377 89
imp 15378 89
all 15379
imp 15380 89
= 288 25
imp 15382 89
imp 11563 15383
imp 15384 89
imp 15385 89
imp 2535 15386
imp 15387 89
imp 15388 89
all 15389
imp 15390 89
spec 15379 5 3188
spec 15389 1 3188
= 288 376
imp 15394 89
all 15395
imp 15396 89
imp 15397 89
imp 374 15398
imp 15399 89
= 288 393
imp 15401 89
all 15402
imp 15403 89
imp 15404 89
imp 391 15405
imp 15406 89
= 899 414
imp 15408 89
all 15409
imp 15410 89
imp 15411 89
imp 412 15412
imp 15413 89
= 899 429
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
imp 427 15419
imp 15420 89
= 899 447
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
imp 445 15426
imp 15427 89
imp 15421 15428
imp 15414 15429
imp 2193 15430
all 15431
all 15432
all 15433
= 288 2407
imp 15435 89
all 15436
imp 15437 89
imp 15438 89
imp 2406 15439
imp 15440 89
imp 15441 89
imp 15434 15442
imp 15443 89
imp 15444 89
imp 15407 15445
imp 15446 89
imp 15447 89
imp 15400 15448
imp 15449 89
imp 15450 89
all 15451
imp 15452 89
spec 2400 127 3188
* 51 127
s 15455
= 246 15456
imp 15457 89
all 15458
imp 15459 89
* 1 15456
+ 15461 0
= 142 15462
imp 15463 89
all 15464
imp 15465 89
imp 15466 89
imp 15460 15467
imp 15468 89
* 384 127
s 15470
= 385 15471
imp 15472 89
all 15473
imp 15474 89
* 1 15471
+ 15476 51
= 142 15477
imp 15478 89
all 15479
imp 15480 89
imp 15481 89
imp 15475 15482
imp 15483 89
* 332 721
s 15485
= 184 15486
imp 15487 89
all 15488
imp 15489 89
* 1 15486
+ 15491 17
= 728 15492
imp 15493 89
all 15494
imp 15495 89
imp 15496 89
imp 15490 15497
imp 15498 89
* 401 721
s 15500
= 7 15501
imp 15502 89
all 15503
imp 15504 89
* 1 15501
+ 15506 5
= 728 15507
imp 15508 89
all 15509
imp 15510 89
imp 15511 89
imp 15505 15512
imp 15513 89
* 439 721
s 15515
= 438 15516
imp 15517 89
all 15518
imp 15519 89
* 1 15516
+ 15521 18
= 728 15522
imp 15523 89
all 15524
imp 15525 89
imp 15526 89
imp 15520 15527
imp 15528 89
imp 15514 15529
imp 15499 15530
imp 1232 15531
all 15532
all 15533
all 15534
* 1237 127
s 15536
= 184 15537
imp 15538 89
all 15539
imp 15540 89
* 1 15537
+ 15542 17
= 142 15543
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
imp 15541 15548
imp 15549 89
imp 15550 89
imp 15535 15551
imp 15552 89
imp 15553 89
imp 15484 15554
imp 15555 89
imp 15556 89
imp 15469 15557
imp 15558 89
spec 15451 17 3188
mp 15469 3188 3188
mp 15484 3188 3188
+ 976 1
= 15563 8315
imp 15564 89
all 15565
imp 15566 89
* 770 728
s 15568
= 874 15569
imp 15570 89
all 15571
imp 15572 89
* 1 15569
+ 15574 127
= 899 15575
imp 15576 89
all 15577
imp 15578 89
imp 15579 89
imp 15573 15580
imp 15581 89
* 976 728
s 15583
= 7 15584
imp 15585 89
all 15586
imp 15587 89
* 1 15584
+ 15589 5
= 899 15590
imp 15591 89
all 15592
imp 15593 89
imp 15594 89
imp 15588 15595
imp 15596 89
s 150
+ 15598 1
* 1198 728
s 15600
= 15599 15601
imp 15602 89
all 15603
imp 15604 89
* 1 15601
+ 15606 150
= 899 15607
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
imp 15605 15612
imp 15613 89
imp 15597 15614
imp 15582 15615
imp 15567 15616
+ 1058 1
= 15618 6419
imp 15619 89
all 15620
imp 15621 89
* 772 899
s 15623
= 184 15624
imp 15625 89
all 15626
imp 15627 89
* 1 15624
+ 15629 17
= 932 15630
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
imp 15628 15635
imp 15636 89
* 1058 899
s 15638
= 7 15639
imp 15640 89
all 15641
imp 15642 89
* 1 15639
+ 15644 5
= 932 15645
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
imp 15643 15650
imp 15651 89
* 1059 899
s 15653
= 438 15654
imp 15655 89
all 15656
imp 15657 89
* 1 15654
+ 15659 18
= 932 15660
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
imp 15658 15665
imp 15666 89
imp 15652 15667
imp 15637 15668
imp 15622 15669
all 15670
* 332 932
s 15672
= 184 15673
imp 15674 89
all 15675
imp 15676 89
* 1 15673
+ 15678 17
= 2189 15679
imp 15680 89
all 15681
imp 15682 89
imp 15683 89
imp 15677 15684
imp 15685 89
* 401 932
s 15687
= 7 15688
imp 15689 89
all 15690
imp 15691 89
* 1 15688
+ 15693 5
= 2189 15694
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
imp 15692 15699
imp 15700 89
* 439 932
s 15702
= 438 15703
imp 15704 89
all 15705
imp 15706 89
* 1 15703
+ 15708 18
= 2189 15709
imp 15710 89
all 15711
imp 15712 89
imp 15713 89
imp 15707 15714
imp 15715 89
imp 15701 15716
imp 15686 15717
imp 8508 15718
all 15719
all 15720
spec 15721 17 3188
spec 15671 5 15722
spec 15617 1 15723
= 4750 1668
imp 15725 89
all 15726
imp 15727 89
= 15563 2189
imp 15729 89
all 15730
imp 15731 89
= 15563 5
imp 15733 89
all 15734
imp 15735 89
imp 4767 15736
imp 15732 15737
= 15618 17
imp 15739 89
all 15740
imp 15741 89
= 15618 5
imp 15743 89
all 15744
imp 15745 89
imp 123 15746
imp 15742 15747
all 15748
s 183
spec 140 15750 3188
spec 15749 899 15751
spec 15738 1046 15752
mp 1232 15753 3188
= 2708 1668
imp 15755 89
all 15756
imp 15757 89
= 4750 1268
imp 15759 89
all 15760
imp 15761 89
= 4763 2633
imp 15763 89
all 15764
imp 15765 89
= 3488 5
imp 15767 89
all 15768
imp 15769 89
imp 15770 4767
imp 15766 15771
+ 1716 1
= 15773 17
imp 15774 89
all 15775
imp 15776 89
= 15773 5
imp 15778 89
all 15779
imp 15780 89
imp 123 15781
imp 15777 15782
all 15783
spec 140 899 3188
spec 15784 1045 15785
spec 15772 1046 15786
spec 117 899 3188
mp 15762 15787 15788
imp 15770 15770
imp 3492 15790
= 3572 17
imp 15792 89
all 15793
imp 15794 89
= 3572 5
imp 15796 89
all 15797
imp 15798 89
imp 123 15799
imp 15795 15800
all 15801
spec 140 1045 3188
spec 15802 1045 15803
spec 15791 1046 15804
spec 107 1045 3188
mp 3393 15805 15806
spec 117 1045 3188
mp 15758 15807 15808
mp 15758 15789 15809
mp 15728 15754 15810
mp 1672 15724 15811
mp 15499 15812 3188
mp 15514 15813 3188
intro 15814
intro 15815
intro 15816
gen 15817
gen 15818
gen 15819
mp 15535 3188 15820
mp 15550 15821 3188
intro 15822
mp 15553 15562 15823
intro 15824
mp 15556 15561 15825
intro 15826
mp 15559 15560 15827
intro 15828
mp 15453 15454 15829
intro 15830
mp 2402 3188 15831
imp 7128 15430
all 15833
all 15834
all 15835
= 184 7134
imp 15837 89
all 15838
imp 15839 89
+ 7139 17
= 288 15841
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
imp 15840 15846
imp 15847 89
imp 15848 89
imp 15836 15849
imp 15850 89
imp 15851 89
imp 15407 15852
imp 15853 89
imp 15854 89
imp 15400 15855
imp 15856 89
imp 15857 89
all 15858
imp 15859 89
spec 8595 127 3188
imp 1272 15531
all 15862
all 15863
all 15864
imp 15865 15350
imp 15866 89
imp 15867 89
imp 15484 15868
imp 15869 89
imp 15870 89
imp 15469 15871
imp 15872 89
spec 15858 17 3188
= 15563 2633
imp 15875 89
all 15876
imp 15877 89
imp 15770 15736
imp 15878 15879
spec 15749 1045 15751
spec 15880 1046 15881
mp 1272 15882 3188
mp 15758 15883 15808
mp 1672 15724 15884
mp 15499 15885 3188
mp 15514 15886 3188
intro 15887
intro 15888
intro 15889
gen 15890
gen 15891
gen 15892
mp 15865 3188 15893
mp 15349 15894 3188
intro 15895
mp 15867 15562 15896
intro 15897
mp 15870 15561 15898
intro 15899
mp 15873 15874 15900
intro 15901
mp 15860 15861 15902
intro 15903
mp 8597 3188 15904
* 1677 127
s 15906
= 438 15907
imp 15908 89
all 15909
imp 15910 89
* 1 15907
+ 15912 18
= 142 15913
imp 15914 89
all 15915
imp 15916 89
imp 15917 89
imp 15911 15918
imp 15919 89
= 1613 15907
imp 15921 89
all 15922
imp 15923 89
+ 15912 288
= 142 15925
imp 15926 89
all 15927
imp 15928 89
imp 15929 89
imp 15924 15930
imp 15931 89
* 8324 142
s 15933
= 2158 15934
imp 15935 89
all 15936
imp 15937 89
* 1 15934
+ 15939 721
= 288 15940
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
imp 15938 15945
imp 15946 89
= 7 15934
imp 15948 89
all 15949
imp 15950 89
+ 15939 5
= 288 15952
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
imp 15951 15957
imp 15958 89
imp 15959 5292
imp 15947 15960
* 8432 288
s 15962
= 184 15963
imp 15964 89
all 15965
imp 15966 89
* 1 15963
+ 15968 17
= 721 15969
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
imp 15967 15974
imp 15975 89
= 7 15963
imp 15977 89
all 15978
imp 15979 89
+ 15968 5
= 721 15981
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
imp 15980 15986
imp 15987 89
imp 15988 119
imp 15976 15989
all 15990
= 7 15486
imp 15992 89
all 15993
imp 15994 89
+ 15491 5
= 728 15996
imp 15997 89
all 15998
imp 15999 89
imp 16000 89
imp 15995 16001
imp 16002 89
imp 16003 119
imp 15499 16004
all 16005
all 16006
= 899 826
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
imp 825 16012
imp 16013 89
imp 16014 119
imp 15414 16015
all 16016
all 16017
all 16018
spec 839 127 3188
spec 16019 17 16020
spec 16007 1058 16021
spec 15991 142 16022
spec 15961 8 16023
mp 15932 16024 3188
+ 1277 1
= 16026 1277
imp 16027 89
all 16028
imp 16029 89
+ 1189 1
= 16031 1189
imp 16032 89
all 16033
imp 16034 89
* 967 142
s 16036
= 874 16037
imp 16038 89
all 16039
imp 16040 89
* 1 16037
+ 16042 127
= 288 16043
imp 16044 89
all 16045
imp 16046 89
imp 16047 89
imp 16041 16048
imp 16049 89
* 1189 142
s 16051
= 7 16052
imp 16053 89
all 16054
imp 16055 89
* 1 16052
+ 16057 5
= 288 16058
imp 16059 89
all 16060
imp 16061 89
imp 16062 89
imp 16056 16063
imp 16064 89
= 15599 15934
imp 16066 89
all 16067
imp 16068 89
+ 15939 150
= 288 16070
imp 16071 89
all 16072
imp 16073 89
imp 16074 89
imp 16069 16075
imp 16076 89
imp 16065 16077
imp 16050 16078
imp 16035 16079
+ 1046 1
= 16081 1046
imp 16082 89
all 16083
imp 16084 89
* 1045 288
s 16086
= 184 16087
imp 16088 89
all 16089
imp 16090 89
* 1 16087
+ 16092 17
= 721 16093
imp 16094 89
all 16095
imp 16096 89
imp 16097 89
imp 16091 16098
imp 16099 89
* 1046 288
s 16101
= 7 16102
imp 16103 89
all 16104
imp 16105 89
* 1 16102
+ 16107 5
= 721 16108
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
imp 16106 16113
imp 16114 89
= 438 15963
imp 16116 89
all 16117
imp 16118 89
+ 15968 18
= 721 16120
imp 16121 89
all 16122
imp 16123 89
imp 16124 89
imp 16119 16125
imp 16126 89
imp 16115 16127
imp 16100 16128
imp 16085 16129
all 16130
imp 1672 15531
all 16132
all 16133
spec 16134 288 3188
spec 16131 5 16135
spec 16080 1 16136
spec 107 1058 3188
mp 16030 16137 16138
mp 15550 16139 3188
mp 15349 16140 3188
mp 15920 16025 16141
mp 14926 15905 16142
intro 16143
mp 15281 15832 16144
intro 16145
mp 15284 15393 16146
intro 16147
mp 15391 15392 16148
intro 16149
mp 15381 3188 16150
intro 16151
gen 16152
mp 15351 15368 16153
intro 16154
dne 16155
mp 15334 3188 16156
intro 16157
gen 16158
mp 15307 15321 16159
intro 16160
dne 16161
intro 16162
mp 1213 3188 3188
intro 16164
intro 16165
mp 1215 3188 16166
intro 16167
dne 16168
mp 1213 16163 16169
intro 16170
mp 1197 3188 3188
intro 16172
intro 16173
mp 1215 3188 16174
intro 16175
dne 16176
mp 1197 16171 16177
intro 16178
mp 1216 3188 3188
intro 16180
intro 16181
mp 1218 3188 16182
intro 16183
dne 16184
mp 1216 16179 16185
intro 16186
mp 400 3188 3188
intro 16188
intro 16189
mp 1218 3188 16190
intro 16191
dne 16192
mp 400 16187 16193
intro 16194
mp 1219 3188 3188
intro 16196
intro 16197
mp 1221 3188 16198
intro 16199
dne 16200
mp 1219 16195 16201
intro 16202
mp 383 3188 3188
intro 16204
intro 16205
mp 1221 3188 16206
intro 16207
dne 16208
mp 383 16203 16209
intro 16210
mp 1222 16211 3188
mp 15290 3188 16212
intro 16213
gen 16214
mp 1224 3188 16215
intro 16216
dne 16217
mp 15279 3188 16218
intro 16219
gen 16220
mp 1227 3188 16221
intro 16222
dne 16223
intro 16224
gen 16225
gen 16226
mp 1323 15278 16227
intro 16228
= 5 51
= 17 51
* 384 17
s 16232
= 771 16233
imp 16234 89
all 16235
imp 16236 89
* 1 16233
+ 16238 142
= 127 16239
imp 16240 89
all 16241
imp 16242 89
imp 16243 89
imp 16237 16244
imp 16245 89
= 7 16233
imp 16247 89
all 16248
imp 16249 89
+ 16238 5
= 127 16251
imp 16252 89
all 16253
imp 16254 89
imp 16255 89
imp 16250 16256
imp 16257 89
imp 16258 2536
imp 16246 16259
= 184 15471
imp 16261 89
all 16262
imp 16263 89
+ 15476 17
= 142 16265
imp 16266 89
all 16267
imp 16268 89
imp 16269 89
imp 16264 16270
imp 16271 89
= 7 15471
imp 16273 89
all 16274
imp 16275 89
+ 15476 5
= 142 16277
imp 16278 89
all 16279
imp 16280 89
imp 16281 89
imp 16276 16282
imp 16283 89
imp 16284 119
imp 16272 16285
all 16286
= 721 414
imp 16288 89
all 16289
imp 16290 89
imp 16291 89
imp 412 16292
imp 16293 89
= 721 826
imp 16295 89
all 16296
imp 16297 89
imp 16298 89
imp 825 16299
imp 16300 89
imp 16301 119
imp 16294 16302
all 16303
all 16304
all 16305
spec 839 5 3188
spec 16306 1 16307
spec 837 51 16308
spec 16287 17 16309
spec 16260 51 16310
mp 1170 16311 3188
mp 400 16312 3188
intro 16313
mp 1170 3188 3188
intro 16315
intro 16316
mp 1172 3188 16317
intro 16318
dne 16319
mp 1170 16314 16320
intro 16321
mp 483 3188 3188
intro 16323
intro 16324
mp 1172 3188 16325
intro 16326
dne 16327
mp 483 16322 16328
intro 16329
mp 1173 3188 3188
intro 16331
intro 16332
mp 1175 3188 16333
intro 16334
dne 16335
mp 1173 16330 16336
intro 16337
mp 1175 3188 16190
intro 16339
dne 16340
mp 400 16338 16341
intro 16342
mp 1176 3188 3188
intro 16344
intro 16345
mp 1178 3188 16346
intro 16347
dne 16348
mp 1176 16343 16349
intro 16350
mp 1178 3188 16206
intro 16352
dne 16353
mp 383 16351 16354
intro 16355
mp 1179 16356 3188
mp 16231 3188 16357
intro 16358
gen 16359
mp 1181 3188 16360
intro 16361
dne 16362
mp 16230 3188 16363
intro 16364
gen 16365
mp 1184 3188 16366
intro 16367
dne 16368
intro 16369
gen 16370
mp 1188 16229 16371
intro 16372
* 51 17
s 16374
= 771 16375
imp 16376 89
all 16377
imp 16378 89
* 1 16375
+ 16380 142
= 127 16381
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
imp 16379 16386
imp 16387 89
= 7 16375
imp 16389 89
all 16390
imp 16391 89
+ 16380 5
= 127 16393
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
imp 16392 16398
imp 16399 89
imp 16400 2536
imp 16388 16401
= 184 15456
imp 16403 89
all 16404
imp 16405 89
+ 15461 17
= 142 16407
imp 16408 89
all 16409
imp 16410 89
imp 16411 89
imp 16406 16412
imp 16413 89
= 7 15456
imp 16415 89
all 16416
imp 16417 89
+ 15461 5
= 142 16419
imp 16420 89
all 16421
imp 16422 89
imp 16423 89
imp 16418 16424
imp 16425 89
imp 16426 119
imp 16414 16427
all 16428
spec 837 0 16308
spec 16429 17 16430
spec 16402 0 16431
mp 1141 16432 3188
mp 383 16433 3188
intro 16434
mp 1141 3188 3188
intro 16436
intro 16437
mp 1143 3188 16438
intro 16439
dne 16440
mp 1141 16435 16441
intro 16442
mp 460 3188 3188
intro 16444
intro 16445
mp 1143 3188 16446
intro 16447
dne 16448
mp 460 16443 16449
intro 16450
mp 1144 3188 3188
intro 16452
intro 16453
mp 1146 3188 16454
intro 16455
dne 16456
mp 1144 16451 16457
intro 16458
mp 1146 3188 16190
intro 16460
dne 16461
mp 400 16459 16462
intro 16463
mp 1147 3188 3188
intro 16465
intro 16466
mp 1149 3188 16467
intro 16468
dne 16469
mp 1147 16464 16470
intro 16471
mp 1149 3188 16206
intro 16473
dne 16474
mp 383 16472 16475
intro 16476
mp 1150 16477 3188
mp 1833 3188 16478
intro 16479
gen 16480
mp 1152 3188 16481
intro 16482
dne 16483
mp 1853 3188 16484
intro 16485
gen 16486
mp 1155 3188 16487
intro 16488
dne 16489
intro 16490
gen 16491
mp 1158 16373 16492
intro 16493
imp 1128 1101
all 16495
imp 1156 89
all 16497
imp 16498 89
ind 1128
spec 16497 0 3188
mp 475 16501 3188
intro 16502
mp 16499 16500 16503
spec 1101 1 3188
intro 16505
gen 16506
mp 16496 16504 16507
mp 1129 16494 16508
intro 16509
imp 1228 89
all 16511
imp 16512 89
imp 1101 16513
all 16514
imp 1185 89
all 16516
imp 16517 89
ind 1101
spec 16516 51 3188
mp 498 16520 3188
intro 16521
mp 16518 16519 16522
imp 8113 89
all 16524
imp 16525 89
imp 13140 89
imp 1419 16527
spec 1097 5 3188
spec 16528 1 16529
mp 1006 16530 3188
imp 1707 89
all 16532
imp 16533 89
spec 16532 13 3188
mp 1089 3188 3188
intro 16536
intro 16537
mp 1091 3188 16538
intro 16539
dne 16540
mp 1089 16535 16541
intro 16542
mp 16534 3188 16543
intro 16544
gen 16545
mp 1094 16531 16546
intro 16547
dne 16548
mp 16526 3188 16549
intro 16550
gen 16551
mp 1100 3188 16552
intro 16553
dne 16554
intro 16555
gen 16556
mp 16515 16523 16557
mp 1102 16510 16558
intro 16559
= 13179 1679
imp 16561 89
all 16562
imp 16563 89
+ 1684 11760
= 17 16565
imp 16566 89
all 16567
imp 16568 89
imp 16569 89
imp 16564 16570
imp 16571 89
imp 16572 89
imp 1676 16573
imp 16574 89
imp 16575 89
imp 400 16576
imp 16577 89
imp 16578 89
imp 383 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
imp 8168 16588
imp 16589 89
imp 16590 89
all 16591
imp 16592 89
+ 12022 1
= 16594 8326
imp 16595 89
all 16596
imp 16597 89
+ 8331 11899
= 17 16599
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
imp 16598 16604
imp 16605 89
imp 16606 89
imp 8323 16607
imp 16608 89
imp 16609 89
imp 400 16610
imp 16611 89
imp 16612 89
imp 383 16613
imp 16614 89
imp 16615 89
all 16616
imp 16617 89
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
imp 2429 16622
imp 16623 89
imp 16624 89
all 16625
imp 16626 89
+ 127 728
s 16628
+ 16629 1
= 16630 8434
imp 16631 89
all 16632
imp 16633 89
+ 8439 16628
= 17 16635
imp 16636 89
all 16637
imp 16638 89
imp 16639 89
imp 16634 16640
imp 16641 89
imp 16642 89
imp 8431 16643
imp 16644 89
imp 16645 89
imp 400 16646
imp 16647 89
imp 16648 89
imp 383 16649
imp 16650 89
imp 16651 89
all 16652
imp 16653 89
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
imp 5200 16658
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
spec 16661 1 3188
= 142 376
imp 16665 89
all 16666
imp 16667 89
imp 16668 89
imp 374 16669
imp 16670 89
= 142 393
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
imp 391 16676
imp 16677 89
= 728 414
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
imp 412 16683
imp 16684 89
= 728 429
imp 16686 89
all 16687
imp 16688 89
imp 16689 89
imp 427 16690
imp 16691 89
= 728 447
imp 16693 89
all 16694
imp 16695 89
imp 16696 89
imp 445 16697
imp 16698 89
imp 16692 16699
imp 16685 16700
imp 1232 16701
all 16702
all 16703
all 16704
= 184 1239
imp 16706 89
all 16707
imp 16708 89
+ 1244 17
= 142 16710
imp 16711 89
all 16712
imp 16713 89
imp 16714 89
imp 16709 16715
imp 16716 89
imp 16717 89
imp 16705 16718
imp 16719 89
imp 16720 89
imp 16678 16721
imp 16722 89
imp 16723 89
imp 16671 16724
imp 16725 89
imp 16726 89
all 16727
imp 16728 89
spec 2427 17 3188
= 246 16375
imp 16731 89
all 16732
imp 16733 89
+ 16380 0
= 127 16735
imp 16736 89
all 16737
imp 16738 89
imp 16739 89
imp 16734 16740
imp 16741 89
= 385 16233
imp 16743 89
all 16744
imp 16745 89
+ 16238 51
= 127 16747
imp 16748 89
all 16749
imp 16750 89
imp 16751 89
imp 16746 16752
imp 16753 89
= 184 620
imp 16755 89
all 16756
imp 16757 89
* 1 620
+ 16759 17
= 721 16760
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
imp 16758 16765
imp 16766 89
* 401 288
s 16768
= 7 16769
imp 16770 89
all 16771
imp 16772 89
* 1 16769
+ 16774 5
= 721 16775
imp 16776 89
all 16777
imp 16778 89
imp 16779 89
imp 16773 16780
imp 16781 89
* 439 288
s 16783
= 438 16784
imp 16785 89
all 16786
imp 16787 89
* 1 16784
+ 16789 18
= 721 16790
imp 16791 89
all 16792
imp 16793 89
imp 16794 89
imp 16788 16795
imp 16796 89
imp 16782 16797
imp 16767 16798
imp 1010 16799
all 16800
all 16801
all 16802
imp 16803 15306
imp 16804 89
imp 16805 89
imp 16754 16806
imp 16807 89
imp 16808 89
imp 16742 16809
imp 16810 89
spec 16727 5 3188
mp 16742 3188 3188
mp 16754 3188 3188
= 15563 1268
imp 16815 89
all 16816
imp 16817 89
* 770 721
s 16819
= 874 16820
imp 16821 89
all 16822
imp 16823 89
* 1 16820
+ 16825 127
= 728 16826
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
imp 16824 16831
imp 16832 89
* 976 721
s 16834
= 7 16835
imp 16836 89
all 16837
imp 16838 89
* 1 16835
+ 16840 5
= 728 16841
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
imp 16839 16846
imp 16847 89
* 1198 721
s 16849
= 15599 16850
imp 16851 89
all 16852
imp 16853 89
* 1 16850
+ 16855 150
= 728 16856
imp 16857 89
all 16858
imp 16859 89
imp 16860 89
imp 16854 16861
imp 16862 89
imp 16848 16863
imp 16833 16864
imp 16818 16865
= 15618 2633
imp 16867 89
all 16868
imp 16869 89
* 772 728
s 16871
= 184 16872
imp 16873 89
all 16874
imp 16875 89
* 1 16872
+ 16877 17
= 899 16878
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
imp 16876 16883
imp 16884 89
* 1058 728
s 16886
= 7 16887
imp 16888 89
all 16889
imp 16890 89
* 1 16887
+ 16892 5
= 899 16893
imp 16894 89
all 16895
imp 16896 89
imp 16897 89
imp 16891 16898
imp 16899 89
* 1059 728
s 16901
= 438 16902
imp 16903 89
all 16904
imp 16905 89
* 1 16902
+ 16907 18
= 899 16908
imp 16909 89
all 16910
imp 16911 89
imp 16912 89
imp 16906 16913
imp 16914 89
imp 16900 16915
imp 16885 16916
imp 16870 16917
all 16918
s 6207
= 184 16920
imp 16921 89
all 16922
imp 16923 89
* 1 16920
+ 16925 17
= 932 16926
imp 16927 89
all 16928
imp 16929 89
imp 16930 89
imp 16924 16931
imp 16932 89
* 401 899
s 16934
= 7 16935
imp 16936 89
all 16937
imp 16938 89
* 1 16935
+ 16940 5
= 932 16941
imp 16942 89
all 16943
imp 16944 89
imp 16945 89
imp 16939 16946
imp 16947 89
* 439 899
s 16949
= 438 16950
imp 16951 89
all 16952
imp 16953 89
* 1 16950
+ 16955 18
= 932 16956
imp 16957 89
all 16958
imp 16959 89
imp 16960 89
imp 16954 16961
imp 16962 89
imp 16948 16963
imp 16933 16964
imp 8389 16965
all 16966
all 16967
spec 16968 17 3188
spec 16919 5 16969
spec 16866 1 16970
= 4970 1045
imp 16972 89
all 16973
imp 16974 89
= 15563 932
imp 16976 89
all 16977
imp 16978 89
= 4750 5
imp 16980 89
all 16981
imp 16982 89
imp 16983 15736
imp 16979 16984
spec 15749 728 15751
spec 16985 967 16986
mp 1010 16987 3188
spec 117 728 3188
mp 16975 16988 16989
mp 1358 16971 16990
mp 16767 16991 3188
mp 16782 16992 3188
intro 16993
intro 16994
intro 16995
gen 16996
gen 16997
gen 16998
mp 16803 3188 16999
mp 15305 17000 3188
intro 17001
mp 16805 16814 17002
intro 17003
mp 16808 16813 17004
intro 17005
mp 16811 16812 17006
intro 17007
mp 16729 16730 17008
intro 17009
mp 2429 3188 17010
= 184 1668
imp 17012 89
all 17013
imp 17014 89
imp 737 522
imp 17015 17016
all 17017
all 17018
imp 17019 89
imp 16606 17020
imp 17021 89
imp 17022 89
all 17023
imp 17024 89
imp 17025 89
all 17026
= 184 8315
imp 17028 89
all 17029
imp 17030 89
imp 17031 909
all 17032
all 17033
imp 17034 89
imp 8447 17035
imp 17036 89
imp 17037 89
all 17038
imp 17039 89
imp 17040 89
all 17041
imp 17042 89
imp 941 522
imp 892 17044
all 17045
all 17046
imp 17047 89
imp 888 17048
imp 17049 89
imp 17050 89
all 17051
imp 17052 89
imp 17053 89
all 17054
imp 17055 89
all 17056
= 2189 901
imp 17058 89
all 17059
imp 17060 89
imp 17061 89
imp 898 17062
imp 17063 89
imp 17064 522
imp 892 17065
all 17066
all 17067
imp 17068 89
imp 888 17069
imp 17070 89
imp 17071 89
all 17072
imp 17073 89
imp 17074 89
all 17075
imp 17076 89
all 17077
all 17078
spec 924 17 3188
spec 17079 5 17080
spec 17057 976 17081
spec 17043 6293 17082
s 11907
+ 17084 1
= 17085 8434
imp 17086 89
all 17087
imp 17088 89
+ 8439 11907
= 17 17090
imp 17091 89
all 17092
imp 17093 89
imp 17094 89
imp 17089 17095
imp 17096 89
imp 17097 89
imp 8431 17098
imp 17099 89
imp 17100 89
imp 400 17101
imp 17102 89
imp 17103 89
imp 383 17104
imp 17105 89
imp 17106 89
all 17107
imp 17108 89
imp 17109 89
all 17110
imp 17111 89
+ 288 899
s 17113
+ 17114 1
= 17115 8515
imp 17116 89
all 17117
imp 17118 89
+ 8520 17113
= 17 17120
imp 17121 89
all 17122
imp 17123 89
imp 17124 89
imp 17119 17125
imp 17126 89
imp 17127 89
imp 8512 17128
imp 17129 89
imp 17130 89
imp 400 17131
imp 17132 89
imp 17133 89
imp 383 17134
imp 17135 89
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
all 17140
imp 17141 89
= 127 376
imp 17143 89
all 17144
imp 17145 89
imp 17146 89
imp 374 17147
imp 17148 89
= 127 393
imp 17150 89
all 17151
imp 17152 89
imp 17153 89
imp 391 17154
imp 17155 89
= 721 429
imp 17157 89
all 17158
imp 17159 89
imp 17160 89
imp 427 17161
imp 17162 89
= 721 447
imp 17164 89
all 17165
imp 17166 89
imp 17167 89
imp 445 17168
imp 17169 89
imp 17163 17170
imp 16294 17171
imp 8427 17172
all 17173
all 17174
all 17175
= 127 17090
imp 17177 89
all 17178
imp 17179 89
imp 17180 89
imp 17089 17181
imp 17182 89
imp 17183 89
imp 17176 17184
imp 17185 89
imp 17186 89
imp 17156 17187
imp 17188 89
imp 17189 89
imp 17149 17190
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
spec 17140 5 3188
spec 17193 1 3188
* 51 142
s 17198
= 246 17199
imp 17200 89
all 17201
imp 17202 89
* 1 17199
+ 17204 0
= 288 17205
imp 17206 89
all 17207
imp 17208 89
imp 17209 89
imp 17203 17210
imp 17211 89
= 246 1189
imp 17213 89
all 17214
imp 17215 89
= 246 1046
imp 17217 89
all 17218
imp 17219 89
* 51 288
s 17221
= 7 17222
imp 17223 89
all 17224
imp 17225 89
* 1 17222
+ 17227 5
= 721 17228
imp 17229 89
all 17230
imp 17231 89
imp 17232 89
imp 17226 17233
imp 17234 89
imp 17235 16400
imp 17220 17236
spec 17018 0 3188
spec 17237 0 17238
spec 330 1237 3188
mp 17216 17239 17240
mp 17212 17241 3188
mp 383 3188 17242
* 384 142
s 17244
= 385 17245
imp 17246 89
all 17247
imp 17248 89
* 1 17245
+ 17250 51
= 288 17251
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
imp 17249 17256
imp 17257 89
= 385 1189
imp 17259 89
all 17260
imp 17261 89
= 385 1046
imp 17263 89
all 17264
imp 17265 89
* 384 288
s 17267
= 7 17268
imp 17269 89
all 17270
imp 17271 89
* 1 17268
+ 17273 5
= 721 17274
imp 17275 89
all 17276
imp 17277 89
imp 17278 89
imp 17272 17279
imp 17280 89
imp 17281 16258
imp 17266 17282
spec 17018 51 3188
spec 17283 51 17284
= 246 967
imp 17286 89
all 17287
imp 17288 89
= 385 6
imp 17290 89
all 17291
imp 17292 89
imp 250 17293
spec 190 51 3188
spec 17294 1237 17295
spec 330 721 3188
mp 17289 17296 17297
mp 17262 17285 17298
mp 17258 17299 3188
mp 400 3188 17300
= 17 932
imp 17302 89
* 439 728
s 17304
= 438 17305
imp 17306 89
all 17307
imp 17308 89
* 1 17305
+ 17310 18
= 899 17311
imp 17312 89
all 17313
imp 17314 89
imp 17315 89
imp 17309 17316
imp 17317 89
+ 439 1
= 17319 8315
imp 17320 89
all 17321
imp 17322 89
+ 1198 1
= 17324 6419
imp 17325 89
all 17326
imp 17327 89
* 1198 899
s 17329
= 7 17330
imp 17331 89
all 17332
imp 17333 89
* 1 17330
+ 17335 5
= 932 17336
imp 17337 89
all 17338
imp 17339 89
imp 17340 89
imp 17334 17341
imp 17342 89
* 1198 288
s 17344
= 7 17345
imp 17346 89
all 17347
imp 17348 89
* 1 17345
+ 17350 5
= 721 17351
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
imp 17349 17356
imp 17357 89
imp 17343 17358
imp 17328 17359
= 184 7352
imp 17361 89
all 17362
imp 17363 89
* 183 932
s 17365
= 7 17366
imp 17367 89
all 17368
imp 17369 89
* 1 17366
+ 17371 5
= 2189 17372
imp 17373 89
all 17374
imp 17375 89
imp 17376 89
imp 17370 17377
imp 17378 89
imp 17379 737
imp 17364 17380
all 17381
spec 17382 15750 3188
spec 17360 8 17383
= 17324 6
imp 17385 89
all 17386
imp 17387 89
imp 15736 17388
spec 190 15750 3188
spec 17389 1268 17390
mp 7128 17391 3188
mp 17323 17384 17392
* 401 728
s 17394
= 7 17395
imp 17396 89
all 17397
imp 17398 89
* 1 17395
+ 17400 5
= 899 17401
imp 17402 89
all 17403
imp 17404 89
imp 17405 89
imp 17399 17406
imp 17407 89
* 332 728
s 17409
= 184 17410
imp 17411 89
all 17412
imp 17413 89
* 1 17410
+ 17415 17
= 899 17416
imp 17417 89
all 17418
imp 17419 89
imp 17420 89
imp 17414 17421
imp 17422 89
= 15563 2709
imp 17424 89
all 17425
imp 17426 89
* 770 899
s 17428
= 874 17429
imp 17430 89
all 17431
imp 17432 89
* 1 17429
+ 17434 127
= 932 17435
imp 17436 89
all 17437
imp 17438 89
imp 17439 89
imp 17433 17440
imp 17441 89
* 976 899
s 17443
= 7 17444
imp 17445 89
all 17446
imp 17447 89
* 1 17444
+ 17449 5
= 932 17450
imp 17451 89
all 17452
imp 17453 89
imp 17454 89
imp 17448 17455
imp 17456 89
= 15599 17330
imp 17458 89
all 17459
imp 17460 89
+ 17335 150
= 932 17462
imp 17463 89
all 17464
imp 17465 89
imp 17466 89
imp 17461 17467
imp 17468 89
imp 17457 17469
imp 17442 17470
imp 17427 17471
= 15618 2839
imp 17473 89
all 17474
imp 17475 89
* 772 932
s 17477
= 184 17478
imp 17479 89
all 17480
imp 17481 89
* 1 17478
+ 17483 17
= 2189 17484
imp 17485 89
all 17486
imp 17487 89
imp 17488 89
imp 17482 17489
imp 17490 89
* 1058 932
s 17492
= 7 17493
imp 17494 89
all 17495
imp 17496 89
* 1 17493
+ 17498 5
= 2189 17499
imp 17500 89
all 17501
imp 17502 89
imp 17503 89
imp 17497 17504
imp 17505 89
* 1059 932
s 17507
= 438 17508
imp 17509 89
all 17510
imp 17511 89
* 1 17508
+ 17513 18
= 2189 17514
imp 17515 89
all 17516
imp 17517 89
imp 17518 89
imp 17512 17519
imp 17520 89
imp 17506 17521
imp 17491 17522
imp 17476 17523
all 17524
* 332 2189
s 17526
= 184 17527
imp 17528 89
all 17529
imp 17530 89
* 1 17527
+ 17532 17
= 1716 17533
imp 17534 89
all 17535
imp 17536 89
imp 17537 89
imp 17531 17538
imp 17539 89
* 401 2189
s 17541
= 7 17542
imp 17543 89
all 17544
imp 17545 89
* 1 17542
+ 17547 5
= 1716 17548
imp 17549 89
all 17550
imp 17551 89
imp 17552 89
imp 17546 17553
imp 17554 89
* 439 2189
s 17556
= 438 17557
imp 17558 89
all 17559
imp 17560 89
* 1 17557
+ 17562 18
= 1716 17563
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
imp 17561 17568
imp 17569 89
imp 17555 17570
imp 17540 17571
imp 14968 17572
all 17573
all 17574
spec 17575 17 3188
spec 17525 5 17576
spec 17472 1 17577
mp 7128 17578 3188
= 874 8315
imp 17580 89
all 17581
imp 17582 89
all 17382
= 184 7493
imp 17585 89
all 17586
imp 17587 89
* 183 2189
s 17589
= 7 17590
imp 17591 89
all 17592
imp 17593 89
* 1 17590
+ 17595 5
= 1716 17596
imp 17597 89
all 17598
imp 17599 89
imp 17600 89
imp 17594 17601
imp 17602 89
imp 17603 908
imp 17588 17604
all 17605
all 17606
= 771 6419
imp 17608 89
all 17609
imp 17610 89
* 770 288
s 17612
= 7 17613
imp 17614 89
all 17615
imp 17616 89
* 1 17613
+ 17618 5
= 721 17619
imp 17620 89
all 17621
imp 17622 89
imp 17623 89
imp 17617 17624
imp 17625 89
= 7 17429
imp 17627 89
all 17628
imp 17629 89
+ 17434 5
= 932 17631
imp 17632 89
all 17633
imp 17634 89
imp 17635 89
imp 17630 17636
imp 17637 89
imp 17626 17638
imp 17611 17639
imp 17607 17640
s 3058
= 184 17642
imp 17643 89
all 17644
imp 17645 89
* 183 1716
s 17647
= 7 17648
imp 17649 89
all 17650
imp 17651 89
* 1 17648
+ 17653 5
= 2287 17654
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
imp 17652 17659
imp 17660 89
imp 17661 941
imp 17646 17662
all 17663
all 17664
imp 737 17379
imp 17364 17666
imp 17665 17667
all 17668
* 183 2287
s 17670
= 7 17671
imp 17672 89
all 17673
imp 17674 89
* 1 17671
+ 17676 5
= 2623 17677
imp 17678 89
all 17679
imp 17680 89
imp 17681 89
imp 17675 17682
imp 17683 89
imp 17684 17379
imp 720 17685
all 17686
all 17687
imp 908 17603
imp 949 17689
imp 17688 17690
all 17691
all 17692
* 183 2623
s 17694
= 7 17695
imp 17696 89
all 17697
imp 17698 89
* 1 17695
+ 17700 5
= 2699 17701
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
imp 17699 17706
imp 17707 89
= 1716 730
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
imp 727 17713
imp 17714 89
imp 17708 17715
imp 720 17716
all 17717
all 17718
= 932 852
imp 17720 89
all 17721
imp 17722 89
imp 17723 89
imp 850 17724
imp 17725 89
imp 17726 17661
imp 949 17727
imp 17719 17728
all 17729
all 17730
all 17731
* 183 2699
s 17733
= 7 17734
imp 17735 89
all 17736
imp 17737 89
* 1 17734
+ 17739 5
= 2830 17740
imp 17741 89
all 17742
imp 17743 89
imp 17744 89
imp 17738 17745
imp 17746 89
imp 17747 737
imp 720 17748
all 17749
all 17750
imp 956 17684
imp 949 17752
imp 17751 17753
all 17754
all 17755
all 17756
all 17757
= 2954 934
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
imp 931 17763
imp 17764 89
imp 17765 737
imp 720 17766
all 17767
all 17768
= 2699 730
imp 17770 89
all 17771
imp 17772 89
imp 17773 89
imp 727 17774
imp 17775 89
imp 956 17776
imp 949 17777
imp 17769 17778
all 17779
all 17780
all 17781
all 17782
all 17783
spec 965 728 3188
spec 17784 721 17785
spec 17758 142 17786
spec 17732 127 17787
spec 17693 1668 17788
spec 17669 17 17789
spec 17641 5 17790
mp 17584 17791 3188
= 874 401
imp 17793 89
all 17794
imp 17795 89
= 771 976
imp 17797 89
all 17798
imp 17799 89
imp 15736 4781
imp 17800 17801
= 1613 17
imp 17803 89
all 17804
imp 17805 89
imp 123 10750
imp 17806 17807
all 17808
spec 140 183 3188
spec 17809 15750 17810
spec 17802 1668 17811
spec 117 183 3188
mp 17796 17812 17813
mp 8319 17814 3188
mp 17583 17792 17815
mp 421 17816 3188
mp 17423 17579 17817
= 15563 6419
imp 17819 89
all 17820
imp 17821 89
* 976 288
s 17823
= 7 17824
imp 17825 89
all 17826
imp 17827 89
* 1 17824
+ 17829 5
= 721 17830
imp 17831 89
all 17832
imp 17833 89
imp 17834 89
imp 17828 17835
imp 17836 89
imp 17837 17457
imp 17822 17838
imp 17607 17839
spec 17669 183 17789
spec 17840 1 17841
mp 17584 17842 3188
mp 8319 17843 3188
mp 436 17844 3188
mp 17408 17818 17845
mp 17318 17393 17846
intro 17847
= 15563 6
imp 17849 89
all 17850
imp 17851 89
imp 4781 17852
spec 190 183 3188
spec 17853 932 17854
= 128 2189
imp 17856 89
all 17857
imp 17858 89
imp 10350 4781
imp 844 17860
spec 225 17 3188
spec 17861 932 17862
= 874 2633
imp 17864 89
all 17865
imp 17866 89
imp 10538 844
spec 560 17 3188
spec 17868 932 17869
imp 17852 4781
spec 560 183 3188
spec 17871 1268 17872
mp 8319 17873 3188
mp 17867 17870 17874
mp 17859 17863 17875
mp 17303 17876 3188
mp 4762 17855 17877
mp 7128 17848 17878
mp 454 3188 17879
intro 17880
s 11343
+ 17882 1
s 6
s 17884
* 17885 288
s 17886
= 17883 17887
imp 17888 89
all 17889
imp 17890 89
* 1 17887
+ 17892 11343
= 721 17893
imp 17894 89
all 17895
imp 17896 89
imp 17897 89
imp 17891 17898
imp 17899 89
subst 1834 17 932 3188 8006
s 14361
+ 17902 1
s 6419
* 17904 288
s 17905
= 17903 17906
imp 17907 89
all 17908
imp 17909 89
* 1 17906
+ 17911 14361
= 721 17912
imp 17913 89
all 17914
imp 17915 89
imp 17916 89
imp 17910 17917
imp 17918 89
* 2633 142
s 17920
= 184 17921
imp 17922 89
all 17923
imp 17924 89
* 1 17921
+ 17926 17
= 288 17927
imp 17928 89
all 17929
imp 17930 89
imp 17931 89
imp 17925 17932
imp 17933 89
= 2158 17921
imp 17935 89
all 17936
imp 17937 89
+ 17926 721
= 288 17939
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
imp 17938 17944
imp 17945 89
* 2709 288
s 17947
= 2557 17948
imp 17949 89
all 17950
imp 17951 89
* 1 17948
+ 17953 728
= 721 17954
imp 17955 89
all 17956
imp 17957 89
imp 17958 89
imp 17952 17959
imp 17960 89
= 7 17948
imp 17962 89
all 17963
imp 17964 89
+ 17953 5
= 721 17966
imp 17967 89
all 17968
imp 17969 89
imp 17970 89
imp 17965 17971
imp 17972 89
imp 17973 15020
imp 17961 17974
* 2839 721
s 17976
= 184 17977
imp 17978 89
all 17979
imp 17980 89
* 1 17977
+ 17982 17
= 728 17983
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
imp 17981 17988
imp 17989 89
= 7 17977
imp 17991 89
all 17992
imp 17993 89
+ 17982 5
= 728 17995
imp 17996 89
all 17997
imp 17998 89
imp 17999 89
imp 17994 18000
imp 18001 89
imp 18002 119
imp 17990 18003
all 18004
= 7 17410
imp 18006 89
all 18007
imp 18008 89
+ 17415 5
= 899 18010
imp 18011 89
all 18012
imp 18013 89
imp 18014 89
imp 18009 18015
imp 18016 89
imp 18017 119
imp 17423 18018
all 18019
all 18020
= 932 414
imp 18022 89
all 18023
imp 18024 89
imp 18025 89
imp 412 18026
imp 18027 89
= 932 826
imp 18029 89
all 18030
imp 18031 89
imp 18032 89
imp 825 18033
imp 18034 89
imp 18035 119
imp 18028 18036
all 18037
all 18038
all 18039
spec 839 142 3188
spec 18040 127 18041
spec 18021 932 18042
spec 18005 288 18043
spec 17975 5 18044
* 2633 728
s 18046
= 2158 18047
imp 18048 89
all 18049
imp 18050 89
* 1 18047
+ 18052 721
= 899 18053
imp 18054 89
all 18055
imp 18056 89
imp 18057 89
imp 18051 18058
imp 18059 89
= 3488 8315
imp 18061 89
all 18062
imp 18063 89
= 3572 6419
imp 18065 89
all 18066
imp 18067 89
* 2709 899
s 18069
= 7 18070
imp 18071 89
all 18072
imp 18073 89
* 1 18070
+ 18075 5
= 932 18076
imp 18077 89
all 18078
imp 18079 89
imp 18080 89
imp 18074 18081
imp 18082 89
imp 18083 17973
imp 18068 18084
spec 17382 932 3188
spec 18085 288 18086
imp 15799 15799
imp 3576 18088
= 3629 17
imp 18090 89
all 18091
imp 18092 89
= 3629 5
imp 18094 89
all 18095
imp 18096 89
imp 123 18097
imp 18093 18098
all 18099
spec 140 1268 3188
spec 18100 1268 18101
spec 18089 1668 18102
spec 107 1268 3188
mp 3492 18103 18104
spec 117 1268 3188
mp 18064 18105 18106
mp 18064 18087 18107
mp 18060 18108 3188
mp 17946 18045 18109
s 10641
= 874 18111
imp 18112 89
all 18113
imp 18114 89
* 1 18111
+ 18116 127
= 721 18117
imp 18118 89
all 18119
imp 18120 89
imp 18121 89
imp 18115 18122
imp 18123 89
subst 18124 17 932 3188 3188
mp 17934 18110 18125
+ 728 5
s 18127
+ 18128 1
= 18129 17906
imp 18130 89
all 18131
imp 18132 89
+ 17911 18127
= 721 18134
imp 18135 89
all 18136
imp 18137 89
imp 18138 89
imp 18133 18139
imp 18140 89
* 8315 142
s 18142
= 7 18143
imp 18144 89
all 18145
imp 18146 89
* 1 18143
+ 18148 5
= 288 18149
imp 18150 89
all 18151
imp 18152 89
imp 18153 89
imp 18147 18154
imp 18155 89
= 2708 18143
imp 18157 89
all 18158
imp 18159 89
+ 18148 932
= 288 18161
imp 18162 89
all 18163
imp 18164 89
imp 18165 89
imp 18160 18166
imp 18167 89
* 6419 288
s 18169
= 3488 18170
imp 18171 89
all 18172
imp 18173 89
* 1 18170
+ 18175 2189
= 721 18176
imp 18177 89
all 18178
imp 18179 89
imp 18180 89
imp 18174 18181
imp 18182 89
= 7 18170
imp 18184 89
all 18185
imp 18186 89
+ 18175 5
= 721 18188
imp 18189 89
all 18190
imp 18191 89
imp 18192 89
imp 18187 18193
imp 18194 89
= 932 1
imp 18195 18196
imp 18183 18197
* 7352 721
s 18199
= 184 18200
imp 18201 89
all 18202
imp 18203 89
* 1 18200
+ 18205 17
= 728 18206
imp 18207 89
all 18208
imp 18209 89
imp 18210 89
imp 18204 18211
imp 18212 89
= 7 18200
imp 18214 89
all 18215
imp 18216 89
+ 18205 5
= 728 18218
imp 18219 89
all 18220
imp 18221 89
imp 18222 89
imp 18217 18223
imp 18224 89
imp 18225 119
imp 18213 18226
all 18227
spec 18021 1268 18042
spec 18228 899 18229
spec 18198 1 18230
* 8315 728
s 18232
= 2708 18233
imp 18234 89
all 18235
imp 18236 89
* 1 18233
+ 18238 932
= 899 18239
imp 18240 89
all 18241
imp 18242 89
imp 18243 89
imp 18237 18244
imp 18245 89
+ 8315 1
= 18247 8315
imp 18248 89
all 18249
imp 18250 89
+ 6419 1
= 18252 6419
imp 18253 89
all 18254
imp 18255 89
* 6419 899
s 18257
= 7 18258
imp 18259 89
all 18260
imp 18261 89
* 1 18258
+ 18263 5
= 932 18264
imp 18265 89
all 18266
imp 18267 89
imp 18268 89
imp 18262 18269
imp 18270 89
imp 18271 18195
imp 18256 18272
spec 17382 1268 3188
spec 18273 899 18274
spec 107 1668 3188
mp 18251 18275 18276
mp 18246 18277 3188
mp 18168 18231 18278
* 17884 288
s 18280
= 184 18281
imp 18282 89
all 18283
imp 18284 89
* 1 18281
+ 18286 17
= 721 18287
imp 18288 89
all 18289
imp 18290 89
imp 18291 89
imp 18285 18292
imp 18293 89
subst 18294 17 932 3188 3188
mp 18156 18279 18295
subst 18141 899 1 18296 3188
subst 17919 288 5 18126 18297
subst 17900 932 17 17901 18298
mp 454 3188 18299
intro 18300
mp 17303 17881 18301
intro 18302
dne 18303
intro 18304
intro 18305
intro 18306
gen 18307
gen 18308
gen 18309
mp 8323 3188 18310
mp 16606 18311 3188
intro 18312
mp 16609 17301 18313
intro 18314
mp 16612 17243 18315
intro 18316
mp 16615 17197 18317
intro 18318
mp 17195 17196 18319
intro 18320
intro 18321
mp 17019 3188 3188
intro 18323
intro 18324
mp 17021 3188 18325
intro 18326
dne 18327
mp 17019 18322 18328
intro 18329
mp 16606 3188 3188
intro 18331
intro 18332
mp 17021 3188 18333
intro 18334
dne 18335
mp 16606 18330 18336
intro 18337
mp 17022 18338 3188
mp 17142 3188 18339
intro 18340
gen 18341
mp 17024 3188 18342
intro 18343
dne 18344
mp 17112 3188 18345
intro 18346
gen 18347
mp 17027 17083 18348
intro 18349
dne 18350
mp 16621 17011 18351
intro 18352
mp 16624 16664 18353
intro 18354
mp 16663 3188 18355
intro 18356
gen 18357
mp 15307 15321 18358
intro 18359
dne 18360
intro 18361
mp 991 3188 3188
intro 18363
intro 18364
mp 993 3188 18365
intro 18366
dne 18367
mp 991 18362 18368
intro 18369
mp 975 3188 3188
intro 18371
intro 18372
mp 993 3188 18373
intro 18374
dne 18375
mp 975 18370 18376
intro 18377
mp 994 3188 3188
intro 18379
intro 18380
mp 996 3188 18381
intro 18382
dne 18383
mp 994 18378 18384
intro 18385
mp 996 3188 16190
intro 18387
dne 18388
mp 400 18386 18389
intro 18390
mp 997 3188 3188
intro 18392
intro 18393
mp 999 3188 18394
intro 18395
dne 18396
mp 997 18391 18397
intro 18398
mp 999 3188 16206
intro 18400
dne 18401
mp 383 18399 18402
intro 18403
mp 1000 18404 3188
mp 16627 3188 18405
intro 18406
gen 18407
mp 1002 3188 18408
intro 18409
dne 18410
mp 16593 3188 18411
intro 18412
gen 18413
mp 1005 3188 18414
intro 18415
dne 18416
intro 18417
gen 18418
gen 18419
mp 1098 16560 18420
intro 18421
imp 18017 89
all 18423
imp 941 89
all 18425
imp 18426 89
= 2189 515
imp 18428 89
all 18429
imp 18430 89
imp 18431 89
imp 504 18432
imp 18433 89
imp 18434 89
all 18435
imp 18436 89
all 18437
spec 532 721 3188
spec 18438 288 18439
spec 18427 5 18440
= 7 620
imp 18442 89
all 18443
imp 18444 89
+ 16759 5
= 721 18446
imp 18447 89
all 18448
imp 18449 89
imp 18450 89
imp 18445 18451
imp 18452 89
= 184 16820
imp 18454 89
all 18455
imp 18456 89
+ 16825 17
= 728 18458
imp 18459 89
all 18460
imp 18461 89
imp 18462 89
imp 18457 18463
imp 18464 89
= 7 16820
imp 18466 89
all 18467
imp 18468 89
+ 16825 5
= 728 18470
imp 18471 89
all 18472
imp 18473 89
imp 18474 89
imp 18469 18475
imp 18476 89
imp 18477 119
imp 18465 18478
= 7 16872
imp 18480 89
all 18481
imp 18482 89
+ 16877 5
= 899 18484
imp 18485 89
all 18486
imp 18487 89
imp 18488 89
imp 18483 18489
imp 18490 89
imp 18491 119
imp 16885 18492
all 18493
= 7 16920
imp 18495 89
all 18496
imp 18497 89
+ 16925 5
= 932 18499
imp 18500 89
all 18501
imp 18502 89
imp 18503 89
imp 18498 18504
imp 18505 89
imp 18506 119
imp 16933 18507
all 18508
all 18509
= 2189 414
imp 18511 89
all 18512
imp 18513 89
imp 18514 89
imp 412 18515
imp 18516 89
= 2189 826
imp 18518 89
all 18519
imp 18520 89
imp 18521 89
imp 825 18522
imp 18523 89
imp 18524 119
imp 18517 18525
all 18526
all 18527
all 18528
spec 839 288 3188
spec 18529 142 18530
spec 18510 17 18531
spec 18494 1 18532
spec 18479 5 18533
= 874 142
imp 18535 89
all 18536
imp 18537 89
= 771 288
imp 18539 89
all 18540
imp 18541 89
imp 17638 18477
imp 18542 18543
imp 17379 908
imp 892 18545
all 18546
spec 18547 17 3188
spec 18544 1 18548
mp 18538 18549 3188
mp 18017 18550 3188
mp 18453 18534 18551
mp 16767 18552 3188
subst 17638 1 5 18553 3188
mp 17423 3188 18554
intro 18555
gen 18556
mp 18424 18441 18557
intro 18558
dne 18559
intro 18560
intro 18561
intro 18562
gen 18563
gen 18564
gen 18565
gen 18566
gen 18567
gen 18568
gen 18569
mp 966 18422 18570
intro 18571
imp 604 275
imp 250 18573
all 18574
+ 288 17
+ 18576 1
= 18577 5
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
imp 18575 18582
imp 18583 89
imp 18584 89
imp 250 18585
imp 18586 89
imp 18587 89
all 18588
+ 11890 1
= 18590 5
imp 18591 89
all 18592
imp 18593 89
imp 18594 89
imp 568 18595
imp 18596 89
imp 18597 89
imp 250 18598
imp 18599 89
imp 18600 89
all 18601
imp 18602 89
spec 578 128 3188
spec 18603 5 18604
imp 9841 17044
all 18606
all 18607
imp 18608 89
imp 1335 18609
imp 18610 89
imp 18611 89
all 18612
imp 18613 89
imp 18614 89
all 18615
imp 18616 89
imp 908 859
imp 892 18618
all 18619
all 18620
imp 18621 89
all 18622
= 8 288
imp 18624 89
all 18625
imp 18626 89
imp 18627 275
imp 250 18628
all 18629
imp 941 859
imp 9841 18631
all 18632
all 18633
imp 18634 89
all 18635
imp 18636 89
imp 10563 18637
imp 18630 18638
imp 250 18639
= 6221 5
imp 18641 89
all 18642
imp 18643 89
imp 17379 859
imp 720 18645
all 18646
all 18647
imp 18648 89
all 18649
imp 18650 89
imp 18644 18651
imp 568 18652
imp 250 18653
all 18654
= 4970 5
imp 18656 89
all 18657
imp 18658 89
imp 17715 859
imp 720 18660
all 18661
all 18662
imp 18663 89
all 18664
imp 18665 89
imp 18659 18666
imp 568 18667
imp 250 18668
all 18669
all 18670
spec 872 142 3188
spec 18671 127 18672
spec 18655 17 18673
spec 18640 1 18674
mp 250 18675 3188
mp 18575 18676 3188
= 5531 18576
imp 18678 89
all 18679
imp 18680 89
= 10559 11890
imp 18682 89
all 18683
imp 18684 89
imp 18594 10563
imp 18685 18686
= 6221 17
imp 18688 89
all 18689
imp 18690 89
imp 123 18644
imp 18691 18692
all 18693
spec 140 142 3188
spec 18694 6913 18695
spec 18687 1 18696
= 6913 6913
spec 18679 5 3188
refl 6913
law 18700
mp 18698 18699 18701
intro 18702
mp 18681 18697 18703
mp 18581 18704 3188
mp 14496 18677 18705
= 184 899
imp 18707 89
all 18708
imp 18709 89
imp 17379 522
imp 18710 18711
all 18712
all 18713
imp 18714 89
imp 1625 18715
imp 18716 89
imp 18717 89
all 18718
imp 18719 89
imp 18720 89
all 18721
imp 18722 89
* 772 127
s 18724
= 771 18725
imp 18726 89
all 18727
imp 18728 89
* 1 18725
+ 18730 142
= 5 18731
imp 18732 89
all 18733
imp 18734 89
imp 18735 89
imp 18729 18736
imp 18737 89
= 7 617
imp 18739 89
all 18740
imp 18741 89
* 1 617
+ 18743 5
= 142 18744
imp 18745 89
all 18746
imp 18747 89
imp 18748 89
imp 18742 18749
imp 18750 89
= 127 18744
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
imp 18742 18756
imp 18757 89
imp 18751 18758
imp 9841 18759
all 18760
all 18761
imp 18762 89
imp 18738 18763
imp 18764 89
imp 18765 89
all 18766
imp 18627 300
imp 250 18768
all 18769
imp 10567 296
imp 250 18771
all 18772
* 1237 142
s 18774
= 184 18775
imp 18776 89
all 18777
imp 18778 89
* 1 18775
+ 18780 17
= 5 18781
imp 18782 89
all 18783
imp 18784 89
imp 18785 89
imp 18779 18786
imp 18787 89
= 288 730
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
imp 727 18793
imp 18794 89
imp 18795 744
imp 18710 18796
all 18797
all 18798
imp 18799 89
imp 18788 18800
imp 18801 89
imp 18802 89
all 18803
imp 18804 89
imp 565 18805
imp 18773 18806
imp 706 18807
imp 565 292
imp 250 18809
all 18810
= 5 16760
imp 18812 89
all 18813
imp 18814 89
imp 18815 89
imp 16758 18816
imp 18817 89
= 721 901
imp 18819 89
all 18820
imp 18821 89
imp 18822 89
imp 898 18823
imp 18824 89
= 127 901
imp 18826 89
all 18827
imp 18828 89
imp 18829 89
imp 898 18830
imp 18831 89
imp 18825 18832
imp 720 18833
all 18834
all 18835
imp 18836 89
imp 18818 18837
imp 18838 89
imp 18839 89
all 18840
imp 18841 89
imp 604 18842
imp 18811 18843
imp 600 18844
all 18845
spec 760 1 3188
spec 759 5 18847
spec 18846 127 18848
spec 18808 17 18849
mp 537 18850 3188
mp 18770 18851 3188
= 18590 17
imp 18853 89
all 18854
imp 18855 89
= 128 11890
imp 18857 89
all 18858
imp 18859 89
= 143 11895
imp 18861 89
all 18862
imp 18863 89
+ 11895 1
= 18865 5
imp 18866 89
all 18867
imp 18868 89
imp 18869 844
imp 18864 18870
imp 123 14496
imp 14432 18872
all 18873
spec 140 17 3188
spec 18874 18576 18875
spec 18871 5 18876
+ 17 288
= 18878 18576
spec 18858 288 3188
spec 6294 288 6295
mp 18879 18880 18881
intro 18882
mp 18860 18877 18883
mp 18856 18884 3188
mp 132 18852 18885
imp 17603 522
imp 4758 18887
all 18888
all 18889
imp 18890 89
imp 2482 18891
imp 18892 89
imp 18893 89
all 18894
imp 18895 89
imp 18896 89
all 18897
imp 18898 89
spec 18897 1 3188
imp 941 18758
imp 9841 18901
all 18902
all 18903
imp 18904 89
imp 18738 18905
imp 18906 89
spec 18718 17 3188
mp 18738 3188 3188
= 288 15996
imp 18910 89
all 18911
imp 18912 89
imp 18913 89
imp 15995 18914
imp 18915 89
= 142 15996
imp 18917 89
all 18918
imp 18919 89
imp 18920 89
imp 15995 18921
imp 18922 89
imp 18916 18923
imp 10359 18924
= 288 901
imp 18926 89
all 18927
imp 18928 89
imp 18929 89
imp 898 18930
imp 18931 89
imp 18825 18932
imp 4758 18933
all 18934
spec 18935 5 3188
spec 18925 1 18936
mp 9841 18937 3188
= 7 15673
imp 18939 89
all 18940
imp 18941 89
+ 15678 5
= 2189 18943
imp 18944 89
all 18945
imp 18946 89
imp 18947 89
imp 18942 18948
imp 18949 89
imp 18950 18916
imp 10359 18951
imp 17603 18825
imp 4758 18953
all 18954
spec 18955 5 3188
spec 18952 1 18956
mp 9841 18957 3188
mp 941 18958 3188
mp 18751 18938 18959
intro 18960
intro 18961
gen 18962
gen 18963
mp 18904 18909 18964
intro 18965
mp 18907 18908 18966
intro 18967
mp 18720 18900 18968
intro 18969
intro 18970
mp 18762 3188 3188
intro 18972
intro 18973
mp 18764 3188 18974
intro 18975
dne 18976
mp 18762 18971 18977
intro 18978
intro 18909
intro 18980
mp 18764 3188 18981
intro 18982
dne 18983
mp 18738 18979 18984
intro 18985
mp 18765 18986 3188
mp 18899 3188 18987
intro 18988
gen 18989
mp 18767 18886 18990
intro 18991
dne 18992
mp 18723 3188 18993
intro 18994
gen 18995
mp 18623 18706 18996
intro 18997
dne 18998
intro 18999
mp 18581 3188 3188
intro 19001
intro 19002
mp 18583 3188 19003
intro 19004
dne 19005
mp 18581 19000 19006
intro 19007
mp 18575 3188 3188
intro 19009
intro 19010
mp 18583 3188 19011
intro 19012
dne 19013
mp 18575 19008 19014
intro 19015
mp 18584 3188 3188
intro 19017
intro 19018
mp 18586 3188 19019
intro 19020
dne 19021
mp 18584 19016 19022
intro 19023
mp 250 3188 3188
intro 19025
intro 19026
mp 18586 3188 19027
intro 19028
dne 19029
mp 250 19024 19030
intro 19031
mp 18587 19032 3188
mp 18617 3188 19033
intro 19034
gen 19035
mp 18589 18605 19036
intro 19037
dne 19038
gen 19039
gen 19040
gen 19041
gen 19042
mp 925 18572 19043
intro 19044
imp 908 18758
imp 1968 19046
all 19047
all 19048
imp 19049 89
all 19050
imp 19051 89
imp 565 19052
all 19053
spec 19053 5 3188
mp 9632 19055 9650
intro 19056
= 184 770
imp 19058 89
all 19059
imp 19060 89
imp 19061 19046
all 19062
all 19063
imp 19064 89
all 19065
imp 19066 89
imp 354 19067
imp 19053 19068
all 19069
= 2 17
imp 19071 89
all 19072
imp 19073 89
= 184 0
imp 19075 89
all 19076
imp 19077 89
imp 19078 860
all 19079
all 19080
imp 19081 89
all 19082
imp 19083 89
imp 19074 19084
ind 19053
= 721 18744
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
imp 18742 19091
imp 19092 89
= 0 515
imp 19094 89
all 19095
imp 19096 89
imp 19097 89
imp 504 19098
imp 19099 89
imp 19093 19100
imp 19078 19101
all 19102
all 19103
spec 19082 0 3188
= 184 17
imp 19106 89
all 19107
imp 19108 89
spec 196 5 3188
= 874 0
imp 19111 89
all 19112
imp 19113 89
imp 112 4771
imp 19114 19115
spec 4784 0 4785
spec 19116 5 19117
mp 19078 19118 3188
spec 112 5 3188
mp 19074 19119 19120
mp 19109 19110 19121
intro 19122
dne 19123
intro 19124
intro 19125
gen 19126
gen 19127
mp 19104 19105 19128
intro 19129
intro 19130
mp 19085 19086 19131
mp 565 3188 3188
= 184 772
imp 19134 89
all 19135
imp 19136 89
imp 941 744
imp 19137 19138
all 19139
all 19140
imp 19141 89
all 19142
imp 19143 89
imp 16003 89
all 19145
imp 908 89
all 19147
imp 19148 89
= 932 515
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
imp 504 19154
imp 19155 89
imp 19156 89
all 19157
imp 19158 89
all 19159
spec 532 288 3188
spec 19160 142 19161
spec 19149 5 19162
= 184 1237
imp 19164 89
all 19165
imp 19166 89
imp 17379 18832
imp 19167 19168
all 19169
all 19170
imp 19171 89
all 19172
imp 19173 89
= 184 17613
imp 19175 89
all 19176
imp 19177 89
+ 17618 17
= 5 19179
imp 19180 89
all 19181
imp 19182 89
imp 19183 89
imp 19178 19184
imp 19185 89
imp 18932 18832
imp 892 19187
all 19188
all 19189
imp 19190 89
imp 19186 19191
imp 19192 89
imp 19193 89
all 19194
imp 18627 2027
imp 250 19196
all 19197
* 772 721
s 19199
= 184 19200
imp 19201 89
all 19202
imp 19203 89
* 1 19200
+ 19205 17
= 5 19206
imp 19207 89
all 19208
imp 19209 89
imp 19210 89
imp 19204 19211
imp 19212 89
= 721 934
imp 19214 89
all 19215
imp 19216 89
imp 19217 89
imp 931 19218
imp 19219 89
= 127 934
imp 19221 89
all 19222
imp 19223 89
imp 19224 89
imp 931 19225
imp 19226 89
imp 19220 19227
imp 9841 19228
all 19229
all 19230
imp 19231 89
imp 19213 19232
imp 19233 89
imp 19234 89
all 19235
imp 19236 89
imp 18627 19237
imp 19198 19238
imp 9800 19239
imp 565 2366
imp 250 19241
all 19242
= 5 17416
imp 19244 89
all 19245
imp 19246 89
imp 19247 89
imp 17414 19248
imp 19249 89
= 728 17372
imp 19251 89
all 19252
imp 19253 89
imp 19254 89
imp 17370 19255
imp 19256 89
= 127 17372
imp 19258 89
all 19259
imp 19260 89
imp 19261 89
imp 17370 19262
imp 19263 89
imp 19257 19264
imp 720 19265
all 19266
all 19267
imp 19268 89
imp 19250 19269
imp 19270 89
imp 19271 89
all 19272
imp 19273 89
imp 10567 19274
imp 19243 19275
imp 3816 19276
all 19277
= 899 730
imp 19279 89
all 19280
imp 19281 89
imp 19282 89
imp 727 19283
imp 19284 89
imp 19285 744
imp 720 19286
all 19287
all 19288
imp 19289 89
imp 716 19290
imp 19291 89
imp 19292 89
all 19293
imp 19294 89
imp 565 19295
imp 709 19296
imp 706 19297
all 19298
all 19299
spec 760 5 3188
spec 19300 127 19301
spec 19278 17 19302
spec 19240 1 19303
mp 600 19304 3188
= 8 728
imp 19306 89
all 19307
imp 19308 89
imp 19309 2027
imp 250 19310
spec 19311 1 3188
mp 250 19312 3188
= 143 721
imp 19314 89
all 19315
imp 19316 89
imp 14496 123
imp 9729 19318
spec 140 1 3188
spec 139 127 19320
spec 19319 288 19321
mp 604 19322 3188
mp 19317 19323 3188
mp 10567 19313 19324
intro 19325
intro 19326
gen 19327
mp 607 19305 19328
= 6221 142
imp 19330 89
all 19331
imp 19332 89
= 25 899
imp 19334 89
all 19335
imp 19336 89
imp 18659 123
imp 19337 19338
spec 139 721 19320
spec 19339 127 19340
= 7 15569
imp 19342 89
all 19343
imp 19344 89
+ 15574 5
= 899 19346
imp 19347 89
all 19348
imp 19349 89
imp 19350 89
imp 19345 19351
imp 19352 89
= 8 899
imp 19354 89
all 19355
imp 19356 89
imp 19353 19357
= 8 932
imp 19359 89
all 19360
imp 19361 89
imp 941 19362
all 19363
= 8 2189
imp 19365 89
all 19366
imp 19367 89
imp 18434 19368
all 19369
all 19370
spec 765 721 3188
spec 19371 288 19372
spec 19364 17 19373
spec 19358 1 19374
mp 16003 19375 3188
mp 19309 19341 19376
mp 19333 19377 3188
mp 604 19329 19378
= 184 967
imp 19380 89
all 19381
imp 19382 89
imp 17603 19227
imp 19383 19384
all 19385
all 19386
imp 19387 89
all 19388
imp 19389 89
spec 19388 1 3188
= 5 288
imp 19392 89
= 874 728
imp 19394 89
all 19395
imp 19396 89
= 721 18499
imp 19398 89
all 19399
imp 19400 89
imp 19401 89
imp 18498 19402
imp 19403 89
= 142 18499
imp 19405 89
all 19406
imp 19407 89
imp 19408 89
imp 18498 19409
imp 19410 89
imp 19404 19411
imp 19397 19412
= 288 17372
imp 19414 89
all 19415
imp 19416 89
imp 19417 89
imp 17370 19418
imp 19419 89
imp 19257 19420
imp 18710 19421
all 19422
spec 19423 5 3188
spec 19413 1 19424
mp 892 19425 3188
= 7 17527
imp 19427 89
all 19428
imp 19429 89
+ 17532 5
= 1716 19431
imp 19432 89
all 19433
imp 19434 89
imp 19435 89
imp 19430 19436
imp 19437 89
imp 19438 19404
imp 19397 19439
imp 17661 19257
imp 18710 19441
all 19442
spec 19443 5 3188
spec 19440 1 19444
mp 892 19445 3188
mp 17379 19446 3188
mp 18932 19426 19447
intro 19448
imp 1926 4771
imp 136 19450
spec 225 5 3188
spec 19451 288 19452
= 874 6
imp 19454 89
all 19455
imp 19456 89
imp 19457 136
spec 560 5 3188
spec 19458 288 19459
mp 19167 19460 3188
mp 9734 19453 19461
mp 19393 19462 3188
mp 892 19449 19463
mp 18832 3188 19464
intro 19465
* 6 899
s 19467
= 184 19468
imp 19469 89
all 19470
imp 19471 89
* 1 19468
+ 19473 17
= 142 19474
imp 19475 89
all 19476
imp 19477 89
imp 19478 89
imp 19472 19479
imp 19480 89
subst 1854 5 288 3188 3202
* 1237 932
s 19483
= 7 19484
imp 19485 89
all 19486
imp 19487 89
* 1 19484
+ 19489 5
= 2189 19490
imp 19491 89
all 19492
imp 19493 89
imp 19494 89
imp 19488 19495
imp 19496 89
* 967 899
s 19498
= 7 19499
imp 19500 89
all 19501
imp 19502 89
* 1 19499
+ 19504 5
= 142 19505
imp 19506 89
all 19507
imp 19508 89
imp 19509 89
imp 19503 19510
imp 19511 89
= 771 19484
imp 19513 89
all 19514
imp 19515 89
+ 19489 142
= 2189 19517
imp 19518 89
all 19519
imp 19520 89
imp 19521 89
imp 19516 19522
imp 19523 89
* 967 2189
s 19525
= 1613 19526
imp 19527 89
all 19528
imp 19529 89
* 1 19526
+ 19531 288
= 1716 19532
imp 19533 89
all 19534
imp 19535 89
imp 19536 89
imp 19530 19537
imp 19538 89
= 7 19526
imp 19540 89
all 19541
imp 19542 89
+ 19531 5
= 1716 19544
imp 19545 89
all 19546
imp 19547 89
imp 19548 89
imp 19543 19549
imp 19550 89
imp 19551 2897
imp 19539 19552
* 1045 1716
s 19554
= 184 19555
imp 19556 89
all 19557
imp 19558 89
* 1 19555
+ 19560 17
= 2287 19561
imp 19562 89
all 19563
imp 19564 89
imp 19565 89
imp 19559 19566
imp 19567 89
= 7 19555
imp 19569 89
all 19570
imp 19571 89
+ 19560 5
= 2287 19573
imp 19574 89
all 19575
imp 19576 89
imp 19577 89
imp 19572 19578
imp 19579 89
imp 19580 119
imp 19568 19581
all 19582
* 332 2287
s 19584
= 184 19585
imp 19586 89
all 19587
imp 19588 89
* 1 19585
+ 19590 17
= 2623 19591
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
imp 19589 19596
imp 19597 89
= 7 19585
imp 19599 89
all 19600
imp 19601 89
+ 19590 5
= 2623 19603
imp 19604 89
all 19605
imp 19606 89
imp 19607 89
imp 19602 19608
imp 19609 89
imp 19610 119
imp 19598 19611
all 19612
all 19613
= 2699 414
imp 19615 89
all 19616
imp 19617 89
imp 19618 89
imp 412 19619
imp 19620 89
= 2699 826
imp 19622 89
all 19623
imp 19624 89
imp 19625 89
imp 825 19626
imp 19627 89
imp 19628 119
imp 19621 19629
all 19630
all 19631
all 19632
spec 839 932 3188
spec 19633 899 19634
spec 19614 288 19635
spec 19583 127 19636
spec 19553 1 19637
mp 19524 19638 3188
mp 19497 19639 3188
subst 19512 127 1 19640 3188
intro 19641
* 6 2189
s 19643
= 184 19644
imp 19645 89
all 19646
imp 19647 89
* 1 19644
+ 19649 17
= 1716 19650
imp 19651 89
all 19652
imp 19653 89
imp 19654 89
imp 19648 19655
imp 19656 89
refl 288
law 19658
subst 10141 288 5 19482 19659
subst 19657 5 288 19660 3188
mp 19497 19642 19661
subst 19481 288 5 19482 19662
mp 18832 3188 19663
intro 19664
mp 19393 19466 19665
intro 19666
dne 19667
intro 19668
intro 19669
gen 19670
gen 19671
mp 19171 19391 19672
intro 19673
intro 19674
mp 19190 3188 3188
intro 19676
intro 19677
mp 19192 3188 19678
intro 19679
dne 19680
mp 19190 19675 19681
intro 19682
mp 19186 3188 3188
intro 19684
intro 19685
mp 19192 3188 19686
intro 19687
dne 19688
mp 19186 19683 19689
intro 19690
mp 19193 19691 3188
mp 19390 3188 19692
intro 19693
gen 19694
mp 19195 19379 19695
intro 19696
dne 19697
mp 19174 3188 19698
intro 19699
gen 19700
mp 19146 19163 19701
intro 19702
dne 19703
mp 19144 3188 19704
intro 19705
gen 19706
mp 19051 19133 19707
intro 19708
dne 19709
intro 19710
= 25 183
imp 19712 89
all 19713
imp 19714 89
imp 201 123
imp 19715 19716
spec 139 208 19320
spec 19717 17 19718
spec 117 1 3188
mp 117 19719 19720
mp 354 19721 3188
mp 565 19711 19722
intro 19723
intro 19724
gen 19725
mp 19070 19132 19726
mp 19054 19057 19727
intro 19728
intro 19729
intro 19730
gen 19731
gen 19732
gen 19733
gen 19734
mp 873 19045 19735
intro 19736
+ 683 5
= 19738 288
imp 19739 89
all 19740
imp 19741 89
imp 19742 89
imp 825 19743
imp 19744 89
+ 683 17
= 19746 288
imp 19747 89
all 19748
imp 19749 89
imp 19750 89
imp 412 19751
imp 19752 89
= 874 17613
imp 19754 89
all 19755
imp 19756 89
* 17613 1
+ 19758 127
= 19759 721
imp 19760 89
all 19761
imp 19762 89
imp 19763 89
imp 19757 19764
imp 19765 89
+ 19758 5
= 19767 721
imp 19768 89
all 19769
imp 19770 89
imp 19771 89
imp 17617 19772
imp 19773 89
imp 19774 1925
imp 19766 19775
* 19200 1
+ 19777 17
= 19778 728
imp 19779 89
all 19780
imp 19781 89
imp 19782 89
imp 19204 19783
imp 19784 89
= 7 19200
imp 19786 89
all 19787
imp 19788 89
+ 19777 5
= 19790 728
imp 19791 89
all 19792
imp 19793 89
imp 19794 89
imp 19789 19795
imp 19796 89
imp 19797 119
imp 19785 19798
all 19799
= 796 899
imp 19801 89
all 19802
imp 19803 89
imp 19804 89
imp 795 19805
imp 19806 89
= 338 899
imp 19808 89
all 19809
imp 19810 89
imp 19811 89
imp 336 19812
imp 19813 89
imp 19814 119
imp 19807 19815
all 19816
all 19817
spec 815 142 3188
spec 19818 499 19819
spec 19800 5 19820
spec 19776 1 19821
imp 17626 19774
* 723 1
+ 19824 5
= 19825 728
imp 19826 89
all 19827
imp 19828 89
imp 19829 89
imp 727 19830
imp 19831 89
imp 737 19832
all 19833
= 899 515
imp 19835 89
all 19836
imp 19837 89
imp 19838 89
imp 504 19839
imp 19840 89
= 506 899
imp 19842 89
all 19843
imp 19844 89
imp 19845 89
imp 504 19846
imp 19847 89
imp 19841 19848
all 19849
all 19850
spec 820 142 3188
spec 19851 127 19852
spec 19834 17 19853
spec 19823 5 19854
mp 421 19855 3188
mp 19753 19822 19856
spec 19823 1 19854
mp 833 19858 3188
mp 19745 19857 19859
intro 19860
intro 19861
gen 19862
gen 19863
gen 19864
gen 19865
gen 19866
mp 840 19737 19867
intro 19868
mp 504 3188 3188
intro 19870
intro 19871
mp 521 3188 19872
intro 19873
dne 19874
mp 504 3188 19875
mp 519 3188 3188
intro 19877
intro 19878
mp 521 3188 19879
intro 19880
dne 19881
spec 19748 1 3188
* 408 5
+ 19884 17
= 19885 1
subst 5237 142 515 3188 5361
= 19885 42
= 683 413
spec 66 500 3188
spec 19889 1 19890
refl 506
law 19892
subst 19888 505 514 19891 19893
subst 19886 515 142 19887 19894
mp 507 19883 19895
intro 19896
mp 19750 3188 19897
intro 19898
gen 19899
mp 518 19882 19900
intro 19901
dne 19902
mp 510 19876 19903
intro 19904
intro 19905
gen 19906
gen 19907
gen 19908
gen 19909
mp 821 19869 19910
intro 19911
imp 782 89
all 19913
+ 777 17
= 778 19915
= 10682 6293
imp 19917 15018
spec 10688 17 10689
spec 19918 777 19919
+ 15291 142
= 19921 1
* 772 1
+ 19923 127
+ 15291 127
= 19924 19925
imp 565 1925
imp 136 19927
spec 229 5 3188
spec 19928 1 19929
= 874 772
imp 19931 89
all 19932
imp 19933 89
= 771 1237
imp 19935 89
all 19936
imp 19937 89
+ 1015 127
= 19939 721
+ 19923 142
= 19941 721
imp 19942 219
imp 19940 19943
imp 19938 19944
= 1613 967
imp 19946 89
all 19947
imp 19948 89
+ 1238 142
= 19950 728
* 1237 1
+ 19952 288
= 19953 728
imp 19954 219
imp 19951 19955
imp 19949 19956
all 19957
= 2158 1045
imp 19959 89
all 19960
imp 19961 89
+ 2198 288
= 19963 899
* 967 1
+ 19965 17
= 19966 899
imp 19967 219
imp 19964 19968
imp 19962 19969
all 19970
all 19971
= 771 1268
imp 19973 89
all 19974
imp 19975 89
+ 2159 127
= 19977 932
* 1045 1
+ 19979 17
= 19980 932
imp 19981 219
imp 19978 19982
imp 19976 19983
all 19984
all 19985
all 19986
all 10617
spec 790 288 3188
spec 19988 142 19989
spec 19987 17 19990
spec 19972 127 19991
spec 19958 1 19992
spec 19945 5 19993
mp 19934 19994 3188
mp 782 19995 3188
mp 779 19996 3188
mp 123 19930 19997
= 1613 1237
imp 19999 89
all 20000
imp 20001 89
= 19921 721
= 19924 721
imp 20004 565
imp 20003 20005
imp 20002 20006
+ 1238 288
= 20008 728
+ 19952 142
= 20010 728
imp 20011 219
imp 20009 20012
imp 3723 20013
all 20014
= 2557 1045
imp 20016 89
all 20017
imp 20018 89
+ 2198 721
= 20020 899
imp 20021 19968
imp 20019 20022
all 20023
all 20024
spec 19987 127 19990
spec 20025 17 20026
spec 20015 5 20027
spec 20007 1 20028
mp 776 20029 3188
mp 779 20030 3188
mp 782 20031 3188
mp 219 19998 20032
subst 1854 5 1 20033 3202
subst 8125 1 5 20034 8129
refl 19915
law 20036
subst 19926 5 1 20035 20037
= 1 19939
refl 781
law 20040
subst 20039 781 288 3188 20041
subst 15020 781 19915 20038 20042
subst 19922 288 19915 20043 3188
mp 19916 19920 20044
mp 14925 3188 20045
intro 20046
gen 20047
mp 19914 3188 20048
intro 20049
dne 20050
mp 37 3188 20051
intro 20052
gen 20053
mp 799 3188 20054
intro 20055
dne 20056
intro 20057
mp 807 3188 3188
intro 20059
intro 20060
mp 809 3188 20061
intro 20062
dne 20063
mp 807 20058 20064
intro 20065
mp 336 3188 3188
intro 20067
intro 20068
mp 809 3188 20069
intro 20070
dne 20071
mp 336 20066 20072
intro 20073
mp 810 20074 3188
intro 20075
mp 800 3188 3188
intro 20077
intro 20078
mp 802 3188 20079
intro 20080
dne 20081
mp 800 20076 20082
intro 20083
mp 795 3188 3188
intro 20085
intro 20086
mp 802 3188 20087
intro 20088
dne 20089
mp 795 20084 20090
intro 20091
mp 803 20092 3188
intro 20093
intro 20094
gen 20095
gen 20096
gen 20097
gen 20098
mp 816 19912 20099
intro 20100
s 19921
+ 20102 1
= 20103 19921
imp 20104 89
all 20105
imp 20106 89
spec 196 778 3188
+ 19939 1
= 20109 19921
imp 20110 89
all 20111
imp 20112 89
= 20103 19939
imp 20114 89
all 20115
imp 20116 89
+ 15536 288
s 20118
+ 20119 1
* 1237 17
+ 20121 142
= 20120 20122
imp 20123 89
all 20124
imp 20125 89
+ 20122 1
= 20127 5
imp 20128 89
all 20129
imp 20130 89
= 20120 5
imp 20132 89
all 20133
imp 20134 89
imp 20131 20135
imp 20126 20136
+ 16036 721
s 20138
+ 20139 1
= 20140 17
imp 20141 89
all 20142
imp 20143 89
= 20140 5
imp 20145 89
all 20146
imp 20147 89
imp 123 20148
imp 20144 20149
all 20150
s 778
spec 140 20152 3188
spec 20151 781 20153
spec 20137 778 20154
+ 15291 772
+ 20156 1
= 20157 19939
imp 20158 89
all 20159
imp 20160 89
= 20103 20156
imp 20162 89
all 20163
imp 20164 89
+ 15536 1237
= 20120 20166
imp 20167 89
all 20168
imp 20169 89
+ 20166 1
= 20171 5
imp 20172 89
all 20173
imp 20174 89
imp 20175 20135
imp 20170 20176
+ 777 770
spec 20151 20178 20153
spec 20177 781 20179
+ 15291 770
+ 20181 1
= 20182 20156
imp 20183 89
all 20184
imp 20185 89
= 20103 20181
imp 20187 89
all 20188
imp 20189 89
+ 15536 772
= 20120 20191
imp 20192 89
all 20193
imp 20194 89
+ 20191 1
= 20196 5
imp 20197 89
all 20198
imp 20199 89
imp 20200 20135
imp 20195 20201
+ 777 332
spec 20151 20203 20153
spec 20202 20178 20204
= 20152 20203
= 20102 1
imp 20207 20135
spec 125 20152 3188
spec 20208 20203 20209
= 1 20181
addS 777 127
law 20212
refl 20203
law 20214
subst 20211 20203 20152 20213 20215
mp 20206 20210 20216
mp 20190 20205 20217
+ 15291 1
= 20219 15291
imp 20220 89
all 20221
imp 20222 89
+ 15536 1
= 20224 15536
imp 20225 89
all 20226
imp 20227 89
+ 15536 5
= 20196 20229
imp 20230 89
all 20231
imp 20232 89
imp 10750 20233
imp 20228 20234
+ 16036 1
= 20236 16036
imp 20237 89
all 20238
imp 20239 89
+ 16036 17
+ 20241 1
+ 16036 5
= 20242 20243
imp 20244 89
all 20245
imp 20246 89
imp 123 20247
imp 20240 20248
all 20249
+ 16086 1
= 20251 127
imp 20252 89
all 20253
imp 20254 89
+ 16086 17
+ 20256 1
= 20257 150
imp 20258 89
all 20259
imp 20260 89
imp 123 20261
imp 20255 20262
all 20263
all 20264
spec 159 777 3188
spec 20265 777 20266
spec 20250 332 20267
spec 20235 770 20268
spec 107 777 3188
mp 20223 20269 20270
mp 776 20271 3188
mp 20186 20218 20272
mp 20165 20180 20273
+ 1015 1
= 20275 19939
imp 20276 89
all 20277
imp 20278 89
= 20157 1015
imp 20280 89
all 20281
imp 20282 89
= 20171 20121
imp 20284 89
all 20285
imp 20286 89
+ 20121 1
= 20288 5
imp 20289 89
all 20290
imp 20291 89
imp 20292 20175
imp 20287 20293
+ 16036 967
+ 20295 1
= 20296 17
imp 20297 89
all 20298
imp 20299 89
= 20296 5
imp 20301 89
all 20302
imp 20303 89
imp 123 20304
imp 20300 20305
all 20306
spec 140 20178 3188
spec 20307 780 20308
spec 20294 781 20309
* 772 183
+ 20311 1
= 20312 1015
imp 20313 89
all 20314
imp 20315 89
= 20157 20311
imp 20317 89
all 20318
imp 20319 89
* 1237 332
= 20171 20321
imp 20322 89
all 20323
imp 20324 89
+ 20321 1
= 20326 5
imp 20327 89
all 20328
imp 20329 89
imp 20330 20175
imp 20325 20331
* 770 6
spec 20307 20333 20308
spec 20332 780 20334
= 20178 20333
= 20156 1
imp 20337 20175
spec 125 20178 3188
spec 20338 20333 20339
= 1 20311
mulS 770 5
law 20342
refl 20333
law 20344
subst 20341 20333 20178 20343 20345
mp 20336 20340 20346
mp 20320 20335 20347
= 1613 772
imp 20349 89
all 20350
imp 20351 89
= 2158 1237
imp 20353 89
all 20354
imp 20355 89
= 20326 1238
imp 20357 89
all 20358
imp 20359 89
imp 4771 20360
imp 20356 20361
* 967 17
+ 20363 1
= 20364 2198
imp 20365 89
all 20366
imp 20367 89
imp 123 20368
imp 3296 20369
all 20370
= 2632 127
imp 20372 89
all 20373
imp 20374 89
* 1045 17
+ 20376 1
= 20377 163
imp 20378 89
all 20379
imp 20380 89
imp 123 20381
imp 20375 20382
all 20383
all 20384
spec 172 770 3188
spec 20385 770 20386
spec 20371 6 20387
spec 20362 1 20388
spec 107 770 3188
mp 20352 20389 20390
mp 201 20391 3188
mp 20316 20348 20392
mp 20283 20310 20393
= 781 781
spec 20277 17 3188
mp 20395 20396 20041
intro 20397
mp 20279 20394 20398
mp 20161 20274 20399
mp 20117 20155 20400
= 781 778
= 19939 1
imp 20403 20131
spec 125 781 3188
spec 20404 778 20405
= 1 19921
refl 778
law 20408
subst 20407 778 288 3188 20409
subst 20403 288 778 20410 3188
mp 20402 20406 20411
mp 20113 20401 20412
mp 20107 20108 20413
intro 20414
imp 219 89
spec 768 1 3188
spec 767 5 20417
mp 20416 20418 3188
mp 201 20415 20419
intro 20420
dne 20421
intro 20422
intro 20423
intro 20424
gen 20425
gen 20426
gen 20427
gen 20428
gen 20429
gen 20430
mp 791 20101 20431
intro 20432
imp 8125 89
spec 225 1 3188
spec 224 5 20435
mp 219 20436 14645
imp 1925 136
spec 125 5 3188
spec 20438 1 20439
subst 8125 1 5 3188 8129
mp 119 20440 20441
mp 123 3188 20442
intro 20443
mp 20434 20437 20444
intro 20445
gen 20446
gen 20447
mp 769 20433 20448
intro 20449
+ 5 514
= 20451 142
spec 9727 514 3188
* 5 408
+ 17 20454
= 20455 1
spec 10174 514 10175
subst 20456 515 142 19887 20457
mp 20452 20453 20458
intro 20459
mp 9729 3188 20460
intro 20461
gen 20462
mp 518 19882 20463
intro 20464
dne 20465
intro 20466
gen 20467
gen 20468
gen 20469
gen 20470
mp 766 20450 20471
intro 20472
* 18111 1
* 17613 17
s 20475
= 20474 20476
imp 20477 89
all 20478
imp 20479 89
imp 1877 20480
all 20481
imp 20482 89
all 20483
imp 219 292
imp 250 20485
all 20486
* 6 721
s 20488
* 20489 1
* 15486 17
s 20491
= 20490 20492
imp 20493 89
all 20494
imp 20495 89
imp 354 20496
all 20497
imp 20498 89
all 20499
imp 20500 89
imp 20487 20501
imp 600 20502
spec 668 17 3188
spec 20503 5 20504
mp 706 20505 3188
mp 709 20506 3188
+ 17618 127
= 5 20508
imp 20509 89
all 20510
imp 20511 89
imp 20512 89
imp 19757 20513
imp 20514 89
imp 908 18832
imp 892 20516
all 20517
all 20518
imp 20519 89
imp 20515 20520
imp 20521 89
imp 20522 89
all 20523
imp 20524 89
s 19884
* 407 288
+ 20527 17
* 20526 20528
+ 288 20529
= 20530 414
imp 20531 89
all 20532
imp 20533 89
imp 20534 89
imp 412 20535
imp 20536 89
* 19200 127
s 20538
* 19199 728
+ 20540 142
* 20539 20541
+ 728 20542
= 20543 730
imp 20544 89
all 20545
imp 20546 89
imp 20547 89
imp 727 20548
imp 20549 89
imp 737 20550
imp 720 20551
all 20552
all 20553
imp 20554 89
imp 20537 20555
imp 20556 89
s 505
* 499 142
+ 20559 5
* 20558 20560
+ 142 20561
spec 20523 20562 3188
= 25 407
imp 20564 89
all 20565
imp 20566 89
imp 136 19457
spec 190 5 3188
spec 20568 499 20569
= 143 407
imp 20571 89
all 20572
imp 20573 89
imp 14496 136
imp 10554 20575
= 143 17
imp 20577 89
all 20578
imp 20579 89
imp 123 844
imp 20580 20581
all 20582
spec 140 5 3188
spec 20583 127 20584
spec 20576 499 20585
mp 9644 20586 3188
+ 17198 1
= 20588 407
imp 20589 89
all 20590
imp 20591 89
= 143 17198
imp 20593 89
all 20594
imp 20595 89
= 5531 17221
imp 20597 89
all 20598
imp 20599 89
+ 17221 1
= 20601 5
imp 20602 89
all 20603
imp 20604 89
imp 20605 14496
imp 20600 20606
= 10559 17
imp 20608 89
all 20609
imp 20610 89
imp 123 10563
imp 20611 20612
all 20613
spec 140 127 3188
spec 20614 15455 20615
spec 20607 499 20616
= 127 15455
spec 14517 15455 14518
= 1 17198
spec 56 127 3188
refl 15455
law 20622
subst 20620 15455 127 20621 20623
mp 20618 20619 20624
mp 20596 20617 20625
= 143 142
imp 20627 89
all 20628
imp 20629 89
= 20601 777
imp 20631 89
all 20632
imp 20633 89
imp 14496 20634
imp 10510 20635
= 246 772
imp 20637 89
all 20638
imp 20639 89
+ 16374 1
= 20641 1015
imp 20642 89
all 20643
imp 20644 89
imp 123 20645
imp 20640 20646
all 20647
= 20641 163
imp 20649 89
all 20650
imp 20651 89
imp 123 20652
imp 706 20653
all 20654
all 20655
spec 172 51 3188
spec 20656 183 20657
spec 20648 127 20658
spec 20636 127 20659
spec 330 17 3188
mp 10506 20660 20661
spec 107 127 3188
mp 20630 20662 20663
mp 20592 20626 20664
mp 20574 20587 20665
mp 20567 20570 20666
mp 412 3188 20667
* 1 20560
+ 20669 142
* 20670 500
+ 20671 5
= 20562 20672
spec 20532 20670 3188
s 683
* 20675 20528
+ 288 20676
* 1 20528
+ 20678 288
* 20679 408
+ 20680 17
= 20677 20681
s 19758
* 17612 721
+ 20684 5
* 20683 20685
+ 721 20686
* 1 20685
+ 20688 721
* 20689 17613
+ 20690 5
= 20687 20691
all 20692
s 19777
* 19199 17
+ 20695 5
* 20694 20696
+ 17 20697
* 1 20696
+ 20699 17
* 20700 19200
+ 20701 5
= 20698 20702
all 20703
all 20704
spec 681 499 3188
spec 20705 142 20706
spec 20693 5 20707
spec 20682 1 20708
mp 20673 20674 20709
intro 20710
mp 20534 20668 20711
intro 20712
mp 20537 3188 20713
= 19824 20542
imp 20715 89
all 20716
imp 20717 89
* 17410 1
= 20719 5
imp 20720 89
all 20721
imp 20722 89
+ 899 5
= 20724 17416
imp 20725 89
all 20726
imp 20727 89
imp 20728 89
imp 17414 20729
imp 20730 89
imp 20723 20731
imp 17423 20732
+ 20684 127
* 20476 20734
= 184 17429
imp 20736 89
all 20737
imp 20738 89
+ 17434 17
= 932 20740
imp 20741 89
all 20742
imp 20743 89
imp 20744 89
imp 20739 20745
imp 20746 89
* 17429 1
= 20748 5
imp 20749 89
all 20750
imp 20751 89
+ 932 5
= 20753 20740
imp 20754 89
all 20755
imp 20756 89
imp 20757 89
imp 20739 20758
imp 20759 89
imp 20752 20760
imp 20747 20761
all 20762
* 15673 1
= 20764 5
imp 20765 89
all 20766
imp 20767 89
+ 2189 5
= 20769 15679
imp 20770 89
all 20771
imp 20772 89
imp 20773 89
imp 15677 20774
imp 20775 89
imp 20768 20776
imp 15686 20777
all 20778
all 20779
= 1716 414
imp 20781 89
all 20782
imp 20783 89
imp 20784 89
imp 412 20785
imp 20786 89
+ 1716 5
= 20788 414
imp 20789 89
all 20790
imp 20791 89
imp 20792 89
imp 412 20793
imp 20794 89
imp 687 20795
imp 20787 20796
all 20797
all 20798
all 20799
spec 701 721 3188
spec 20800 288 20801
spec 20780 5 20802
spec 20763 1 20803
spec 20733 20735 20804
mp 737 20805 3188
= 19824 20539
imp 20807 89
all 20808
imp 20809 89
* 1237 728
s 20811
* 20812 142
s 20813
= 20719 20814
imp 20815 89
all 20816
imp 20817 89
* 20814 5
= 20719 20819
imp 20820 89
all 20821
imp 20822 89
imp 20818 20823
= 20748 17
imp 20825 89
all 20826
imp 20827 89
= 20748 69
imp 20829 89
all 20830
imp 20831 89
imp 20828 20832
all 20833
spec 557 18111 3188
spec 20834 20476 20835
spec 20824 20734 20836
* 6 728
s 20838
* 20839 1
= 20840 20814
imp 20841 89
all 20842
imp 20843 89
imp 10102 20844
spec 20845 5 3188
mp 720 20846 3188
mp 20810 20837 20847
mp 20718 20806 20848
intro 20849
intro 20850
gen 20851
gen 20852
mp 20554 20714 20853
intro 20854
mp 20557 20563 20855
intro 20856
mp 20525 3188 20857
intro 20858
gen 20859
mp 20484 20507 20860
intro 20861
dne 20862
intro 20863
intro 20864
intro 20865
gen 20866
gen 20867
gen 20868
gen 20869
mp 761 20473 20870
intro 20871
mp 412 3188 3188
intro 20873
intro 20874
mp 420 3188 20875
intro 20876
dne 20877
mp 412 3188 20878
mp 418 3188 3188
intro 20880
intro 20881
mp 420 3188 20882
intro 20883
dne 20884
+ 721 17
= 20886 20508
imp 20887 89
all 20888
imp 20889 89
= 19758 17
imp 20891 89
all 20892
+ 19205 142
= 11505 20894
imp 20895 89
all 20896
imp 20897 89
* 8 17613
+ 20899 127
= 20886 20900
spec 20896 8 3188
* 18 19200
+ 20903 142
= 6293 20904
* 5 17613
+ 20906 127
= 1 728
refl 721
law 20909
subst 20908 721 20907 3188 20910
* 17 19200
+ 20912 142
+ 20913 1
= 20914 20904
* 19200 5
= 1 20916
refl 19758
law 20918
subst 20917 19758 17 3188 20919
subst 1834 17 19758 20920 8006
+ 20913 20916
= 20922 1
* 1 9169
* 5 9169
+ 12128 127
+ 20925 20926
+ 5 20927
+ 6617 20928
+ 20924 20929
+ 1 20930
= 1 20904
= 20904 1
+ 20925 12128
+ 5 20934
+ 6617 20935
+ 20924 20936
+ 1 20937
+ 20938 127
* 5 9235
* 17 9235
+ 20941 13568
+ 17 20942
+ 5589 20943
+ 20940 20944
+ 5 20945
+ 20946 142
= 20947 1
+ 20937 127
+ 1 20949
+ 20945 142
+ 5 20951
= 20952 8
= 20951 1
+ 20936 127
+ 20924 20955
+ 20944 142
+ 20940 20957
+ 20940 1
= 20958 20959
= 20957 1
+ 20935 127
+ 6617 20962
+ 20943 142
+ 5589 20964
= 20965 7710
= 20964 1
+ 20934 127
+ 5 20968
+ 20942 142
+ 17 20970
= 20971 25
+ 20942 1
+ 13568 1
+ 20941 20974
= 20973 20975
* 721 728
* 127 20977
+ 20978 5
+ 20979 1
+ 20978 8
= 20980 20981
all 20982
spec 23 20925 3188
spec 20983 12128 20984
spec 20976 127 20985
refl 20969
law 20987
subst 20972 20968 20927 20986 20988
+ 20943 1
+ 17 20973
= 20990 20991
= 174 12376
all 20993
spec 23 5 3188
spec 20994 20934 20995
spec 20992 127 20996
subst 20967 20969 20928 20989 20997
refl 20963
law 20999
subst 20966 20962 20928 20998 21000
+ 20944 1
+ 5589 20990
= 21002 21003
spec 12172 20935 12173
spec 21004 127 21005
subst 20961 20963 20929 21001 21006
refl 20956
law 21008
subst 20960 20955 20929 21007 21009
+ 20945 1
+ 20940 21002
= 21011 21012
* 17 20977
+ 21014 5
+ 21015 1
+ 21014 8
= 21016 21017
all 21018
spec 23 20924 3188
spec 21019 20936 21020
spec 21013 127 21021
subst 20954 20956 20930 21010 21022
refl 20950
law 21024
subst 20953 20949 20930 21023 21025
+ 20946 1
+ 5 21011
= 21027 21028
spec 23 1 3188
spec 22 20937 21030
spec 21029 127 21031
subst 20948 20950 20931 21026 21032
= 20904 10682
= 20903 1
+ 9169 288
+ 51 21036
* 13 21037
+ 9235 721
+ 51 21039
* 14361 21040
= 21041 1
+ 20924 6617
+ 1 21043
+ 21044 20935
+ 20940 5589
+ 5 21046
+ 21047 20943
= 21048 1
+ 21043 20935
+ 1 21050
+ 21046 20943
+ 5 21052
= 21053 8
+ 21046 1
+ 20940 7710
= 21055 21056
spec 21019 6617 21020
spec 21057 20935 21058
refl 21051
law 21060
subst 21054 21050 20937 21059 21061
+ 21047 1
+ 5 21055
= 21063 21064
spec 22 21043 21030
spec 21065 20935 21066
subst 21049 21051 20938 21062 21067
* 1 21037
* 5 21037
+ 21069 21070
* 5 21040
* 17 21040
+ 21072 21073
= 21074 1
+ 21044 21070
+ 21047 21073
= 21077 21063
= 21073 1
* 5 51
* 5 21036
+ 21080 21081
* 17 21039
+ 8211 21083
= 21084 1
+ 5 21081
+ 17 21083
= 21087 25
+ 9235 1
* 17 21089
+ 20941 70
= 21090 21091
* 127 8
+ 163 546
= 21093 21094
all 21095
spec 74 5 3188
spec 21096 9169 21097
spec 21092 288 21098
refl 21086
law 21100
subst 21088 21081 20934 21099 21101
+ 1 21083
= 21084 21103
spec 53 5 3188
refl 21082
law 21106
subst 21104 21080 5 21105 21107
subst 21085 21086 20935 21102 21108
* 17 246
+ 8211 70
= 21110 21111
spec 21096 51 21097
spec 21112 21036 21113
subst 21079 21082 20935 21109 21114
refl 21076
law 21116
subst 21078 21070 20935 21115 21117
+ 1 21073
= 21074 21119
= 21072 1
* 1 21036
+ 52 21122
* 5 21039
+ 21080 21124
= 21125 1
+ 1 21122
+ 5 21124
= 21128 8
* 5 21089
+ 20940 59
= 21130 21131
spec 74 1 3188
spec 73 9169 21133
spec 21132 288 21134
refl 21127
law 21136
subst 21129 21122 21043 21135 21137
+ 1 21124
= 21125 21139
spec 53 1 3188
refl 21123
law 21142
subst 21140 52 1 21141 21143
subst 21126 21127 21044 21138 21144
* 5 246
+ 21080 59
= 21146 21147
spec 73 51 21133
spec 21148 21036 21149
subst 21121 21123 21044 21145 21150
refl 21071
law 21152
subst 21120 21069 21044 21151 21153
subst 21075 21076 21045 21118 21154
* 14361 1
+ 59 70
= 21156 21157
spec 80 1 3188
spec 79 5 21159
spec 21158 21037 21160
subst 21042 21071 21045 21155 21161
subst 21042 21045 20938 21068 21162
* 13 17613
* 14361 19200
= 21165 21156
= 19200 1
+ 21036 51
+ 21039 51
= 21169 1
+ 9169 11431
+ 9235 246
+ 51 21089
= 21172 21173
+ 20977 8
+ 20977 1
+ 5 21176
= 21175 21177
all 21178
spec 34 9169 3188
spec 21179 51 21180
spec 21174 288 21181
+ 9169 11282
+ 9235 11929
= 21184 21089
spec 14041 51 14042
refl 21183
law 21187
subst 21185 11282 11431 21186 21188
+ 21039 1
+ 9235 10559
= 21190 21191
+ 20977 5
+ 21193 1
= 21194 21175
all 21195
spec 23 9169 3188
spec 21196 288 21197
spec 21192 51 21198
subst 21170 21183 21171 21189 21199
subst 21170 21171 21037 21182 21200
s 21036
= 1 21169
+ 21036 0
s 21204
+ 21039 0
s 21206
= 21207 208
add0 21036
law 21209
refl 21205
law 21211
subst 21208 21204 21036 21210 21212
addS 21036 0
law 21214
subst 21170 21205 21202 21213 21215
refl 21168
law 21217
subst 21203 21168 21202 21216 21218
= 19200 208
= 19199 1
* 11273 288
* 11431 721
= 21223 1
+ 288 9169
spec 14041 9169 14042
+ 17221 9169
* 51 721
+ 21228 9235
+ 1 9235
= 21229 21230
spec 56 288 3188
refl 21227
law 21233
subst 21231 17221 288 21232 21234
* 11431 1
+ 55 1487
= 21236 21237
spec 6283 142 6284
spec 21238 288 21239
subst 21224 21227 21225 21235 21240
subst 21224 21225 21036 21226 21241
= 19199 7717
refl 17612
law 21244
subst 21243 770 11273 11298 21245
subst 21221 21222 21036 21242 21246
refl 17613
law 21248
subst 21220 17612 21036 21247 21249
subst 21167 21202 21168 21219 21250
subst 21167 21168 21037 21201 21251
refl 21164
law 21253
subst 21166 17613 21037 21252 21254
= 20903 19205
refl 20899
law 21257
subst 21256 8 13 14383 21258
subst 21035 21164 21038 21255 21259
subst 21035 21038 20938 21163 21260
refl 20900
law 21262
subst 21034 20899 20938 21261 21263
subst 20933 20939 20931 21033 21264
subst 20932 20900 20931 21265 21263
+ 20928 21044
+ 13568 142
+ 20941 21268
+ 17 21269
+ 21270 21047
= 21271 1
+ 6617 20927
+ 20924 21273
+ 1 21274
+ 5 21275
+ 5589 21269
+ 20940 21277
+ 5 21278
+ 17 21279
= 21280 1
+ 5 21274
+ 1 21282
+ 17 21278
+ 5 21284
= 21285 8
= 21284 1
+ 5 21273
+ 20924 21288
+ 17 21277
+ 20940 21290
= 21291 20959
+ 17 7710
+ 5589 25
= 21293 21294
all 12378
spec 34 5 3188
spec 21296 6617 21297
spec 21295 20927 21298
refl 21289
law 21300
subst 21292 21288 20929 21299 21301
+ 17 20959
+ 20940 25
= 21303 21304
spec 21296 20924 21297
spec 21305 21273 21306
subst 21287 21289 20930 21302 21307
refl 21283
law 21309
subst 21286 21282 20930 21308 21310
spec 21296 1 21297
spec 32 21274 21312
subst 21281 21283 20931 21311 21313
+ 20927 21044
+ 5 21315
+ 21269 21047
+ 17 21317
= 21318 25
= 21317 1
+ 6617 20926
+ 20924 21321
+ 1 21322
+ 20925 21323
+ 5589 21268
+ 20940 21325
+ 5 21326
+ 20941 21327
= 21328 1
+ 20925 21322
+ 1 21330
+ 20941 21326
+ 5 21332
= 21333 8
= 21332 1
+ 20925 21321
+ 20924 21336
+ 20941 21325
+ 20940 21338
= 21339 20959
+ 20941 7710
+ 20941 1
+ 5589 21342
= 21341 21343
+ 20978 1
+ 5 21345
= 20981 21346
all 21347
spec 34 20925 3188
spec 21348 6617 21349
spec 21344 20926 21350
refl 21337
law 21352
subst 21340 21336 21273 21351 21353
+ 20941 20959
+ 20940 21342
= 21355 21356
spec 21348 20924 21349
spec 21357 21321 21358
subst 21335 21337 21274 21354 21359
refl 21331
law 21361
subst 21334 21330 21274 21360 21362
+ 20941 8
+ 5 21342
= 21364 21365
spec 21348 1 21349
spec 21366 21322 21367
subst 21329 21331 21275 21363 21368
+ 20926 21044
+ 20925 21370
+ 21268 21047
+ 20941 21372
= 21373 21342
= 21372 1
+ 6617 127
+ 20924 21376
+ 1 21377
+ 12128 21378
+ 5589 142
+ 20940 21380
+ 5 21381
+ 13568 21382
= 21383 1
+ 12128 21377
+ 1 21385
+ 13568 21381
+ 5 21387
= 21388 8
= 21387 1
+ 12128 21376
+ 20924 21391
+ 13568 21380
+ 20940 21393
= 21394 20959
+ 13568 7710
+ 5589 20974
= 21396 21397
+ 13631 8
+ 13631 1
+ 5 21400
= 21399 21401
all 21402
spec 34 12128 3188
spec 21403 6617 21404
spec 21398 127 21405
refl 21392
law 21407
subst 21395 21391 21321 21406 21408
+ 13568 20959
+ 20940 20974
= 21410 21411
spec 21403 20924 21404
spec 21412 21376 21413
subst 21390 21392 21322 21409 21414
refl 21386
law 21416
subst 21389 21385 21322 21415 21417
+ 13568 8
+ 5 20974
= 21419 21420
spec 21403 1 21404
spec 21421 21377 21422
subst 21384 21386 21323 21418 21423
+ 127 21044
+ 12128 21425
+ 142 21047
+ 13568 21427
= 21428 20974
= 21427 1
+ 127 21043
+ 1 21431
+ 142 21046
+ 5 21433
= 21434 8
= 21433 1
+ 127 6617
+ 20924 21437
+ 142 5589
+ 20940 21439
= 21440 20959
spec 11360 6617 11361
refl 21438
law 21443
subst 21441 21437 21376 21442 21444
+ 142 20959
+ 20940 143
= 21446 21447
spec 11925 20924 11926
spec 21448 6617 21449
subst 21436 21438 21377 21445 21450
refl 21432
law 21452
subst 21435 21431 21377 21451 21453
spec 11925 1 11926
spec 6894 21043 21455
subst 21430 21432 21378 21454 21456
refl 21426
law 21458
subst 21429 21425 21378 21457 21459
+ 21268 1
+ 13568 143
= 21461 21462
+ 13631 5
+ 21464 1
= 21465 21399
all 21466
spec 23 12128 3188
spec 21467 127 21468
spec 21463 21044 21469
subst 21375 21426 21379 21460 21470
subst 21375 21379 21323 21424 21471
refl 21371
law 21473
subst 21374 21370 21323 21472 21474
+ 21269 1
+ 20941 21461
= 21476 21477
spec 20983 20926 20984
spec 21478 21044 21479
subst 21320 21371 21324 21475 21480
subst 21320 21324 21275 21369 21481
refl 21316
law 21483
subst 21319 21315 21275 21482 21484
+ 21270 1
+ 17 21476
= 21486 21487
spec 20994 20927 20995
spec 21488 21044 21489
subst 21272 21316 21276 21485 21490
subst 21272 21276 20931 21314 21491
+ 20928 19758
+ 21270 20916
= 21494 21486
= 20916 1
* 21037 1
* 21040 5
= 21498 1
* 21036 1
+ 55 21500
* 21039 5
+ 369 21502
= 21503 1
+ 1 21500
+ 5 21502
= 21506 8
= 21502 1
+ 9437 1487
* 9235 5
+ 21510 6492
= 21511 1
+ 20924 1487
+ 20940 6492
= 21514 20959
refl 21513
law 21516
subst 21515 1487 6617 7720 21517
= 21511 14661
= 21510 1
* 142 6617
* 288 5589
= 21522 1
* 9410 288
* 12128 1
* 5 1487
= 21525 21526
spec 85 142 9507
spec 21527 288 21528
* 1520 288
* 1485 721
= 21531 7717
refl 21530
law 21533
subst 21532 1520 9410 12227 21534
= 1 21531
spec 9602 1 9603
spec 9422 288 21537
subst 21536 21530 21521 21538 21534
subst 21523 21530 21524 21535 21539
subst 21523 21524 20924 21529 21540
* 288 6492
= 21542 1487
refl 9438
law 21544
subst 21543 1487 6617 7720 21545
* 9235 1
* 288 2781
= 21547 21548
spec 9602 288 9603
spec 21549 1 21550
subst 21520 9438 21521 21546 21551
subst 21520 21521 20924 21541 21552
refl 21509
law 21554
subst 21519 9437 20924 21553 21555
subst 21512 21513 21043 21518 21556
* 21039 1
+ 21547 2781
= 21558 21559
* 21193 1
* 20977 1
+ 21562 59
= 21561 21563
all 21564
spec 80 9169 3188
spec 21565 288 21566
spec 21560 1 21567
subst 21508 21509 21043 21557 21568
refl 21505
law 21570
subst 21507 21500 21043 21569 21571
+ 1 21502
= 21503 21573
spec 56 1 3188
refl 21501
law 21576
subst 21574 55 1 21575 21577
subst 21504 21505 21044 21572 21578
* 21040 1
+ 55 21558
= 21580 21581
spec 6283 21036 6284
spec 21582 1 21583
subst 21499 21501 21044 21579 21584
= 20916 64
subst 21586 17613 21037 21252 20919
subst 21496 21497 21044 21585 21587
refl 21493
law 21589
subst 21495 19758 21044 21588 21590
+ 1 20916
= 20922 21592
= 20913 1
= 20913 10682
= 20912 1
= 20912 70
refl 20906
law 21598
subst 21597 17613 21037 21252 21599
subst 21596 21070 20935 21115 21600
refl 20907
law 21602
subst 21595 20906 20935 21601 21603
subst 21594 20962 20928 20998 21604
+ 20907 19758
refl 21606
law 21607
subst 21593 20907 20928 21605 21608
subst 20923 21493 21267 21591 21609
subst 20923 21267 20931 21492 21610
subst 20923 20931 20900 21266 21611
subst 20915 19758 17 20921 21612
subst 20905 20907 721 20911 21613
mp 20901 20902 21614
intro 21615
mp 20898 3188 21616
intro 21617
gen 21618
mp 20893 3188 21619
intro 21620
dne 21621
mp 20890 3188 21622
intro 21623
gen 21624
mp 417 20885 21625
intro 21626
dne 21627
mp 692 20879 21628
intro 21629
intro 21630
intro 21631
gen 21632
gen 21633
gen 21634
gen 21635
gen 21636
mp 702 20872 21637
intro 21638
* 875 1910
+ 127 21640
= 21641 1
* 1 9125
* 127 127
* 17 21644
* 1 21645
+ 17 2047
+ 5 21647
+ 21646 21648
+ 9490 21649
+ 21643 21650
+ 64 21651
* 5 1910
+ 21653 127
* 21654 770
+ 21655 17
= 1 21656
= 21656 1
+ 21646 21647
+ 9490 21659
+ 21643 21660
+ 64 21661
+ 21662 5
* 5 2042
* 142 142
* 127 21665
* 5 21666
+ 127 9129
+ 21667 21668
+ 9389 21669
+ 21664 21670
+ 9330 21671
+ 21672 17
= 21673 1
+ 21661 5
+ 64 21675
+ 21671 17
+ 9330 21677
+ 9330 1
= 21678 21679
= 21677 1
+ 21660 5
+ 21643 21682
+ 21670 17
+ 21664 21684
+ 21664 1
= 21685 21686
= 21684 1
+ 21659 5
+ 9490 21689
+ 21669 17
+ 9389 21691
+ 9389 1
= 21692 21693
= 21691 1
+ 21647 5
+ 21646 21696
+ 21668 17
+ 21667 21698
+ 21667 1
= 21699 21700
= 21698 1
+ 5 2047
+ 17 21703
+ 127 25
+ 17 128
= 21705 21706
spec 6895 5 6896
spec 21707 2047 21708
+ 2047 5
+ 17 21710
+ 9129 17
+ 127 21712
= 21713 128
+ 9129 1
+ 1 9129
= 21715 21716
spec 15 2047 3188
spec 21717 5 21718
refl 21711
law 21720
subst 21714 21710 21703 21719 21721
+ 21668 1
+ 127 21715
= 21723 21724
spec 6916 2047 6917
spec 21725 5 21726
subst 21702 21711 21704 21722 21727
subst 21702 21704 21648 21709 21728
refl 21697
law 21730
subst 21701 21696 21648 21729 21731
+ 21669 1
+ 21667 21723
= 21733 21734
* 288 288
* 142 21736
* 17 21737
+ 21738 5
+ 21739 1
+ 21738 8
= 21740 21741
all 21742
spec 23 21646 3188
spec 21743 21647 21744
spec 21735 5 21745
subst 21695 21697 21649 21732 21746
refl 21690
law 21748
subst 21694 21689 21649 21747 21749
+ 21670 1
+ 9389 21733
= 21751 21752
* 17 9169
+ 21754 5
+ 21755 1
+ 21754 8
= 21756 21757
all 21758
spec 23 9490 3188
spec 21759 21659 21760
spec 21753 5 21761
subst 21688 21690 21650 21750 21762
refl 21683
law 21764
subst 21687 21682 21650 21763 21765
+ 21671 1
+ 21664 21751
= 21767 21768
* 17 9083
+ 21770 5
+ 21771 1
+ 21770 8
= 21772 21773
all 21774
spec 23 21643 3188
spec 21775 21660 21776
spec 21769 5 21777
subst 21681 21683 21651 21766 21778
refl 21676
law 21780
subst 21680 21675 21651 21779 21781
+ 21672 1
+ 9330 21767
= 21783 21784
+ 21710 1
+ 2047 8
= 21786 21787
all 21788
spec 23 64 3188
spec 21789 21661 21790
spec 21785 5 21791
subst 21674 21676 21652 21782 21792
= 21656 42
= 21655 1
+ 9490 17
+ 64 21796
* 21797 6259
+ 9389 127
+ 9330 21799
* 21800 11273
= 21801 1
+ 64 21643
+ 21803 21660
+ 9330 21664
+ 21805 1
+ 9330 21686
= 21806 21807
spec 21789 21643 21790
spec 21808 21660 21809
* 64 6259
* 21796 6259
+ 21811 21812
* 9330 11273
* 21799 11273
+ 21814 21815
= 21816 1
+ 21803 21812
+ 21805 21815
= 21819 21806
= 21815 1
+ 9490 21646
+ 21822 21647
+ 9389 21667
+ 21824 1
+ 9389 21700
= 21825 21826
spec 21759 21646 21760
spec 21827 21647 21828
* 9490 6259
* 17 6259
+ 21830 21831
* 9389 11273
* 127 11273
+ 21833 21834
= 21835 1
+ 21822 21831
+ 21824 21834
= 21838 21825
= 21834 1
+ 8211 2047
+ 7965 9129
= 21842 21716
refl 21841
law 21844
subst 21843 8211 17 8559 21845
* 127 246
+ 7965 546
= 21847 21848
* 142 8
+ 1518 1520
= 21850 21851
all 21852
spec 74 17 3188
spec 21853 51 21854
spec 21849 127 21855
subst 21840 21841 21647 21846 21856
refl 21837
law 21858
subst 21839 21831 21647 21857 21859
+ 1 21834
= 21835 21861
= 21833 1
* 9490 51
* 9490 127
+ 21864 21865
* 9389 51
* 9389 142
+ 21867 21868
= 21869 1
+ 9490 21865
+ 9389 21868
= 21872 21693
= 21868 1
* 2047 127
* 1 21875
* 9129 142
* 5 21877
= 21878 59
spec 9559 127 9560
refl 21876
law 21881
subst 21879 21875 21645 21880 21882
* 9389 1
* 5 9557
= 21884 21885
spec 85 2047 9507
spec 21886 127 21887
subst 21874 21876 21646 21883 21888
refl 21871
law 21890
subst 21873 21865 21646 21889 21891
+ 1 21868
= 21869 21893
spec 53 9490 3188
refl 21866
law 21896
subst 21894 21864 9490 21895 21897
subst 21870 21871 21822 21892 21898
* 9389 246
+ 21867 21884
= 21900 21901
* 21754 8
* 21754 5
* 21754 1
+ 21904 21905
= 21903 21906
all 21907
spec 74 9490 3188
spec 21908 51 21909
spec 21902 127 21910
subst 21863 21866 21822 21899 21911
refl 21832
law 21913
subst 21862 21830 21822 21912 21914
subst 21836 21837 21823 21860 21915
* 21799 1
+ 21884 546
= 21917 21918
* 21755 1
+ 21905 59
= 21920 21921
all 21922
spec 80 9490 3188
spec 21923 17 21924
spec 21919 6259 21925
subst 21821 21832 21823 21916 21926
subst 21821 21823 21660 21829 21927
refl 21818
law 21929
subst 21820 21812 21660 21928 21930
+ 1 21815
= 21816 21932
= 21814 1
* 64 51
* 64 127
+ 21935 21936
* 9330 51
* 9330 142
+ 21938 21939
= 21940 1
+ 64 21936
+ 9330 21939
= 21943 21679
* 9330 1
* 5 70
= 21945 21946
spec 85 5 9507
spec 21947 127 21948
refl 21942
law 21950
subst 21944 21936 21643 21949 21951
+ 1 21939
= 21940 21953
spec 53 64 3188
refl 21937
law 21956
subst 21954 21935 64 21955 21957
subst 21941 21942 21803 21952 21958
* 9330 246
+ 21938 21945
= 21960 21961
* 2047 8
* 2047 5
+ 21964 9529
= 21963 21965
all 21966
spec 74 64 3188
spec 21967 51 21968
spec 21962 127 21969
subst 21934 21937 21803 21959 21970
refl 21813
law 21972
subst 21933 21811 21803 21971 21973
subst 21817 21818 21804 21931 21974
* 21800 1
+ 21945 21917
= 21976 21977
* 21710 1
+ 9529 59
= 21979 21980
all 21981
spec 80 64 3188
spec 21982 21796 21983
spec 21978 6259 21984
subst 21802 21813 21804 21975 21985
subst 21802 21804 21662 21810 21986
* 21797 332
* 21800 770
= 21989 21976
refl 21988
law 21991
subst 21990 332 6259 12009 21992
* 1 770
= 21655 21994
= 21654 1
+ 64 9490
+ 21997 17
+ 9330 9389
+ 21999 1
+ 9330 21693
= 22000 22001
spec 21789 9490 21790
spec 22002 17 22003
= 21654 6293
= 21653 1
* 1 21703
* 5 25
+ 9330 59
= 22008 22009
spec 73 5 21133
spec 22010 2047 22011
= 21653 59
= 1910 1
= 1910 42
refl 671
law 22016
subst 22015 589 2047 9499 22017
subst 22014 21710 21703 21719 22018
refl 674
law 22020
subst 22013 671 21703 22019 22021
subst 22006 22007 21997 22012 22022
refl 675
law 22024
subst 22005 674 21997 22023 22025
subst 21996 21998 21797 22004 22026
refl 676
law 22028
subst 21995 675 21797 22027 22029
subst 21795 21988 21798 21993 22030
subst 21795 21798 21662 21987 22031
refl 677
law 22033
subst 21794 676 21662 22032 22034
subst 21658 21663 21652 21793 22035
subst 21657 677 21652 22036 22034
+ 21646 21703
+ 9490 22038
+ 21643 22039
+ 64 22040
+ 17 22041
+ 17 9129
+ 21667 22043
+ 9389 22044
+ 21664 22045
+ 9330 22046
+ 127 22047
= 22048 1
+ 17 22040
+ 64 22050
+ 127 22046
+ 9330 22052
= 22053 21679
= 22052 1
+ 17 22039
+ 21643 22056
+ 127 22045
+ 21664 22058
= 22059 21686
= 22058 1
+ 17 22038
+ 9490 22062
+ 127 22044
+ 9389 22064
= 22065 21693
= 22064 1
+ 21646 21704
+ 127 22043
+ 21667 22069
= 22070 21700
refl 22068
law 22072
subst 22071 21704 21648 21709 22073
+ 127 21700
+ 21667 128
= 22075 22076
spec 6895 21646 6896
spec 22077 21703 22078
subst 22067 22068 21649 22074 22079
refl 22063
law 22081
subst 22066 22062 21649 22080 22082
+ 127 21693
+ 9389 128
= 22084 22085
spec 6895 9490 6896
spec 22086 22038 22087
subst 22061 22063 21650 22083 22088
refl 22057
law 22090
subst 22060 22056 21650 22089 22091
+ 127 21686
+ 21664 128
= 22093 22094
spec 6895 21643 6896
spec 22095 22039 22096
subst 22055 22057 21651 22092 22097
refl 22051
law 22099
subst 22054 22050 21651 22098 22100
+ 127 21679
+ 9330 128
= 22102 22103
spec 6895 64 6896
spec 22104 22040 22105
subst 22049 22051 21652 22101 22106
= 21641 128
= 21640 1
+ 1 9028
+ 51 22110
* 22111 21703
+ 5 9126
+ 51 22113
* 22114 22043
= 22115 1
+ 21643 21822
+ 64 22117
+ 21703 22118
+ 21664 21824
+ 9330 22120
+ 22043 22121
= 22122 1
+ 21646 2047
+ 9490 22124
+ 21643 22125
+ 64 22126
+ 5 22127
+ 21667 9129
+ 9389 22129
+ 21664 22130
+ 9330 22131
+ 17 22132
= 22133 1
+ 5 22126
+ 64 22135
+ 17 22131
+ 9330 22137
= 22138 21679
= 22137 1
+ 5 22125
+ 21643 22141
+ 17 22130
+ 21664 22143
= 22144 21686
= 22143 1
+ 5 22124
+ 9490 22147
+ 17 22129
+ 9389 22149
= 22150 21693
+ 17 21700
+ 21667 25
= 22152 22153
spec 21296 21646 21297
spec 22154 2047 22155
refl 22148
law 22157
subst 22151 22147 22038 22156 22158
+ 17 21693
+ 9389 25
= 22160 22161
spec 21296 9490 21297
spec 22162 22124 22163
subst 22146 22148 22039 22159 22164
refl 22142
law 22166
subst 22145 22141 22039 22165 22167
+ 17 21686
+ 21664 25
= 22169 22170
spec 21296 21643 21297
spec 22171 22125 22172
subst 22140 22142 22040 22168 22173
refl 22136
law 22175
subst 22139 22135 22040 22174 22176
+ 17 21679
+ 9330 25
= 22178 22179
spec 21296 64 21297
spec 22180 22126 22181
subst 22134 22136 22041 22177 22182
+ 2047 22118
+ 5 22184
+ 9129 22121
+ 17 22186
= 22187 25
= 22186 1
+ 2047 22117
+ 64 22190
+ 9129 22120
+ 9330 22192
= 22193 21679
= 22192 1
+ 2047 21822
+ 21643 22196
+ 9129 21824
+ 21664 22198
= 22199 21686
= 22198 1
+ 2047 21646
+ 9490 22202
+ 9129 21667
+ 9389 22204
= 22205 21693
spec 21717 21646 21718
refl 22203
law 22208
subst 22206 22202 22124 22207 22209
+ 9129 21693
+ 9389 21715
= 22211 22212
+ 9169 8
+ 9169 1
+ 5 22215
= 22214 22216
all 22217
spec 34 2047 3188
spec 22218 9490 22219
spec 22213 21646 22220
subst 22201 22203 22125 22210 22221
refl 22197
law 22223
subst 22200 22196 22125 22222 22224
+ 9129 21686
+ 21664 21715
= 22226 22227
spec 22218 21643 22219
spec 22228 21822 22229
subst 22195 22197 22126 22225 22230
refl 22191
law 22232
subst 22194 22190 22126 22231 22233
+ 9129 21679
+ 9330 21715
= 22235 22236
spec 22218 64 22219
spec 22237 22117 22238
subst 22189 22191 22127 22234 22239
refl 22185
law 22241
subst 22188 22184 22127 22240 22242
+ 22043 1
+ 17 21715
= 22244 22245
spec 20994 2047 20995
spec 22246 22118 22247
subst 22123 22185 22128 22243 22248
subst 22123 22128 22041 22183 22249
* 51 21703
* 22110 21703
+ 22251 22252
* 51 22043
* 22113 22043
+ 22254 22255
= 22256 1
+ 21703 22252
+ 22043 22255
= 22259 22244
= 22255 1
+ 21643 21646
+ 21997 22262
+ 21664 21667
+ 21999 22264
= 22265 1
+ 9490 22262
+ 64 22267
+ 9389 22264
+ 9330 22269
= 22270 21679
+ 9389 21686
+ 21664 21693
= 22272 22273
+ 21754 1
+ 5 22275
= 21757 22276
all 22277
spec 34 9490 3188
spec 22278 21643 22279
spec 22274 21646 22280
refl 22268
law 22282
subst 22271 22267 22117 22281 22283
spec 22002 22262 22003
subst 22266 22268 22118 22284 22285
* 9028 21703
+ 22007 22287
* 5 22043
* 9126 22043
+ 22289 22290
= 22291 1
+ 21997 22287
+ 21999 22290
= 22294 22000
= 22290 1
* 9028 5
* 9028 2047
+ 22297 22298
* 9126 17
* 9126 9129
+ 22300 22301
= 22302 1
+ 21643 22298
+ 21664 22301
= 22305 21686
= 22301 1
* 127 2047
* 1 22308
* 142 9129
* 5 22310
= 22311 59
= 22310 1
* 589 127
* 1909 142
= 22315 9410
refl 22314
law 22317
subst 22316 589 2047 9499 22318
= 1 22315
* 142 546
= 9477 22321
spec 9423 17 9424
spec 22322 127 22323
subst 22320 22314 22308 22324 22318
subst 22313 22314 21875 22319 22325
subst 22313 21875 21645 21880 22326
refl 22309
law 22328
subst 22312 22308 21645 22327 22329
spec 9506 2047 9508
subst 22307 22309 21646 22330 22331
refl 22304
law 22333
subst 22306 22298 21646 22332 22334
+ 1 22301
= 22302 22336
= 22300 1
* 1 163
* 5 161
= 22340 59
refl 22339
law 22342
subst 22341 163 9125 9413 22343
spec 9506 5 9508
subst 22338 22339 21643 22344 22345
refl 22299
law 22347
subst 22337 22297 21643 22346 22348
subst 22303 22304 22262 22335 22349
* 9126 25
+ 22300 9504
= 22351 22352
* 2037 8
* 2037 5
* 2037 1
+ 22355 22356
= 22354 22357
all 22358
spec 74 9028 3188
spec 22359 5 22360
spec 22353 2047 22361
subst 22296 22299 22262 22350 22362
refl 22293
law 22364
subst 22295 22287 22262 22363 22365
+ 1 22290
= 22291 22367
refl 22288
law 22369
subst 22368 22007 21997 22012 22370
subst 22292 22293 22263 22366 22371
* 22113 1
+ 59 9504
= 22373 22374
spec 79 9028 21159
spec 22375 21703 22376
subst 22261 22288 22263 22372 22377
subst 22261 22263 22118 22286 22378
refl 22258
law 22380
subst 22260 22252 22118 22379 22381
+ 1 22255
= 22256 22383
= 22254 1
* 51 2047
+ 369 22386
* 51 9129
+ 16374 22388
= 22389 1
+ 5 22386
+ 17 22388
= 22392 25
spec 56 2047 3188
refl 22391
law 22395
subst 22393 22386 2047 22394 22396
+ 1 22388
= 22389 22398
spec 56 5 3188
refl 22387
law 22401
subst 22399 369 5 22400 22402
subst 22390 22391 21703 22397 22403
* 51 25
+ 16374 55
= 22405 22406
* 51 8
+ 369 55
= 22408 22409
all 22410
spec 74 51 3188
spec 22411 5 22412
spec 22407 2047 22413
subst 22385 22387 21703 22404 22414
refl 22253
law 22416
subst 22384 22251 21703 22415 22417
subst 22257 22258 22119 22382 22418
* 22114 1
+ 55 22373
= 22420 22421
spec 6283 22110 6284
spec 22422 21703 22423
subst 22116 22253 22119 22419 22424
subst 22116 22119 22041 22250 22425
* 22111 671
* 22114 1910
= 22428 22420
refl 22427
law 22430
subst 22429 671 21703 22019 22431
* 1 1910
= 21640 22433
= 875 1
+ 22110 51
+ 22113 51
= 22437 1
+ 51 9028
+ 1 22439
+ 5 246
= 22441 6952
spec 34 1 3188
spec 33 51 22443
spec 22442 9028 22444
+ 9028 51
+ 1 22446
+ 9126 51
+ 5 22448
= 22449 8
+ 9126 1
+ 1 9126
= 22451 22452
spec 15 9028 3188
spec 22453 51 22454
refl 22447
law 22456
subst 22450 22446 22439 22455 22457
+ 22113 1
+ 5 22451
= 22459 22460
spec 22 9028 21030
spec 22461 51 22462
subst 22438 22447 22440 22458 22463
subst 22438 22440 22111 22445 22464
s 22110
= 1 22437
+ 22110 0
s 22468
+ 22113 0
s 22470
= 22471 208
add0 22110
law 22473
refl 22469
law 22475
subst 22472 22468 22110 22474 22476
addS 22110 0
law 22478
subst 22438 22469 22466 22477 22479
refl 22436
law 22481
subst 22467 22436 22466 22480 22482
= 875 208
= 777 1
* 11273 5
= 22486 1
+ 369 1518
= 22488 1
+ 1 546
+ 5 1518
= 22491 8
refl 22490
law 22493
subst 22492 546 9028 9513 22494
+ 1 1518
= 22488 22496
refl 6277
law 22498
subst 22497 55 1 21575 22499
subst 22489 22490 22110 22495 22500
* 11273 1
+ 55 1520
= 22502 22503
spec 6283 127 6284
spec 22504 1 22505
subst 22487 6277 22110 22501 22506
= 777 64
refl 337
law 22509
subst 22508 332 6259 12009 22510
subst 22485 6276 22110 22507 22511
refl 670
law 22513
subst 22484 337 22110 22512 22514
subst 22435 22466 22436 22483 22515
subst 22435 22436 22111 22465 22516
refl 672
law 22518
subst 22434 670 22111 22517 22519
subst 22109 22427 22112 22432 22520
subst 22109 22112 22041 22426 22521
refl 673
law 22523
subst 22108 672 22041 22522 22524
subst 21642 22042 21652 22107 22525
subst 21642 21652 677 22037 22526
gen 22527
gen 22528
gen 22529
gen 22530
mp 682 21639 22531
intro 22532
imp 354 20480
all 22534
imp 22535 89
all 22536
imp 22537 89
imp 219 22538
all 22539
spec 22539 1 3188
spec 107 1 3188
mp 107 22541 22542
intro 22543
imp 336 20480
all 22545
imp 22546 89
all 22547
imp 22548 89
imp 615 22549
imp 22539 22550
all 22551
= 7 0
imp 22553 89
all 22554
imp 22555 89
imp 22556 660
all 22557
imp 22558 89
all 22559
imp 22560 89
imp 112 22561
ind 22539
s 10576
* 22564 1
* 500 0
s 22566
= 22565 22567
imp 22568 89
all 22569
imp 22570 89
imp 22556 22571
all 22572
spec 22559 0 3188
spec 196 1 3188
imp 112 201
imp 19078 22576
spec 9757 0 9758
spec 22577 1 22578
mp 22556 22579 3188
mp 112 22580 10788
mp 195 22575 22581
intro 22582
dne 22583
intro 22584
gen 22585
mp 22573 22574 22586
intro 22587
intro 22588
mp 22562 22563 22589
spec 19717 5 19718
mp 117 22591 19720
mp 615 22592 3188
mp 219 3188 22593
* 19200 17
s 22595
= 20490 22596
imp 22597 89
all 22598
imp 22599 89
imp 9742 22600
all 22601
imp 22602 89
all 22603
imp 22604 89
* 620 5
= 22606 20683
imp 22607 89
all 22608
imp 22609 89
imp 22610 89
all 22611
* 723 5
= 22613 20694
imp 22614 89
all 22615
imp 22616 89
imp 22617 89
all 22618
imp 22619 89
imp 1877 22620
imp 20630 22621
imp 19198 22622
imp 9800 22623
imp 10567 2366
imp 250 22625
all 22626
* 894 5
s 20719
= 22628 22629
imp 22630 89
all 22631
imp 22632 89
imp 22633 89
all 22634
imp 22635 89
imp 615 22636
imp 9729 22637
imp 22627 22638
imp 3816 22639
all 22640
imp 604 2461
imp 250 22642
all 22643
* 927 5
* 16920 1
s 22646
= 22645 22647
imp 22648 89
all 22649
imp 22650 89
imp 22651 89
all 22652
imp 22653 89
imp 615 22654
imp 611 22655
imp 22644 22656
imp 9837 22657
all 22658
all 22659
spec 636 127 3188
spec 22660 17 22661
spec 22641 17 22662
spec 22624 5 22663
mp 600 22664 3188
mp 607 22665 3188
spec 107 17 3188
mp 9636 22666 22667
mp 949 22668 3188
= 7 772
imp 22670 89
all 22671
imp 22672 89
* 20812 17
s 22674
= 20840 22675
imp 22676 89
all 22677
imp 22678 89
imp 22673 22679
all 22680
imp 22681 89
all 22682
imp 22683 89
= 7 1237
imp 22685 89
all 22686
imp 22687 89
* 19468 1
* 19499 17
s 22690
= 22689 22691
imp 22692 89
all 22693
imp 22694 89
imp 22688 22695
all 22696
imp 22697 89
all 22698
imp 22699 89
* 142 22675
+ 22701 17
* 20812 22702
s 22703
= 20840 22704
imp 22705 89
all 22706
imp 22707 89
imp 22673 22708
all 22709
* 17 20683
+ 22711 1
spec 22698 22712 3188
* 927 1
= 22714 5
imp 22715 89
all 22716
imp 22717 89
s 20916
* 20539 22719
* 127 22719
+ 22721 5
* 19200 22722
s 22723
= 1 22704
* 20812 1
s 22726
* 142 22727
+ 22728 1
* 20812 22729
s 22730
* 20814 22727
= 22731 22732
* 19499 1
s 22734
* 5 22735
+ 22736 1
* 19499 22737
s 22738
* 19499 5
s 22740
* 22741 22735
= 22739 22742
all 22743
spec 647 19200 3188
spec 22744 127 22745
spec 22733 5 22746
refl 22724
law 22748
subst 22725 22724 22720 22747 22749
imp 9963 89
* 20814 22675
= 20840 22752
imp 22753 89
all 22754
imp 22755 89
* 19499 288
s 22757
= 22714 22758
imp 22759 89
all 22760
imp 22761 89
* 22758 5
= 22714 22763
imp 22764 89
all 22765
imp 22766 89
imp 22762 22767
= 20764 17
imp 22769 89
all 22770
imp 22771 89
= 20764 69
imp 22773 89
all 22774
imp 22775 89
imp 22772 22776
all 22777
* 208 721
s 22779
spec 557 22780 3188
spec 22778 20539 22781
spec 22768 22719 22782
= 22689 22758
imp 22784 89
all 22785
imp 22786 89
imp 10102 22787
spec 22788 1 3188
spec 224 142 20435
spec 559 142 9743
mp 22673 22791 3188
mp 18627 22790 22792
mp 22751 22793 3188
mp 1918 22789 22794
mp 20844 22783 22795
mp 22756 3188 22796
intro 22797
* 19499 127
s 22799
* 22758 22800
= 22689 22801
imp 22802 89
all 22803
imp 22804 89
subst 8125 1 142 3188 8129
* 1237 899
s 22807
* 22808 1
= 22809 5
imp 22810 89
all 22811
imp 22812 89
* 22719 20539
= 1 22752
* 20814 1
* 1 20814
= 22816 22817
spec 66 20539 3188
spec 22818 22719 22819
refl 22720
law 22821
subst 22815 22720 22814 22820 22822
* 16872 1
= 22824 22675
imp 22825 89
all 22826
imp 22827 89
= 22809 22800
imp 22829 89
all 22830
imp 22831 89
* 22800 5
= 22809 22833
imp 22834 89
all 22835
imp 22836 89
imp 22832 22837
* 967 932
s 22839
* 22840 1
= 22841 17
imp 22842 89
all 22843
imp 22844 89
= 22841 69
imp 22846 89
all 22847
imp 22848 89
imp 22845 22849
all 22850
spec 557 16820 3188
spec 22851 22719 22852
spec 22838 20539 22853
* 16820 17
= 22855 22719
spec 22826 17 3188
mp 22856 22857 3188
intro 22858
mp 22828 22854 22859
subst 22813 22814 22720 22823 22860
subst 22805 142 1 22806 22861
mp 22756 3188 22862
intro 22863
mp 22751 22798 22864
intro 22865
dne 22866
subst 22718 22720 22724 22750 22867
intro 22868
gen 22869
mp 22710 22713 22870
intro 22871
mp 22700 3188 22872
intro 22873
gen 22874
mp 22609 3188 22875
intro 22876
dne 22877
mp 22684 3188 22878
intro 22879
gen 22880
mp 22612 22669 22881
intro 22882
dne 22883
mp 22605 3188 22884
intro 22885
gen 22886
mp 22537 22594 22887
intro 22888
dne 22889
intro 22890
intro 22891
gen 22892
mp 22552 22590 22893
mp 22540 22544 22894
intro 22895
intro 22896
gen 22897
gen 22898
mp 669 22533 22899
intro 22900
s 163
* 17 22902
+ 22903 5
* 127 22904
s 22905
= 22906 1
* 17 17
* 5 22908
* 1 22909
+ 9024 9330
+ 22910 22911
+ 51 22912
s 589
* 22914 22902
= 1 22915
= 22915 1
+ 51 9330
+ 51 9024
* 22918 22919
+ 51 2047
+ 51 9125
* 22921 22922
= 22923 1
+ 22910 9330
+ 22919 22925
* 5 21645
+ 22927 2047
+ 22922 22928
= 22929 1
+ 9024 22925
+ 51 22931
+ 9125 22928
+ 51 22933
= 22934 246
+ 22927 1
+ 9125 22936
+ 9125 1
+ 22927 22938
= 22937 22939
+ 2042 8
+ 2042 1
+ 5 22942
= 22941 22943
all 22944
spec 34 9024 3188
spec 22945 22910 22946
spec 22940 9330 22947
refl 22932
law 22949
subst 22935 22931 22912 22948 22950
+ 22922 1
+ 51 22938
= 22952 22953
spec 6954 9024 6955
spec 22954 22925 22955
subst 22930 22932 22913 22951 22956
* 51 22919
* 9330 22919
+ 22958 22959
* 51 22922
* 2047 22922
+ 22961 22962
= 22963 1
+ 22919 22959
+ 22922 22962
= 22966 22952
= 22962 1
+ 9330 22910
+ 2047 1
+ 1 2047
= 22970 22971
spec 15 9330 3188
spec 22972 22910 22973
* 9330 9024
+ 21938 22975
* 2047 51
* 2047 9125
+ 22977 22978
= 22979 1
+ 9330 22975
+ 2047 22978
= 22982 22970
= 22978 1
* 1 22908
* 5 22985
* 5 21644
* 17 22987
= 22988 1
* 64 22908
spec 21947 22908 21948
* 59 22908
* 69 21644
* 1 21644
= 22993 22994
= 70 9024
spec 66 5 3188
spec 22996 1 22997
refl 22992
law 22999
subst 22995 59 64 22998 23000
= 1 22993
spec 9404 1 9405
spec 84 22908 23003
subst 23002 22992 22986 23004 23000
subst 22989 22992 22990 23001 23005
subst 22989 22990 22910 22991 23006
* 17 9024
* 5 23008
* 127 9125
* 17 23010
= 23011 70
= 23010 1
* 9024 17
spec 9536 17 9537
* 70 17
* 163 127
= 23017 9028
refl 23016
law 23019
subst 23018 70 9024 9031 23020
= 1 23017
spec 9403 17 9547
subst 23022 23016 23008 23023 23020
subst 23013 23016 23014 23021 23024
subst 23013 23014 22985 23015 23025
refl 23009
law 23027
subst 23012 23008 22985 23026 23028
spec 13704 9024 13705
subst 22984 23009 22986 23029 23030
subst 22984 22986 22910 23007 23031
refl 22981
law 23033
subst 22983 22975 22910 23032 23034
+ 1 22978
= 22979 23036
spec 53 9330 3188
refl 22976
law 23039
subst 23037 21938 9330 23038 23040
subst 22980 22981 22969 23035 23041
* 2047 246
+ 22977 9529
= 23043 23044
* 9129 8
+ 9391 9557
= 23046 23047
all 23048
spec 74 9330 3188
spec 23049 51 23050
spec 23045 9024 23051
subst 22968 22976 22969 23042 23052
subst 22968 22969 22925 22974 23053
refl 22965
law 23055
subst 22967 22959 22925 23054 23056
+ 1 22962
= 22963 23058
= 22961 1
* 51 51
* 51 9024
+ 23061 23062
* 51 9125
+ 23061 23064
= 23065 1
+ 51 23062
+ 51 23064
= 23068 246
spec 56 9024 3188
refl 23067
law 23071
subst 23069 23062 9024 23070 23072
+ 1 23064
= 23065 23074
spec 56 51 3188
refl 23063
law 23077
subst 23075 23061 51 23076 23078
subst 23066 23067 22919 23073 23079
* 51 246
+ 23061 55
= 23081 23082
spec 22411 51 22412
spec 23083 9024 23084
subst 23060 23063 22919 23080 23085
refl 22960
law 23087
subst 23059 22958 22919 23086 23088
subst 22964 22965 22926 23057 23089
* 22921 1
+ 55 9529
= 23091 23092
spec 6283 9330 6284
spec 23093 22919 23094
subst 22924 22960 22926 23090 23095
subst 22924 22926 22913 22957 23096
* 22918 638
* 22921 22902
= 23099 23091
= 22902 1
+ 9024 51
+ 1 9125
= 22938 23103
spec 15 9024 3188
spec 23104 51 23105
s 9024
+ 9125 51
= 1 23108
= 23108 1
+ 9024 0
s 23111
+ 9125 0
s 23113
= 23114 208
add0 9024
law 23116
refl 23112
law 23118
subst 23115 23111 9024 23117 23119
addS 9024 0
law 23121
subst 23110 23112 23107 23120 23122
refl 23102
law 23124
subst 23109 23102 23107 23123 23125
= 22902 208
refl 638
law 23128
subst 23127 70 9024 9031 23129
subst 23101 23107 23102 23126 23130
subst 23101 23102 22919 23106 23131
refl 23098
law 23133
subst 23100 638 22919 23132 23134
* 1 22902
= 22915 23136
= 22914 1
+ 9330 51
spec 22972 51 22973
s 9330
+ 2047 51
= 1 23142
= 23142 1
+ 9330 0
s 23145
+ 2047 0
s 23147
= 23148 208
add0 9330
law 23150
refl 23146
law 23152
subst 23149 23145 9330 23151 23153
addS 9330 0
law 23155
subst 23144 23146 23141 23154 23156
refl 23139
law 23158
subst 23143 23139 23141 23157 23159
= 22914 208
refl 643
law 23162
subst 23161 69 9330 13710 23163
subst 23138 23141 23139 23160 23164
subst 23138 23139 22918 23140 23165
refl 644
law 23167
subst 23137 643 22918 23166 23168
subst 22917 23098 22920 23135 23169
subst 22917 22920 22913 23097 23170
subst 22916 644 22913 23171 23168
+ 22912 51
+ 9125 2047
+ 22927 23174
+ 23175 51
= 23176 1
+ 51 22911
+ 22910 23178
+ 22927 246
+ 51 22936
= 23180 23181
* 17 21666
+ 23183 8
+ 23183 1
+ 5 23185
= 23184 23186
all 23187
spec 34 22910 3188
spec 23188 51 23189
spec 23182 22911 23190
+ 22911 51
+ 22910 23192
+ 23174 51
+ 22927 23194
= 23195 22936
= 23194 1
+ 9024 22918
+ 9125 246
= 23199 22953
spec 22945 51 22946
spec 23200 9330 23201
+ 9024 23139
+ 9125 23142
= 23204 22938
refl 23203
law 23206
subst 23205 23139 22918 23140 23207
+ 23174 1
+ 9125 22970
= 23209 23210
+ 2042 5
+ 23212 1
= 23213 22941
all 23214
spec 23 9024 3188
spec 23215 9330 23216
spec 23211 51 23217
subst 23197 23203 23198 23208 23218
subst 23197 23198 23178 23202 23219
refl 23193
law 23221
subst 23196 23192 23178 23220 23222
+ 23175 1
+ 22927 23209
= 23224 23225
+ 23183 5
+ 23227 1
= 23228 23184
all 23229
spec 23 22910 3188
spec 23230 22911 23231
spec 23226 51 23232
subst 23177 23193 23179 23223 23233
subst 23177 23179 22913 23191 23234
s 22912
= 1 23176
+ 22912 0
s 23238
+ 23175 0
s 23240
= 23241 208
add0 22912
law 23243
refl 23239
law 23245
subst 23242 23238 22912 23244 23246
addS 22912 0
law 23248
subst 23177 23239 23236 23247 23249
refl 23173
law 23251
subst 23237 23173 23236 23250 23252
= 22906 208
= 22905 1
* 1 9330
+ 23256 5
+ 1 23257
* 17 23258
* 5 2047
+ 23260 17
+ 5 23261
* 127 23262
= 23263 1
* 17 23257
+ 70 23265
* 127 23261
+ 163 23267
= 23268 1
+ 9024 23265
+ 9125 23267
= 23271 22938
= 23267 1
* 17 23256
+ 23274 69
* 127 23260
+ 23276 589
= 23277 1
+ 22910 69
+ 22927 589
= 23280 22936
refl 23279
law 23282
subst 23281 69 9330 13710 23283
+ 1 589
= 23277 23285
= 23276 1
* 17 9330
* 1 23288
* 5 22308
= 23290 59
= 22308 1
* 9330 17
spec 13704 17 13705
* 69 17
= 22314 9028
refl 23295
law 23297
subst 23296 69 9330 13710 23298
= 1 22314
spec 13715 17 13716
subst 23300 23295 23288 23301 23298
subst 23292 23295 23293 23299 23302
subst 23292 23293 22909 23294 23303
refl 23289
law 23305
subst 23291 23288 22909 23304 23306
* 9024 9330
spec 9536 9330 9537
* 70 9330
* 163 2047
= 23311 9490
refl 23310
law 23313
subst 23312 70 9024 9031 23314
= 1 23311
spec 9403 9330 9547
subst 23316 23310 23274 23317 23314
subst 23287 23310 23308 23315 23318
subst 23287 23308 23289 23309 23319
subst 23287 23289 22910 23307 23320
refl 23275
law 23322
subst 23286 23274 22910 23321 23323
subst 23278 23279 22925 23284 23324
+ 23260 1
* 127 23326
+ 23276 546
= 23327 23328
spec 21853 23256 21854
spec 23329 5 23330
subst 23273 23275 22925 23325 23331
refl 23270
law 23333
subst 23272 23265 22925 23332 23334
+ 1 23267
= 23268 23336
refl 23266
law 23338
subst 23337 70 9024 9031 23339
subst 23269 23270 22931 23335 23340
spec 21853 1 21854
spec 21095 23257 23342
subst 23264 23266 22931 23341 23343
subst 23264 22931 22912 22948 23344
= 22905 546
= 22904 1
+ 23257 1
+ 23261 5
= 23349 1
+ 23256 13
+ 23260 8
+ 5 23326
= 23352 23353
* 17 9129
+ 23355 8
+ 23355 1
+ 5 23357
= 23356 23358
all 23359
spec 34 23256 3188
spec 23360 1 23361
spec 23354 5 23362
+ 23256 8
+ 23260 18
= 23365 23326
refl 23364
law 23367
subst 23366 8 13 14383 23368
+ 23261 1
+ 23260 25
= 23370 23371
+ 23355 5
+ 23373 1
= 23374 23356
all 23375
spec 23 23256 3188
spec 23376 5 23377
spec 23372 1 23378
subst 23350 23364 23351 23369 23379
subst 23350 23351 23258 23363 23380
= 22904 13
= 22903 1
* 5 22919
* 17 22922
= 23385 1
+ 5 23256
spec 10174 23256 10175
* 5 9024
+ 21080 23389
* 17 9125
+ 8211 23391
= 23392 1
+ 5 23389
+ 17 23391
= 23395 25
= 23391 1
* 64 17
spec 21947 17 21948
* 59 17
* 69 127
= 23401 9028
refl 23400
law 23403
subst 23402 59 64 22998 23404
= 1 23401
spec 84 17 23003
subst 23406 23400 23389 23407 23404
subst 23397 23400 23398 23405 23408
subst 23397 23398 23256 23399 23409
refl 23394
law 23411
subst 23396 23389 23256 23410 23412
+ 1 23391
= 23392 23414
refl 23390
law 23416
subst 23415 21080 5 21105 23417
subst 23393 23394 23387 23413 23418
spec 21112 9024 21113
subst 23386 23390 23387 23419 23420
subst 23386 23387 23257 23388 23421
= 22903 70
refl 639
law 23424
subst 23423 638 22919 23132 23425
subst 23383 23384 23257 23422 23426
refl 640
law 23428
subst 23382 639 23257 23427 23429
subst 23347 23348 23258 23381 23430
refl 641
law 23432
subst 23346 640 23258 23431 23433
subst 23255 23259 22912 23345 23434
refl 642
law 23436
subst 23254 641 22912 23435 23437
subst 22907 23236 23173 23253 23438
subst 22907 23173 22913 23235 23439
subst 22907 22913 644 23172 23440
gen 23441
gen 23442
gen 23443
mp 648 22901 23444
intro 23445
* 15486 5
* 16820 1
s 23448
= 23447 23449
imp 23450 89
all 23451
imp 23452 89
imp 23453 89
all 23454
imp 23455 89
= 58 288
imp 23457 89
all 23458
spec 19197 208 3188
spec 330 1 3188
mp 330 23460 23461
= 128 142
imp 23463 89
all 23464
imp 23465 89
spec 9750 127 9759
+ 208 5
= 23468 17
spec 352 5 3188
+ 6 17
= 23471 1
+ 51 13
+ 183 5
= 1 23474
= 23474 1
+ 6257 5
= 23477 1
+ 51 18
= 23479 246
refl 6952
law 23481
subst 23480 8 13 14383 23482
+ 6257 1
+ 51 25
= 23484 23485
spec 6954 5 6955
spec 23486 1 23487
subst 23478 6952 23473 23483 23488
= 23474 13
= 183 1
+ 5 51
spec 10174 51 10175
= 1 6292
= 6292 1
s 8223
= 6301 208
refl 23496
law 23498
subst 23497 8223 5 8225 23499
addS 5 0
law 23501
subst 23495 23496 6 23500 23502
refl 23492
law 23504
subst 23494 23492 6 23503 23505
subst 23491 23492 6279 23493 23506
refl 7
law 23508
subst 23490 6 6279 23507 23509
subst 23476 6951 23473 23489 23510
subst 23475 7 23473 23511 23509
+ 246 5
spec 6954 1 6955
spec 6953 5 23514
= 23471 42
= 6 1
+ 1 51
spec 15 1 3188
spec 14 51 23519
= 1 23492
= 23492 1
+ 1 0
s 23523
= 23496 208
add0 1
law 23526
refl 23524
law 23528
subst 23525 23523 1 23527 23529
addS 1 0
law 23531
subst 23522 23524 208 23530 23532
refl 23518
law 23534
subst 23521 23518 208 23533 23535
subst 23517 23518 246 23520 23536
refl 23468
law 23538
subst 23516 208 246 23537 23539
subst 23472 23513 23473 23515 23540
subst 23472 23473 7 23512 23541
subst 23472 7 17 3188 23542
mp 23469 23470 23543
intro 23544
mp 354 23467 23545
mp 23466 23546 3188
mp 1877 23462 23547
* 15569 5
s 22824
= 23549 23550
imp 23551 89
all 23552
imp 23553 89
imp 23554 89
all 23555
imp 23556 89
* 15486 1
* 15485 15485
* 15485 23559
s 23560
= 23558 23561
imp 23562 89
all 23563
= 246 15485
imp 23565 89
all 23566
imp 23567 89
spec 587 616 3188
= 246 777
imp 23570 89
all 23571
imp 23572 89
imp 250 23573
imp 10510 23574
spec 544 183 3188
spec 23575 288 23576
mp 10506 23577 20661
mp 3816 23578 3188
mp 23568 23569 23579
* 15624 5
s 22809
= 23581 23582
imp 23583 89
all 23584
imp 23585 89
imp 23586 89
all 23587
imp 23588 89
* 770 17
* 770 15568
* 23590 23591
+ 23592 5
* 15569 23593
= 23594 23550
imp 23595 89
all 23596
imp 23597 89
* 332 15485
* 5025 23599
+ 23600 1
spec 23587 23601 3188
* 15486 23601
* 16820 23600
s 23604
= 23603 23605
spec 23596 23600 3188
= 23594 1
* 15486 23600
+ 23609 23558
* 15569 23592
+ 23611 23549
= 23612 1
+ 23609 23561
* 15568 15568
* 15568 23615
s 23616
+ 23611 23617
= 23618 1
* 722 23600
s 23620
+ 23609 23621
* 17409 23592
s 23623
+ 23611 23624
= 23625 1
+ 15486 722
* 23627 23600
s 23628
+ 15569 17409
* 23630 23592
s 23631
* 1 23592
s 23633
= 23632 23634
= 1 16872
= 16872 1
+ 332 183
* 23638 721
s 23639
+ 770 332
* 23641 728
s 23642
= 23643 1
+ 15485 722
s 23645
= 1 23630
+ 15569 1
+ 15568 1
s 23649
= 23648 23650
spec 11 15485 3188
spec 23651 722 23652
refl 23627
law 23654
subst 23647 23627 23646 23653 23655
= 23643 208
* 23641 1
+ 780 337
= 23658 23659
+ 772 5
* 23661 1
+ 19923 59
= 23662 23663
all 23664
spec 80 332 3188
spec 23665 183 23666
spec 23660 721 23667
refl 23640
law 23669
subst 23657 23639 23645 23668 23670
subst 23644 23646 23627 23656 23671
s 7694
= 16872 23673
+ 332 17
s 23675
= 1 23641
addS 332 17
law 23678
refl 23638
law 23680
subst 23677 23638 23676 23679 23681
= 772 208
+ 770 127
= 1 23684
refl 23675
law 23686
subst 23685 23675 142 3188 23687
refl 770
law 23689
subst 23683 142 23675 23688 23690
subst 11272 23676 23638 23682 23691
refl 16820
law 23693
subst 23674 770 23638 23692 23694
subst 23637 23640 23627 23672 23695
subst 23636 16820 23627 23696 23694
refl 23629
law 23698
subst 23635 23627 16820 23697 23699
+ 23609 23620
s 23701
+ 23611 23623
s 23703
= 23704 208
= 1 23631
* 23630 1
* 15569 1
* 17409 1
+ 23708 23709
= 23707 23710
+ 15624 5
* 23712 1
* 15624 1
+ 23714 59
= 23713 23715
all 23716
spec 80 15486 3188
spec 23717 722 23718
spec 23711 23600 23719
refl 23628
law 23721
subst 23706 23628 23701 23720 23722
refl 23702
law 23724
subst 23705 23701 23628 23723 23725
addS 23609 23620
law 23727
subst 23626 23702 23629 23726 23728
subst 23626 23629 23605 23700 23729
+ 23611 208
= 23618 23731
= 1 23623
= 23623 1
* 183 5025
* 721 23599
* 23735 23736
* 728 23591
* 1 23738
= 23739 23616
* 332 23590
= 1 23741
= 23741 1
* 332 10588
* 332 17
* 770 23745
= 23746 780
refl 23744
law 23748
subst 23747 10588 721 3188 23749
+ 23260 9125
+ 9330 23751
+ 5 23752
= 1 23746
= 23746 1
+ 5 9330
* 6259 23756
* 11273 21647
= 23758 1
+ 23756 23751
+ 21647 1
+ 17 22970
= 23761 23762
spec 20994 9330 20995
spec 23763 23751 23764
* 51 23756
* 127 23756
+ 23766 23767
* 51 21647
* 142 21647
+ 23769 23770
= 23771 1
+ 23756 23767
+ 21647 23770
= 23774 23761
= 23770 1
+ 9125 23260
+ 1 2042
= 22942 23778
spec 15 9125 3188
spec 23779 23260 23780
* 127 9330
+ 163 23782
* 142 2047
+ 161 23784
= 23785 1
+ 9125 23782
+ 2042 23784
= 23788 22942
= 23784 1
* 5 589
* 17 1909
= 23792 70
refl 23791
law 23794
subst 23793 589 2047 9499 23795
* 9125 17
spec 9400 17 9406
* 163 17
* 161 127
= 23800 9028
refl 23799
law 23802
subst 23801 163 9125 9413 23803
= 1 23800
spec 9419 17 9425
subst 23805 23799 23782 23806 23803
subst 23790 23799 23797 23804 23807
subst 23790 23797 23791 23798 23808
subst 23790 23791 23260 23796 23809
refl 23787
law 23811
subst 23789 23782 23260 23810 23812
+ 1 23784
= 23785 23814
refl 23783
law 23816
subst 23815 163 9125 9413 23817
subst 23786 23787 23777 23813 23818
* 142 25
+ 161 1520
= 23820 23821
all 12234
spec 74 127 3188
spec 23823 5 23824
spec 23822 9330 23825
subst 23776 23783 23777 23819 23826
subst 23776 23777 23751 23781 23827
refl 23773
law 23829
subst 23775 23767 23751 23828 23830
+ 1 23770
= 23771 23832
= 23769 1
* 51 9330
+ 369 23835
+ 16374 22386
= 23837 1
+ 5 23835
+ 17 22386
= 23840 25
spec 56 9330 3188
refl 23839
law 23843
subst 23841 23835 9330 23842 23844
+ 1 22386
= 23837 23846
refl 23836
law 23848
subst 23847 369 5 22400 23849
subst 23838 23839 23756 23845 23850
spec 22407 9330 22413
subst 23834 23836 23756 23851 23852
refl 23768
law 23854
subst 23833 23766 23756 23853 23855
subst 23772 23773 23760 23831 23856
spec 22504 23756 22505
subst 23759 23768 23760 23857 23858
subst 23759 23760 23753 23765 23859
* 6259 10588
* 11273 23745
= 23862 22502
= 23745 1
* 6257 5
* 6259 17
= 23866 1
+ 369 69
+ 16374 589
= 23869 1
+ 5 69
+ 17 589
= 23872 25
refl 23871
law 23874
subst 23873 69 9330 13710 23875
= 23869 23285
refl 23868
law 23878
subst 23877 369 5 22400 23879
subst 23870 23871 23756 23876 23880
spec 6278 5 6285
subst 23867 23868 23756 23881 23882
= 23745 9024
refl 10588
law 23885
subst 23884 183 6257 6316 23886
subst 23864 23865 23756 23883 23887
refl 23861
law 23889
subst 23863 10588 23756 23888 23890
* 1 23745
= 23746 23892
subst 23893 332 6259 12009 23749
subst 23755 23861 23757 23891 23894
subst 23755 23757 23753 23860 23895
subst 23754 23744 23753 23896 23749
+ 5 9125
* 6257 23898
+ 17 2042
* 6259 23900
= 23901 1
+ 9330 23260
+ 23898 23903
+ 2047 23355
+ 23900 23905
= 23906 1
+ 9125 23903
+ 5 23908
+ 2042 23905
+ 17 23910
= 23911 25
= 23910 1
+ 9330 23777
+ 2042 23355
+ 2047 23915
= 23916 22970
refl 23914
law 23918
subst 23917 23777 23751 23781 23919
+ 2042 22970
+ 2047 22942
= 23921 23922
+ 9083 8
+ 5 12152
= 23924 23925
all 23926
spec 34 9125 3188
spec 23927 9330 23928
spec 23923 23260 23929
subst 23913 23914 23752 23920 23930
refl 23909
law 23932
subst 23912 23908 23752 23931 23933
+ 23900 1
+ 17 22942
= 23935 23936
spec 20994 9125 20995
spec 23937 23903 23938
subst 23907 23909 23753 23934 23939
* 51 23898
* 17 23898
+ 23941 23942
* 51 23900
* 127 23900
+ 23944 23945
= 23946 1
+ 23898 23942
+ 23900 23945
= 23949 23935
= 23945 1
+ 69 23391
* 127 2042
+ 589 23953
= 23954 1
+ 9330 23391
+ 2047 23953
= 23957 22970
= 23953 1
* 9330 127
spec 13704 127 13705
* 589 142
= 23962 9410
refl 23401
law 23964
subst 23963 69 9330 13710 23965
= 1 23962
spec 13715 127 13716
subst 23967 23401 23391 23968 23965
subst 23959 23401 23960 23966 23969
subst 23959 23960 23260 23961 23970
refl 23956
law 23972
subst 23958 23391 23260 23971 23973
+ 1 23953
= 23954 23975
refl 23952
law 23977
subst 23976 69 9330 13710 23978
subst 23955 23956 23903 23974 23979
* 127 25
+ 589 546
= 23981 23982
spec 21853 5 21854
spec 23983 9125 23984
subst 23951 23952 23903 23980 23985
refl 23948
law 23987
subst 23950 23942 23903 23986 23988
+ 1 23945
= 23946 23990
= 23944 1
+ 369 23064
* 51 2042
+ 16374 23994
= 23995 1
+ 5 23064
+ 17 23994
= 23998 25
spec 56 9125 3188
refl 23997
law 24001
subst 23999 23064 9125 24000 24002
+ 1 23994
= 23995 24004
refl 23993
law 24006
subst 24005 369 5 22400 24007
subst 23996 23997 23898 24003 24008
spec 22407 9125 22413
subst 23992 23993 23898 24009 24010
refl 23943
law 24012
subst 23991 23941 23898 24011 24013
subst 23947 23948 23904 23989 24014
spec 6278 23898 6285
subst 23902 23943 23904 24015 24016
subst 23902 23904 23753 23940 24017
* 6257 5025
* 6259 23590
= 24020 6276
= 23590 1
* 6259 5
* 11273 17
= 24024 1
+ 369 163
+ 16374 161
= 24027 1
+ 5 163
+ 17 161
= 24030 25
refl 24029
law 24032
subst 24031 163 9125 9413 24033
+ 1 161
= 24027 24035
refl 24026
law 24037
subst 24036 369 5 22400 24038
subst 24028 24029 23898 24034 24039
spec 22504 5 22505
subst 24025 24026 23898 24040 24041
= 23590 9024
refl 5025
law 24044
subst 24043 332 6259 12009 24045
subst 24022 24023 23898 24042 24046
refl 24019
law 24048
subst 24021 5025 23898 24047 24049
* 1 23590
= 23741 24051
refl 23735
law 24053
subst 24052 183 6257 6316 24054
subst 23743 24019 23899 24050 24055
subst 23743 23899 23753 24018 24056
subst 23743 23753 23744 23897 24057
subst 23743 23744 15485 23750 24058
subst 23742 23735 15485 24059 24054
* 15568 1
= 24061 23616
= 1 23738
= 23738 1
* 721 332
* 24065 15485
* 728 770
* 24067 15568
* 1 15568
= 24068 24069
spec 7695 332 7696
refl 24066
law 24072
subst 24070 24065 15485 24071 24073
= 1 24068
* 24067 1
* 728 780
= 24076 24077
spec 13610 332 13611
spec 24078 15485 24079
subst 24075 24066 23736 24080 24073
subst 24064 24066 23559 24074 24081
refl 23736
law 24083
subst 24063 23736 23559 24082 24084
refl 23560
law 24086
subst 24062 23559 23736 24085 24087
subst 23740 15485 23735 24060 24088
* 23590 1
* 17409 24090
* 23741 2905
= 24091 24092
* 17428 59
* 777 3493
= 24094 24095
all 24096
* 15291 59
* 1015 70
= 24098 24099
all 24100
all 24101
spec 595 183 3188
spec 24102 721 24103
spec 24097 5025 24104
spec 24093 23599 24105
subst 23734 23737 23560 24089 24106
refl 23620
law 24108
subst 23733 23620 23560 24107 24109
refl 23614
law 24111
subst 23732 23560 23620 24110 24112
subst 23619 23622 23605 23730 24113
+ 23611 1
= 23612 24115
refl 23610
law 24117
subst 24116 23558 23561 3188 24118
subst 23613 23614 23605 24114 24119
+ 23592 1
* 15569 24121
+ 23611 23708
= 24122 24123
* 15624 8
+ 23581 23714
= 24125 24126
all 24127
spec 74 15486 3188
spec 24128 23600 24129
spec 24124 1 24130
subst 23608 23610 23605 24120 24131
mp 23606 23607 24132
intro 24133
mp 23598 23602 24134
intro 24135
mp 23589 3188 24136
intro 24137
gen 24138
mp 23564 23580 24139
intro 24140
dne 24141
mp 23557 3188 24142
intro 24143
gen 24144
mp 23459 23548 24145
intro 24146
dne 24147
mp 23456 3188 24148
intro 24149
gen 24150
mp 614 3188 24151
intro 24152
dne 24153
intro 24154
intro 24155
intro 24156
intro 24157
gen 24158
gen 24159
gen 24160
gen 24161
mp 637 23446 24162
intro 24163
* 1909 69
= 24165 1
* 127 83
* 127 69
* 142 24168
= 24169 1
* 127 21946
* 161 163
= 1 24172
spec 9419 70 9425
refl 591
law 24175
subst 24173 591 24171 24174 24176
= 24169 1520
= 24168 1
* 17 163
= 1 24180
= 24180 1
= 24180 70
refl 21946
law 24184
subst 24183 70 9024 9031 24185
subst 24182 23389 23256 23410 24186
subst 24181 21946 23256 24187 24185
* 17 64
= 23782 1
* 1 69
= 23791 59
refl 24191
law 24193
subst 24192 69 9330 13710 24194
* 9024 5
spec 9536 5 9537
* 70 5
= 23799 9024
refl 24198
law 24200
subst 24199 70 9024 9031 24201
= 1 23799
spec 9403 5 9547
subst 24203 24198 24189 24204 24201
subst 24190 24198 24196 24202 24205
subst 24190 24196 24191 24197 24206
subst 24190 24191 23256 24195 24207
= 24168 546
refl 83
law 24210
subst 24209 59 64 22998 24211
subst 24179 24189 23256 24208 24212
subst 24179 23256 21946 24188 24213
refl 24167
law 24215
subst 24178 83 21946 24214 24216
subst 24170 24171 591 24177 24217
spec 22322 59 22323
subst 24166 24167 591 24218 24219
gen 24220
gen 24221
gen 24222
gen 24223
mp 596 24164 24224
intro 24225
spec 325 1 3188
mp 250 24227 3188
* 17 22908
s 24229
= 10591 24230
imp 24231 89
all 24232
imp 24233 89
s 59
* 6 24235
= 24236 582
spec 24232 24235 3188
s 64
* 208 24239
* 1 1
* 1 24241
s 24242
= 24240 24243
subst 1854 5 208 3188 3202
* 6 5
s 24246
* 17884 24247
= 24248 1
+ 24241 24242
+ 24241 24250
+ 24241 24251
+ 1 24252
+ 1 24253
+ 1 24254
+ 51 24255
+ 51 24256
* 208 208
* 208 24258
s 24259
* 6 6
* 6 24261
s 24262
= 1 24263
= 24263 1
+ 24256 51
+ 580 581
+ 580 24267
+ 580 24268
+ 5 24269
+ 5 24270
+ 5 24271
+ 51 24272
+ 24273 51
= 24274 1
+ 24255 51
+ 51 24276
+ 24272 51
+ 51 24278
= 24279 246
= 24278 1
+ 51 24254
+ 1 24282
spec 22442 24254 22444
+ 24254 51
+ 1 24285
+ 24271 51
+ 5 24287
= 24288 8
= 24287 1
+ 51 24253
+ 1 24291
spec 22442 24253 22444
+ 24253 51
+ 1 24294
+ 24270 51
+ 5 24296
= 24297 8
= 24296 1
+ 51 24252
+ 1 24300
spec 22442 24252 22444
+ 24252 51
+ 1 24303
+ 24269 51
+ 5 24305
= 24306 8
= 24305 1
+ 51 24251
+ 24241 24309
+ 580 246
+ 580 1
+ 51 24312
= 24311 24313
+ 22908 8
+ 22908 1
+ 5 24316
= 24315 24317
all 24318
spec 34 24241 3188
spec 24319 51 24320
spec 24314 24251 24321
+ 24251 51
+ 24241 24323
+ 24268 51
+ 580 24325
= 24326 24312
= 24325 1
+ 51 24250
+ 24241 24329
spec 24314 24250 24321
+ 24250 51
+ 24241 24332
+ 24267 51
+ 580 24334
= 24335 24312
= 24334 1
+ 51 24242
+ 24241 24338
spec 24314 24242 24321
+ 24242 51
+ 24241 24341
+ 581 51
+ 580 24343
= 24344 24312
+ 581 1
+ 1 581
= 24346 24347
spec 15 24242 3188
spec 24348 51 24349
refl 24342
law 24351
subst 24345 24341 24338 24350 24352
+ 24267 1
+ 580 24346
= 24354 24355
+ 22908 5
+ 24357 1
= 24358 24315
all 24359
spec 23 24241 3188
spec 24360 24242 24361
spec 24356 51 24362
subst 24337 24342 24339 24353 24363
subst 24337 24339 24329 24340 24364
refl 24333
law 24366
subst 24336 24332 24329 24365 24367
+ 24268 1
+ 580 24354
= 24369 24370
spec 24360 24250 24361
spec 24371 51 24372
subst 24328 24333 24330 24368 24373
subst 24328 24330 24309 24331 24374
refl 24324
law 24376
subst 24327 24323 24309 24375 24377
+ 24269 1
+ 580 24369
= 24379 24380
spec 24360 24251 24361
spec 24381 51 24382
subst 24308 24324 24310 24378 24383
subst 24308 24310 24300 24322 24384
refl 24304
law 24386
subst 24307 24303 24300 24385 24387
+ 24270 1
+ 5 24379
= 24389 24390
spec 22 24252 21030
spec 24391 51 24392
subst 24299 24304 24301 24388 24393
subst 24299 24301 24291 24302 24394
refl 24295
law 24396
subst 24298 24294 24291 24395 24397
+ 24271 1
+ 5 24389
= 24399 24400
spec 22 24253 21030
spec 24401 51 24402
subst 24290 24295 24292 24398 24403
subst 24290 24292 24282 24293 24404
refl 24286
law 24406
subst 24289 24285 24282 24405 24407
+ 24272 1
+ 5 24399
= 24409 24410
spec 22 24254 21030
spec 24411 51 24412
subst 24281 24286 24283 24408 24413
subst 24281 24283 24256 24284 24414
refl 24277
law 24416
subst 24280 24276 24256 24415 24417
+ 24273 1
+ 51 24409
= 24419 24420
spec 6954 24255 6955
spec 24421 51 24422
subst 24275 24277 24257 24418 24423
s 24256
= 1 24274
+ 24256 0
s 24427
+ 24273 0
s 24429
= 24430 208
add0 24256
law 24432
refl 24428
law 24434
subst 24431 24427 24256 24433 24435
addS 24256 0
law 24437
subst 24275 24428 24425 24436 24438
refl 24266
law 24440
subst 24426 24266 24425 24439 24441
= 24263 208
= 24262 1
+ 1 24241
+ 1 24445
+ 51 24446
* 246 24447
+ 5 580
+ 5 24449
+ 51 24450
* 6279 24451
= 24452 1
+ 1 24251
+ 24447 24454
+ 5 24268
+ 24451 24456
= 24457 1
+ 24446 24454
+ 51 24459
+ 24450 24456
+ 51 24461
= 24462 246
= 24461 1
+ 24445 24454
+ 1 24465
+ 24449 24456
+ 5 24467
= 24468 8
= 24467 1
+ 24241 24454
+ 1 24471
+ 580 24456
+ 5 24473
= 24474 8
+ 580 8
+ 5 24312
= 24476 24477
spec 24319 1 24320
spec 24478 24251 24479
refl 24472
law 24481
subst 24475 24471 24253 24480 24482
+ 24449 1
= 24484 24477
spec 22 24241 21030
spec 24485 24454 24486
subst 24470 24472 24254 24483 24487
refl 24466
law 24489
subst 24469 24465 24254 24488 24490
+ 24450 1
+ 5 24484
= 24492 24493
spec 22 24445 21030
spec 24494 24454 24495
subst 24464 24466 24255 24491 24496
refl 24460
law 24498
subst 24463 24459 24255 24497 24499
+ 24451 1
+ 51 24492
= 24501 24502
spec 6954 24446 6955
spec 24503 24454 24504
subst 24458 24460 24256 24500 24505
* 51 24447
* 1 24447
+ 24507 24508
* 51 24451
* 5 24451
+ 24510 24511
= 24512 1
+ 24447 24508
+ 24451 24511
= 24515 24501
= 24511 1
* 1 24446
+ 52 24518
* 5 24450
+ 21080 24520
= 24521 1
+ 1 24518
+ 5 24520
= 24524 8
= 24520 1
* 1 24445
+ 24241 24527
* 5 24449
+ 580 24529
= 24530 24312
* 5 8
+ 580 59
= 24532 24533
spec 73 1 21133
spec 24534 24241 24535
refl 24528
law 24537
subst 24531 24527 24250 24536 24538
spec 24534 24445 24535
subst 24526 24528 24251 24539 24540
refl 24523
law 24542
subst 24525 24518 24251 24541 24543
+ 1 24520
= 24521 24545
refl 24519
law 24547
subst 24546 52 1 21141 24548
subst 24522 24523 24454 24544 24549
spec 21148 24446 21149
subst 24517 24519 24454 24550 24551
refl 24514
law 24553
subst 24516 24508 24454 24552 24554
+ 1 24511
= 24512 24556
= 24510 1
* 51 24446
+ 23061 24559
* 51 24450
+ 23061 24561
= 24562 1
+ 51 24559
+ 51 24561
= 24565 246
= 24561 1
* 51 24445
+ 55 24568
* 51 24449
+ 369 24570
= 24571 1
+ 1 24568
+ 5 24570
= 24574 8
= 24570 1
* 51 24241
+ 55 24577
* 51 580
+ 369 24579
= 24580 1
+ 1 24577
+ 5 24579
= 24583 8
spec 56 24241 3188
refl 24582
law 24586
subst 24584 24577 24241 24585 24587
+ 1 24579
= 24580 24589
refl 24578
law 24591
subst 24590 55 1 21575 24592
subst 24581 24582 24445 24588 24593
spec 22411 1 22412
spec 22410 24241 24595
subst 24576 24578 24445 24594 24596
refl 24573
law 24598
subst 24575 24568 24445 24597 24599
+ 1 24570
= 24571 24601
refl 24569
law 24603
subst 24602 55 1 21575 24604
subst 24572 24573 24446 24600 24605
spec 22410 24445 24595
subst 24567 24569 24446 24606 24607
refl 24564
law 24609
subst 24566 24559 24446 24608 24610
+ 1 24561
= 24562 24612
refl 24560
law 24614
subst 24613 23061 51 23076 24615
subst 24563 24564 24447 24611 24616
spec 23083 24446 23084
subst 24558 24560 24447 24617 24618
refl 24509
law 24620
subst 24557 24507 24447 24619 24621
subst 24513 24514 24455 24555 24622
spec 6283 1 6284
spec 6282 24447 24624
subst 24453 24509 24455 24623 24625
subst 24453 24455 24256 24506 24626
* 246 24258
* 6279 24261
= 24629 6280
= 24261 1
* 246 246
* 6279 6279
= 24633 1
+ 246 24445
spec 6953 24445 23514
* 1 246
+ 23081 24637
* 51 6279
* 5 6279
+ 24639 24640
= 24641 1
+ 246 24637
+ 6279 24640
= 24644 6951
= 24640 1
+ 52 24241
+ 21080 580
+ 1 580
= 24648 24649
refl 24647
law 24651
subst 24650 52 1 21141 24652
spec 21148 1 21149
subst 24646 24647 24445 24653 24654
refl 24643
law 24656
subst 24645 24637 24445 24655 24657
+ 1 24640
= 24641 24659
= 24639 1
+ 23061 369
= 24662 1
+ 51 55
+ 51 369
= 24665 246
refl 24664
law 24667
subst 24666 55 1 21575 24668
+ 1 369
= 24662 24670
refl 23082
law 24672
subst 24671 23061 51 23076 24673
subst 24663 24664 246 24669 24674
spec 23083 1 23084
subst 24661 23082 246 24675 24676
refl 24638
law 24678
subst 24660 23081 246 24677 24679
subst 24642 24643 24635 24658 24680
spec 6282 246 24624
subst 24634 24638 24635 24681 24682
subst 24634 24635 24447 24636 24683
* 246 208
* 6279 6
= 24686 6280
refl 24685
law 24688
subst 24687 208 246 23537 24689
* 1 6
= 24261 24691
refl 24258
law 24693
subst 24692 208 246 23537 24694
subst 24631 24685 24632 24690 24695
subst 24631 24632 24447 24684 24696
refl 24628
law 24698
subst 24630 24258 24447 24697 24699
* 1 24261
= 24262 24701
refl 24259
law 24703
subst 24702 208 246 23537 24704
subst 24444 24628 24448 24700 24705
subst 24444 24448 24256 24627 24706
refl 24260
law 24708
subst 24443 24259 24256 24707 24709
subst 24265 24425 24266 24442 24710
subst 24265 24266 24257 24424 24711
subst 24264 24260 24257 24712 24709
+ 51 246
+ 51 24445
* 24714 24715
+ 51 6279
+ 51 24449
* 24717 24718
= 24719 1
+ 1 24454
+ 51 24721
+ 24715 24722
+ 5 24456
+ 51 24724
+ 24718 24725
= 24726 1
+ 24445 24722
+ 51 24728
+ 24449 24725
+ 51 24730
= 24731 246
= 24730 1
+ 24241 24722
+ 1 24734
+ 580 24725
+ 5 24736
= 24737 8
= 24736 1
+ 24241 24721
+ 51 24740
+ 580 24724
+ 51 24742
= 24743 246
= 24742 1
spec 24478 24454 24479
subst 24745 24472 24254 24483 24746
refl 24741
law 24748
subst 24744 24740 24254 24747 24749
spec 24314 24721 24321
subst 24739 24741 24282 24750 24751
refl 24735
law 24753
subst 24738 24734 24282 24752 24754
spec 24485 24722 24486
subst 24733 24735 24283 24755 24756
subst 24733 24283 24256 24284 24757
refl 24729
law 24759
subst 24732 24728 24256 24758 24760
+ 24718 1
+ 51 24484
= 24762 24763
spec 6954 24445 6955
spec 24764 24722 24765
subst 24727 24729 24257 24761 24766
* 51 24715
* 246 24715
+ 24768 24769
* 51 24718
* 6279 24718
+ 24771 24772
= 24773 1
+ 24715 24769
+ 24718 24772
= 24776 24762
= 24772 1
+ 1 24250
+ 24715 24779
+ 5 24267
+ 24718 24781
= 24782 1
+ 24445 24779
+ 51 24784
+ 24449 24781
+ 51 24786
= 24787 246
= 24786 1
+ 24241 24779
+ 1 24790
+ 580 24781
+ 5 24792
= 24793 8
spec 24478 24250 24479
refl 24791
law 24796
subst 24794 24790 24454 24795 24797
spec 24485 24779 24486
subst 24789 24791 24721 24798 24799
refl 24785
law 24801
subst 24788 24784 24721 24800 24802
spec 24764 24779 24765
subst 24783 24785 24722 24803 24804
* 1 24715
+ 24768 24806
* 5 24718
+ 24771 24808
= 24809 1
+ 24715 24806
+ 24718 24808
= 24812 24762
= 24808 1
+ 52 24527
+ 21080 24529
= 24816 1
+ 1 24527
+ 5 24529
= 24819 8
refl 24818
law 24821
subst 24820 24527 24250 24536 24822
+ 1 24529
= 24816 24824
refl 24815
law 24826
subst 24825 52 1 21141 24827
subst 24817 24818 24779 24823 24828
spec 21148 24445 21149
subst 24814 24815 24779 24829 24830
refl 24811
law 24832
subst 24813 24806 24779 24831 24833
+ 1 24808
= 24809 24835
= 24771 1
+ 23061 24568
+ 23061 24570
= 24839 1
+ 51 24568
+ 51 24570
= 24842 246
refl 24841
law 24844
subst 24843 24568 24445 24597 24845
= 24839 24601
refl 24838
law 24848
subst 24847 23061 51 23076 24849
subst 24840 24841 24715 24846 24850
spec 23083 24445 23084
subst 24837 24838 24715 24851 24852
refl 24807
law 24854
subst 24836 24768 24715 24853 24855
subst 24810 24811 24780 24834 24856
spec 6282 24715 24624
subst 24778 24807 24780 24857 24858
subst 24778 24780 24722 24805 24859
refl 24775
law 24861
subst 24777 24769 24722 24860 24862
+ 1 24772
= 24773 24864
refl 24770
law 24866
subst 24865 24768 24715 24853 24867
subst 24774 24775 24723 24863 24868
* 24717 1
+ 55 6280
= 24870 24871
spec 6283 246 6284
spec 24872 24715 24873
subst 24720 24770 24723 24869 24874
subst 24720 24723 24257 24767 24875
* 208 1
s 24877
* 24714 24878
* 24717 24247
= 24880 24870
= 24247 1
+ 24445 51
+ 24449 51
= 24884 1
+ 51 24241
+ 1 24886
spec 22442 24241 22444
+ 24241 51
+ 1 24889
+ 580 51
+ 5 24891
= 24892 8
= 24312 24649
spec 15 24241 3188
spec 24894 51 24895
refl 24890
law 24897
subst 24893 24889 24886 24896 24898
spec 24485 51 24486
subst 24885 24890 24887 24899 24900
subst 24885 24887 24715 24888 24901
s 24445
= 1 24884
+ 24445 0
s 24905
+ 24449 0
s 24907
= 24908 208
add0 24445
law 24910
refl 24906
law 24912
subst 24909 24905 24445 24911 24913
addS 24445 0
law 24915
subst 24885 24906 24903 24914 24916
refl 24883
law 24918
subst 24904 24883 24903 24917 24919
= 24247 208
= 24246 1
* 246 1
* 6279 5
= 24924 1
+ 55 24241
+ 369 580
= 24927 24649
refl 24926
law 24929
subst 24928 55 1 21575 24930
spec 6282 1 24624
subst 24925 24926 24445 24931 24932
= 24246 64
refl 24877
law 24935
subst 24934 208 246 23537 24936
subst 24922 24923 24445 24933 24937
refl 24878
law 24939
subst 24921 24877 24445 24938 24940
subst 24882 24903 24883 24920 24941
subst 24882 24883 24715 24902 24942
refl 24879
law 24944
subst 24881 24878 24715 24943 24945
* 1 24247
= 24248 24947
s 208
= 17884 1
+ 246 51
+ 6279 51
= 24952 1
+ 51 23518
+ 51 23492
= 24955 246
refl 24954
law 24957
subst 24956 23518 246 23520 24958
spec 6953 51 23514
subst 24953 24954 24714 24959 24960
s 246
= 1 24952
+ 246 0
s 24964
+ 6279 0
s 24966
= 24967 208
add0 246
law 24969
refl 24965
law 24971
subst 24968 24964 246 24970 24972
addS 246 0
law 24974
subst 24953 24965 24962 24973 24975
refl 24951
law 24977
subst 24963 24951 24962 24976 24978
= 17884 208
refl 24949
law 24981
subst 24980 208 246 23537 24982
subst 24950 24962 24951 24979 24983
subst 24950 24951 24714 24961 24984
* 24949 24878
refl 24986
law 24987
subst 24948 24949 24714 24985 24988
subst 24249 24879 24716 24946 24989
subst 24249 24716 24257 24876 24990
subst 24249 24257 24260 24713 24991
subst 24244 208 5 24245 24992
mp 24237 24238 24993
intro 24994
mp 24234 3188 24995
intro 24996
gen 24997
mp 211 24228 24998
intro 24999
dne 25000
intro 25001
gen 25002
mp 588 24226 25003
intro 25004
= 8 332
imp 25006 89
all 25007
imp 25008 89
imp 25009 275
imp 250 25010
all 25011
imp 25012 569
imp 25013 89
imp 25014 89
imp 250 25015
imp 25016 89
imp 25017 89
all 25018
imp 25019 89
imp 577 25020
all 25021
imp 1452 275
imp 250 25023
all 25024
imp 25025 215
imp 25026 89
imp 25027 89
imp 250 25028
imp 25029 89
imp 25030 89
all 25031
imp 25032 89
ind 577
= 59 183
imp 25035 89
all 25036
imp 25037 89
imp 1452 25038
imp 250 25039
all 25040
imp 117 89
imp 25041 25042
imp 25043 89
imp 25044 89
imp 330 25045
imp 25046 89
spec 25031 208 3188
mp 330 3188 23461
= 246 0
imp 25050 89
all 25051
imp 25052 89
spec 196 0 3188
spec 10515 1 10516
spec 10514 0 25055
mp 250 25056 3188
mp 1452 25057 3188
mp 25053 25054 25058
intro 25059
dne 25060
intro 25061
intro 25062
gen 25063
mp 25041 3188 25064
mp 117 25065 19720
intro 25066
mp 25044 25049 25067
intro 25068
mp 25047 25048 25069
intro 25070
mp 25033 25034 25071
= 8 770
imp 25073 89
all 25074
imp 25075 89
imp 25076 275
imp 250 25077
all 25078
imp 844 89
imp 25079 25080
imp 25081 89
imp 25082 89
imp 250 25083
imp 25084 89
imp 25085 89
all 25086
imp 25087 89
* 5 183
= 246 25089
imp 25090 89
all 25091
imp 25092 89
* 17 332
= 59 25094
imp 25095 89
all 25096
imp 25097 89
imp 25009 25098
imp 250 25099
all 25100
= 128 25089
imp 25102 89
all 25103
imp 25104 89
imp 25105 89
imp 25101 25106
imp 25107 89
imp 25108 89
imp 25093 25109
imp 25110 89
spec 25086 24691 3188
spec 544 1 3188
spec 543 6 25113
mp 250 25114 3188
spec 330 5 3188
mp 10879 25115 25116
mp 25093 3188 25117
= 1 183
imp 25119 89
= 70 163
imp 25121 89
all 25122
imp 25123 89
imp 287 25124
spec 556 5 8828
spec 25125 183 25126
imp 604 300
imp 250 25128
spec 25129 1 3188
mp 250 25130 3188
spec 559 17 9743
spec 224 183 20435
mp 25009 25133 3188
mp 25120 25134 3188
mp 336 25132 25135
mp 565 25131 25136
mp 275 25127 25137
mp 25098 3188 25138
intro 25139
= 64 25089
spec 25096 5 3188
= 9024 25094
subst 8125 1 183 3188 8129
* 1 332
= 337 25145
spec 66 183 3188
spec 25146 5 25147
subst 25143 183 1 25144 25148
mp 25141 25142 25149
intro 25150
mp 25098 3188 25151
intro 25152
mp 25120 25140 25153
intro 25154
dne 25155
intro 25156
intro 25157
gen 25158
mp 25101 3188 25159
= 8 25089
imp 25161 89
all 25162
imp 25163 89
spec 18874 1 18875
spec 20582 24691 25165
mp 136 25166 3188
spec 256 1 3188
spec 255 6 25168
mp 10879 25169 25116
mp 25164 25167 25170
mp 25105 25160 25171
intro 25172
mp 25108 25118 25173
intro 25174
mp 25111 25112 25175
intro 25176
intro 25177
mp 136 3188 3188
intro 25179
intro 25180
mp 570 3188 25181
intro 25182
dne 25183
mp 136 25178 25184
intro 25185
mp 568 3188 3188
intro 25187
intro 25188
mp 570 3188 25189
intro 25190
dne 25191
mp 568 25186 25192
intro 25193
mp 571 3188 3188
intro 25195
intro 25196
mp 573 3188 25197
intro 25198
dne 25199
mp 571 25194 25200
intro 25201
mp 573 3188 19027
intro 25203
dne 25204
mp 250 25202 25205
intro 25206
mp 574 25207 3188
mp 25088 3188 25208
intro 25209
gen 25210
mp 576 3188 25211
intro 25212
dne 25213
intro 25214
gen 25215
mp 25022 25072 25216
gen 25217
mp 579 25005 25218
intro 25219
+ 6292 1
= 25221 23492
imp 25222 89
all 25223
imp 25224 89
= 6914 18
imp 25226 89
all 25227
imp 25228 89
imp 25229 20580
all 25230
spec 181 5 3188
spec 25231 1 25232
spec 179 51 25233
= 184 23492
imp 25235 89
all 25236
imp 25237 89
= 25221 183
imp 25239 89
all 25240
imp 25241 89
+ 6297 1
= 25243 332
imp 25244 89
all 25245
imp 25246 89
= 25243 5
imp 25248 89
all 25249
imp 25250 89
imp 4771 25251
imp 25247 25252
+ 11278 1
= 25254 17
imp 25255 89
all 25256
imp 25257 89
= 25254 5
imp 25259 89
all 25260
imp 25261 89
imp 123 25262
imp 25258 25263
all 25264
spec 140 23492 3188
spec 25265 6 25266
spec 25253 23518 25267
= 23492 6
imp 23495 25251
spec 125 23492 3188
spec 25270 6 25271
refl 6
law 25273
subst 25119 6 6279 23507 25274
subst 23495 6279 6 25275 23493
mp 25269 25272 25276
mp 25242 25268 25277
= 7 23492
imp 25279 89
all 25280
imp 25281 89
imp 201 4771
imp 10575 25283
spec 4784 208 4785
spec 25284 23518 25285
mp 188 25286 3188
= 208 23518
imp 23517 201
spec 125 208 3188
spec 25289 23518 25290
subst 23521 23518 246 23520 23535
subst 23517 246 23518 25292 23537
mp 25288 25291 25293
mp 25282 25287 25294
mp 25238 25278 25295
mp 25225 25234 25296
intro 25297
gen 25298
gen 25299
mp 561 25220 25300
intro 25301
= 1520 589
imp 25303 89
all 25304
imp 25305 89
* 127 64
= 25307 69
spec 25304 64 3188
* 142 9330
= 25310 1
* 546 5
* 1518 17
= 25313 9024
refl 25312
law 25315
subst 25314 546 17 3188 25316
= 1 25313
spec 9519 5 9520
subst 25318 25312 25307 25319 25316
subst 25311 25312 69 25317 25320
mp 25308 25309 25321
intro 25322
mp 25306 3188 25323
intro 25324
gen 25325
mp 549 3188 25326
intro 25327
dne 25328
intro 25329
gen 25330
gen 25331
gen 25332
mp 558 25302 25333
intro 25334
+ 23061 1
= 25336 69
imp 25337 89
all 25338
imp 25339 89
= 246 23061
imp 25341 89
all 25342
imp 25343 89
= 25336 5
imp 25345 89
all 25346
imp 25347 89
imp 25348 250
imp 25344 25349
spec 10515 23061 10516
spec 25350 59 25351
= 51 23061
= 51 1
imp 25354 250
spec 125 51 3188
spec 25355 23061 25356
= 1 23061
refl 23061
law 25359
subst 25358 23061 51 23076 25360
mp 25353 25357 25361
mp 25344 25352 25362
= 25336 163
imp 25364 89
all 25365
imp 25366 89
imp 250 25367
imp 706 25368
= 20641 1518
imp 25370 89
all 25371
imp 25372 89
imp 123 25373
imp 600 25374
all 25375
spec 20656 5 20657
spec 25376 51 25377
spec 25369 1 25378
mp 537 25379 3188
mp 250 25380 3188
mp 25340 25363 25381
intro 25382
intro 25383
gen 25384
gen 25385
mp 545 25335 25386
intro 25387
imp 513 89
all 25389
= 19738 17
imp 25391 89
all 25392
imp 25393 89
imp 25394 89
imp 825 25395
imp 25396 89
imp 25397 89
all 25398
imp 25399 89
* 208 5
spec 349 25401 3188
spec 25400 17 25402
imp 833 89
all 25404
imp 25405 89
spec 25404 1 3188
imp 19745 833
* 617 1
+ 25409 5
= 25410 721
imp 25411 89
all 25412
imp 25413 89
imp 25414 89
imp 18742 25415
imp 25416 89
imp 25417 19093
all 25418
= 506 728
imp 25420 89
all 25421
imp 25422 89
imp 25423 89
imp 504 25424
imp 25425 89
= 728 515
imp 25427 89
all 25428
imp 25429 89
imp 25430 89
imp 504 25431
imp 25432 89
imp 25426 25433
all 25434
all 25435
spec 526 127 3188
spec 25436 17 25437
spec 25419 5 25438
spec 25408 1 25439
mp 513 25440 3188
mp 522 25407 25441
intro 25442
mp 25406 3188 25443
intro 25444
gen 25445
mp 25390 25403 25446
intro 25447
dne 25448
gen 25449
gen 25450
gen 25451
mp 533 25388 25452
intro 25453
mp 512 3188 19872
intro 25455
dne 25456
mp 504 3188 25457
mp 510 3188 3188
intro 25459
intro 25460
mp 512 3188 25461
intro 25462
dne 25463
spec 416 1 3188
= 1 19885
subst 25466 506 142 3188 19893
subst 5292 506 515 19894 25467
mp 516 25465 25468
intro 25469
mp 418 3188 25470
intro 25471
gen 25472
mp 509 25464 25473
intro 25474
dne 25475
mp 519 25458 25476
intro 25477
intro 25478
gen 25479
gen 25480
gen 25481
gen 25482
mp 527 25454 25483
intro 25484
s 384
s 25486
= 25487 376
imp 25488 89
all 25489
imp 25490 89
imp 25491 89
imp 374 25492
imp 25493 89
= 25487 393
imp 25495 89
all 25496
imp 25497 89
imp 25498 89
imp 391 25499
imp 25500 89
= 25487 414
imp 25502 89
all 25503
imp 25504 89
imp 25505 89
imp 412 25506
imp 25507 89
= 25487 429
imp 25509 89
all 25510
imp 25511 89
imp 25512 89
imp 427 25513
imp 25514 89
= 25487 447
imp 25516 89
all 25517
imp 25518 89
imp 25519 89
imp 445 25520
imp 25521 89
imp 25515 25522
imp 25508 25523
imp 479 25524
all 25525
all 25526
all 25527
imp 25501 89
imp 25528 25529
imp 25530 89
imp 25531 89
imp 25501 25532
imp 25533 89
imp 25534 89
imp 25494 25535
imp 25536 89
imp 25537 89
all 25538
imp 25539 89
spec 496 25487 3188
s 23061
= 246 25542
imp 25543 89
all 25544
imp 25545 89
* 1 25542
+ 25547 0
= 25487 25548
imp 25549 89
all 25550
imp 25551 89
imp 25552 89
imp 25546 25553
imp 25554 89
* 384 51
s 25556
= 385 25557
imp 25558 89
all 25559
imp 25560 89
* 1 25557
+ 25562 51
= 25487 25563
imp 25564 89
all 25565
imp 25566 89
imp 25567 89
imp 25561 25568
imp 25569 89
* 332 51
s 25571
= 184 25572
imp 25573 89
all 25574
imp 25575 89
* 1 25572
+ 25577 17
= 25487 25578
imp 25579 89
all 25580
imp 25581 89
imp 25582 89
imp 25576 25583
imp 25584 89
* 401 51
s 25586
= 7 25587
imp 25588 89
all 25589
imp 25590 89
* 1 25587
+ 25592 5
= 25487 25593
imp 25594 89
all 25595
imp 25596 89
imp 25597 89
imp 25591 25598
imp 25599 89
* 439 51
s 25601
= 438 25602
imp 25603 89
all 25604
imp 25605 89
* 1 25602
+ 25607 18
= 25487 25608
imp 25609 89
all 25610
imp 25611 89
imp 25612 89
imp 25606 25613
imp 25614 89
imp 25600 25615
imp 25585 25616
imp 479 25617
all 25618
all 25619
all 25620
imp 25570 89
imp 25621 25622
imp 25623 89
imp 25624 89
imp 25570 25625
imp 25626 89
imp 25627 89
imp 25555 25628
imp 25629 89
spec 25538 51 3188
+ 51 51
= 25632 25542
spec 25544 51 3188
= 1 25542
= 25542 1
= 1 25632
= 25632 1
+ 51 0
s 25639
= 25640 208
add0 51
law 25642
refl 25640
law 25644
subst 25641 25639 51 25643 25645
addS 51 0
law 25647
subst 25638 25640 384 25646 25648
refl 25632
law 25650
subst 25637 25632 384 25649 25651
= 25542 208
refl 25542
law 25654
subst 25653 23061 51 23076 25655
subst 25636 384 25632 25652 25656
subst 25635 25542 25632 25657 25655
mp 25633 25634 25658
intro 25659
mp 25546 3188 25660
* 384 25542
+ 25662 0
= 25487 25663
spec 25550 384 3188
= 25487 1
+ 51 25632
+ 51 25667
= 1 25663
= 25663 1
+ 25668 0
add0 25668
law 25672
= 25663 23523
= 25662 1
* 25632 25632
= 25676 1
+ 25632 25632
+ 25632 1
= 25679 24714
spec 6954 51 6955
spec 25680 25632 25681
* 51 25632
+ 25683 25683
= 25684 1
+ 25632 25683
= 25686 25679
= 25683 1
+ 23061 23061
= 25689 1
+ 51 23061
= 25691 246
refl 25691
law 25693
subst 25692 23061 51 23076 25694
+ 1 23061
= 25689 25696
refl 25689
law 25698
subst 25697 23061 51 23076 25699
subst 25690 25691 25632 25695 25700
spec 23083 51 23084
subst 25688 25689 25632 25701 25702
refl 25686
law 25704
subst 25687 25683 25632 25703 25705
+ 1 25683
= 25684 25707
refl 25684
law 25709
subst 25708 25683 25632 25703 25710
subst 25685 25686 25678 25706 25711
* 25632 1
+ 55 55
= 25713 25714
spec 6283 51 6284
spec 25715 25632 25716
subst 25677 25684 25678 25712 25717
subst 25677 25678 25668 25682 25718
* 25632 25542
= 25720 25713
refl 25720
law 25722
subst 25721 25542 25632 25657 25723
= 25662 25547
refl 25662
law 25726
subst 25725 384 25632 25652 25727
subst 25675 25720 25676 25724 25728
subst 25675 25676 25668 25719 25729
refl 25663
law 25731
subst 25674 25662 25668 25730 25732
subst 25670 25671 25668 25673 25733
subst 25669 25663 25668 25734 25732
+ 25667 51
= 25736 1
+ 25632 51
+ 51 25738
= 25739 246
spec 25680 51 25681
refl 25739
law 25742
subst 25740 25738 25667 25741 25743
+ 25667 1
+ 51 25679
= 25745 25746
spec 6954 25632 6955
spec 25747 51 25748
subst 25737 25739 25668 25744 25749
s 25667
= 1 25736
+ 25667 0
s 25753
= 25754 208
add0 25667
law 25756
refl 25754
law 25758
subst 25755 25753 25667 25757 25759
addS 25667 0
law 25761
subst 25737 25754 25751 25760 25762
refl 25736
law 25764
subst 25752 25736 25751 25763 25765
= 25487 208
= 25486 1
s 25632
= 1 25738
= 25738 1
+ 25632 0
s 25772
= 25773 208
add0 25632
law 25775
refl 25773
law 25777
subst 25774 25772 25632 25776 25778
addS 25632 0
law 25780
subst 25771 25773 25769 25779 25781
refl 25738
law 25783
subst 25770 25738 25769 25782 25784
= 25486 208
refl 25486
law 25787
subst 25786 384 25632 25652 25788
subst 25768 25769 25738 25785 25789
subst 25768 25738 25667 25741 25790
refl 25487
law 25792
subst 25767 25486 25667 25791 25793
subst 25666 25751 25736 25766 25794
subst 25666 25736 25668 25750 25795
subst 25666 25668 25663 25735 25796
mp 25664 25665 25797
intro 25798
mp 25552 25661 25799
intro 25800
mp 25555 3188 25801
+ 384 51
= 25803 25557
spec 25559 51 3188
= 25803 1
= 1 25557
= 25557 1
= 25557 208
= 25556 1
* 25632 51
= 25811 1
spec 25715 51 25716
subst 25812 25689 25632 25701 25813
= 25556 52
refl 25556
law 25816
subst 25815 384 25632 25652 25817
subst 25810 25811 25632 25814 25818
refl 25557
law 25820
subst 25809 25556 25632 25819 25821
subst 25808 25769 25738 25785 25822
subst 25808 25738 25667 25741 25823
subst 25807 25557 25667 25824 25821
= 25803 23518
refl 25803
law 25827
subst 25826 384 25632 25652 25828
subst 25806 25738 25667 25741 25829
subst 25806 25667 25557 25825 25830
mp 25804 25805 25831
intro 25832
mp 25561 3188 25833
* 51 25557
+ 25835 51
= 25487 25836
spec 25565 51 3188
= 1 25836
= 25836 1
= 25836 23518
= 25835 1
* 51 25667
= 25843 1
+ 23061 25683
= 25845 1
+ 51 25683
= 25847 246
refl 25847
law 25849
subst 25848 25683 25632 25703 25850
= 25845 25707
refl 25845
law 25853
subst 25852 23061 51 23076 25854
subst 25846 25847 25667 25851 25855
spec 23083 25632 23084
subst 25844 25845 25667 25856 25857
= 25835 55
refl 25835
law 25860
subst 25859 25557 25667 25824 25861
subst 25842 25843 25667 25858 25862
refl 25836
law 25864
subst 25841 25835 25667 25863 25865
subst 25840 25736 25668 25750 25866
subst 25839 25836 25668 25867 25865
subst 25666 25668 25836 25868 25796
mp 25837 25838 25869
intro 25870
mp 25567 25834 25871
intro 25872
mp 25570 3188 25873
= 402 332
imp 25875 89
all 25876
imp 25877 89
spec 196 183 3188
= 15563 51
imp 25880 89
all 25881
imp 25882 89
imp 250 15736
imp 25883 25884
spec 15749 51 15751
spec 25885 183 25886
mp 479 25887 3188
mp 10506 25888 20661
mp 25878 25879 25889
intro 25890
dne 25891
intro 25892
intro 25893
intro 25894
gen 25895
gen 25896
gen 25897
mp 25621 3188 25898
mp 25570 25899 25873
intro 25900
mp 25624 25874 25901
intro 25902
mp 25627 25802 25903
intro 25904
mp 25630 25631 25905
intro 25906
mp 25540 25541 25907
intro 25908
mp 498 25485 25909
intro 25910
imp 406 25524
all 25912
all 25913
all 25914
imp 25494 89
imp 25915 25916
imp 25917 89
imp 25918 89
imp 25501 25919
imp 25920 89
imp 25921 89
imp 25494 25922
imp 25923 89
imp 25924 89
all 25925
imp 25926 89
spec 473 25487 3188
imp 406 25617
all 25929
all 25930
all 25931
imp 25555 89
imp 25932 25933
imp 25934 89
imp 25935 89
imp 25570 25936
imp 25937 89
imp 25938 89
imp 25555 25939
imp 25940 89
spec 25925 51 3188
= 2 332
imp 25943 89
all 25944
imp 25945 89
= 15563 0
imp 25947 89
all 25948
imp 25949 89
imp 112 15736
imp 25950 25951
spec 15749 0 15751
spec 25952 183 25953
mp 406 25954 3188
spec 112 183 3188
mp 25946 25955 25956
mp 25878 25879 25957
intro 25958
dne 25959
intro 25960
intro 25961
intro 25962
gen 25963
gen 25964
gen 25965
mp 25932 3188 25966
mp 25555 25967 25801
intro 25968
mp 25935 25874 25969
intro 25970
mp 25938 25802 25971
intro 25972
mp 25941 25942 25973
intro 25974
mp 25927 25928 25975
intro 25976
mp 475 25911 25977
intro 25978
imp 10009 89
all 25980
imp 25981 89
imp 10022 89
all 25983
imp 25984 89
= 7 183
imp 25986 89
all 25987
imp 25988 89
+ 10591 5
= 25990 142
imp 25991 89
all 25992
imp 25993 89
imp 25994 89
imp 25989 25995
imp 25996 89
imp 25997 89
all 25998
spec 349 1 3188
spec 348 17 26000
+ 5025 1
= 26002 288
imp 26003 89
imp 9742 26004
imp 26005 89
imp 26006 89
all 26007
imp 26008 89
imp 26009 89
all 26010
imp 26011 89
+ 777 1
= 26013 721
imp 26014 89
imp 22673 26015
imp 26016 89
imp 26017 89
all 26018
imp 26019 89
imp 26020 89
all 26021
imp 26022 89
spec 26021 1 3188
imp 795 25992
imp 26025 89
spec 26007 5 3188
mp 25991 20085 3188
intro 26028
mp 26026 26027 26029
intro 26030
mp 26009 26024 26031
intro 26032
mp 26023 3188 26033
intro 26034
gen 26035
mp 25993 3188 26036
intro 26037
dne 26038
intro 26039
mp 25994 3188 3188
intro 26041
intro 26042
mp 25996 3188 26043
intro 26044
dne 26045
mp 25994 26040 26046
intro 26047
mp 25989 3188 3188
intro 26049
intro 26050
mp 25996 3188 26051
intro 26052
dne 26053
mp 25989 26048 26054
intro 26055
mp 25997 26056 3188
mp 26012 3188 26057
intro 26058
gen 26059
mp 25999 26001 26060
intro 26061
dne 26062
subst 25985 208 5 24245 26063
mp 25982 3188 26064
intro 26065
gen 26066
mp 211 24228 26067
intro 26068
dne 26069
intro 26070
gen 26071
gen 26072
mp 368 25979 26073
intro 26074
= 338 183
imp 26076 89
all 26077
imp 26078 89
imp 26079 89
imp 336 26080
imp 26081 89
imp 26082 89
all 26083
imp 26084 89
imp 348 26085
all 26086
= 25990 0
imp 26088 89
all 26089
imp 26090 89
imp 26091 89
imp 25989 26092
imp 26093 89
imp 26094 89
all 26095
imp 26096 89
ind 348
+ 58 0
= 26099 0
imp 26100 89
all 26101
imp 26102 89
imp 26103 89
imp 330 26104
imp 26105 89
spec 26095 0 3188
* 208 0
+ 26108 0
= 26109 0
spec 26101 0 3188
* 6 0
+ 26112 0
= 26113 1
mul0 208
law 26115
add0 26108
law 26117
subst 26114 26108 0 26116 26118
mp 26110 26111 26119
intro 26120
mp 26103 25049 26121
intro 26122
mp 26106 26107 26123
intro 26124
mp 26097 26098 26125
+ 780 5
= 26127 332
imp 26128 89
all 26129
imp 26130 89
imp 26131 89
imp 9742 26132
imp 26133 89
imp 26134 89
all 26135
imp 26136 89
mp 342 3188 3188
intro 26138
intro 26139
mp 344 3188 26140
intro 26141
dne 26142
+ 19923 5
= 26144 770
imp 26145 89
all 26146
imp 26147 89
imp 26148 89
imp 22673 26149
imp 26150 89
imp 26151 89
all 26152
imp 26153 89
= 6 332
imp 26155 89
+ 15750 1
= 26157 770
imp 26158 89
all 26159
imp 26160 89
+ 780 183
= 26162 332
imp 26163 89
all 26164
imp 26165 89
imp 26166 89
imp 26161 26167
imp 26168 89
spec 26152 6 3188
imp 23491 89
= 402 5
imp 26172 89
all 26173
imp 26174 89
imp 26171 26175
imp 4771 26176
spec 225 6 3188
spec 26177 332 26178
mp 19061 26179 3188
mp 26156 26180 3188
mp 26161 3188 26181
+ 337 6
= 26183 183
spec 26164 1 3188
+ 777 183
= 26186 1
s 338
s 19915
= 26189 208
refl 26188
law 26191
subst 26190 338 17 3188 26192
addS 337 5
law 26194
subst 26187 26188 183 26193 26195
mp 26184 26185 26196
intro 26197
mp 26166 26182 26198
intro 26199
mp 26169 26170 26200
intro 26201
mp 26154 3188 26202
intro 26203
+ 780 0
= 26205 332
imp 26206 89
all 26207
imp 26208 89
imp 26209 89
imp 10510 26210
imp 26211 89
spec 26152 0 3188
spec 330 127 3188
mp 10510 3188 26214
* 332 208
+ 26216 0
= 26217 183
spec 26207 208 3188
+ 20333 0
= 26220 1
+ 337 332
= 20178 1
+ 64 1
+ 64 183
= 26224 26225
= 1 770
subst 25119 6 332 3188 25274
refl 332
law 26229
subst 26227 332 6 26228 26230
+ 58 6
refl 26232
law 26233
subst 26226 6 332 26231 26234
subst 26223 26183 183 26196 26235
mulS 332 1
law 26237
add0 26216
law 26239
subst 26221 26216 26222 26238 26240
subst 26221 26222 183 26236 26241
mp 26218 26219 26242
intro 26243
mp 26209 26215 26244
intro 26245
mp 26212 26213 26246
intro 26247
mp 26154 3188 26248
intro 26249
mp 26156 26204 26250
intro 26251
dne 26252
mp 26154 3188 26253
intro 26254
gen 26255
mp 341 26143 26256
intro 26257
dne 26258
intro 26259
mp 344 3188 20069
intro 26261
dne 26262
mp 336 26260 26263
mp 26137 3188 26264
intro 26265
gen 26266
mp 347 3188 26267
intro 26268
dne 26269
intro 26270
gen 26271
mp 26087 26126 26272
gen 26273
mp 350 26075 26274
intro 26275
gen 10885
mp 331 26276 26277
intro 26278
spec 213 1 3188
mp 207 26280 10859
intro 26281
gen 26282
mp 326 26279 26283
intro 26284
imp 300 1925
imp 1462 26286
spec 278 5 3188
spec 26287 1 26288
mp 312 3188 3188
intro 26290
intro 26291
mp 314 8836 26292
intro 26293
dne 26294
spec 311 5 26295
mp 283 3188 3188
intro 26297
intro 26298
mp 308 3188 26299
intro 26300
dne 26301
mp 283 26296 26302
mp 287 3188 3188
intro 26304
intro 26305
mp 305 14764 26306
intro 26307
dne 26308
mp 287 26303 26309
mp 261 26289 26310
mp 296 14771 8821
mp 300 26312 8842
mp 275 26311 26313
intro 26314
intro 26315
gen 26316
gen 26317
gen 26318
gen 26319
mp 324 26285 26320
intro 26321
imp 207 136
imp 1462 26323
spec 264 5 3188
spec 26324 1 26325
mp 261 26326 3188
mp 207 26327 3188
mp 123 19930 26328
spec 264 1 3188
spec 263 5 26330
mp 275 26331 3188
mp 9077 26332 3188
mp 219 26329 26333
mp 119 3188 26334
intro 26335
subst 119 0 5 9333 3188
intro 26337
= 48 17
imp 26339 89
all 26340
imp 26341 89
spec 270 5 3188
subst 300 1 0 3188 3188
mp 26342 26343 26344
mp 1853 26338 26345
subst 8125 1 5 26346 8129
mp 119 3188 26347
intro 26348
mp 207 26336 26349
intro 26350
dne 26351
mp 119 3188 26352
intro 26353
subst 1925 0 1 10857 3188
intro 26355
spec 270 1 3188
subst 275 5 0 3188 3188
mp 269 26357 26358
mp 206 26356 26359
mp 119 3188 26360
intro 26361
mp 9077 26354 26362
intro 26363
dne 26364
intro 26365
intro 26366
gen 26367
gen 26368
mp 279 26322 26369
intro 26370
spec 49 1 3188
= 1 10254
refl 48
law 26374
subst 26373 48 5 3188 26375
subst 1925 48 0 26372 26376
mp 1853 3188 26377
intro 26378
gen 26379
mp 268 3188 26380
intro 26381
dne 26382
intro 26383
gen 26384
mp 271 26371 26385
intro 26386
= 10002 17
imp 26388 89
all 26389
imp 26390 89
= 128 163
imp 26392 89
all 26393
imp 26394 89
= 143 161
imp 26396 89
all 26397
imp 26398 89
= 162 5
imp 26400 89
all 26401
imp 26402 89
imp 26403 844
imp 26399 26404
spec 18874 70 18875
spec 26405 5 26406
= 143 1518
imp 26408 89
all 26409
imp 26410 89
imp 250 26411
spec 256 17 3188
spec 26412 1 26413
mp 250 26414 10793
mp 26395 26407 26415
imp 13486 26403
spec 125 70 3188
spec 26417 5 26418
mp 258 26419 3188
mp 26391 26416 26420
intro 26421
= 163 546
subst 26423 1 0 3188 9033
subst 13486 8213 0 8228 26424
subst 1925 70 0 26425 13499
mp 1853 3188 26426
intro 26427
mp 207 26422 26428
mp 132 3188 26429
intro 26430
gen 26431
mp 260 3188 26432
intro 26433
dne 26434
intro 26435
intro 26436
gen 26437
gen 26438
mp 265 26387 26439
intro 26440
+ 8211 1
= 26442 69
imp 26443 89
all 26444
imp 26445 89
= 25 8211
imp 26447 89
all 26448
imp 26449 89
= 128 7965
imp 26451 89
all 26452
imp 26453 89
+ 7965 1
= 26455 5
imp 26456 89
all 26457
imp 26458 89
imp 26459 136
imp 26454 26460
spec 20583 21080 20584
spec 26461 59 26462
= 5 21080
spec 20438 21080 20439
= 1 8211
refl 21080
law 26467
subst 26466 21080 5 21105 26468
mp 26464 26465 26469
mp 26450 26463 26470
= 26455 163
imp 26472 89
all 26473
imp 26474 89
imp 250 26475
imp 9636 26476
= 162 1518
imp 26478 89
all 26479
imp 26480 89
imp 123 26481
imp 20630 26482
all 26483
= 10103 163
imp 26485 89
all 26486
imp 26487 89
imp 123 26488
imp 10558 26489
all 26490
all 26491
spec 172 5 3188
spec 26492 5 26493
spec 26484 51 26494
spec 26477 1 26495
mp 9632 26496 9650
mp 250 26497 3188
mp 26446 26471 26498
intro 26499
gen 26500
gen 26501
mp 257 26441 26502
intro 26503
imp 132 89
= 236 235
= 235 9366
imp 26507 9795
imp 23466 26508
= 9366 236
imp 26510 1924
imp 20580 26511
all 26512
spec 241 5 3188
spec 26513 17 26514
spec 26509 1 26515
imp 25080 604
spec 221 17 3188
spec 26517 5 26518
mp 26505 26519 3188
mp 611 26516 26520
* 127 6
= 1 26522
refl 235
law 26524
subst 26523 235 236 3188 26525
mp 26506 26521 26526
subst 1854 5 17 26527 3202
mp 37 3188 26528
intro 26529
= 9366 235
imp 26531 14925
imp 147 26532
* 142 208
= 26534 236
imp 26535 10325
imp 14432 26536
all 26537
spec 241 17 3188
spec 26538 5 26539
spec 26533 1 26540
mp 132 26541 3188
mp 237 26542 3188
mp 37 3188 26543
intro 26544
mp 26505 26530 26545
intro 26546
dne 26547
intro 26548
gen 26549
gen 26550
gen 26551
mp 245 26504 26552
intro 26553
= 24691 0
= 142 143
= 1 5528
refl 6302
law 26558
subst 26557 6302 127 8035 26559
subst 26556 0 1 10857 26560
subst 2897 128 17 3188 26561
intro 26562
= 26224 0
= 21679 0
imp 26565 206
spec 233 64 3188
spec 26566 1 26567
+ 9330 5
= 26569 1
= 1 25089
mulS 1 5
law 26572
refl 24691
law 26574
subst 26571 24691 26224 26573 26575
subst 26570 24691 0 3188 26576
mp 26564 26568 26577
mp 206 26563 26578
intro 26579
+ 26522 24691
+ 26522 0
= 26581 26582
+ 1 25089
= 26584 23523
= 25089 0
imp 26585 26586
+ 1 25094
= 26588 13
= 25094 5
imp 26589 26590
all 26591
spec 46 24691 3188
spec 26592 0 26593
spec 26587 26522 26594
* 142 183
+ 26596 25089
= 26597 1
* 128 6
* 6913 183
= 26600 1
* 17 6
* 127 183
= 26603 1
+ 26596 0
= 1 26605
add0 26522
law 26607
refl 26582
law 26609
subst 26606 26582 26522 26608 26610
= 1 26596
refl 26522
law 26613
subst 26612 26522 26602 3188 26614
subst 26604 26522 26582 26611 26615
* 1 183
= 26600 26617
refl 26599
law 26619
subst 26618 128 17 3188 26620
subst 26601 26602 26582 26616 26621
+ 9125 127
+ 64 26623
+ 1 26624
= 1 26600
* 6293 6279
+ 5 142
* 26628 6257
= 26629 1
+ 1 64
+ 26631 26623
+ 23756 1
+ 5 21679
= 26633 26634
spec 22 64 21030
spec 26635 26623 26636
* 1 6279
* 127 6279
+ 26638 26639
* 5 6257
* 142 6257
+ 26641 26642
= 26643 1
+ 26631 26639
+ 23756 26642
= 26646 26633
= 26642 1
+ 127 9125
spec 11360 9125 11361
+ 7965 163
+ 7958 161
= 26652 1
+ 127 163
+ 142 161
= 26655 143
refl 26654
law 26657
subst 26656 163 9125 9413 26658
= 26652 24035
refl 26651
law 26661
subst 26660 7965 127 8047 26662
subst 26653 26654 26649 26659 26663
* 142 246
+ 7958 1520
= 26665 26666
spec 23823 51 23824
spec 26667 5 26668
subst 26648 26651 26649 26664 26669
subst 26648 26649 26623 26650 26670
refl 26645
law 26672
subst 26647 26639 26623 26671 26673
+ 1 26642
= 26643 26675
= 26641 1
+ 52 64
+ 21080 9330
+ 1 9330
= 26679 26680
refl 26678
law 26682
subst 26681 52 1 21141 26683
spec 21148 5 21149
subst 26677 26678 26631 26684 26685
refl 26640
law 26687
subst 26676 26638 26631 26686 26688
subst 26644 26645 26632 26674 26689
* 26628 1
+ 59 1520
= 26691 26692
spec 79 127 21159
spec 26693 6279 26694
subst 26630 26640 26632 26690 26695
subst 26630 26632 26625 26637 26696
* 6293 6
* 26628 183
= 26699 26691
refl 26698
law 26701
subst 26700 6 6279 23507 26702
spec 11360 1 11361
subst 26618 128 6293 26704 26620
subst 26601 26698 26627 26703 26705
subst 26601 26627 26625 26697 26706
subst 26626 26599 26625 26707 26620
+ 26623 26631
+ 2042 142
+ 26710 23756
= 26711 1
+ 64 127
+ 1 26713
+ 9125 26714
+ 9330 142
+ 5 26716
+ 2042 26717
= 26718 1
+ 9125 26713
+ 1 26720
+ 2042 26716
+ 5 26722
= 26723 8
+ 2042 21679
+ 9330 22942
= 26725 26726
spec 23927 64 23928
spec 26727 127 26728
refl 26721
law 26730
subst 26724 26720 26624 26729 26731
spec 23927 1 23928
spec 22944 26713 26733
subst 26719 26721 26625 26732 26734
+ 127 26631
+ 9125 26736
+ 142 23756
+ 2042 26738
= 26739 22942
= 26738 1
+ 127 64
+ 1 26742
+ 142 9330
+ 5 26744
= 26745 8
spec 11360 64 11361
refl 26743
law 26748
subst 26746 26742 26713 26747 26749
spec 6894 64 21455
subst 26741 26743 26714 26750 26751
refl 26737
law 26753
subst 26740 26736 26714 26752 26754
+ 26710 1
+ 2042 143
= 26756 26757
+ 9083 5
+ 26759 1
= 26760 23924
all 26761
spec 23 9125 3188
spec 26762 127 26763
spec 26758 26631 26764
subst 26712 26737 26715 26755 26765
subst 26712 26715 26625 26735 26766
+ 26623 24691
+ 26710 25089
= 26769 26756
= 25089 1
= 25089 59
subst 26772 6 6279 23507 26575
subst 26771 26638 26631 26686 26773
refl 26768
law 26775
subst 26770 24691 26631 26774 26776
= 26597 26584
= 26596 1
= 26596 1520
subst 26780 6 6279 23507 26614
subst 26779 26639 26623 26671 26781
refl 26581
law 26783
subst 26778 26522 26623 26782 26784
subst 26598 26768 26709 26777 26785
subst 26598 26709 26625 26767 26786
subst 26598 26625 26599 26708 26787
subst 26598 26599 26582 26622 26788
mp 26583 26595 26789
mp 26555 26580 26790
mp 14925 3188 26791
intro 26792
gen 26793
mp 131 3188 26794
intro 26795
dne 26796
intro 26797
intro 26798
gen 26799
gen 26800
gen 26801
mp 242 26554 26802
intro 26803
+ 5 208
= 26805 0
= 208 0
imp 26806 26807
imp 232 26808
all 26809
= 23523 0
imp 26811 10835
ind 232
mp 26812 26813 10851
= 9 0
nz 8
law 26816
= 437 1
+ 17 6
= 1 26819
addS 5 1
law 26821
refl 26805
law 26823
subst 26820 26805 9 26822 26824
subst 26818 26805 0 3188 26825
mp 26815 26817 26826
intro 26827
dne 26828
intro 26829
intro 26830
gen 26831
mp 26810 26814 26832
gen 26833
mp 234 26804 26834
intro 26835
spec 4784 1 4785
spec 9756 5 26837
spec 19451 1 19452
mp 123 26839 3188
mp 202 26840 3188
mp 201 26838 26841
mp 219 26842 3188
mp 19109 19110 26843
intro 26844
dne 26845
intro 26846
intro 26847
gen 26848
gen 26849
mp 230 26836 26850
intro 26851
mp 207 26280 3188
= 771 127
imp 26854 89
all 26855
imp 26856 89
spec 26855 1 3188
+ 770 5
= 26859 1
= 1 148
refl 150
law 26862
subst 26861 150 17 3188 26863
subst 1834 17 150 26864 8006
= 26859 143
+ 51 6293
+ 127 208
+ 142 6
= 1 26869
= 26869 1
+ 142 6279
= 26872 1
+ 51 6913
= 26874 246
refl 6890
law 26876
subst 26875 128 6293 26704 26877
spec 11921 1 11927
subst 26873 6890 26867 26878 26879
= 26869 143
refl 26868
law 26882
subst 26881 208 246 23537 26883
subst 26871 6889 26867 26880 26884
subst 26870 26868 26867 26885 26883
+ 11273 5
= 26887 1
+ 11273 1
= 26889 11920
spec 6954 127 6955
spec 26890 1 26891
subst 26888 6890 26867 26878 26892
= 26859 13
refl 874
law 26895
subst 26894 332 6259 12009 26896
subst 26860 6949 26867 26893 26897
subst 26860 26867 26868 26886 26898
subst 26866 208 5 24245 26899
subst 26860 150 17 26865 26900
mp 9751 26858 26901
intro 26902
mp 26857 3188 26903
intro 26904
gen 26905
mp 211 26853 26906
intro 26907
dne 26908
mp 9754 3188 26909
intro 26910
= 127 128
= 1 6302
refl 6300
law 26914
subst 26913 6300 17 6306 26915
subst 26912 0 1 10857 26916
subst 2536 25 5 3188 26917
mp 37 3188 26918
intro 26919
dne 26920
mp 9754 3188 26921
intro 26922
mp 207 26911 26923
intro 26924
dne 26925
mp 9754 3188 26926
intro 26927
gen 26928
mp 122 3188 26929
intro 26930
dne 26931
intro 26932
intro 26933
gen 26934
gen 26935
mp 226 26852 26936
intro 26937
imp 201 89
= 8 183
imp 26940 89
all 26941
imp 26942 89
imp 26939 26943
all 26944
imp 221 26945
all 26946
imp 112 89
imp 26948 1452
all 26949
ind 221
mp 112 3188 10788
intro 26952
dne 26953
intro 26954
gen 26955
mp 26950 26951 26956
spec 190 1 3188
spec 189 17 26958
spec 26517 1 3188
imp 844 10538
spec 190 17 3188
spec 26961 1 26962
mp 136 26963 3188
subst 4781 208 5 24245 26964
mp 9754 3188 26965
intro 26966
mp 569 26960 26967
mp 565 26959 26968
subst 25076 208 5 24245 26969
mp 9659 3188 26970
intro 26971
gen 26972
mp 211 26853 26973
intro 26974
dne 26975
mp 26943 3188 26976
intro 26977
spec 112 6 3188
subst 25009 0 1 10857 26979
mp 26943 3188 26980
intro 26981
mp 207 26978 26982
intro 26983
dne 26984
intro 26985
gen 26986
intro 26987
gen 26988
mp 26947 26957 26989
mp 222 26938 26990
intro 26991
imp 26807 89
= 6 208
imp 26994 89
all 26995
imp 26996 89
imp 26993 26997
imp 213 26998
all 26999
imp 10835 89
= 0 208
imp 27002 89
all 27003
imp 27004 89
imp 27001 27005
ind 213
mp 10835 3188 3840
intro 27008
dne 27009
intro 27010
mp 27006 27007 27011
= 208 208
spec 26995 1 3188
refl 208
law 27015
mp 27013 27014 27016
intro 27017
intro 27018
intro 27019
gen 27020
mp 27000 27012 27021
mp 214 26992 27022
intro 27023
mp 201 26838 3188
spec 125 1 3188
spec 124 5 27026
subst 1854 5 1 3188 3202
mp 8125 27027 27028
mp 219 27025 27029
mp 19109 19110 27030
intro 27031
intro 27032
gen 27033
gen 27034
mp 205 27024 27035
intro 27036
nz 1
law 27038
= 26805 8223
+ 1 6
= 27041 23523
= 6 0
imp 27042 27043
+ 1 183
= 27045 13
= 183 5
imp 27046 27047
all 27048
spec 46 208 3188
spec 27049 0 27050
spec 27044 5 27051
= 26819 1
= 1 6300
refl 8223
law 27055
subst 27054 8223 5 8225 27056
subst 23476 5 8223 27057 3188
+ 17 6279
= 27059 1
+ 17 246
= 27061 23485
spec 21296 51 21297
spec 27062 1 27063
subst 27060 6952 23473 23483 27064
= 26819 25
subst 27066 208 246 23537 26824
subst 27053 22441 23473 27065 27067
subst 27053 23473 7 23512 27068
subst 27053 7 8223 27058 27069
mp 27040 27052 27070
mp 26807 27039 27071
mp 89 3188 27072
intro 27073
gen 27074
mp 194 3188 27075
intro 27076
dne 27077
intro 27078
gen 27079
mp 197 27037 27080
intro 27081
spec 10573 1 3188
+ 332 5
= 27084 208
= 1 150
refl 25
law 27087
subst 27086 25 5 3188 27088
subst 1854 5 25 27089 3202
= 27084 1
+ 51 42
s 25
= 1 15598
= 15598 1
+ 42 51
+ 8218 51
= 27097 1
+ 1 6257
spec 22442 17 22444
+ 1 6292
+ 5 6297
= 27102 8
refl 27101
law 27104
subst 27103 6292 6257 6296 27105
+ 8218 1
= 27107 12377
spec 22 17 21030
spec 27108 51 27109
subst 27098 27101 27099 27106 27110
subst 27098 27099 27092 27100 27111
s 42
= 1 27097
+ 42 0
s 27115
+ 8218 0
s 27117
= 27118 208
add0 42
law 27120
refl 27116
law 27122
subst 27119 27115 42 27121 27123
addS 42 0
law 27125
subst 27098 27116 27113 27124 27126
refl 27096
law 27128
subst 27114 27096 27113 27127 27129
= 15598 208
refl 27093
law 27132
subst 27131 25 42 13974 27133
subst 27095 27113 27096 27130 27134
subst 27095 27096 27092 27112 27135
subst 27094 27093 27092 27136 27133
+ 6259 5
= 27138 1
+ 51 150
= 27140 246
refl 23485
law 27142
subst 27141 25 42 13974 27143
spec 6950 1 6956
subst 27139 23485 27092 27144 27145
= 27084 13
refl 184
law 27148
subst 27147 183 6257 6316 27149
subst 27091 23484 27092 27146 27150
subst 27091 27092 27093 27137 27151
subst 27085 25 5 27090 27152
mp 185 27083 27153
intro 27154
mp 10575 3188 27155
intro 27156
gen 27157
mp 122 3188 27158
intro 27159
dne 27160
intro 27161
gen 27162
gen 27163
mp 191 27082 27164
intro 27165
spec 145 1 3188
+ 128 5
= 27168 18
= 6914 128
= 6913 127
imp 27170 27171
= 18577 8
= 18576 5
imp 27173 27174
all 27175
spec 40 128 3188
spec 27176 17 27177
spec 27172 5 27178
+ 6913 17
= 27180 1
+ 1 8218
+ 148 5
= 1 27183
= 27183 1
+ 14217 5
= 27186 1
+ 5 6293
spec 32 127 21312
+ 17 6913
= 27190 25
refl 12377
law 27192
subst 27191 128 6293 26704 27193
+ 14217 1
+ 17 143
= 27195 27196
spec 20994 127 20995
spec 27197 1 27198
subst 27187 12377 27188 27194 27199
subst 27187 27188 27182 27189 27200
= 27183 13
refl 174
law 27203
subst 27202 150 8218 14242 27204
subst 27185 27107 27182 27201 27205
subst 27184 174 27182 27206 27204
+ 6293 5
+ 26628 17
= 27209 1
+ 1 150
+ 5 148
= 27212 8
refl 27211
law 27214
subst 27213 150 8218 14242 27215
+ 26628 1
= 27217 6893
spec 22 127 21030
spec 27218 5 27219
subst 27210 27211 27182 27216 27220
= 27180 42
refl 27168
law 27223
subst 27222 128 6293 26704 27224
subst 27181 27208 27182 27221 27225
subst 27181 27182 174 27207 27226
subst 27181 174 18 3188 27227
mp 27169 27179 27228
mp 129 27167 27229
intro 27230
mp 147 3188 27231
intro 27232
gen 27233
mp 177 3188 27234
intro 27235
dne 27236
intro 27237
gen 27238
gen 27239
gen 27240
mp 182 27166 27241
intro 27242
+ 7164 1
= 27244 161
imp 27245 89
all 27246
imp 27247 89
+ 11110 1
= 27249 7164
imp 27250 89
all 27251
imp 27252 89
+ 9125 1520
+ 7164 27254
= 27255 161
spec 27251 27254 3188
+ 2042 64
+ 11110 27258
= 27259 9028
= 1 20886
refl 688
law 27262
subst 27261 688 142 3188 27263
subst 5237 142 688 27264 5361
* 20886 5
+ 2042 27266
+ 11110 27267
* 20886 1
= 27268 27269
= 1 6913
refl 128
law 27272
subst 27271 128 17 3188 27273
subst 1834 17 128 27274 8006
= 27268 1
+ 9125 9083
+ 6617 27277
+ 64 27278
* 688 128
* 20886 6913
= 1 27281
= 27281 1
+ 5 288
* 27284 6293
+ 17 721
* 27286 26628
= 27287 1
+ 64 9125
+ 6617 9083
+ 27289 27290
+ 9330 2042
+ 5589 9093
+ 27292 27293
= 27294 1
+ 9125 27290
+ 64 27296
+ 2042 27293
+ 9330 27298
= 27299 21679
+ 2042 7710
+ 5589 22942
= 27301 27302
spec 23927 6617 23928
spec 27303 9083 27304
refl 27297
law 27306
subst 27300 27296 27278 27305 27307
+ 27292 1
= 27309 26726
spec 21789 9125 21790
spec 27310 27290 27311
subst 27295 27297 27279 27308 27312
* 5 6293
* 288 6293
+ 27314 27315
* 17 26628
* 721 26628
+ 27317 27318
= 27319 1
+ 27289 27315
+ 27292 27318
= 27322 27309
= 27318 1
+ 1487 7164
+ 6492 11110
= 27326 1
+ 6617 7164
+ 5589 11110
= 27329 7710
spec 7718 127 7719
refl 27328
law 27332
subst 27330 7164 9083 27331 27333
+ 1 11110
= 27326 27335
refl 27325
law 27337
subst 27336 1487 6617 7720 27338
subst 27327 27328 27290 27334 27339
spec 12237 127 12412
subst 27324 27325 27290 27340 27341
refl 27321
law 27343
subst 27323 27315 27290 27342 27344
+ 1 27318
= 27319 27346
= 27317 1
+ 59 9125
+ 69 2042
= 27350 23778
refl 27349
law 27352
subst 27351 59 64 22998 27353
spec 21096 1 21097
spec 72 127 27355
subst 27348 27349 27289 27354 27356
refl 27316
law 27358
subst 27347 27314 27289 27357 27359
subst 27320 27321 27291 27345 27360
* 27286 1
+ 70 2781
= 27362 27363
* 150 1
+ 546 59
= 27365 27366
all 27367
spec 80 5 3188
spec 27368 288 27369
spec 27364 6293 27370
subst 27288 27316 27291 27361 27371
subst 27288 27291 27279 27313 27372
* 27284 128
* 27286 6913
= 27375 27362
refl 27374
law 27377
subst 27376 128 6293 26704 27378
* 1 6913
= 27281 27380
spec 14041 5 14042
refl 27280
law 27383
subst 27381 688 27284 27382 27384
subst 27283 27374 27285 27379 27385
subst 27283 27285 27279 27373 27386
subst 27282 27280 27279 27387 27384
+ 6617 9125
+ 64 27389
+ 9083 27390
+ 5589 2042
+ 9330 27392
+ 9093 27393
= 27394 1
+ 9083 27389
+ 64 27396
+ 9093 27392
+ 9330 27398
= 27399 21679
= 27398 1
+ 9083 9125
+ 6617 27402
+ 9093 2042
+ 5589 27404
= 27405 7710
+ 1 9093
= 12156 27407
spec 15 9083 3188
spec 27408 9125 27409
refl 27403
law 27411
subst 27406 27402 27277 27410 27412
+ 9093 7710
+ 5589 12156
= 27414 27415
+ 9198 8
+ 9198 1
+ 5 27418
= 27417 27419
all 27420
spec 34 9083 3188
spec 27421 6617 27422
spec 27416 9125 27423
subst 27401 27403 27278 27413 27424
refl 27397
law 27426
subst 27400 27396 27278 27425 27427
+ 9093 21679
+ 9330 12156
= 27429 27430
spec 27421 64 27422
spec 27431 27389 27432
subst 27395 27397 27279 27428 27433
* 688 1
+ 9125 27435
+ 9083 27436
+ 9093 27267
= 27438 12156
= 27267 1
+ 64 6617
+ 9125 27441
+ 9330 5589
+ 2042 27443
= 27444 1
+ 9125 6617
+ 64 27446
+ 2042 5589
+ 9330 27448
= 27449 21679
spec 23779 6617 23780
refl 27447
law 27452
subst 27450 27446 27389 27451 27453
spec 26727 6617 26728
subst 27445 27447 27390 27454 27455
= 27267 22942
= 27266 1
* 27284 1
* 27286 5
= 27460 1
+ 59 1487
+ 69 6492
= 27463 1
+ 64 1487
+ 9330 6492
= 27466 21679
refl 27465
law 27468
subst 27467 1487 6617 7720 27469
= 27463 14661
refl 27462
law 27472
subst 27471 59 64 22998 27473
subst 27464 27465 27441 27470 27474
spec 27364 1 27370
subst 27461 27462 27441 27475 27476
= 27266 64
refl 27435
law 27479
subst 27478 688 27284 27382 27480
subst 27458 27459 27441 27477 27481
refl 27436
law 27483
subst 27457 27435 27441 27482 27484
subst 27440 27442 27390 27456 27485
refl 27437
law 27487
subst 27439 27436 27390 27486 27488
+ 1 27267
= 27268 27490
+ 7164 27436
refl 27492
law 27493
subst 27491 7164 9083 27331 27494
subst 27276 27437 27391 27489 27495
subst 27276 27391 27279 27434 27496
subst 27276 27279 27280 27388 27497
subst 27270 128 17 27275 27498
subst 27260 688 142 27265 27499
mp 27256 27257 27500
intro 27501
mp 27253 3188 27502
intro 27503
gen 27504
mp 131 3188 27505
intro 27506
dne 27507
mp 27248 3188 27508
intro 27509
gen 27510
mp 146 3188 27511
intro 27512
dne 27513
intro 27514
intro 27515
gen 27516
gen 27517
gen 27518
gen 27519
mp 173 27243 27520
intro 27521
+ 7084 1
= 27523 148
imp 27524 89
all 27525
imp 27526 89
+ 721 142
+ 27528 1
= 27529 7084
imp 27530 89
all 27531
imp 27532 89
+ 7084 8
= 27534 148
spec 27531 8 3188
+ 27528 18
= 27537 6293
+ 20886 1
= 27537 27539
= 27537 1
+ 5 11760
+ 1 27542
+ 688 128
+ 20886 6913
= 1 27545
= 27545 1
+ 27284 6293
+ 27286 26628
= 27549 1
+ 1 11760
+ 5 27551
spec 32 11760 21312
+ 288 6293
+ 5 27554
+ 721 26628
+ 17 27556
= 27557 25
= 27556 1
+ 1 7084
+ 5 27528
= 27561 8
spec 14041 127 14042
refl 27560
law 27564
subst 27562 7084 11760 27563 27565
+ 728 8
+ 5 6221
= 27567 27568
all 27569
spec 34 288 3188
spec 27570 1 27571
spec 13932 127 27572
subst 27559 27560 27551 27566 27573
refl 27555
law 27575
subst 27558 27554 27551 27574 27576
+ 27286 1
+ 17 10559
= 27578 27579
spec 20994 288 20995
spec 27580 6293 27581
subst 27550 27555 27552 27577 27582
subst 27550 27552 27543 27553 27583
+ 27284 128
+ 27286 6913
= 27586 27578
refl 27585
law 27588
subst 27587 128 6293 26704 27589
+ 1 6913
= 27545 27591
refl 27544
law 27593
subst 27592 688 27284 27382 27594
subst 27547 27585 27548 27590 27595
subst 27547 27548 27543 27584 27596
subst 27546 27544 27543 27597 27594
+ 11760 13
+ 11858 14361
= 27600 1
+ 1 27284
+ 127 27602
+ 5 27286
+ 142 27604
= 27605 1
+ 127 27284
+ 1 27607
+ 142 27286
+ 5 27609
= 27610 8
+ 142 25
= 27612 27196
spec 11925 5 11926
spec 27613 288 27614
refl 27608
law 27616
subst 27611 27607 27542 27615 27617
spec 6894 27284 21455
subst 27606 27608 27543 27618 27619
+ 288 13
+ 127 27621
+ 721 14361
+ 142 27623
= 27624 143
= 27623 1
+ 1 688
+ 5 20886
= 27628 8
refl 27627
law 27630
subst 27629 688 27284 27382 27631
spec 13932 5 27572
subst 27626 27627 27602 27632 27633
refl 27622
law 27635
subst 27625 27621 27602 27634 27636
+ 11858 1
+ 142 10559
= 27638 27639
spec 11943 288 11944
spec 27640 13 27641
subst 27601 27622 27603 27637 27642
subst 27601 27603 27543 27620 27643
+ 11760 8
+ 11858 18
= 27646 27638
refl 27645
law 27648
subst 27647 8 13 14383 27649
+ 1 18
= 27537 27651
refl 27534
law 27653
subst 27652 7084 11760 27563 27654
subst 27541 27645 27599 27650 27655
subst 27541 27599 27543 27644 27656
subst 27541 27543 27544 27598 27657
subst 27540 128 17 27275 27658
subst 27538 688 142 27265 27659
mp 27535 27536 27660
intro 27661
mp 27533 3188 27662
intro 27663
gen 27664
mp 131 3188 27665
intro 27666
dne 27667
mp 27527 3188 27668
intro 27669
gen 27670
mp 146 3188 27671
intro 27672
dne 27673
intro 27674
intro 27675
gen 27676
gen 27677
gen 27678
gen 27679
mp 160 27522 27680
intro 27681
= 6892 17
spec 10556 8 3188
+ 288 18
= 27685 1
= 27685 13
= 1 18576
subst 27688 6913 127 3188 18701
subst 9963 127 6913 27689 15100
+ 1 26628
+ 18576 5
= 1 27692
= 27692 1
+ 18878 5
= 27695 1
+ 5 10682
spec 32 142 21312
+ 17 688
= 27699 25
spec 11279 1 11280
refl 6893
law 27702
subst 27700 143 10682 27701 27703
+ 18878 1
+ 17 5531
= 27705 27706
spec 20994 142 20995
spec 27707 1 27708
subst 27696 6893 27697 27704 27709
subst 27696 27697 27691 27698 27710
= 27692 13
spec 11279 5 11280
refl 6914
law 27714
subst 27712 6913 26628 27713 27715
subst 27694 27217 27691 27711 27716
subst 27693 6914 27691 27717 27715
+ 142 13
+ 288 14361
= 27720 1
+ 5 18576
= 27722 8
refl 27591
law 27724
subst 27723 6913 26628 27713 27725
spec 13933 1 13934
spec 11924 5 27727
subst 27721 27591 27691 27726 27728
= 27685 5531
refl 6892
law 27731
subst 27730 8 13 14383 27732
subst 27686 27719 27691 27729 27733
subst 27686 27691 6914 27718 27734
subst 27687 6913 127 27690 27735
subst 27686 128 17 27275 27736
mp 27683 27684 27737
intro 27738
mp 10558 3188 27739
intro 27740
gen 27741
mp 131 3188 27742
intro 27743
dne 27744
mp 20580 3188 27745
intro 27746
gen 27747
mp 131 3188 27748
intro 27749
dne 27750
intro 27751
intro 27752
gen 27753
gen 27754
gen 27755
mp 141 27682 27756
intro 27757
= 8223 1
spec 121 0 3188
= 6300 1
subst 27761 5 1 3188 8225
mp 27759 27760 27762
intro 27763
intro 27764
gen 27765
gen 27766
mp 126 27758 27767
intro 27768
= 23518 208
spec 115 51 3188
= 1 6
subst 27772 208 246 23537 27016
subst 23522 246 208 27773 23520
mp 27770 27771 27774
intro 27775
gen 27776
mp 118 27769 27777
intro 27778
spec 110 1 3188
mp 3 27780 10251
intro 27781
gen 27782
mp 113 27779 27783
intro 27784
= 23523 1
spec 105 0 3188
mp 27786 27787 23527
intro 27788
gen 27789
mp 108 27785 27790
intro 27791
* 1 0
= 27793 0
spec 100 0 3188
mul0 1
law 27796
mp 27794 27795 27797
intro 27798
gen 27799
mp 103 27792 27800
intro 27801
spec 95 1 3188
mp 56 27803 21575
intro 27804
gen 27805
mp 98 27802 27806
intro 27807
spec 90 51 3188
mp 53 27809 21141
intro 27810
gen 27811
mp 93 27808 27812
intro 27813
* 69 208
* 17 236
= 27815 27816
imp 84 27817
all 27818
* 59 0
* 5 27793
= 27820 27821
ind 84
* 69 0
= 27824 1
= 8213 70
= 1 10837
refl 27793
law 27828
subst 27827 27793 0 27797 27829
refl 10837
law 27831
subst 27826 0 27793 27830 27832
= 1 8213
mul0 5
law 27835
subst 27834 10837 0 27836 27832
subst 3832 10837 27821 27833 27837
mul0 59
law 27839
subst 27825 0 27821 27838 27840
mp 27822 27823 27841
* 589 6
= 27843 1
+ 82 69
* 589 5
+ 27846 589
= 27847 1
+ 83 69
+ 24168 589
= 27850 1
+ 59 5
* 17 27852
+ 69 17
* 127 27854
= 27855 546
= 1 26602
mulS 5 1
law 27858
refl 236
law 27860
subst 27857 236 27852 27859 27861
refl 27853
law 27863
subst 27856 27852 236 27862 27864
= 1 27855
* 127 355
+ 24168 546
= 27867 27868
spec 21853 59 21854
spec 27869 5 27870
subst 27866 27853 27849 27871 27864
subst 27851 27853 27816 27865 27872
= 27847 23285
refl 27845
law 27875
subst 27874 82 83 3188 27876
subst 27848 27849 27816 27873 27877
mulS 69 1
law 27879
subst 27844 27845 27816 27878 27880
intro 27881
gen 27882
mp 27819 27842 27883
gen 27884
gen 27885
mp 87 27814 27886
intro 27887
* 11343 5
= 27889 1
* 1 18
* 5 11343
= 27892 1
+ 9024 64
+ 9125 9330
= 27895 1
+ 70 64
+ 163 9330
= 27898 10002
spec 66 1 3188
spec 65 5 27900
refl 27897
law 27902
subst 27899 64 59 27901 27903
= 27895 26680
spec 65 17 27900
refl 27894
law 27907
subst 27905 9024 70 27906 27908
subst 27896 27897 77 27904 27909
* 5 128
+ 9125 59
= 27911 27912
spec 73 17 21133
spec 27913 5 27914
subst 27893 27894 77 27910 27915
* 11343 1
* 1 11343
= 27917 27918
spec 66 18 3188
spec 27919 1 27920
subst 27890 27891 77 27916 27921
gen 27922
gen 27923
gen 27924
mp 81 27888 27925
intro 27926
* 17 26805
+ 69 235
= 27928 27929
imp 72 27930
all 27931
* 5 23523
+ 59 10837
= 27933 27934
ind 72
* 17 8223
= 27937 1
= 69 1
+ 59 0
+ 69 0
= 27941 355
refl 27940
law 27943
subst 27942 0 10837 27837 27944
= 1 27941
add0 59
law 27947
subst 27946 27940 59 27948 27944
subst 27939 27940 27934 27945 27949
= 27937 70
refl 27933
law 27952
subst 27951 23523 1 23527 27953
subst 27938 59 27934 27950 27954
mp 27935 27936 27955
* 127 26819
= 27957 1
* 17 9
* 127 437
= 27960 1
+ 68 17
+ 11345 127
= 27963 1
+ 71 17
+ 589 163
+ 27966 127
= 27967 1
+ 70 17
+ 69 27969
+ 163 127
+ 589 27971
= 27972 1878
mulS 17 1
law 27974
subst 26523 235 27969 27975 26525
refl 27970
law 27977
subst 27973 27969 235 27976 27978
+ 27966 1
+ 589 10002
= 27980 27981
+ 10306 1
+ 1909 8
= 27983 27984
all 27985
spec 23 69 3188
spec 27986 70 27987
spec 27982 17 27988
subst 27968 27970 27929 27979 27989
= 27963 6293
refl 27962
law 27992
subst 27991 68 71 3188 27993
subst 27964 27965 27929 27990 27994
mulS 17 8
law 27996
subst 27961 27962 27929 27995 27997
= 27957 546
refl 27928
law 28000
subst 27999 26805 9 26822 28001
subst 27958 27959 27929 27998 28002
intro 28003
gen 28004
mp 27932 27956 28005
gen 28006
gen 28007
mp 75 27927 28008
intro 28009
= 236 25401
imp 65 28011
all 28012
= 27793 48
ind 65
= 10837 1
subst 26373 48 0 26372 26375
subst 28016 0 48 28017 27797
mp 28014 28015 28018
= 26602 1
= 27854 1
+ 64 5
* 6 17
= 1 28023
spec 62 1 3188
spec 61 5 28025
refl 25401
law 28027
subst 28024 25401 28022 28026 28028
= 27854 42
refl 27852
law 28031
subst 28030 59 64 3188 28032
subst 28021 28022 25401 28029 28033
subst 28020 27852 25401 28034 27859
intro 28035
gen 28036
mp 28013 28019 28037
gen 28038
mp 67 28010 28039
intro 28040
* 6 208
+ 236 208
= 28042 28043
imp 61 28044
all 28045
+ 27793 0
= 26108 28047
ind 61
= 26112 1
+ 10837 0
= 1 28051
add0 27793
law 28053
refl 28047
law 28055
subst 28052 28047 27793 28054 28056
subst 3832 27793 28047 28057 27830
subst 28050 0 28047 28058 26116
mp 28048 28049 28059
* 183 6
= 28061 1
+ 10588 183
= 28063 1
+ 60 6
+ 69 5
+ 28066 183
= 28067 1
+ 60 5
s 28069
+ 28066 17
s 28071
= 28072 1
+ 27852 1
s 28074
+ 27854 5
s 28076
= 28077 1
+ 27852 208
+ 27854 6
= 28080 27041
refl 28079
law 28082
subst 28081 27852 236 27862 28083
= 1 28080
addS 27852 1
law 28086
subst 28085 28079 28075 28087 28083
subst 28078 28079 28043 28084 28088
= 28072 208
+ 28066 1
+ 355 5
= 28091 28092
+ 671 1
+ 1878 5
= 28094 28095
all 28096
spec 29 59 3188
spec 28097 1 28098
spec 28093 5 28099
refl 28070
law 28101
subst 28090 28069 28074 28100 28102
subst 28073 28075 28043 28089 28103
addS 60 5
law 28105
subst 28068 28070 28043 28104 28106
= 28063 27045
subst 28108 58 60 3188 26234
subst 28064 28065 28043 28107 28109
mulS 6 1
law 28111
subst 28062 26232 28043 28110 28112
intro 28113
gen 28114
mp 28046 28060 28115
gen 28116
mp 63 28041 28117
intro 28118
* 51 208
= 28120 208
imp 56 28121
all 28122
* 51 0
= 28124 0
ind 56
mul0 51
law 28127
mp 28125 28126 28128
* 51 6
= 28130 1
+ 55 51
+ 369 51
= 28133 1
+ 55 0
s 28135
+ 369 0
s 28137
= 28138 1
s 55
= 370 208
refl 28140
law 28142
subst 28141 55 1 3188 28143
= 28138 208
add0 55
law 28146
refl 28136
law 28148
subst 28145 28135 55 28147 28149
subst 28139 28140 208 28144 28150
addS 55 0
law 28152
subst 28134 28136 208 28151 28153
mulS 51 1
law 28155
subst 28131 28132 208 28154 28156
intro 28157
gen 28158
mp 28123 28129 28159
mp 57 28119 28160
intro 28161
= 21080 1
+ 27793 1
+ 10837 5
= 28165 1
= 28165 13
refl 28164
law 28168
subst 28167 27793 0 27797 28169
subst 28166 2 1 10251 28170
mulS 1 0
law 28172
subst 28163 28164 1 28171 28173
gen 28174
mp 54 28162 28175
intro 28176
* 0 208
= 28178 0
imp 49 28179
all 28180
* 0 0
= 28182 0
ind 49
mul0 0
law 28185
mp 28183 28184 28186
* 0 6
= 28188 1
+ 48 0
+ 10254 0
= 28191 1
add0 48
law 28193
subst 28192 48 0 3188 28194
mulS 0 1
law 28196
subst 28189 28190 0 28195 28197
intro 28198
gen 28199
mp 28181 28187 28200
mp 50 28177 28201
intro 28202
= 128 25
imp 28204 14925
= 143 8
imp 28206 10325
all 28207
spec 40 17 3188
spec 28208 5 28209
spec 28205 1 28210
= 150 1
spec 14 5 23519
subst 8219 13 8 28213 3188
subst 28212 42 8 28214 13974
mp 36 28211 28215
intro 28216
gen 28217
gen 28218
gen 28219
mp 47 28203 28220
intro 28221
+ 17 208
= 28223 26805
imp 28224 37
imp 38 28225
all 28226
= 8223 23523
imp 28228 119
ind 38
subst 27761 23523 1 23527 3188
subst 1925 8223 1 28231 27057
intro 28232
mp 28229 28230 28233
= 27093 9
inj 25 8
law 28236
+ 127 6
= 28238 1
subst 28239 26805 9 26822 3188
= 1 28238
addS 17 1
law 28242
refl 28223
law 28244
subst 28241 28223 27093 28243 28245
subst 27095 28223 9 28240 28246
mp 28235 28237 28247
mp 36 3188 28248
intro 28249
intro 28250
gen 28251
mp 28227 28234 28252
gen 28253
gen 28254
mp 41 28222 28255
intro 28256
+ 127 18
= 28258 1
+ 11343 5
= 28260 1
+ 14361 1
+ 11358 1
= 28263 21706
spec 20994 17 20995
spec 28264 1 28265
= 28260 13
spec 6294 5 6295
refl 19
law 28269
subst 28267 18 14361 28268 28270
subst 28261 28262 31 28266 28271
= 1 28260
+ 11343 1
= 28274 21705
spec 6916 5 6917
spec 28275 1 28276
subst 28273 19 20 28277 28270
subst 28259 19 31 28272 28278
gen 28279
gen 28280
gen 28281
mp 35 28257 28282
intro 28283
+ 17 13
+ 150 17
= 1 28286
spec 6916 1 6917
spec 20993 5 28288
refl 26
law 28290
subst 28287 26 28285 28289 28291
= 28258 128
refl 20
law 28294
subst 28293 8 13 14383 28295
subst 28259 28285 26 28292 28296
subst 28261 20 26 28297 28277
gen 28298
gen 28299
gen 28300
mp 30 28284 28301
intro 28302
+ 18 208
+ 17 26805
= 28304 28305
imp 21 28306
all 28307
+ 8 0
+ 5 23523
= 28309 28310
ind 21
+ 18 0
= 28313 1
= 18 25
= 1 8223
refl 23523
law 28317
subst 28316 23523 1 23527 28318
subst 28315 1 23523 28319 15171
add0 8
law 28321
subst 28314 8 28310 28320 28322
mp 28311 28312 28323
+ 11343 6
= 28325 1
s 19
s 28260
= 28328 1
s 20
s 28258
= 28331 1
+ 17 9
+ 127 437
= 28334 128
refl 28333
law 28336
subst 28335 9 26805 26825 28337
= 1 28334
addS 17 8
law 28340
subst 28339 28333 28330 28341 28337
subst 28332 28333 28305 28338 28342
= 28328 208
refl 28327
law 28345
subst 28344 19 20 3188 28346
subst 28329 28330 28305 28343 28347
addS 18 1
law 28349
subst 28326 28327 28305 28348 28350
intro 28351
gen 28352
mp 28308 28324 28353
gen 28354
gen 28355
mp 24 28303 28356
intro 28357
= 26805 23468
imp 14 28359
all 28360
= 23523 2
ind 14
= 1 14415
refl 2
law 28365
subst 28364 2 1 10251 28366
subst 27759 1 2 28367 23527
mp 28362 28363 28368
s 13
= 1 23471
spec 11 1 3188
spec 10 5 28372
subst 28371 23468 28370 28373 23539
= 437 208
refl 9
law 28376
subst 28375 8 13 3188 28377
subst 26818 28370 23468 28374 28378
subst 27053 9 23468 28379 26822
intro 28380
gen 28381
mp 28361 28369 28382
gen 28383
mp 16 28358 28384
intro 28385
+ 6 208
s 26805
= 28387 28388
imp 10 28389
all 28390
+ 208 0
= 28392 23524
ind 10
+ 6 0
= 28395 1
subst 26994 1 23523 28319 27016
add0 208
law 28398
subst 28396 208 23524 28397 28399
mp 28393 28394 28400
+ 183 6
= 28402 1
s 7
s 23474
= 28405 1
s 9
s 437
= 28408 208
refl 28407
law 28410
subst 28409 9 26805 26825 28411
= 28405 208
refl 28404
law 28414
subst 28413 7 9 3188 28415
subst 28406 28407 28388 28412 28416
addS 6 1
law 28418
subst 28403 28404 28388 28417 28419
intro 28420
gen 28421
mp 28391 28401 28422
gen 28423
mp 12 28386 28424
intro 28425
+ 0 208
= 28427 208
imp 3 28428
all 28429
+ 0 0
= 28431 0
ind 3
add0 0
law 28434
mp 28432 28433 28435
+ 0 6
= 28437 1
s 2
s 14415
= 28440 208
refl 28439
law 28442
subst 28441 2 1 3188 28443
addS 0 1
law 28445
subst 28438 28439 208 28444 28446
intro 28447
gen 28448
mp 28430 28436 28449
mp 4 28426 28450"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n9)) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n9)) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((n4 * n7) = n0) → False)) → False) → (((((∀ n7 : Nat, (((n4 * n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n9)) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((n6 * n7) = n2) → False)) → False) → (((((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n2) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False)))) → False)) → False) → False)) → False) → (n6 = n5))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ n9)) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n2) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n2))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ n9)) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n3))))))))) → (((∃ n7 : Nat, ((n4 * n7) = n0)) ∧ ((∃ n7 : Nat, ((n4 * n7) = n1)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n1)) → (∃ n8 : Nat, ((n7 * n8) = n4))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ n9)) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n5))))))))) → (((∃ n7 : Nat, ((n6 * n7) = n2)) ∧ ((∃ n7 : Nat, ((n6 * n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n2)) → ((∃ n8 : Nat, ((n7 * n8) = n3)) → (∃ n8 : Nat, ((n7 * n8) = n6))))))) → (n6 = n5))))))))))))) :=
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
